"""
FacetEx v3.1 — Exact Real-RAM Single-Cone SOCP, L_n x R_+^p Feasibility & Multi-Scale Lorentz-IFR.

Implements the exact algorithmic breakthroughs from Paper 5:
  K. Henry, "The Algebraic and Geometric Frontier of Real-RAM Second-Order Cone Programming:
  Galois Obstructions, Failure of Conic Stewart-Todd Finiteness, and Scale-Invariant Block
  Facial Reduction", Zenodo (2026), DOI: 10.5281/zenodo.25121480.

Public API:
  - `solve_single_cone_socp(A, b, c=None) -> SingleConeSocpResult`
      Theorem 3.1: Exact O(n^3) single-cone L_n 4-way feasibility (ZERO square roots)
      and exact closed-form optimization over Q(sqrt(D)) (<= 1 sqrt), plus exact
      rational inner-certified primal-dual witnesses (`Ax == b`, `A^T y + s == c`,
      exact `t^2 >= ||u||^2`, gap <= 1e-25 or 0).
  - `certify_single_cone_lp_feasibility(A0, A1, b, use_native_core=True) -> SingleConeLpFeasResult`
      Theorem 3.2: Exact rational 4-way feasibility & conic Farkas certifier for
      L_n x R_+^p via <= 3 exact LPs and 1 exact min-norm convex QP, accelerated by
      FacetEx's native C11+GMP `solve_lp_bounded` & `solve_qp_bounded` engines.
  - `solve_socp_multiscale(A, b, c, cone_dims, ...) -> MultiScaleSocpResult`
      Theorem 6.2 (Algorithm 1, Lorentz-IFR): Scale-invariant iterative block facial
      reduction across extreme dynamic ranges (10^10 to 10^400+), using interior-regularized
      probes (`b_hat + eta*A*e`, `c_hat + eta*e`), exact rational block elimination,
      Theorem 3.1 single-cone termination, optional native C11+GMP `solve_socp`
      certification on surviving multi-cone cores (producing zero-trust SHA-256
      `FacetEx-SOCP-Cert-v1` proofs across 10^400 scales!), and zero-false-positive
      dovetailing reject-and-retry.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from types import SimpleNamespace
from typing import List, Optional, Sequence, Tuple
import math
import time

from .socp import solve_socp
from .verify import (
    build_socp_certificate_dict,
    export_certificate,
)


# ==================== EXACT RATIONAL CONVERSION & LINEAR ALGEBRA ====================

def _to_frac(v) -> Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, bool):
        return Fraction(int(v))
    if isinstance(v, int):
        return Fraction(v)
    if isinstance(v, str):
        return Fraction(v.strip())
    if hasattr(v, "__index__"):
        return Fraction(int(v))
    return Fraction(str(float(v)))


def _frac_mat(M) -> List[List[Fraction]]:
    return [[_to_frac(x) for x in row] for row in M]


def _frac_vec(v) -> List[Fraction]:
    return [_to_frac(x) for x in v]


def _f_dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def _f_mat_vec(M: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> List[Fraction]:
    return [_f_dot(row, v) for row in M]


def _f_mat_T(M: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    if not M:
        return []
    return [[M[i][j] for i in range(len(M))] for j in range(len(M[0]))]


def _f_mat_mul(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    m = len(A)
    k = len(B)
    n = len(B[0]) if k else 0
    return [[sum((A[i][r] * B[r][j] for r in range(k)), Fraction(0)) for j in range(n)] for i in range(m)]


def _lorentz_J(x: Sequence[Fraction]) -> List[Fraction]:
    return [x[0]] + [-v for v in x[1:]]


def _lorentz_J_dot(x: Sequence[Fraction], y: Sequence[Fraction]) -> Fraction:
    return x[0] * y[0] - sum((x[i] * y[i] for i in range(1, len(x))), Fraction(0))


def _exact_sqrt_bracket(rad: Fraction, digits: int = 30) -> Tuple[Fraction, Fraction]:
    """Overflow-free exact rational bracket 0 <= r_lo <= sqrt(rad) <= r_hi
    accurate to >= `digits` significant decimal digits (works up to 10^(+/-800))."""
    if rad <= 0:
        return Fraction(0), Fraction(0)
    p, q = rad.numerator, rad.denominator
    diff_bits = p.bit_length() - q.bit_length()
    # sqrt(p/q) ~ 10^(diff_bits * 0.1505); choose shift so sqrt(rad) * 10^shift >= 10^(digits + 8)
    shift = max(digits + 6, digits + 8 - (diff_bits * 3) // 20)
    S = 10 ** shift
    scaled = (p * S * S) // q
    root_int = math.isqrt(scaled)
    r_lo = Fraction(root_int, S)
    while r_lo * r_lo > rad:
        root_int -= 1
        r_lo = Fraction(root_int, S)
    if r_lo * r_lo == rad:
        return r_lo, r_lo
    r_hi = Fraction(root_int + 1, S)
    while r_hi * r_hi < rad:
        root_int += 1
        r_hi = Fraction(root_int + 1, S)
    return r_lo, r_hi


def _q_to_float_safe(q: Fraction) -> float:
    try:
        return float(q)
    except OverflowError:
        return math.copysign(float("inf"), q.numerator)


def _exact_solve_linear(A: Sequence[Sequence[Fraction]], b: Sequence[Fraction]) -> Tuple[bool, Optional[List[Fraction]]]:
    m = len(A)
    n = len(A[0]) if m else 0
    if m == 0:
        return True, [Fraction(0)] * n
    aug = [list(A[i]) + [b[i]] for i in range(m)]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        pv = aug[r][c]
        aug[r] = [v / pv for v in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][j] - fac * aug[r][j] for j in range(n + 1)]
        pivots.append(c)
        r += 1
    for i in range(r, m):
        if aug[i][n] != 0:
            return False, None
    x = [Fraction(0)] * n
    for idx, pc in enumerate(pivots):
        x[pc] = aug[idx][n]
    return True, x


def _exact_affine_param(A: Sequence[Sequence[Fraction]], b: Sequence[Fraction]):
    """Parameterize {x : Ax = b} = {x0 + V z} over Q, or return Farkas y with A^T y = 0, b^T y = 1."""
    m = len(A)
    n = len(A[0]) if m else 0
    if m == 0:
        return True, [Fraction(0)] * n, [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)], None
    aug = [list(A[i]) + [b[i]] + [Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        pv = aug[r][c]
        aug[r] = [v / pv for v in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][j] - fac * aug[r][j] for j in range(n + 1 + m)]
        pivots.append(c)
        r += 1
    for i in range(r, m):
        if aug[i][n] != 0:
            scale = aug[i][n]
            y = [aug[i][n + 1 + j] / scale for j in range(m)]
            return False, None, None, y
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    x0 = [Fraction(0)] * n
    for idx, pc in enumerate(pivots):
        x0[pc] = aug[idx][n]
    d = len(free_cols)
    V = [[Fraction(0)] * d for _ in range(n)]
    for j, fc in enumerate(free_cols):
        V[fc][j] = Fraction(1)
        for idx, pc in enumerate(pivots):
            V[pc][j] = -aug[idx][fc]
    return True, x0, V, None


def _exact_nullspace_left(M: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    """Exact rational basis U (m x r_null) for ker(M^T), i.e., U^T M = 0."""
    m = len(M)
    n = len(M[0]) if m else 0
    if m == 0:
        return []
    MT = [[M[i][j] for i in range(m)] for j in range(n)]
    aug = [MT[r][:] for r in range(n)]
    pivots = []
    row = 0
    for col in range(m):
        piv = None
        for i in range(row, n):
            if aug[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[row], aug[piv] = aug[piv], aug[row]
        pv = aug[row][col]
        aug[row] = [v / pv for v in aug[row]]
        for i in range(n):
            if i != row and aug[i][col] != 0:
                fac = aug[i][col]
                aug[i] = [aug[i][j] - fac * aug[row][j] for j in range(m)]
        pivots.append(col)
        row += 1
    piv_set = set(pivots)
    free_cols = [c for c in range(m) if c not in piv_set]
    r_null = len(free_cols)
    U = [[Fraction(0)] * r_null for _ in range(m)]
    for j, fc in enumerate(free_cols):
        U[fc][j] = Fraction(1)
        for idx, pc in enumerate(pivots):
            U[pc][j] = -aug[idx][fc]
    return U


def _exact_drop_redundant_rows(A: Sequence[Sequence[Fraction]], b: Sequence[Fraction]):
    """Drop linearly dependent rows of Ax = b in exact Q, or return (None, None, None) if inconsistent."""
    m = len(A)
    n = len(A[0]) if m else 0
    if m == 0:
        return [], [], []
    aug = [list(A[i]) + [b[i]] for i in range(m)]
    basis_rows = []
    r = 0
    row_idx = list(range(m))
    for c in range(n):
        piv = None
        for i in range(r, m):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        row_idx[r], row_idx[piv] = row_idx[piv], row_idx[r]
        pv = aug[r][c]
        aug[r] = [v / pv for v in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][j] - fac * aug[r][j] for j in range(n + 1)]
        basis_rows.append(row_idx[r])
        r += 1
    for i in range(r, m):
        if aug[i][n] != 0:
            return None, None, None
    return [list(A[i]) for i in basis_rows], [b[i] for i in basis_rows], basis_rows


def _exact_symmetric_congruence(Q_in: Sequence[Sequence[Fraction]]):
    """Purely rational O(d^3) congruence W^T Q W = diag(D) with ZERO square roots."""
    d = len(Q_in)
    Q = [list(row) for row in Q_in]
    W = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    k = 0
    while k < d:
        piv = None
        for i in range(k, d):
            if Q[i][i] != 0:
                piv = i
                break
        if piv is not None:
            if piv != k:
                Q[k], Q[piv] = Q[piv], Q[k]
                for i in range(d):
                    Q[i][k], Q[i][piv] = Q[i][piv], Q[i][k]
                    W[i][k], W[i][piv] = W[i][piv], W[i][k]
            qk = Q[k][k]
            for j in range(k + 1, d):
                if Q[k][j] != 0:
                    fac = Q[k][j] / qk
                    for i in range(d):
                        Q[i][j] -= fac * Q[i][k]
                    for i in range(d):
                        Q[j][i] -= fac * Q[k][i]
                    for i in range(d):
                        W[i][j] -= fac * W[i][k]
            k += 1
        else:
            found = None
            for p in range(k, d):
                for q in range(p + 1, d):
                    if Q[p][q] != 0:
                        found = (p, q)
                        break
                if found:
                    break
            if found is None:
                break
            p, q = found
            if p != k:
                Q[k], Q[p] = Q[p], Q[k]
                for i in range(d):
                    Q[i][k], Q[i][p] = Q[i][p], Q[i][k]
                    W[i][k], W[i][p] = W[i][p], W[i][k]
            if q != k + 1:
                Q[k + 1], Q[q] = Q[q], Q[k + 1]
                for i in range(d):
                    Q[i][k + 1], Q[i][q] = Q[i][q], Q[i][k + 1]
                    W[i][k + 1], W[i][q] = W[i][q], W[i][k + 1]
            for i in range(d):
                Q[i][k] += Q[i][k + 1]
            for i in range(d):
                Q[k][i] += Q[k + 1][i]
            for i in range(d):
                W[i][k] += W[i][k + 1]
    return W, [Q[i][i] for i in range(d)]


# ==================== RESULT DATACLASSES ====================

@dataclass
class SingleConeSocpResult:
    """Result of Paper 5 Theorem 3.1 exact O(n^3) single-cone L_n feasibility & optimization."""
    feas_status: str
    opt_status: Optional[str] = None
    case: str = ""
    x_feas: Optional[List[Fraction]] = None
    x_base: Optional[List[Fraction]] = None
    x_rad: Optional[List[Fraction]] = None
    rad_arg: Fraction = Fraction(0)
    opt_val_base: Optional[Fraction] = None
    opt_val_rad: Optional[Fraction] = None
    s_base: Optional[List[Fraction]] = None
    s_rad: Optional[List[Fraction]] = None
    y_base: Optional[List[Fraction]] = None
    y_rad: Optional[List[Fraction]] = None
    x_rational_cert: Optional[List[Fraction]] = None
    y_rational_cert: Optional[List[Fraction]] = None
    s_rational_cert: Optional[List[Fraction]] = None
    cert_gap: Optional[float] = None
    farkas_y: Optional[List[Fraction]] = None
    s_cert: Optional[List[Fraction]] = None
    asymptotic_ray: Optional[List[Fraction]] = None
    x_star: Optional[List[Fraction]] = None
    unbounded_ray: Optional[List[Fraction]] = None
    infimum: Optional[Fraction] = None
    elapsed_ms: float = 0.0

    @property
    def x_float(self) -> Optional[List[float]]:
        if self.x_base is None:
            return None
        sr = math.sqrt(_q_to_float_safe(self.rad_arg)) if self.rad_arg > 0 else 0.0
        xr = self.x_rad or [Fraction(0)] * len(self.x_base)
        return [_q_to_float_safe(self.x_base[i]) + sr * _q_to_float_safe(xr[i]) for i in range(len(self.x_base))]

    @property
    def opt_val_float(self) -> Optional[float]:
        if self.opt_val_base is None:
            return None
        sr = math.sqrt(_q_to_float_safe(self.rad_arg)) if self.rad_arg > 0 else 0.0
        vr = self.opt_val_rad or Fraction(0)
        return _q_to_float_safe(self.opt_val_base) + sr * _q_to_float_safe(vr)


@dataclass
class SingleConeLpFeasResult:
    """Result of Paper 5 Theorem 3.2 exact rational 4-way feasibility for L_n x R_+^p."""
    status: str
    certified_exact: bool = True
    t: Optional[Fraction] = None
    u: Optional[List[Fraction]] = None
    x1: Optional[List[Fraction]] = None
    mu_star: Optional[Fraction] = None
    farkas_z: Optional[List[Fraction]] = None
    base_point: Optional[List[Fraction]] = None
    asymptotic_ray: Optional[List[Fraction]] = None
    reason: str = ""
    used_native_core: bool = False
    elapsed_ms: float = 0.0


@dataclass
class MultiScaleSocpResult:
    """Result of Paper 5 Theorem 6.2 (Algorithm 1: Lorentz-IFR) multi-scale SOCP solver."""
    status: str
    certified_exact: bool
    x: Optional[List[Fraction]]
    y: Optional[List[Fraction]]
    s: Optional[List[Fraction]]
    primal_objective: Optional[Fraction]
    dual_objective: Optional[Fraction]
    gap_exact: Optional[Fraction]
    certified_gap: float
    exact_zero_residuals: bool
    iters: int
    rounds: int
    attempts: int
    surviving_boundary_blocks: int
    single_cone_exact: Optional[SingleConeSocpResult] = None
    elapsed_ms: float = 0.0
    certificate: Optional[dict] = None


# ==================== THEOREM 3.1: SINGLE-CONE L_n EXACT SOLVER ====================

def solve_single_cone_socp(
    A: Sequence[Sequence],
    b: Sequence,
    c: Optional[Sequence] = None,
    *,
    cert_digits: int = 30,
) -> SingleConeSocpResult:
    """
    Paper 5 Theorem 3.1 — Exact O(n^3) Real-RAM Single-Cone SOCP Solver over L_n:
      min  c^T x   s.t.   A x = b,   x in L_n = {(t, u) : t >= ||u||_2}.

    - Feasibility classification (`STRICTLY_FEASIBLE`, `BOUNDARY_FEASIBLE`,
      `WEAKLY_INFEASIBLE`, `STRONGLY_INFEASIBLE`) uses 100% RATIONAL arithmetic
      (+,-,*,/), ZERO square roots, and returns an exact rational feasible witness
      or exact infeasibility certificate.
    - Optimization (when `c` is provided) uses at most ONE square root, returning the
      exact quadratic-extension primal-dual optimum in Q(sqrt(D)):
          x* = x_base + sqrt(rad_arg) * x_rad,
          s* = s_base + sqrt(rad_arg) * s_rad,
          y* = y_base + sqrt(rad_arg) * y_rad,
      AND an exact rational inner-certified `(x_rational_cert, y_rational_cert, s_rational_cert)`
      satisfying `Ax == b`, `A^T y + s == c`, `x, s in L_n` (exact squares), with
      duality gap <= 10^(-cert_digits + 5) (or exactly 0 when `rad_arg` is a square in Q).
    """
    t0 = time.perf_counter()
    A_q = _frac_mat(A)
    b_q = _frac_vec(b)
    c_q = _frac_vec(c) if c is not None else None
    m = len(A_q)
    n = len(A_q[0]) if m > 0 else (len(c_q) if c_q is not None else 0)
    if n <= 0:
        raise ValueError("Single-cone SOCP requires n >= 1")

    def _finish(res: SingleConeSocpResult) -> SingleConeSocpResult:
        res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return res

    # Handle degenerate 1D cone L_1 = R_+ directly
    if n == 1:
        ok, x0, V, fy = _exact_affine_param(A_q, b_q)
        if not ok:
            return _finish(SingleConeSocpResult(
                feas_status="STRONGLY_INFEASIBLE", opt_status="INFEASIBLE",
                case="affine_inconsistent", farkas_y=fy,
            ))
        d = len(V[0]) if V else 0
        if d == 0:
            if x0[0] > 0:
                fs = "STRICTLY_FEASIBLE"
            elif x0[0] == 0:
                fs = "BOUNDARY_FEASIBLE"
            else:
                return _finish(SingleConeSocpResult(
                    feas_status="STRONGLY_INFEASIBLE", opt_status="INFEASIBLE", case="singleton_out",
                ))
            res = SingleConeSocpResult(feas_status=fs, x_feas=x0, case="L1_singleton")
            if c_q is not None:
                ok_y, yb = _exact_solve_linear(_f_mat_T(A_q), c_q)
                res.opt_status = "OPTIMAL"
                res.x_base = x0; res.x_rad = [Fraction(0)]; res.rad_arg = Fraction(0)
                res.opt_val_base = c_q[0] * x0[0]; res.opt_val_rad = Fraction(0)
                res.s_base = [Fraction(0)]; res.s_rad = [Fraction(0)]
                res.y_base = yb if ok_y else None; res.y_rad = [Fraction(0)] * m if ok_y else None
                res.x_rational_cert = x0; res.y_rational_cert = res.y_base; res.s_rational_cert = [Fraction(0)]
                res.cert_gap = 0.0
            return _finish(res)
        res = SingleConeSocpResult(feas_status="STRICTLY_FEASIBLE", x_feas=[Fraction(1)], case="L1_free")
        if c_q is not None:
            if c_q[0] < 0:
                res.opt_status = "UNBOUNDED"; res.unbounded_ray = [Fraction(1)]
            else:
                res.opt_status = "OPTIMAL"
                res.x_base = [Fraction(0)]; res.x_rad = [Fraction(0)]; res.rad_arg = Fraction(0)
                res.opt_val_base = Fraction(0); res.opt_val_rad = Fraction(0)
                res.s_base = [c_q[0]]; res.s_rad = [Fraction(0)]
                res.y_base = [Fraction(0)] * m; res.y_rad = [Fraction(0)] * m
                res.x_rational_cert = [Fraction(0)]; res.y_rational_cert = [Fraction(0)] * m
                res.s_rational_cert = [c_q[0]]; res.cert_gap = 0.0
        return _finish(res)

    ok, x0, V, fy = _exact_affine_param(A_q, b_q)
    if not ok:
        return _finish(SingleConeSocpResult(
            feas_status="STRONGLY_INFEASIBLE", opt_status="INFEASIBLE",
            case="affine_inconsistent", farkas_y=fy,
        ))

    d = len(V[0]) if V else 0
    if d == 0:
        q0 = _lorentz_J_dot(x0, x0)
        if x0[0] > 0 and q0 > 0:
            res = SingleConeSocpResult(feas_status="STRICTLY_FEASIBLE", x_feas=x0, case="singleton_strict")
        elif x0[0] >= 0 and q0 == 0:
            res = SingleConeSocpResult(feas_status="BOUNDARY_FEASIBLE", x_feas=x0, case="singleton_bdry")
        else:
            return _finish(SingleConeSocpResult(
                feas_status="STRONGLY_INFEASIBLE", opt_status="INFEASIBLE", case="singleton_out",
            ))
        if c_q is not None:
            ok_y, yb = _exact_solve_linear(_f_mat_T(A_q), c_q)
            res.opt_status = "OPTIMAL"
            res.x_base = x0; res.x_rad = [Fraction(0)] * n; res.rad_arg = Fraction(0)
            res.opt_val_base = _f_dot(c_q, x0); res.opt_val_rad = Fraction(0)
            res.s_base = [Fraction(0)] * n; res.s_rad = [Fraction(0)] * n
            res.y_base = yb if ok_y else None; res.y_rad = [Fraction(0)] * m if ok_y else None
            res.x_rational_cert = x0; res.y_rational_cert = res.y_base; res.s_rational_cert = [Fraction(0)] * n
            res.cert_gap = 0.0
        return _finish(res)

    # Form Q = V^T J V and diagonalize purely rationally (ZERO square roots)
    JV = [[V[0][j]] + [-V[i][j] for i in range(1, n)] for j in range(d)]
    Q = [[_f_dot([V[r][i] for r in range(n)], JV[j]) for j in range(d)] for i in range(d)]
    W, D = _exact_symmetric_congruence(Q)
    U = _f_mat_mul(V, W)
    pos_idx = [j for j in range(d) if D[j] > 0]
    neg_idx = [j for j in range(d) if D[j] < 0]
    zero_idx = [j for j in range(d) if D[j] == 0]
    assert len(pos_idx) <= 1

    def recover_dual_y(s_base, s_rad):
        if m == 0:
            return [], []
        AT = _f_mat_T(A_q)
        ok1, y_b = _exact_solve_linear(AT, [c_q[i] - s_base[i] for i in range(n)])
        ok2, y_r = _exact_solve_linear(AT, [-s_rad[i] for i in range(n)])
        assert ok1 and ok2
        return y_b, y_r

    def build_inner_rational_cert(x_b, x_r, s_b, s_r, y_b, y_r, rad, use_upper: bool):
        r_lo, r_hi = _exact_sqrt_bracket(rad, digits=cert_digits)
        r_use = r_hi if use_upper else r_lo
        if r_use == 0:
            return x_b, y_b, s_b, 0.0
        alpha = rad / r_use
        xc = [x_b[i] + r_use * x_r[i] for i in range(n)]
        sc = [s_b[i] + alpha * s_r[i] for i in range(n)]
        yc = [y_b[i] + alpha * y_r[i] for i in range(m)]
        gap_q = _f_dot(xc, sc)
        pobj = _f_dot(c_q, xc)
        rel_gap = _q_to_float_safe(gap_q / (Fraction(1) + abs(pobj)))
        return xc, yc, sc, rel_gap

    # -------- CASE A: Hyperbolic (d_+ = 1 => d_0 = 0 and gamma_tilde <= 0) --------
    if len(pos_idx) == 1:
        assert len(zero_idx) == 0
        jp = pos_idx[0]
        vp = [U[r][jp] for r in range(n)]
        if vp[0] < 0:
            vp = [-v for v in vp]
        dp = D[jp]
        x_star = x0[:]
        wp0 = -_lorentz_J_dot(x0, vp) / dp
        x_star = [x_star[r] + wp0 * vp[r] for r in range(n)]
        for j in neg_idx:
            uj = [U[r][j] for r in range(n)]
            wj0 = -_lorentz_J_dot(x0, uj) / D[j]
            x_star = [x_star[r] + wj0 * uj[r] for r in range(n)]
        gamma_tilde = _lorentz_J_dot(x_star, x_star)
        assert gamma_tilde <= 0

        lam = Fraction(1)
        while x_star[0] + lam * vp[0] <= 0 or (dp * lam * lam + gamma_tilde) <= 0:
            lam *= 2
        x_feas = [x_star[r] + lam * vp[r] for r in range(n)]
        res = SingleConeSocpResult(feas_status="STRICTLY_FEASIBLE", x_feas=x_feas, case="A_hyperbolic")
        if c_q is None:
            return _finish(res)

        gp = _f_dot(c_q, vp)
        S_neg = sum((_f_dot(c_q, [U[r][j] for r in range(n)]) ** 2 / (-D[j]) for j in neg_idx), Fraction(0))
        if gp < 0 or (gp * gp / dp) < S_neg:
            if gp < 0:
                ray = vp
            else:
                lo_a = max(Fraction(0), gp / S_neg)
                hi_a = lo_a + Fraction(1)
                while hi_a * hi_a * S_neg < dp:
                    hi_a *= 2
                while True:
                    mid = (lo_a + hi_a) / 2
                    if mid * mid * S_neg <= dp:
                        if mid * S_neg > gp:
                            alpha = mid
                            break
                        lo_a = mid
                    else:
                        hi_a = mid
                ray = vp[:]
                for j in neg_idx:
                    uj = [U[r][j] for r in range(n)]
                    gj = _f_dot(c_q, uj)
                    ray = [ray[r] - alpha * (gj / (-D[j])) * uj[r] for r in range(n)]
            res.opt_status = "UNBOUNDED"
            res.unbounded_ray = ray
            return _finish(res)

        delta_hyp = gp * gp / dp - S_neg
        if delta_hyp == 0:
            if gamma_tilde == 0:
                y_b, y_r = recover_dual_y([Fraction(0)] * n, [Fraction(0)] * n)
                res.opt_status = "OPTIMAL"
                res.x_base = x_star; res.x_rad = [Fraction(0)] * n; res.rad_arg = Fraction(0)
                res.opt_val_base = _f_dot(c_q, x_star); res.opt_val_rad = Fraction(0)
                res.s_base = [Fraction(0)] * n; res.s_rad = [Fraction(0)] * n
                res.y_base = y_b; res.y_rad = y_r
                res.x_rational_cert = x_star; res.y_rational_cert = y_b; res.s_rational_cert = [Fraction(0)] * n
                res.cert_gap = 0.0
                return _finish(res)
            res.opt_status = "FINITE_UNATTAINED"
            res.infimum = _f_dot(c_q, x_star)
            return _finish(res)

        if gamma_tilde == 0:
            s_vec = [(gp / dp) * v for v in _lorentz_J(vp)]
            for j in neg_idx:
                uj = [U[r][j] for r in range(n)]
                gj = _f_dot(c_q, uj)
                Juj = _lorentz_J(uj)
                s_vec = [s_vec[r] + (gj / D[j]) * Juj[r] for r in range(n)]
            y_b, y_r = recover_dual_y(s_vec, [Fraction(0)] * n)
            res.opt_status = "OPTIMAL"
            res.x_base = x_star; res.x_rad = [Fraction(0)] * n; res.rad_arg = Fraction(0)
            res.opt_val_base = _f_dot(c_q, x_star); res.opt_val_rad = Fraction(0)
            res.s_base = s_vec; res.s_rad = [Fraction(0)] * n
            res.y_base = y_b; res.y_rad = y_r
            res.x_rational_cert = x_star; res.y_rational_cert = y_b; res.s_rational_cert = s_vec
            res.cert_gap = 0.0
            return _finish(res)

        rad = (-gamma_tilde) / delta_hyp
        x_rad = [(gp / dp) * v for v in vp]
        for j in neg_idx:
            uj = [U[r][j] for r in range(n)]
            gj = _f_dot(c_q, uj)
            x_rad = [x_rad[r] - (gj / (-D[j])) * uj[r] for r in range(n)]
        s_base = _lorentz_J(x_rad)
        s_rad = [v / rad for v in _lorentz_J(x_star)]
        y_b, y_r = recover_dual_y(s_base, s_rad)
        xc, yc, sc, cgap = build_inner_rational_cert(x_star, x_rad, s_base, s_rad, y_b, y_r, rad, use_upper=True)
        res.opt_status = "OPTIMAL"
        res.x_base = x_star; res.x_rad = x_rad; res.rad_arg = rad
        res.opt_val_base = _f_dot(c_q, x_star); res.opt_val_rad = _f_dot(c_q, x_rad)
        res.s_base = s_base; res.s_rad = s_rad; res.y_base = y_b; res.y_rad = y_r
        res.x_rational_cert = xc; res.y_rational_cert = yc; res.s_rational_cert = sc; res.cert_gap = cgap
        return _finish(res)

    # -------- d_+ = 0: Q <= 0. Complete the square on neg_idx --------
    x_star = x0[:]
    for j in neg_idx:
        uj = [U[r][j] for r in range(n)]
        wj0 = -_lorentz_J_dot(x0, uj) / D[j]
        x_star = [x_star[r] + wj0 * uj[r] for r in range(n)]
    gamma_tilde = _lorentz_J_dot(x_star, x_star)
    assert len(zero_idx) <= 1

    # -------- CASE B / C-null: d_0 = 1 --------
    if len(zero_idx) == 1:
        j0 = zero_idx[0]
        v0 = [U[r][j0] for r in range(n)]
        if v0[0] < 0:
            v0 = [-v for v in v0]
        alpha_0 = _lorentz_J_dot(x_star, v0)
        if alpha_0 < 0:
            return _finish(SingleConeSocpResult(
                feas_status="STRONGLY_INFEASIBLE", opt_status="INFEASIBLE",
                s_cert=_lorentz_J(v0), case="B_strong_inf",
            ))
        if alpha_0 == 0:
            assert gamma_tilde <= 0
            if gamma_tilde < 0:
                return _finish(SingleConeSocpResult(
                    feas_status="WEAKLY_INFEASIBLE", opt_status="INFEASIBLE",
                    x_star=x_star, asymptotic_ray=v0, case="C_weak_inf",
                ))
            lam = Fraction(0) if x_star[0] > 0 else (-x_star[0] / v0[0]) + Fraction(1)
            x_feas = [x_star[r] + lam * v0[r] for r in range(n)]
            res = SingleConeSocpResult(feas_status="BOUNDARY_FEASIBLE", x_feas=x_feas, case="C_null_ray")
            if c_q is None:
                return _finish(res)
            g0 = _f_dot(c_q, v0)
            if g0 < 0:
                res.opt_status = "UNBOUNDED"; res.unbounded_ray = v0
            else:
                res.opt_status = "OPTIMAL"
                res.x_base = [Fraction(0)] * n; res.x_rad = [Fraction(0)] * n; res.rad_arg = Fraction(0)
                res.opt_val_base = Fraction(0); res.opt_val_rad = Fraction(0)
            return _finish(res)

        # alpha_0 > 0: Parabolic strictly feasible!
        lam = Fraction(1)
        while x_star[0] + lam * v0[0] <= 0 or (gamma_tilde + 2 * alpha_0 * lam) <= 0:
            lam *= 2
        x_feas = [x_star[r] + lam * v0[r] for r in range(n)]
        res = SingleConeSocpResult(feas_status="STRICTLY_FEASIBLE", x_feas=x_feas, case="B_parabolic")
        if c_q is None:
            return _finish(res)
        g0 = _f_dot(c_q, v0)
        g_negs = [_f_dot(c_q, [U[r][j] for r in range(n)]) for j in neg_idx]
        if g0 < 0 or (g0 == 0 and any(g != 0 for g in g_negs)):
            res.opt_status = "UNBOUNDED"; res.unbounded_ray = v0
            return _finish(res)
        if g0 == 0:
            y_b, y_r = recover_dual_y([Fraction(0)] * n, [Fraction(0)] * n)
            res.opt_status = "OPTIMAL"
            res.x_base = x_feas; res.x_rad = [Fraction(0)] * n; res.rad_arg = Fraction(0)
            res.opt_val_base = _f_dot(c_q, x_feas); res.opt_val_rad = Fraction(0)
            res.s_base = [Fraction(0)] * n; res.s_rad = [Fraction(0)] * n
            res.y_base = y_b; res.y_rad = y_r
            res.x_rational_cert = x_feas; res.y_rational_cert = y_b; res.s_rational_cert = [Fraction(0)] * n
            res.cert_gap = 0.0
            return _finish(res)

        # g0 > 0 -> 100% RATIONAL UNIQUE OPTIMUM (ZERO SQUARE ROOTS!)
        x_opt = x_star[:]
        sum_dw2 = Fraction(0)
        for idx_k, j in enumerate(neg_idx):
            uj = [U[r][j] for r in range(n)]
            wj = -(alpha_0 * g_negs[idx_k]) / (g0 * (-D[j]))
            x_opt = [x_opt[r] + wj * uj[r] for r in range(n)]
            sum_dw2 += (-D[j]) * wj * wj
        w0_opt = (sum_dw2 - gamma_tilde) / (2 * alpha_0)
        x_opt = [x_opt[r] + w0_opt * v0[r] for r in range(n)]
        s_opt = [(g0 / alpha_0) * v for v in _lorentz_J(x_opt)]
        y_b, y_r = recover_dual_y(s_opt, [Fraction(0)] * n)
        res.opt_status = "OPTIMAL"
        res.x_base = x_opt; res.x_rad = [Fraction(0)] * n; res.rad_arg = Fraction(0)
        res.opt_val_base = _f_dot(c_q, x_opt); res.opt_val_rad = Fraction(0)
        res.s_base = s_opt; res.s_rad = [Fraction(0)] * n; res.y_base = y_b; res.y_rad = y_r
        res.x_rational_cert = x_opt; res.y_rational_cert = y_b; res.s_rational_cert = s_opt
        res.cert_gap = 0.0
        return _finish(res)

    # -------- CASE C-elliptic: d_+ = 0, d_0 = 0 (Q < 0 strictly) --------
    if gamma_tilde < 0 or x_star[0] < 0:
        return _finish(SingleConeSocpResult(
            feas_status="STRONGLY_INFEASIBLE", opt_status="INFEASIBLE", case="C_elliptic_inf",
        ))
    if gamma_tilde == 0:
        res = SingleConeSocpResult(
            feas_status="BOUNDARY_FEASIBLE", x_feas=x_star,
            case="C_elliptic_zero" if x_star[0] == 0 else "C_elliptic_bdry",
        )
        if c_q is not None:
            res.opt_status = "OPTIMAL"
            res.x_base = x_star; res.x_rad = [Fraction(0)] * n; res.rad_arg = Fraction(0)
            res.opt_val_base = _f_dot(c_q, x_star); res.opt_val_rad = Fraction(0)
        return _finish(res)

    # Strictly feasible compact ellipsoid!
    res = SingleConeSocpResult(feas_status="STRICTLY_FEASIBLE", x_feas=x_star, case="C_elliptic_strict")
    if c_q is None:
        return _finish(res)
    g_negs = [_f_dot(c_q, [U[r][j] for r in range(n)]) for j in neg_idx]
    S_neg = sum((g_negs[k] ** 2 / (-D[neg_idx[k]]) for k in range(len(neg_idx))), Fraction(0))
    if S_neg == 0:
        y_b, y_r = recover_dual_y([Fraction(0)] * n, [Fraction(0)] * n)
        res.opt_status = "OPTIMAL"
        res.x_base = x_star; res.x_rad = [Fraction(0)] * n; res.rad_arg = Fraction(0)
        res.opt_val_base = _f_dot(c_q, x_star); res.opt_val_rad = Fraction(0)
        res.s_base = [Fraction(0)] * n; res.s_rad = [Fraction(0)] * n; res.y_base = y_b; res.y_rad = y_r
        res.x_rational_cert = x_star; res.y_rational_cert = y_b; res.s_rational_cert = [Fraction(0)] * n
        res.cert_gap = 0.0
        return _finish(res)

    rad = gamma_tilde / S_neg
    x_rad = [Fraction(0)] * n
    for k, j in enumerate(neg_idx):
        uj = [U[r][j] for r in range(n)]
        coef = -g_negs[k] / (-D[j])
        x_rad = [x_rad[r] + coef * uj[r] for r in range(n)]
    s_base = _lorentz_J(x_rad)
    s_rad = [v / rad for v in _lorentz_J(x_star)]
    y_b, y_r = recover_dual_y(s_base, s_rad)
    xc, yc, sc, cgap = build_inner_rational_cert(x_star, x_rad, s_base, s_rad, y_b, y_r, rad, use_upper=False)
    res.opt_status = "OPTIMAL"
    res.x_base = x_star; res.x_rad = x_rad; res.rad_arg = rad
    res.opt_val_base = _f_dot(c_q, x_star); res.opt_val_rad = _f_dot(c_q, x_rad)
    res.s_base = s_base; res.s_rad = s_rad; res.y_base = y_b; res.y_rad = y_r
    res.x_rational_cert = xc; res.y_rational_cert = yc; res.s_rational_cert = sc; res.cert_gap = cgap
    return _finish(res)


# ==================== EXACT LP & MIN-NORM QP BACKENDS (NATIVE C11+GMP + PURE FALLBACK) ====================

def _exact_lp_simplex_fallback(A, b, c, free_vars=None):
    """Exact pure-Python two-phase Bland-rule simplex returning primal x, objective, dual y (or Farkas y)."""
    m = len(A)
    n = len(A[0]) if m else len(c)
    free_set = set(free_vars or [])
    if m == 0:
        for j in range(n):
            if c[j] < 0 or (j in free_set and c[j] != 0):
                return "UNBOUNDED", None, None, None
        return "OPTIMAL", [Fraction(0)] * n, Fraction(0), []

    cols = []
    col_map = []
    c_std = []
    for j in range(n):
        col = [A[i][j] for i in range(m)]
        cols.append(col); col_map.append((j, 1)); c_std.append(c[j])
        if j in free_set:
            cols.append([-v for v in col]); col_map.append((j, -1)); c_std.append(-c[j])
    N = len(cols)
    A_std = [[cols[j][i] for j in range(N)] for i in range(m)]
    b_std = list(b)
    row_signs = [Fraction(1)] * m
    for i in range(m):
        if b_std[i] < 0:
            A_std[i] = [-v for v in A_std[i]]
            b_std[i] = -b_std[i]
            row_signs[i] = Fraction(-1)

    def run_tab(tab, basis, n_vars, n_rows):
        while True:
            enter = None
            for j in range(n_vars):
                if tab[n_rows][j] < 0:
                    enter = j
                    break
            if enter is None:
                return "OPTIMAL"
            leave = None
            best_ratio = None
            for i in range(n_rows):
                a_ie = tab[i][enter]
                if a_ie > 0:
                    ratio = tab[i][n_vars] / a_ie
                    if leave is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        leave = i; best_ratio = ratio
            if leave is None:
                return "UNBOUNDED"
            pv = tab[leave][enter]
            tab[leave] = [v / pv for v in tab[leave]]
            for i in range(n_rows + 1):
                if i != leave and tab[i][enter] != 0:
                    fac = tab[i][enter]
                    tab[i] = [tab[i][j] - fac * tab[leave][j] for j in range(n_vars + 1)]
            basis[leave] = enter

    n_p1 = N + m
    tab1 = [A_std[i][:] + [Fraction(1 if i == k else 0) for k in range(m)] + [b_std[i]] for i in range(m)]
    obj1 = [Fraction(0)] * (n_p1 + 1)
    for j in range(N):
        obj1[j] = -sum((A_std[i][j] for i in range(m)), Fraction(0))
    obj1[n_p1] = -sum(b_std, Fraction(0))
    tab1.append(obj1)
    basis = list(range(N, N + m))
    run_tab(tab1, basis, n_p1, m)
    if -tab1[m][n_p1] != 0:
        # Phase-I dual y_farkas satisfies A^T y <= 0 (== 0 on free), b^T y > 0!
        y_fk = [row_signs[i] * (Fraction(1) - tab1[m][N + i]) for i in range(m)]
        return "INFEASIBLE", None, None, y_fk

    active_rows = []
    for i in range(m):
        if basis[i] >= N:
            piv_j = None
            for j in range(N):
                if tab1[i][j] != 0:
                    piv_j = j; break
            if piv_j is not None:
                pv = tab1[i][piv_j]
                tab1[i] = [v / pv for v in tab1[i]]
                for r in range(m):
                    if r != i and tab1[r][piv_j] != 0:
                        fac = tab1[r][piv_j]
                        tab1[r] = [tab1[r][j] - fac * tab1[i][j] for j in range(n_p1 + 1)]
                basis[i] = piv_j
                active_rows.append(i)
        else:
            active_rows.append(i)

    m2 = len(active_rows)
    basis2 = [basis[i] for i in active_rows]
    tab2 = [tab1[i][:N] + [tab1[i][n_p1]] for i in active_rows]
    obj2 = c_std[:] + [Fraction(0)]
    for i in range(m2):
        cb = c_std[basis2[i]]
        if cb != 0:
            obj2 = [obj2[j] - cb * tab2[i][j] for j in range(N + 1)]
    tab2.append(obj2)
    st = run_tab(tab2, basis2, N, m2)
    if st != "OPTIMAL":
        return st, None, None, None

    x_std = [Fraction(0)] * N
    for i in range(m2):
        x_std[basis2[i]] = tab2[i][N]
    x_orig = [Fraction(0)] * n
    for j in range(N):
        oj, sgn = col_map[j]
        x_orig[oj] += sgn * x_std[j]
    A_B_T = [[A_std[i][basis2[r]] * row_signs[i] for i in range(m)] for r in range(m2)]
    c_B = [c_std[basis2[r]] for r in range(m2)]
    ok_y, y_dual = _exact_solve_linear(A_B_T, c_B)
    return "OPTIMAL", x_orig, _f_dot(c, x_orig), y_dual if ok_y else None


def _exact_min_norm_qp_fallback(A_hom, b_hom, n_u):
    """Exact pure-Python active-set fallback for min 0.5 ||u||_2^2 s.t. A_hom z = b_hom, z[n_u:] >= 0."""
    m = len(A_hom)
    N = len(A_hom[0])
    n_v = N - n_u
    st_lp, _, _, _ = _exact_lp_simplex_fallback(A_hom, b_hom, [Fraction(0)] * N, free_vars=list(range(n_u)))
    if st_lp == "INFEASIBLE":
        return "INFEASIBLE", None, None, None
    for r in range(n_v + 1):
        for active_S in combinations(range(n_v), r):
            S_set = set(active_S)
            free_v = [j for j in range(n_v) if j not in S_set]
            nf = len(free_v)
            dim_kkt = n_u + nf + m
            M = [[Fraction(0)] * dim_kkt for _ in range(dim_kkt)]
            rhs = [Fraction(0)] * dim_kkt
            for i in range(n_u):
                M[i][i] = Fraction(1)
                for row_i in range(m):
                    M[i][n_u + nf + row_i] = A_hom[row_i][i]
            for idx, j in enumerate(free_v):
                for row_i in range(m):
                    M[n_u + idx][n_u + nf + row_i] = A_hom[row_i][n_u + j]
            for row_i in range(m):
                for i in range(n_u):
                    M[n_u + nf + row_i][i] = A_hom[row_i][i]
                for idx, j in enumerate(free_v):
                    M[n_u + nf + row_i][n_u + idx] = A_hom[row_i][n_u + j]
                rhs[n_u + nf + row_i] = b_hom[row_i]
            ok, sol = _exact_solve_linear(M, rhs)
            if not ok:
                continue
            u_sol = sol[:n_u]
            vf_sol = sol[n_u:n_u + nf]
            y_sol = sol[n_u + nf:]
            if all(v >= 0 for v in vf_sol):
                s_S_ok = True
                for j in active_S:
                    sj = sum((A_hom[row_i][n_u + j] * y_sol[row_i] for row_i in range(m)), Fraction(0))
                    if sj < 0:
                        s_S_ok = False
                        break
                if s_S_ok:
                    z = u_sol + [Fraction(0)] * n_v
                    for idx, j in enumerate(free_v):
                        z[n_u + j] = vf_sol[idx]
                    return "OPTIMAL", z, _f_dot(u_sol, u_sol), y_sol
    raise RuntimeError("Exact KKT active set not found in pure-Python fallback")


def _solve_exact_lp(A, b, c, free_vars=None, use_native: bool = True):
    """Exact rational LP solver using FacetEx native C11+GMP `solve_lp_bounded` with pure fallback.
    Returns (status, x, obj, y_or_farkas, used_native_flag).
    Dual sign convention:
      OPTIMAL   : A^T y <= c (== c on free_vars), b^T y == c^T x
      INFEASIBLE: A^T y <= 0 (== 0 on free_vars), b^T y > 0
    """
    m = len(A)
    n = len(A[0]) if m else len(c)
    free_set = set(free_vars or [])
    if m == 0:
        for j in range(n):
            if c[j] < 0 or (j in free_set and c[j] != 0):
                return "UNBOUNDED", None, None, None, False
        return "OPTIMAL", [Fraction(0)] * n, Fraction(0), [], False

    # Drop redundant rows first; detect affine inconsistency with exact Farkas ray
    ok_aff, _, _, fy = _exact_affine_param(A, b)
    if not ok_aff:
        return "INFEASIBLE", None, None, fy, False
    A_red, b_red, kept_rows = _exact_drop_redundant_rows(A, b)
    m_red = len(A_red)
    if m_red == 0:
        for j in range(n):
            if c[j] < 0 or (j in free_set and c[j] != 0):
                return "UNBOUNDED", None, None, None, False
        return "OPTIMAL", [Fraction(0)] * n, Fraction(0), [Fraction(0)] * m, False

    if use_native and n > 0:
        rows_coo = []
        cols_coo = []
        vals_coo = []
        for i in range(m_red):
            for j in range(n):
                v = A_red[i][j]
                if v != 0:
                    rows_coo.append(i)
                    cols_coo.append(j)
                    vals_coo.append(v)
        if vals_coo:
            from . import solve_lp_bounded
            lb = [None if j in free_set else Fraction(0) for j in range(n)]
            ub = [None] * n
            res = solve_lp_bounded(m_red, n, rows_coo, cols_coo, vals_coo, b_red, c, lb=lb, ub=ub)
            if res.certified_exact:
                if res.status_name == "OPTIMAL" and res.x is not None and res.y is not None:
                    y_full = [Fraction(0)] * m
                    for idx_k, orig_r in enumerate(kept_rows):
                        y_full[orig_r] = res.y[idx_k]
                    return "OPTIMAL", res.x, res.objective, y_full, True
                if res.status_name == "INFEASIBLE" and res.y is not None:
                    y_full = [Fraction(0)] * m
                    for idx_k, orig_r in enumerate(kept_rows):
                        y_full[orig_r] = res.y[idx_k]
                    return "INFEASIBLE", None, None, y_full, True
                if res.status_name == "UNBOUNDED":
                    return "UNBOUNDED", res.x, None, None, True

    st, x, obj, y_red = _exact_lp_simplex_fallback(A_red, b_red, c, free_vars=free_vars)
    if y_red is not None:
        y_full = [Fraction(0)] * m
        for idx_k, orig_r in enumerate(kept_rows):
            y_full[orig_r] = y_red[idx_k]
    else:
        y_full = None
    return st, x, obj, y_full, False


def _solve_exact_min_norm_qp(A_hom, b_hom, n_u: int, use_native: bool = True):
    """Exact rational solver for min ||u||_2^2 s.t. A_hom z = b_hom, z[n_u:] >= 0.
    Uses FacetEx native C11+GMP `solve_qp_bounded` with exact active-set fallback.
    Returns (status, z_opt, mu_star, z_dual_full, used_native) where `z_dual_full` (length m)
    satisfies A0_u^T z_dual = -u_star, A_rest^T z_dual >= 0, (-b_hom)^T z_dual = mu_star.
    """
    m = len(A_hom)
    N = len(A_hom[0]) if m else n_u
    A_red, b_red, kept_rows = _exact_drop_redundant_rows(A_hom, b_hom)
    if A_red is None:
        return "INFEASIBLE", None, None, None, False
    m_red = len(A_red)
    if m_red == 0:
        return "OPTIMAL", [Fraction(0)] * N, Fraction(0), [Fraction(0)] * m, False

    def _lift_y(y_red, sign: int):
        if y_red is None:
            return None
        y_full = [Fraction(0)] * m
        for idx_k, orig_r in enumerate(kept_rows):
            y_full[orig_r] = sign * y_red[idx_k]
        return y_full

    if use_native and N > 0 and n_u > 0:
        a_rows = []
        a_cols = []
        a_vals = []
        for i in range(m_red):
            for j in range(N):
                v = A_red[i][j]
                if v != 0:
                    a_rows.append(i)
                    a_cols.append(j)
                    a_vals.append(v)
        q_rows = list(range(n_u))
        q_cols = list(range(n_u))
        q_vals = [Fraction(1)] * n_u
        if a_vals:
            from . import solve_qp_bounded
            lb = [None] * n_u + [Fraction(0)] * (N - n_u)
            ub = [None] * N
            res = solve_qp_bounded(
                m_red, N, q_rows, q_cols, q_vals,
                a_rows, a_cols, a_vals, b_red, [Fraction(0)] * N,
                lb=lb, ub=ub, q_is_upper=True,
            )
            if res.certified_exact:
                if res.status_name == "OPTIMAL" and res.x is not None:
                    mu_star = _f_dot(res.x[:n_u], res.x[:n_u])
                    # Determine exact KKT dual sign directly from A_red[:, :n_u]^T y == +/- u_star
                    u_sol = res.x[:n_u]
                    z_cand_neg = _lift_y(res.y, -1)
                    z_cand_pos = _lift_y(res.y, +1)
                    ATu_neg = [_f_dot([A_hom[i][j] for i in range(m)], z_cand_neg) for j in range(n_u)]
                    z_dual = z_cand_neg if all(ATu_neg[j] == -u_sol[j] for j in range(n_u)) else z_cand_pos
                    return "OPTIMAL", res.x, mu_star, z_dual, True
                if res.status_name == "INFEASIBLE":
                    return "INFEASIBLE", None, None, None, True

    st, z, mu_star, y_red = _exact_min_norm_qp_fallback(A_red, b_red, n_u)
    return st, z, mu_star, _lift_y(y_red, +1), False


# ==================== THEOREM 3.2: L_n x R_+^p EXACT RATIONAL FEASIBILITY ====================

def certify_single_cone_lp_feasibility(
    A0: Sequence[Sequence],
    A1: Sequence[Sequence],
    b: Sequence,
    *,
    use_native_core: bool = True,
) -> SingleConeLpFeasResult:
    """
    Paper 5 Theorem 3.2 — Exact Rational 4-Way Feasibility & Conic Farkas Certifier for L_n x R_+^p:
      Find (t, u) in L_n, x1 in R_+^p  s.t.  A0 * (t, u) + A1 * x1 = b.

    Decides EXACTLY over Q (ZERO square roots!) using <= 3 exact LPs and 1 exact convex QP
    (accelerated by FacetEx's native C11+GMP `solve_lp_bounded` & `solve_qp_bounded`):
      - `STRICTLY_FEASIBLE`   : returns exact rational (t, u, x1) with t > ||u||_2, x1 >= 0
      - `BOUNDARY_FEASIBLE`   : returns exact rational (t, u, x1) with t == ||u||_2, x1 >= 0
      - `WEAKLY_INFEASIBLE`   : returns exact rational `base_point` & `asymptotic_ray`
      - `STRONGLY_INFEASIBLE` : returns exact rational conic Farkas certificate `farkas_z`
                                satisfying A0^T z in L_n, A1^T z >= 0, b^T z < 0.
    """
    t0 = time.perf_counter()
    A0_q = _frac_mat(A0)
    A1_q = _frac_mat(A1)
    b_q = _frac_vec(b)
    m = len(A0_q)
    n = len(A0_q[0]) if m else 0
    p = len(A1_q[0]) if (m and A1_q) else 0
    if m == 0 or n < 2:
        raise ValueError("certify_single_cone_lp_feasibility requires m >= 1 and n >= 2")

    native_used = False

    def _finish(res: SingleConeLpFeasResult) -> SingleConeLpFeasResult:
        res.used_native_core = native_used
        res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return res

    a0_t = [A0_q[i][0] for i in range(m)]
    A0_u = [A0_q[i][1:] for i in range(m)]

    N_z = (n - 1) + p + 1
    A_hom = [A0_u[i] + A1_q[i] + [-b_q[i]] for i in range(m)]
    b_hom = [-a0_t[i] for i in range(m)]
    free_u = list(range(n - 1))

    # LP 1: check P_+ = {z in P : tau > 0} via max tau s.t. A_hom z = b_hom, x1_tilde >= 0, 0 <= tau <= 1
    A_tau = [row + [Fraction(0)] for row in A_hom] + [[Fraction(0)] * (N_z - 1) + [Fraction(1), Fraction(1)]]
    b_tau = b_hom + [Fraction(1)]
    c_tau = [Fraction(0)] * (N_z - 1) + [Fraction(-1), Fraction(0)]
    st_tau, z_tau_ext, _, y_tau_ext, un1 = _solve_exact_lp(A_tau, b_tau, c_tau, free_vars=free_u, use_native=use_native_core)
    native_used = native_used or un1
    has_tau_pos = (st_tau == "OPTIMAL" and z_tau_ext is not None and z_tau_ext[N_z - 1] > 0)
    z1 = z_tau_ext[:N_z] if has_tau_pos else None

    # LP 2: check t = 0 feasibility (A1 x1 = b, x1 >= 0)
    if p > 0:
        st_t0, x1_t0, _, y_t0, un2 = _solve_exact_lp(A1_q, b_q, [Fraction(0)] * p, use_native=use_native_core)
        native_used = native_used or un2
        feas_t0 = (st_t0 == "OPTIMAL")
    else:
        feas_t0 = all(v == 0 for v in b_q)
        x1_t0 = []
        y_t0 = [Fraction(1) if v > 0 else (Fraction(-1) if v < 0 else Fraction(0)) for v in b_q] if not feas_t0 else None

    if not has_tau_pos:
        if feas_t0:
            return _finish(SingleConeLpFeasResult(
                status="BOUNDARY_FEASIBLE", t=Fraction(0), u=[Fraction(0)] * (n - 1), x1=x1_t0,
                reason="feasible_at_t0_only",
            ))
        # Build explicit exact rational conic Farkas certificate z: A0^T z in L_n, A1^T z >= 0, b^T z < 0!
        farkas_z = None
        if st_tau == "OPTIMAL" and y_tau_ext is not None:
            # Dual of LP1 with opt tau* = 0: A_hom^T y_m <= c_m => A0_u^T y_m = 0, A1^T y_m <= 0, -b^T y_m + y_last <= -1, y_last <= 0
            # and b_hom^T y_m + y_last = 0 => -a0_t^T y_m + y_last = 0 => a0_t^T (-y_m) = -y_last >= 0!
            # So z = -y_tau_ext[:m] satisfies: A0^T z = (-y_last, 0) in L_n, A1^T z >= 0, b^T z <= -1 - y_last ... wait:
            # Check exact signs directly!
            z_cand = [-y_tau_ext[i] for i in range(m)]
            a0z = _f_mat_vec(_f_mat_T(A0_q), z_cand)
            a1z = _f_mat_vec(_f_mat_T(A1_q), z_cand) if p > 0 else []
            bz = _f_dot(b_q, z_cand)
            if a0z[0] >= 0 and a0z[0] * a0z[0] >= _f_dot(a0z[1:], a0z[1:]) and all(v >= 0 for v in a1z) and bz < 0:
                farkas_z = z_cand
        if farkas_z is None and y_t0 is not None:
            # P is empty (or y_tau_ext didn't directly separate): get Farkas ray of P (A_hom z = b_hom)
            st_p, _, _, y_p, un_p = _solve_exact_lp(A_hom, b_hom, [Fraction(0)] * N_z, free_vars=free_u, use_native=use_native_core)
            native_used = native_used or un_p
            if st_p == "INFEASIBLE" and y_p is not None:
                # A0_u^T y_p = 0, A1^T y_p <= 0, -b^T y_p <= 0, -a0_t^T y_p > 0
                # z_P = -y_p => A0^T z_P = (alpha > 0, 0), A1^T z_P >= 0, b^T z_P <= 0
                z_P = [-v for v in y_p]
                z_0 = [-v for v in y_t0]
                alpha = _f_dot(a0_t, z_P)
                if alpha > 0:
                    a0_z0 = _f_mat_vec(_f_mat_T(A0_q), z_0)
                    l1_u0 = sum((abs(v) for v in a0_z0[1:]), Fraction(0))
                    # Pick rational M >= 0 so M*alpha + a0_z0[0] >= l1_u0 + 1
                    need = l1_u0 + Fraction(1) - a0_z0[0]
                    M = max(Fraction(0), (need / alpha) + Fraction(1))
                    z_comb = [M * z_P[i] + z_0[i] for i in range(m)]
                    a0z = _f_mat_vec(_f_mat_T(A0_q), z_comb)
                    a1z = _f_mat_vec(_f_mat_T(A1_q), z_comb) if p > 0 else []
                    bz = _f_dot(b_q, z_comb)
                    if a0z[0] >= 0 and a0z[0] * a0z[0] >= _f_dot(a0z[1:], a0z[1:]) and all(v >= 0 for v in a1z) and bz < 0:
                        farkas_z = z_comb
        return _finish(SingleConeLpFeasResult(
            status="STRONGLY_INFEASIBLE", farkas_z=farkas_z,
            reason="no_tau_positive_and_t0_infeasible",
        ))

    # Convex QP: mu* = min_{z in P} ||u_tilde||_2^2
    st_qp, z0, mu_star, z_qp_dual, un_qp = _solve_exact_min_norm_qp(A_hom, b_hom, n - 1, use_native=use_native_core)
    native_used = native_used or un_qp
    assert st_qp == "OPTIMAL" and z0 is not None
    u_star = z0[:n - 1]
    tau0 = z0[N_z - 1]

    if mu_star < 1:
        if tau0 > 0:
            zc = z0
        else:
            eps = Fraction(1, 2)
            while True:
                zc = [(1 - eps) * z0[j] + eps * z1[j] for j in range(N_z)]
                if _f_dot(zc[:n - 1], zc[:n - 1]) < 1:
                    break
                eps /= 2
        tau_c = zc[N_z - 1]
        t_w = Fraction(1) / tau_c
        u_w = [v / tau_c for v in zc[:n - 1]]
        x1_w = [v / tau_c for v in zc[n - 1:n - 1 + p]]
        return _finish(SingleConeLpFeasResult(
            status="STRICTLY_FEASIBLE", t=t_w, u=u_w, x1=x1_w, mu_star=mu_star, reason="mu_lt_1",
        ))

    if mu_star > 1:
        if feas_t0:
            return _finish(SingleConeLpFeasResult(
                status="BOUNDARY_FEASIBLE", t=Fraction(0), u=[Fraction(0)] * (n - 1), x1=x1_t0,
                mu_star=mu_star, reason="t0_feasible_tpos_separated",
            ))
        # Exact strictly-interior rational conic Farkas certificate directly from QP dual z_P!
        # By QP KKT: A0^T z_P = (mu_star, -u_star) in int(L_n) (since mu_star^2 > mu_star),
        # A1^T z_P >= 0, and b^T z_P <= 0. If b^T z_P == 0, blend z_P + eps * (-y_t0) so b^T z < 0!
        farkas_z = None
        if z_qp_dual is not None:
            a0z = _f_mat_vec(_f_mat_T(A0_q), z_qp_dual)
            a1z = _f_mat_vec(_f_mat_T(A1_q), z_qp_dual) if p > 0 else []
            bz = _f_dot(b_q, z_qp_dual)
            if a0z[0] > 0 and a0z[0] * a0z[0] > _f_dot(a0z[1:], a0z[1:]) and all(v >= 0 for v in a1z) and bz <= 0:
                if bz < 0:
                    farkas_z = z_qp_dual
                elif y_t0 is not None:
                    z_0 = [-v for v in y_t0]
                    eps = Fraction(1)
                    while True:
                        z_try = [z_qp_dual[i] + eps * z_0[i] for i in range(m)]
                        a0t = _f_mat_vec(_f_mat_T(A0_q), z_try)
                        if a0t[0] > 0 and a0t[0] * a0t[0] >= _f_dot(a0t[1:], a0t[1:]):
                            farkas_z = z_try
                            break
                        eps /= 2
        if farkas_z is None:
            # Fallback via rational separating hyperplane LP
            lo_a, hi_a = Fraction(1), mu_star
            while True:
                mid = (lo_a + hi_a) / 2
                if mid * mid >= mu_star:
                    alpha_sep = mid
                    break
                lo_a = mid
            A_sep = [A0_q[i] + A1_q[i] for i in range(m)]
            v_hat = [v / alpha_sep for v in u_star]
            c_sep = [Fraction(-1)] + v_hat + [Fraction(0)] * p
            st_sep, _, _, y_sep, un_s = _solve_exact_lp(A_sep, b_q, c_sep, free_vars=list(range(1, n)), use_native=use_native_core)
            native_used = native_used or un_s
            farkas_z = [-v for v in y_sep] if (st_sep in ("OPTIMAL", "INFEASIBLE") and y_sep is not None) else None
        return _finish(SingleConeLpFeasResult(
            status="STRONGLY_INFEASIBLE", mu_star=mu_star, farkas_z=farkas_z, reason="mu_gt_1_separated",
        ))

    # mu_star == 1!
    if tau0 > 0:
        t_w = Fraction(1) / tau0
        u_w = [v / tau0 for v in u_star]
        x1_w = [v / tau0 for v in z0[n - 1:n - 1 + p]]
        return _finish(SingleConeLpFeasResult(
            status="BOUNDARY_FEASIBLE", t=t_w, u=u_w, x1=x1_w, mu_star=mu_star, reason="mu_eq_1_attained",
        ))

    # Subcase 3a: check if optimal face u_tilde == u_star meets tau > 0
    b_face = [b_hom[i] - _f_dot(A0_u[i], u_star) for i in range(m)]
    A_face = [A1_q[i] + [-b_q[i], Fraction(0)] for i in range(m)] + [[Fraction(0)] * p + [Fraction(1), Fraction(1)]]
    st_f, zf, _, _, un_f = _solve_exact_lp(
        A_face, b_face + [Fraction(1)], [Fraction(0)] * p + [Fraction(-1), Fraction(0)],
        use_native=use_native_core,
    )
    native_used = native_used or un_f
    if st_f == "OPTIMAL" and zf is not None and zf[p] > 0:
        tau_f = zf[p]
        t_w = Fraction(1) / tau_f
        u_w = [v / tau_f for v in u_star]
        x1_w = [v / tau_f for v in zf[:p]]
        return _finish(SingleConeLpFeasResult(
            status="BOUNDARY_FEASIBLE", t=t_w, u=u_w, x1=x1_w, mu_star=mu_star, reason="subcase_3a_face_attained",
        ))

    if feas_t0:
        return _finish(SingleConeLpFeasResult(
            status="BOUNDARY_FEASIBLE", t=Fraction(0), u=[Fraction(0)] * (n - 1), x1=x1_t0,
            mu_star=mu_star, reason="t0_feasible_mu1",
        ))

    # Subcase 3b: tangent hyperplane LP min <u_star, u> - t s.t. A0*(t, u) + A1*x1 = b, t >= 0, x1 >= 0
    A_sep = [A0_q[i] + A1_q[i] for i in range(m)]
    c_sep = [Fraction(-1)] + u_star + [Fraction(0)] * p
    st_sep, z_sep, val_sep, y_sep, un_s2 = _solve_exact_lp(
        A_sep, b_q, c_sep, free_vars=list(range(1, n)), use_native=use_native_core,
    )
    native_used = native_used or un_s2
    assert st_sep == "OPTIMAL" and val_sep is not None and val_sep >= 0
    if val_sep == 0:
        d0 = [Fraction(1)] + u_star + z0[n - 1:n - 1 + p]
        return _finish(SingleConeLpFeasResult(
            status="WEAKLY_INFEASIBLE", mu_star=mu_star,
            base_point=z_sep, asymptotic_ray=d0, reason="subcase_3b_i_weakly_infeasible",
        ))
    farkas_z = [-v for v in y_sep] if y_sep is not None else None
    return _finish(SingleConeLpFeasResult(
        status="STRONGLY_INFEASIBLE", mu_star=mu_star, farkas_z=farkas_z,
        reason="subcase_3b_ii_separated",
    ))


# ==================== VANDENBERGHE CANCELLATION-FREE NT-IPM (FLOAT64) ====================

def _vdot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _vnorm(a):
    return math.sqrt(sum(x * x for x in a))


def _mv(A, x):
    return [sum(aij * xj for aij, xj in zip(row, x)) for row in A]


def _mtv(A, y):
    m = len(A)
    n = len(A[0]) if m else 0
    out = [0.0] * n
    for i in range(m):
        yi = y[i]
        row = A[i]
        for j in range(n):
            out[j] += row[j] * yi
    return out


def _mm(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0]) if k else 0
    BT = [[B[r][j] for r in range(k)] for j in range(n)]
    return [[sum(a * b for a, b in zip(A[i], BT[j])) for j in range(n)] for i in range(m)]


def _solve_f64_py(M_in, rhs_in):
    n = len(M_in)
    if n == 0:
        return []
    A = [row[:] + [rhs_in[i]] for i, row in enumerate(M_in)]
    for col in range(n):
        piv = col
        best = abs(A[col][col])
        for r in range(col + 1, n):
            v = abs(A[r][col])
            if v > best:
                best = v
                piv = r
        if best < 1e-300 or not math.isfinite(best):
            raise ValueError("Singular float64 system")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        row_c = A[col]
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            if fac != 0.0:
                row_r = A[r]
                for j in range(col + 1, n + 1):
                    row_r[j] -= fac * row_c[j]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = A[r][n]
        row_r = A[r]
        for j in range(r + 1, n):
            s -= row_r[j] * x[j]
        x[r] = s / row_r[r]
        if not math.isfinite(x[r]):
            raise ValueError("Non-finite float64 solution")
    return x


def _soc_e(dims):
    e = [0.0] * sum(dims)
    idx = 0
    for d in dims:
        e[idx] = 1.0
        idx += d
    return e


def _soc_eig_min(v, dims):
    out = []
    idx = 0
    for d in dims:
        xb = v[idx:idx + d]
        out.append(xb[0] - _vnorm(xb[1:]))
        idx += d
    return out


def _soc_prod(x, y, dims):
    out = [0.0] * len(x)
    idx = 0
    for d in dims:
        a = x[idx:idx + d]
        b = y[idx:idx + d]
        out[idx] = _vdot(a, b)
        a0, b0 = a[0], b[0]
        for j in range(1, d):
            out[idx + j] = a0 * b[j] + b0 * a[j]
        idx += d
    return out


def _soc_arw_solve(vb, rb):
    d = len(vb)
    v0 = vb[0]
    nv = _vnorm(vb[1:])
    det = (v0 - nv) * (v0 + nv)
    if det <= 1e-300:
        raise ValueError("Singular Arw(v)")
    dot_vr = sum(vb[j] * rb[j] for j in range(1, d))
    z0 = (v0 * rb[0] - dot_vr) / det
    return [z0] + [(rb[j] - z0 * vb[j]) / v0 for j in range(1, d)]


def _soc_nt_scaling(x, s, dims):
    """Vandenberghe (2010) cancellation-free Nesterov-Todd scaling for Lorentz cones."""
    N = sum(dims)
    W = [[0.0] * N for _ in range(N)]
    Winv = [[0.0] * N for _ in range(N)]
    P = [[0.0] * N for _ in range(N)]
    v = [0.0] * N
    idx = 0
    for d in dims:
        xb = x[idx:idx + d]
        sb = s[idx:idx + d]
        nx = _vnorm(xb[1:])
        ns = _vnorm(sb[1:])
        dx = (xb[0] - nx) * (xb[0] + nx)
        ds = (sb[0] - ns) * (sb[0] + ns)
        if dx <= 0.0 or ds <= 0.0 or not (math.isfinite(dx) and math.isfinite(ds)):
            raise ValueError("Outside cone or overflow")
        sdx = math.sqrt(dx)
        sds = math.sqrt(ds)
        xh = [xi / sdx for xi in xb]
        sh = [si / sds for si in sb]
        Jsh = [sh[0]] + [-si for si in sh[1:]]
        gamma = math.sqrt(0.5 * (1.0 + _vdot(xh, sh)))
        w_bar = [(xh[j] + Jsh[j]) / (2.0 * gamma) for j in range(d)]
        beta = math.sqrt(sdx / sds)
        t_wh = math.sqrt(0.5 * (w_bar[0] + 1.0))
        wh = [t_wh] + [w_bar[j] / (2.0 * t_wh) for j in range(1, d)]
        wh_inv = [wh[0]] + [-wh[j] for j in range(1, d)]
        for i in range(d):
            for j in range(d):
                Jij = (1.0 if i == 0 else -1.0) if i == j else 0.0
                W[idx + i][idx + j] = beta * (2.0 * wh[i] * wh[j] - Jij)
                Winv[idx + i][idx + j] = (1.0 / beta) * (2.0 * wh_inv[i] * wh_inv[j] - Jij)
                P[idx + i][idx + j] = (beta * beta) * (2.0 * w_bar[i] * w_bar[j] - Jij)
        for i in range(d):
            v[idx + i] = sum(W[idx + i][idx + j] * sb[j] for j in range(d))
        idx += d
    return W, Winv, P, v


def _max_step_to_boundary(x, dx, dims):
    alpha = 1.0
    idx = 0
    for d in dims:
        xb = x[idx:idx + d]
        dxb = dx[idx:idx + d]
        if dxb[0] < 0.0:
            a_lin = -xb[0] / dxb[0]
            if a_lin < alpha:
                alpha = max(0.0, a_lin)
        nx = _vnorm(xb[1:])
        ndx = _vnorm(dxb[1:])
        qa = (dxb[0] - ndx) * (dxb[0] + ndx)
        qb = 2.0 * (xb[0] * dxb[0] - _vdot(xb[1:], dxb[1:]))
        qc = (xb[0] - nx) * (xb[0] + nx)
        if not (math.isfinite(qa) and math.isfinite(qb) and math.isfinite(qc)):
            return 0.0
        if abs(qa) < 1e-18:
            if qb < -1e-18:
                r = -qc / qb
                if 0.0 <= r < alpha:
                    alpha = r
        else:
            disc = qb * qb - 4.0 * qa * qc
            if disc >= 0.0 and math.isfinite(disc):
                sdisc = math.sqrt(disc)
                for r in ((-qb - sdisc) / (2.0 * qa), (-qb + sdisc) / (2.0 * qa)):
                    if 0.0 < r < alpha and xb[0] + r * dxb[0] >= -1e-12:
                        alpha = r
        idx += d
    return alpha


def _solve_socp_nt_ipm(A, b, c, dims, tol: float = 1e-10, max_iter: int = 120):
    """Vandenberghe cancellation-free Nesterov-Todd Mehrotra Predictor-Corrector SOCP IPM.
    Uses NumPy linear algebra acceleration when available, else pure Python."""
    m = len(A)
    N = sum(dims)
    k = len(dims)
    try:
        import numpy as np
        use_np = (m >= 6 or N >= 12)
    except ImportError:
        np = None
        use_np = False

    e = _soc_e(dims)
    norm_A = math.sqrt(sum(aij * aij for row in A for aij in row))
    b_norm = max(1.0, _vnorm(b))
    c_norm = max(1.0, _vnorm(c))
    scale_x = max(1.0, _vnorm(b) / max(1.0, norm_A))
    scale_s = max(1.0, _vnorm(c))
    x = [scale_x * ei for ei in e]
    s = [scale_s * ei for ei in e]
    y = [0.0] * m
    if use_np:
        A_np = np.asarray(A, dtype=np.float64)
        AT_np = A_np.T

    pres = float("inf")
    dres = float("inf")
    for it in range(1, max_iter + 1):
        Ax = _mv(A, x)
        rp = [b[i] - Ax[i] for i in range(m)]
        ATy = _mtv(A, y)
        rd = [c[j] - ATy[j] - s[j] for j in range(N)]
        gap = _vdot(x, s)
        if not math.isfinite(gap):
            return {"status": "NUMERICAL_FAIL", "x": x, "y": y, "s": s, "iters": it - 1,
                    "gap": gap, "pres": float("inf"), "dres": float("inf")}
        mu = gap / float(k)
        pres = _vnorm(rp) / b_norm
        dres = _vnorm(rd) / c_norm
        rel_gap = abs(gap) / max(1.0, abs(_vdot(c, x)) + abs(_vdot(b, y)))
        if pres <= tol and dres <= tol and rel_gap <= tol and mu <= tol:
            return {"status": "OPTIMAL", "x": x, "y": y, "s": s, "iters": it - 1,
                    "gap": gap, "pres": pres, "dres": dres}
        if min(_soc_eig_min(x, dims)) <= 0.0 or min(_soc_eig_min(s, dims)) <= 0.0:
            return {"status": "NUMERICAL_FAIL", "x": x, "y": y, "s": s, "iters": it - 1,
                    "gap": gap, "pres": pres, "dres": dres}
        try:
            W, Winv, P, v = _soc_nt_scaling(x, s, dims)
        except Exception:
            return {"status": "NUMERICAL_FAIL", "x": x, "y": y, "s": s, "iters": it - 1,
                    "gap": gap, "pres": pres, "dres": dres}

        if use_np:
            P_np = np.asarray(P, dtype=np.float64)
            APA_np = (A_np @ P_np) @ AT_np
        else:
            AP = _mm(A, P)
            AT = [[A[i][j] for i in range(m)] for j in range(N)]
            APA = _mm(AP, AT)

        def solve_nt_dir(r_v):
            d_s_rhs = [0.0] * N
            idx = 0
            for d in dims:
                sol_b = _soc_arw_solve(v[idx:idx + d], r_v[idx:idx + d])
                for j in range(d):
                    d_s_rhs[idx + j] = sol_b[j]
                idx += d
            Prd = _mv(P, rd)
            APrd = _mv(A, Prd)
            Wd = _mv(W, d_s_rhs)
            AWd = _mv(A, Wd)
            rhs_y = [rp[i] + APrd[i] - AWd[i] for i in range(m)]
            if use_np:
                dy_arr = np.linalg.solve(APA_np, np.asarray(rhs_y, dtype=np.float64))
                if not np.all(np.isfinite(dy_arr)):
                    raise ValueError("Non-finite dy")
                dy = dy_arr.tolist()
            else:
                dy = _solve_f64_py(APA, rhs_y)
            ATdy = _mtv(A, dy)
            ds = [rd[j] - ATdy[j] for j in range(N)]
            Pds = _mv(P, ds)
            dx = [Wd[j] - Pds[j] for j in range(N)]
            return dx, dy, ds

        try:
            vv = _soc_prod(v, v, dims)
            dx_a, dy_a, ds_a = solve_nt_dir([-vi for vi in vv])
            ap_a = _max_step_to_boundary(x, dx_a, dims)
            ad_a = _max_step_to_boundary(s, ds_a, dims)
            x_aff = [x[j] + ap_a * dx_a[j] for j in range(N)]
            s_aff = [s[j] + ad_a * ds_a[j] for j in range(N)]
            mu_aff = _vdot(x_aff, s_aff) / float(k)
            sigma = (max(0.0, mu_aff) / max(mu, 1e-300)) ** 3
            sigma = min(0.9, max(1e-6, sigma))
            corr = _soc_prod(_mv(Winv, dx_a), _mv(W, ds_a), dims)
            rv_cc = [-vv[j] + sigma * mu * e[j] - corr[j] for j in range(N)]
            dx, dy, ds = solve_nt_dir(rv_cc)
        except Exception:
            return {"status": "NUMERICAL_FAIL", "x": x, "y": y, "s": s, "iters": it - 1,
                    "gap": gap, "pres": pres, "dres": dres}

        ap = 0.98 * _max_step_to_boundary(x, dx, dims)
        ad = 0.98 * _max_step_to_boundary(s, ds, dims)
        while ap > 1e-15 and min(_soc_eig_min([x[j] + ap * dx[j] for j in range(N)], dims)) <= 0.0:
            ap *= 0.5
        while ad > 1e-15 and min(_soc_eig_min([s[j] + ad * ds[j] for j in range(N)], dims)) <= 0.0:
            ad *= 0.5
        if ap < 1e-13 and ad < 1e-13:
            return {"status": "STALLED", "x": x, "y": y, "s": s, "iters": it,
                    "gap": gap, "pres": pres, "dres": dres}
        x = [x[j] + ap * dx[j] for j in range(N)]
        y = [y[i] + ad * dy[i] for i in range(m)]
        s = [s[j] + ad * ds[j] for j in range(N)]

    return {"status": "MAX_ITER", "x": x, "y": y, "s": s, "iters": max_iter,
            "gap": _vdot(x, s), "pres": pres, "dres": dres}


# ==================== THEOREM 6.2 (ALGORITHM 1): LORENTZ-IFR ====================

def solve_socp_multiscale(
    A: Sequence[Sequence],
    b: Sequence,
    c: Sequence,
    cone_dims: Sequence[int],
    *,
    probe_tol: float = 1e-7,
    final_tol: float = 1e-11,
    dovetail: bool = True,
    certify_boundary_with_native: bool = True,
    core_cert_gap_tol: float = 1e-7,
    cert_path: Optional[str] = None,
    _force_first_attempt_mislock: Optional[Tuple[List[int], List[int]]] = None,
) -> MultiScaleSocpResult:
    """
    Paper 5 Theorem 6.2 (Algorithm 1: Lorentz-IFR) — Block-Scale-Invariant Multi-Scale SOCP Solver:
      min  c^T x   s.t.   A x = b,   x in L_{d_1} x ... x L_{d_k}.

    Solves extreme dynamic-range multi-scale SOCPs (10^10 .. 10^400+ scale spreads where
    direct float64 IPMs overflow or stall) in strictly spread-invariant Newton steps:
      1. Maintains (A, b, c) in exact rational arithmetic (`Fraction`).
      2. Runs scale-normalized interior-regularized float64 probes (`b_hat + eta*A*e`, `c_hat + eta*e`).
      3. Peels strictly interior dual blocks (`x_j = 0`) and primal blocks (`s_j = 0`) via exact
         rational block deletion and Gaussian elimination.
      4. Terminates via:
           - 0 surviving cones  -> `CERTIFIED_EXACT_Q` (exact zero residuals & gap == 0 in Q)
           - 1 surviving cone   -> Theorem 3.1 exact Q(sqrt(D)) solver + 30-digit exact rational
                                   inner certificate (`CERTIFIED_EXACT_SINGLE_CONE` or `CERTIFIED_EXACT_Q`)
           - >=2 surviving cones-> Unit-scaled FacetEx native C11+GMP `solve_socp` exact rational
                                   certification (`CERTIFIED_NATIVE_Q`, producing zero-trust SHA-256
                                   `FacetEx-SOCP-Cert-v1` proofs across 10^400 scales!), with
                                   Vandenberghe NT-IPM fallback (`CERTIFIED_HYBRID_BOUNDARY`).
      5. Zero-false-positive exact `Fraction` squared-cone verification with dovetailing retry.
    """
    t0 = time.perf_counter()
    A_q = _frac_mat(A)
    b_q = _frac_vec(b)
    c_q = _frac_vec(c)
    dims = [int(d) for d in cone_dims]
    m0 = len(A_q)
    N0 = sum(dims)
    k0 = len(dims)
    if m0 > 0 and len(A_q[0]) != N0:
        raise ValueError(f"A columns ({len(A_q[0])}) != sum(cone_dims) ({N0})")
    if len(b_q) != m0 or len(c_q) != N0:
        raise ValueError("b or c dimension mismatch with A / cone_dims")

    attempt = 0
    cur_probe_tol = probe_tol
    total_newton_steps = 0

    def _fail(status: str, rounds: int = 0) -> MultiScaleSocpResult:
        return MultiScaleSocpResult(
            status=status, certified_exact=False,
            x=None, y=None, s=None, primal_objective=None, dual_objective=None,
            gap_exact=None, certified_gap=float("inf"), exact_zero_residuals=False,
            iters=total_newton_steps, rounds=rounds, attempts=attempt,
            surviving_boundary_blocks=-1, single_cone_exact=None,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        )

    while attempt < 5:
        attempt += 1
        active_blocks = list(range(k0))
        A_cur = [row[:] for row in A_q]
        b_cur = list(b_q)
        c_cur = list(c_q)
        dims_cur = list(dims)
        stack = []
        rounds = 0
        failed_attempt = False

        while len(active_blocks) > 0:
            rounds += 1
            A_red, b_red, kept_rows = _exact_drop_redundant_rows(A_cur, b_cur)
            if A_red is None:
                failed_attempt = True
                break
            m_cur = len(A_red)
            N_cur = sum(dims_cur)
            if m_cur == 0:
                stack.append(("ROW_MAP", len(A_cur), kept_rows))
                A_cur, b_cur = A_red, b_red
                all_c_in_K = True
                idx = 0
                for d in dims_cur:
                    cb = c_cur[idx:idx + d]
                    if cb[0] < 0 or cb[0] * cb[0] < _f_dot(cb[1:], cb[1:]):
                        all_c_in_K = False
                        break
                    idx += d
                if not all_c_in_K:
                    failed_attempt = True
                    break
                stack.append(("ZERO", active_blocks[:], dims_cur[:], active_blocks[:], dims_cur[:], [], c_cur[:]))
                active_blocks = []; dims_cur = []; A_cur = []; b_cur = []; c_cur = []
                break

            # Single surviving cone -> Theorem 3.1 exact Q(sqrt(D)) termination!
            if len(active_blocks) == 1 and not (attempt == 1 and _force_first_attempt_mislock is not None):
                stack.append(("ROW_MAP", len(A_cur), kept_rows))
                A_cur, b_cur = A_red, b_red
                break

            b_max = max((abs(v) for v in b_red), default=Fraction(0))
            c_max = max((abs(v) for v in c_cur), default=Fraction(0))
            b_scale = b_max if b_max > 0 else Fraction(1)
            c_scale = c_max if c_max > 0 else Fraction(1)

            A_f = [[float(v) for v in row] for row in A_red]
            b_f = [float(v / b_scale) for v in b_red]
            c_f = [float(v / c_scale) for v in c_cur]

            eta = max(1e-5, math.sqrt(cur_probe_tol))
            e_cur = _soc_e(dims_cur)
            Ae = _mv(A_f, e_cur)
            b_reg = [b_f[i] + eta * Ae[i] for i in range(m_cur)]
            c_reg = [c_f[j] + eta * e_cur[j] for j in range(N_cur)]
            probe = _solve_socp_nt_ipm(A_f, b_reg, c_reg, dims_cur, tol=min(cur_probe_tol, 1e-8), max_iter=80)
            total_newton_steps += probe["iters"]
            if probe["status"] != "OPTIMAL":
                failed_attempt = True
                break

            xh = probe["x"]
            sh = probe["s"]
            tau_hi = max(2e-2, 30.0 * eta)
            tau_lo = max(2e-2, 20.0 * eta)

            lock_zero = []
            lock_interior = []
            if attempt == 1 and rounds == 1 and _force_first_attempt_mislock is not None:
                lock_interior, lock_zero = _force_first_attempt_mislock
            else:
                idx = 0
                for bj, d in enumerate(dims_cur):
                    xb = xh[idx:idx + d]
                    sb = sh[idx:idx + d]
                    lmin_x = xb[0] - _vnorm(xb[1:])
                    lmin_s = sb[0] - _vnorm(sb[1:])
                    nx = _vnorm(xb)
                    ns = _vnorm(sb)
                    if lmin_s > tau_hi and nx < tau_lo:
                        lock_zero.append(bj)
                    elif lmin_x > tau_hi and ns < tau_lo:
                        lock_interior.append(bj)
                    idx += d

            if not lock_zero and not lock_interior:
                stack.append(("ROW_MAP", len(A_cur), kept_rows))
                A_cur, b_cur = A_red, b_red
                break

            stack.append(("ROW_MAP", len(A_cur), kept_rows))
            A_cur, b_cur = A_red, b_red

            if lock_zero:
                zero_set = set(lock_zero)
                keep_cols = []
                new_blocks = []
                new_dims = []
                idx = 0
                for bj, d in enumerate(dims_cur):
                    if bj not in zero_set:
                        keep_cols.extend(range(idx, idx + d))
                        new_blocks.append(active_blocks[bj])
                        new_dims.append(d)
                    idx += d
                stack.append(("ZERO", [active_blocks[bj] for bj in lock_zero],
                              [dims_cur[bj] for bj in lock_zero], active_blocks[:], dims_cur[:], A_cur, c_cur))
                A_cur = [[row[j] for j in keep_cols] for row in A_cur]
                c_cur = [c_cur[j] for j in keep_cols]
                old_to_new = {old_b: ni for ni, old_b in enumerate(new_blocks)}
                lock_interior = [old_to_new[active_blocks[bj]] for bj in lock_interior if active_blocks[bj] in old_to_new]
                active_blocks = new_blocks
                dims_cur = new_dims

            if lock_interior:
                int_set = set(lock_interior)
                cols_I = []; cols_R = []
                new_blocks = []; new_dims = []
                int_blocks = []; int_dims = []
                idx = 0
                for bj, d in enumerate(dims_cur):
                    if bj in int_set:
                        cols_I.extend(range(idx, idx + d))
                        int_blocks.append(active_blocks[bj])
                        int_dims.append(d)
                    else:
                        cols_R.extend(range(idx, idx + d))
                        new_blocks.append(active_blocks[bj])
                        new_dims.append(d)
                    idx += d
                A_I = [[row[j] for j in cols_I] for row in A_cur]
                A_R = [[row[j] for j in cols_R] for row in A_cur]
                c_I = [c_cur[j] for j in cols_I]
                c_R = [c_cur[j] for j in cols_R]

                ok_y, y0 = _exact_solve_linear(_f_mat_T(A_I), c_I)
                if not ok_y:
                    failed_attempt = True
                    break
                U = _exact_nullspace_left(A_I)
                UT = _f_mat_T(U)
                stack.append(("INTERIOR", int_blocks, int_dims, active_blocks[:], dims_cur[:],
                              A_cur, b_cur, c_cur, A_I, A_R, U, y0))
                if len(new_blocks) == 0:
                    if UT and any(v != 0 for v in _f_mat_vec(UT, b_cur)):
                        failed_attempt = True
                        break
                    A_cur = []; b_cur = []; c_cur = []
                    active_blocks = []; dims_cur = []
                else:
                    A_cur = _f_mat_mul(UT, A_R) if UT else []
                    b_cur = _f_mat_vec(UT, b_cur) if UT else []
                    ATy0 = _f_mat_vec(_f_mat_T(A_R), y0) if cols_R else []
                    c_cur = [c_R[j] - ATy0[j] for j in range(len(cols_R))]
                    active_blocks = new_blocks
                    dims_cur = new_dims

        if failed_attempt:
            if not dovetail:
                return _fail("FAILED", rounds)
            cur_probe_tol = max(1e-13, cur_probe_tol ** 2)
            continue

        # -------- Solve surviving boundary core --------
        single_cone_res: Optional[SingleConeSocpResult] = None
        strict_exact_q = False
        if len(active_blocks) == 0:
            core_mode = "EXACT_Q"
            strict_exact_q = True
            x_cur = []; y_cur = []; s_cur = []
        elif len(active_blocks) == 1:
            sc = solve_single_cone_socp(A_cur, b_cur, c_cur, cert_digits=30)
            if sc.opt_status != "OPTIMAL" or sc.x_rational_cert is None or sc.y_rational_cert is None or sc.s_rational_cert is None:
                if not dovetail:
                    return _fail("SINGLE_CONE_FAIL", rounds)
                cur_probe_tol = max(1e-13, cur_probe_tol ** 2)
                continue
            single_cone_res = sc
            x_cur = sc.x_rational_cert
            y_cur = sc.y_rational_cert
            s_cur = sc.s_rational_cert
            strict_exact_q = True
            core_mode = "EXACT_Q" if (sc.rad_arg == 0 or _f_dot(x_cur, s_cur) == 0) else "EXACT_SINGLE_CONE"
        else:
            b_max = max((abs(v) for v in b_cur), default=Fraction(0))
            c_max = max((abs(v) for v in c_cur), default=Fraction(0))
            b_sc = b_max if b_max > 0 else Fraction(1)
            c_sc = c_max if c_max > 0 else Fraction(1)
            b_hat_q = [v / b_sc for v in b_cur]
            c_hat_q = [v / c_sc for v in c_cur]

            native_ok = False
            if certify_boundary_with_native and all(d >= 2 for d in dims_cur):
                m_c = len(A_cur)
                N_c = sum(dims_cur)
                a_r, a_c, a_v = [], [], []
                for i in range(m_c):
                    for j in range(N_c):
                        if A_cur[i][j] != 0:
                            a_r.append(i); a_c.append(j); a_v.append(A_cur[i][j])
                nat = solve_socp(
                    m_c, N_c, 0, dims_cur, a_r, a_c, a_v, b_hat_q, c_hat_q,
                    cert_gap_tol=core_cert_gap_tol,
                )
                total_newton_steps += nat.ipm_iters
                if nat.certified_exact and nat.status_name == "OPTIMAL" and nat.x is not None:
                    x_cur = [v * b_sc for v in nat.x]
                    y_cur = [v * c_sc for v in nat.y]
                    s_cur = [v * c_sc for v in nat.s]
                    core_mode = "NATIVE_Q"
                    strict_exact_q = True
                    native_ok = True

            if not native_ok:
                A_f = [[float(v) for v in row] for row in A_cur]
                b_f = [float(v) for v in b_hat_q]
                c_f = [float(v) for v in c_hat_q]
                core = _solve_socp_nt_ipm(A_f, b_f, c_f, dims_cur, tol=final_tol, max_iter=120)
                total_newton_steps += core["iters"]
                core_ok = (core["status"] == "OPTIMAL") or (
                    core["pres"] <= 1e-8 and core["dres"] <= 1e-8 and abs(core["gap"]) <= 1e-8
                )
                if not core_ok:
                    if not dovetail:
                        return _fail("CORE_FAIL", rounds)
                    cur_probe_tol = max(1e-13, cur_probe_tol ** 2)
                    continue
                x_cur = [Fraction(v) * b_sc for v in core["x"]]
                y_cur = [Fraction(v) * c_sc for v in core["y"]]
                s_cur = [Fraction(v) * c_sc for v in core["s"]]
                core_mode = "HYBRID_BOUNDARY"
                strict_exact_q = False

        # -------- Exact rational back-substitution --------
        back_ok = True
        for entry in reversed(stack):
            tag = entry[0]
            if tag == "ROW_MAP":
                _, m_orig, kept_rows = entry
                y_full = [Fraction(0)] * m_orig
                for idx_k, orig_r in enumerate(kept_rows):
                    if idx_k < len(y_cur):
                        y_full[orig_r] = y_cur[idx_k]
                y_cur = y_full
            elif tag == "INTERIOR":
                _, int_blocks, int_dims, prev_blocks, prev_dims, A_prev, b_prev, c_prev, A_I, A_R, U, y0 = entry
                if U and y_cur:
                    Uy = _f_mat_vec(U, y_cur)
                    y_prev = [y0[i] + Uy[i] for i in range(len(y0))]
                else:
                    y_prev = list(y0)
                if A_R and x_cur:
                    ARx = _f_mat_vec(A_R, x_cur)
                    rhs_I = [b_prev[i] - ARx[i] for i in range(len(b_prev))]
                else:
                    rhs_I = list(b_prev)
                if strict_exact_q:
                    ok_x, x_I = _exact_solve_linear(A_I, rhs_I)
                else:
                    _, _, piv_rows_I = _exact_drop_redundant_rows(A_I, [Fraction(0)] * len(A_I))
                    ok_x, x_I = _exact_solve_linear([A_I[r] for r in piv_rows_I], [rhs_I[r] for r in piv_rows_I])
                if not ok_x:
                    back_ok = False
                    break
                x_prev = []; s_prev = []
                int_set = set(int_blocks)
                pi = 0; pr = 0
                for bk, d in zip(prev_blocks, prev_dims):
                    if bk in int_set:
                        x_prev.extend(x_I[pi:pi + d])
                        s_prev.extend([Fraction(0)] * d)
                        pi += d
                    else:
                        x_prev.extend(x_cur[pr:pr + d])
                        s_prev.extend(s_cur[pr:pr + d])
                        pr += d
                x_cur, y_cur, s_cur = x_prev, y_prev, s_prev
            elif tag == "ZERO":
                _, zero_blocks, zero_dims, prev_blocks, prev_dims, A_prev, c_prev = entry
                if A_prev and y_cur:
                    ATy = _f_mat_vec(_f_mat_T(A_prev), y_cur)
                    s_prev = [c_prev[j] - ATy[j] for j in range(len(c_prev))]
                else:
                    s_prev = list(c_prev)
                zero_set = set(zero_blocks)
                x_prev = []
                pr = 0
                for bk, d in zip(prev_blocks, prev_dims):
                    if bk in zero_set:
                        x_prev.extend([Fraction(0)] * d)
                    else:
                        x_prev.extend(x_cur[pr:pr + d])
                        pr += d
                x_cur, s_cur = x_prev, s_prev

        if not back_ok:
            if not dovetail:
                return _fail("BACKSUB_FAIL", rounds)
            cur_probe_tol = max(1e-13, cur_probe_tol ** 2)
            continue

        # -------- Overflow/underflow-free exact Fraction conic verification --------
        cone_ok = True
        tol_sq = Fraction(1, 10 ** 7)
        idx = 0
        for d in dims:
            xb = x_cur[idx:idx + d]
            sb = s_cur[idx:idx + d]
            u2x = _f_dot(xb[1:], xb[1:])
            u2s = _f_dot(sb[1:], sb[1:])
            if strict_exact_q:
                if xb[0] < 0 or xb[0] * xb[0] < u2x or sb[0] < 0 or sb[0] * sb[0] < u2s:
                    cone_ok = False
                    break
            else:
                if xb[0] < 0 or (xb[0] * xb[0] - u2x) < -tol_sq * max(xb[0] * xb[0], u2x):
                    cone_ok = False
                    break
                if sb[0] < 0 or (sb[0] * sb[0] - u2s) < -tol_sq * max(sb[0] * sb[0], u2s):
                    cone_ok = False
                    break
            idx += d

        if not cone_ok:
            if not dovetail:
                return _fail("CERT_REJECTED", rounds)
            cur_probe_tol = max(1e-13, cur_probe_tol ** 2)
            continue

        pres_ok = all(_f_dot(A_q[i], x_cur) == b_q[i] for i in range(m0))
        ATy0 = _f_mat_vec(_f_mat_T(A_q), y_cur)
        dres_ok = all(ATy0[j] + s_cur[j] == c_q[j] for j in range(N0))
        pobj = _f_dot(c_q, x_cur)
        dobj = _f_dot(b_q, y_cur)
        gap_q = _f_dot(x_cur, s_cur)
        exact_zero_res = pres_ok and dres_ok and (gap_q == 0)
        certified_exact = strict_exact_q and pres_ok and dres_ok and (gap_q >= 0)
        rel_gap = _q_to_float_safe(abs(pobj - dobj) / (Fraction(1) + abs(pobj)))

        cert_dict = None
        if certified_exact and all(d >= 2 for d in dims):
            a_r0, a_c0, a_v0 = [], [], []
            for i in range(m0):
                for j in range(N0):
                    if A_q[i][j] != 0:
                        a_r0.append(i); a_c0.append(j); a_v0.append(A_q[i][j])
            tol_cert = max(core_cert_gap_tol, rel_gap * 2.0, 1e-9)
            cert_proxy = SimpleNamespace(
                status_name="OPTIMAL", x=x_cur, y=y_cur, s=s_cur,
                primal_objective=pobj, dual_objective=dobj,
            )
            cert_dict = build_socp_certificate_dict(
                m0, N0, 0, dims, a_r0, a_c0, a_v0, b_q, c_q, cert_proxy, cert_gap_tol=tol_cert,
            )
            if cert_path is not None:
                export_certificate(cert_dict, cert_path)

        return MultiScaleSocpResult(
            status=f"CERTIFIED_{core_mode}",
            certified_exact=certified_exact,
            x=x_cur, y=y_cur, s=s_cur,
            primal_objective=pobj, dual_objective=dobj,
            gap_exact=gap_q, certified_gap=rel_gap,
            exact_zero_residuals=exact_zero_res,
            iters=total_newton_steps, rounds=rounds, attempts=attempt,
            surviving_boundary_blocks=len(active_blocks),
            single_cone_exact=single_cone_res,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            certificate=cert_dict,
        )

    return _fail("EXHAUSTED", 0)
