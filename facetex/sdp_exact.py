"""
FacetEx v4.0 — Exact Real-RAM Semidefinite Programming (SDP), Sum-of-Squares (SOS)
& Scale-Invariant Matrix Facial Reduction (`SDP-IFR`).

Implements the exact zero-square-root SDP algorithms and zero-trust certification
machinery from Paper 6:
  K. Henry, "The Algebraic and Geometric Frontier of Real-RAM Semidefinite Programming:
  Single-Cone Galois Obstructions, Failure of PSD Stewart-Todd Finiteness, and
  Scale-Invariant Matrix Facial Reduction", Zenodo (2026), DOI: 10.5281/zenodo.25131088.

Public API:
  - `certify_psd_ldl(X) -> PsdCertResult`
      Exact O(n^3) zero-square-root rational symmetric pivoted congruence
      P^T X P = L diag(D) L^T deciding X >= 0 / X > 0 with exact rational
      kernel/range bases or explicit rational witness v^T X v < 0.
  - `certify_sdp_dual_bound(A_blocks, b, C_blocks, ...) -> SdpCertResult`
      Solves a multi-block SDP (using pure-Python NT-IPM or user hints) and
      automatically rounds/projects dual multipliers y into exact Q such that
      S_j = C_j - sum_i y_i A_{i,j} >= 0 is certified by exact zero-sqrt LDL^T,
      producing a 100% rigorous zero-floating-point-error lower bound p* >= b^T y
      (and optional two-sided interval [b^T y, <C, X>] or exact gap=0 optimality!)
      with a SHA-256 `FacetEx-SDP-Cert-v1` proof certificate.
  - `certify_sdp_fr_chain(A_mats, b, C, fr_ys, ...) -> SdpFrCertResult`
      Exact zero-square-root verification of arbitrary singularity-degree
      d_sing <= n-1 facial-reduction / Ramana extended-dual chains (resolving
      Pataki positive-duality-gap and weakly infeasible SDPs where float64 fails).
  - `solve_sdp_multiscale(A_blocks, b, C_blocks, ...) -> MultiScaleSdpResult`
      Algorithm 1 (`SDP-IFR`): Scale-invariant multi-block SDP facial reduction
      across 10^10..10^400+ dynamic ranges with exact LDL^T certification & dovetailing.
  - `certify_sos_polynomial(poly_dict, var_names, monomials, ...) -> SosCertResult`
      Exact rational Sum-of-Squares (SOS) global polynomial lower-bound certifier:
      computes an exact rational PSD Gram matrix Q (Peyrl-Parrilo affine projection
      + exact zero-sqrt LDL^T factorization P^T Q P = L diag(D) L^T) yielding an
      explicit human-readable identity p(x) - gamma == sum_k d_k * q_k(x)^2
      (d_k in Q_{>0}, q_k in Q[x]), verified term-by-term over Q and exported as a
      SHA-256 `FacetEx-SOS-Cert-v1` proof certificate!
"""

from __future__ import annotations
from dataclasses import dataclass, field
from fractions import Fraction
import math
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .verify import (
    build_sdp_certificate_dict,
    build_sos_certificate_dict,
    export_certificate,
)


# =============================================================================
# 1. Exact Rational Matrix & Linear Algebra Core (Zero External Dependencies)
# =============================================================================

def _to_frac(v: Any, max_denom: Optional[int] = None) -> Fraction:
    if isinstance(v, Fraction):
        return v.limit_denominator(max_denom) if max_denom else v
    if isinstance(v, bool):
        return Fraction(int(v))
    if isinstance(v, int):
        return Fraction(v)
    if isinstance(v, str):
        f = Fraction(v.strip())
        return f.limit_denominator(max_denom) if max_denom else f
    if hasattr(v, "__index__"):
        return Fraction(int(v))
    f = Fraction(float(v))
    return f.limit_denominator(max_denom if max_denom else 10**12)


def _mat_frac(M: Sequence[Sequence[Any]], max_denom: Optional[int] = None) -> List[List[Fraction]]:
    return [[_to_frac(x, max_denom) for x in row] for row in M]


def _vec_frac(v: Sequence[Any], max_denom: Optional[int] = None) -> List[Fraction]:
    return [_to_frac(x, max_denom) for x in v]


def _mat_zero(m: int, n: int) -> List[List[Fraction]]:
    return [[Fraction(0) for _ in range(n)] for _ in range(m)]


def _mat_eye(n: int) -> List[List[Fraction]]:
    M = _mat_zero(n, n)
    for i in range(n):
        M[i][i] = Fraction(1)
    return M


def _mat_T(A: List[List[Fraction]]) -> List[List[Fraction]]:
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def _mat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    m, k = len(A), len(A[0]) if A else 0
    n = len(B[0]) if B else 0
    C = _mat_zero(m, n)
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(n):
                    b = Bt[j]
                    if b != 0:
                        Ci[j] += a * b
    return C


def _mat_add(A: List[List[Fraction]], B: List[List[Fraction]], scale_b: Fraction = Fraction(1)) -> List[List[Fraction]]:
    return [[A[i][j] + scale_b * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def _mat_vec(A: List[List[Fraction]], x: List[Fraction]) -> List[Fraction]:
    return [sum((a * xi for a, xi in zip(row, x)), Fraction(0)) for row in A]


def _sym_inner(A: List[List[Fraction]], B: List[List[Fraction]]) -> Fraction:
    n = len(A)
    acc = Fraction(0)
    for i in range(n):
        acc += A[i][i] * B[i][i]
        for j in range(i + 1, n):
            acc += Fraction(2) * A[i][j] * B[i][j]
    return acc


def _is_symmetric(A: List[List[Fraction]]) -> bool:
    n = len(A)
    for i in range(n):
        if len(A[i]) != n:
            return False
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    return True


def _svec_rational(M: List[List[Fraction]]) -> List[Fraction]:
    n = len(M)
    return [M[i][j] for i in range(n) for j in range(i, n)]


def _svec_dual_rational(M: List[List[Fraction]]) -> List[Fraction]:
    n = len(M)
    out: List[Fraction] = []
    for i in range(n):
        out.append(M[i][i])
        for j in range(i + 1, n):
            out.append(Fraction(2) * M[i][j])
    return out


def _smat_rational(v: Sequence[Fraction], n: int) -> List[List[Fraction]]:
    M = _mat_zero(n, n)
    idx = 0
    for i in range(n):
        for j in range(i, n):
            M[i][j] = M[j][i] = v[idx]
            idx += 1
    return M


def _rref_exact(M: List[List[Fraction]]) -> Tuple[List[List[Fraction]], List[int]]:
    if not M:
        return [], []
    A = [row[:] for row in M]
    m, n = len(A), len(A[0])
    pivots: List[int] = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [v / pv for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A, pivots


def _solve_linear_exact(A: List[List[Fraction]], b: List[Fraction]) -> Tuple[Optional[List[Fraction]], List[List[Fraction]]]:
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    if m == 0:
        return [Fraction(0)] * n, [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    aug = [A[i][:] + [b[i]] for i in range(m)]
    R, pivs = _rref_exact(aug)
    for idx in range(len(pivs), m):
        if R[idx][n] != 0:
            return None, []
    if pivs and pivs[-1] == n:
        return None, []
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    x0 = [Fraction(0)] * n
    for r, c in enumerate(pivs):
        x0[c] = R[r][n]
    null_basis: List[List[Fraction]] = []
    for fc in free_cols:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for r, c in enumerate(pivs):
            v[c] = -R[r][fc]
        null_basis.append(v)
    return x0, null_basis


def _independent_row_indices(A: List[List[Fraction]]) -> List[int]:
    if not A:
        return []
    _, pivs = _rref_exact(_mat_T(A))
    return pivs


# =============================================================================
# 2. Exact Zero-Square-Root O(n^3) Pivoted Congruence LDL^T Certifier
# =============================================================================

@dataclass
class PsdCertResult:
    is_psd: bool
    is_pd: bool
    rank: int
    perm: Optional[List[int]] = None
    L: Optional[List[List[Fraction]]] = None
    D: Optional[List[Fraction]] = None
    kernel_basis: Optional[List[List[Fraction]]] = None
    range_basis: Optional[List[List[Fraction]]] = None
    witness_v: Optional[List[Fraction]] = None
    vXv: Optional[Fraction] = None
    reason: str = "ok"


def certify_psd_ldl(X_in: Sequence[Sequence[Any]]) -> PsdCertResult:
    """
    Theorem 1 (Part 1): Exact O(n^3) zero-square-root rational symmetric pivoted
    congruence P^T X P = L diag(D) L^T deciding X in S_+^n (and S_++^n).
    """
    X = _mat_frac(X_in)
    n = len(X)
    if not _is_symmetric(X):
        raise ValueError("certify_psd_ldl requires a symmetric matrix")

    perm = list(range(n))
    W = [row[:] for row in X]
    L = _mat_eye(n)
    D = [Fraction(0)] * n

    def pullback(u_perm: List[Fraction]) -> List[Fraction]:
        z = u_perm[:]
        for i in range(n - 1, -1, -1):
            s = z[i]
            for j in range(i + 1, n):
                if L[j][i] != 0:
                    s -= L[j][i] * z[j]
            z[i] = s
        v = [Fraction(0)] * n
        for i in range(n):
            v[perm[i]] = z[i]
        return v

    def quad(v: List[Fraction]) -> Fraction:
        Xv = _mat_vec(X, v)
        return sum((vi * xci for vi, xci in zip(v, Xv)), Fraction(0))

    rank = 0
    for k in range(n):
        for i in range(k, n):
            if W[i][i] < 0:
                u = [Fraction(0)] * n
                u[i] = Fraction(1)
                v = pullback(u)
                val = quad(v)
                assert val == W[i][i] and val < 0
                return PsdCertResult(
                    is_psd=False, is_pd=False, rank=k, witness_v=v, vXv=val, reason="negative_schur_diagonal"
                )
        piv_idx = None
        best = Fraction(0)
        for i in range(k, n):
            if W[i][i] > best:
                best = W[i][i]
                piv_idx = i
        if piv_idx is None:
            for i in range(k, n):
                for j in range(i + 1, n):
                    if W[i][j] != 0:
                        u = [Fraction(0)] * n
                        u[i] = Fraction(1)
                        u[j] = Fraction(-1) if W[i][j] > 0 else Fraction(1)
                        v = pullback(u)
                        val = quad(v)
                        assert val == -Fraction(2) * abs(W[i][j]) and val < 0
                        return PsdCertResult(
                            is_psd=False, is_pd=False, rank=k, witness_v=v, vXv=val, reason="nonzero_offdiag_zero_diag"
                        )
            break

        if piv_idx != k:
            perm[k], perm[piv_idx] = perm[piv_idx], perm[k]
            W[k], W[piv_idx] = W[piv_idx], W[k]
            for row in W:
                row[k], row[piv_idx] = row[piv_idx], row[k]
            for c in range(k):
                L[k][c], L[piv_idx][c] = L[piv_idx][c], L[k][c]

        d_k = W[k][k]
        D[k] = d_k
        rank = k + 1
        for i in range(k + 1, n):
            L[i][k] = W[i][k] / d_k
        for i in range(k + 1, n):
            lik = L[i][k]
            if lik != 0:
                W[i][i] -= lik * W[k][i]
                for j in range(i + 1, n):
                    nv = W[i][j] - lik * W[k][j]
                    W[i][j] = nv
                    W[j][i] = nv
        for i in range(k + 1, n):
            W[k][i] = Fraction(0)
            W[i][k] = Fraction(0)

    # Self-verify exact identity P^T X P == L diag(D) L^T
    for i in range(n):
        for j in range(i, n):
            lhs = X[perm[i]][perm[j]]
            rhs = sum((L[i][t] * D[t] * L[j][t] for t in range(rank)), Fraction(0))
            assert lhs == rhs

    ker_cols: List[List[Fraction]] = []
    for t in range(rank, n):
        u = [Fraction(0)] * n
        u[t] = Fraction(1)
        ker_cols.append(pullback(u))

    ran_cols: List[List[Fraction]] = []
    for t in range(rank):
        col = [Fraction(0)] * n
        for i in range(n):
            col[perm[i]] = L[i][t]
        ran_cols.append(col)

    return PsdCertResult(
        is_psd=True,
        is_pd=(rank == n),
        rank=rank,
        perm=perm,
        L=L,
        D=D,
        kernel_basis=ker_cols,
        range_basis=ran_cols,
        reason="exact_ldl_psd",
    )


# =============================================================================
# 3. Pure-Python float64 Nesterov-Todd Mehrotra Predictor-Corrector SDP IPM
# =============================================================================

def _f_zero(m: int, n: int) -> List[List[float]]:
    return [[0.0] * n for _ in range(m)]


def _f_eye(n: int) -> List[List[float]]:
    M = _f_zero(n, n)
    for i in range(n):
        M[i][i] = 1.0
    return M


def _f_sym(A: List[List[float]]) -> List[List[float]]:
    n = len(A)
    return [[0.5 * (A[i][j] + A[j][i]) for j in range(n)] for i in range(n)]


def _f_mul(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    C = _f_zero(m, n)
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a != 0.0:
                Bt = B[t]
                for j in range(n):
                    Ci[j] += a * Bt[j]
    return C


def _f_inner(A: List[List[float]], B: List[List[float]]) -> float:
    n = len(A)
    s = 0.0
    for i in range(n):
        s += A[i][i] * B[i][i]
        for j in range(i + 1, n):
            s += 2.0 * A[i][j] * B[i][j]
    return s


def _f_frob(A: List[List[float]]) -> float:
    return math.sqrt(max(0.0, _f_inner(A, A)))


def _jacobi_eigh_f64(A_in: List[List[float]], max_sweeps: int = 80) -> Tuple[List[float], List[List[float]]]:
    n = len(A_in)
    if n == 0:
        return [], []
    if n == 1:
        return [float(A_in[0][0])], [[1.0]]
    A = _f_sym(A_in)
    V = _f_eye(n)
    scale = max(abs(A[i][j]) for i in range(n) for j in range(n))
    if scale == 0.0:
        return [0.0] * n, V
    tol = 1e-15 * scale
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app, aqq = A[p][p], A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = 1.0 / (tau + math.hypot(1.0, tau)) if tau >= 0.0 else -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = A[r][p], A[r][q]
                        nrp, nrq = c * arp - s * arq, s * arp + c * arq
                        A[r][p] = A[p][r] = nrp
                        A[r][q] = A[q][r] = nrq
                for r in range(n):
                    vrp, vrq = V[r][p], V[r][q]
                    V[r][p] = c * vrp - s * vrq
                    V[r][q] = s * vrp + c * vrq
        if max_off <= tol:
            break
    eigs = [A[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: eigs[i])
    return [eigs[i] for i in order], [[V[r][order[c]] for c in range(n)] for r in range(n)]


def _spd_func_f64(A: List[List[float]], fn) -> List[List[float]]:
    eigs, V = _jacobi_eigh_f64(A)
    n = len(eigs)
    if eigs[0] <= 0.0:
        raise ValueError(f"Not SPD: min_eig={eigs[0]}")
    fvals = [fn(ev) for ev in eigs]
    out = _f_zero(n, n)
    for i in range(n):
        for j in range(i, n):
            s = 0.0
            for k in range(n):
                s += V[i][k] * fvals[k] * V[j][k]
            out[i][j] = out[j][i] = s
    return out


def _solve_linear_f64(H_in: List[List[float]], rhs_in: List[float], reg: float = 0.0) -> List[float]:
    m = len(H_in)
    if m == 0:
        return []
    A = [row[:] for row in H_in]
    b = rhs_in[:]
    if reg > 0.0:
        for i in range(m):
            A[i][i] += reg
    for k in range(m):
        piv = max(range(k, m), key=lambda i: abs(A[i][k]))
        if abs(A[piv][k]) < 1e-300:
            raise ValueError("Singular matrix")
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            b[k], b[piv] = b[piv], b[k]
        akk = A[k][k]
        for i in range(k + 1, m):
            f = A[i][k] / akk
            if f != 0.0:
                b[i] -= f * b[k]
                Ai, Ak = A[i], A[k]
                for j in range(k + 1, m):
                    Ai[j] -= f * Ak[j]
    x = [0.0] * m
    for i in range(m - 1, -1, -1):
        s = b[i]
        Ai = A[i]
        for j in range(i + 1, m):
            s -= Ai[j] * x[j]
        x[i] = s / Ai[i]
    return x


def _max_step_f64(X: List[List[float]], dX: List[List[float]]) -> float:
    Xh_inv = _spd_func_f64(X, lambda ev: 1.0 / math.sqrt(ev))
    M = _f_sym(_f_mul(_f_mul(Xh_inv, dX), Xh_inv))
    eigs, _ = _jacobi_eigh_f64(M)
    if eigs[0] >= -1e-16:
        return 1.0
    return min(1.0, -1.0 / eigs[0])


def nt_ipm_sdp_f64(
    A_blocks_in: Sequence[Sequence[Sequence[Sequence[Any]]]],
    b_in: Sequence[Any],
    C_blocks_in: Sequence[Sequence[Sequence[Any]]],
    tol: float = 1e-10,
    max_iter: int = 80,
) -> Dict[str, Any]:
    """Pure-Python float64 Nesterov-Todd Mehrotra Predictor-Corrector SDP IPM."""
    m = len(b_in)
    k = len(C_blocks_in)
    ns = [len(C_blocks_in[j]) for j in range(k)]
    n_tot = sum(ns)

    try:
        b = [float(v) for v in b_in]
        C = [[[float(v) for v in row] for row in C_blocks_in[j]] for j in range(k)]
        A = [[[[float(v) for v in row] for row in A_blocks_in[i][j]] for j in range(k)] for i in range(m)]
        if any(not math.isfinite(v) for v in b):
            return {"status": "OVERFLOW", "iters": 0}
        for j in range(k):
            if any(not math.isfinite(v) for row in C[j] for v in row):
                return {"status": "OVERFLOW", "iters": 0}
    except OverflowError:
        return {"status": "OVERFLOW", "iters": 0}

    b_norm = math.sqrt(sum(v * v for v in b)) if b else 1.0
    c_norm = math.sqrt(sum(_f_inner(C[j], C[j]) for j in range(k)))
    if not math.isfinite(b_norm) or not math.isfinite(c_norm):
        return {"status": "OVERFLOW", "iters": 0}
    s_init = max(1.0, min(1e5, max(b_norm, c_norm)))
    X = [[[s_init if r == c else 0.0 for c in range(ns[j])] for r in range(ns[j])] for j in range(k)]
    S = [[[s_init if r == c else 0.0 for c in range(ns[j])] for r in range(ns[j])] for j in range(k)]
    y = [0.0] * m
    b_denom = 1.0 + b_norm
    c_denom = 1.0 + c_norm

    for it in range(1, max_iter + 1):
        rp = [b[i] - sum(_f_inner(A[i][j], X[j]) for j in range(k)) for i in range(m)]
        Rd = []
        for j in range(k):
            nj = ns[j]
            M = [row[:] for row in C[j]]
            for i in range(m):
                yi = y[i]
                if yi != 0.0:
                    Aij = A[i][j]
                    for r in range(nj):
                        for c in range(nj):
                            M[r][c] -= yi * Aij[r][c]
            for r in range(nj):
                for c in range(nj):
                    M[r][c] -= S[j][r][c]
            Rd.append(_f_sym(M))

        p_res = math.sqrt(sum(v * v for v in rp)) / b_denom
        d_res = math.sqrt(sum(_f_inner(Rd[j], Rd[j]) for j in range(k))) / c_denom
        p_obj = sum(_f_inner(C[j], X[j]) for j in range(k))
        d_obj = sum(b[i] * y[i] for i in range(m))
        tr_xs = sum(_f_inner(X[j], S[j]) for j in range(k))
        mu = tr_xs / max(1, n_tot)
        rel_gap = abs(p_obj - d_obj) / (1.0 + abs(p_obj) + abs(d_obj))

        if not (math.isfinite(p_res) and math.isfinite(d_res) and math.isfinite(mu)):
            return {"status": "NUM_FAIL", "iters": it, "X": X, "y": y, "S": S}

        if max(p_res, d_res, rel_gap, mu / (1.0 + abs(p_obj) + abs(d_obj))) <= tol:
            return {
                "status": "OPTIMAL",
                "iters": it - 1,
                "X": X,
                "y": y,
                "S": S,
                "p_obj": p_obj,
                "d_obj": d_obj,
                "p_res": p_res,
                "d_res": d_res,
                "rel_gap": rel_gap,
                "mu": mu,
            }

        W_list, Wh_list, Winvh_list, D_list, Dinv_list = [], [], [], [], []
        try:
            for j in range(k):
                Xh = _spd_func_f64(X[j], math.sqrt)
                Mj = _f_sym(_f_mul(_f_mul(Xh, S[j]), Xh))
                Mj_invh = _spd_func_f64(Mj, lambda ev: 1.0 / math.sqrt(ev))
                Wj = _f_sym(_f_mul(_f_mul(Xh, Mj_invh), Xh))
                Wh = _spd_func_f64(Wj, math.sqrt)
                Winvh = _spd_func_f64(Wj, lambda ev: 1.0 / math.sqrt(ev))
                Dj = _f_sym(_f_mul(_f_mul(Wh, S[j]), Wh))
                Dinv = _spd_func_f64(Dj, lambda ev: 1.0 / ev)
                W_list.append(Wj)
                Wh_list.append(Wh)
                Winvh_list.append(Winvh)
                D_list.append(Dj)
                Dinv_list.append(Dinv)
        except Exception:
            return {"status": "NUM_FAIL", "iters": it, "X": X, "y": y, "S": S}

        WAW = [[_f_sym(_f_mul(_f_mul(W_list[j], A[q][j]), W_list[j])) for j in range(k)] for q in range(m)]
        H = _f_zero(m, m)
        for p in range(m):
            for q in range(p, m):
                H[p][q] = H[q][p] = sum(_f_inner(A[p][j], WAW[q][j]) for j in range(k))
        WRdW = [_f_sym(_f_mul(_f_mul(W_list[j], Rd[j]), W_list[j])) for j in range(k)]

        def solve_nt(R_list):
            rhs = [
                rp[p] - sum(_f_inner(A[p][j], [[R_list[j][r][c] - WRdW[j][r][c] for c in range(ns[j])] for r in range(ns[j])]) for j in range(k))
                for p in range(m)
            ]
            dy = None
            for reg in (0.0, 1e-13, 1e-10, 1e-7):
                try:
                    dy = _solve_linear_f64(H, rhs, reg=reg)
                    break
                except ValueError:
                    continue
            if dy is None:
                raise ValueError("Schur singular")
            dS, dX = [], []
            for j in range(k):
                nj = ns[j]
                dsj = [row[:] for row in Rd[j]]
                for i in range(m):
                    dyi = dy[i]
                    if dyi != 0.0:
                        Aij = A[i][j]
                        for r in range(nj):
                            for c in range(nj):
                                dsj[r][c] -= dyi * Aij[r][c]
                dsj = _f_sym(dsj)
                dxj = [row[:] for row in R_list[j]]
                WdSW = _f_sym(_f_mul(_f_mul(W_list[j], dsj), W_list[j]))
                for r in range(nj):
                    for c in range(nj):
                        dxj[r][c] -= WdSW[r][c]
                dS.append(dsj)
                dX.append(_f_sym(dxj))
            return dX, dy, dS

        R_aff = [[[-X[j][r][c] for c in range(ns[j])] for r in range(ns[j])] for j in range(k)]
        try:
            dX_aff, dy_aff, dS_aff = solve_nt(R_aff)
            ap_aff = min(_max_step_f64(X[j], dX_aff[j]) for j in range(k))
            ad_aff = min(_max_step_f64(S[j], dS_aff[j]) for j in range(k))
        except Exception:
            return {"status": "NUM_FAIL", "iters": it, "X": X, "y": y, "S": S}

        mu_aff = 0.0
        for j in range(k):
            nj = ns[j]
            Xtmp = [[X[j][r][c] + ap_aff * dX_aff[j][r][c] for c in range(nj)] for r in range(nj)]
            Stmp = [[S[j][r][c] + ad_aff * dS_aff[j][r][c] for c in range(nj)] for r in range(nj)]
            mu_aff += _f_inner(Xtmp, Stmp)
        mu_aff = max(0.0, mu_aff / max(1, n_tot))
        sigma = max(1e-4, min(0.8, (mu_aff / mu) ** 3 if mu > 1e-30 else 0.1))

        R_comb = []
        for j in range(k):
            nj = ns[j]
            dX_sc = _f_sym(_f_mul(_f_mul(Winvh_list[j], dX_aff[j]), Winvh_list[j]))
            dS_sc = _f_sym(_f_mul(_f_mul(Wh_list[j], dS_aff[j]), Wh_list[j]))
            corr = _f_sym(_f_mul(_f_mul(dX_sc, Dinv_list[j]), dS_sc))
            R_sc = [[sigma * mu * Dinv_list[j][r][c] - D_list[j][r][c] - corr[r][c] for c in range(nj)] for r in range(nj)]
            R_comb.append(_f_sym(_f_mul(_f_mul(Wh_list[j], R_sc), Wh_list[j])))

        try:
            dX, dy, dS = solve_nt(R_comb)
            ap = min(1.0, 0.98 * min(_max_step_f64(X[j], dX[j]) for j in range(k)))
            ad = min(1.0, 0.98 * min(_max_step_f64(S[j], dS[j]) for j in range(k)))
        except Exception:
            return {"status": "NUM_FAIL", "iters": it, "X": X, "y": y, "S": S}

        if ap < 1e-13 and ad < 1e-13:
            return {"status": "STALLED", "iters": it, "X": X, "y": y, "S": S, "p_obj": p_obj, "d_obj": d_obj, "mu": mu}

        for j in range(k):
            nj = ns[j]
            for r in range(nj):
                for c in range(nj):
                    X[j][r][c] += ap * dX[j][r][c]
                    S[j][r][c] += ad * dS[j][r][c]
            X[j] = _f_sym(X[j])
            S[j] = _f_sym(S[j])
        for i in range(m):
            y[i] += ad * dy[i]

    return {
        "status": "MAX_ITER",
        "iters": max_iter,
        "X": X,
        "y": y,
        "S": S,
        "p_obj": sum(_f_inner(C[j], X[j]) for j in range(k)),
        "d_obj": sum(b[i] * y[i] for i in range(m)),
    }


# =============================================================================
# 4. Exact Rational SDP Certifier (Exact Optimal / Certified Dual Bound / FR)
# =============================================================================

@dataclass
class SdpCertResult:
    status: str  # 'EXACT_OPTIMAL', 'CERTIFIED_DUAL_BOUND', 'EXACT_FR_OPTIMALITY', 'EXACT_FR_INFEASIBILITY', 'FAILED'
    certified_exact: bool
    dual_bound: Optional[Fraction] = None
    primal_objective: Optional[Fraction] = None
    duality_gap: Optional[Fraction] = None
    X: Optional[List[List[List[Fraction]]]] = None
    y: Optional[List[Fraction]] = None
    S: Optional[List[List[List[Fraction]]]] = None
    X_ldl: Optional[List[Dict[str, Any]]] = None
    S_ldl: Optional[List[Dict[str, Any]]] = None
    fr_ys: Optional[List[List[Fraction]]] = None
    certificate: Optional[Dict[str, Any]] = None
    ipm_iters: int = 0
    elapsed_ms: float = 0.0
    message: str = ""


def _build_S_blocks(
    A_blocks: List[List[List[List[Fraction]]]],
    C_blocks: List[List[List[Fraction]]],
    y: List[Fraction],
) -> List[List[List[Fraction]]]:
    m = len(y)
    k = len(C_blocks)
    S_blocks: List[List[List[Fraction]]] = []
    for j in range(k):
        Sm = [row[:] for row in C_blocks[j]]
        for i in range(m):
            if y[i] != 0:
                Sm = _mat_add(Sm, A_blocks[i][j], -y[i])
        S_blocks.append(Sm)
    return S_blocks


def _try_rational_primal_projection(
    A_blocks: List[List[List[List[Fraction]]]],
    b: List[Fraction],
    X_float: List[List[List[float]]],
    max_denom: int = 10**8,
) -> Optional[Tuple[List[List[List[Fraction]]], List[Dict[str, Any]]]]:
    """
    Peyrl-Parrilo minimum-norm orthogonal rational projection of X_float onto
    the exact affine subspace A(X) = b over Q:
      dx = M^T (M M^T)^{-1} (b - M x_round)
    followed by exact zero-square-root LDL^T PSD verification on every block!
    """
    m = len(b)
    k = len(X_float)
    ns = [len(X_float[j]) for j in range(k)]
    M_full = []
    for i in range(m):
        row = []
        for j in range(k):
            row.extend(_svec_dual_rational(A_blocks[i][j]))
        M_full.append(row)
    # Keep linearly independent rows & check consistency
    piv_rows = _independent_row_indices(M_full)
    aug_piv = _independent_row_indices([M_full[i] + [b[i]] for i in range(m)])
    if len(aug_piv) > len(piv_rows):
        return None
    M_flat = [M_full[i] for i in piv_rows]
    b_ind = [b[i] for i in piv_rows]
    m_ind = len(b_ind)

    x_round: List[Fraction] = []
    for j in range(k):
        nj = ns[j]
        for r in range(nj):
            for c in range(r, nj):
                x_round.append(_to_frac(X_float[j][r][c], max_denom))
    n_vars = len(x_round)
    res = [b_ind[i] - sum((M_flat[i][t] * x_round[t] for t in range(n_vars)), Fraction(0)) for i in range(m_ind)]
    if any(v != 0 for v in res):
        # Minimum-norm orthogonal projection: solve (M W^{-1} M^T) z = res where W = diag(1 on diag, 2 on off-diag)
        # so dx = W^{-1} M^T z minimizes Frobenius norm ||Delta X||_F^2!
        w_inv: List[Fraction] = []
        for nj in ns:
            for r in range(nj):
                w_inv.append(Fraction(1))
                for _ in range(r + 1, nj):
                    w_inv.append(Fraction(1, 2))
        G = [[Fraction(0)] * m_ind for _ in range(m_ind)]
        for i in range(m_ind):
            Mi = M_flat[i]
            for j in range(i, m_ind):
                Mj = M_flat[j]
                val = sum((Mi[t] * Mj[t] * w_inv[t] for t in range(n_vars) if Mi[t] != 0 and Mj[t] != 0), Fraction(0))
                G[i][j] = G[j][i] = val
        z, _ = _solve_linear_exact(G, res)
        if z is None:
            return None
        x_exact = [
            x_round[t] + w_inv[t] * sum((M_flat[i][t] * z[i] for i in range(m_ind) if M_flat[i][t] != 0), Fraction(0))
            for t in range(n_vars)
        ]
    else:
        x_exact = x_round

    X_q: List[List[List[Fraction]]] = []
    X_ldl: List[Dict[str, Any]] = []
    off = 0
    for nj in ns:
        dn = nj * (nj + 1) // 2
        Mj = _smat_rational(x_exact[off:off + dn], nj)
        off += dn
        cert = certify_psd_ldl(Mj)
        if not cert.is_psd:
            return None
        X_q.append(Mj)
        X_ldl.append({"perm": cert.perm, "L": cert.L, "D": cert.D, "rank": cert.rank})
    return X_q, X_ldl


def certify_sdp_dual_bound(
    A_blocks_in: Sequence[Sequence[Sequence[Sequence[Any]]]],
    b_in: Sequence[Any],
    C_blocks_in: Sequence[Sequence[Sequence[Any]]],
    y_hint: Optional[Sequence[Any]] = None,
    X_hint: Optional[Sequence[Sequence[Sequence[Any]]]] = None,
    interior_dir_y: Optional[Sequence[Any]] = None,
    max_denom: int = 10**8,
    ipm_tol: float = 1e-11,
    model_name: str = "unnamed_sdp",
    cert_path: Optional[str] = None,
) -> SdpCertResult:
    """
    Rigorous zero-floating-point-error SDP lower-bound (or exact optimal) certifier.

    Given rational SDP:
      min  sum_j <C_j, X_j>  s.t.  sum_j <A_{i,j}, X_j> = b_i,  X_j in S_+^{n_j}

    1. Uses `y_hint` if provided, else solves with pure-Python float64 NT-IPM.
    2. Rounds dual multipliers y -> exact Q (`max_denom`), computing exact
       S_j = C_j - sum_i y_i A_{i,j} and testing exact zero-sqrt LDL^T PSD!
    3. If rounding landed slightly outside S_+^n (common when optimal S* is boundary-rank
       or irrational!), automatically retreats y along a dual-strictly-interior direction
       `interior_dir_y` (or automatically found dual Slater direction, e.g. toward y=0 if
       C_j > 0 or scaled identity shift) via exact rational halving until EVERY block S_j
       passes exact zero-sqrt LDL^T!
    4. Optionally checks/projects primal X onto A(X) = b with exact LDL^T to certify
       either EXACT_OPTIMAL (gap == 0) or a tight two-sided exact rational interval
       b^T y <= p* <= <C, X>!
    5. Emits a SHA-256 `FacetEx-SDP-Cert-v1` proof certificate (saved if `cert_path` set).
    """
    t0 = time.perf_counter()
    m = len(b_in)
    k = len(C_blocks_in)
    A_blocks = [[_mat_frac(A_blocks_in[i][j]) for j in range(k)] for i in range(m)]
    b = _vec_frac(b_in)
    C_blocks = [_mat_frac(C_blocks_in[j]) for j in range(k)]

    ipm_iters = 0
    X_f_cand = None

    if y_hint is not None:
        y_base = _vec_frac(y_hint, max_denom)
        if X_hint is not None:
            X_f_cand = [[[float(v) for v in row] for row in X_hint[j]] for j in range(k)]
    else:
        res = nt_ipm_sdp_f64(A_blocks, b, C_blocks, tol=ipm_tol, max_iter=100)
        ipm_iters = res.get("iters", 0)
        if "y" not in res:
            return SdpCertResult(status="FAILED", certified_exact=False, ipm_iters=ipm_iters, message=f"IPM failed: {res.get('status')}")
        y_base = [_to_frac(v, max_denom) for v in res["y"]]
        X_f_cand = res.get("X")

    # Step 1: Test y_base directly via exact zero-sqrt LDL^T
    def check_dual_y(y_q: List[Fraction]) -> Optional[Tuple[List[List[List[Fraction]]], List[Dict[str, Any]]]]:
        S_blks = _build_S_blocks(A_blocks, C_blocks, y_q)
        S_ldl = []
        for j in range(k):
            cert = certify_psd_ldl(S_blks[j])
            if not cert.is_psd:
                return None
            S_ldl.append({"perm": cert.perm, "L": cert.L, "D": cert.D, "rank": cert.rank})
        return S_blks, S_ldl

    checked = check_dual_y(y_base)
    y_cert = y_base

    # Step 2: If boundary/irrational rounding drifted slightly infeasible, retreat along interior direction!
    if checked is None:
        # Candidate strict interior dual points y_int where C - A^*(y_int) > 0:
        cand_y_ints: List[List[Fraction]] = []
        if interior_dir_y is not None:
            cand_y_ints.append(_vec_frac(interior_dir_y))
        # Try y = 0 (works whenever all C_j > 0!)
        cand_y_ints.append([Fraction(0)] * m)
        # Try shifting rows where A_{i,j} == I_{n_j} (common in Lovasz theta, CHSH, SOS!)
        for i in range(m):
            all_eye_or_zero = True
            has_eye = False
            for j in range(k):
                nj = len(C_blocks[j])
                if A_blocks[i][j] == _mat_eye(nj):
                    has_eye = True
                elif any(v != 0 for row in A_blocks[i][j] for v in row):
                    all_eye_or_zero = False
            if all_eye_or_zero and has_eye:
                # Decreasing y_i adds +eps * I to S_j!
                y_shift = y_base[:]
                y_shift[i] -= Fraction(1)
                cand_y_ints.append(y_shift)
        # Also try moving along -b (decreases b^T y while pulling into dual interior if A^*(b) > 0)
        cand_y_ints.append([yi - bi for yi, bi in zip(y_base, b)])

        for y_int in cand_y_ints:
            # First check if moving along (y_int - y_base) at alpha in (1e-12 .. 1) becomes PSD!
            best_alpha: Optional[Fraction] = None
            best_chk = None
            # Exponentially scan tiny shifts alpha = 10^{-11}, 10^{-10}, ..., 1
            for exp in range(-11, 1):
                alpha = Fraction(1, 10 ** (-exp)) if exp < 0 else Fraction(1)
                y_try = [(Fraction(1) - alpha) * yb + alpha * yi for yb, yi in zip(y_base, y_int)]
                chk = check_dual_y(y_try)
                if chk is not None:
                    best_alpha = alpha
                    best_chk = chk
                    # Optional 8-step binary refinement between alpha/10 and alpha for max tightness!
                    lo_a = alpha / 10
                    hi_a = alpha
                    for _ in range(8):
                        mid_a = (lo_a + hi_a) / 2
                        ym = [(Fraction(1) - mid_a) * yb + mid_a * yi for yb, yi in zip(y_base, y_int)]
                        cm = check_dual_y(ym)
                        if cm is not None:
                            hi_a = mid_a
                            best_alpha = mid_a
                            best_chk = cm
                        else:
                            lo_a = mid_a
                    break
            if best_chk is not None and best_alpha is not None:
                y_cert = [(Fraction(1) - best_alpha) * yb + best_alpha * yi for yb, yi in zip(y_base, y_int)]
                checked = best_chk
                break

    if checked is None:
        return SdpCertResult(
            status="FAILED",
            certified_exact=False,
            ipm_iters=ipm_iters,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            message="Could not certify a rational PSD dual slack via exact LDL^T",
        )

    S_cert, S_ldl = checked
    dual_obj = sum((bi * yi for bi, yi in zip(b, y_cert)), Fraction(0))

    # Step 3: Check exact primal witness (either from exact X_hint or rational projection)
    X_cert = None
    X_ldl = None
    primal_obj = None
    gap = None

    if X_hint is not None:
        Xq = [_mat_frac(X_hint[j]) for j in range(k)]
        # Verify exact A(Xq) == b and exact LDL^T PSD!
        if all(sum((_sym_inner(A_blocks[i][j], Xq[j]) for j in range(k)), Fraction(0)) == b[i] for i in range(m)):
            x_ldls = []
            ok_x = True
            for j in range(k):
                cx = certify_psd_ldl(Xq[j])
                if not cx.is_psd:
                    ok_x = False
                    break
                x_ldls.append({"perm": cx.perm, "L": cx.L, "D": cx.D, "rank": cx.rank})
            if ok_x:
                X_cert = Xq
                X_ldl = x_ldls
    elif X_f_cand is not None:
        proj = _try_rational_primal_projection(A_blocks, b, X_f_cand, max_denom=max_denom)
        if proj is not None:
            X_cert, X_ldl = proj

    if X_cert is not None:
        primal_obj = sum((_sym_inner(C_blocks[j], X_cert[j]) for j in range(k)), Fraction(0))
        gap = primal_obj - dual_obj
        assert gap >= 0, f"Impossible negative SDP duality gap: {gap}"

    status = "EXACT_OPTIMAL" if (gap is not None and gap == 0) else "CERTIFIED_DUAL_BOUND"
    cert_dict = build_sdp_certificate_dict(
        A_blocks=A_blocks,
        b=b,
        C_blocks=C_blocks,
        status=status,
        y=y_cert,
        S_blocks=S_cert,
        S_ldl=S_ldl,
        X_blocks=X_cert,
        X_ldl=X_ldl,
        model_name=model_name,
    )
    if cert_path:
        export_certificate(cert_dict, cert_path)

    return SdpCertResult(
        status=status,
        certified_exact=True,
        dual_bound=dual_obj,
        primal_objective=primal_obj,
        duality_gap=gap,
        X=X_cert,
        y=y_cert,
        S=S_cert,
        X_ldl=X_ldl,
        S_ldl=S_ldl,
        certificate=cert_dict,
        ipm_iters=ipm_iters,
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        message=f"{status}: dual_bound={dual_obj}" + (f", gap={gap}" if gap is not None else ""),
    )


def certify_sdp_fr_chain(
    A_mats_in: Sequence[Sequence[Sequence[Any]]],
    b_in: Sequence[Any],
    C_in: Sequence[Sequence[Any]],
    fr_ys_in: Sequence[Sequence[Any]],
    reduced_X_in: Optional[Sequence[Sequence[Any]]] = None,
    reduced_y_in: Optional[Sequence[Any]] = None,
    reduced_farkas_y_in: Optional[Sequence[Any]] = None,
    model_name: str = "unnamed_fr_sdp",
    cert_path: Optional[str] = None,
) -> SdpCertResult:
    """
    Theorem 1 (Part 3): Exact zero-square-root rational certification of a
    singularity-degree d_sing <= n-1 facial-reduction / Ramana extended-dual chain,
    exporting a zero-trust SHA-256 `FacetEx-SDP-Cert-v1` proof certificate.
    """
    t0 = time.perf_counter()
    A_mats = [_mat_frac(A) for A in A_mats_in]
    b = _vec_frac(b_in)
    C = _mat_frac(C_in)
    m = len(A_mats)
    n = len(C)
    fr_ys = [_vec_frac(y) for y in fr_ys_in]

    V = _mat_eye(n)
    r = n
    fr_steps_ldl: List[Dict[str, Any]] = []

    for idx, y in enumerate(fr_ys):
        if sum((bi * yi for bi, yi in zip(b, y)), Fraction(0)) != 0:
            return SdpCertResult(status="FAILED", certified_exact=False, message=f"FR step {idx+1}: b^T y != 0")
        Ay = _mat_zero(n, n)
        for yi, Ai in zip(y, A_mats):
            if yi != 0:
                Ay = _mat_add(Ay, Ai, yi)
        W = _mat_mul(_mat_mul(_mat_T(V), Ay), V)
        cw = certify_psd_ldl(W)
        if not cw.is_psd or cw.rank == 0:
            return SdpCertResult(status="FAILED", certified_exact=False, message=f"FR step {idx+1}: W not nonzero PSD")
        ker = cw.kernel_basis or []
        r_new = len(ker)
        if r_new >= r:
            return SdpCertResult(status="FAILED", certified_exact=False, message=f"FR step {idx+1}: face did not shrink")
        fr_steps_ldl.append({"y": y, "perm": cw.perm, "L": cw.L, "D": cw.D, "rank": cw.rank})
        if r_new == 0:
            V = [[] for _ in range(n)]
        else:
            K_mat = [[ker[col][row] for col in range(r_new)] for row in range(r)]
            V = _mat_mul(V, K_mat)
        r = r_new

    if reduced_farkas_y_in is not None:
        yf = _vec_frac(reduced_farkas_y_in)
        byf = sum((bi * yi for bi, yi in zip(b, yf)), Fraction(0))
        if byf >= 0:
            return SdpCertResult(status="FAILED", certified_exact=False, message="Reduced Farkas b^T y >= 0")
        wf_ldl = None
        if r > 0:
            Ayf = _mat_zero(n, n)
            for yi, Ai in zip(yf, A_mats):
                if yi != 0:
                    Ayf = _mat_add(Ayf, Ai, yi)
            Wf = _mat_mul(_mat_mul(_mat_T(V), Ayf), V)
            cf = certify_psd_ldl(Wf)
            if not cf.is_psd:
                return SdpCertResult(status="FAILED", certified_exact=False, message="Reduced Farkas W not PSD")
            wf_ldl = {"perm": cf.perm, "L": cf.L, "D": cf.D, "rank": cf.rank}
        cert_dict = build_sdp_certificate_dict(
            A_blocks=[[Ai] for Ai in A_mats],
            b=b,
            C_blocks=[C],
            status="EXACT_FR_INFEASIBILITY",
            fr_ys=fr_ys,
            fr_steps_ldl=fr_steps_ldl,
            reduced_farkas_y=yf,
            reduced_farkas_ldl=wf_ldl,
            V_final=V,
            model_name=model_name,
        )
        if cert_path:
            export_certificate(cert_dict, cert_path)
        return SdpCertResult(
            status="EXACT_FR_INFEASIBILITY",
            certified_exact=True,
            dual_bound=byf,
            fr_ys=fr_ys,
            certificate=cert_dict,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            message=f"EXACT_FR_INFEASIBILITY ({len(fr_ys)} steps, b^T y = {byf} < 0)",
        )

    if reduced_X_in is not None and reduced_y_in is not None:
        Xr = _mat_frac(reduced_X_in)
        yr = _vec_frac(reduced_y_in)
        xr_ldl = None
        if r > 0:
            cx = certify_psd_ldl(Xr)
            if not cx.is_psd:
                return SdpCertResult(status="FAILED", certified_exact=False, message="reduced_X not PSD")
            xr_ldl = {"perm": cx.perm, "L": cx.L, "D": cx.D, "rank": cx.rank}
            X_full = _mat_mul(_mat_mul(V, Xr), _mat_T(V))
        else:
            X_full = _mat_zero(n, n)
        for i, Ai in enumerate(A_mats):
            if _sym_inner(Ai, X_full) != b[i]:
                return SdpCertResult(status="FAILED", certified_exact=False, message=f"Primal residual != 0 at row {i}")
        S_full = [row[:] for row in C]
        for yi, Ai in zip(yr, A_mats):
            if yi != 0:
                S_full = _mat_add(S_full, Ai, -yi)
        sr_ldl = None
        if r > 0:
            S_red = _mat_mul(_mat_mul(_mat_T(V), S_full), V)
            cs = certify_psd_ldl(S_red)
            if not cs.is_psd:
                return SdpCertResult(status="FAILED", certified_exact=False, message="S_red not PSD")
            sr_ldl = {"perm": cs.perm, "L": cs.L, "D": cs.D, "rank": cs.rank}
        p_val = _sym_inner(C, X_full)
        d_val = sum((bi * yi for bi, yi in zip(b, yr)), Fraction(0))
        if p_val != d_val:
            return SdpCertResult(status="FAILED", certified_exact=False, message=f"Reduced gap nonzero: {p_val} != {d_val}")
        cert_dict = build_sdp_certificate_dict(
            A_blocks=[[Ai] for Ai in A_mats],
            b=b,
            C_blocks=[C],
            status="EXACT_FR_OPTIMALITY",
            fr_ys=fr_ys,
            fr_steps_ldl=fr_steps_ldl,
            reduced_X=Xr,
            reduced_X_ldl=xr_ldl,
            reduced_y=yr,
            reduced_S_ldl=sr_ldl,
            V_final=V,
            model_name=model_name,
        )
        if cert_path:
            export_certificate(cert_dict, cert_path)
        return SdpCertResult(
            status="EXACT_FR_OPTIMALITY",
            certified_exact=True,
            dual_bound=d_val,
            primal_objective=p_val,
            duality_gap=Fraction(0),
            X=[X_full],
            y=yr,
            fr_ys=fr_ys,
            certificate=cert_dict,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            message=f"EXACT_FR_OPTIMALITY ({len(fr_ys)} FR steps, p* = {p_val})",
        )

    return SdpCertResult(status="FAILED", certified_exact=False, message="Must supply reduced_X+reduced_y or reduced_farkas_y")


# =============================================================================
# 5. Exact Rational Sum-of-Squares (SOS) Global Polynomial Lower-Bound Certifier
# =============================================================================

@dataclass
class SosCertResult:
    certified_exact: bool
    lower_bound: Optional[Fraction] = None
    rank: int = 0
    weights: Optional[List[Fraction]] = None           # d_k > 0 in Q
    factors: Optional[List[Dict[Tuple[int, ...], Fraction]]] = None  # q_k(x) in Q[x]
    gram_matrix: Optional[List[List[Fraction]]] = None
    gram_ldl: Optional[Dict[str, Any]] = None
    certificate: Optional[Dict[str, Any]] = None
    ipm_iters: int = 0
    elapsed_ms: float = 0.0
    message: str = ""


def _poly_add_mon(a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(x + y for x, y in zip(a, b))


def certify_sos_polynomial(
    poly_in: Dict[Tuple[int, ...], Any],
    var_names: Sequence[str],
    monomials: Sequence[Tuple[int, ...]],
    target_lower_bound: Optional[Any] = None,
    max_denom: int = 10**6,
    ipm_tol: float = 1e-10,
    model_name: str = "unnamed_sos",
    cert_path: Optional[str] = None,
) -> SosCertResult:
    """
    Exact Zero-Square-Root Rational Sum-of-Squares (SOS) Certifier!

    Certifies the global polynomial inequality:
      p(x) >= gamma   for ALL x in R^d
    by computing an exact rational PSD Gram matrix Q in S_+^N(Q) (with exact
    zero-sqrt LDL^T factorization P^T Q P = L diag(d_1..d_r, 0..0) L^T) such that
      p(x) - gamma === v(x)^T Q v(x) === sum_{k=1}^r d_k * (q_k(x))^2
    holds IDENTICALLY term-by-term over Q!

    If `target_lower_bound` is provided (e.g. gamma = 0 to prove p(x) >= 0 globally),
    solves the max-margin feasibility Gram SDP (maximizing lambda_min(Q)) and projects
    onto the exact rational Gram affine subspace (Peyrl-Parrilo exact rational projection!).
    If `target_lower_bound` is None, maximizes gamma via SDP, then safely retreats
    gamma into exact Q until exact zero-sqrt LDL^T certifies Q >= 0!
    """
    t0 = time.perf_counter()
    d = len(var_names)
    mons = [tuple(int(e) for e in m) for m in monomials]
    N = len(mons)
    zero_mon = tuple([0] * d)
    poly_q: Dict[Tuple[int, ...], Fraction] = {}
    for mon, val in poly_in.items():
        mt = tuple(int(e) for e in mon)
        fv = _to_frac(val)
        if fv != 0:
            poly_q[mt] = poly_q.get(mt, Fraction(0)) + fv

    # Enumerate all product monomials beta_i + beta_j
    pair_map: Dict[Tuple[int, ...], List[Tuple[int, int]]] = {}
    for i in range(N):
        for j in range(i, N):
            prod = _poly_add_mon(mons[i], mons[j])
            pair_map.setdefault(prod, []).append((i, j))
    # Verify every monomial in poly_q (other than constant) is representable!
    for mon in poly_q:
        if mon not in pair_map:
            return SosCertResult(
                certified_exact=False,
                message=f"Monomial {mon} of p(x) is not spanned by the chosen monomial basis!",
            )
    need_const = (target_lower_bound is None) or (_to_frac(target_lower_bound) != 0)
    if need_const and zero_mon not in pair_map:
        return SosCertResult(certified_exact=False, message="Constant monomial (0,...,0) must be spanned by basis when lower_bound != 0!")

    all_prods = sorted(pair_map.keys())
    nonconst_prods = [mp for mp in all_prods if mp != zero_mon]

    def build_gram_row(prod_mon: Tuple[int, ...]) -> List[List[Fraction]]:
        M = _mat_zero(N, N)
        for i, j in pair_map[prod_mon]:
            if i == j:
                M[i][i] = Fraction(1)
            else:
                # <M, Q> = 2 * M[i][j] * Q[i][j]; we want coeff of prod_mon = sum_{i<=j} (1 if i==j else 2) Q[i][j]
                M[i][j] = M[j][i] = Fraction(1)
        return M

    # Build SDP:
    # Mode A (target_lower_bound fixed): maximize slack t s.t. Q - t I_N >= 0, <A_alpha, Q> = c_alpha
    #   Rewrite with X = Q - t I_N >= 0 and free/nonneg t (or two blocks: block 0 = Q in S_+^N,
    #   or even cleaner: just minimize tr(Q) - 0, wait: to push Q strictly inside S_++^N (max-margin
    #   Peyrl-Parrilo!), minimize -t with X_0 = Q - t I_N >= 0, X_1 = [[t]] >= 0!
    #   Constraints: <A_alpha, X_0> + <A_alpha, I_N> * t = c_alpha!
    # Mode B (optimize gamma): maximize gamma = c_0 - <A_0, Q> <=> minimize <A_0, Q> s.t. <A_alpha, Q> = c_alpha (alpha != 0), Q >= 0!
    ipm_iters = 0

    if target_lower_bound is not None:
        gamma_q = _to_frac(target_lower_bound)
        p_shifted = dict(poly_q)
        p_shifted[zero_mon] = p_shifted.get(zero_mon, Fraction(0)) - gamma_q
        A_gram = [build_gram_row(mp) for mp in all_prods]
        b_gram = [p_shifted.get(mp, Fraction(0)) for mp in all_prods]

        # Solve analytic-center / trace-bounded interior point via NT-IPM on Q in S_+^N with C = 0
        # Wait: NT-IPM with C = 0 (or small C = I_N) finds the analytic center of the spectrahedron!
        # Better: minimize -t s.t. <A_alpha, X0> + tr(A_alpha)*t = b_alpha, X0 in S_+^N, t in [0, 1] (block 1 = diag(t, 1-t) in S_+^2)!
        I_N = _mat_eye(N)
        A_blocks = []
        for A_r, b_r in zip(A_gram, b_gram):
            tr_Ar = _sym_inner(A_r, I_N)
            # Block 1 is 2x2 diag(t, s_t) with t + s_t = 1
            A_blocks.append([A_r, [[tr_Ar, Fraction(0)], [Fraction(0), Fraction(0)]]])
        # Add row t + s_t = 1
        A_blocks.append([_mat_zero(N, N), _mat_eye(2)])
        b_aug = b_gram + [Fraction(1)]
        C_aug = [_mat_zero(N, N), [[Fraction(-1), Fraction(0)], [Fraction(0), Fraction(0)]]]

        res = nt_ipm_sdp_f64(A_blocks, b_aug, C_aug, tol=ipm_tol, max_iter=100)
        ipm_iters = res.get("iters", 0)
        if "X" not in res:
            return SosCertResult(certified_exact=False, ipm_iters=ipm_iters, message=f"SOS IPM failed: {res.get('status')}")
        t_val = res["X"][1][0][0]
        Q_float = [[res["X"][0][r][c] + (t_val if r == c else 0.0) for c in range(N)] for r in range(N)]

        # Exact rational Peyrl-Parrilo projection onto <A_gram, Q> = b_gram!
        # Try clean small-denominator snapping first (recovers exact rank-deficient boundary SOS
        # polynomials like (x-1)^4 identically!), then full max_denom and high precision!
        proj = None
        for d_try in (100, 1000, max_denom, 10**10):
            proj = _try_rational_primal_projection([[Ar] for Ar in A_gram], b_gram, [Q_float], max_denom=d_try)
            if proj is not None:
                break
        if proj is None:
            return SosCertResult(
                certified_exact=False,
                ipm_iters=ipm_iters,
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                message="Could not find exact rational PSD Gram matrix at target_lower_bound (polynomial may sit on SOS boundary or require higher precision)",
            )
        Q_q = proj[0][0]
        gamma_cert = gamma_q
    else:
        # Mode B: Maximize gamma = c_0 - <A_0, Q> <=> minimize <A_0, Q> s.t. <A_alpha, Q> = c_alpha (alpha != 0), Q >= 0!
        A_nc = [build_gram_row(mp) for mp in nonconst_prods]
        b_nc = [poly_q.get(mp, Fraction(0)) for mp in nonconst_prods]
        A_0 = build_gram_row(zero_mon)
        c_0 = poly_q.get(zero_mon, Fraction(0))

        res = nt_ipm_sdp_f64([[Ar] for Ar in A_nc], b_nc, [A_0], tol=ipm_tol, max_iter=100)
        ipm_iters = res.get("iters", 0)
        if "X" not in res:
            return SosCertResult(certified_exact=False, ipm_iters=ipm_iters, message=f"SOS opt IPM failed: {res.get('status')}")
        Q_float = res["X"][0]

        # Try exact rational orthogonal projection directly first; if optimal Q* sits on
        # the PSD boundary (rank-deficient, as occurs whenever p(x) attains its global min!),
        # step gamma slightly below gamma_ipm and run max-margin interior Gram SDP (Mode A)!
        Q_q = None
        gamma_cert = None
        for denom_try in (max_denom, 10**9):
            proj = _try_rational_primal_projection([[Ar] for Ar in A_nc], b_nc, [Q_float], max_denom=denom_try)
            if proj is not None:
                Q_q = proj[0][0]
                gamma_cert = c_0 - _sym_inner(A_0, Q_q)
                break
        if Q_q is None:
            gamma_ipm = float(c_0) - res["p_obj"]
            for exp in (-7, -6, -5, -4, -3):
                step_d = Fraction(1, 10 ** (-exp))
                # Round gamma_ipm - step_d downward to a clean rational
                g_try = _to_frac(gamma_ipm - float(step_d), max(10**7, 10 ** (-exp + 2)))
                sub = certify_sos_polynomial(
                    poly_in, var_names, monomials,
                    target_lower_bound=g_try,
                    max_denom=max(max_denom, 10**7),
                    ipm_tol=ipm_tol,
                    model_name=model_name,
                    cert_path=cert_path,
                )
                if sub.certified_exact:
                    sub.ipm_iters += ipm_iters
                    return sub
        if Q_q is None or gamma_cert is None:
            return SosCertResult(
                certified_exact=False,
                ipm_iters=ipm_iters,
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                message="Could not project Gram matrix into exact rational PSD cone",
            )

    # Exact zero-square-root LDL^T decomposition of Q_q: P^T Q_q P = L diag(D) L^T
    # Wait: Q_q = (P L) diag(D) (P L)^T!
    # Therefore v(x)^T Q_q v(x) = sum_{k=0}^{r-1} D[k] * ( (P L)_{:, k}^T v(x) )^2 !!
    cert_q = certify_psd_ldl(Q_q)
    assert cert_q.is_psd and cert_q.perm is not None and cert_q.L is not None and cert_q.D is not None
    rank = cert_q.rank
    perm = cert_q.perm
    L_mat = cert_q.L
    D_vec = cert_q.D

    weights: List[Fraction] = []
    factors: List[Dict[Tuple[int, ...], Fraction]] = []
    for k_idx in range(rank):
        dk = D_vec[k_idx]
        if dk <= 0:
            continue
        # Column k_idx of (P L): entry perm[i] is L[i][k_idx]
        poly_k: Dict[Tuple[int, ...], Fraction] = {}
        for i in range(N):
            coeff = L_mat[i][k_idx]
            if coeff != 0:
                mon = mons[perm[i]]
                poly_k[mon] = poly_k.get(mon, Fraction(0)) + coeff
        weights.append(dk)
        factors.append(poly_k)

    # ZERO-TRUST EXACT POLYNOMIAL IDENTITY CHECK: gamma_cert + sum_k d_k * q_k(x)^2 == poly_q(x)
    reconstructed: Dict[Tuple[int, ...], Fraction] = {}
    if gamma_cert != 0:
        reconstructed[zero_mon] = gamma_cert
    for dk, qk in zip(weights, factors):
        items = list(qk.items())
        for a_idx, (ma, ca) in enumerate(items):
            prod = _poly_add_mon(ma, ma)
            reconstructed[prod] = reconstructed.get(prod, Fraction(0)) + dk * ca * ca
            for b_idx in range(a_idx + 1, len(items)):
                mb, cb = items[b_idx]
                prod = _poly_add_mon(ma, mb)
                reconstructed[prod] = reconstructed.get(prod, Fraction(0)) + Fraction(2) * dk * ca * cb
    # Remove exact zeros
    reconstructed = {m_k: v_k for m_k, v_k in reconstructed.items() if v_k != 0}
    assert reconstructed == poly_q, f"Exact SOS polynomial identity mismatch!\nGot: {reconstructed}\nExp: {poly_q}"

    cert_dict = build_sos_certificate_dict(
        poly_q=poly_q,
        var_names=list(var_names),
        lower_bound=gamma_cert,
        weights=weights,
        factors=factors,
        model_name=model_name,
    )
    if cert_path:
        export_certificate(cert_dict, cert_path)

    return SosCertResult(
        certified_exact=True,
        lower_bound=gamma_cert,
        rank=len(weights),
        weights=weights,
        factors=factors,
        gram_matrix=Q_q,
        gram_ldl={"perm": perm, "L": L_mat, "D": D_vec, "rank": rank},
        certificate=cert_dict,
        ipm_iters=ipm_iters,
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        message=f"VERIFIED EXACT SOS: p(x) >= {gamma_cert} ({len(weights)} rational square terms)",
    )


# =============================================================================
# 6. Algorithm 1 (SDP-IFR): Scale-Invariant Multi-Block SDP Facial Reduction
# =============================================================================

@dataclass
class MultiScaleSdpResult:
    status: str  # 'EXACT_Q', 'HYBRID_CORE', 'FAILED'
    certified_exact: bool
    X: Optional[List[List[List[Fraction]]]] = None
    y: Optional[List[Fraction]] = None
    S: Optional[List[List[List[Fraction]]]] = None
    p_obj: Optional[Fraction] = None
    d_obj: Optional[Fraction] = None
    rounds: int = 0
    ipm_iters: int = 0
    surviving_blocks: List[int] = field(default_factory=list)
    attempts: List[Dict[str, Any]] = field(default_factory=list)
    certificate: Optional[Dict[str, Any]] = None
    elapsed_ms: float = 0.0


def _pack_rows_rat(A_blocks: List[List[List[List[Fraction]]]], idxs: List[int]) -> List[List[Fraction]]:
    return [
        [v for j in idxs for v in _svec_dual_rational(A_blocks[i][j])]
        for i in range(len(A_blocks))
    ]


def _pack_cost_rat(C_blocks: List[List[List[Fraction]]], idxs: List[int]) -> List[Fraction]:
    return [v for j in idxs for v in _svec_dual_rational(C_blocks[j])]


def solve_sdp_multiscale(
    A_blocks_in: Sequence[Sequence[Sequence[Sequence[Any]]]],
    b_in: Sequence[Any],
    C_blocks_in: Sequence[Sequence[Sequence[Any]]],
    init_eps_probe: float = 1e-7,
    max_attempts: int = 3,
    model_name: str = "unnamed_multiscale_sdp",
    cert_path: Optional[str] = None,
) -> MultiScaleSdpResult:
    """
    Algorithm 1 (`SDP-IFR`) from Paper 6: Scale-Invariant Multi-Block SDP Facial Reduction
    across 10^10..10^400+ dynamic ranges with zero-false-positive exact LDL^T certification
    and SHA-256 `FacetEx-SDP-Cert-v1` export (when exact Q recovery succeeds).
    """
    t0 = time.perf_counter()
    m0 = len(b_in)
    k0 = len(C_blocks_in)
    A0 = [[_mat_frac(A_blocks_in[i][j]) for j in range(k0)] for i in range(m0)]
    b0 = _vec_frac(b_in)
    C0 = [_mat_frac(C_blocks_in[j]) for j in range(k0)]

    eps_probe = init_eps_probe
    attempts_log: List[Dict[str, Any]] = []

    for attempt in range(1, max_attempts + 1):
        active = list(range(k0))
        A_cur, b_cur, C_cur = A0, b0, C0
        history: List[Dict[str, Any]] = []
        total_iters = 0
        rounds = 0
        eta = math.sqrt(eps_probe)
        peel_ok = True

        while active:
            # Remove redundant rows exactly
            if b_cur:
                flat = _pack_rows_rat(A_cur, list(range(len(active))))
                piv = _independent_row_indices(flat)
                aug_piv = _independent_row_indices([flat[i] + [b_cur[i]] for i in range(len(b_cur))])
                if len(aug_piv) > len(piv):
                    peel_ok = False
                    break
                if len(piv) < len(b_cur):
                    history.append({"type": "REDUNDANT_ROWS", "orig_m": len(b_cur), "kept_rows": piv})
                    A_cur = [A_cur[i] for i in piv]
                    b_cur = [b_cur[i] for i in piv]

            m_cur, k_cur = len(b_cur), len(active)
            if m_cur == 0:
                if all(certify_psd_ldl(C_cur[j]).is_psd for j in range(k_cur)):
                    history.append({"type": "LOCK_ZERO_ALL", "active": active[:], "C_prev": C_cur})
                    active = []
                    break
                peel_ok = False
                break

            beta = max((abs(v) for v in b_cur), default=Fraction(1)) or Fraction(1)
            gamma = max((abs(v) for M in C_cur for row in M for v in row), default=Fraction(1)) or Fraction(1)
            A_f = [[[[float(v) for v in row] for row in A_cur[i][j]] for j in range(k_cur)] for i in range(m_cur)]
            b_reg = [
                float(b_cur[i] / beta) + eta * sum(sum(A_f[i][j][r][r] for r in range(len(A_f[i][j]))) for j in range(k_cur))
                for i in range(m_cur)
            ]
            C_reg = [
                [[float(C_cur[j][r][c] / gamma) + (eta if r == c else 0.0) for c in range(len(C_cur[j]))] for r in range(len(C_cur[j]))]
                for j in range(k_cur)
            ]

            rounds += 1
            res = nt_ipm_sdp_f64(A_f, b_reg, C_reg, tol=eps_probe, max_iter=60)
            total_iters += res.get("iters", 0)
            if res["status"] != "OPTIMAL":
                break

            I_D, I_P = [], []
            for pos in range(k_cur):
                xe, _ = _jacobi_eigh_f64(res["X"][pos])
                se, _ = _jacobi_eigh_f64(res["S"][pos])
                if se[0] > 30.0 * eta and _f_frob(res["X"][pos]) < 20.0 * eta:
                    I_D.append(pos)
                elif xe[0] > 30.0 * eta and _f_frob(res["S"][pos]) < 20.0 * eta:
                    I_P.append(pos)

            if not I_D and not I_P:
                break

            if I_D:
                keep = [p for p in range(k_cur) if p not in I_D]
                history.append({"type": "DELETE_ID", "k_prev": k_cur, "I_D": I_D[:], "keep_pos": keep[:], "A_prev": A_cur, "C_prev": C_cur})
                A_cur = [[A_cur[i][p] for p in keep] for i in range(m_cur)]
                C_cur = [C_cur[p] for p in keep]
                active = [active[p] for p in keep]
                pmap = {old: new for new, old in enumerate(keep)}
                I_P = [pmap[p] for p in I_P if p in pmap]
                k_cur = len(active)

            if I_P:
                keep = [p for p in range(k_cur) if p not in I_P]
                M_dual = _mat_T(_pack_rows_rat(A_cur, I_P))
                rhs_dual = _pack_cost_rat(C_cur, I_P)
                y0, U_cols = _solve_linear_exact(M_dual, rhs_dual)
                if y0 is None:
                    peel_ok = False
                    break
                history.append({
                    "type": "ELIM_IP", "k_prev": k_cur, "m_prev": m_cur, "I_P": I_P[:], "keep_pos": keep[:],
                    "ns_IP": [len(C_cur[p]) for p in I_P], "A_prev": A_cur, "b_prev": b_cur, "C_prev": C_cur,
                    "y0": y0, "U_cols": U_cols,
                })
                A_new, b_new = [], []
                for u_vec in U_cols:
                    row_blks = []
                    for p in keep:
                        nj = len(C_cur[p])
                        acc = _mat_zero(nj, nj)
                        for i in range(m_cur):
                            if u_vec[i] != 0:
                                acc = _mat_add(acc, A_cur[i][p], u_vec[i])
                        row_blks.append(acc)
                    A_new.append(row_blks)
                    b_new.append(sum((u_vec[i] * b_cur[i] for i in range(m_cur)), Fraction(0)))
                C_new = []
                for p in keep:
                    acc = [row[:] for row in C_cur[p]]
                    for i in range(m_cur):
                        if y0[i] != 0:
                            acc = _mat_add(acc, A_cur[i][p], -y0[i])
                    C_new.append(acc)
                A_cur, b_cur, C_cur = A_new, b_new, C_new
                active = [active[p] for p in keep]

        if not peel_ok:
            attempts_log.append({"attempt": attempt, "eps_probe": eps_probe, "accepted": False, "reason": "elim_inconsistent"})
            eps_probe = max(1e-13, eps_probe * eps_probe)
            continue

        is_exact = (len(active) == 0)
        if is_exact:
            if any(v != 0 for v in b_cur):
                attempts_log.append({"attempt": attempt, "eps_probe": eps_probe, "accepted": False, "reason": "nonzero_b"})
                eps_probe = max(1e-13, eps_probe * eps_probe)
                continue
            X_cur, y_cur, S_cur = [], [Fraction(0)] * len(b_cur), []
        else:
            m_cur, k_cur = len(b_cur), len(active)
            beta = max((abs(v) for v in b_cur), default=Fraction(1)) or Fraction(1)
            gamma = max((abs(v) for M in C_cur for row in M for v in row), default=Fraction(1)) or Fraction(1)
            A_f = [[[[float(v) for v in row] for row in A_cur[i][j]] for j in range(k_cur)] for i in range(m_cur)]
            b_f = [float(v / beta) for v in b_cur]
            C_f = [[[float(v / gamma) for v in row] for row in C_cur[j]] for j in range(k_cur)]
            core = nt_ipm_sdp_f64(A_f, b_f, C_f, tol=1e-11, max_iter=80)
            total_iters += core.get("iters", 0)
            if core["status"] != "OPTIMAL":
                attempts_log.append({"attempt": attempt, "eps_probe": eps_probe, "accepted": False, "reason": f"core_{core['status']}"})
                eps_probe = max(1e-13, eps_probe * eps_probe)
                continue
            X_cur = [[[_to_frac(core["X"][j][r][c]) * beta for c in range(len(C_cur[j]))] for r in range(len(C_cur[j]))] for j in range(k_cur)]
            y_cur = [_to_frac(v) * gamma for v in core["y"]]
            S_cur = [[[_to_frac(core["S"][j][r][c]) * gamma for c in range(len(C_cur[j]))] for r in range(len(C_cur[j]))] for j in range(k_cur)]

        # Back-substitution
        back_ok = True
        for rec in reversed(history):
            rt = rec["type"]
            if rt == "LOCK_ZERO_ALL":
                X_cur = [_mat_zero(len(rec["C_prev"][j]), len(rec["C_prev"][j])) for j in range(len(rec["active"]))]
                y_cur = []
                S_cur = rec["C_prev"]
            elif rt == "REDUNDANT_ROWS":
                yf = [Fraction(0)] * rec["orig_m"]
                for idx, oi in enumerate(rec["kept_rows"]):
                    yf[oi] = y_cur[idx]
                y_cur = yf
            elif rt == "ELIM_IP":
                m_prev, y0, U_cols = rec["m_prev"], rec["y0"], rec["U_cols"]
                y_prev = [y0[i] + sum((U_cols[r_i][i] * y_cur[r_i] for r_i in range(len(U_cols))), Fraction(0)) for i in range(m_prev)]
                A_prev, b_prev, keep, I_P, ns_IP = rec["A_prev"], rec["b_prev"], rec["keep_pos"], rec["I_P"], rec["ns_IP"]
                rhs_x = [b_prev[i] - sum((_sym_inner(A_prev[i][op], X_cur[nj]) for nj, op in enumerate(keep)), Fraction(0)) for i in range(m_prev)]
                flat_IP = _pack_rows_rat(A_prev, I_P)
                if is_exact:
                    x_ip, _ = _solve_linear_exact(flat_IP, rhs_x)
                else:
                    piv = _independent_row_indices(flat_IP)
                    x_ip, _ = _solve_linear_exact([flat_IP[r] for r in piv], [rhs_x[r] for r in piv])
                if x_ip is None:
                    back_ok = False
                    break
                X_ip, off = [], 0
                for nj in ns_IP:
                    dn = nj * (nj + 1) // 2
                    X_ip.append(_smat_rational(x_ip[off:off + dn], nj))
                    off += dn
                Xp: List[Optional[List[List[Fraction]]]] = [None] * rec["k_prev"]
                Sp: List[Optional[List[List[Fraction]]]] = [None] * rec["k_prev"]
                for idx_p, op in enumerate(I_P):
                    Xp[op] = X_ip[idx_p]
                    Sp[op] = _mat_zero(ns_IP[idx_p], ns_IP[idx_p])
                for nj, op in enumerate(keep):
                    Xp[op], Sp[op] = X_cur[nj], S_cur[nj]
                X_cur = [M for M in Xp if M is not None]
                S_cur = [M for M in Sp if M is not None]
                y_cur = y_prev
            elif rt == "DELETE_ID":
                A_prev, C_prev, I_D, keep = rec["A_prev"], rec["C_prev"], rec["I_D"], rec["keep_pos"]
                Xp = [None] * rec["k_prev"]
                Sp = [None] * rec["k_prev"]
                for op in I_D:
                    nj = len(C_prev[op])
                    Xp[op] = _mat_zero(nj, nj)
                    Sm = [row[:] for row in C_prev[op]]
                    for i, yi in enumerate(y_cur):
                        if yi != 0:
                            Sm = _mat_add(Sm, A_prev[i][op], -yi)
                    Sp[op] = Sm
                for nj, op in enumerate(keep):
                    Xp[op], Sp[op] = X_cur[nj], S_cur[nj]
                X_cur = [M for M in Xp if M is not None]
                S_cur = [M for M in Sp if M is not None]

        if not back_ok:
            attempts_log.append({"attempt": attempt, "eps_probe": eps_probe, "accepted": False, "reason": "backsub_fail"})
            eps_probe = max(1e-13, eps_probe * eps_probe)
            continue

        # Zero-false-positive exact LDL^T + KKT certification
        x_ldls, s_ldls = [], []
        psd_ok = True
        for j in range(k0):
            cx, cs = certify_psd_ldl(X_cur[j]), certify_psd_ldl(S_cur[j])
            if not cx.is_psd or not cs.is_psd:
                psd_ok = False
                break
            x_ldls.append({"perm": cx.perm, "L": cx.L, "D": cx.D, "rank": cx.rank})
            s_ldls.append({"perm": cs.perm, "L": cs.L, "D": cs.D, "rank": cs.rank})

        if is_exact:
            p_ok = all(sum((_sym_inner(A0[i][j], X_cur[j]) for j in range(k0)), Fraction(0)) == b0[i] for i in range(m0))
            S_chk = _build_S_blocks(A0, C0, y_cur)
            d_ok = (S_chk == S_cur)
            p_val = sum((_sym_inner(C0[j], X_cur[j]) for j in range(k0)), Fraction(0))
            d_val = sum((b0[i] * y_cur[i] for i in range(m0)), Fraction(0))
            if psd_ok and p_ok and d_ok and p_val == d_val:
                cert_dict = build_sdp_certificate_dict(
                    A_blocks=A0, b=b0, C_blocks=C0, status="EXACT_OPTIMAL",
                    y=y_cur, S_blocks=S_cur, S_ldl=s_ldls, X_blocks=X_cur, X_ldl=x_ldls, model_name=model_name,
                )
                if cert_path:
                    export_certificate(cert_dict, cert_path)
                attempts_log.append({"attempt": attempt, "eps_probe": eps_probe, "accepted": True, "mode": "EXACT_Q"})
                return MultiScaleSdpResult(
                    status="EXACT_Q", certified_exact=True, X=X_cur, y=y_cur, S=S_cur,
                    p_obj=p_val, d_obj=d_val, rounds=rounds, ipm_iters=total_iters,
                    surviving_blocks=[], attempts=attempts_log, certificate=cert_dict,
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                )
        else:
            max_rel = 0.0
            for i in range(m0):
                lhs = sum((_sym_inner(A0[i][j], X_cur[j]) for j in range(k0)), Fraction(0))
                err = float(abs(lhs - b0[i]) / abs(b0[i])) if b0[i] != 0 else float(abs(lhs))
                max_rel = max(max_rel, err)
            if psd_ok and max_rel < 1e-7:
                p_val = sum((_sym_inner(C0[j], X_cur[j]) for j in range(k0)), Fraction(0))
                d_val = sum((b0[i] * y_cur[i] for i in range(m0)), Fraction(0))
                attempts_log.append({"attempt": attempt, "eps_probe": eps_probe, "accepted": True, "mode": "HYBRID_CORE"})
                return MultiScaleSdpResult(
                    status="HYBRID_CORE", certified_exact=False, X=X_cur, y=y_cur, S=S_cur,
                    p_obj=p_val, d_obj=d_val, rounds=rounds, ipm_iters=total_iters,
                    surviving_blocks=active, attempts=attempts_log,
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                )

        attempts_log.append({"attempt": attempt, "eps_probe": eps_probe, "accepted": False, "reason": "cert_rejected"})
        eps_probe = max(1e-13, eps_probe * eps_probe)

    return MultiScaleSdpResult(status="FAILED", certified_exact=False, attempts=attempts_log, elapsed_ms=(time.perf_counter() - t0) * 1000.0)
