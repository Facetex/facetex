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
import ctypes
from dataclasses import dataclass, field
from fractions import Fraction
import math
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

from ._core import (
    _lib,
    FX_OK,
    FX_SDP_FAIL_NEG_DIAG,
    FX_SDP_FAIL_OFFDIAG_ZERO_DIAG,
    SdpLdlStats,
    SdpPolytopeStats,
    pack_upper_sym_matrix,
    to_c_qstr,
    unpack_q_array,
)
from .verify import (
    build_sdp_certificate_dict,
    build_sos_certificate_dict,
    build_interval_sdp_certificate_dict,
    build_polytope_psd_certificate_dict,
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


def _to_frac_exact(v: Any) -> Fraction:
    """Lossless exact rational conversion (NO limit_denominator rounding on IEEE-754 floats!)."""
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
    return Fraction(float(v))


def _mat_frac_exact(M: Sequence[Sequence[Any]]) -> List[List[Fraction]]:
    return [[_to_frac_exact(x) for x in row] for row in M]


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
    backend: str = "python"
    used_bareiss: bool = False
    max_pivot_bits: int = 0
    elapsed_ms: float = 0.0
    factor_ms: float = 0.0


def _certify_psd_ldl_c(
    X: List[List[Fraction]],
    *,
    compute_factors: bool = True,
    verify_in_python: bool = False,
) -> PsdCertResult:
    """Native C11+GMP fraction-free symmetric Bareiss O(n^3) zero-sqrt LDL^T."""
    t0 = time.perf_counter()
    n = len(X)
    if n == 0:
        return PsdCertResult(
            is_psd=True, is_pd=True, rank=0, perm=[], L=[], D=[],
            kernel_basis=[], range_basis=[], reason="exact_ldl_psd",
            backend="c_gmp", used_bareiss=True,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        )

    X_arr, _x_keep = pack_upper_sym_matrix(X)
    n_lower = n * (n - 1) // 2
    perm_out = (ctypes.c_int * n)() if compute_factors else None
    L_ptrs = (ctypes.c_void_p * max(1, n_lower))() if (compute_factors and n_lower > 0) else None
    D_ptrs = (ctypes.c_void_p * n)() if compute_factors else None
    v_ptrs = (ctypes.c_void_p * n)()
    vXv_ptr = ctypes.c_void_p()
    st = SdpLdlStats()

    rc = _lib.fx_sdp_certify_psd_ldl_str(
        n,
        X_arr,
        1 if compute_factors else 0,
        perm_out,
        L_ptrs,
        D_ptrs,
        v_ptrs,
        ctypes.byref(vXv_ptr),
        ctypes.byref(st),
    )
    if rc != FX_OK:
        raise RuntimeError(f"fx_sdp_certify_psd_ldl_str failed with rc={rc}")

    if not st.is_psd:
        witness_v = unpack_q_array(v_ptrs, n)
        vXv = Fraction(ctypes.cast(vXv_ptr, ctypes.c_char_p).value.decode("ascii"))
        _lib.fx_free_str(vXv_ptr)
        reason = (
            "negative_schur_diagonal"
            if st.fail_reason == FX_SDP_FAIL_NEG_DIAG
            else "nonzero_offdiag_zero_diag"
        )
        return PsdCertResult(
            is_psd=False,
            is_pd=False,
            rank=int(st.rank),
            witness_v=witness_v,
            vXv=vXv,
            reason=reason,
            backend="c_gmp",
            used_bareiss=bool(st.used_bareiss),
            max_pivot_bits=int(st.max_pivot_bits),
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            factor_ms=float(st.factor_ms),
        )

    rank = int(st.rank)
    perm = L = D = ker_cols = ran_cols = None
    if compute_factors:
        perm = [int(perm_out[i]) for i in range(n)]
        D = unpack_q_array(D_ptrs, n)
        L_low = unpack_q_array(L_ptrs, n_lower) if n_lower > 0 else []
        L = [[Fraction(0)] * n for _ in range(n)]
        off = 0
        for i in range(n):
            L[i][i] = Fraction(1)
            for j in range(i):
                L[i][j] = L_low[off]
                off += 1

        if verify_in_python:
            LD = [[L[i][t] * D[t] for t in range(i + 1)] for i in range(n)]
            for i in range(n):
                LDi = LD[i]
                Xpi = X[perm[i]]
                for j in range(i, n):
                    Lj = L[j]
                    rhs = Fraction(0)
                    for t in range(i + 1):
                        a = LDi[t]
                        if a != 0:
                            b = Lj[t]
                            if b != 0:
                                rhs += a * b
                    if Xpi[perm[j]] != rhs:
                        raise AssertionError(f"C Bareiss LDL mismatch at ({i},{j})")

        ker_cols = []
        for t in range(rank, n):
            z = [Fraction(0)] * n
            z[t] = Fraction(1)
            for i in range(n - 1, -1, -1):
                s = z[i]
                for j in range(i + 1, n):
                    if L[j][i] != 0 and z[j] != 0:
                        s -= L[j][i] * z[j]
                z[i] = s
            v = [Fraction(0)] * n
            for i in range(n):
                v[perm[i]] = z[i]
            ker_cols.append(v)

        ran_cols = []
        for t in range(rank):
            col = [Fraction(0)] * n
            for i in range(n):
                col[perm[i]] = L[i][t]
            ran_cols.append(col)

    return PsdCertResult(
        is_psd=True,
        is_pd=bool(st.is_pd),
        rank=rank,
        perm=perm,
        L=L,
        D=D,
        kernel_basis=ker_cols,
        range_basis=ran_cols,
        reason="exact_ldl_psd",
        backend="c_gmp",
        used_bareiss=bool(st.used_bareiss),
        max_pivot_bits=int(st.max_pivot_bits),
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        factor_ms=float(st.factor_ms),
    )


def certify_psd_ldl(
    X_in: Sequence[Sequence[Any]],
    *,
    backend: str = "auto",
    compute_factors: bool = True,
    verify_in_python: bool = False,
) -> PsdCertResult:
    """
    Theorem 1 (Part 1): Exact O(n^3) zero-square-root rational symmetric pivoted
    congruence P^T X P = L diag(D) L^T deciding X in S_+^n (and S_++^n).

    v4.2: Uses native C11+GMP fraction-free Bareiss LDL^T (`backend="auto"|"c"`)
    by default, with pure-Python `fractions.Fraction` fallback (`backend="python"`).
    """
    X = _mat_frac_exact(X_in)
    n = len(X)
    if not _is_symmetric(X):
        raise ValueError("certify_psd_ldl requires a symmetric matrix")

    if backend in ("auto", "c"):
        return _certify_psd_ldl_c(
            X, compute_factors=compute_factors, verify_in_python=verify_in_python
        )
    if backend != "python":
        raise ValueError(f"Unknown backend: {backend!r} (expected 'auto', 'c', or 'python')")

    t0 = time.perf_counter()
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
                    is_psd=False, is_pd=False, rank=k, witness_v=v, vXv=val,
                    reason="negative_schur_diagonal", backend="python",
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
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
                            is_psd=False, is_pd=False, rank=k, witness_v=v, vXv=val,
                            reason="nonzero_offdiag_zero_diag", backend="python",
                            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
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

    # Self-verify exact identity P^T X P == L diag(D) L^T (fast lower-tri LD check)
    LD = [[L[i][t] * D[t] for t in range(min(i + 1, rank))] for i in range(n)]
    for i in range(n):
        LDi = LD[i]
        m_t = len(LDi)
        Xpi = X[perm[i]]
        for j in range(i, n):
            Lj = L[j]
            rhs = Fraction(0)
            for t in range(m_t):
                a = LDi[t]
                if a != 0:
                    b = Lj[t]
                    if b != 0:
                        rhs += a * b
            assert Xpi[perm[j]] == rhs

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

    max_bits = max((max(v.numerator.bit_length(), v.denominator.bit_length()) for v in D[:rank]), default=0)
    dt_ms = (time.perf_counter() - t0) * 1000.0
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
        backend="python",
        used_bareiss=False,
        max_pivot_bits=max_bits,
        elapsed_ms=dt_ms,
        factor_ms=dt_ms,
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


# =============================================================================
# 8. v4.2: Exact Interval-Matrix SDP, Spectral Upper Bounds & Polytope Exclusion
# =============================================================================

try:
    import numpy as _np
except Exception:
    _np = None


def _snap_dyadic_floor(q: Fraction, bits: int) -> Fraction:
    """Exact floor(2^bits * q) / 2^bits with zero floating-point arithmetic."""
    return Fraction((q.numerator << bits) // q.denominator, 1 << bits)


def _snap_dyadic_ceil(q: Fraction, bits: int) -> Fraction:
    """Exact ceil(2^bits * q) / 2^bits with zero floating-point arithmetic."""
    num = q.numerator << bits
    den = q.denominator
    return Fraction(-((-num) // den), 1 << bits)


def _snap_dyadic_nearest(q: Fraction, bits: int) -> Fraction:
    """Exact nearest multiple of 2^(-bits) with zero floating-point arithmetic."""
    num2 = (q.numerator << (bits + 1)) + q.denominator
    den2 = q.denominator << 1
    return Fraction(num2 // den2, 1 << bits)


def _exact_ceil_sqrt_dyadic(q_sq: Fraction, bits: int) -> Fraction:
    """Exact ceil(sqrt(q_sq) * 2^bits) / 2^bits via math.isqrt (overflow-proof, zero floats)."""
    if q_sq <= 0:
        return Fraction(0)
    p = q_sq.numerator << (2 * bits)
    q = q_sq.denominator
    n_ceil = (p + q - 1) // q
    k = math.isqrt(n_ceil)
    if k * k < n_ceil:
        k += 1
    out = Fraction(k, 1 << bits)
    assert out * out >= q_sq
    return out


def _quantize_positive_dyadic(x: float, sig_bits: int = 8) -> Fraction:
    """Quantize a positive float to a compact positive dyadic rational (handles wide dynamic range)."""
    if not math.isfinite(x) or x <= 0.0:
        return Fraction(1)
    m, e = math.frexp(x)  # x = m * 2^e, 0.5 <= m < 1.0
    scale = 1 << sig_bits
    k = max(1, int(round(m * scale)))
    shift = e - sig_bits
    if shift >= 0:
        return Fraction(k << shift, 1)
    return Fraction(k, 1 << (-shift))


def _f64_chol_margin(H_f: List[List[float]]) -> Tuple[bool, float]:
    """Fast heuristic float64 Cholesky check (never trusted for certification; screening only)."""
    n = len(H_f)
    if n == 0:
        return True, 1.0
    if _np is not None:
        arr = _np.asarray(H_f, dtype=_np.float64)
        try:
            L = _np.linalg.cholesky(arr)
            dmin = float(_np.min(_np.diag(L)))
            return (dmin > 0.0 and math.isfinite(dmin)), dmin * dmin
        except _np.linalg.LinAlgError:
            return False, -1.0
    # Pure-Python fallback
    L = [[0.0] * n for _ in range(n)]
    min_d = float("inf")
    for i in range(n):
        for j in range(i):
            s = H_f[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            L[i][j] = s / L[j][j]
        diag = H_f[i][i] - sum(L[i][k] * L[i][k] for k in range(i))
        if diag <= 0.0 or not math.isfinite(diag):
            return False, -1.0
        if diag < min_d:
            min_d = diag
        L[i][i] = math.sqrt(diag)
    return True, min_d


def _compute_pf_scaling(
    E_f: List[List[float]],
    diag_lo_f: List[float],
    *,
    relative: bool = False,
) -> List[Fraction]:
    """
    Approximate Perron-Frobenius scaling vector d in Q_{>0}^n minimizing
    max_i (1/d_i) sum_{j!=i} E_ij d_j (or relative to diagonal margin diag_lo_f[i]).
    """
    n = len(E_f)
    if n <= 1:
        return [Fraction(1)] * n
    max_e = max((E_f[i][j] for i in range(n) for j in range(i + 1, n)), default=0.0)
    if max_e <= 0.0:
        return [Fraction(1)] * n

    if relative:
        dmax = max((max(v, 0.0) for v in diag_lo_f), default=1.0)
        floor_d = max(1e-12 * max(dmax, 1.0), 1e-30)
        s = [math.sqrt(max(diag_lo_f[i], floor_d)) for i in range(n)]
    else:
        s = [1.0] * n

    eps = 1e-12 * max_e
    if _np is not None:
        E_arr = _np.asarray(E_f, dtype=_np.float64)
        s_arr = _np.asarray(s, dtype=_np.float64)
        inv_s = 1.0 / s_arr
        M = (E_arr * inv_s[:, None]) * inv_s[None, :]
        _np.fill_diagonal(M, 0.0)
        m_max = float(_np.max(M))
        if m_max <= 0.0 or not math.isfinite(m_max):
            return [Fraction(1)] * n
        M = M + (1e-12 * m_max)
        u = _np.ones(n, dtype=_np.float64) / math.sqrt(n)
        for _ in range(32):
            u_next = M @ u
            nrm = float(_np.linalg.norm(u_next))
            if nrm <= 0.0 or not math.isfinite(nrm):
                return [Fraction(1)] * n
            u = u_next / nrm
        d_raw = u * inv_s
        med = float(_np.median(d_raw))
        if med > 0.0 and math.isfinite(med):
            d_raw = d_raw / med
        return [_quantize_positive_dyadic(float(v), sig_bits=8) for v in d_raw]

    u = [1.0 / math.sqrt(n)] * n
    for _ in range(28):
        u_next = [0.0] * n
        for i in range(n):
            si = s[i]
            acc = 0.0
            for j in range(n):
                if j != i:
                    acc += (E_f[i][j] + eps) / (si * s[j]) * u[j]
            u_next[i] = acc
        nrm = math.sqrt(sum(v * v for v in u_next))
        if nrm <= 0.0 or not math.isfinite(nrm):
            return [Fraction(1)] * n
        u = [v / nrm for v in u_next]
    d_raw = [u[i] / s[i] for i in range(n)]
    d_sorted = sorted(d_raw)
    med = d_sorted[n // 2]
    if med > 0.0:
        d_raw = [v / med for v in d_raw]
    return [_quantize_positive_dyadic(v, sig_bits=8) for v in d_raw]


def _build_interval_reduced_matrix(
    M_lo: List[List[Fraction]],
    M_hi: List[List[Fraction]],
    *,
    snap_bits: Optional[int],
    pad_mode: str,
    scaling_d: Optional[List[Fraction]] = None,
) -> Tuple[List[List[Fraction]], List[List[Fraction]], Optional[List[Fraction]], Optional[Fraction]]:
    """
    Construct exact rational M_snap and reduced matrix H = M_snap - R such that
    for EVERY symmetric M in [M_lo, M_hi], M - H >= 0 identically (zero floats!).
    """
    n = len(M_lo)
    M_snap = [[Fraction(0)] * n for _ in range(n)]
    e_off: List[Tuple[int, int, Fraction]] = []

    for i in range(n):
        if snap_bits is None:
            M_snap[i][i] = M_lo[i][i]
        else:
            M_snap[i][i] = _snap_dyadic_floor(M_lo[i][i], snap_bits)
        for j in range(i + 1, n):
            mid = (M_lo[i][j] + M_hi[i][j]) / 2
            ms = mid if snap_bits is None else _snap_dyadic_nearest(mid, snap_bits)
            M_snap[i][j] = M_snap[j][i] = ms
            e1 = M_hi[i][j] - ms
            e2 = ms - M_lo[i][j]
            eij = e1 if e1 >= e2 else e2
            if eij > 0:
                e_off.append((i, j, eij))

    H = [row[:] for row in M_snap]
    if pad_mode == "d_scaled_gershgorin":
        d_vec = scaling_d if scaling_d is not None else [Fraction(1)] * n
        row_acc = [Fraction(0)] * n
        for i, j, eij in e_off:
            row_acc[i] += eij * d_vec[j]
            row_acc[j] += eij * d_vec[i]
        diag_pad: List[Fraction] = []
        for i in range(n):
            ri = row_acc[i] / d_vec[i]
            if snap_bits is not None and ri > 0:
                ri = _snap_dyadic_ceil(ri, snap_bits)
            diag_pad.append(ri)
            H[i][i] -= ri
        return M_snap, H, diag_pad, None

    if pad_mode == "frobenius":
        err_sq = Fraction(0)
        for _, _, eij in e_off:
            err_sq += Fraction(2) * eij * eij
        den_bits = snap_bits if snap_bits is not None else 48
        delta_f = _exact_ceil_sqrt_dyadic(err_sq, den_bits)
        for i in range(n):
            H[i][i] -= delta_f
        return M_snap, H, None, delta_f

    raise ValueError(f"Unsupported pad_mode: {pad_mode!r}")


@dataclass
class IntervalPsdCertResult:
    certified_psd: bool
    certified_pd: bool
    n: int
    rank: int
    pad_mode: str
    snap_bits: Optional[int]
    M_snap: Optional[List[List[Fraction]]] = None
    scaling_d: Optional[List[Fraction]] = None
    diag_pad: Optional[List[Fraction]] = None
    frobenius_delta: Optional[Fraction] = None
    H_cert: Optional[PsdCertResult] = None
    max_pivot_bits: int = 0
    elapsed_ms: float = 0.0
    ldl_ms: float = 0.0
    certificate: Optional[dict] = None
    reason: str = "ok"


def certify_interval_psd(
    M_lo_in: Sequence[Sequence[Any]],
    M_hi_in: Sequence[Sequence[Any]],
    *,
    strict_pd: bool = True,
    pad_mode: str = "auto",
    snap_bits: Any = "auto",
    scaling_d: Optional[Sequence[Any]] = None,
    backend: str = "auto",
    compute_factors: bool = True,
    model_name: str = "unnamed_interval_psd",
    cert_path: Optional[str] = None,
) -> IntervalPsdCertResult:
    """
    v4.2 Exact Interval-Matrix PSD/PD Certifier (`FacetEx-IntervalSDP-Cert-v1`).

    Proves in 100% rigorous exact rational arithmetic (ZERO floats, ZERO square roots!)
    that EVERY symmetric matrix M satisfying M_lo <= M <= M_hi entrywise is positive
    definite (M > 0, if `strict_pd=True`) or positive semidefinite (M >= 0).

    Uses:
      1. Exact asymmetric diagonal floor (M_snap[i][i] <= M_lo[i][i]; upper diagonal
         bounds never waste margin).
      2. Margin-aware adaptive dyadic snapping (cuts Bareiss pivot bit-lengths and
         certificate sizes dramatically while keeping all errors strictly accounted for).
      3. Perron-Frobenius / relative-diagonal D-scaled Rump/SOS diagonal padding
         (r_i * d_i >= sum_{j!=i} e_ij * d_j) and exact squared-Frobenius padding
         (delta_F^2 >= 2 * sum_{i<j} e_ij^2).
      4. Native C11+GMP fraction-free Bareiss zero-sqrt LDL^T certification.
    """
    t0 = time.perf_counter()
    M_lo = _mat_frac_exact(M_lo_in)
    M_hi = _mat_frac_exact(M_hi_in)
    n = len(M_lo)
    if len(M_hi) != n or not _is_symmetric(M_lo) or not _is_symmetric(M_hi):
        raise ValueError("certify_interval_psd requires symmetric M_lo and M_hi of equal order")
    for i in range(n):
        for j in range(i, n):
            if M_lo[i][j] > M_hi[i][j]:
                raise ValueError(f"Invalid interval at ({i},{j}): M_lo > M_hi")

    if n == 0:
        h_cert = certify_psd_ldl([], backend=backend, compute_factors=compute_factors)
        return IntervalPsdCertResult(
            certified_psd=True, certified_pd=True, n=0, rank=0,
            pad_mode="d_scaled_gershgorin", snap_bits=None, M_snap=[],
            scaling_d=[], diag_pad=[], H_cert=h_cert,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        )

    # Precompute float64 midpoint/radius for heuristic candidate screening ONLY
    mid_f = [[0.0] * n for _ in range(n)]
    rad_f = [[0.0] * n for _ in range(n)]
    diag_lo_f = [0.0] * n
    f64_ok = True
    try:
        for i in range(n):
            diag_lo_f[i] = float(M_lo[i][i])
            mid_f[i][i] = diag_lo_f[i]
            for j in range(i + 1, n):
                lo_v = float(M_lo[i][j])
                hi_v = float(M_hi[i][j])
                m_v = 0.5 * (lo_v + hi_v)
                r_v = 0.5 * (hi_v - lo_v)
                mid_f[i][j] = mid_f[j][i] = m_v
                rad_f[i][j] = rad_f[j][i] = r_v
                if not (math.isfinite(m_v) and math.isfinite(r_v)):
                    f64_ok = False
    except OverflowError:
        f64_ok = False

    # Build candidate (pad_mode, scaling_d) strategies
    user_d = [_to_frac_exact(v) for v in scaling_d] if scaling_d is not None else None
    if user_d is not None:
        if len(user_d) != n or any(v <= 0 for v in user_d):
            raise ValueError("scaling_d must have length n with strictly positive entries")

    d_ones = [Fraction(1)] * n
    candidates: List[Tuple[str, Optional[List[Fraction]]]] = []
    if pad_mode == "d_scaled_gershgorin":
        if user_d is not None:
            candidates.append(("d_scaled_gershgorin", user_d))
        else:
            candidates.append(("d_scaled_gershgorin", d_ones))
            if f64_ok and n >= 2:
                candidates.append(("d_scaled_gershgorin", _compute_pf_scaling(rad_f, diag_lo_f, relative=False)))
                candidates.append(("d_scaled_gershgorin", _compute_pf_scaling(rad_f, diag_lo_f, relative=True)))
    elif pad_mode == "frobenius":
        candidates.append(("frobenius", None))
    elif pad_mode == "auto":
        if user_d is not None:
            candidates.append(("d_scaled_gershgorin", user_d))
        candidates.append(("d_scaled_gershgorin", d_ones))
        if f64_ok and n >= 2:
            candidates.append(("d_scaled_gershgorin", _compute_pf_scaling(rad_f, diag_lo_f, relative=False)))
            candidates.append(("d_scaled_gershgorin", _compute_pf_scaling(rad_f, diag_lo_f, relative=True)))
        candidates.append(("frobenius", None))
    else:
        raise ValueError(f"Unknown pad_mode: {pad_mode!r}")

    # Deduplicate scaling vectors
    dedup_cands: List[Tuple[str, Optional[List[Fraction]]]] = []
    seen_keys = set()
    for pm, dv in candidates:
        key = (pm, tuple(dv) if dv is not None else None)
        if key not in seen_keys:
            seen_keys.add(key)
            dedup_cands.append((pm, dv))

    if snap_bits == "auto":
        bit_ladder: List[Optional[int]] = [10, 14, 18, 22, 26, 32, 42, None]
    elif snap_bits is None or isinstance(snap_bits, int):
        bit_ladder = [snap_bits]
    else:
        raise ValueError(f"Invalid snap_bits: {snap_bits!r}")

    # Heuristic float64 screening to jump straight to the coarsest working (bits, mode)
    ordered_trials: List[Tuple[Optional[int], str, Optional[List[Fraction]]]] = []
    if f64_ok and len(bit_ladder) > 1:
        # Screen each bit level via cheap float64 Cholesky before touching GMP!
        for b_try in bit_ladder:
            snap_err_f = 0.0 if b_try is None else (0.5 * (2.0 ** (-b_try)))
            best_for_b = None
            best_margin = -1.0
            for pm, dv in dedup_cands:
                H_f = [row[:] for row in mid_f]
                if b_try is not None:
                    for i in range(n):
                        H_f[i][i] -= 2.0 * snap_err_f
                if pm == "d_scaled_gershgorin":
                    df = [float(x) for x in dv]
                    for i in range(n):
                        acc = 0.0
                        for j in range(n):
                            if j != i:
                                acc += (rad_f[i][j] + snap_err_f) * df[j]
                        ri = acc / df[i] + (2.0 * snap_err_f if b_try is not None else 0.0)
                        H_f[i][i] -= ri
                else:
                    sq = 0.0
                    for i in range(n):
                        for j in range(i + 1, n):
                            e = rad_f[i][j] + snap_err_f
                            sq += 2.0 * e * e
                    delta = math.sqrt(sq) + (2.0 * snap_err_f if b_try is not None else 0.0)
                    for i in range(n):
                        H_f[i][i] -= delta
                ok_f, marg = _f64_chol_margin(H_f)
                if ok_f and marg > best_margin:
                    best_margin = marg
                    best_for_b = (b_try, pm, dv)
            if best_for_b is not None:
                ordered_trials.append(best_for_b)
        # Always append exact un-snapped fallback trials for boundary PSD / tight cases
        for pm, dv in dedup_cands:
            t = (None, pm, dv)
            if t not in ordered_trials:
                ordered_trials.append(t)
    else:
        for b_try in bit_ladder:
            for pm, dv in dedup_cands:
                ordered_trials.append((b_try, pm, dv))

    last_h_cert = None
    last_mode = dedup_cands[0][0]
    last_bits = bit_ladder[-1]

    for b_try, pm, dv in ordered_trials:
        M_snap, H, diag_pad, frob_delta = _build_interval_reduced_matrix(
            M_lo, M_hi, snap_bits=b_try, pad_mode=pm, scaling_d=dv
        )
        t_ldl0 = time.perf_counter()
        h_cert = certify_psd_ldl(H, backend=backend, compute_factors=compute_factors)
        ldl_ms = (time.perf_counter() - t_ldl0) * 1000.0
        last_h_cert = h_cert
        last_mode = pm
        last_bits = b_try

        ok = h_cert.is_pd if strict_pd else h_cert.is_psd
        if ok:
            cert_dict = None
            if compute_factors:
                cert_dict = build_interval_sdp_certificate_dict(
                    M_lo,
                    M_hi,
                    M_snap,
                    {"perm": h_cert.perm, "L": h_cert.L, "D": h_cert.D, "rank": h_cert.rank},
                    pad_mode=pm,
                    scaling_d=dv,
                    diag_pad=diag_pad,
                    frobenius_delta=frob_delta,
                    strict_pd=h_cert.is_pd,
                    model_name=model_name,
                )
                if cert_path:
                    export_certificate(cert_dict, cert_path)
            return IntervalPsdCertResult(
                certified_psd=True,
                certified_pd=h_cert.is_pd,
                n=n,
                rank=h_cert.rank,
                pad_mode=pm,
                snap_bits=b_try,
                M_snap=M_snap,
                scaling_d=dv,
                diag_pad=diag_pad,
                frobenius_delta=frob_delta,
                H_cert=h_cert,
                max_pivot_bits=h_cert.max_pivot_bits,
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                ldl_ms=ldl_ms,
                certificate=cert_dict,
                reason="certified_interval_pd" if h_cert.is_pd else "certified_interval_psd",
            )

    return IntervalPsdCertResult(
        certified_psd=False,
        certified_pd=False,
        n=n,
        rank=(last_h_cert.rank if last_h_cert else 0),
        pad_mode=last_mode,
        snap_bits=last_bits,
        H_cert=last_h_cert,
        max_pivot_bits=(last_h_cert.max_pivot_bits if last_h_cert else 0),
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        reason="interval_psd_not_certified",
    )


@dataclass
class IntervalSpectralUbResult:
    certified: bool
    theta: Optional[Fraction]
    n: int
    interval_cert: IntervalPsdCertResult
    elapsed_ms: float = 0.0


def certify_interval_spectral_ub(
    M_lo_in: Sequence[Sequence[Any]],
    M_hi_in: Sequence[Sequence[Any]],
    theta: Any = None,
    *,
    strict: bool = True,
    pad_mode: str = "auto",
    snap_bits: Any = "auto",
    backend: str = "auto",
    compute_factors: bool = True,
    theta_quant_denom: int = 10**6,
    model_name: str = "unnamed_interval_lmi",
    cert_path: Optional[str] = None,
) -> IntervalSpectralUbResult:
    """
    Certify lambda_max(M) < theta (or <= theta if strict=False) for ALL symmetric
    matrices M in [M_lo, M_hi] by certifying H = theta * I - M > 0 in exact Q.
    If `theta` is None, automatically computes a tight rational upper bound theta in Q.
    """
    t0 = time.perf_counter()
    M_lo = _mat_frac_exact(M_lo_in)
    M_hi = _mat_frac_exact(M_hi_in)
    n = len(M_lo)

    def _run_for_theta(th_q: Fraction) -> IntervalPsdCertResult:
        H_lo = [[(th_q - M_hi[i][j]) if i == j else -M_hi[i][j] for j in range(n)] for i in range(n)]
        H_hi = [[(th_q - M_lo[i][j]) if i == j else -M_lo[i][j] for j in range(n)] for i in range(n)]
        return certify_interval_psd(
            H_lo, H_hi, strict_pd=strict, pad_mode=pad_mode, snap_bits=snap_bits,
            backend=backend, compute_factors=compute_factors,
            model_name=model_name, cert_path=cert_path,
        )

    if theta is not None:
        th_q = _to_frac_exact(theta)
        res = _run_for_theta(th_q)
        return IntervalSpectralUbResult(
            certified=(res.certified_pd if strict else res.certified_psd),
            theta=th_q,
            n=n,
            interval_cert=res,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        )

    # Auto-discover tight exact rational upper bound theta using exact diag M_hi + off-diag pad
    m_eff_f = [
        [float(M_hi[i][i]) if i == j else 0.5 * float(M_lo[i][j] + M_hi[i][j]) for j in range(n)]
        for i in range(n)
    ]
    e_off_f = [
        [0.0 if i == j else 0.5 * float(M_hi[i][j] - M_lo[i][j]) for j in range(n)]
        for i in range(n)
    ]
    frob_off = math.sqrt(sum(2.0 * e_off_f[i][j] * e_off_f[i][j] for i in range(n) for j in range(i + 1, n)))
    if _np is not None:
        lmax_eff = float(_np.max(_np.linalg.eigvalsh(_np.asarray(m_eff_f, dtype=_np.float64))))
        rad_off_spec = float(_np.max(_np.linalg.eigvalsh(_np.asarray(e_off_f, dtype=_np.float64))))
    else:
        eigs, _ = _jacobi_eigh_f64(m_eff_f)
        lmax_eff = max(eigs) if eigs else 0.0
        rad_off_spec = max(sum(e_off_f[i]) for i in range(n)) if n > 0 else 0.0

    pad_est = frob_off if pad_mode == "frobenius" else min(rad_off_spec, frob_off) if pad_mode == "auto" else rad_off_spec
    scale = max(1.0, abs(lmax_eff))
    th_base = lmax_eff + pad_est + 2.0 / theta_quant_denom
    res = None
    th_q = Fraction(int(math.ceil(th_base * theta_quant_denom)), theta_quant_denom)
    for k_try in range(12):
        if k_try > 0:
            step = max(2.0 / theta_quant_denom, (2.0 ** (k_try - 1)) * max(1e-5 * scale, 0.05 * pad_est))
            th_q = Fraction(int(math.ceil((float(th_q) + step) * theta_quant_denom)), theta_quant_denom)
        res = _run_for_theta(th_q)
        if res.certified_pd if strict else res.certified_psd:
            return IntervalSpectralUbResult(
                certified=True, theta=th_q, n=n, interval_cert=res,
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            )

    return IntervalSpectralUbResult(
        certified=False, theta=th_q, n=n, interval_cert=res,
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
    )


@dataclass
class PolytopePsdExclusionResult:
    certified: bool
    d: int
    n_vertices: int
    witness_type: str                     # "rank1" or "psd_matrix"
    witness_w: Optional[List[Fraction]] = None
    witness_W: Optional[List[List[Fraction]]] = None
    W_cert: Optional[PsdCertResult] = None
    vertex_upper_bounds: Optional[List[Fraction]] = None
    max_upper_bound: Optional[Fraction] = None
    elapsed_ms: float = 0.0
    certificate: Optional[dict] = None
    reason: str = "ok"


def _eval_polytope_vertex_ubs_q(
    S_lo_verts: List[List[List[Fraction]]],
    S_hi_verts: List[List[List[Fraction]]],
    W: List[List[Fraction]],
) -> List[Fraction]:
    d = len(W)
    ubs: List[Fraction] = []
    for Slo, Shi in zip(S_lo_verts, S_hi_verts):
        acc = Fraction(0)
        for i in range(d):
            wii = W[i][i]
            if wii != 0:
                acc += wii * (Shi[i][i] if wii > 0 else Slo[i][i])
            for j in range(i + 1, d):
                wij = W[i][j]
                if wij != 0:
                    acc += Fraction(2) * wij * (Shi[i][j] if wij > 0 else Slo[i][j])
        ubs.append(acc)
    return ubs


def _find_polytope_separating_witness_f64(
    S_lo_verts: List[List[List[Fraction]]],
    S_hi_verts: List[List[List[Fraction]]],
) -> Tuple[str, Any]:
    """
    Heuristic witness search for conv(U_k [S_lo^(k), S_hi^(k)]) cap S_+^d == empty:
      1. Try rank-1 min-eigenvector of average midpoint matrix (fast path).
      2. If rank-1 cannot separate all vertices, run projected subgradient on the
         spectraplex {W >= 0, tr(W) = 1} minimizing max_k <W, S_mid^(k)> to find a
         general higher-rank separating PSD matrix W >= 0!
    """
    V = len(S_lo_verts)
    d = len(S_lo_verts[0])
    S_mid_f = [
        [[0.5 * float(S_lo_verts[k][i][j] + S_hi_verts[k][i][j]) for j in range(d)] for i in range(d)]
        for k in range(V)
    ]

    # 1. Try rank-1 witness from average midpoint min-eigenvector
    S_avg = [[sum(S_mid_f[k][i][j] for k in range(V)) / V for j in range(d)] for i in range(d)]
    eigs, vecs = _jacobi_eigh_f64(S_avg)
    idx_min = min(range(d), key=lambda i: eigs[i])
    w_cand = [vecs[r][idx_min] for r in range(d)]
    if all(
        sum(w_cand[i] * S_mid_f[k][i][j] * w_cand[j] for i in range(d) for j in range(d)) < -1e-12
        for k in range(V)
    ):
        return "rank1", w_cand

    # 2. General spectraplex {W >= 0, tr(W) = 1} subgradient minimization of max_k <W, S_mid^(k)>
    W = [[1.0 / d if i == j else 0.0 for j in range(d)] for i in range(d)]
    best_W = [row[:] for row in W]
    best_val = max(_f_inner(W, S_mid_f[k]) for k in range(V))

    def _proj_spectraplex(M: List[List[float]]) -> List[List[float]]:
        ev, U = _jacobi_eigh_f64(_f_sym(M))
        # Simplex projection of eigenvalues onto {lambda >= 0, sum lambda = 1}
        u_s = sorted(ev, reverse=True)
        cssv = 0.0
        rho = 0
        for idx, val in enumerate(u_s):
            cssv += val
            if val - (cssv - 1.0) / (idx + 1) > 0.0:
                rho = idx + 1
        theta = (sum(u_s[:rho]) - 1.0) / rho
        ev_p = [max(v - theta, 0.0) for v in ev]
        out = _f_zero(d, d)
        for t in range(d):
            if ev_p[t] > 0.0:
                for i in range(d):
                    ui = U[i][t] * ev_p[t]
                    for j in range(i, d):
                        out[i][j] += ui * U[j][t]
        for i in range(d):
            for j in range(i + 1, d):
                out[j][i] = out[i][j]
        return out

    for step in range(1, 220):
        vals = [_f_inner(W, S_mid_f[k]) for k in range(V)]
        k_star = max(range(V), key=lambda k: vals[k])
        if vals[k_star] < best_val:
            best_val = vals[k_star]
            best_W = [row[:] for row in W]
        G = S_mid_f[k_star]
        gn = max(_f_frob(G), 1e-12)
        eta = 0.5 / (math.sqrt(step) * gn)
        W = _proj_spectraplex([[W[i][j] - eta * G[i][j] for j in range(d)] for i in range(d)])

    return "psd_matrix", best_W


def certify_polytope_psd_exclusion(
    S_lo_verts_in: Sequence[Sequence[Sequence[Any]]],
    S_hi_verts_in: Sequence[Sequence[Sequence[Any]]],
    *,
    witness_w: Optional[Sequence[Any]] = None,
    witness_W: Optional[Sequence[Sequence[Any]]] = None,
    witness_snap_denom: int = 10**6,
    backend: str = "auto",
    model_name: str = "unnamed_polytope_psd",
    cert_path: Optional[str] = None,
) -> PolytopePsdExclusionResult:
    """
    v4.2 Exact Polytope / Simplex PSD-Exclusion Certifier (`FacetEx-PolytopePSD-Cert-v1`).

    Proves in 100% rigorous exact Q that the entire convex hull of interval-enclosed
    symmetric matrices conv(U_{k=0}^{V-1} [S_lo^(k), S_hi^(k)]) is strictly disjoint
    from the PSD cone S_+^d, using either:
      - a rank-1 separating witness w in Q^d (W = w w^T >= 0 automatically), OR
      - a general PSD separating matrix W in S_+^d (certified W >= 0 via exact LDL^T).
    If neither witness is supplied, automatically searches for a rank-1 or general
    spectraplex PSD separating witness!
    """
    t0 = time.perf_counter()
    V = len(S_lo_verts_in)
    if V == 0 or len(S_hi_verts_in) != V:
        raise ValueError("S_lo_verts and S_hi_verts must be non-empty of equal length")
    S_lo_verts = [_mat_frac_exact(S) for S in S_lo_verts_in]
    S_hi_verts = [_mat_frac_exact(S) for S in S_hi_verts_in]
    d = len(S_lo_verts[0])
    for k in range(V):
        if len(S_lo_verts[k]) != d or len(S_hi_verts[k]) != d:
            raise ValueError(f"Vertex {k} matrix dimension mismatch")
        if not _is_symmetric(S_lo_verts[k]) or not _is_symmetric(S_hi_verts[k]):
            raise ValueError(f"Vertex {k} matrix is not symmetric")
        for i in range(d):
            for j in range(i, d):
                if S_lo_verts[k][i][j] > S_hi_verts[k][i][j]:
                    raise ValueError(f"Vertex {k} interval invalid at ({i},{j}): lo > hi")

    if witness_w is not None and witness_W is not None:
        raise ValueError("Specify at most one of witness_w or witness_W")

    w_q = None
    W_q = None
    wtype = "rank1"

    if witness_w is not None:
        wtype = "rank1"
        w_q = [_to_frac_exact(x) for x in witness_w]
        if len(w_q) != d:
            raise ValueError("witness_w length mismatch")
        W_q = [[w_q[i] * w_q[j] for j in range(d)] for i in range(d)]
    elif witness_W is not None:
        wtype = "psd_matrix"
        W_q = _mat_frac_exact(witness_W)
        if len(W_q) != d or not _is_symmetric(W_q):
            raise ValueError("witness_W must be symmetric d x d")
    else:
        wtype, raw_wit = _find_polytope_separating_witness_f64(S_lo_verts, S_hi_verts)
        if wtype == "rank1":
            w_q = [Fraction(int(round(x * witness_snap_denom)), witness_snap_denom) for x in raw_wit]
            W_q = [[w_q[i] * w_q[j] for j in range(d)] for i in range(d)]
        else:
            # Quantize W and shift diagonal slightly upward to guarantee exact W >= 0
            W_q = [
                [Fraction(int(round(raw_wit[i][j] * witness_snap_denom)), witness_snap_denom) for j in range(d)]
                for i in range(d)
            ]
            for i in range(d):
                for j in range(i + 1, d):
                    W_q[j][i] = W_q[i][j]
            # Ensure exact PSD (nudge diagonal by tiny rational eps if quantization created tiny neg eig)
            chk = certify_psd_ldl(W_q, backend=backend, compute_factors=False)
            if not chk.is_psd:
                for p_exp in (6, 5, 4, 3, 2):
                    eps_q = Fraction(1, 10**p_exp)
                    W_try = [[W_q[i][j] + (eps_q if i == j else Fraction(0)) for j in range(d)] for i in range(d)]
                    if certify_psd_ldl(W_try, backend=backend, compute_factors=False).is_psd:
                        W_q = W_try
                        break

    W_cert = None
    if wtype == "psd_matrix":
        W_cert = certify_psd_ldl(W_q, backend=backend, compute_factors=True)
        if not W_cert.is_psd:
            return PolytopePsdExclusionResult(
                certified=False, d=d, n_vertices=V, witness_type=wtype,
                witness_W=W_q, W_cert=W_cert,
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                reason="witness_W_not_psd",
            )

    ubs = _eval_polytope_vertex_ubs_q(S_lo_verts, S_hi_verts, W_q)
    max_ub = max(ubs)
    if max_ub >= 0:
        return PolytopePsdExclusionResult(
            certified=False, d=d, n_vertices=V, witness_type=wtype,
            witness_w=w_q, witness_W=W_q, W_cert=W_cert,
            vertex_upper_bounds=ubs, max_upper_bound=max_ub,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            reason="separation_bound_nonnegative",
        )

    W_ldl_dict = (
        {"perm": W_cert.perm, "L": W_cert.L, "D": W_cert.D, "rank": W_cert.rank}
        if W_cert is not None else None
    )
    cert_dict = build_polytope_psd_certificate_dict(
        S_lo_verts,
        S_hi_verts,
        ubs,
        witness_type=wtype,
        w=w_q,
        W=W_q,
        W_ldl=W_ldl_dict,
        model_name=model_name,
    )
    if cert_path:
        export_certificate(cert_dict, cert_path)

    return PolytopePsdExclusionResult(
        certified=True,
        d=d,
        n_vertices=V,
        witness_type=wtype,
        witness_w=w_q,
        witness_W=W_q,
        W_cert=W_cert,
        vertex_upper_bounds=ubs,
        max_upper_bound=max_ub,
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        certificate=cert_dict,
        reason="certified_polytope_psd_disjoint",
    )


@dataclass
class PolytopeBatchResult:
    all_certified: bool
    n_polytopes: int
    n_certified: int
    passed: List[bool]
    max_upper_bounds: List[Fraction]
    worst_upper_bound: Fraction
    elapsed_ms: float
    c_elapsed_ms: float


def certify_polytope_psd_exclusion_batch(
    d: int,
    verts_per_poly: int,
    witnesses: Sequence[Any],
    S_lo_upper_batch: Sequence[Sequence[Sequence[Any]]],
    S_hi_upper_batch: Sequence[Sequence[Sequence[Any]]],
    *,
    witness_is_rank1: bool = True,
) -> PolytopeBatchResult:
    """
    High-throughput native C11+GMP batch verifier for thousands of interval-matrix
    polytopes/simplices in a single call to `fx_sdp_certify_polytope_excl_str`.

    Arguments:
      - `S_lo_upper_batch`, `S_hi_upper_batch`: shape `(B, V, U)` where `U = d*(d+1)//2`
        holds exact rational/int/float upper-triangular entries `(i <= j)` of each vertex.
      - `witnesses`: shape `(B, d)` if `witness_is_rank1=True` (guaranteed W = w w^T >= 0),
        or shape `(B, U)` upper-triangular PSD witness matrices (caller must certify W >= 0).
    """
    t0 = time.perf_counter()
    B = len(witnesses)
    U = d * (d + 1) // 2
    if B == 0 or len(S_lo_upper_batch) != B or len(S_hi_upper_batch) != B:
        raise ValueError("Batch dimensions mismatch")

    def _exact_q_bytes(v: Any) -> bytes:
        return to_c_qstr(_to_frac_exact(v))

    w_items = [_exact_q_bytes(x) for wb in witnesses for x in wb]
    expected_w = B * (d if witness_is_rank1 else U)
    if len(w_items) != expected_w:
        raise ValueError(f"Expected {expected_w} witness entries, got {len(w_items)}")

    lo_items = [_exact_q_bytes(x) for poly in S_lo_upper_batch for vert in poly for x in vert]
    hi_items = [_exact_q_bytes(x) for poly in S_hi_upper_batch for vert in poly for x in vert]
    expected_s = B * verts_per_poly * U
    if len(lo_items) != expected_s or len(hi_items) != expected_s:
        raise ValueError(f"Expected {expected_s} interval vertex entries")

    W_arr = (ctypes.c_char_p * len(w_items))(*w_items)
    lo_arr = (ctypes.c_char_p * len(lo_items))(*lo_items)
    hi_arr = (ctypes.c_char_p * len(hi_items))(*hi_items)
    passed_out = (ctypes.c_uint8 * B)()
    max_hi_ptrs = (ctypes.c_void_p * B)()
    st = SdpPolytopeStats()

    rc = _lib.fx_sdp_certify_polytope_excl_str(
        int(d),
        int(B),
        int(verts_per_poly),
        1 if witness_is_rank1 else 0,
        W_arr,
        lo_arr,
        hi_arr,
        passed_out,
        max_hi_ptrs,
        ctypes.byref(st),
    )
    if rc != FX_OK:
        raise RuntimeError(f"fx_sdp_certify_polytope_excl_str failed with rc={rc}")

    ubs = unpack_q_array(max_hi_ptrs, B)
    passed_list = [bool(passed_out[i]) for i in range(B)]
    return PolytopeBatchResult(
        all_certified=(st.n_certified == B),
        n_polytopes=B,
        n_certified=int(st.n_certified),
        passed=passed_list,
        max_upper_bounds=ubs,
        worst_upper_bound=max(ubs),
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        c_elapsed_ms=float(st.elapsed_ms),
    )
