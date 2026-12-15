"""
test_sdp_v42_interval_gmp.py
============================
Comprehensive unit, C11+GMP vs Python equivalence, mathematical superiority,
and adversarial tamper-rejection test suite for FacetEx v4.2:
  1. Native C11+GMP Fraction-Free Symmetric Bareiss LDL^T (`certify_psd_ldl`)
     + automatic `mpq_t` fallback for ultra-wide prime LCMs
  2. Exact Interval-Matrix PSD/PD & Spectral Upper Bound Certification
     (`certify_interval_psd`, `certify_interval_spectral_ub`, `FacetEx-IntervalSDP-Cert-v1`)
     including multi-scale relative-diagonal Perron-Frobenius D-scaling superiority
     and asymmetric upper-diagonal immunity
  3. Exact Polytope / Simplex PSD-Exclusion Certification
     (`certify_polytope_psd_exclusion`, `certify_polytope_psd_exclusion_batch`,
      `FacetEx-PolytopePSD-Cert-v1`) including rank-2-only spectraplex separation
     where NO rank-1 witness exists
  4. Independent standalone zero-dependency referee verification
     (`bench/verify_fxcert_sdp_standalone.py`) + 9 adversarial tamper attacks
"""

from __future__ import annotations
import copy
from fractions import Fraction
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

import facetex as fx


def _check_ldl_identity(X, res):
    n = len(X)
    assert len(res.perm) == n and len(res.D) == n and len(res.L) == n
    assert sorted(res.perm) == list(range(n))
    for i in range(n):
        assert res.D[i] >= 0 and res.L[i][i] == 1
        for j in range(i + 1, n):
            assert res.L[i][j] == 0
    for i in range(n):
        for j in range(i, n):
            rhs = sum(res.L[i][t] * res.D[t] * res.L[j][t] for t in range(i + 1))
            assert X[res.perm[i]][res.perm[j]] == rhs
    for kvec in res.kernel_basis:
        for i in range(n):
            assert sum(X[i][j] * kvec[j] for j in range(n)) == 0


def _quad_form(X, v):
    n = len(X)
    return sum(v[i] * X[i][j] * v[j] for i in range(n) for j in range(n))


print(f"Testing FacetEx v{fx.__version__} C11+GMP Bareiss LDL^T, Interval-SDP & Polytope-PSD...")
assert tuple(int(x) for x in fx.__version__.split(".")[:3]) >= (4, 2, 0), f"Expected >= 4.2.0, got {fx.__version__}"

# -----------------------------------------------------------------------------
# 1. C11+GMP Bareiss vs Pure-Python `certify_psd_ldl` Equivalence
# -----------------------------------------------------------------------------
rng = random.Random(20260420)

# 1a. Empty & 1x1 edge cases
r0 = fx.certify_psd_ldl([], backend="c", verify_in_python=True)
assert r0.is_psd and r0.is_pd and r0.rank == 0
r1_pos = fx.certify_psd_ldl([[Fraction(7, 3)]], backend="c", verify_in_python=True)
assert r1_pos.is_psd and r1_pos.is_pd and r1_pos.rank == 1 and r1_pos.D == [Fraction(7, 3)]
r1_zero = fx.certify_psd_ldl([[0]], backend="c", verify_in_python=True)
assert r1_zero.is_psd and not r1_zero.is_pd and r1_zero.rank == 0 and len(r1_zero.kernel_basis) == 1
r1_neg = fx.certify_psd_ldl([[Fraction(-1, 5)]], backend="c")
assert not r1_neg.is_psd and r1_neg.vXv == Fraction(-1, 5)

# 1b. Random dense PD, rank-deficient PSD, sparse block PD, and indefinite matrices
for trial in range(18):
    n = rng.choice([3, 5, 8, 12])
    mode = trial % 4
    if mode == 0:
        # Random strict PD: A^T A + I
        A = [[Fraction(rng.randint(-4, 4), rng.choice([1, 2, 3, 5])) for _ in range(n)] for _ in range(n)]
        X = [[sum(A[k][i] * A[k][j] for k in range(n)) + (Fraction(1) if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    elif mode == 1:
        # Rank-deficient PSD of rank r < n
        r_true = max(1, n // 2)
        A = [[Fraction(rng.randint(-3, 3), rng.choice([1, 2, 4])) for _ in range(n)] for _ in range(r_true)]
        X = [[sum(A[k][i] * A[k][j] for k in range(r_true)) for j in range(n)] for i in range(n)]
    elif mode == 2:
        # Indefinite with negative Schur pivot
        A = [[Fraction(rng.randint(-3, 3), 2) for _ in range(n)] for _ in range(n)]
        X = [[sum(A[k][i] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        X[n - 1][n - 1] -= Fraction(50)
    else:
        # Indefinite with zero diagonal + nonzero off-diagonal
        X = [[Fraction(0)] * n for _ in range(n)]
        X[0][0] = Fraction(3)
        X[1][n - 1] = X[n - 1][1] = Fraction(rng.choice([-2, 3]), 5)

    rc = fx.certify_psd_ldl(X, backend="c", compute_factors=True, verify_in_python=True)
    rp = fx.certify_psd_ldl(X, backend="python", compute_factors=True)
    assert rc.is_psd == rp.is_psd and rc.is_pd == rp.is_pd
    assert rc.used_bareiss, "Expected Bareiss fast path on moderate LCM"
    if rc.is_psd:
        assert rc.rank == rp.rank
        _check_ldl_identity(X, rc)
        assert len(rc.kernel_basis) == n - rc.rank
    else:
        assert rc.vXv < 0 and _quad_form(X, rc.witness_v) == rc.vXv

# 1c. Trigger automatic C11+GMP mpq_t fallback (LCM > 8192 bits using huge distinct prime powers)
# Diagonal PD matrix with 10 distinct ~900-bit denominators -> LCM > 9,000 bits -> used_bareiss == False!
n_fb = 10
X_fb = [[Fraction(0)] * n_fb for _ in range(n_fb)]
for i in range(n_fb):
    # Distinct odd coprime denominators near 2^900 + 2002*i + 1 (always odd!)
    den_i = (1 << 900) + 2002 * i + 1
    # Make strictly pairwise coprime with all previous
    import math as _m
    while any(_m.gcd(den_i, X_fb[j][j].denominator) != 1 for j in range(i)):
        den_i += 2
    X_fb[i][i] = Fraction(den_i + 7, den_i)
X_fb[0][1] = X_fb[1][0] = Fraction(1, 100)
r_fb_c = fx.certify_psd_ldl(X_fb, backend="c", compute_factors=True, verify_in_python=True)
assert r_fb_c.is_psd and r_fb_c.is_pd and not r_fb_c.used_bareiss
_check_ldl_identity(X_fb, r_fb_c)
print("  [PASS] 1. C11+GMP Bareiss + mpq_t fallback vs pure-Python LDL^T (22/22 cases)")

# -----------------------------------------------------------------------------
# 2. Interval-Matrix PSD Certification (`certify_interval_psd` & spectral UB)
# -----------------------------------------------------------------------------
# 2a. Multi-scale diagonal superiority:
#     M_00 = 10000, M_ii = 1/100 (i=1..5), off-diag e_{0,i} = 1/2
#     Unscaled Gershgorin (d=1): r_i = 1/2 >> 1/100 -> FAILS!
#     Frobenius: delta_F = sqrt(2 * 5 * (1/4)) = sqrt(2.5) ~ 1.58 >> 1/100 -> FAILS!
#     Relative-diagonal Perron-Frobenius D-scaling: d_0 small, d_i large ->
#       e.g. d_0 = 1/100, d_i = 1 gives r_0 = 5 * 0.5 * 100 = 250 << 10000, r_i = 0.5/100 = 0.005 < 0.01 -> PASSES!
n_ms = 6
Mlo_ms = [[Fraction(0)] * n_ms for _ in range(n_ms)]
Mhi_ms = [[Fraction(0)] * n_ms for _ in range(n_ms)]
Mlo_ms[0][0] = Mhi_ms[0][0] = Fraction(10000)
for i in range(1, n_ms):
    Mlo_ms[i][i] = Mhi_ms[i][i] = Fraction(1, 100)
    Mlo_ms[0][i] = Mlo_ms[i][0] = Fraction(-1, 2)
    Mhi_ms[0][i] = Mhi_ms[i][0] = Fraction(1, 2)

r_unscaled = fx.certify_interval_psd(
    Mlo_ms, Mhi_ms, pad_mode="d_scaled_gershgorin", scaling_d=[1] * n_ms, snap_bits=None
)
r_frob = fx.certify_interval_psd(Mlo_ms, Mhi_ms, pad_mode="frobenius", snap_bits=None)
r_auto_d = fx.certify_interval_psd(Mlo_ms, Mhi_ms, pad_mode="auto", snap_bits="auto", model_name="MultiScale_D_Scaling_Win")
assert not r_unscaled.certified_pd, "Unscaled Gershgorin should fail on multi-scale matrix"
assert not r_frob.certified_pd, "Frobenius should fail on multi-scale matrix"
assert r_auto_d.certified_pd and r_auto_d.pad_mode == "d_scaled_gershgorin"
ok_ms, msg_ms = fx.verify_certificate_dict(r_auto_d.certificate)
assert ok_ms, msg_ms

# 2b. Asymmetric upper-diagonal immunity: M_hi[i][i] = M_lo[i][i] + 10^6!
Mlo_asym = [[Fraction(4), Fraction(1)], [Fraction(1), Fraction(3)]]
Mhi_asym = [[Fraction(4 + 10**6), Fraction(101, 100)], [Fraction(101, 100), Fraction(3 + 10**6)]]
r_asym = fx.certify_interval_psd(Mlo_asym, Mhi_asym, model_name="Asymmetric_UpperDiag_Immunity")
assert r_asym.certified_pd and fx.verify_certificate_dict(r_asym.certificate)[0]

# 2c. Exact boundary PSD (rank-deficient zero-radius interval)
X_bd = [[Fraction(1), Fraction(-2), Fraction(3)], [Fraction(-2), Fraction(4), Fraction(-6)], [Fraction(3), Fraction(-6), Fraction(9)]]
r_bd_pd = fx.certify_interval_psd(X_bd, X_bd, strict_pd=True)
assert not r_bd_pd.certified_pd
r_bd_psd = fx.certify_interval_psd(X_bd, X_bd, strict_pd=False, model_name="Boundary_Rank1_PSD")
assert r_bd_psd.certified_psd and not r_bd_psd.certified_pd and r_bd_psd.rank == 1
assert fx.verify_certificate_dict(r_bd_psd.certificate)[0]

# 2d. Frobenius mode + spectral UB auto-discovery
r_spec = fx.certify_interval_spectral_ub(
    [[Fraction(1, 2), Fraction(1, 10)], [Fraction(1, 10), Fraction(1, 3)]],
    [[Fraction(51, 100), Fraction(11, 100)], [Fraction(11, 100), Fraction(34, 100)]],
    theta=None, pad_mode="frobenius", model_name="Auto_Spectral_UB_Frob",
)
assert r_spec.certified and float(r_spec.theta) < 0.60
assert fx.verify_certificate_dict(r_spec.interval_cert.certificate)[0]

# 2e. 5 adversarial tamper rejections on FacetEx-IntervalSDP-Cert-v1
cert_iv = r_auto_d.certificate
t1 = copy.deepcopy(cert_iv); t1["problem"]["M_lo_upper"][0] = "9999"
assert not fx.verify_certificate_dict(t1)[0], "Tampered M_lo MUST fail SHA-256!"
t2 = copy.deepcopy(cert_iv); t2["witness"]["M_snap_upper"][0] = "10001"
assert not fx.verify_certificate_dict(t2)[0], "Unsafe M_snap > M_lo MUST fail!"
t3 = copy.deepcopy(cert_iv); t3["witness"]["diag_pad"][0] = "0"
assert not fx.verify_certificate_dict(t3)[0], "Insufficient D-scaled pad MUST fail!"
t4 = copy.deepcopy(cert_iv); t4["witness"]["scaling_d"][0] = "0"
assert not fx.verify_certificate_dict(t4)[0], "Non-positive scaling_d MUST fail!"
t5 = copy.deepcopy(cert_iv); t5["witness"]["H_ldl"]["D"][0] = "-1/10"
assert not fx.verify_certificate_dict(t5)[0], "Negative LDL pivot MUST fail!"
print(f"  [PASS] 2. Interval-SDP (D-scaling superiority, asym diag, boundary PSD, Frobenius, 5/5 tamper rejections)")

# -----------------------------------------------------------------------------
# 3. Polytope / Simplex PSD-Exclusion (`FacetEx-PolytopePSD-Cert-v1` + C Batch)
# -----------------------------------------------------------------------------
# 3a. Rank-1 separated interval simplex in S^3
Slo_r1 = [
    [[-Fraction(2), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]],
    [[-Fraction(3, 2), Fraction(1, 10), Fraction(0)], [Fraction(1, 10), Fraction(2), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]],
    [[-Fraction(5, 4), Fraction(0), Fraction(-1, 10)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(-1, 10), Fraction(0), Fraction(3)]],
]
Shi_r1 = [
    [[Slo_r1[k][i][j] + Fraction(1, 100) for j in range(3)] for i in range(3)]
    for k in range(3)
]
r_poly_r1 = fx.certify_polytope_psd_exclusion(Slo_r1, Shi_r1, model_name="Rank1_Simplex_S3")
assert r_poly_r1.certified and r_poly_r1.witness_type == "rank1" and r_poly_r1.max_upper_bound < 0
assert fx.verify_certificate_dict(r_poly_r1.certificate)[0]

# 3b. Rank-2-ONLY separated polytope in S^2 (mathematically NO rank-1 witness exists!)
S_base = [
    [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-2)]],
    [[Fraction(-2), Fraction(0)], [Fraction(0), Fraction(1)]],
    [[Fraction(-1, 2), Fraction(3, 2)], [Fraction(3, 2), Fraction(-1, 2)]],
    [[Fraction(-1, 2), Fraction(-3, 2)], [Fraction(-3, 2), Fraction(-1, 2)]],
]
Slo_r2 = [[[S[i][j] - Fraction(1, 100) for j in range(2)] for i in range(2)] for S in S_base]
Shi_r2 = [[[S[i][j] + Fraction(1, 100) for j in range(2)] for i in range(2)] for S in S_base]
r_poly_r2 = fx.certify_polytope_psd_exclusion(Slo_r2, Shi_r2, model_name="Rank2_Only_Spectraplex_S2")
assert r_poly_r2.certified and r_poly_r2.witness_type == "psd_matrix" and r_poly_r2.max_upper_bound < 0
assert fx.verify_certificate_dict(r_poly_r2.certificate)[0]

# 3c. Non-separated polytope containing I_2 > 0 MUST NOT certify!
I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
r_poly_no = fx.certify_polytope_psd_exclusion([I2, S_base[0]], [I2, S_base[0]])
assert not r_poly_no.certified

# 3d. Native C11+GMP batch API (200 mixed polytopes: rank-1 and general W, pass & fail)
B_test = 200
W_r1_b, Slo_b, Shi_b = [], [], []
exp_pass = []
for b in range(B_test):
    w = [Fraction(1), Fraction(rng.randint(-2, 2), 4), Fraction(rng.randint(-2, 2), 4)]
    W_r1_b.append(w)
    is_sep = (b % 3 != 0)
    verts_lo, verts_hi = [], []
    for _ in range(4):
        if is_sep:
            # Make w^T S w strictly negative: S = -2 I + small noise
            s_lo = [Fraction(-2), Fraction(-1, 20), Fraction(-1, 20), Fraction(-2), Fraction(-1, 20), Fraction(-2)]
            s_hi = [x + Fraction(1, 50) for x in s_lo]
        else:
            s_lo = [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(1)]
            s_hi = [x + Fraction(1, 50) for x in s_lo]
        verts_lo.append(s_lo)
        verts_hi.append(s_hi)
    Slo_b.append(verts_lo)
    Shi_b.append(verts_hi)
    exp_pass.append(is_sep)

b_res = fx.certify_polytope_psd_exclusion_batch(3, 4, W_r1_b, Slo_b, Shi_b, witness_is_rank1=True)
assert b_res.passed == exp_pass and b_res.n_certified == sum(exp_pass)

# General W batch check on S_base with W = I_2
b_res_w = fx.certify_polytope_psd_exclusion_batch(
    2, 4,
    [[Fraction(1), Fraction(0), Fraction(1)]],
    [[[S[0][0], S[0][1], S[1][1]] for S in Slo_r2]],
    [[[S[0][0], S[0][1], S[1][1]] for S in Shi_r2]],
    witness_is_rank1=False,
)
assert b_res_w.all_certified and b_res_w.max_upper_bounds[0] == Fraction(-49, 50)

# 3e. 4 adversarial tamper rejections on FacetEx-PolytopePSD-Cert-v1
cert_p = r_poly_r2.certificate
p1 = copy.deepcopy(cert_p); p1["problem"]["S_hi_verts_upper"][0][0] = "2"
assert not fx.verify_certificate_dict(p1)[0], "Tampered vertex MUST fail SHA-256!"
p2 = copy.deepcopy(cert_p); p2["witness"]["vertex_upper_bounds"][0] = "-10"
assert not fx.verify_certificate_dict(p2)[0], "Tampered vertex bound MUST fail!"
p3 = copy.deepcopy(cert_p); p3["witness"]["W_upper"][0] = "-1"
assert not fx.verify_certificate_dict(p3)[0], "Non-PSD separating W MUST fail LDL!"
p4 = copy.deepcopy(cert_p); p4["witness"]["max_upper_bound"] = "0"
assert not fx.verify_certificate_dict(p4)[0], "Non-negative max_upper_bound MUST fail!"
print(f"  [PASS] 3. Polytope-PSD (rank-1, rank-2-only spectraplex, non-sep reject, 200-batch C11+GMP, 4/4 tamper rejections)")

# -----------------------------------------------------------------------------
# 4. Standalone Zero-Dependency Referee Verification (`verify_fxcert_sdp_standalone.py`)
# -----------------------------------------------------------------------------
standalone = os.path.join(ROOT, "bench", "verify_fxcert_sdp_standalone.py")
with tempfile.TemporaryDirectory() as td:
    paths = []
    for name, cdict in [
        ("iv_dscaled.fxcert.json", r_auto_d.certificate),
        ("iv_frob.fxcert.json", r_spec.interval_cert.certificate),
        ("iv_boundary.fxcert.json", r_bd_psd.certificate),
        ("poly_rank1.fxcert.json", r_poly_r1.certificate),
        ("poly_rank2.fxcert.json", r_poly_r2.certificate),
    ]:
        p = os.path.join(td, name)
        fx.export_certificate(cdict, p)
        paths.append(p)
    proc = subprocess.run([sys.executable, standalone] + paths, capture_output=True, text=True)
    assert proc.returncode == 0, f"Standalone referee FAILED:\n{proc.stdout}\n{proc.stderr}"
print("  [PASS] 4. Standalone zero-dependency referee verified 5/5 v4.2 certificates!")

print("\nALL FACETEX v4.2 C11+GMP INTERVAL-SDP & POLYTOPE-PSD TESTS PASSED 100%!")
