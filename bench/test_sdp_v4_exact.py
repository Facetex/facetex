"""
test_sdp_v4_exact.py
====================
Comprehensive unit & adversarial tamper-rejection test suite for FacetEx v4.0
exact SDP, SOS, Pataki Facial Reduction, and SDP-IFR multi-scale solver.
"""

from fractions import Fraction
import copy
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

import facetex
from facetex import (
    certify_psd_ldl,
    certify_sdp_dual_bound,
    certify_sdp_fr_chain,
    certify_sos_polynomial,
    solve_sdp_multiscale,
    verify_certificate_dict,
)

assert tuple(int(x) for x in facetex.__version__.split(".")[:2]) >= (4, 0), f"Expected >= 4.0, got {facetex.__version__}"
print(f"Testing FacetEx v{facetex.__version__} exact SDP / SOS / SDP-IFR...")

# 1. Exact O(n^3) zero-sqrt LDL^T positive & negative witnesses
c_pd = certify_psd_ldl([[4, 1, 0], [1, 3, -1], [0, -1, 5]])
assert c_pd.is_psd and c_pd.is_pd and c_pd.rank == 3
c_rk1 = certify_psd_ldl([[1, -2, 3], [-2, 4, -6], [3, -6, 9]])
assert c_rk1.is_psd and not c_rk1.is_pd and c_rk1.rank == 1 and len(c_rk1.kernel_basis) == 2
c_ind = certify_psd_ldl([[0, 0, 2], [0, 0, 0], [2, 0, 0]])
assert not c_ind.is_psd and c_ind.vXv < 0
print("  [PASS] 1. certify_psd_ldl (PD, rank-1 PSD, zero-diag indefinite witness)")

# 2. Exact SDP dual bound + SHA-256 tamper rejection
A = [[[[1, 0], [0, 0]]], [[[0, 0], [0, 1]]]]
b = [1, 1]
C = [[[0, Fraction(-1, 2)], [Fraction(-1, 2), 0]]]
res = certify_sdp_dual_bound(A, b, C, interior_dir_y=[-2, -2], model_name="UnitTest_2x2")
assert res.certified_exact and res.dual_bound <= Fraction(-1) and float(res.dual_bound) > -1.000001
ok, msg = verify_certificate_dict(res.certificate)
assert ok, msg
# Tamper test 1: alter problem b
bad1 = copy.deepcopy(res.certificate)
bad1["problem"]["b"][0] = "2"
ok1, _ = verify_certificate_dict(bad1)
assert not ok1, "Tampered problem b MUST fail SHA-256!"
# Tamper test 2: alter witness dual_bound
bad2 = copy.deepcopy(res.certificate)
bad2["witness"]["dual_bound"] = "0"
ok2, _ = verify_certificate_dict(bad2)
assert not ok2, "Tampered dual_bound MUST fail!"
# Tamper test 3: alter witness LDL diagonal negative
bad3 = copy.deepcopy(res.certificate)
bad3["witness"]["S_ldl"][0]["D"][0] = "-1/100"
ok3, _ = verify_certificate_dict(bad3)
assert not ok3, "Negative LDL pivot MUST fail!"
print("  [PASS] 2. certify_sdp_dual_bound + 3/3 adversarial certificate tamper rejections")

# 3. Exact FR weak infeasibility (Pataki d_sing=2 on S_+^3)
A_wi = [
    [[1, 0, 0], [0, 0, 0], [0, 0, 0]],
    [[0, 0, 1], [0, 1, 0], [1, 0, 0]],
    [[0, 0, 0], [0, 0, 1], [0, 1, 0]],
]
b_wi = [0, 0, 1]
C_wi = [[0]*3 for _ in range(3)]
res_wi = certify_sdp_fr_chain(
    A_wi, b_wi, C_wi,
    fr_ys_in=[[1, 0, 0], [0, 1, 0]],
    reduced_farkas_y_in=[0, 0, -1],
    model_name="Pataki_WeakInfeas_dsing2",
)
assert res_wi.certified_exact and res_wi.status == "EXACT_FR_INFEASIBILITY"
ok_wi, msg_wi = verify_certificate_dict(res_wi.certificate)
assert ok_wi, msg_wi
print(f"  [PASS] 3. certify_sdp_fr_chain weak infeasibility: {msg_wi}")

# 4. Exact SOS polynomial + tamper rejection
# p(x) = x^4 - 4 x^3 + 6 x^2 - 4 x + 2 = (x - 1)^4 + 1 >= 1!
poly = {(4,): 1, (3,): -4, (2,): 6, (1,): -4, (0,): 2}
res_sos = certify_sos_polynomial(poly, ["x"], [(0,), (1,), (2,)], target_lower_bound=1, model_name="Quartic_Min1")
assert res_sos.certified_exact and res_sos.lower_bound == 1
ok_s, msg_s = verify_certificate_dict(res_sos.certificate)
assert ok_s, msg_s
bad_sos = copy.deepcopy(res_sos.certificate)
bad_sos["witness"]["lower_bound"] = "2"
assert not verify_certificate_dict(bad_sos)[0], "Tampered SOS bound MUST fail!"
print(f"  [PASS] 4. certify_sos_polynomial + tamper rejection: {msg_s}")

# 5. Multi-scale SDP-IFR (10^120 spread, EXACT_Q + FacetEx-SDP-Cert-v1 verification!)
S_hi = Fraction(10) ** 120
B0 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
B1 = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
B2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]
Z2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
X_t = [
    [[2 * S_hi, S_hi / 2], [S_hi / 2, 2 * S_hi]],
    Z2,
    [[Fraction(3), Fraction(-1, 2)], [Fraction(-1, 2), Fraction(2)]],
    Z2,
]
S_t = [
    Z2,
    [[2 * S_hi, Fraction(0)], [Fraction(0), 2 * S_hi]],
    Z2,
    [[Fraction(2), Fraction(1, 2)], [Fraction(1, 2), Fraction(2)]],
]
A_ms = [
    [B0, I2, B0, Z2],
    [B1, B0, B1, B0],
    [B2, B2, Z2, I2],
    [Z2, B0, B0, I2],
    [Z2, B1, B1, B2],
    [Z2, Z2, B2, B1],
]
y_t = [S_hi, S_hi / 2, 2 * S_hi, Fraction(1), Fraction(1, 2), Fraction(2)]
def ip2(P, Q):
    return P[0][0]*Q[0][0] + 2*P[0][1]*Q[0][1] + P[1][1]*Q[1][1]
b_ms = [sum(ip2(A_ms[i][j], X_t[j]) for j in range(4)) for i in range(6)]
C_ms = []
for j in range(4):
    Cj = [[S_t[j][r][c] + sum(y_t[i] * A_ms[i][j][r][c] for i in range(6)) for c in range(2)] for r in range(2)]
    C_ms.append(Cj)
res_ms = solve_sdp_multiscale(A_ms, b_ms, C_ms, model_name="MultiScale_1e120")
assert res_ms.status == "EXACT_Q" and res_ms.certified_exact
assert res_ms.X == X_t and res_ms.y == y_t and res_ms.S == S_t
ok_ms, msg_ms = verify_certificate_dict(res_ms.certificate)
assert ok_ms, msg_ms
print(f"  [PASS] 5. solve_sdp_multiscale @ 10^120 spread: {res_ms.ipm_iters} it ({res_ms.rounds} rds) -> {msg_ms}")

print("\nALL FACETEX v4.0 SDP / SOS / SDP-IFR TESTS PASSED 100%!")
