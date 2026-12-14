"""
certify_science_bounds.py
=========================
Uses FacetEx v4.0's exact zero-square-root SDP/SOS certifier (`facetex.sdp_exact`)
to generate 100% rigorous, zero-floating-point-error, SHA-256-fingerprinted
mathematical and scientific proof certificates (`.fxcert.json`) across:

  1. Quantum Physics: CHSH Bell Inequality / Tsirelson Bound (<= 2*sqrt(2))
  2. Quantum Physics: Tilted CHSH Bell Inequality (alpha=1, <= sqrt(10))
  3. Combinatorics / Info Theory: Lovasz theta(C_5) / Shannon Capacity (<= sqrt(5))
  4. Combinatorics: Petersen Graph Lovasz theta(P_10) == 4 (EXACT_OPTIMAL, gap=0!)
  5. Global Optimization (SOS): Six-Hump Camel Global Lower Bound on R^2
  6. Real Algebraic Geometry (SOS / Hilbert 17th): Motzkin * (x^2+y^2+1) >= 0 on R^2
  7. Nonlinear Control (SOS): Global Lyapunov Stability Certificate -V_dot >= 0
  8. Degenerate Conic Optimization: Pataki d_sing=3 Positive-Duality-Gap SDP (p*=1, d*=0)
  9. Discrete Geometry (SOS + Gegenbauer): 8D E_8 Kissing Number tau_8 <= 240!

Every generated `.fxcert.json` certificate is then independently verified by:
  - `facetex.verify.verify_certificate_file`
  - `bench/verify_fxcert_sdp_standalone.py` (zero-dependency standalone referee script!)
"""

from fractions import Fraction
import math
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from facetex import (
    certify_sdp_dual_bound,
    certify_sdp_fr_chain,
    certify_sos_polynomial,
    certify_interval_spectral_ub,
    certify_polytope_psd_exclusion,
    verify_certificate_file,
)

CERT_DIR = os.path.join(ROOT, "bench", "science_certs")
os.makedirs(CERT_DIR, exist_ok=True)


def sym_e(n: int, i: int, j: int, val: Fraction = Fraction(1)):
    M = [[Fraction(0)] * n for _ in range(n)]
    M[i][j] = M[j][i] = val
    return M


def banner(msg: str):
    print("\n" + "=" * 78)
    print(f"  {msg}")
    print("=" * 78)


certs_created = []


def register(path: str):
    certs_created.append(path)
    ok, msg = verify_certificate_file(path)
    assert ok, f"FacetEx verify FAILED for {path}: {msg}"
    print(f"    -> facetex-verify: [PASS] {msg}")


# =============================================================================
# 1. Quantum Physics: CHSH Bell Inequality / Tsirelson Bound (2 * sqrt(2))
# =============================================================================
banner("1. QUANTUM PHYSICS: CHSH Bell Inequality / Tsirelson Bound (<= 2*sqrt(2))")
# NPA Level-1 moment matrix Gamma in S_+^4 on observables (A0, A1, B0, B1):
#   Gamma_{ii} = 1 (i=0..3), maximize <A0 B0 + A0 B1 + A1 B0 - A1 B1> = <W, Gamma>
#   Convert to min: min <-W, Gamma> s.t. Gamma_{ii} = 1, Gamma >= 0!
#   Then min_val >= dual_bound => max CHSH <= -dual_bound!
A_chsh = [[sym_e(4, i, i)] for i in range(4)]
b_chsh = [Fraction(1)] * 4
# -W_chsh (note <M, Gamma> = 2 * M[i][j] * Gamma[i][j] for i<j, so put +-1/2 off-diag!)
half = Fraction(1, 2)
C_chsh = [[
    [Fraction(0), Fraction(0), -half, -half],
    [Fraction(0), Fraction(0), -half,  half],
    [-half,       -half,        Fraction(0), Fraction(0)],
    [-half,        half,        Fraction(0), Fraction(0)],
]]
p_chsh = os.path.join(CERT_DIR, "01_quantum_chsh_tsirelson.fxcert.json")
# Dual interior point: y = (-1, -1, -1, -1) gives S = C + I_4 > 0!
res_chsh = certify_sdp_dual_bound(
    A_chsh, b_chsh, C_chsh,
    interior_dir_y=[-1, -1, -1, -1],
    max_denom=10**9,
    ipm_tol=1e-12,
    model_name="Quantum_CHSH_Tsirelson_Bound",
    cert_path=p_chsh,
)
assert res_chsh.certified_exact
ub_chsh = -res_chsh.dual_bound
true_tsirelson = 2.0 * math.sqrt(2.0)
assert float(ub_chsh) >= true_tsirelson and float(ub_chsh) - true_tsirelson < 1e-8
print(f"  Certified EXACT Q upper bound: CHSH <= {ub_chsh} = {float(ub_chsh):.15f}")
print(f"  True Tsirelson limit 2*sqrt(2)       = {true_tsirelson:.15f} (excess = {float(ub_chsh)-true_tsirelson:.2e})")
register(p_chsh)


# =============================================================================
# 2. Quantum Physics: Tilted CHSH Bell Inequality (alpha=1, NPA Level 1+AB, <= sqrt(10))
# =============================================================================
banner("2. QUANTUM PHYSICS: Tilted CHSH (alpha=1, NPA Level 1+AB on S_+^9, <= sqrt(10))")
# Exact NPA Level 1+AB moment matrix Gamma in S_+^9 on 9 bipartite operators:
#   (I, A0, A1, B0, B1, A0 B0, A0 B1, A1 B0, A1 B1) with A_i^2 = B_j^2 = I, [A_i, B_j] = 0!
npa_ops = [
    ((), ()), ((0,), ()), ((1,), ()), ((), (0,)), ((), (1,)),
    ((0,), (0,)), ((0,), (1,)), ((1,), (0,)), ((1,), (1,)),
]
def _reduce_word(w):
    st = []
    for x in w:
        if st and st[-1] == x:
            st.pop()
        else:
            st.append(x)
    return tuple(st)
npa_groups = {}
for p_i in range(9):
    for q_i in range(p_i, 9):
        wa = _reduce_word(npa_ops[p_i][0][::-1] + npa_ops[q_i][0])
        wb = _reduce_word(npa_ops[p_i][1][::-1] + npa_ops[q_i][1])
        key = min((wa, wb), (wa[::-1], wb[::-1]))  # exact Hermitian adjoint equivalence
        npa_groups.setdefault(key, []).append((p_i, q_i))

A_tchsh = [[sym_e(9, i, i)] for i in range(9)]
b_tchsh = [Fraction(1)] * 9
for key, pairs in sorted(npa_groups.items()):
    if key == ((), ()):
        continue
    p0, q0 = pairs[0]
    M0 = sym_e(9, p0, q0)
    for (p_i, q_i) in pairs[1:]:
        Mp = sym_e(9, p_i, q_i)
        A_tchsh.append([[[Mp[r][c] - M0[r][c] for c in range(9)] for r in range(9)]])
        b_tchsh.append(Fraction(0))

C_t = [[Fraction(0)] * 9 for _ in range(9)]
C_t[0][1] = C_t[1][0] = -half          # -<A0>
C_t[1][3] = C_t[3][1] = -half          # -<A0 B0>
C_t[1][4] = C_t[4][1] = -half          # -<A0 B1>
C_t[2][3] = C_t[3][2] = -half          # -<A1 B0>
C_t[2][4] = C_t[4][2] =  half          # +<A1 B1>
p_tchsh = os.path.join(CERT_DIR, "02_quantum_tilted_chsh_npa1ab.fxcert.json")
res_tchsh = certify_sdp_dual_bound(
    A_tchsh, b_tchsh, [C_t],
    interior_dir_y=[-2] * 9 + [0] * (len(b_tchsh) - 9),
    max_denom=10**8,
    ipm_tol=1e-11,
    model_name="Quantum_Tilted_CHSH_Alpha1_NPA1AB",
    cert_path=p_tchsh,
)
assert res_tchsh.certified_exact
ub_tchsh = -res_tchsh.dual_bound
true_sqrt10 = math.sqrt(10.0)
assert float(ub_tchsh) >= true_sqrt10 and float(ub_tchsh) - true_sqrt10 < 1e-8
print(f"  Certified EXACT Q upper bound (NPA 1+AB, m={len(b_tchsh)}, S_+^9): CHSH_(a=1) <= {float(ub_tchsh):.15f}")
print(f"  True quantum limit sqrt(10)                                      = {true_sqrt10:.15f} (excess = {float(ub_tchsh)-true_sqrt10:.2e})")
register(p_tchsh)


# =============================================================================
# 3. Combinatorics / Info Theory: Lovasz theta(C_5) = sqrt(5) (Shannon Capacity)
# =============================================================================
banner("3. COMBINATORICS: Lovasz theta(C_5) / Shannon Capacity of Pentagon (<= sqrt(5))")
# min <-J_5, X> s.t. tr(X) = 1, X_{i, (i+1)%5} = 0 (i=0..4), X in S_+^5
I5 = [[Fraction(1 if r == c else 0) for c in range(5)] for r in range(5)]
A_c5 = [[I5]] + [[sym_e(5, i, (i + 1) % 5)] for i in range(5)]
b_c5 = [Fraction(1)] + [Fraction(0)] * 5
C_c5 = [[[-Fraction(1)] * 5 for _ in range(5)]]
p_c5 = os.path.join(CERT_DIR, "03_lovasz_theta_C5_shannon.fxcert.json")
res_c5 = certify_sdp_dual_bound(
    A_c5, b_c5, C_c5,
    interior_dir_y=[-6, 0, 0, 0, 0, 0],
    max_denom=10**9,
    ipm_tol=1e-12,
    model_name="Lovasz_Theta_C5_Shannon_Capacity",
    cert_path=p_c5,
)
assert res_c5.certified_exact
ub_c5 = -res_c5.dual_bound
true_sqrt5 = math.sqrt(5.0)
assert float(ub_c5) >= true_sqrt5 and float(ub_c5) - true_sqrt5 < 1e-8
print(f"  Certified EXACT Q upper bound: Theta(C_5) <= theta(C_5) <= {ub_c5} = {float(ub_c5):.15f}")
print(f"  True Lovasz bound sqrt(5)                                = {true_sqrt5:.15f} (excess = {float(ub_c5)-true_sqrt5:.2e})")
register(p_c5)


# =============================================================================
# 4. Combinatorics: Petersen Graph Lovasz theta(P_10) == 4 (EXACT_OPTIMAL, gap=0!)
# =============================================================================
banner("4. COMBINATORICS: Petersen Graph Lovasz theta(P_10) == 4 (EXACT_OPTIMAL, gap=0)")
# 10 vertices: outer 5-cycle (0..4), inner 5-star (5..9), spokes (i, i+5)
pet_edges = (
    [(i, (i + 1) % 5) for i in range(5)] +
    [(5 + i, 5 + ((i + 2) % 5)) for i in range(5)] +
    [(i, i + 5) for i in range(5)]
)
I10 = [[Fraction(1 if r == c else 0) for c in range(10)] for r in range(10)]
A_pet = [[I10]] + [[sym_e(10, u, v)] for (u, v) in pet_edges]
b_pet = [Fraction(1)] + [Fraction(0)] * len(pet_edges)
C_pet = [[[-Fraction(1)] * 10 for _ in range(10)]]
# Exact optimal dual for strongly regular Petersen graph (10, 3, 0, 1; min eig of Adj is -2):
#   S = -J_10 + 4 I_10 + 2 Adj_10 >= 0  (Wait: eigenvalues of Adj are 3(x1), 1(x5), -2(x4);
#   J has 10 on all-ones, 0 elsewhere; so S has eigenvalues:
#   on 1: -10 + 4 + 6 = 0; on eig(1): 0 + 4 + 2 = 6; on eig(-2): 0 + 4 - 4 = 0! Exact PSD!)
#   Wait: A_edge has <sym_e(u,v), X> = 2 X_{uv}, so to put +2 on each edge in S = C - sum y_e A_e,
#   set y_0 = -4 (gives +4 I_10) and y_e = -2? Wait: C_{uv} = -1, S_{uv} = -1 - y_e = +1 (since -J + 2 Adj has -1 + 2 = +1 on edges!)
#   => y_e = -2! Check: -1 - (-2)*1 = +1! On non-edges: -1 - 0 = -1! On diag: -1 - (-4) = +3!
#   Verify (-J + 4 I + 2 Adj): diag = -1 + 4 = 3; edge = -1 + 2 = 1; non-edge = -1! EXACT!
#   And exact primal witness X*: independent set of size 4 in Petersen graph, e.g. {0, 2, 6, 9}!
#   Check pairwise non-edges of {0, 2, 6, 9}:
#     0-2 (non-edge), 0-6 (non-edge, 0 adj 1,4,5), 0-9 (non-edge),
#     2-6 (non-edge, 2 adj 1,3,7), 2-9 (non-edge), 6-9 (inner 5-star: 6 adj 8, 9? Wait: 5+1=6 adj 5+3=8 and 5+4=9! Oops!)
#   Pick valid 4-independent set: {0, 2, 8, 9}? Wait: 8-9 non-edge (5+3=8 adj 5+0=5, 5+1=6; 5+4=9 adj 5+1=6, 5+2=7)!
#   Check {0, 2, 8, 9}:
#     edges of 0: 1,4,5 (none in set)
#     edges of 2: 1,3,7 (none in set)
#     edges of 8: 3,5,6 (none in set)
#     edges of 9: 4,6,7 (none in set) -> VALID 4-INDEPENDENT SET!
ind4 = [0, 2, 8, 9]
X_pet_exact = [[Fraction(1, 4) if (r in ind4 and c in ind4) else Fraction(0) for c in range(10)] for r in range(10)]
y_pet_exact = [Fraction(-4)] + [Fraction(-2)] * len(pet_edges)
p_pet = os.path.join(CERT_DIR, "04_lovasz_theta_petersen_exact4.fxcert.json")
res_pet = certify_sdp_dual_bound(
    A_pet, b_pet, C_pet,
    y_hint=y_pet_exact,
    X_hint=[X_pet_exact],
    model_name="Lovasz_Theta_Petersen_Graph_Exact4",
    cert_path=p_pet,
)
assert res_pet.certified_exact and res_pet.status == "EXACT_OPTIMAL" and res_pet.duality_gap == 0
assert -res_pet.dual_bound == Fraction(4) and -res_pet.primal_objective == Fraction(4)
print(f"  Certified EXACT OPTIMAL: alpha(P_10) = theta(P_10) = {-res_pet.dual_bound} (EXACT gap = {res_pet.duality_gap}!)")
register(p_pet)


# =============================================================================
# 5. Global Optimization (SOS): Six-Hump Camel Function Global Lower Bound on R^2
# =============================================================================
banner("5. GLOBAL OPTIMIZATION (SOS): Six-Hump Camel Global Minimum on R^2")
# f(x, y) = 4 x^2 - (21/10) x^4 + (1/3) x^6 + x y - 4 y^2 + 4 y^4
# Known global minimum: f* = -1.031628453489877...
camel_poly = {
    (2, 0): Fraction(4),
    (4, 0): Fraction(-21, 10),
    (6, 0): Fraction(1, 3),
    (1, 1): Fraction(1),
    (0, 2): Fraction(-4),
    (0, 4): Fraction(4),
}
camel_mons = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0)]
p_camel = os.path.join(CERT_DIR, "05_sos_six_hump_camel_global_bound.fxcert.json")
res_camel = certify_sos_polynomial(
    camel_poly, ["x", "y"], camel_mons,
    target_lower_bound=None,
    max_denom=10**6,
    ipm_tol=1e-10,
    model_name="Six_Hump_Camel_Global_SOS_Lower_Bound",
    cert_path=p_camel,
)
assert res_camel.certified_exact
true_camel = -1.031628453489877
assert float(res_camel.lower_bound) <= true_camel + 1e-12 and true_camel - float(res_camel.lower_bound) < 1e-4
print(f"  Certified EXACT SOS global bound: f(x,y) >= {res_camel.lower_bound} = {float(res_camel.lower_bound):.12f}")
print(f"  True global minimum f*                    = {true_camel:.12f} (gap = {true_camel - float(res_camel.lower_bound):.2e})")
print(f"  SOS rank = {res_camel.rank} exact rational square terms (zero square roots!)")
register(p_camel)


# =============================================================================
# 6. Real Algebraic Geometry (Hilbert's 17th Problem): Motzkin * (x^2 + y^2 + 1)
# =============================================================================
banner("6. HILBERT'S 17TH PROBLEM (SOS): Motzkin Polynomial (x^2+y^2+1)*M(x,y) >= 0")
# M(x, y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1 (non-SOS nonnegative polynomial!)
# Multiply by (x^2 + y^2 + 1):
#   P(x, y) = x^6 y^2 + 2 x^4 y^4 + x^2 y^6 - 2 x^4 y^2 - 2 x^2 y^4 - 3 x^2 y^2 + x^2 + y^2 + 1
motzkin_mult = {
    (6, 2): Fraction(1),
    (4, 4): Fraction(2),
    (2, 6): Fraction(1),
    (4, 2): Fraction(-2),
    (2, 4): Fraction(-2),
    (2, 2): Fraction(-3),
    (2, 0): Fraction(1),
    (0, 2): Fraction(1),
    (0, 0): Fraction(1),
}
# Even-symmetry / Newton-polytope monomial basis for (x^2+y^2+1)*M(x,y):
# Include (0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,1),(2,2),(1,3),(2,1),(1,2)
motz_mons = [
    (0, 0), (1, 0), (0, 1), (1, 1),
    (2, 1), (1, 2), (3, 1), (2, 2), (1, 3),
]
p_motz = os.path.join(CERT_DIR, "06_sos_hilbert17_motzkin.fxcert.json")
res_motz = certify_sos_polynomial(
    motzkin_mult, ["x", "y"], motz_mons,
    target_lower_bound=Fraction(0),
    max_denom=10**4,
    ipm_tol=1e-10,
    model_name="Hilbert17_Motzkin_Rational_SOS_Proof",
    cert_path=p_motz,
)
assert res_motz.certified_exact and res_motz.lower_bound == Fraction(0)
print(f"  Certified EXACT Q Hilbert-17th identity: (x^2+y^2+1)*M(x,y) === sum_{{k=1}}^{res_motz.rank} d_k * q_k(x,y)^2 >= 0!")
print(f"  => Proves Motzkin polynomial M(x,y) >= 0 for ALL (x,y) in R^2 with ZERO float error!")
register(p_motz)


# =============================================================================
# 7. Nonlinear Control Theory (SOS): Global Lyapunov Stability Certificate
# =============================================================================
banner("7. NONLINEAR CONTROL (SOS): Global Lyapunov Stability Certificate (-V_dot >= 0)")
# Nonlinear ODE:
#   x_dot = -x + x*y - y^2 - x^3
#   y_dot = -2*y - x^2 + x*y^2 - 2*y^3
# Lyapunov function V(x,y) = x^2 + y^2 > 0:
#   -V_dot(x,y) = -(2x x_dot + 2y y_dot)
#               = 2 x^2 - 2 x^2 y + 2 x y^2 + 2 x^4 + 4 y^2 + 2 x^2 y - 2 x y^3 + 4 y^4
#               = 2 x^2 + 4 y^2 + 2 x y^2 + 2 x^4 - 2 x y^3 + 4 y^4
# Check: at all (x,y), 2x^2 + 2xy^2 + 4y^4 + 4y^2 + 2x^4 - 2xy^3 >= 0!
lyap_neg_vdot = {
    (2, 0): Fraction(2),
    (0, 2): Fraction(4),
    (1, 2): Fraction(2),
    (4, 0): Fraction(2),
    (1, 3): Fraction(-2),
    (0, 4): Fraction(4),
}
lyap_mons = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
p_lyap = os.path.join(CERT_DIR, "07_sos_nonlinear_lyapunov_stability.fxcert.json")
res_lyap = certify_sos_polynomial(
    lyap_neg_vdot, ["x", "y"], lyap_mons,
    target_lower_bound=Fraction(0),
    max_denom=10**4,
    ipm_tol=1e-10,
    model_name="Global_Nonlinear_Lyapunov_Stability_SOS",
    cert_path=p_lyap,
)
assert res_lyap.certified_exact and res_lyap.lower_bound == Fraction(0)
print(f"  Certified EXACT Q Lyapunov stability: -V_dot(x,y) === sum_{{k=1}}^{res_lyap.rank} d_k * q_k(x,y)^2 >= 0 on R^2!")
register(p_lyap)


# =============================================================================
# 8. Degenerate SDP: Pataki d_sing = 3 Positive-Duality-Gap Theorem (p*=1, d*=0)
# =============================================================================
banner("8. DEGENERATE SDP: Pataki d_sing=3 Positive-Duality-Gap SDP (p*=1 vs d*=0)")
# S_+^5, 4 constraints: x11=0, x22+2x13=0, x33+2x24=0, x44+2x35=1, min x44!
A_pat = [
    sym_e(5, 0, 0),
    [[Fraction(1 if (r == 1 and c == 1) or (r == 0 and c == 2) or (r == 2 and c == 0) else 0) for c in range(5)] for r in range(5)],
    [[Fraction(1 if (r == 2 and c == 2) or (r == 1 and c == 3) or (r == 3 and c == 1) else 0) for c in range(5)] for r in range(5)],
    [[Fraction(1 if (r == 3 and c == 3) or (r == 2 and c == 4) or (r == 4 and c == 2) else 0) for c in range(5)] for r in range(5)],
]
b_pat = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
C_pat = sym_e(5, 3, 3)
fr_ys_pat = [
    [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
    [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
]
X_red_pat = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
y_red_pat = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
p_pat = os.path.join(CERT_DIR, "08_pataki_dsing3_duality_gap.fxcert.json")
res_pat = certify_sdp_fr_chain(
    A_pat, b_pat, C_pat, fr_ys_pat,
    reduced_X_in=X_red_pat,
    reduced_y_in=y_red_pat,
    model_name="Pataki_dsing3_Positive_Duality_Gap",
    cert_path=p_pat,
)
assert res_pat.certified_exact and res_pat.primal_objective == Fraction(1)
print(f"  Certified EXACT FR OPTIMALITY: d_sing=3, true p* = {res_pat.primal_objective} (standard dual d* = 0, gap = 1)!")
register(p_pat)


# =============================================================================
# 9. Discrete Geometry: 8D E_8 Kissing Number tau_8 <= 240 (Odlyzko-Sloane / Delsarte)
# =============================================================================
banner("9. DISCRETE GEOMETRY: 8D E_8 Kissing Number tau_8 <= 240 (Exact SOS + Gegenbauer)")
# Delsarte linear programming theorem on S^{d-1} (d = 8, alpha = (d-2)/2 = 3):
# If f(t) = sum_{k=0}^6 c_k P_k^{(8)}(t) satisfies c_0 > 0, c_k >= 0 (k>=1), and f(t) <= 0 on [-1, 1/2],
# then every spherical code with pairwise inner products <= 1/2 has size <= f(1)/c_0!
# Odlyzko-Sloane magic polynomial: f(t) = (t + 1) * (t + 1/2)^2 * t^2 * (t - 1/2)
# Exact expansion in normalized 8D Gegenbauer polynomials P_k^{(8)}(t) (P_k(1) = 1):
# Recurrence for d=8 (lambda = (d-2)/2 = 3):
#   C_0^3(t) = 1, C_1^3(t) = 6t, k C_k^3(t) = 2(k+2) t C_{k-1}^3(t) - (k+4) C_{k-2}^3(t)
#   P_k(t) = C_k^3(t) / C_k^3(1)
def poly_mul_1d(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out

# Compute P_0..P_6 in ascending powers [a_0, a_1, ..., a_k]
C_geg = [[Fraction(1)], [Fraction(0), Fraction(6)]]
for k in range(2, 7):
    prev1 = [Fraction(0)] + [Fraction(2 * (k + 2)) * v for v in C_geg[k - 1]]
    prev2 = [Fraction(-(k + 4)) * v for v in C_geg[k - 2]] + [Fraction(0), Fraction(0)]
    C_geg.append([(a + b) / k for a, b in zip(prev1, prev2)])
P_geg = [[v / sum(p) for v in p] for p in C_geg]

# Build f(t) = (t + 1)(t + 1/2)^2 t^2 (t - 1/2)
f_t = [Fraction(1)]
for fac in ([Fraction(1), Fraction(1)], [Fraction(1, 2), Fraction(1)], [Fraction(1, 2), Fraction(1)],
            [Fraction(0), Fraction(1)], [Fraction(0), Fraction(1)], [Fraction(-1, 2), Fraction(1)]):
    f_t = poly_mul_1d(f_t, fac)
# Exact Gegenbauer decomposition f(t) = sum_{k=0}^6 c_k P_k(t) by triangular back-substitution
rem = f_t[:]
c_geg = [Fraction(0)] * 7
for k in range(6, -1, -1):
    ck = rem[k] / P_geg[k][k]
    c_geg[k] = ck
    for i in range(k + 1):
        rem[i] -= ck * P_geg[k][i]
assert all(v == 0 for v in rem)
assert c_geg[0] > 0 and all(ck >= 0 for ck in c_geg[1:])
kissing_bound = sum(f_t) / c_geg[0]
assert kissing_bound == Fraction(240)

# Now certify -f(t) >= 0 on [-1, 1/2] using FacetEx exact SOS via exact rational substitution
# t = (-1 + (1/2) u^2) / (1 + u^2) <=> (1 + u^2)^6 * (-f(t(u))) >= 0 for ALL u in R!
# Check: as u ranges over R, t(u) = (-1 + u^2/2)/(1 + u^2) covers [-1, 1/2) bijectively (and limit 1/2)!
# Multiply -f(t) by (1 + u^2)^6:
#   (t + 1)     -> (3/2) u^2
#   (1/2 - t)   -> (3/2)
#   (t + 1/2)   -> (-1/2 + u^2)
#   t           -> (-1 + (1/2) u^2)
# So Q(u) := (1 + u^2)^6 * (-f(t(u))) = (9/4) * u^2 * (u^2 - 1/2)^2 * ((1/2) u^2 - 1)^2 (degree 10 in u, even!)
# Write as a polynomial in s = u^2: Q_s(s) = (9/4) s (s - 1/2)^2 (s/2 - 1)^2, so Q(u) in u has monomials u^1, u^3, u^5!
Q_u = [Fraction(9, 4), Fraction(0)]  # wait build directly in u: (9/4)*u^2 * (u^2 - 1/2)^2 * (u^2/2 - 1)^2
q_u_poly = [Fraction(0), Fraction(0), Fraction(9, 4)]  # (9/4) u^2
for fac in ([Fraction(-1, 2), Fraction(0), Fraction(1)], [Fraction(-1, 2), Fraction(0), Fraction(1)],
            [Fraction(-1), Fraction(0), Fraction(1, 2)], [Fraction(-1), Fraction(0), Fraction(1, 2)]):
    q_u_poly = poly_mul_1d(q_u_poly, fac)
e8_sos_poly = {(deg,): coeff for deg, coeff in enumerate(q_u_poly) if coeff != 0}
# Notice (1+u^2)^6 (-f(t(u))) has NO constant term (root at u=0 => t=-1); add exact basis (0,), (1,), (3,), (5,)
e8_mons = [(1,), (3,), (5,)]
p_e8 = os.path.join(CERT_DIR, "09_sos_e8_kissing_number_240.fxcert.json")
res_e8 = certify_sos_polynomial(
    e8_sos_poly, ["u"], e8_mons,
    target_lower_bound=Fraction(0),
    max_denom=10**4,
    ipm_tol=1e-10,
    model_name="Delsarte_E8_8D_Kissing_Number_240_SOS",
    cert_path=p_e8,
)
assert res_e8.certified_exact and res_e8.lower_bound == Fraction(0)
print(f"  Exact 8D Gegenbauer coeffs c_0..c_6 = {[str(c) for c in c_geg]} (ALL >= 0, c_0 > 0!)")
print(f"  Exact Delsarte ratio f(1)/c_0       = {kissing_bound}  ==>  EXACT PROVEN BOUND: tau_8 <= 240!")
print(f"  Exact SOS proof of -f(t) >= 0 on [-1, 1/2] via rational parametrization t = (-1 + u^2/2)/(1 + u^2):")
register(p_e8)


# =============================================================================
# 10. Harmonic Analysis (v4.2 Interval-SDP): k=4 Gaussian "Plurality is Stablest"
#     Continuous Slab rho in [7/50, 3/20] Region-1 Spectral LMI (DOI: 10.5281/zenodo.25164968)
# =============================================================================
banner("10. HARMONIC ANALYSIS (INTERVAL-SDP): k=4 Plurality Slab [7/50, 3/20] Region-1 LMI")
# Exact conservative rational outer enclosure of the 6x6 FE_UPWARD Slab-4 Region-1 matrix
# from Henry (2026), DOI: 10.5281/zenodo.25164968 (proving lambda_max(M(rho)) < 1 uniformly
# over the entire continuous correlation slab rho in [7/50, 3/20]).
_pl_diag_lo = [
    Fraction(14094805729, 10**12),
    Fraction(702837266158, 10**12),
    Fraction(702837266158, 10**12),
    Fraction(339319454686, 10**12),
    Fraction(339319454686, 10**12),
    Fraction(339319454686, 10**12),
]
_pl_diag_hi = [
    Fraction(14094805730, 10**12),
    Fraction(702837266159, 10**12),
    Fraction(702837266159, 10**12),
    Fraction(339319454689, 10**12),
    Fraction(339319454689, 10**12),
    Fraction(339319454689, 10**12),
]
_pl_off_eps = Fraction(3, 10**13)
Mlo_pl = [
    [_pl_diag_lo[i] if i == j else -_pl_off_eps for j in range(6)]
    for i in range(6)
]
Mhi_pl = [
    [_pl_diag_hi[i] if i == j else _pl_off_eps for j in range(6)]
    for i in range(6)
]
p_pl_lmi = os.path.join(CERT_DIR, "10_plurality_k4_slab4_region1_interval_lmi.fxcert.json")
res_pl_lmi = certify_interval_spectral_ub(
    Mlo_pl, Mhi_pl, theta=Fraction(1),
    strict=True, pad_mode="auto", snap_bits="auto",
    model_name="Plurality_k4_Slab4_Region1_IntervalLMI",
    cert_path=p_pl_lmi,
)
assert res_pl_lmi.certified and res_pl_lmi.interval_cert.certified_pd
print(
    f"  Certified EXACT Q continuous-slab LMI: I_6 - M(rho) > 0 for ALL rho in [7/50, 3/20] "
    f"(pad={res_pl_lmi.interval_cert.pad_mode}, snap={res_pl_lmi.interval_cert.snap_bits}b, "
    f"max_piv={res_pl_lmi.interval_cert.max_pivot_bits}b)"
)
register(p_pl_lmi)


# =============================================================================
# 11. Geometric Inequality (v4.2 Polytope-PSD): k=4 Plurality Procrustes 5-Simplex Exclusion
# =============================================================================
banner("11. GEOMETRIC INEQUALITY (POLYTOPE-PSD): k=4 Plurality Procrustes 5-Simplex Exclusion")
# Primary root 5-simplex on S^5 from the k=4 Plurality global exterior proof
# (DOI: 10.5281/zenodo.25164968), mapped to exact rational interval 3x3 symmetric
# matrices [S_lo^(k), S_hi^(k)] (k=0..5) via exact squaring-verified 1/sqrt(2,3,6).
def _inv_sqrt_iv(m_int: int, den: int = 10**8):
    k = int(math.floor(den / math.sqrt(m_int)))
    lo, hi = Fraction(k, den), Fraction(k + 1, den)
    while m_int * lo * lo > 1:
        k -= 1
        lo = Fraction(k, den)
    while m_int * hi * hi < 1:
        hi = Fraction(hi.numerator + 1, den)
    assert m_int * lo * lo <= 1 <= m_int * hi * hi
    return lo, hi

def _iv_mul_q(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(ps), max(ps)

def _iv_add_q(a, b):
    return a[0] + b[0], a[1] + b[1]

def _iv_neg_q(a):
    return -a[1], -a[0]

_is2, _is3, _is6 = _inv_sqrt_iv(2), _inv_sqrt_iv(3), _inv_sqrt_iv(6)
# Exact squaring-verified sqrt(3)/2 = (3/2) * (1/sqrt(3))
_s3h = (Fraction(3, 2) * _is3[0], Fraction(3, 2) * _is3[1])
_z = (Fraction(0), Fraction(0))
_one = (Fraction(1), Fraction(1))
_mone = (Fraction(-1), Fraction(-1))
_half = (Fraction(1, 2), Fraction(1, 2))
_proc_u_verts = [
    [_is2, _z, _is2, _z, _z, _z],
    [_z, _z, _one, _z, _z, _z],
    [_z, _s3h, _half, _z, _z, _z],
    [_z, _z, _z, _mone, _z, _z],
    [_z, _z, _z, _z, _one, _z],
    [_z, _z, _z, _z, _z, _one],
]
Slo_proc, Shi_proc = [], []
for uv in _proc_u_verts:
    t0 = _iv_mul_q(uv[0], _is3)
    t1 = _iv_mul_q(uv[1], _is2)
    t2 = _iv_mul_q(uv[2], _is6)
    two_t2 = (Fraction(2) * t2[0], Fraction(2) * t2[1])
    s00 = _iv_add_q(_iv_add_q(t0, t1), t2)
    s11 = _iv_add_q(_iv_add_q(t0, _iv_neg_q(t1)), t2)
    s22 = _iv_add_q(t0, _iv_neg_q(two_t2))
    s01 = _iv_mul_q(uv[3], _is2)
    s02 = _iv_mul_q(uv[4], _is2)
    s12 = _iv_mul_q(uv[5], _is2)
    Slo_proc.append([[s00[0], s01[0], s02[0]], [s01[0], s11[0], s12[0]], [s02[0], s12[0], s22[0]]])
    Shi_proc.append([[s00[1], s01[1], s02[1]], [s01[1], s11[1], s12[1]], [s02[1], s12[1], s22[1]]])

p_proc = os.path.join(CERT_DIR, "11_plurality_k4_procrustes_simplex_exclusion.fxcert.json")
res_proc = certify_polytope_psd_exclusion(
    Slo_proc, Shi_proc,
    witness_w=[Fraction(-234116, 10**6), Fraction(-322958, 10**6), Fraction(917000, 10**6)],
    model_name="Plurality_k4_Procrustes_5Simplex_Exclusion",
    cert_path=p_proc,
)
assert res_proc.certified and res_proc.max_upper_bound < 0
print(
    f"  Certified EXACT Q 5-simplex exclusion from S_+^3: "
    f"max_k sup (w^T S(V_k) w) = {float(res_proc.max_upper_bound):.6f} < 0!"
)
register(p_proc)


# =============================================================================
# 12. Conic Geometry (v4.2 Polytope-PSD): Rank-2-Only Spectraplex Separation
# =============================================================================
banner("12. CONIC GEOMETRY (POLYTOPE-PSD): Rank-2-Only Spectraplex Exclusion (No Rank-1 Witness!)")
# 4-vertex interval polytope in S^2 where EVERY unit vector w in R^2 gives
# max_k w^T S_k w >= (3*sqrt(2) - 2)/4 > +0.56 (NO rank-1 separating witness exists!),
# yet FacetEx v4.2 automatically finds & certifies a rank-2 PSD matrix W >= 0 with <W, S_k> < 0!
_S2_base = [
    [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-2)]],
    [[Fraction(-2), Fraction(0)], [Fraction(0), Fraction(1)]],
    [[Fraction(-1, 2), Fraction(3, 2)], [Fraction(3, 2), Fraction(-1, 2)]],
    [[Fraction(-1, 2), Fraction(-3, 2)], [Fraction(-3, 2), Fraction(-1, 2)]],
]
_S2_lo = [[[S[i][j] - Fraction(1, 100) for j in range(2)] for i in range(2)] for S in _S2_base]
_S2_hi = [[[S[i][j] + Fraction(1, 100) for j in range(2)] for i in range(2)] for S in _S2_base]
p_rk2 = os.path.join(CERT_DIR, "12_polytope_rank2_spectraplex_exclusion.fxcert.json")
res_rk2 = certify_polytope_psd_exclusion(
    _S2_lo, _S2_hi,
    model_name="Rank2_Only_Spectraplex_Polytope_Exclusion",
    cert_path=p_rk2,
)
assert res_rk2.certified and res_rk2.witness_type == "psd_matrix" and res_rk2.max_upper_bound < 0
print(
    f"  Certified EXACT Q rank-2 PSD separation: W >= 0 (rank={res_rk2.W_cert.rank}), "
    f"max_k sup <W, S_k> = {res_rk2.max_upper_bound} ({float(res_rk2.max_upper_bound):.6f}) < 0!"
)
register(p_rk2)


# =============================================================================
# INDEPENDENT ZERO-TRUST STANDALONE REFEREE VERIFICATION OF ALL 9 CERTIFICATES!
# =============================================================================
banner("STANDALONE ZERO-DEPENDENCY REFEREE CHECKER (verify_fxcert_sdp_standalone.py)")
standalone = os.path.join(ROOT, "bench", "verify_fxcert_sdp_standalone.py")
proc = subprocess.run([sys.executable, standalone] + certs_created, capture_output=True, text=True)
print(proc.stdout.strip())
if proc.returncode != 0:
    print(proc.stderr)
    sys.exit(1)
print(f"\nALL {len(certs_created)}/{len(certs_created)} SCIENTIFIC & MATHEMATICAL BOUND CERTIFICATES PASSED ZERO-TRUST VERIFICATION!")
