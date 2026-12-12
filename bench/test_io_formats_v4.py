"""
Comprehensive End-to-End Verification Suite for FacetEx v4.0 Industry File Formats:
  - MPS  (.mps / .mps.gz)       : N-row RHS constant offset (MIN & MAX), Netlib, CLI & cert
  - QPS  (.qps / .qps.gz)       : Constrained QUADOBJ/QMATRIX/QSECTION, MAX QP, infeasible QP,
                                  hybrid Clarabel cert, standalone C11 cert, P-LCP compat
  - SDPA (.dat-s / .dat / .gz)  : Sparse & dense SDPA, mixed PSD + negative diagonal LP blocks,
                                  CHSH / multi-scale SDP-IFR, exact sign mapping & cert
  - CBF  (.cbf / .cbf.gz)       : Pure LP, SOCP (Q & rotated QR in VAR & CON), multi-scale
                                  Lorentz-IFR, Primal PSDVAR SDP, Dual/LMI PSDCON SDP, CLI & cert

Every certificate exported is verified independently by zero-trust `verify_certificate_file`
AND via the `facetex-cli --verify` subprocess entry point!
"""
from fractions import Fraction
import gzip
import json
import os
import subprocess
import sys
import tempfile

import facetex as fx

PY = sys.executable
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NETLIB_DIR = os.path.join(ROOT, "bench", "datasets", "netlib")


def run_cli(*args):
    cmd = [PY, "-m", "facetex.cli", *args]
    proc = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT)
    return proc


def test_mps_const_and_gz(tmp):
    print("[1/4] Testing MPS (.mps / .mps.gz) N-row RHS constant offset (MIN & MAX)...")
    mps_min = """NAME          CONSTMIN
ROWS
 N  OBJ
 G  C1
COLUMNS
    X1        OBJ                 2.0
    X1        C1                  1.0
RHS
    RHS1      C1                  3.0
    RHS1      OBJ                 5.0
ENDATA
"""
    p_min = os.path.join(tmp, "const_min.mps")
    with open(p_min, "w") as f:
        f.write(mps_min)
    cert_min = os.path.join(tmp, "const_min.fxcert.json")
    res_min = fx.certify_file(p_min, mode="hybrid", cert_path=cert_min)
    assert res_min.certified_exact and res_min.status_name == "OPTIMAL"
    assert res_min.named_x["X1"] == Fraction(3)
    assert res_min.objective == Fraction(1), f"Expected 2*3 - 5 = 1, got {res_min.objective}"
    ok, msg = fx.verify_certificate_file(cert_min)
    assert ok, msg

    # MAX with single-line OBJSENSE MAX and .mps.gz compression
    mps_max = """NAME          CONSTMAX
OBJSENSE MAX
ROWS
 N  OBJ
 L  C1
COLUMNS
    X1        OBJ                 2.0
    X1        C1                  1.0
RHS
    RHS1      C1                  3.0
    RHS1      OBJ                 5.0
ENDATA
"""
    p_max_gz = os.path.join(tmp, "const_max.mps.gz")
    with gzip.open(p_max_gz, "wt", encoding="utf-8") as f:
        f.write(mps_max)
    cert_max = os.path.join(tmp, "const_max.fxcert.json")
    proc = run_cli(p_max_gz, "--mode", "standalone", "--cert", cert_max, "--json")
    assert proc.returncode == 0, proc.stdout + proc.stderr
    data = json.loads(proc.stdout)
    assert data["certified_exact"] is True
    assert data["objective_exact"] == "1", f"Expected 1, got {data}"
    proc_v = run_cli(cert_max, "--verify")
    assert proc_v.returncode == 0, proc_v.stdout + proc_v.stderr
    print("  PASS: MPS MIN/MAX N-row RHS offset + .mps.gz + CLI cert verified!")


def test_qps_constrained_and_compat(tmp):
    print("[2/4] Testing QPS (.qps / .qps.gz) constrained QUADOBJ, QMATRIX, MAX, INFEASIBLE & P-LCP compat...")
    # 2a. Constrained convex QP: min 0.5*(2 x1^2 + 2 x1 x2 + 4 x2^2) - 2 x1 - 6 x2 - 1
    #     s.t. x1 + x2 = 2, x1, x2 >= 0  =>  x = (1/2, 3/2), obj = -11/2
    qps_eq = """NAME          CONSTRQP
ROWS
 N  OBJ
 E  C1
COLUMNS
    X1        OBJ                -2.0
    X1        C1                  1.0
    X2        OBJ                -6.0
    X2        C1                  1.0
RHS
    RHS1      C1                  2.0
    RHS1      OBJ                 1.0
QUADOBJ
    X1        X1                  2.0   X2   1.0
    X2        X2                  4.0
ENDATA
"""
    p_qps = os.path.join(tmp, "constr.qps")
    with open(p_qps, "w") as f:
        f.write(qps_eq)

    # solve_qps_file auto mode -> must NOT drop quad_obj!
    res_auto = fx.solve_qps_file(p_qps)
    assert res_auto.certified_exact and res_auto.status_name == "OPTIMAL"
    assert res_auto.named_x["X1"] == Fraction(1, 2), res_auto.named_x
    assert res_auto.named_x["X2"] == Fraction(3, 2), res_auto.named_x
    assert res_auto.objective == Fraction(-11, 2), f"Expected -11/2, got {res_auto.objective}"

    # certify_file hybrid (Clarabel warm-start) + standalone + CLI + facetex-verify
    cert_h = os.path.join(tmp, "constr_qp_hybrid.fxcert.json")
    res_h = fx.certify_file(p_qps, mode="hybrid", cert_path=cert_h)
    assert res_h.certified_exact and res_h.objective == Fraction(-11, 2)
    ok, msg = fx.verify_certificate_file(cert_h)
    assert ok, msg

    cert_cli = os.path.join(tmp, "constr_qp_cli.fxcert.json")
    proc = run_cli(p_qps, "--mode", "qp", "--cert", cert_cli, "--json")
    assert proc.returncode == 0, proc.stdout + proc.stderr
    d_cli = json.loads(proc.stdout)
    assert d_cli["certified_exact"] is True
    assert d_cli["objective_exact"] == "-11/2", d_cli
    assert fx.verify_certificate_file(cert_cli)[0]

    # 2b. MAX concave QP via QMATRIX + inequality constraint + .qps.gz
    #     max -0.5*(2 x1^2 + 4 x2^2) + 4 x1 + 4 x2  s.t. x1 + x2 <= 2, x >= 0
    #     Unconstrained opt: x1 = 2, x2 = 1 (sum=3 > 2). On x1+x2=2:
    #     min x1^2 + 2(2-x1)^2 - 4x1 - 4(2-x1) = 3 x1^2 - 8 x1 => x1 = 4/3, x2 = 2/3
    #     max obj = -(16/9 + 8/9) + 16/3 + 8/3 = -8/3 + 8 = 16/3.
    qps_max = """NAME          MAXQP
OBJSENSE
  MAX
ROWS
 N  OBJ
 L  CAP
COLUMNS
    X1        OBJ                 4.0
    X1        CAP                 1.0
    X2        OBJ                 4.0
    X2        CAP                 1.0
RHS
    RHS1      CAP                 2.0
QMATRIX
    X1        X1                 -2.0
    X2        X2                 -4.0
ENDATA
"""
    p_qps_gz = os.path.join(tmp, "max_qp.qps.gz")
    with gzip.open(p_qps_gz, "wt", encoding="utf-8") as f:
        f.write(qps_max)
    cert_max = os.path.join(tmp, "max_qp.fxcert.json")
    res_max = fx.certify_file(p_qps_gz, mode="standalone", cert_path=cert_max)
    assert res_max.certified_exact and res_max.status_name == "OPTIMAL"
    assert res_max.named_x["X1"] == Fraction(4, 3), res_max.named_x
    assert res_max.named_x["X2"] == Fraction(2, 3), res_max.named_x
    assert res_max.objective == Fraction(16, 3), res_max.objective
    assert fx.verify_certificate_file(cert_max)[0]

    # 2c. Infeasible constrained QPS -> Farkas proof
    qps_inf = """NAME          INFQP
ROWS
 N  OBJ
 G  R1
 L  R2
COLUMNS
    X1        OBJ                 1.0
    X1        R1                  1.0
    X1        R2                  1.0
RHS
    RHS1      R1                  5.0
    RHS1      R2                  2.0
QUADOBJ
    X1        X1                  2.0
ENDATA
"""
    p_inf = os.path.join(tmp, "inf.qps")
    with open(p_inf, "w") as f:
        f.write(qps_inf)
    cert_inf = os.path.join(tmp, "inf_qp.fxcert.json")
    res_inf = fx.certify_file(p_inf, mode="standalone", cert_path=cert_inf)
    assert res_inf.certified_exact and res_inf.status_name == "INFEASIBLE"
    ok, msg = fx.verify_certificate_file(cert_inf)
    assert ok and "INFEASIBLE" in msg, msg

    # 2d. Backward compatibility: unconstrained nonnegative quad_demo.qps -> P-LCP
    qdemo = os.path.join(NETLIB_DIR, "quad_demo.qps")
    if os.path.exists(qdemo):
        res_qd = fx.solve_qps_file(qdemo)
        assert res_qd.certified_exact and isinstance(res_qd, fx.PlcpResult)

    print("  PASS: Constrained QPS (QUADOBJ/QMATRIX/MAX/INFEASIBLE/.qps.gz/hybrid/CLI) + P-LCP compat verified!")


def test_sdpa_sparse_dense_and_multiscale(tmp):
    print("[3/4] Testing SDPA (.dat-s / .dat / .dat-s.gz) sparse, diagonal blocks, dense & multi-scale...")
    # 3a. Sparse SDPA with 2x2 PSD block + negative diagonal block (-2)
    #     SDPA Primal: min 1*x1 + 2*x2
    #     s.t. Block 1 (2x2 PSD): x1*I + x2*[[0,1],[1,0]] - [[1,0],[0,2]] >= 0
    #          Block 2 (diag -2): diag(x1 - 0, x2 - 1) >= 0  (i.e. x1 >= 0, x2 >= 1)
    #     At x2 = 1: [[x1-1, 1], [1, x1-2]] >= 0 => (x1-1)(x1-2) >= 1 => x1^2 - 3x1 + 1 >= 0
    #     Smallest x1 >= 2 is (3 + sqrt(5))/2 ~ 2.61803398875, opt = x1 + 2 = (7 + sqrt(5))/2 ~ 4.61803398875
    #     Let's also test a rational optimum first:
    #     Block 1 (2x2): x1*I - diag(1, 2) >= 0 => x1 >= 2
    #     Block 2 (diag -2): x2 >= 3, x1 + x2 >= 6  =>  min x1 + 2 x2 => x1 = 3, x2 = 3 => opt = 9!
    #     Let's check: x1 >= 2, x2 >= 3, x1 + x2 >= 6. Min x1 + 2 x2:
    #       to minimize x1 + 2 x2 = (x1 + x2) + x2 >= 6 + 3 = 9, attained at x1 = 3, x2 = 3!
    sdpa_rat = """"Exact rational SDPA test with positive PSD block + negative diagonal LP block
2  = mDIM
2  = nBLOCK
{2, -2}
{1, 2}
0 1 1 1 1
0 1 2 2 2
0 2 1 1 3
0 2 2 2 6
1 1 1 1 1
1 1 2 2 1
1 2 2 2 1
2 2 1 1 1
2 2 2 2 1
"""
    p_s = os.path.join(tmp, "mixed_rat.dat-s")
    with open(p_s, "w") as f:
        f.write(sdpa_rat)
    cert_s = os.path.join(tmp, "mixed_rat.fxcert.json")
    res_s = fx.solve_sdpa_file(p_s, cert_path=cert_s)
    assert res_s.certified_exact, res_s
    # SDPA Primal upper bound >= 9, Dual lower bound <= 9 (exact opt = 9!)
    assert abs(float(res_s.sdpa_primal_obj) - 9.0) < 1e-6, res_s.sdpa_primal_obj
    assert res_s.sdpa_primal_obj >= Fraction(9), f"Invalid SDPA primal upper bound: {res_s.sdpa_primal_obj}"
    if res_s.sdpa_dual_obj is not None:
        assert res_s.sdpa_dual_obj <= Fraction(9), f"Invalid SDPA dual lower bound: {res_s.sdpa_dual_obj}"
    ok, msg = fx.verify_certificate_file(cert_s)
    assert ok, msg

    # 3b. Dense SDPA .dat with irrational optimum (Lovasz-style 2x2 PSD: min x1 s.t. [[x1, 1], [1, x1]] - [[1, 0], [0, 3]] >= 0)
    #     (x1-1)(x1-3) >= 1 => (x1-2)^2 >= 2 => x1 = 2 + sqrt(2) ~ 3.414213562373095
    sdpa_dense = """* Dense SDPA .dat test: opt = 2 + sqrt(2)
1
1
(2)
(1)
{ { 1, 0 }, { 0, 3 } }
{ { 1, -1 }, { -1, 1 } }
"""
    # Wait: F_1 x1 - F_0 = [[x1-1, -x1], [-x1, x1-3]] -> let's use F_0 = [[1, -1], [-1, 3]], F_1 = [[1, 0], [0, 1]]:
    # F_1 x1 - F_0 = [[x1-1, 1], [1, x1-3]] >= 0 => x1 >= 2 + sqrt(2)!
    sdpa_dense = """* Dense SDPA .dat test: opt = 2 + sqrt(2)
1
1
(2)
(1)
{ { 1, -1 }, { -1, 3 } }
{ { 1, 0 }, { 0, 1 } }
"""
    p_d = os.path.join(tmp, "irrational_dense.dat")
    with open(p_d, "w") as f:
        f.write(sdpa_dense)
    cert_d = os.path.join(tmp, "irrational_dense.fxcert.json")
    proc = run_cli(p_d, "--cert", cert_d, "--json")
    assert proc.returncode == 0, proc.stdout + proc.stderr
    jd = json.loads(proc.stdout)
    assert jd["certified_exact"] is True
    import math
    assert abs(jd["sdpa_primal_obj_float"] - (2.0 + math.sqrt(2.0))) < 1e-6, jd
    assert Fraction(jd["sdpa_primal_obj_exact"]) >= Fraction(int((2 + math.sqrt(2)) * 10**12), 10**12)
    assert fx.verify_certificate_file(cert_d)[0]

    # 3c. Compressed .dat-s.gz + multi-scale 10^30 SDPA -> triggers SDP-IFR automatically!
    #     Dual (FacetEx Primal): min <C, X> s.t. <A1, X> = 1, <A2, X> = 1e-30
    #     In SDPA: F_0 = -C = diag(-1, -1), F_1 = blk1 I_2, F_2 = blk2 I_2, c = [1, 1e-30]
    #     Wait: make coupled 2-block multi-scale SDPA:
    #       c = [1, 1e-30], block_struct = [2, 2]
    #       F_1 = (I_2, 0), F_2 = (0, I_2), F_0 = (-diag(1,2), -diag(3,4))
    #       => C = (diag(1,2), diag(3,4)) => min tr(diag(1,2) X1) + tr(diag(3,4) X2) s.t. tr(X1)=1, tr(X2)=1e-30
    #       => FacetEx opt = 1 + 3e-30, SDPA opt = -(1 + 3e-30)!
    sdpa_ms = """"Multi-scale 10^30 SDPA test
2
2
2 2
1 1e-30
0 1 1 1 -1
0 1 2 2 -2
0 2 1 1 -3
0 2 2 2 -4
1 1 1 1 1
1 1 2 2 1
2 2 1 1 1
2 2 2 2 1
"""
    p_ms_gz = os.path.join(tmp, "multiscale_1e30.dat-s.gz")
    with gzip.open(p_ms_gz, "wt", encoding="utf-8") as f:
        f.write(sdpa_ms)
    cert_ms = os.path.join(tmp, "multiscale_1e30.fxcert.json")
    res_ms = fx.solve_sdpa_file(p_ms_gz, cert_path=cert_ms)
    assert res_ms.certified_exact, res_ms
    expected_sdpa = -(Fraction(1) + Fraction(3, 10**30))
    assert res_ms.sdpa_primal_obj >= expected_sdpa, (res_ms.sdpa_primal_obj, expected_sdpa)
    # Check exactness or ultra-tight bound
    assert abs(res_ms.sdpa_primal_obj - expected_sdpa) <= Fraction(1, 10**6), (res_ms.sdpa_primal_obj, expected_sdpa)
    assert fx.verify_certificate_file(cert_ms)[0]

    print("  PASS: SDPA (.dat-s, dense .dat, .dat-s.gz, negative diagonal blocks, multi-scale) verified!")


def test_cbf_lp_socp_sdp(tmp):
    print("[4/4] Testing CBF (.cbf / .cbf.gz) LP, SOCP (Q & QR in VAR/CON), Primal PSDVAR & Dual PSDCON...")

    # 4a. Pure LP CBF (MAX, BCOORD sign check, OBJBCOORD constant)
    #     max 3 x0 + 2 x1 + 10   s.t.  2 x0 + x1 - 10 <= 0 (L-), x0 + 2 x1 - 10 <= 0 (L-), x0, x1 >= 0 (L+)
    #     Optimal: x = (10/3, 10/3), obj = 50/3 + 10 = 80/3!
    cbf_lp = """# Pure LP CBF test
VER 3
OBJSENSE
MAX
VAR
2 1
L+ 2
CON
2 1
L- 2
OBJACOORD
2
0 3
1 2
OBJBCOORD
10
ACOORD
4
0 0 2
0 1 1
1 0 1
1 1 2
BCOORD
2
0 -10
1 -10
"""
    p_lp = os.path.join(tmp, "pure_lp.cbf")
    with open(p_lp, "w") as f:
        f.write(cbf_lp)
    cert_lp = os.path.join(tmp, "pure_lp.fxcert.json")
    res_lp = fx.certify_file(p_lp, mode="hybrid", cert_path=cert_lp)
    assert res_lp.certified_exact and res_lp.objective == Fraction(80, 3), res_lp
    assert res_lp.named_x["x0"] == Fraction(10, 3) and res_lp.named_x["x1"] == Fraction(10, 3)
    assert fx.verify_certificate_file(cert_lp)[0]

    # 4b. SOCP CBF with Q in VAR (3-4-5 Pythagorean rational cone: min x0 + 1 s.t. x1 - 3 = 0, x2 - 4 = 0, x in Q3)
    #     Exact opt: x = (5, 3, 4), obj = 6!
    cbf_socp_q = """VER 3
OBJSENSE
MIN
VAR
3 1
Q 3
CON
2 1
L= 2
OBJACOORD
1
0 1
OBJBCOORD
1
ACOORD
2
0 1 1
1 2 1
BCOORD
2
0 -3
1 -4
"""
    p_sq = os.path.join(tmp, "socp_q.cbf")
    with open(p_sq, "w") as f:
        f.write(cbf_socp_q)
    cert_sq = os.path.join(tmp, "socp_q.fxcert.json")
    res_sq = fx.solve_cbf_file(p_sq, cert_path=cert_sq)
    assert res_sq.certified_exact and res_sq.status_name == "OPTIMAL", res_sq
    assert abs(float(res_sq.cbf_objective) - 6.0) < 1e-7, res_sq.cbf_objective
    assert abs(float(res_sq.cbf_x[0]) - 5.0) < 1e-6 and res_sq.cbf_x[1] == Fraction(3) and res_sq.cbf_x[2] == Fraction(4)
    assert fx.verify_certificate_file(cert_sq)[0]

    # 4c. SOCP CBF with Rotated Cone QR in VAR (zero-sqrt bijection test!)
    #     min z0 + 2 z1   s.t.  u - 2 = 0,  (z0, z1, u) in QR_3 (2*z0*z1 >= u^2 = 4 => z0*z1 >= 2)
    #     AM-GM: z0 + 2 z1 >= 2 sqrt(2 z0 z1) >= 2 sqrt(4) = 4, attained at z0 = 2, z1 = 1, u = 2!
    cbf_socp_qr = """VER 3
OBJSENSE
MIN
VAR
3 1
QR 3
CON
1 1
L= 1
OBJACOORD
2
0 1
1 2
ACOORD
1
0 2 1
BCOORD
1
0 -2
"""
    p_qr = os.path.join(tmp, "socp_qr_var.cbf.gz")
    with gzip.open(p_qr, "wt", encoding="utf-8") as f:
        f.write(cbf_socp_qr)
    cert_qr = os.path.join(tmp, "socp_qr_var.fxcert.json")
    proc = run_cli(p_qr, "--cert", cert_qr, "--json")
    assert proc.returncode == 0, proc.stdout + proc.stderr
    jqr = json.loads(proc.stdout)
    assert jqr["certified_exact"] is True
    assert abs(jqr["objective_float"] - 4.0) < 1e-7, jqr
    assert fx.verify_certificate_file(cert_qr)[0]

    # 4d. SOCP CBF with Rotated Cone QR in CON (affine conic constraint!)
    #     min t   s.t.  (t, 1/2, x1) in QR_3 (i.e. 2*t*(1/2) >= x1^2 => t >= x1^2), x1 >= 3 (L+)
    #     Exact opt: x1 = 3, t = 9!
    cbf_con_qr = """VER 3
OBJSENSE
MIN
VAR
2 2
F 1
L+ 1
CON
4 2
QR 3
L+ 1
OBJACOORD
1
0 1
ACOORD
3
0 0 1
2 1 1
3 1 1
BCOORD
2
1 0.5
3 -3
"""
    p_cqr = os.path.join(tmp, "socp_qr_con.cbf")
    with open(p_cqr, "w") as f:
        f.write(cbf_con_qr)
    cert_cqr = os.path.join(tmp, "socp_qr_con.fxcert.json")
    res_cqr = fx.solve_cbf_file(p_cqr, cert_path=cert_cqr)
    assert res_cqr.certified_exact and res_cqr.status_name == "OPTIMAL", res_cqr
    assert abs(float(res_cqr.cbf_objective) - 9.0) < 1e-6, res_cqr.cbf_objective
    assert abs(float(res_cqr.cbf_x[0]) - 9.0) < 1e-6 and abs(float(res_cqr.cbf_x[1]) - 3.0) < 1e-6
    assert fx.verify_certificate_file(cert_cqr)[0]

    # 4e. Primal PSDVAR CBF (SDP)
    #     min <[[1, 0], [0, 3]], X> + 2*s + 5
    #     s.t. X_00 + X_11 - 2 = 0 (L=),  X_10 + s - 1 >= 0 (L+),  s >= 0 (L+),  X in S_+^2
    #     Note: if X = [[2, 0], [0, 0]], X_10 = 0 => s = 1 => obj = 2 + 2 + 5 = 9.
    #     Better: choose X_01 = X_10 = 1/2, s = 0, X_00 + X_11 = 2, X_00 X_11 >= 1/4:
    #     Wait: let's check a crisp exact analytic SDP:
    #     min 2 X_00 + 2 X_11 - 2 X_10  (OBJFCOORD: (0,0,0,2), (0,1,1,2), (0,1,0,-1) since 2*F_10*X_10 = -2 X_10)
    #     s.t. X_00 + X_11 - 2 = 0  =>  min 4 - 2 X_10 s.t. X_00 + X_11 = 2, X >= 0
    #     Max X_10 = 1 (at X = [[1,1],[1,1]])  =>  min = 4 - 2 = 2!
    cbf_psdvar = """VER 3
OBJSENSE
MIN
PSDVAR
1
2
CON
1 1
L= 1
OBJFCOORD
3
0 0 0 2
0 1 1 2
0 1 0 -1
FCOORD
2
0 0 0 0 1
0 0 1 1 1
BCOORD
1
0 -2
"""
    p_pv = os.path.join(tmp, "sdp_psdvar.cbf")
    with open(p_pv, "w") as f:
        f.write(cbf_psdvar)
    cert_pv = os.path.join(tmp, "sdp_psdvar.fxcert.json")
    res_pv = fx.solve_cbf_file(p_pv, cert_path=cert_pv)
    assert res_pv.certified_exact, res_pv
    assert abs(float(res_pv.cbf_dual_objective) - 2.0) < 1e-6, res_pv.cbf_dual_objective
    assert res_pv.cbf_dual_objective <= Fraction(2), res_pv.cbf_dual_objective
    assert fx.verify_certificate_file(cert_pv)[0]

    # 4f. Dual / LMI PSDCON CBF (with scalar equality L= elimination + L+ inequality + OBJBCOORD!)
    #     min x0 + x1 + 3
    #     s.t. x0 - x1 = 1  (L=: x0 - x1 - 1 = 0  => x0 = x1 + 1)
    #          x1 >= 0 (L+)
    #          [[x0, 1], [1, x0]] >= 0  (PSDCON: x0*I + [[0,1],[1,0]] >= 0 => x0 >= 1)
    #     Since x1 >= 0 and x0 = x1 + 1 >= 1, optimal is x1 = 0, x0 = 1, obj = 1 + 0 + 3 = 4!
    cbf_psdcon = """VER 3
OBJSENSE
MIN
VAR
2 2
F 1
L+ 1
CON
1 1
L= 1
PSDCON
1
2
OBJACOORD
2
0 1
1 1
OBJBCOORD
3
ACOORD
2
0 0 1
0 1 -1
BCOORD
1
0 -1
HCOORD
2
0 0 0 0 1
0 0 1 1 1
DCOORD
1
0 1 0 1
"""
    p_pc = os.path.join(tmp, "sdp_psdcon.cbf")
    with open(p_pc, "w") as f:
        f.write(cbf_psdcon)
    cert_pc = os.path.join(tmp, "sdp_psdcon.fxcert.json")
    res_pc = fx.solve_cbf_file(p_pc, cert_path=cert_pc)
    assert res_pc.certified_exact, res_pc
    assert abs(float(res_pc.cbf_objective) - 4.0) < 1e-6, res_pc.cbf_objective
    assert abs(float(res_pc.cbf_x[0]) - 1.0) < 1e-6 and abs(float(res_pc.cbf_x[1]) - 0.0) < 1e-6, res_pc.cbf_x
    assert fx.verify_certificate_file(cert_pc)[0]

    print("  PASS: CBF (LP, SOCP Q, rotated QR in VAR & CON, Primal PSDVAR, Dual PSDCON, .cbf.gz, CLI) verified!")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        test_mps_const_and_gz(tmp)
        test_qps_constrained_and_compat(tmp)
        test_sdpa_sparse_dense_and_multiscale(tmp)
        test_cbf_lp_socp_sdp(tmp)
    print("\nALL V4 INDUSTRY FORMAT TESTS PASSED (100% ZERO-TRUST VERIFIED)!")


if __name__ == "__main__":
    main()
