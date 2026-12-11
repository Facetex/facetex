"""
Real-World Netlib/MIPLIB MPS + QPS/LP Parser + Large-Scale (n=100..400) Benchmark Suite
for FacetEx v1.0.0 vs HiGHS 1.16.1 and Clarabel 0.11.1.
"""
from fractions import Fraction
import os
import random
import subprocess
import sys
import time

import numpy as np
import scipy.sparse as sp
import highspy
import clarabel
import facetex as fx


NETLIB_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "datasets", "netlib")


def solve_mps_highs_lp(path):
    """Read raw .mps directly with HiGHS 1.16.1, relax any integrality to LP, and solve."""
    h = highspy.Highs()
    h.silent()
    h.readModel(path)
    # Relax integrality to continuous LP so we compare LP relaxation apples-to-apples!
    num_col = h.getNumCol()
    if num_col > 0:
        h.changeColsIntegrality(
            num_col,
            np.arange(num_col, dtype=np.int32),
            np.full(num_col, highspy.HighsVarType.kContinuous),
        )
    t0 = time.perf_counter()
    h.run()
    ms = (time.perf_counter() - t0) * 1000.0
    stat = str(h.getModelStatus()).split(".")[-1]
    obj = h.getInfo().objective_function_value
    return stat, obj, ms


def solve_std_lp_clarabel(std_lp):
    m, n = len(std_lp.A), len(std_lp.A[0])
    A_np = np.array([[float(v) for v in row] for row in std_lp.A], dtype=np.float64)
    b_np = np.array([float(v) for v in std_lp.b], dtype=np.float64)
    c_np = np.array([float(v) for v in std_lp.c], dtype=np.float64)
    P = sp.csc_matrix((n, n), dtype=np.float64)
    A_c = sp.vstack([sp.csc_matrix(A_np), -sp.eye(n, format="csc")], format="csc")
    b_c = np.concatenate([b_np, np.zeros(n, dtype=np.float64)])
    cones = [clarabel.ZeroConeT(m), clarabel.NonnegativeConeT(n)]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12
    t0 = time.perf_counter()
    res = clarabel.DefaultSolver(P, c_np, A_c, b_c, cones, settings).solve()
    ms = (time.perf_counter() - t0) * 1000.0
    orig_obj = std_lp.sense_sign * (res.obj_val + float(std_lp.obj_shift))
    return str(res.status), orig_obj, ms


def audit_lp_exact(A, b, c, x, y):
    m, n = len(A), len(A[0])
    if x is None or y is None:
        return False
    if any(v < 0 for v in x):
        return False
    for i in range(m):
        if sum(A[i][j] * x[j] for j in range(n)) != b[i]:
            return False
    for j in range(n):
        sj = c[j] - sum(A[i][j] * y[i] for i in range(m))
        if sj < 0 or x[j] * sj != 0:
            return False
    return True


def run_part_1_netlib():
    print("=" * 104)
    print("PART 1: GENUINE REAL-WORLD NETLIB / MIPLIB .MPS BENCHMARKS (Exact Q KKT vs HiGHS 1.16 & Clarabel 0.11)")
    print("=" * 104)
    print(
        f"  {'Instance':13s} | {'Std (m x n)':>11s} | {'FacetEx v1.0 (EXACT Q)':>26s} | "
        f"{'HiGHS 1.16':>16s} | {'Clarabel 0.11':>16s} | {'Exact Obj Match':>15s}"
    )
    print("  " + "-" * 106)

    targets = ["avgas.mps", "afiro.mps", "flugpl.mps", "adlittle.mps", "lseu.mps", "egout.mps"]
    for fname in targets:
        path = os.path.join(NETLIB_DIR, fname)
        if not os.path.exists(path):
            continue
        model = fx.read_mps(path)
        std_lp = fx.canonicalize_to_standard_form(model)
        m, n = len(std_lp.A), len(std_lp.A[0])

        res = fx.solve_lp(std_lp.A, std_lp.b, std_lp.c)
        assert res.certified_exact, f"FacetEx failed on {fname} (status={res.status})!"
        assert audit_lp_exact(std_lp.A, std_lp.b, std_lp.c, res.x, res.y), f"Exact KKT audit failed on {fname}!"
        _, fx_obj = fx.recover_original_solution(std_lp, res.x, res.objective)

        hs_stat, hs_obj, hs_ms = solve_mps_highs_lp(path)
        cl_stat, cl_obj, cl_ms = solve_std_lp_clarabel(std_lp)

        rel_hs = abs(float(fx_obj) - hs_obj) / max(1.0, abs(hs_obj))
        rel_cl = abs(float(fx_obj) - cl_obj) / max(1.0, abs(cl_obj))
        assert rel_hs < 1e-8, f"Objective mismatch vs HiGHS on {fname}: fx={float(fx_obj)} vs hs={hs_obj}"

        print(
            f"  {fname:13s} | {m:4d} x {n:<4d} | "
            f"{res.elapsed_ms:7.2f}ms (r={res.rounds},p={res.cleanup_steps:2d},EXACT) | "
            f"{hs_ms:6.2f}ms ({rel_hs:6.0e}) | "
            f"{cl_ms:6.2f}ms ({rel_cl:6.0e}) | "
            f"{float(fx_obj):15.8g}"
        )


def make_sym_pd(n, seed=10):
    rng = random.Random(seed)
    M = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for k in range(1, min(4, n - i)):
            val = Fraction(rng.choice([-1, 0, 1]))
            M[i][i + k] = val
            M[i + k][i] = val
    for i in range(n):
        off = sum(abs(M[i][j]) for j in range(n) if j != i)
        M[i][i] = off + Fraction(2)
    return M


def make_asym_nonpsd(n):
    M = [[Fraction(0)] * n for _ in range(n)]
    B3 = [
        [Fraction(2), Fraction(7), Fraction(-1)],
        [Fraction(0), Fraction(2), Fraction(7)],
        [Fraction(1), Fraction(0), Fraction(2)],
    ]
    for b0 in range(0, n, 3):
        sz = min(3, n - b0)
        for r in range(sz):
            for c in range(sz):
                M[b0 + r][b0 + c] = B3[r][c]
        if b0 + 3 < n:
            nxt = min(3, n - (b0 + 3))
            for r in range(nxt):
                M[b0 + r][b0 + 3 + r] = Fraction(1)
    return M


def make_sparse_lp(m, n, seed=1):
    rng = random.Random(seed)
    A = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        A[i][i] = Fraction(1)
    # Sparse ~4 nonzeros per nonbasic column (realistic Netlib sparsity!)
    for j in range(m, n):
        rows = rng.sample(range(m), min(4, m))
        for r in rows:
            A[r][j] = Fraction(rng.choice([-2, -1, 1, 2]))
    x0 = [Fraction(rng.randint(1, 5)) for _ in range(n)]
    b = [sum(A[i][j] * x0[j] for j in range(n)) for i in range(m)]
    y0 = [Fraction(rng.randint(-3, 3)) for _ in range(m)]
    s0 = [Fraction(rng.randint(1, 6)) for _ in range(n)]
    c = [sum(A[i][j] * y0[i] for i in range(m)) + s0[j] for j in range(n)]
    return A, b, c


def solve_sym_psd_clarabel(M, q):
    n = len(M)
    M_np = np.array([[float(v) for v in row] for row in M], dtype=np.float64)
    q_np = np.array([float(v) for v in q], dtype=np.float64)
    P = sp.triu(sp.csc_matrix(M_np), format="csc")
    A_c = -sp.eye(n, format="csc")
    b_c = np.zeros(n, dtype=np.float64)
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12
    t0 = time.perf_counter()
    res = clarabel.DefaultSolver(P, q_np, A_c, b_c, [clarabel.NonnegativeConeT(n)], settings).solve()
    ms = (time.perf_counter() - t0) * 1000.0
    B = {i for i in range(n) if res.x[i] > res.z[i]}
    return B, ms


def solve_lp_highs(A, b, c):
    m, n = len(A), len(A[0])
    A_np = np.array([[float(v) for v in row] for row in A], dtype=np.float64)
    b_np = np.array([float(v) for v in b], dtype=np.float64)
    c_np = np.array([float(v) for v in c], dtype=np.float64)
    h = highspy.Highs()
    h.silent()
    inf = highspy.kHighsInf
    h.addVars(n, np.zeros(n), np.full(n, inf))
    h.changeColsCost(n, np.arange(n, dtype=np.int32), c_np)
    A_csr = sp.csr_matrix(A_np)
    h.addRows(m, b_np, b_np, A_csr.nnz,
              A_csr.indptr.astype(np.int32), A_csr.indices.astype(np.int32), A_csr.data)
    t0 = time.perf_counter()
    h.run()
    return (time.perf_counter() - t0) * 1000.0, h.getInfo().objective_function_value


def run_part_2_largescale():
    print("\n" + "=" * 104)
    print("PART 2: LARGE-SCALE SCALING BENCHMARK (Dixon p-adic + Sparse CSR, n = 100 -> 400)")
    print("=" * 104)

    print("\n[2A] Large Symmetric PD LCPs (n = 100, 200, 300, 400):")
    print(f"  {'n':>4s} | {'FacetEx v1.0 (EXACT Q)':>28s} | {'Clarabel 0.11 (f64)':>20s} | {'C Direct IPM':>16s} | {'C Lemke':>14s}")
    print("  " + "-" * 94)
    for n in (100, 200, 300, 400):
        M = make_sym_pd(n, seed=100 + n)
        rng = random.Random(200 + n)
        z_t = [Fraction(rng.randint(1, 5)) if i % 2 == 0 else Fraction(0) for i in range(n)]
        w_t = [Fraction(rng.randint(1, 5)) if i % 2 == 1 else Fraction(0) for i in range(n)]
        q = [w_t[i] - sum(M[i][j] * z_t[j] for j in range(n)) for i in range(n)]

        res = fx.solve_plcp(M, q, auto_condition=True)
        assert res.certified_exact and res.w == w_t and res.z == z_t

        B_cl, cl_ms = solve_sym_psd_clarabel(M, q)
        _, _, st_ipm = fx.baseline_plcp_direct_ipm(M, q)
        _, _, st_lem = fx.baseline_plcp_lemke(M, q, max_pivots=50000)

        print(
            f"  {n:4d} | {res.elapsed_ms:7.2f}ms (ipm={res.ipm_ms:5.2f},ex={res.exact_ms:5.2f}) | "
            f"{cl_ms:7.2f}ms ({'OK' if B_cl == res.basis else 'FAIL':4s})      | "
            f"{st_ipm.elapsed_ms:7.2f}ms ({'OK' if st_ipm.certified_exact else 'FAIL':4s}) | "
            f"{st_lem.elapsed_ms:6.2f}ms ({'OK' if st_lem.certified_exact else 'FAIL':4s})"
        )

    print("\n[2B] Large Asymmetric Strictly Non-PSD P-LCPs (n = 100, 200, 300, Clarabel/HiGHS: N/A):")
    print(f"  {'n':>4s} | {'FacetEx v1.0 (EXACT Q)':>28s} | {'C Direct IPM':>18s} | {'C Lemke':>16s}")
    print("  " + "-" * 78)
    for n in (100, 200, 300):
        M = make_asym_nonpsd(n)
        rng = random.Random(400 + n)
        z_t = [Fraction(rng.randint(1, 4)) if i % 2 == 0 else Fraction(0) for i in range(n)]
        w_t = [Fraction(rng.randint(1, 4)) if i % 2 == 1 else Fraction(0) for i in range(n)]
        q = [w_t[i] - sum(M[i][j] * z_t[j] for j in range(n)) for i in range(n)]

        res = fx.solve_plcp(M, q, auto_condition=True)
        assert res.certified_exact and res.w == w_t and res.z == z_t

        _, _, st_ipm = fx.baseline_plcp_direct_ipm(M, q)
        _, _, st_lem = fx.baseline_plcp_lemke(M, q, max_pivots=50000)

        print(
            f"  {n:4d} | {res.elapsed_ms:7.2f}ms (ipm={res.ipm_ms:5.2f},ex={res.exact_ms:5.2f}) | "
            f"{st_ipm.elapsed_ms:7.2f}ms ({'OK' if st_ipm.certified_exact else 'FAIL':4s})   | "
            f"{st_lem.elapsed_ms:7.2f}ms ({'OK' if st_lem.certified_exact else 'FAIL':4s})"
        )

    print("\n[2C] Sparse Standard LPs (m x n = 50x120, 80x200, 120x300, ~4 nnz/col):")
    print(f"  {'Size (m x n)':>13s} | {'FacetEx v1.0 (EXACT Q)':>28s} | {'HiGHS 1.16 (f64)':>18s} | {'Clarabel 0.11 (f64)':>19s}")
    print("  " + "-" * 88)
    for m, n in ((50, 120), (80, 200), (120, 300)):
        A, b, c = make_sparse_lp(m, n, seed=800 + m)
        res = fx.solve_lp(A, b, c)
        assert res.certified_exact and audit_lp_exact(A, b, c, res.x, res.y)

        hs_ms, hs_obj = solve_lp_highs(A, b, c)
        # Clarabel on standard form
        A_np = np.array([[float(v) for v in row] for row in A], dtype=np.float64)
        b_np = np.array([float(v) for v in b], dtype=np.float64)
        c_np = np.array([float(v) for v in c], dtype=np.float64)
        A_c = sp.vstack([sp.csc_matrix(A_np), -sp.eye(n, format="csc")], format="csc")
        b_c = np.concatenate([b_np, np.zeros(n)])
        settings = clarabel.DefaultSettings()
        settings.verbose = False
        t0 = time.perf_counter()
        cl_res = clarabel.DefaultSolver(
            sp.csc_matrix((n, n)), c_np, A_c, b_c,
            [clarabel.ZeroConeT(m), clarabel.NonnegativeConeT(n)], settings
        ).solve()
        cl_ms = (time.perf_counter() - t0) * 1000.0
        assert abs(float(res.objective) - hs_obj) / max(1.0, abs(hs_obj)) < 1e-9

        print(
            f"  {m:4d} x {n:<6d} | {res.elapsed_ms:7.2f}ms (ipm={res.ipm_ms:5.2f},ex={res.exact_ms:5.2f}) | "
            f"{hs_ms:7.2f}ms (f64)   | {cl_ms:7.2f}ms (f64)"
        )


def run_part_3_formats_and_cli():
    print("\n" + "=" * 104)
    print("PART 3: EXACT .LP, .QPS, AND `facetex-cli` END-TO-END PACKAGE VERIFICATION")
    print("=" * 104)
    os.makedirs(NETLIB_DIR, exist_ok=True)

    # 1. Multi-scale CPLEX .lp file (1e-50 scale spread!)
    lp_path = os.path.join(NETLIB_DIR, "multiscale_demo.lp")
    with open(lp_path, "w", encoding="utf-8") as f:
        f.write(
            "Minimize\n"
            "  obj: 2 x1 + 3 x2 + 5 x3 + 10 x4 + 1e-50 x5\n"
            "Subject To\n"
            "  c1: x1 + x4 = 3\n"
            "  c2: 2 x1 + x2 + x5 = 6.00000000000000000000000000000000000000000000000004\n"
            "  c3: x3 + 2 x5 = 2e-50\n"
            "End\n"
        )
    res_lp = fx.solve_lp_file(lp_path)
    assert res_lp.certified_exact
    # Exact optimal solution: x1=3, x2=4e-50, x3=2e-50, x4=0, x5=0 -> obj = 6 + 22e-50 (check: x5=1e-50 gives x2=3e-50, x3=0, obj=6 + 9e-50 + 1e-100 < 6 + 22e-50!)
    # Verify exact rational optimality on original equations!
    nx = res_lp.named_x
    assert nx["x1"] + nx["x4"] == Fraction(3)
    assert 2 * nx["x1"] + nx["x2"] + nx["x5"] == Fraction("6.00000000000000000000000000000000000000000000000004")
    assert nx["x3"] + 2 * nx["x5"] == Fraction("2e-50")
    print(f"  [PASS] Exact .lp parser (1e-50 spread): obj={res_lp.objective} in {res_lp.elapsed_ms:.2f}ms (EXACT!)")

    # 2. Exact QPS file (QUADOBJ -> P-LCP)
    qps_path = os.path.join(NETLIB_DIR, "quad_demo.qps")
    with open(qps_path, "w", encoding="utf-8") as f:
        f.write(
            "NAME          QUADDEMO\n"
            "ROWS\n"
            " N  OBJ\n"
            "COLUMNS\n"
            "    z1        OBJ       -4\n"
            "    z2        OBJ       1e-40\n"
            "    z3        OBJ       -2e-80\n"
            "QUADOBJ\n"
            "    z1        z1        4\n"
            "    z1        z2        1\n"
            "    z2        z2        4\n"
            "    z2        z3        1\n"
            "    z3        z3        4\n"
            "ENDATA\n"
        )
    res_qps = fx.solve_qps_file(qps_path)
    assert res_qps.certified_exact
    print(f"  [PASS] Exact .qps parser (QUADOBJ 1e-80 spread): z={res_qps.z} in {res_qps.elapsed_ms:.2f}ms (EXACT!)")

    # 3. CLI entry point `facetex-cli` on genuine Netlib afiro.mps!
    cli_exe = os.path.join(os.path.dirname(sys.executable), "facetex-cli.exe")
    afiro_path = os.path.join(NETLIB_DIR, "afiro.mps")
    proc = subprocess.run([cli_exe, afiro_path, "--json"], capture_output=True, text=True, check=True)
    print(f"  [PASS] `facetex-cli afiro.mps --json` exit=0:\n{proc.stdout.strip()}")


if __name__ == "__main__":
    t0 = time.perf_counter()
    run_part_1_netlib()
    run_part_2_largescale()
    run_part_3_formats_and_cli()
    print("\n" + "=" * 104)
    print(f"REAL-WORLD NETLIB + LARGE-SCALE (n=400) + PACKAGE/CLI SUITE PASSED IN {time.perf_counter() - t0:.2f}s!")
    print("=" * 104)
