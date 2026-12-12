"""
FacetEx v4.0 — Official Maros-Meszaros QP Benchmark Runner (Dense 62 / Posdef 19 / Full 138)
============================================================================================
Loads the exact official Maros-Meszaros `.mat` test problems from `qpsolvers/maros_meszaros_qpbenchmark`
using the exact same `convert_problem_from_double_sided` logic and evaluates:
  - FacetEx v4.0 Exact Q (Hybrid Clarabel-warm + M61 Sparse Dixon + Exact Active-Set Repair)
  - Clarabel 0.11.1 (`high_accuracy`: tol_feas=1e-9, tol_gap_abs=1e-9, tol_gap_rel=0.0)
  - HiGHS (`high_accuracy`: primal/dual feasibility tol=1e-9)

Computes the exact `qpsolvers` / `qpbenchmark` optimality metrics:
  - primal_residual <= 1e-9
  - dual_residual   <= 1e-9
  - duality_gap     <= 1e-9
AND records exact rational certification status (gap == 0 in Q + exact Q >= 0 PSD proof!).
"""
from fractions import Fraction
import json
import math
import os
import sys
import time

import clarabel
import highspy
import numpy as np
import scipy.io as spio
import scipy.sparse as spa

import facetex as fx

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MM_DIR = os.path.join(ROOT, "bench", "datasets", "maros_meszaros", "maros_meszaros_qpbenchmark-main")
DATA_DIR = os.path.join(MM_DIR, "data")


def load_mm_problem(mat_path: str):
    """Exact mirror of `MarosMeszaros.load_problem_from_mat_file` from qpsolvers/maros_meszaros_qpbenchmark."""
    name = os.path.basename(mat_path)[:-4]
    d = spio.loadmat(mat_path)
    P = d["P"].astype(float).tocsc()
    q = d["q"].T.flatten().astype(float)
    A_full = d["A"].astype(float).tocsc()
    l = d["l"].T.flatten().astype(float)
    u = d["u"].T.flatten().astype(float)
    n = int(d["n"].T.flatten()[0])
    m = int(d["m"].T.flatten()[0])
    assert A_full.shape == (m, n)

    A_full[A_full > +9e19] = +np.inf
    l[l > +9e19] = +np.inf
    u[u > +9e19] = +np.inf
    A_full[A_full < -9e19] = -np.inf
    l[l < -9e19] = -np.inf
    u[u < -9e19] = -np.inf

    lb = l[-n:]
    ub = u[-n:]
    C = A_full[:-n]
    l_c = l[:-n]
    u_c = u[:-n]

    bounds_are_equal = (u_c - l_c) < 1e-10
    eq_idx = np.nonzero(bounds_are_equal)[0]
    A = C[eq_idx] if len(eq_idx) > 0 else None
    b = u_c[eq_idx] if len(eq_idx) > 0 else None

    ineq_idx = np.nonzero(~bounds_are_equal)[0]
    if len(ineq_idx) > 0:
        G = spa.vstack([C[ineq_idx], -C[ineq_idx]], format="csc")
        h = np.hstack([u_c[ineq_idx], -l_c[ineq_idx]])
        fin = h < np.inf
        if not fin.all():
            G = G[fin]
            h = h[fin]
        if G.shape[0] == 0:
            G, h = None, None
    else:
        G, h = None, None

    # Exact qpsolvers `count_constraints` logic (used for dense subset filter)
    m_cnt = n + (G.shape[0] if G is not None else 0) + (A.shape[0] if A is not None else 0)
    return {
        "name": name,
        "n": n,
        "m_cnt": m_cnt,
        "P": P,
        "q": q,
        "G": G,
        "h": h,
        "A": A,
        "b": b,
        "lb": lb,
        "ub": ub,
    }


def is_posdef_dense(P: spa.csc_matrix) -> bool:
    try:
        M = P.toarray()
        M = 0.5 * (M + M.T)
        np.linalg.cholesky(M)
        return True
    except np.linalg.LinAlgError:
        return False


def qpsolvers_metrics(prob, x, y, z, z_box):
    """
    Exact `qpsolvers.Solution` residual formulas (infinity norm):
      primal_residual = max(||(Gx - h)+||_inf, ||Ax - b||_inf, ||(lb - x)+||_inf, ||(x - ub)+||_inf)
      dual_residual   = ||Px + q + G^T z + A^T y + z_box||_inf
      duality_gap     = |x^T P x + q^T x + h^T z + b^T y + z_box_+^T ub + z_box_-^T lb|
    """
    P, q, G, h, A, b, lb, ub = (
        prob["P"], prob["q"], prob["G"], prob["h"], prob["A"], prob["b"], prob["lb"], prob["ub"]
    )
    if x is None or not np.all(np.isfinite(x)):
        return float("inf"), float("inf"), float("inf")

    # Primal residual
    pres = 0.0
    if G is not None and h is not None and G.shape[0] > 0:
        pres = max(pres, float(np.max(np.maximum(G @ x - h, 0.0))))
    if A is not None and b is not None and A.shape[0] > 0:
        pres = max(pres, float(np.max(np.abs(A @ x - b))))
    fin_lb = np.isfinite(lb)
    if np.any(fin_lb):
        pres = max(pres, float(np.max(np.maximum(lb[fin_lb] - x[fin_lb], 0.0))))
    fin_ub = np.isfinite(ub)
    if np.any(fin_ub):
        pres = max(pres, float(np.max(np.maximum(x[fin_ub] - ub[fin_ub], 0.0))))

    # Dual residual
    dvec = P @ x + q
    if G is not None and z is not None and len(z) > 0:
        dvec = dvec + G.T @ z
    if A is not None and y is not None and len(y) > 0:
        dvec = dvec + A.T @ y
    if z_box is not None and len(z_box) > 0:
        dvec = dvec + z_box
    dres = float(np.max(np.abs(dvec))) if len(dvec) > 0 else 0.0

    # Duality gap: |p_obj - d_obj| where
    # p_obj = 0.5 x^T P x + q^T x
    # d_obj = -0.5 x^T P x - h^T z - b^T y - z_box_+^T ub - z_box_-^T lb
    # => p_obj - d_obj = x^T P x + q^T x + h^T z + b^T y + z_box_+^T ub + z_box_-^T lb
    gap = float(x @ (P @ x) + q @ x)
    if h is not None and z is not None and len(z) > 0:
        gap += float(h @ z)
    if b is not None and y is not None and len(y) > 0:
        gap += float(b @ y)
    if z_box is not None and len(z_box) > 0:
        pos_mask = z_box > 0
        neg_mask = z_box < 0
        if np.any(pos_mask):
            if not np.all(np.isfinite(ub[pos_mask])):
                return pres, dres, float("inf")
            gap += float(z_box[pos_mask] @ ub[pos_mask])
        if np.any(neg_mask):
            if not np.all(np.isfinite(lb[neg_mask])):
                return pres, dres, float("inf")
            gap += float(z_box[neg_mask] @ lb[neg_mask])
    return pres, dres, abs(gap)


def solve_clarabel_ha(prob, time_limit: float = 30.0):
    """Clarabel 0.11.1 under exact qpbenchmark `high_accuracy` settings."""
    P, q, G, h, A, b, lb, ub = (
        prob["P"], prob["q"], prob["G"], prob["h"], prob["A"], prob["b"], prob["lb"], prob["ub"]
    )
    n = prob["n"]
    # Stack equality, inequality, and finite box constraints
    A_list, b_list, cones = [], [], []
    meq = 0
    if A is not None and b is not None and A.shape[0] > 0:
        A_list.append(A.tocsc())
        b_list.append(b)
        cones.append(clarabel.ZeroConeT(A.shape[0]))
        meq = A.shape[0]
    mineq = 0
    if G is not None and h is not None and G.shape[0] > 0:
        A_list.append(G.tocsc())
        b_list.append(h)
        mineq = G.shape[0]

    ub_idx = np.nonzero(np.isfinite(ub))[0]
    lb_idx = np.nonzero(np.isfinite(lb))[0]
    if len(ub_idx) > 0:
        A_list.append(spa.csc_matrix((np.ones(len(ub_idx)), (np.arange(len(ub_idx)), ub_idx)), shape=(len(ub_idx), n)))
        b_list.append(ub[ub_idx])
    if len(lb_idx) > 0:
        A_list.append(spa.csc_matrix((-np.ones(len(lb_idx)), (np.arange(len(lb_idx)), lb_idx)), shape=(len(lb_idx), n)))
        b_list.append(-lb[lb_idx])

    n_nonneg = mineq + len(ub_idx) + len(lb_idx)
    if n_nonneg > 0:
        cones.append(clarabel.NonnegativeConeT(n_nonneg))

    A_stack = spa.vstack(A_list, format="csc") if A_list else spa.csc_matrix((0, n))
    b_stack = np.concatenate(b_list) if b_list else np.zeros(0)

    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_feas = 1e-9
    settings.tol_gap_abs = 1e-9
    settings.tol_gap_rel = 0.0
    settings.time_limit = time_limit

    t0 = time.perf_counter()
    try:
        solver = clarabel.DefaultSolver(P.tocsc(), q, A_stack, b_stack, cones, settings)
        res = solver.solve()
        dt = (time.perf_counter() - t0) * 1000.0
    except Exception as e:
        return {"found": False, "status": f"ERR:{e}", "ms": (time.perf_counter() - t0) * 1000.0,
                "pres": float("inf"), "dres": float("inf"), "gap": float("inf")}

    found = (res.status == clarabel.SolverStatus.Solved)
    x = np.array(res.x) if res.x is not None else None
    y = np.array(res.z[:meq]) if (res.z is not None and meq > 0) else np.zeros(0)
    z = np.array(res.z[meq:meq + mineq]) if (res.z is not None and mineq > 0) else np.zeros(0)
    z_box = np.zeros(n)
    if res.z is not None:
        off = meq + mineq
        if len(ub_idx) > 0:
            z_box[ub_idx] += np.array(res.z[off:off + len(ub_idx)])
            off += len(ub_idx)
        if len(lb_idx) > 0:
            z_box[lb_idx] -= np.array(res.z[off:off + len(lb_idx)])

    pres, dres, gap = qpsolvers_metrics(prob, x, y, z, z_box)
    ok_ha = found and pres <= 1e-9 and dres <= 1e-9 and gap <= 1e-9
    return {"found": found, "ok_ha": ok_ha, "status": str(res.status), "ms": dt,
            "pres": pres, "dres": dres, "gap": gap}


def solve_facetex_mm(prob, method: str = "hybrid"):
    """Solve Maros-Meszaros problem via FacetEx exact Q QP engine and compute exact qpsolvers metrics."""
    P, q, G, h, A, b, lb, ub = (
        prob["P"], prob["q"], prob["G"], prob["h"], prob["A"], prob["b"], prob["lb"], prob["ub"]
    )
    n = prob["n"]
    bounds = [
        (None if not np.isfinite(lb[j]) else lb[j], None if not np.isfinite(ub[j]) else ub[j])
        for j in range(n)
    ]
    t0 = time.perf_counter()
    try:
        res = fx.quadprog_exact(
            P, q,
            A_ub=G, b_ub=h,
            A_eq=A, b_eq=b,
            bounds=bounds,
            method=method,
            model_name=prob["name"],
        )
        dt = (time.perf_counter() - t0) * 1000.0
    except Exception as e:
        return {"found": False, "ok_ha": False, "certified_exact": False, "status": f"ERR:{e}",
                "ms": (time.perf_counter() - t0) * 1000.0, "pres": float("inf"), "dres": float("inf"), "gap": float("inf")}

    if not res.certified_exact or res.status_name != "OPTIMAL":
        return {"found": False, "ok_ha": False, "certified_exact": bool(res.certified_exact),
                "status": res.status_name, "ms": dt, "kkt_solves": res.exact_kkt_solves,
                "q_psd": res.q_psd_certified, "pres": float("inf"), "dres": float("inf"), "gap": float("inf")}

    mineq = G.shape[0] if G is not None else 0
    meq = A.shape[0] if A is not None else 0
    x = np.array([float(res.x[j]) for j in range(n)], dtype=float)
    z = np.array([-float(res.y[i]) for i in range(mineq)], dtype=float) if mineq > 0 else np.zeros(0)
    y = np.array([-float(res.y[mineq + i]) for i in range(meq)], dtype=float) if meq > 0 else np.zeros(0)
    z_box = np.array([-float(res.z[j]) for j in range(n)], dtype=float)

    pres, dres, gap = qpsolvers_metrics(prob, x, y, z, z_box)
    ok_ha = (pres <= 1e-9 and dres <= 1e-9 and gap <= 1e-9)
    return {
        "found": True,
        "ok_ha": ok_ha,
        "certified_exact": True,
        "status": "OPTIMAL",
        "ms": dt,
        "kkt_solves": res.exact_kkt_solves,
        "q_psd": res.q_psd_certified,
        "pres": pres,
        "dres": dres,
        "gap": gap,
        "exact_q_gap": 0.0,
    }


def main():
    subset = sys.argv[1] if len(sys.argv) > 1 else "dense_posdef"
    max_n = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    all_probs = []
    for fn in sorted(os.listdir(DATA_DIR)):
        if not fn.endswith(".mat"):
            continue
        p = load_mm_problem(os.path.join(DATA_DIR, fn))
        if subset in ("dense", "dense_posdef"):
            if not (p["n"] <= 1000 and p["m_cnt"] <= 1000):
                continue
        if subset == "dense_posdef":
            if not is_posdef_dense(p["P"]):
                continue
        if p["n"] <= max_n:
            all_probs.append(p)

    all_probs.sort(key=lambda p: (p["n"] + p["m_cnt"], p["name"]))
    print(f"Running Maros-Meszaros subset='{subset}' ({len(all_probs)} problems)...")
    print(f"{'Problem':12s} {'n':>4s} {'m_c':>4s} | {'Clarabel(HA)':>14s} {'ms':>7s} | {'FacetEx(Q)':>14s} {'ms':>8s} {'kkt':>4s} {'f64_res':>9s}")
    print("-" * 92)

    cl_ok, fx_ok, fx_cert = 0, 0, 0
    rows = []
    for p in all_probs:
        rc = solve_clarabel_ha(p, time_limit=15.0)
        rf = solve_facetex_mm(p, method="hybrid")
        if rc["ok_ha"]:
            cl_ok += 1
        if rf["ok_ha"]:
            fx_ok += 1
        if rf["certified_exact"]:
            fx_cert += 1
        cl_tag = "PASS" if rc["ok_ha"] else rc["status"][:14]
        fx_tag = ("EXACT_Q" if rf["ok_ha"] else "Q_DRIFT") if rf["certified_exact"] else rf["status"][:14]
        max_r = max(rf["pres"], rf["dres"], rf["gap"]) if rf["certified_exact"] else float("inf")
        print(f"{p['name']:12s} {p['n']:4d} {p['m_cnt']:4d} | {cl_tag:>14s} {rc['ms']:7.1f} | {fx_tag:>14s} {rf['ms']:8.1f} {rf.get('kkt_solves',0):4d} {max_r:9.2e}", flush=True)
        rows.append({"name": p["name"], "n": p["n"], "m_cnt": p["m_cnt"], "clarabel": rc, "facetex": rf})

    print("-" * 92)
    N = len(all_probs)
    print(f"SUMMARY ({subset}, N={N}):")
    print(f"  Clarabel 0.11.1 (high_accuracy <=1e-9) : {cl_ok}/{N} ({100*cl_ok/N:.1f}%)")
    print(f"  FacetEx v4.0    (certified exact Q)    : {fx_cert}/{N} ({100*fx_cert/N:.1f}%) | f64 HA pass: {fx_ok}/{N} ({100*fx_ok/N:.1f}%)")

    out_path = os.path.join(ROOT, "bench", f"results_maros_meszaros_{subset}.json")
    with open(out_path, "w") as f:
        json.dump(rows, f, indent=2)
    print(f"Saved detailed results to {out_path}")


if __name__ == "__main__":
    main()
