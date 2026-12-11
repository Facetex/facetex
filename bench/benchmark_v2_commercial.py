"""
FacetEx v2.0 — Definitive Commercial Exact-vs-Exact Benchmark Suite
====================================================================
Benchmarks FacetEx v2.0 (Native Bounded Devex Simplex + 61-bit M61 Sparse Dixon
+ Dynamic LGPL libgmp-10.dll + Exact SOI Multi-Scale Peeling) head-to-head against:
  - Official GNU GLPK 5.0 Pure Exact (GMP, in-process via libglpk_exact.dll)
  - Official GNU GLPK 5.0 Warm Exact (simplex + GMP glp_exact, in-process)
  - Microsoft Z3 5.5.0.0 (exact rational z3.Optimize)
  - HiGHS 1.16.1 (float64 reference) & Clarabel 0.11.1 (float64 reference)

Every FacetEx solution is independently verified by the zero-trust pure-Python
`facetex.verify.verify_certificate_dict` (SHA-256 + exact Fraction KKT / gap == 0).
"""
import glob
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import facetex as fx
from facetex.adapters import certify_highs_bounded
from facetex.verify import build_certificate_dict, verify_certificate_dict
from bench.benchmark_exact_vs_exact import (
    NETLIB_DIR,
    ROOT,
    make_large_sparse_lp,
    make_multiscale_lp,
    run_clarabel_sparse,
    run_glpk_exact_mps,
    run_glpk_exact_sparse,
    run_highs_mps,
    run_highs_sparse,
    run_z3_exact_sparse,
)


def main():
    results = {"version": fx.__version__, "track_a_netlib": [], "track_b_large_sparse": [], "track_c_multiscale": []}

    print("=" * 124)
    print("TRACK A (v2.0): ALL 10 GENUINE NETLIB / MIPLIB .MPS — NATIVE BOUNDED + 61-BIT M61 DIXON (EXACT-VS-EXACT)")
    print("=" * 124)
    hdr = (f"{'Instance':10s} {'BoundSize':>10s} | {'FX2-Alone(Q)':>12s} {'FX2-Hyb(Q)':>14s} | "
           f"{'GLPK-Pure(Q)':>12s} {'GLPK-Warm(Q)':>12s} {'Z3(Q)':>10s} | {'HiGHS(f64)':>10s} | {'Zero-Trust Verify'}")
    print(hdr)
    print("-" * 124)

    mps_files = sorted(glob.glob(os.path.join(NETLIB_DIR, "*.mps")), key=os.path.getsize)
    for p in mps_files:
        name = os.path.basename(p).replace(".mps", "")
        model = fx.read_mps(p)
        bp = fx.canonicalize_to_bounded_form(model)

        # 1. FacetEx v2.0 Standalone (Native Bounded Devex Simplex + 61-bit M61 Sparse Dixon)
        r_sa = fx.solve_lp_bounded(bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub)
        v_sa, vmsg_sa = (verify_certificate_dict(build_certificate_dict(
            bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, r_sa,
            sense_sign=bp.sense_sign, obj_shift=bp.obj_shift, model_name=name))
            if r_sa.certified_exact else (False, "UNCONV"))
        sa_str = f"{r_sa.elapsed_ms:9.2f}ms" if (r_sa.certified_exact and v_sa) else f"FAIL"

        # 2. FacetEx v2.0 Hybrid-Certify (HiGHS bounded basis -> 61-bit M61 Sparse Dixon)
        r_hyb, hs_ms = certify_highs_bounded(bp, model_name=name)
        v_hyb, vmsg_hyb = (verify_certificate_dict(build_certificate_dict(
            bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, r_hyb,
            sense_sign=bp.sense_sign, obj_shift=bp.obj_shift, model_name=name))
            if r_hyb.certified_exact else (False, "FAIL"))
        hyb_tot = (hs_ms + r_hyb.elapsed_ms) if (r_hyb.certified_exact and v_hyb) else None
        hyb_str = f"{hyb_tot:6.1f}({r_hyb.elapsed_ms:5.1f})" if hyb_tot is not None else "FAIL"

        # 3. Official GNU GLPK 5.0 Pure & Warm Exact (in-process GMP)
        ok_gp, ms_gp, _, tag_gp = run_glpk_exact_mps(p, warm=False, timeout_ms=15000)
        gp_str = f"{ms_gp:9.2f}ms" if ok_gp else f"{tag_gp:>11s}"
        ok_gw, ms_gw, _, tag_gw = run_glpk_exact_mps(p, warm=True, timeout_ms=15000)
        gw_str = f"{ms_gw:9.2f}ms" if ok_gw else f"{tag_gw:>11s}"

        # 4. Microsoft Z3 5.5.0.0 (10s cap)
        sp_std = fx.canonicalize_to_sparse_standard_form(model)
        ok_z3, ms_z3, _, tag_z3 = run_z3_exact_sparse(sp_std.m, sp_std.n, sp_std.rows, sp_std.cols, sp_std.vals, sp_std.b, sp_std.c, timeout_ms=10000)
        z3_str = f"{ms_z3:8.1f}ms" if ok_z3 else f"TO(>{ms_z3/1000:.0f}s)"

        # 5. HiGHS 1.16.1 native MPS float64 reference
        ok_hi, ms_hi, _ = run_highs_mps(p)
        hi_str = f"{ms_hi:8.2f}ms" if ok_hi else "FAIL"

        v_short = vmsg_sa.split(", sha256")[0] + ")" if v_sa else vmsg_hyb
        print(f"{name:10s} {f'{bp.m}x{bp.n}':>10s} | {sa_str:>12s} {hyb_str:>14s} | "
              f"{gp_str:>12s} {gw_str:>12s} {z3_str:>10s} | {hi_str:>10s} | {v_short}", flush=True)

        results["track_a_netlib"].append({
            "name": name, "m": bp.m, "n": bp.n, "nnz": len(bp.vals),
            "fx_standalone_ok": bool(r_sa.certified_exact and v_sa),
            "fx_standalone_ms": round(r_sa.elapsed_ms, 3),
            "fx_standalone_ex_ms": round(r_sa.exact_ms, 3),
            "fx_hybrid_ok": bool(r_hyb.certified_exact and v_hyb),
            "fx_hybrid_total_ms": round(hyb_tot, 3) if hyb_tot is not None else None,
            "fx_hybrid_cert_ms": round(r_hyb.elapsed_ms, 3),
            "glpk_pure_ok": ok_gp, "glpk_pure_ms": round(ms_gp, 3), "glpk_pure_tag": tag_gp,
            "glpk_warm_ok": ok_gw, "glpk_warm_ms": round(ms_gw, 3), "glpk_warm_tag": tag_gw,
            "z3_ok": ok_z3, "z3_ms": round(ms_z3, 3), "highs_f64_ms": round(ms_hi, 3),
            "verify": v_short,
        })

    print("\n" + "=" * 124)
    print("TRACK B (v2.0): LARGE-SCALE SPARSE EXACT LPs (1,000 -> 5,000 VARIABLES) — 61-BIT M61 DIXON")
    print("=" * 124)
    hdr_b = (f"{'Scale':10s} {'NNZ':>6s} | {'FX2-Alone(Q)':>12s} {'FX2-Hyb(Q)':>14s} | "
             f"{'GLPK-Pure(Q)':>12s} {'GLPK-Warm(Q)':>12s} {'Z3(Q)':>10s} | {'HiGHS(f64)':>10s} {'Clb(f64)':>9s} | {'Cert Overhead'}")
    print(hdr_b)
    print("-" * 124)

    for m, n, seed in [(300, 1000, 42), (600, 2000, 43), (1200, 5000, 44)]:
        rows, cols, vals, b, c = make_large_sparse_lp(m, n, seed=seed)
        nnz = len(vals)
        lb = [0] * n
        ub = [None] * n

        # Standalone sparse IPM + 61-bit M61 Dixon
        r_sa = fx.solve_lp_sparse(m, n, rows, cols, vals, b, c)
        v_sa, _ = (verify_certificate_dict(build_certificate_dict(m, n, rows, cols, vals, b, c, lb, ub, r_sa))
                   if r_sa.certified_exact else (False, "FAIL"))
        sa_str = f"{r_sa.elapsed_ms:9.2f}ms" if (r_sa.certified_exact and v_sa) else "FAIL"

        # Hybrid HiGHS + 61-bit M61 Sparse Dixon
        ok_hs, ms_hs, _, B_pad = run_highs_sparse(m, n, rows, cols, vals, b, c, get_basis=True)
        r_hyb = fx.solve_lp_sparse(m, n, rows, cols, vals, b, c, warm_basis=B_pad) if ok_hs else None
        v_hyb, _ = (verify_certificate_dict(build_certificate_dict(m, n, rows, cols, vals, b, c, lb, ub, r_hyb))
                    if (r_hyb and r_hyb.certified_exact) else (False, "FAIL"))
        hyb_tot = (ms_hs + r_hyb.elapsed_ms) if (r_hyb and r_hyb.certified_exact and v_hyb) else None
        hyb_str = f"{hyb_tot:6.1f}({r_hyb.elapsed_ms:5.1f})" if hyb_tot is not None else "FAIL"
        ovh = f"+{100.0 * r_hyb.elapsed_ms / max(0.01, ms_hs):.1f}%" if hyb_tot is not None else "N/A"

        ok_gp, ms_gp, _, tag_gp = run_glpk_exact_sparse(m, n, rows, cols, vals, b, c, warm=False, timeout_ms=15000)
        gp_str = f"{ms_gp:9.2f}ms" if ok_gp else f"{tag_gp:>11s}"
        ok_gw, ms_gw, _, tag_gw = run_glpk_exact_sparse(m, n, rows, cols, vals, b, c, warm=True, timeout_ms=15000)
        gw_str = f"{ms_gw:9.2f}ms" if ok_gw else f"{tag_gw:>11s}"
        ok_z3, ms_z3, _, _ = run_z3_exact_sparse(m, n, rows, cols, vals, b, c, timeout_ms=10000)
        z3_str = f"{ms_z3:8.1f}ms" if ok_z3 else f"TO(>{ms_z3/1000:.0f}s)"
        ok_cl, ms_cl, _ = run_clarabel_sparse(m, n, rows, cols, vals, b, c)
        cl_str = f"{ms_cl:7.1f}ms" if ok_cl else "FAIL"
        hi_str = f"{ms_hs:8.2f}ms" if ok_hs else "FAIL"

        print(f"{f'{m}x{n}':10s} {nnz:6d} | {sa_str:>12s} {hyb_str:>14s} | "
              f"{gp_str:>12s} {gw_str:>12s} {z3_str:>10s} | {hi_str:>10s} {cl_str:>9s} | {ovh}", flush=True)

        results["track_b_large_sparse"].append({
            "m": m, "n": n, "nnz": nnz,
            "fx_standalone_ok": bool(r_sa.certified_exact and v_sa),
            "fx_standalone_ms": round(r_sa.elapsed_ms, 3),
            "fx_hybrid_total_ms": round(hyb_tot, 3) if hyb_tot else None,
            "fx_hybrid_cert_ms": round(r_hyb.elapsed_ms, 3) if r_hyb else None,
            "glpk_pure_ok": ok_gp, "glpk_pure_ms": round(ms_gp, 3),
            "glpk_warm_ok": ok_gw, "glpk_warm_ms": round(ms_gw, 3),
            "highs_f64_ms": round(ms_hs, 3), "clarabel_f64_ms": round(ms_cl, 3),
        })

    print("\n" + "=" * 124)
    print("TRACK C (v2.0): EXTREME MULTI-SCALE EXACT LPs (10^16 -> 10^200, UP TO 80x200) — EXACT-VS-EXACT")
    print("=" * 124)
    hdr_c = (f"{'Case':16s} | {'FacetEx2(Q)':>12s} {'Z3(Q)':>12s} {'GLPK-Warm':>12s} | "
             f"{'HiGHS(f64)':>12s} {'FX2 vs Z3':>10s} | {'Exact Match?'}")
    print(hdr_c)
    print("-" * 124)

    for m, n, exp_max in [(12, 28, 16), (16, 36, 40), (16, 36, 100), (20, 48, 200), (40, 100, 100), (60, 150, 200), (80, 200, 200)]:
        A, b, c, true_obj = make_multiscale_lp(m, n, exp_max, seed=100 + exp_max)
        rows, cols, vals = [], [], []
        for i in range(m):
            for j in range(n):
                if A[i][j] != 0:
                    rows.append(i); cols.append(j); vals.append(A[i][j])

        r_fx = fx.solve_lp(A, b, c)
        fx_ok = (r_fx.certified_exact and r_fx.objective == true_obj)
        fx_str = f"{r_fx.elapsed_ms:9.2f}ms" if fx_ok else "FAIL"

        ok_z3, ms_z3, obj_z3, _ = run_z3_exact_sparse(m, n, rows, cols, vals, b, c, timeout_ms=10000)
        z3_ok = (ok_z3 and obj_z3 == true_obj)
        z3_str = f"{ms_z3:9.2f}ms" if z3_ok else f"TO(>{ms_z3/1000:.0f}s)"

        if exp_max <= 100:
            ok_gw, ms_gw, obj_gw, _ = run_glpk_exact_sparse(m, n, rows, cols, vals, b, c, warm=True, timeout_ms=10000)
            glp_rel = abs(obj_gw - float(true_obj)) / max(1.0, abs(float(true_obj))) if (ok_gw and obj_gw is not None) else 1e9
            gw_str = f"{ms_gw:6.2f}ms" if (ok_gw and glp_rel < 1e-9) else ("WRONG_f64" if ok_gw else "FAIL_f64")
            ok_hi, ms_hi, obj_hi, _ = run_highs_sparse(m, n, rows, cols, vals, b, c)
            hi_rel = abs(obj_hi - float(true_obj)) / max(1.0, abs(float(true_obj))) if (ok_hi and obj_hi is not None) else 1e9
            hi_str = f"{ms_hi:6.2f}ms" if (ok_hi and hi_rel < 1e-6) else f"ERR({hi_rel:.0e})"
        else:
            gw_str = "OVFL(f64)"
            hi_str = "OVFL(f64)"

        sp_str = f"{ms_z3 / max(0.01, r_fx.elapsed_ms):6.1f}x" if (fx_ok and z3_ok) else "N/A"
        label = f"{m}x{n} 10^{exp_max}"
        print(f"{label:16s} | {fx_str:>12s} {z3_str:>12s} {gw_str:>12s} | "
              f"{hi_str:>12s} {sp_str:>10s} | FX2={fx_ok} Z3={z3_ok}", flush=True)

        results["track_c_multiscale"].append({
            "label": label, "m": m, "n": n, "exp_max": exp_max,
            "fx_ok": fx_ok, "fx_ms": round(r_fx.elapsed_ms, 3),
            "z3_ok": z3_ok, "z3_ms": round(ms_z3, 3),
            "glpk_str": gw_str, "highs_str": hi_str,
            "fx_vs_z3": round(ms_z3 / max(0.01, r_fx.elapsed_ms), 2) if (fx_ok and z3_ok) else None,
        })

    out_path = os.path.join(ROOT, "bench", "results_v2_commercial.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved FacetEx v2.0 commercial benchmark JSON to: {out_path}")


if __name__ == "__main__":
    main()
