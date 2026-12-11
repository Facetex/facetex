"""
Linux Head-to-Head Exact Rational Benchmark: FacetEx v2.0 vs. Official SCIP/SoPlex (--solvemode=2)
Executed automatically by `.github/workflows/soplex-benchmark.yml` on ubuntu-latest.
"""
import argparse
import glob
import json
import os
import re
import subprocess
import time

import facetex as fx
from facetex.adapters import certify_highs_bounded
from facetex.verify import build_certificate_dict, verify_certificate_dict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NETLIB_DIR = os.path.join(ROOT, "bench", "datasets", "netlib")


def run_soplex_exact(soplex_bin: str, mps_path: str, timeout_s: int = 30):
    """Run official SoPlex in exact rational mode (`-X` / `--solvemode=2`, rational solution)."""
    cmd = [soplex_bin, "-X", "--int:solvemode=2", "--int:syncmode=0", "--real:feastol=0", "--real:opttol=0", mps_path]
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        wall_ms = (time.perf_counter() - t0) * 1000.0
    except subprocess.TimeoutExpired:
        return False, timeout_s * 1000.0, timeout_s * 1000.0, "TIMEOUT"

    out = proc.stdout + "\n" + proc.stderr
    ok = ("SoPlex status       : problem is solved [optimal]" in out)
    # Parse SoPlex's own internal "Solving time (sec)" to eliminate process-spawn penalty!
    m_time = re.search(r"Solving time \(sec\)\s*:\s*([0-9.]+)", out)
    solve_ms = float(m_time.group(1)) * 1000.0 if m_time else wall_ms
    return ok, solve_ms, wall_ms, ("OPT" if ok else "FAIL")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--soplex", required=True, help="Path to compiled SoPlex binary with GMP=ON")
    args = ap.parse_args()

    mps_files = sorted(glob.glob(os.path.join(NETLIB_DIR, "*.mps")), key=os.path.getsize)
    rows_out = []

    print("=" * 108)
    print("LINUX EXACT-VS-EXACT: FACETEX v2.0 vs. OFFICIAL SCIP/SOPLEX (GMP=ON, EXACT RATIONAL MODE)")
    print("=" * 108)
    print(f"{'Instance':10s} {'Size':>10s} | {'FX2-Alone(Q)':>12s} {'FX2-Hyb(Q)':>14s} | {'SoPlex-Ex(Q)':>13s} | {'Ratio(Hyb)'}")
    print("-" * 108)

    for p in mps_files:
        name = os.path.basename(p).replace(".mps", "")
        model = fx.read_mps(p)
        bp = fx.canonicalize_to_bounded_form(model)

        r_sa = fx.solve_lp_bounded(bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub)
        ok_sa = r_sa.certified_exact and verify_certificate_dict(build_certificate_dict(
            bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, r_sa,
            sense_sign=bp.sense_sign, obj_shift=bp.obj_shift, model_name=name))[0]

        r_hyb, hs_ms = certify_highs_bounded(bp, model_name=name)
        ok_hyb = r_hyb.certified_exact and verify_certificate_dict(build_certificate_dict(
            bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, r_hyb,
            sense_sign=bp.sense_sign, obj_shift=bp.obj_shift, model_name=name))[0]
        hyb_tot = (hs_ms + r_hyb.elapsed_ms) if ok_hyb else None

        ok_sp, sp_ms, sp_wall_ms, sp_tag = run_soplex_exact(args.soplex, p, timeout_s=30)

        sa_s = f"{r_sa.elapsed_ms:9.2f}ms" if ok_sa else "FAIL"
        hyb_s = f"{hyb_tot:6.1f}({r_hyb.elapsed_ms:4.1f})" if hyb_tot is not None else "FAIL"
        sp_s = f"{sp_ms:10.2f}ms" if ok_sp else f"{sp_tag:>12s}"
        rat_s = f"{sp_ms / hyb_tot:5.2f}x" if (ok_sp and hyb_tot) else "N/A"

        print(f"{name:10s} {f'{bp.m}x{bp.n}':>10s} | {sa_s:>12s} {hyb_s:>14s} | {sp_s:>13s} | {rat_s}", flush=True)
        rows_out.append({
            "name": name, "m": bp.m, "n": bp.n,
            "fx_standalone_ok": ok_sa, "fx_standalone_ms": round(r_sa.elapsed_ms, 3),
            "fx_hybrid_ok": ok_hyb, "fx_hybrid_total_ms": round(hyb_tot, 3) if hyb_tot else None,
            "fx_hybrid_cert_ms": round(r_hyb.elapsed_ms, 3),
            "soplex_ok": ok_sp, "soplex_solve_ms": round(sp_ms, 3), "soplex_wall_ms": round(sp_wall_ms, 3),
        })

    out_path = os.path.join(ROOT, "bench", "results_vs_soplex_linux.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({"results": rows_out}, f, indent=2)
    print(f"\nSaved official Linux SoPlex-exact comparison to: {out_path}")


if __name__ == "__main__":
    main()
