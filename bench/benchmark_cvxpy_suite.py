"""
FacetEx v4.1 — Official `cvxpy/solver-benchmarks` Head-to-Head Suite (LP / QP / SOCP / SDP)
==========================================================================================
Runs all 13 non-bikeshare LP, QP, SOCP, and SDP problems from `cvxpy/solver-benchmarks`
(seed=0) comparing:
  - FACETEX  (Exact Rational Q LP/QP/SOCP/SDP certification via `facetex.cvxpy_adapter`)
  - CLARABEL (Float64 Conic IPM)
  - SCS      (Float64 Splitting Conic Solver)
  - HIGHS    (Float64 Simplex/Quass for LP/QP)
  - OSQP     (Float64 ADMM for LP/QP)
Each (problem, solver) pair runs in an isolated subprocess with a strict 90s timeout.
"""
import json
import os
import subprocess
import sys
import types

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SB_SRC = os.path.join(
    ROOT, "bench", "datasets", "cvxpy_solver_benchmarks", "solver-benchmarks-main", "src"
)
sys.path.insert(0, SB_SRC)

bs_stub = types.ModuleType("solver_benchmarks.data.bikeshare")
bs_stub.load_bikeshare_data = lambda *a, **k: None
bs_stub.get_bikeshare_features = lambda *a, **k: None
sys.modules["solver_benchmarks.data.bikeshare"] = bs_stub

import solver_benchmarks.problems as sb_probs

_WORKER = r"""
import json, sys, time, types, warnings
warnings.filterwarnings("ignore")
sys.path.insert(0, sys.argv[1])
bs = types.ModuleType("solver_benchmarks.data.bikeshare")
bs.load_bikeshare_data = lambda *a, **k: None
bs.get_bikeshare_features = lambda *a, **k: None
sys.modules["solver_benchmarks.data.bikeshare"] = bs
import cvxpy as cp, numpy as np, facetex as fx, solver_benchmarks.problems as sb
fx.register_cvxpy_solver()

spec = sb.get_problem(sys.argv[2])
solver_name = sys.argv[3]
prob = spec.func(0)
t0 = time.perf_counter()
try:
    prob.solve(solver=solver_name)
    dt = time.perf_counter() - t0
    st = prob.status
    val = float(prob.value) if (prob.value is not None and np.isfinite(prob.value)) else None
    stats = prob.solver_stats
    solve_t = float(stats.solve_time) if (stats and stats.solve_time is not None) else dt
    extra = stats.extra_stats if (stats and isinstance(stats.extra_stats, dict)) else {}
    out = {
        "status": st,
        "value": val,
        "solve_ms": round(solve_t * 1000.0, 2),
        "total_ms": round(dt * 1000.0, 2),
        "certified_exact": bool(extra.get("certified_exact", False)),
        "extra": {
            k: v for k, v in extra.items()
            if isinstance(v, (bool, int, float, str)) and k != "objective_exact"
        },
    }
except Exception as e:
    out = {
        "status": f"ERROR:{type(e).__name__}",
        "error": str(e)[:160],
        "value": None,
        "solve_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "total_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "certified_exact": False,
    }
print("__FXJSON__" + json.dumps(out))
"""


def run_isolated(prob_name: str, solver_name: str, timeout_s: float = 90.0) -> dict:
    try:
        proc = subprocess.run(
            [sys.executable, "-c", _WORKER, SB_SRC, prob_name, solver_name],
            capture_output=True, text=True, timeout=timeout_s,
        )
        for line in reversed(proc.stdout.splitlines()):
            if line.startswith("__FXJSON__"):
                return json.loads(line[len("__FXJSON__"):])
        return {
            "status": f"EXIT_{proc.returncode}",
            "value": None, "solve_ms": 0.0, "total_ms": 0.0, "certified_exact": False,
        }
    except subprocess.TimeoutExpired:
        return {
            "status": f"TIMEOUT(>{int(timeout_s)}s)",
            "value": None, "solve_ms": timeout_s * 1000.0, "total_ms": timeout_s * 1000.0,
            "certified_exact": False,
        }


def main():
    specs = [
        sp for sp in sb_probs.list_problems()
        if not any(t in sp.tags for t in ("bikeshare", "mip", "ecp"))
    ]
    specs.sort(key=lambda sp: sp.name)

    print(f"Running official cvxpy/solver-benchmarks ({len(specs)} problems: LP / QP / SOCP / SDP, 90s cap)...")
    print(f"{'Problem':30s} | {'CLARABEL':>18s} | {'SCS':>18s} | {'FACETEX (Exact Q)':>24s} | {'rel_err':>8s}")
    print("-" * 112)

    rows = []
    counts = {"CLARABEL": 0, "SCS": 0, "FACETEX_OPT": 0, "FACETEX_CERT": 0}

    for spec in specs:
        rc = run_isolated(spec.name, "CLARABEL", timeout_s=60.0)
        rs = run_isolated(spec.name, "SCS", timeout_s=60.0)
        rf = run_isolated(spec.name, "FACETEX", timeout_s=90.0)
        extra_base = {}
        if "lp" in spec.tags or "qp" in spec.tags:
            extra_base["HIGHS"] = run_isolated(spec.name, "HIGHS", timeout_s=60.0)
            extra_base["OSQP"] = run_isolated(spec.name, "OSQP", timeout_s=60.0)

        if rc["status"] == "optimal":
            counts["CLARABEL"] += 1
        if rs["status"] == "optimal":
            counts["SCS"] += 1
        if rf["status"] == "optimal":
            counts["FACETEX_OPT"] += 1
        if rf["certified_exact"]:
            counts["FACETEX_CERT"] += 1

        ref_val = rc["value"] if rc["value"] is not None else rs["value"]
        rel = (
            abs(rf["value"] - ref_val) / max(1.0, abs(ref_val))
            if (rf["value"] is not None and ref_val is not None)
            else float("nan")
        )
        cl_s = f"{rc['status'][:9]:9s} {rc['solve_ms']:6.1f}ms"
        sc_s = f"{rs['status'][:9]:9s} {rs['solve_ms']:6.1f}ms"
        fx_tag = "EXACT_Q" if rf["certified_exact"] else rf["status"][:12]
        fx_s = f"{fx_tag:12s} {rf['solve_ms']:8.1f}ms"
        print(f"{spec.name:30s} | {cl_s:>18s} | {sc_s:>18s} | {fx_s:>24s} | {rel:8.1e}", flush=True)

        rows.append({
            "name": spec.name,
            "tags": list(spec.tags),
            "description": spec.description,
            "CLARABEL": rc,
            "SCS": rs,
            "FACETEX": rf,
            **extra_base,
        })

    print("-" * 112)
    N = len(specs)
    print(f"SUMMARY (cvxpy/solver-benchmarks, N={N}):")
    print(f"  CLARABEL (float64)        : {counts['CLARABEL']}/{N} optimal")
    print(f"  SCS      (float64)        : {counts['SCS']}/{N} optimal")
    print(f"  FACETEX  (exact rational) : {counts['FACETEX_OPT']}/{N} optimal | {counts['FACETEX_CERT']}/{N} exact certified")

    out_path = os.path.join(ROOT, "bench", "results_cvxpy_benchmarks.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(rows, f, indent=2)
    print(f"Saved results to {out_path}")


if __name__ == "__main__":
    main()
