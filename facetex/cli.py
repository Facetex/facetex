"""Command-line interface `facetex-cli` for solving, certifying & verifying MPS/QPS/LP/CBF/SDPA models in exact Q."""
import argparse
import json
import sys

from . import (
    solve_mps_file,
    solve_qps_file,
    solve_lp_file,
    solve_sdpa_file,
    solve_cbf_file,
    __version__,
)
from .adapters import certify_file
from .io_formats import _strip_gz_ext
from .lean_bridge import export_fxcert_to_lean, verify_fxcert_in_lean
from .verify import verify_certificate_file


def _safe_float(val):
    try:
        return float(val)
    except OverflowError:
        return None


def main(argv=None):
    parser = argparse.ArgumentParser(
        prog="facetex-cli",
        description=f"FacetEx v{__version__} — Exact C11+GMP Rational LP/QP/SOCP/SDP Solver & Proof Certifier",
    )
    parser.add_argument(
        "file",
        help="Path to .mps, .qps, .lp, .cbf, or SDPA (.dat-s/.dat) file (plain or .gz), or .fxcert.json with --verify",
    )
    parser.add_argument(
        "--mode",
        choices=["auto", "lp", "qp", "socp", "sdp", "hybrid", "standalone", "multiscale", "ilp", "plcp"],
        default="auto",
    )
    parser.add_argument("--cert", default=None, help="Export zero-trust proof certificate (.fxcert.json)")
    parser.add_argument("--lean-out", default=None, help="Export pure-kernel Lean 4 proof module (.lean) from certificate")
    parser.add_argument("--lean-verify", action="store_true", help="Compile, axiom-audit, and leanchecker-replay proof inside Lean 4's kernel")
    parser.add_argument("--verify", action="store_true", help="Verify an existing .fxcert.json proof certificate")
    parser.add_argument("--json", action="store_true", help="Output machine-readable JSON")
    args = parser.parse_args(argv)

    if args.verify:
        ok, msg = verify_certificate_file(args.file)
        lean_path, lean_thm, lean_res = None, None, None
        if ok and args.lean_verify:
            lean_res = verify_fxcert_in_lean(args.file, lean_out_path=args.lean_out, run_leanchecker=True)
            lean_path = args.lean_out
            lean_thm = lean_res.theorem_name
            ok = ok and lean_res.ok
        elif ok and args.lean_out:
            lean_path, lean_thm = export_fxcert_to_lean(args.file, args.lean_out, verify_first=False)
        if args.json:
            payload = {"verified": ok, "message": msg}
            if lean_path:
                payload["lean_path"] = lean_path
            if lean_thm:
                payload["lean_theorem"] = lean_thm
            if lean_res is not None:
                payload["lean_verified"] = lean_res.ok
                payload["lean_axioms"] = lean_res.axioms
                payload["leanchecker_ok"] = lean_res.leanchecker_ok
                payload["lean_message"] = lean_res.message
                payload["lean_elapsed_s"] = round(lean_res.elapsed_s, 3)
            print(json.dumps(payload, indent=2))
        else:
            print(f"[{'PASS' if ok else 'FAIL'}] {msg}")
            if lean_path:
                print(f"[LEAN] Exported {lean_thm} -> {lean_path}")
            if lean_res is not None:
                print(f"[{'PASS' if lean_res.ok else 'FAIL'}] [LEAN] {lean_res.message}")
        return 0 if ok else 1

    ext = _strip_gz_ext(args.file)
    if ext in (".dat-s", ".dat"):
        sdp_mode = "multiscale" if args.mode == "multiscale" else "auto"
        res = solve_sdpa_file(args.file, mode=sdp_mode, cert_path=args.cert)
    elif ext == ".cbf":
        res = solve_cbf_file(args.file, mode=args.mode, cert_path=args.cert)
    elif args.mode in ("hybrid", "standalone") or args.cert is not None:
        m = args.mode if args.mode in ("hybrid", "standalone", "qp") else "hybrid"
        res = certify_file(args.file, mode=m, cert_path=args.cert)
    elif ext == ".lp":
        res = solve_lp_file(args.file, mode=args.mode)
    elif ext == ".qps":
        res = solve_qps_file(args.file, mode=args.mode)
    else:
        res = solve_mps_file(args.file, mode=args.mode)

    st_name = getattr(res, "status_name", None)
    if not st_name:
        raw_st = getattr(res, "status", None)
        st_name = raw_st if isinstance(raw_st, str) else ("OPTIMAL" if res.certified_exact else "UNCONVERGED")

    # Select canonical & format-native exact objective(s) for display
    obj_val = getattr(res, "objective", None)
    if obj_val is None:
        obj_val = getattr(res, "cbf_objective", None)
    if obj_val is None:
        obj_val = getattr(res, "sdpa_primal_obj", None)
    if obj_val is None:
        obj_val = getattr(res, "primal_objective", None)
    if obj_val is None:
        obj_val = getattr(res, "dual_bound", None)
    if obj_val is None:
        obj_val = getattr(res, "p_obj", None)

    dual_val = getattr(res, "cbf_dual_objective", None)
    if dual_val is None:
        dual_val = getattr(res, "sdpa_dual_obj", None)
    if dual_val is None:
        dual_val = getattr(res, "dual_objective", None)
    if dual_val is None:
        dual_val = getattr(res, "dual_bound", None)
    if dual_val is None:
        dual_val = getattr(res, "d_obj", None)

    lean_res = None
    if args.cert and res.certified_exact and (args.lean_verify or args.lean_out):
        if args.lean_verify:
            lean_res = verify_fxcert_in_lean(args.cert, lean_out_path=args.lean_out, run_leanchecker=True)
        elif args.lean_out:
            export_fxcert_to_lean(args.cert, args.lean_out, verify_first=True)

    if args.json:
        out = {
            "version": __version__,
            "file": args.file,
            "status_name": st_name,
            "certified_exact": bool(res.certified_exact),
            "status": res.status,
            "elapsed_ms": round(float(getattr(res, "elapsed_ms", 0.0)), 4),
        }
        if obj_val is not None:
            out["objective_exact"] = str(obj_val)
            out["objective_float"] = _safe_float(obj_val)
        if dual_val is not None and dual_val != obj_val:
            out["dual_objective_exact"] = str(dual_val)
            out["dual_objective_float"] = _safe_float(dual_val)
        if getattr(res, "sdpa_primal_obj", None) is not None:
            out["sdpa_primal_obj_exact"] = str(res.sdpa_primal_obj)
            out["sdpa_primal_obj_float"] = _safe_float(res.sdpa_primal_obj)
        if getattr(res, "sdpa_dual_obj", None) is not None:
            out["sdpa_dual_obj_exact"] = str(res.sdpa_dual_obj)
            out["sdpa_dual_obj_float"] = _safe_float(res.sdpa_dual_obj)
        if args.cert:
            out["certificate_path"] = args.cert
        if args.lean_out and res.certified_exact:
            out["lean_path"] = args.lean_out
        if lean_res is not None:
            out["lean_verified"] = lean_res.ok
            out["lean_theorem"] = lean_res.theorem_name
            out["lean_axioms"] = lean_res.axioms
            out["leanchecker_ok"] = lean_res.leanchecker_ok
            out["lean_message"] = lean_res.message
        print(json.dumps(out, indent=2))
    else:
        print(f"FacetEx v{__version__} | file={args.file}")
        print(f"  status          : {st_name}")
        print(f"  certified_exact : {res.certified_exact}")
        print(f"  elapsed_ms      : {float(getattr(res, 'elapsed_ms', 0.0)):.3f} ms")
        if obj_val is not None:
            print(f"  objective (Q)   : {obj_val}")
            fv = _safe_float(obj_val)
            if fv is not None:
                print(f"  objective (f64) : {fv:.15g}")
        if dual_val is not None and dual_val != obj_val:
            print(f"  dual_bound (Q)  : {dual_val}")
            dfv = _safe_float(dual_val)
            if dfv is not None:
                print(f"  dual_bound (f64): {dfv:.15g}")
        if args.cert and res.certified_exact:
            print(f"  certificate     : {args.cert}")
            if args.lean_out:
                print(f"  lean_proof      : {args.lean_out}")
            if lean_res is not None:
                print(f"  lean_verify     : [{'PASS' if lean_res.ok else 'FAIL'}] {lean_res.message}")
    ok_final = bool(res.certified_exact) and (lean_res is None or lean_res.ok)
    return 0 if ok_final else 1


if __name__ == "__main__":
    sys.exit(main())
