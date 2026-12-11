"""Command-line interface `facetex-cli` for solving, certifying & verifying MPS/QPS/LP models in exact Q."""
import argparse
import json
import os
import sys

from . import solve_mps_file, solve_qps_file, solve_lp_file, __version__
from .adapters import certify_file
from .verify import verify_certificate_file


def main(argv=None):
    parser = argparse.ArgumentParser(
        prog="facetex-cli",
        description=f"FacetEx v{__version__} — Commercial Exact C11+GMP Rational Solver & Certifier",
    )
    parser.add_argument("file", help="Path to .mps, .qps, .lp model file (or .fxcert.json with --verify)")
    parser.add_argument("--mode", choices=["auto", "lp", "hybrid", "standalone", "ilp", "plcp"], default="auto")
    parser.add_argument("--cert", default=None, help="Export FacetEx-Cert-v1 proof certificate (.fxcert.json)")
    parser.add_argument("--verify", action="store_true", help="Verify an existing .fxcert.json proof certificate")
    parser.add_argument("--json", action="store_true", help="Output machine-readable JSON")
    args = parser.parse_args(argv)

    if args.verify:
        ok, msg = verify_certificate_file(args.file)
        if args.json:
            print(json.dumps({"verified": ok, "message": msg}, indent=2))
        else:
            print(f"[{'PASS' if ok else 'FAIL'}] {msg}")
        return 0 if ok else 1

    ext = os.path.splitext(args.file)[1].lower()
    if args.mode in ("hybrid", "standalone") or args.cert is not None:
        m = "standalone" if args.mode == "standalone" else "hybrid"
        res = certify_file(args.file, mode=m, cert_path=args.cert)
    elif ext == ".lp":
        res = solve_lp_file(args.file, mode=args.mode)
    elif ext == ".qps":
        res = solve_qps_file(args.file, mode=args.mode)
    else:
        res = solve_mps_file(args.file, mode=args.mode)

    if args.json:
        out = {
            "version": __version__,
            "file": args.file,
            "status_name": getattr(res, "status_name", "OPTIMAL" if res.certified_exact else "UNCONVERGED"),
            "certified_exact": res.certified_exact,
            "status": res.status,
            "elapsed_ms": round(res.elapsed_ms, 4),
        }
        if hasattr(res, "objective") and res.objective is not None:
            out["objective_exact"] = str(res.objective)
            out["objective_float"] = float(res.objective)
        if args.cert:
            out["certificate_path"] = args.cert
        print(json.dumps(out, indent=2))
    else:
        st_name = getattr(res, "status_name", "OPTIMAL" if res.certified_exact else "UNCONVERGED")
        print(f"FacetEx v{__version__} | file={args.file}")
        print(f"  status          : {st_name}")
        print(f"  certified_exact : {res.certified_exact}")
        print(f"  elapsed_ms      : {res.elapsed_ms:.3f} ms")
        if hasattr(res, "objective") and res.objective is not None:
            print(f"  objective (Q)   : {res.objective}")
            print(f"  objective (f64) : {float(res.objective):.15g}")
        if args.cert and res.certified_exact:
            print(f"  certificate     : {args.cert}")
    return 0 if res.certified_exact else 1


if __name__ == "__main__":
    sys.exit(main())
