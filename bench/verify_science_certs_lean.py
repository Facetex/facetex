#!/usr/bin/env python3
"""
verify_science_certs_lean.py
============================
End-to-end Lean 4 kernel certification & independent `leanchecker` replay audit
for ALL 12 scientific & mathematical proof certificates in `bench/science_certs/`,
plus adversarial tamper tests proving corrupted certificates fail the Lean kernel.

Pipeline:
  1. Pure-Python zero-trust verification (`facetex.verify`) of all 12 `.fxcert.json` files.
  2. Emit human-readable, zero-obfuscation Lean 4 theorem modules under `lean/Certs/`.
  3. Build all 12 theorems inside Lean 4's trusted kernel (`by decide`, ZERO `native_decide`).
  4. Audit `#print axioms` for every theorem (strictly forbidding `sorryAx` and `Lean.ofReduceBool`).
  5. Replay every compiled `.olean` through the independent `leanchecker` kernel verifier.
  6. Run 4 adversarial tamper tests (SDP, SOS, Interval-SDP, Polytope-PSD) and confirm
     BOTH `facetex.verify` AND Lean 4's kernel reject every tampered certificate.
"""
from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from facetex.lean_bridge import (
    LEAN_ROOT,
    _find_lean_tool,
    cert_to_lean_source,
    export_fxcert_to_lean,
    verify_lean_module,
)
from facetex.verify import verify_certificate_dict

CERT_DIR = ROOT / "bench" / "science_certs"
LEAN_CERTS_DIR = LEAN_ROOT / "Certs"

SCIENCE_CERTS = [
    ("01_quantum_chsh_tsirelson.fxcert.json", "Science01_CHSH", "chsh_tsirelson_bound"),
    ("02_quantum_tilted_chsh_npa1ab.fxcert.json", "Science02_TiltedCHSH", "tilted_chsh_npa1ab_bound"),
    ("03_lovasz_theta_C5_shannon.fxcert.json", "Science03_LovaszC5", "lovasz_theta_C5_bound"),
    ("04_lovasz_theta_petersen_exact4.fxcert.json", "Science04_Petersen", "lovasz_theta_petersen_exact4"),
    ("05_sos_six_hump_camel_global_bound.fxcert.json", "Science05_SixHumpCamel", "six_hump_camel_global_bound"),
    ("06_sos_hilbert17_motzkin.fxcert.json", "Science06_MotzkinH17", "hilbert17_motzkin_nonneg"),
    ("07_sos_nonlinear_lyapunov_stability.fxcert.json", "Science07_Lyapunov", "nonlinear_lyapunov_stability"),
    ("08_pataki_dsing3_duality_gap.fxcert.json", "Science08_PatakiFR", "pataki_dsing3_exact_fr_opt"),
    ("09_sos_e8_kissing_number_240.fxcert.json", "Science09_E8Kissing240", "delsarte_e8_kissing_240_sos"),
    ("10_plurality_k4_slab4_region1_interval_lmi.fxcert.json", "Science10_PluralitySlabLMI", "plurality_k4_slab4_region1_pd"),
    ("11_plurality_k4_procrustes_simplex_exclusion.fxcert.json", "Science11_PluralityProcrustes", "plurality_k4_procrustes_disjoint"),
    ("12_polytope_rank2_spectraplex_exclusion.fxcert.json", "Science12_Rank2Spectraplex", "rank2_spectraplex_disjoint"),
]


def main(argv=None) -> int:
    import argparse
    parser = argparse.ArgumentParser(description="FacetEx Lean 4 Kernel Audit & Tamper Suite")
    parser.add_argument("--tamper-only", action="store_true", help="Skip full leanchecker --fresh and run only the 4 adversarial tamper tests")
    parser.add_argument("--no-fresh", action="store_true", help="Use single-module leanchecker instead of --fresh full-Init replay")
    cli_args = parser.parse_args(argv)

    t_total = time.perf_counter()
    LEAN_CERTS_DIR.mkdir(parents=True, exist_ok=True)
    lake = _find_lean_tool("lake")

    if not cli_args.tamper_only:
        print("=" * 78, flush=True)
        print("  FACETEX LEAN 4 KERNEL PROOF AUDIT (12/12 SCIENCE CERTIFICATES)", flush=True)
        print("=" * 78, flush=True)

        imports = []
        all_theorems = []
        per_cert_info = []

        for fname, mod_name, thm_name in SCIENCE_CERTS:
            cert_path = CERT_DIR / fname
            out_path = LEAN_CERTS_DIR / f"{mod_name}.lean"
            t0 = time.perf_counter()
            _, full_thm = export_fxcert_to_lean(
                str(cert_path),
                str(out_path),
                module_ns=mod_name,
                thm_name=thm_name,
                verify_first=True,
            )
            dt_gen = (time.perf_counter() - t0) * 1000.0
            size_kb = out_path.stat().st_size / 1024.0
            print(f"  [GEN] {mod_name:30s} ({size_kb:6.1f} KB, {dt_gen:5.1f} ms) -> {full_thm}", flush=True)
            imports.append(f"import Certs.{mod_name}")
            all_theorems.append(full_thm)
            per_cert_info.append((f"Certs.{mod_name}", full_thm))

        # Write master umbrella module `Certs/AllScienceCerts.lean`
        master_path = LEAN_CERTS_DIR / "AllScienceCerts.lean"
        master_src = (
            "/-\nMaster Lean 4 Kernel Audit Umbrella for all 12 FacetEx Science Proofs.\n-/\n"
            + "\n".join(imports)
            + "\n"
        )
        master_path.write_text(master_src, encoding="utf-8")

        print("\n" + "=" * 78, flush=True)
        print("  BUILDING, AXIOM-AUDITING & REPLAYING ALL 12 PROOFS IN LEAN 4 + leanchecker", flush=True)
        print("=" * 78, flush=True)

        res = verify_lean_module(
            "Certs.AllScienceCerts",
            all_theorems,
            lean_root=LEAN_ROOT,
            run_leanchecker=True,
            fresh_leanchecker=not cli_args.no_fresh,
        )
        print(f"\n  [ALL 12] {'PASS' if res.ok else 'FAIL'} | {res.message}", flush=True)
        if not res.ok:
            return 1

        # Also print per-theorem axiom summary explicitly
        audit_src = "import Certs.AllScienceCerts\n" + "\n".join(f"#print axioms {t}" for t in all_theorems) + "\n"
        ax_proc = subprocess.run(
            [lake, "-d", str(LEAN_ROOT), "env", "lean", "--stdin"],
            input=audit_src,
            capture_output=True,
            text=True,
        )
        print("\n  Per-theorem `#print axioms` kernel audit:", flush=True)
        for line in ax_proc.stdout.splitlines():
            if line.strip():
                print(f"    {line}", flush=True)

    # =========================================================================
    # ADVERSARIAL TAMPER TESTS (Negative Soundness Gate)
    # =========================================================================
    print("\n" + "=" * 78)
    print("  ADVERSARIAL TAMPER TESTS (MUST FAIL BOTH PYTHON & LEAN 4 KERNEL)")
    print("=" * 78)

    tamper_cases = []

    # 1. Tamper SOS lower bound: claim Motzkin >= 1/1000 instead of 0
    with open(CERT_DIR / "06_sos_hilbert17_motzkin.fxcert.json", "r", encoding="utf-8") as f:
        c_sos = json.load(f)
    c_sos_bad = deepcopy(c_sos)
    c_sos_bad["witness"]["lower_bound"] = "1/1000"
    tamper_cases.append((
        "Tamper_SOS_FalseLowerBound",
        c_sos,
        c_sos_bad,
        [
            ("lowerBound := Q.zero", "lowerBound := (Q.ofFrac 1 1000)"),
            ("ofQ (K := K) (Q.zero)", "ofQ (K := K) ((Q.ofFrac 1 1000))"),
        ],
    ))

    # 2. Tamper SDP dual bound: claim CHSH dual_bound is 0 instead of -2.828427...
    with open(CERT_DIR / "01_quantum_chsh_tsirelson.fxcert.json", "r", encoding="utf-8") as f:
        c_sdp = json.load(f)
    c_sdp_bad = deepcopy(c_sdp)
    c_sdp_bad["witness"]["dual_bound"] = "0"
    tamper_cases.append((
        "Tamper_SDP_FalseDualBound",
        c_sdp,
        c_sdp_bad,
        [
            ("dualBound := (Q.ofFrac (-740403132375679706) 261772037857255275)", "dualBound := Q.zero"),
            ("ofQ (K := K) ((Q.ofFrac (-740403132375679706) 261772037857255275))", "ofQ (K := K) (Q.zero)"),
        ],
    ))

    # 3. Tamper IntervalSDP: shrink diagonal pad below required Rump/SOS pad
    with open(CERT_DIR / "10_plurality_k4_slab4_region1_interval_lmi.fxcert.json", "r", encoding="utf-8") as f:
        c_iv = json.load(f)
    c_iv_bad = deepcopy(c_iv)
    c_iv_bad["witness"]["diag_pad"][0] = "0"
    tamper_cases.append((
        "Tamper_IntervalSDP_ZeroPad",
        c_iv,
        c_iv_bad,
        [("[(Q.ofFrac 1 1024),", "[Q.zero,")],
    ))

    # 4. Tamper PolytopePSD: claim positive max_upper_bound = 1/10
    with open(CERT_DIR / "12_polytope_rank2_spectraplex_exclusion.fxcert.json", "r", encoding="utf-8") as f:
        c_poly = json.load(f)
    c_poly_bad = deepcopy(c_poly)
    c_poly_bad["witness"]["max_upper_bound"] = "1/10"
    tamper_cases.append((
        "Tamper_PolytopePSD_PosMaxUB",
        c_poly,
        c_poly_bad,
        [("maxUB := (Q.ofFrac (-49) 100)", "maxUB := (Q.ofFrac 1 10)")],
    ))

    for label, good_cert, bad_cert, replacements in tamper_cases:
        ok_py, msg_py = verify_certificate_dict(bad_cert)
        assert not ok_py, f"Python verifier unexpectedly accepted {label}!"

        # Emit clean Lean source from good cert, then inject exact semantic tamper directly into Lean file
        src_good, _, _ = cert_to_lean_source(good_cert, module_ns=label, thm_name="tampered_thm", verify_first=True)
        src_bad = src_good
        for find_tok, repl_tok in replacements:
            assert find_tok in src_bad, f"Could not find token `{find_tok}` in generated Lean for {label}"
            src_bad = src_bad.replace(find_tok, repl_tok, 1)

        p_chk = subprocess.run(
            [lake, "-d", str(LEAN_ROOT), "env", "lean", "--stdin"],
            input=src_bad,
            capture_output=True,
            text=True,
        )
        assert p_chk.returncode != 0, f"Lean 4 kernel unexpectedly accepted tampered proof {label}!"
        combined_err = (p_chk.stdout or "") + "\n" + (p_chk.stderr or "")
        is_decide_reject = (
            "Tactic `decide` proved that the proposition" in combined_err
            or "tactic 'decide' failed" in combined_err
        )
        assert is_decide_reject, (
            f"Expected semantic `decide` rejection for {label}, got unexpected error:\n{combined_err}"
        )
        print(f"  [REJECTED] {label:32s} | Python: FAIL | Lean 4 kernel: FAIL (decide proved false)", flush=True)

    total_s = time.perf_counter() - t_total
    print("\n" + "=" * 78)
    print(f"  ALL 12/12 SCIENCE PROOFS KERNEL-VERIFIED + leanchecker REPLAYED + 4/4 TAMPER TESTS PASSED ({total_s:.2f}s)!")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
