"""
Batch-generate and organize the FacetEx Zenodo Lean 4.37.0 Kernel Proof Archive
inside `facetex_solver/lean/ZenodoArchive/` + `facetex_solver/lean/CHCLean/` +
`facetex_solver/lean/LiveDemos/` (self-contained zero-import demos for live.lean-lang.org).

Zero AI tokens — 100% deterministic generation from exact `.fxcert.json` proofs.
"""
import os
import re
import sys
import glob
import json
import time
import shutil
import subprocess

ROOT = r"C:\Users\kiash\.gemini\antigravity\scratch\facetex_solver"
LEAN_ROOT = os.path.join(ROOT, "lean")
ARCHIVE_ROOT = os.path.join(LEAN_ROOT, "ZenodoArchive")
LIVE_ROOT = os.path.join(LEAN_ROOT, "LiveDemos")
CHC_SRC = r"C:\Users\kiash\.gemini\antigravity\scratch\combinatorics_flag_facetex\lean\CHCLean"

sys.path.insert(0, ROOT)
from facetex.lean_bridge import cert_to_lean_source, _sanitize_ident


PAPERS = [
    {
        "slug": "Max4Cut_25140322",
        "title": "The Standard Simplex Conjecture for k = 4 at rho = -1/3 and Sharp UG-Hardness (MAX-4-CUT)",
        "version": "v2.0",
        "record_id": "25140322",
        "concept_doi": "10.5281/zenodo.25131521",
        "cert_dir": r"C:\Users\kiash\.gemini\antigravity\scratch\simplex_k4_max4cut_paper\v2\certs",
        "files": None,  # all *.fxcert.json
    },
    {
        "slug": "Plurality_25164968",
        "title": "The 4-Candidate Gaussian Plurality is Stablest Conjecture for rho in (0, 3/20]",
        "version": "v1.0",
        "record_id": "25164968",
        "concept_doi": "10.5281/zenodo.25164967",
        "cert_dir": r"C:\Users\kiash\.gemini\antigravity\scratch\plurality_k4_positive_rho\certs",
        "files": None,
    },
    {
        "slug": "CHC_25220293",
        "title": "Zero-Trust Exact-Rational Order-6 Flag-Algebra Bounds for the Caccetta-Haggkvist Conjecture",
        "version": "v1",
        "record_id": "25220293",
        "concept_doi": "10.5281/zenodo.25220292",
        "cert_dir": r"C:\Users\kiash\.gemini\antigravity\scratch\combinatorics_flag_facetex\proofs_facetex\bernstein_sos",
        "files": None,
    },
    {
        "slug": "QuantumGravity_25195961",
        "title": "Zero-Trust Exact Rational Certification in Matrix Quantum Gravity (BMN/Hilbert-17th, 9D YM Mass Gap, 24D su(3)^3 Hessians, 10^120 IFR)",
        "version": "v3",
        "record_id": "25195961",
        "concept_doi": "10.5281/zenodo.25162276",
        "cert_dir": r"C:\Users\kiash\.gemini\antigravity\scratch\verp_quantum_gravity_lab\certs",
        # All 33 single-block SOS / SOCP / SDP / 24D-Hessian core theorems (<100KB, zero multi-block SDP skips)
        "files": [
            "01a_sos_bmn_critical_lambda1.fxcert.json",
            "01b_sos_spinodal_lambda9_8.fxcert.json",
            "01c_sos_hilbert17_massless_myers_lambda0.fxcert.json",
            "01d_sos_hilbert17_fuzzy_sphere_lambda5_8.fxcert.json",
            "03a_quantum_9d_myers_k0.fxcert.json",
            "03b_quantum_9d_myers_k4.fxcert.json",
            "03c_quantum_9d_myers_k6.fxcert.json",
            "03d_quantum_9d_myers_k7.fxcert.json",
            "03e_quantum_9d_myers_k8.fxcert.json",
            "03f_quantum_9d_myers_k9.fxcert.json",
            "03g_quantum_9d_myers_k10.fxcert.json",
            "03h_quantum_9d_bmn_exact_line_g2half_mu1_k3.fxcert.json",
            "04b_lorentz_ifr_1e120_lightcone_L3x4.fxcert.json",
            "04c_pataki_fr_dsing2_degenerate_bootstrap.fxcert.json",
            "04d_ikkt3d_fisher_exact_t2_ge_half.fxcert.json",
            "05a_best_massless_9d_ym_gap.fxcert.json",
            "05a_massless_9d_ym_gap_k0.fxcert.json",
            "05b_massless_9d_myers_evap_k2.fxcert.json",
            "05c_massless_9d_myers_evap_k4.fxcert.json",
            "05d_massless_9d_myers_cond_k6.fxcert.json",
            "05e_massless_9d_myers_cond_k8.fxcert.json",
            "05f_massive_9d_ym_k0.fxcert.json",
            "05g_massive_9d_myers_k4.fxcert.json",
            "05h_massive_9d_myers_k6.fxcert.json",
            "05i_massive_9d_myers_k7.fxcert.json",
            "05j_massive_9d_myers_k8.fxcert.json",
            "05l_massive_9d_myers_k10.fxcert.json",
            "07a_sos_generalN_coalescence_k2.fxcert.json",
            "07b_sos_generalN_coalescence_k3.fxcert.json",
            "07c_su3_spin1_hessian24_psd.fxcert.json",
            "07d_su3_reducible_hessian24_mu0_psd.fxcert.json",
            "07e_su3_reducible_hessian24_massive_lam5_8_psd.fxcert.json",
            "07f_su3_reducible_hessian24_confined_g12_psd.fxcert.json",
        ],
    },
    {
        "slug": "Amplituhedra_25242044",
        "title": "Positive Geometry of Physical m = 4 Tree Amplituhedra (LP, SOS, Interval-SDP & Polytope-PSD)",
        "version": "v5.0",
        "record_id": "25242044",
        "concept_doi": "10.5281/zenodo.25202060",
        "cert_dir": r"C:\Users\kiash\.gemini\antigravity\scratch\math_breakthrough_swarm\paper_m4_amplituhedron\certs",
        # All 11 compact/fast certs spanning LP, SOS, Interval-SDP, and Polytope-PSD
        "files": [
            "cert_01_gr49_c5_strict_klt4.fxcert.json",
            "cert_02_gr410_c10_klt5.fxcert.json",
            "cert_03_gr410_c10_strict_klt4.fxcert.json",
            "cert_04_gr410_c12_farkas_7half.fxcert.json",
            "cert_05_adj_a614_sos.fxcert.json",
            "cert_06_gr410_3cyc_G11plus_dlt.fxcert.json",
            "cert_09_gr411_rk_cocircuit_exact.fxcert.json",
            "cert_10_gr1218_g12_counterexample_3.fxcert.json",
            "cert_14_a614_halfline_putinar_interval_sdp.fxcert.json",
            "cert_16_a724_spurious_polytope_psd_exclusion.fxcert.json",
            "cert_19_gr511_orb64_G15plus_shatter.fxcert.json",
        ],
    },
]


def clean_temp_certs():
    for p in glob.glob(os.path.join(LEAN_ROOT, "Certs", "TmpVerify_*.lean")):
        os.remove(p)
        print(f"Removed leftover temp file: {p}")


def build_zenodo_archive():
    os.makedirs(ARCHIVE_ROOT, exist_ok=True)
    manifest = {"papers": [], "total_certs": 0}
    umbrella_imports = []

    for paper in PAPERS:
        slug = paper["slug"]
        pdir = os.path.join(ARCHIVE_ROOT, slug)
        os.makedirs(pdir, exist_ok=True)
        # Clean stale files in pdir
        for old in glob.glob(os.path.join(pdir, "*.lean")):
            os.remove(old)

        if paper["files"] is None:
            cert_paths = sorted(glob.glob(os.path.join(paper["cert_dir"], "*.fxcert.json")))
        else:
            cert_paths = [os.path.join(paper["cert_dir"], fn) for fn in paper["files"]]

        paper_imports = []
        paper_entries = []
        for cp in cert_paths:
            assert os.path.exists(cp), f"Missing cert: {cp}"
            with open(cp, "r", encoding="utf-8") as f:
                cert = json.load(f)
            base = os.path.basename(cp).replace(".fxcert.json", "")
            mod_stem = "P_" + _sanitize_ident(base)
            mod_ns = f"Zenodo.{slug}.{mod_stem}"
            thm_name = f"cert_{_sanitize_ident(base)}"
            lean_src, full_thm, _ = cert_to_lean_source(
                cert,
                module_ns=mod_ns,
                thm_name=thm_name,
                src_name=os.path.basename(cp),
                verify_first=True,
            )
            out_path = os.path.join(pdir, f"{mod_stem}.lean")
            with open(out_path, "w", encoding="utf-8") as f:
                f.write(lean_src)
            paper_imports.append(f"import ZenodoArchive.{slug}.{mod_stem}")
            paper_entries.append({
                "cert_file": os.path.basename(cp),
                "lean_module": f"ZenodoArchive.{slug}.{mod_stem}",
                "lean_relpath": f"lean/ZenodoArchive/{slug}/{mod_stem}.lean",
                "full_theorem": full_thm,
                "format": cert["format"],
                "status": cert["status"],
                "problem_sha256": cert["problem_sha256"],
            })

        # Per-paper umbrella file
        paper_umb = os.path.join(ARCHIVE_ROOT, f"{slug}.lean")
        header = (
            f"/-\nZenodo Archive — {paper['title']}\n"
            f"Zenodo Record ({paper['version']}): https://zenodo.org/records/{paper['record_id']}\n"
            f"Concept DOI: https://doi.org/{paper['concept_doi']}\n"
            f"Certificates: {len(paper_entries)}\n-/\n"
        )
        with open(paper_umb, "w", encoding="utf-8") as f:
            f.write(header + "\n".join(paper_imports) + "\n")

        umbrella_imports.append(f"import ZenodoArchive.{slug}")
        manifest["papers"].append({
            "slug": slug,
            "title": paper["title"],
            "version": paper["version"],
            "record_id": paper["record_id"],
            "zenodo_url": f"https://zenodo.org/records/{paper['record_id']}",
            "concept_doi": paper["concept_doi"],
            "count": len(paper_entries),
            "entries": paper_entries,
        })
        manifest["total_certs"] += len(paper_entries)
        print(f"  Generated {slug}: {len(paper_entries)} Lean modules", flush=True)

    # Top-level ZenodoArchive.lean
    with open(os.path.join(LEAN_ROOT, "ZenodoArchive.lean"), "w", encoding="utf-8") as f:
        f.write(
            "/-\nFacetEx Zenodo Lean 4.37.0 Kernel Proof Archive\n"
            "Zero-dependency pure-kernel proofs across Kias Henry's published Zenodo papers.\n-/\n"
            + "\n".join(umbrella_imports) + "\n"
        )

    manifest_path = os.path.join(ARCHIVE_ROOT, "manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
    print(f"Generated {manifest['total_certs']} ZenodoArchive Lean modules + manifest.json!", flush=True)
    return manifest


def sync_chc_lean():
    dst = os.path.join(LEAN_ROOT, "CHCLean")
    if os.path.exists(dst):
        shutil.rmtree(dst)
    shutil.copytree(CHC_SRC, dst)
    with open(os.path.join(LEAN_ROOT, "CHCLean.lean"), "w", encoding="utf-8") as f:
        f.write(
            "/-\nCHCLean.lean — Unconditional Order-5 Pure Caccetta-Haggkvist Theorem (0.3441 < 0.3465)\n"
            "Zenodo Record: https://zenodo.org/records/25220293\n"
            "Zero Mathlib, zero sorry, zero native_decide, zero external theorems.\n-/\n"
            "import CHCLean.MainTheorem\n"
            "import ZenodoArchive.CHC_25220293\n"
        )
    n_files = sum(len([fn for fn in fns if fn.endswith(".lean")]) for _, _, fns in os.walk(dst))
    print(f"Synced CHCLean end-to-end proof ({n_files} files) into facetex_solver/lean/CHCLean/", flush=True)


def strip_rat_instance_and_imports(src: str) -> str:
    """Strip `import FacetExLean.*` lines AND the `instance : OrderedField Rat` block
    so standalone LiveDemos work on ANY Lean 4 version in live.lean-lang.org without Rat import!"""
    lines = []
    skip_rat = False
    for ln in src.splitlines():
        if re.match(r"^\s*import\s+FacetExLean\b", ln):
            continue
        if ln.startswith("instance : OrderedField Rat"):
            skip_rat = True
            continue
        if skip_rat:
            if ln.startswith("end FacetEx"):
                skip_rat = False
                lines.append(ln)
            continue
        lines.append(ln)
    return "\n".join(lines)


def build_live_demos():
    """Generate 6 completely self-contained, zero-import Lean 4 files under `lean/LiveDemos/`
    that run LIVE in `https://live.lean-lang.org/#url=...` on ANY Lean 4 version!"""
    os.makedirs(LIVE_ROOT, exist_ok=True)
    for old in glob.glob(os.path.join(LIVE_ROOT, "*.lean")):
        os.remove(old)

    def read_lib(name: str) -> str:
        with open(os.path.join(LEAN_ROOT, "FacetExLean", f"{name}.lean"), "r", encoding="utf-8") as f:
            return strip_rat_instance_and_imports(f.read())

    lib_alg = read_lib("Algebra")
    lib_ldl = read_lib("LDL")
    lib_sos = read_lib("SOS")
    lib_sdp = read_lib("SDP")
    lib_isdp = read_lib("IntervalSDP")
    lib_poly = read_lib("PolytopePSD")

    demos = [
        (
            "Demo01_QuantumGravity_BMN_SOS.lean",
            "Matrix Quantum Gravity v3 (Zenodo 25195961) — Universal BMN Critical lambda=1 SOS Proof",
            "https://zenodo.org/records/25195961",
            [lib_alg, lib_sos],
            r"C:\Users\kiash\.gemini\antigravity\scratch\verp_quantum_gravity_lab\certs\01a_sos_bmn_critical_lambda1.fxcert.json",
            "LiveDemo_QG_BMN_SOS",
            "bmn_critical_lambda1_sos",
        ),
        (
            "Demo02_CHC_Bernstein_SOS.lean",
            "Caccetta-Haggkvist Order-6 (Zenodo 25220293) — Bernstein Polynomial SOS Proof",
            "https://zenodo.org/records/25220293",
            [lib_alg, lib_sos],
            r"C:\Users\kiash\.gemini\antigravity\scratch\combinatorics_flag_facetex\proofs_facetex\bernstein_sos\d3_3s1ms2_le1.fxcert.json",
            "LiveDemo_CHC_Bernstein_SOS",
            "chc_bernstein_sos",
        ),
        (
            "Demo03_MAX4CUT_SDP.lean",
            "MAX-4-CUT Simplex Conjecture rho=-1/3 v2.0 (Zenodo 25140322) — Exact Rational SDP Proof",
            "https://zenodo.org/records/25140322",
            [lib_alg, lib_ldl, lib_sdp],
            r"C:\Users\kiash\.gemini\antigravity\scratch\simplex_k4_max4cut_paper\v2\certs\d1_region1_6x6.fxcert.json",
            "LiveDemo_MAX4CUT_SDP",
            "max4cut_region1_6x6_sdp",
        ),
        (
            "Demo04_Plurality_k4_SDP.lean",
            "4-Candidate Plurality is Stablest v1.0 (Zenodo 25164968) — Exact Rational SDP Proof",
            "https://zenodo.org/records/25164968",
            [lib_alg, lib_ldl, lib_sdp],
            r"C:\Users\kiash\.gemini\antigravity\scratch\plurality_k4_positive_rho\certs\s0_d1_region1_6x6.fxcert.json",
            "LiveDemo_Plurality_SDP",
            "plurality_s0_region1_6x6_sdp",
        ),
        (
            "Demo05_Amplituhedra_Putinar_IntervalSDP.lean",
            "m=4 Tree Amplituhedra v5.0 (Zenodo 25242044) — Half-Line Putinar Interval-SDP Proof",
            "https://zenodo.org/records/25242044",
            [lib_alg, lib_ldl, lib_poly, lib_isdp],
            r"C:\Users\kiash\.gemini\antigravity\scratch\math_breakthrough_swarm\paper_m4_amplituhedron\certs\cert_14_a614_halfline_putinar_interval_sdp.fxcert.json",
            "LiveDemo_Amplituhedra_IntervalSDP",
            "amplituhedra_a614_interval_sdp",
        ),
        (
            "Demo06_Amplituhedra_PolytopePSD.lean",
            "m=4 Tree Amplituhedra v5.0 (Zenodo 25242044) — A_{7,2,4} Spurious Pole Polytope-PSD Exclusion",
            "https://zenodo.org/records/25242044",
            [lib_alg, lib_ldl, lib_poly],
            r"C:\Users\kiash\.gemini\antigravity\scratch\math_breakthrough_swarm\paper_m4_amplituhedron\certs\cert_16_a724_spurious_polytope_psd_exclusion.fxcert.json",
            "LiveDemo_Amplituhedra_PolytopePSD",
            "amplituhedra_a724_polytope_psd",
        ),
    ]

    for fname, title, zurl, libs, cpath, mod_ns, thm_name in demos:
        with open(cpath, "r", encoding="utf-8") as f:
            cert = json.load(f)
        cert_src, _, _ = cert_to_lean_source(
            cert,
            module_ns=mod_ns,
            thm_name=thm_name,
            src_name=os.path.basename(cpath),
            verify_first=True,
        )
        cert_body = strip_rat_instance_and_imports(cert_src)
        banner = f"""/-
===============================================================================
LIVE SELF-CONTAINED LEAN 4 PROOF — ZERO IMPORTS, ZERO MATHLIB, ZERO `sorry`
===============================================================================
Paper   : {title}
Zenodo  : {zurl}
Engine  : FacetEx v4.3.0 (https://github.com/Facetex/facetex)

TRY TAMPERING: Change ANY rational number in the certificate near the bottom
of this file — Lean 4's kernel will IMMEDIATELY reject the proof!
Check the `#print axioms` output at the very last line in the InfoView.
===============================================================================
-/

"""
        footer = f"\n-- Live axiom audit (visible in Lean InfoView on the right):\n#print axioms FacetEx.Certs.{mod_ns}.{thm_name}\n"
        full_src = banner + "\n\n".join(libs) + "\n\n" + cert_body + footer
        out_path = os.path.join(LIVE_ROOT, fname)
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(full_src)
        print(f"  Generated standalone LiveDemo: {fname} ({len(full_src):,} bytes)", flush=True)


def main():
    t0 = time.time()
    clean_temp_certs()
    build_zenodo_archive()
    sync_chc_lean()
    build_live_demos()
    print(f"ALL Zenodo Lean Archive + CHCLean + LiveDemos generated in {time.time()-t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
