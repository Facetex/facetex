"""
Cross-platform (Windows & Linux CI) zero-trust verifier for the FacetEx Zenodo Lean 4
Kernel Proof Archive (`lean/ZenodoArchive`, `lean/LiveDemos`, and optionally `lean/CHCLean`).

Performs 4 strict audit gates:
  1. Block-comment-aware forbidden-keyword scan across ALL `.lean` files under `lean/`.
  2. Standalone zero-import verification of all 6 `lean/LiveDemos/*.lean` files (`lean <file>`).
  3. Sequential `lake build` + fail-closed multiline `#print axioms` audit + `leanchecker` replay
     for all 5 published Zenodo paper archives (78 certificate theorems).
  4. Optional (`--include-chc`) verification of the complete unconditional `CHCLean.caccetta_haggkvist_k3_pure`
     theorem (`0.3441 < 0.3465`, 317 hosts, 7 PSD blocks).
"""
import os
import re
import sys
import glob
import json
import time
import shutil
import argparse
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_ROOT = ROOT / "lean"
ARCHIVE_ROOT = LEAN_ROOT / "ZenodoArchive"
LIVE_ROOT = LEAN_ROOT / "LiveDemos"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
    r"\bpartial\b",
]


def find_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / (name + (".exe" if os.name == "nt" else ""))
    if elan.exists():
        return str(elan)
    raise FileNotFoundError(f"Tool not found: {name}")


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0:
            if in_str:
                if src[i] == "\\" and i + 1 < n:
                    out.append(src[i : i + 2])
                    i += 2
                    continue
                if src[i] == '"':
                    in_str = False
                out.append(src[i])
                i += 1
            else:
                if src[i] == '"':
                    in_str = True
                    out.append(src[i])
                    i += 1
                elif src[i : i + 2] == "/-":
                    depth = 1
                    i += 2
                elif src[i : i + 2] == "--":
                    while i < n and src[i] != "\n":
                        i += 1
                else:
                    out.append(src[i])
                    i += 1
        else:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def parse_axioms_output(text: str) -> dict:
    parsed = {}
    for name, body in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text, flags=re.S):
        parsed[name.strip()] = {a.strip() for a in body.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", text):
        parsed[name.strip()] = set()
    return parsed


def gate1_keyword_scan():
    print("\n[Gate 1/4] Static block-comment-aware forbidden-keyword scan...", flush=True)
    lean_files = sorted(
        p for p in LEAN_ROOT.rglob("*.lean")
        if ".lake" not in p.parts
    )
    hits = []
    for p in lean_files:
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        for lineno, ln in enumerate(cleaned.splitlines(), 1):
            for pat in FORBIDDEN_PATTERNS:
                if re.search(pat, ln):
                    hits.append((str(p.relative_to(LEAN_ROOT)), lineno, pat, ln.strip()))
    print(f"  Scanned {len(lean_files)} `.lean` files -> {len(hits)} forbidden hits.", flush=True)
    assert not hits, f"Forbidden Lean keywords detected: {hits[:10]}"
    return len(lean_files)


def gate2_live_demos(lean_exe: str):
    print("\n[Gate 2/4] Verifying 6 standalone zero-import LiveDemos (`live.lean-lang.org`)...", flush=True)
    demos = sorted(LIVE_ROOT.glob("Demo*.lean"))
    assert len(demos) == 6, f"Expected 6 LiveDemos, found {len(demos)}"
    for dp in demos:
        t0 = time.time()
        proc = subprocess.run([lean_exe, str(dp)], cwd=str(LEAN_ROOT), capture_output=True, text=True)
        dt = time.time() - t0
        if proc.returncode != 0:
            raise RuntimeError(f"LiveDemo FAILED ({dp.name}):\n{proc.stdout}\n{proc.stderr}")
        parsed = parse_axioms_output(proc.stdout + "\n" + proc.stderr)
        assert len(parsed) == 1, f"Expected 1 #print axioms output in {dp.name}, got: {proc.stdout}"
        thm, axs = next(iter(parsed.items()))
        extra = axs - ALLOWED_AXIOMS
        assert not extra, f"Non-standard axioms in {dp.name}: {extra}"
        print(f"  [PASS] {dp.name:48s} ({dt:5.2f}s) axioms={sorted(axs)}", flush=True)
    return len(demos)


def gate3_zenodo_archive(lake_exe: str, leanchecker_exe: str, only_slugs=None):
    print("\n[Gate 3/4] Building, axiom-auditing & `leanchecker`-replaying ZenodoArchive...", flush=True)
    manifest = json.loads((ARCHIVE_ROOT / "manifest.json").read_text(encoding="utf-8"))

    # Ensure FacetExLean core is built first
    t0 = time.time()
    p_core = subprocess.run([lake_exe, "-d", str(LEAN_ROOT), "build", "FacetExLean"], capture_output=True, text=True)
    if p_core.returncode != 0:
        raise RuntimeError(f"FacetExLean build failed:\n{p_core.stdout}\n{p_core.stderr}")
    print(f"  FacetExLean core ready ({time.time()-t0:.2f}s)", flush=True)

    total_ok = 0
    for paper in manifest["papers"]:
        slug = paper["slug"]
        if only_slugs and slug not in only_slugs:
            continue
        t_p = time.time()
        print(f"\n  --- Paper: {slug} ({paper['version']}, {paper['count']} certs) ---", flush=True)
        # Sequential build per leaf module (safe on Windows mmap & clean progress on Linux)
        for idx, entry in enumerate(paper["entries"], 1):
            mod = entry["lean_module"]
            tm = time.time()
            pb = subprocess.run([lake_exe, "-d", str(LEAN_ROOT), "build", mod], capture_output=True, text=True)
            if pb.returncode != 0:
                raise RuntimeError(f"Build FAILED for {mod}:\n{pb.stdout}\n{pb.stderr}")
            if idx <= 3 or idx == len(paper["entries"]) or idx % 10 == 0:
                print(f"    [{idx:02d}/{paper['count']:02d}] Built {mod} ({time.time()-tm:.2f}s)", flush=True)

        # Build paper umbrella module
        umb = f"ZenodoArchive.{slug}"
        pu = subprocess.run([lake_exe, "-d", str(LEAN_ROOT), "build", umb], capture_output=True, text=True)
        if pu.returncode != 0:
            raise RuntimeError(f"Umbrella build FAILED for {umb}:\n{pu.stdout}\n{pu.stderr}")

        # Fail-closed `#print axioms` audit on every theorem in this paper
        thms = [e["full_theorem"] for e in paper["entries"]]
        probe = f"import {umb}\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
        pa = subprocess.run(
            [lake_exe, "-d", str(LEAN_ROOT), "env", "lean", "--stdin"],
            input=probe,
            capture_output=True,
            text=True,
        )
        if pa.returncode != 0:
            raise RuntimeError(f"Axiom audit failed for {umb}:\n{pa.stdout}\n{pa.stderr}")
        parsed = parse_axioms_output(pa.stdout + "\n" + pa.stderr)
        missing = [t for t in thms if t not in parsed]
        assert not missing, f"Unparsed axioms in {umb}: {missing}"
        all_ax = set()
        for t in thms:
            extra = parsed[t] - ALLOWED_AXIOMS
            assert not extra, f"Disallowed axioms in {t}: {extra}"
            all_ax |= parsed[t]

        # Independent `leanchecker` replay for ALL modules in this paper.
        # For very large papers (>25 heavy modules like QuantumGravity_25195961),
        # replay each leaf module individually to avoid stack overflow in leanchecker's
        # recursive multi-import loader on large olean graphs.
        tlc = time.time()
        if len(paper["entries"]) > 25:
            for idx, entry in enumerate(paper["entries"], 1):
                mod = entry["lean_module"]
                plc = subprocess.run(
                    [lake_exe, "-d", str(LEAN_ROOT), "env", leanchecker_exe, mod],
                    capture_output=True,
                    text=True,
                )
                if plc.returncode != 0:
                    raise RuntimeError(f"leanchecker FAILED on {mod}:\n{plc.stdout}\n{plc.stderr}")
                if idx <= 2 or idx == len(paper["entries"]) or idx % 10 == 0:
                    print(f"    [leanchecker {idx:02d}/{paper['count']:02d}] PASS {mod}", flush=True)
        else:
            plc = subprocess.run(
                [lake_exe, "-d", str(LEAN_ROOT), "env", leanchecker_exe, umb],
                capture_output=True,
                text=True,
            )
            if plc.returncode != 0:
                raise RuntimeError(f"leanchecker FAILED on {umb}:\n{plc.stdout}\n{plc.stderr}")

        total_ok += len(thms)
        print(
            f"  [PASS] {slug}: {len(thms)}/{len(thms)} built + axiom-audited {sorted(all_ax)} "
            f"+ leanchecker ({time.time()-tlc:.2f}s) | total {time.time()-t_p:.2f}s",
            flush=True,
        )

    if not only_slugs:
        pu_all = subprocess.run([lake_exe, "-d", str(LEAN_ROOT), "build", "ZenodoArchive"], capture_output=True, text=True)
        if pu_all.returncode != 0:
            raise RuntimeError(f"ZenodoArchive umbrella build failed:\n{pu_all.stdout}\n{pu_all.stderr}")
    return total_ok


def gate4_chc_end_to_end(lake_exe: str, leanchecker_exe: str):
    print("\n[Gate 4/4] Building, axiom-auditing & `leanchecker`-replaying CHCLean (0.3441 theorem)...", flush=True)
    t0 = time.time()
    p_core = subprocess.run([lake_exe, "-d", str(LEAN_ROOT), "build", "FacetExLean"], capture_output=True, text=True)
    if p_core.returncode != 0:
        raise RuntimeError(f"FacetExLean build failed:\n{p_core.stdout}\n{p_core.stderr}")
    mods = [
        "CHCLean.Digraph",
        "CHCLean.FlagAlgebra",
        "CHCLean.Data",
        "CHCLean.FastMargin",
        *[f"CHCLean.PSDBlocks.Block{i}" for i in range(7)],
        "CHCLean.PSDBlocks",
        "CHCLean.HostEnum.Core",
        "CHCLean.HostEnum.Step234",
        *[f"CHCLean.HostEnum.Step5Part{i}" for i in range(8)],
        "CHCLean.HostEnum",
        *[f"CHCLean.HostMargins.Part{i}" for i in range(16)],
        "CHCLean.HostMargins",
        "CHCLean.MainTheorem",
        "CHCLean",
    ]
    for idx, mod in enumerate(mods, 1):
        pb = subprocess.run([lake_exe, "-d", str(LEAN_ROOT), "build", mod], capture_output=True, text=True)
        if pb.returncode != 0:
            raise RuntimeError(f"CHCLean build FAILED for {mod}:\n{pb.stdout}\n{pb.stderr}")
        if mod in ("CHCLean.FlagAlgebra", "CHCLean.PSDBlocks", "CHCLean.HostEnum", "CHCLean.HostMargins", "CHCLean.MainTheorem", "CHCLean"):
            print(f"    [{idx:02d}/{len(mods)}] Built {mod}", flush=True)

    probe = "import CHCLean.MainTheorem\n#print axioms CHCLean.caccetta_haggkvist_k3_pure\n"
    pa = subprocess.run(
        [lake_exe, "-d", str(LEAN_ROOT), "env", "lean", "--stdin"],
        input=probe,
        capture_output=True,
        text=True,
    )
    if pa.returncode != 0:
        raise RuntimeError(f"CHCLean axiom audit failed:\n{pa.stdout}\n{pa.stderr}")
    parsed = parse_axioms_output(pa.stdout + "\n" + pa.stderr)
    axs = parsed["CHCLean.caccetta_haggkvist_k3_pure"]
    assert not (axs - ALLOWED_AXIOMS), f"Disallowed axioms in CHCLean: {axs}"

    lc_targets = [
        "CHCLean.Digraph",
        "CHCLean.FlagAlgebra",
        "CHCLean.Data",
        "CHCLean.FastMargin",
        *[f"CHCLean.PSDBlocks.Block{i}" for i in range(7)],
        "CHCLean.HostEnum",
        "CHCLean.HostMargins",
        "CHCLean.MainTheorem",
    ]
    for tgt in lc_targets:
        plc = subprocess.run(
            [lake_exe, "-d", str(LEAN_ROOT), "env", leanchecker_exe, tgt],
            capture_output=True,
            text=True,
        )
        if plc.returncode != 0:
            raise RuntimeError(f"CHCLean leanchecker FAILED on {tgt}:\n{plc.stdout}\n{plc.stderr}")

    print(
        f"  [PASS] CHCLean.caccetta_haggkvist_k3_pure (0.3441 < 0.3465) built + axiom-audited {sorted(axs)} "
        f"+ leanchecker replayed in {time.time()-t0:.2f}s!",
        flush=True,
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--papers", nargs="*", help="Optional subset of ZenodoArchive paper slugs")
    ap.add_argument("--include-chc", action="store_true", help="Also build & leanchecker-replay CHCLean end-to-end")
    ap.add_argument("--chc-only", action="store_true", help="Only run Gate 1 + Gate 4 (unconditional CHCLean 0.3441 theorem)")
    ap.add_argument("--demos-only", action="store_true", help="Only run Gate 1 + Gate 2 (LiveDemos)")
    args = ap.parse_args()

    t_start = time.time()
    lean_exe = find_tool("lean")
    lake_exe = find_tool("lake")
    leanchecker_exe = find_tool("leanchecker")

    n_files = gate1_keyword_scan()
    if args.chc_only:
        gate4_chc_end_to_end(lake_exe, leanchecker_exe)
        print(
            f"\n=== CHC 0.3441 END-TO-END LEAN GATES PASSED ({n_files} files scanned + CHCLean 0.3441 in {time.time()-t_start:.1f}s) ===",
            flush=True,
        )
        return
    n_demos = gate2_live_demos(lean_exe)
    if args.demos_only:
        print(f"\n=== GATES 1-2 PASSED ({n_files} files scanned, {n_demos}/6 LiveDemos verified in {time.time()-t_start:.1f}s) ===", flush=True)
        return

    n_certs = gate3_zenodo_archive(lake_exe, leanchecker_exe, only_slugs=args.papers)
    if args.include_chc:
        gate4_chc_end_to_end(lake_exe, leanchecker_exe)

    print(
        f"\n=== ALL ZENODO LEAN ARCHIVE GATES PASSED ({n_files} files, {n_demos} LiveDemos, "
        f"{n_certs} Zenodo cert theorems{' + CHCLean 0.3441' if args.include_chc else ''} in {time.time()-t_start:.1f}s) ===",
        flush=True,
    )


if __name__ == "__main__":
    main()
