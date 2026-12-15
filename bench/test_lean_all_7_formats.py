#!/usr/bin/env python3
"""
test_lean_all_7_formats.py
==========================
End-to-end Lean 4 kernel certification, `#print axioms` audit, `leanchecker` replay,
and adversarial tamper rejection suite covering LP (`FacetEx-Cert-v1`), QP
(`FacetEx-QP-Cert-v1`), and SOCP (`FacetEx-SOCP-Cert-v1`) — completing 7/7
FacetEx certificate format coverage alongside `bench/verify_science_certs_lean.py`
(SDP, SOS, Interval-SDP, Polytope-PSD).

Tests 12 distinct real solver certificates across all statuses & PSD proof modes:
  LP (4): OPTIMAL, INFEASIBLE (Farkas), INFEASIBLE (bad bounds), UNBOUNDED
  QP (5): OPTIMAL (diag), OPTIMAL (gershgorin), OPTIMAL (subLdl rank-def Q),
          INFEASIBLE (Farkas), UNBOUNDED (Qr=0, Ar=0, c^Tr<0)
  SOCP (3): OPTIMAL (mixed R_+^2 x L_3), OPTIMAL (10^30 Lorentz-IFR exact gap=0),
            INFEASIBLE (conic Farkas)
Plus 3 adversarial semantic tamper tests (LP, QP, SOCP) proving BOTH Python and
Lean 4's kernel (`decide proved false`) reject every tampered certificate.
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

import facetex as fx
from facetex.lean_bridge import (
    LEAN_ROOT,
    _find_lean_tool,
    cert_to_lean_source,
    verify_lean_module,
)
from facetex.verify import (
    build_certificate_dict,
    verify_certificate_dict,
)


def _solve_to_cert(fn, *args, **kwargs) -> dict:
    with tempfile.NamedTemporaryFile(suffix=".fxcert.json", delete=False) as tf:
        p = tf.name
    try:
        kwargs["cert_path"] = p
        res = fn(*args, **kwargs)
        assert getattr(res, "certified_exact", False), f"Solver did not certify exact: {res}"
        with open(p, "r", encoding="utf-8") as f:
            return json.load(f)
    finally:
        if os.path.exists(p):
            os.remove(p)


def build_all_test_certs() -> list:
    cases = []

    # 1. LP OPTIMAL (bounded LP with lower & upper bounds, exact zero gap)
    c_lp_opt = _solve_to_cert(
        fx.linprog_exact,
        c=[-3, -2, 1],
        A_ub=[[2, 1, 0], [1, 2, 1]],
        b_ub=[10, 12],
        bounds=[(0, 4), (1, 5), (0, 3)],
        method="standalone",
    )
    assert c_lp_opt["status"] == "OPTIMAL"
    cases.append(("LP01_Optimal", "lp_bounded_optimal", c_lp_opt))

    # 2. LP INFEASIBLE (Farkas ray)
    c_lp_inf = _solve_to_cert(
        fx.linprog_exact,
        c=[1, 1],
        A_eq=[[1, 1]],
        b_eq=[10],
        bounds=[(0, 3), (0, 3)],
        method="standalone",
    )
    assert c_lp_inf["status"] == "INFEASIBLE"
    cases.append(("LP02_InfeasibleFarkas", "lp_farkas_infeasible", c_lp_inf))

    # 3. LP INFEASIBLE (contradictory bounds lb > ub)
    class _BadBndRes:
        certified_exact = True
        status_name = "INFEASIBLE"
        y = [Fraction(0)]

    c_lp_badbnd = build_certificate_dict(
        m=1, n=2, rows=[0, 0], cols=[0, 1], vals=[Fraction(1), Fraction(1)],
        b=[Fraction(2)], c=[Fraction(1), Fraction(1)],
        lb=[Fraction(5), Fraction(0)], ub=[Fraction(2), Fraction(10)],
        result=_BadBndRes(), model_name="lp_bad_bounds",
    )
    cases.append(("LP03_InfeasibleBadBounds", "lp_bad_bounds_infeasible", c_lp_badbnd))

    # 4. LP UNBOUNDED
    c_lp_unb = _solve_to_cert(
        fx.linprog_exact,
        c=[-2, -1],
        A_eq=[[1, -1]],
        b_eq=[1],
        bounds=[(0, None), (0, None)],
        method="standalone",
    )
    assert c_lp_unb["status"] == "UNBOUNDED"
    cases.append(("LP04_Unbounded", "lp_unbounded_below", c_lp_unb))

    # 5. QP OPTIMAL (diagonal PSD Q)
    c_qp_diag = _solve_to_cert(
        fx.quadprog_exact,
        Q=[[2, 0], [0, 4]],
        c=[-2, -8],
        A_eq=[[1, 1]],
        b_eq=[3],
        bounds=[(0, 3), (0, 3)],
        method="standalone",
    )
    assert c_qp_diag["status"] == "OPTIMAL"
    cases.append(("QP01_OptimalDiag", "qp_diag_optimal", c_qp_diag))

    # 6. QP OPTIMAL (Gershgorin diagonally-dominant off-diagonal Q)
    c_qp_gersh = _solve_to_cert(
        fx.quadprog_exact,
        Q=[[4, -1, 0], [-1, 4, -1], [0, -1, 4]],
        c=[-3, -1, -2],
        A_eq=[[1, 1, 1]],
        b_eq=[2],
        bounds=[(0, 2), (0, 2), (0, 2)],
        method="standalone",
    )
    assert c_qp_gersh["status"] == "OPTIMAL"
    cases.append(("QP02_OptimalGershgorin", "qp_gershgorin_optimal", c_qp_gersh))

    # 7. QP OPTIMAL (rank-deficient non-Gershgorin Q -> exercises `QPPSDProof.subLdl`!)
    # Q = [[1, 2, 0], [2, 4, 0], [0, 0, 0]] has rank 1, Q_00 = 1 < |Q_01| = 2 (not Gershgorin!)
    c_qp_ldl = _solve_to_cert(
        fx.quadprog_exact,
        Q=[[1, 2, 0], [2, 4, 0], [0, 0, 0]],
        c=[-2, -3, 1],
        A_eq=[[1, 1, 1]],
        b_eq=[2],
        bounds=[(0, 3), (0, 3), (0, 3)],
        method="standalone",
    )
    assert c_qp_ldl["status"] == "OPTIMAL"
    cases.append(("QP03_OptimalSubLdl", "qp_subldl_optimal", c_qp_ldl))

    # 8. QP INFEASIBLE (Farkas ray)
    c_qp_inf = _solve_to_cert(
        fx.quadprog_exact,
        Q=[[2, 0], [0, 2]],
        c=[0, 0],
        A_eq=[[1, 1]],
        b_eq=[5],
        bounds=[(0, 1), (0, 1)],
        method="standalone",
    )
    assert c_qp_inf["status"] == "INFEASIBLE"
    cases.append(("QP04_Infeasible", "qp_farkas_infeasible", c_qp_inf))

    # 9. QP UNBOUNDED (Qr = 0, Ar = 0, c^T r < 0)
    c_qp_unb = _solve_to_cert(
        fx.quadprog_exact,
        Q=[[2, 0, 0], [0, 0, 0], [0, 0, 0]],
        c=[0, -1, -2],
        A_eq=[[0, 1, -1]],
        b_eq=[1],
        bounds=[(0, 5), (0, None), (0, None)],
        method="standalone",
    )
    assert c_qp_unb["status"] == "UNBOUNDED"
    cases.append(("QP05_Unbounded", "qp_unbounded_below", c_qp_unb))

    def _solve_socp_dense(A_mat, b_vec, c_vec, cone_dims, n_lin):
        m_s = len(A_mat)
        n_s = len(c_vec)
        ar, ac, av = [], [], []
        for i in range(m_s):
            for j in range(n_s):
                if A_mat[i][j] != 0:
                    ar.append(i)
                    ac.append(j)
                    av.append(A_mat[i][j])
        return _solve_to_cert(
            fx.solve_socp, m_s, n_s, n_lin, cone_dims, ar, ac, av, b_vec, c_vec
        )

    # 10. SOCP OPTIMAL (mixed R_+^2 x L_3)
    c_socp_opt = _solve_socp_dense(
        [[1, 0, 0, 0, 0], [0, 1, 0, 1, 0], [0, 0, 0, 0, 1]],
        [2, 4, 3],
        [1, 2, 1, 0, 0],
        cone_dims=[3],
        n_lin=2,
    )
    assert c_socp_opt["status"] == "OPTIMAL"
    cases.append(("SOCP01_OptimalMixed", "socp_mixed_optimal", c_socp_opt))

    # 11. SOCP OPTIMAL (Pataki non-attainment Q_3 -> R_+)
    c_socp_pataki = _solve_socp_dense(
        [[1, -1, 0], [1, 1, 0]],
        [0, 2],
        [0, 0, 1],
        cone_dims=[3],
        n_lin=0,
    )
    assert c_socp_pataki["status"] == "OPTIMAL"
    cases.append(("SOCP02_OptimalPataki", "socp_pataki_optimal", c_socp_pataki))

    # 12. SOCP INFEASIBLE (conic Farkas ray)
    c_socp_inf = _solve_socp_dense(
        [[1, 0, 0]],
        [-2],
        [1, 0, 0],
        cone_dims=[3],
        n_lin=0,
    )
    assert c_socp_inf["status"] == "INFEASIBLE"
    cases.append(("SOCP03_InfeasibleFarkas", "socp_farkas_infeasible", c_socp_inf))

    return cases


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 78, flush=True)
    print("  FACETEX v4.3.0 LEAN 4 KERNEL AUDIT: LP + QP + SOCP (12 CASES + 3 TAMPERS)", flush=True)
    print("=" * 78, flush=True)

    cases = build_all_test_certs()
    tmp_dir = LEAN_ROOT / "Certs" / "TmpAll7"
    tmp_dir.mkdir(parents=True, exist_ok=True)
    master_lean = LEAN_ROOT / "Certs" / "TmpAll7Suite.lean"
    created_paths = [master_lean]
    mod_names = []
    thm_names = []

    try:
        imports = []
        for mod_name, thm_name, cert in cases:
            src, full_thm, _ = cert_to_lean_source(
                cert,
                module_ns=mod_name,
                thm_name=thm_name,
                src_name=f"{mod_name}.fxcert.json",
                verify_first=True,
            )
            # Check that QP03 truly exercised `QPPSDProof.subLdl` and QP02 exercised `gershgorin`
            if mod_name == "QP01_OptimalDiag":
                assert "QPPSDProof.diag" in src, "Expected QPPSDProof.diag for QP01!"
            elif mod_name == "QP02_OptimalGershgorin":
                assert "QPPSDProof.gershgorin" in src, "Expected QPPSDProof.gershgorin for QP02!"
            elif mod_name == "QP03_OptimalSubLdl":
                assert "QPPSDProof.subLdl" in src, "Expected QPPSDProof.subLdl for QP03!"

            out_p = tmp_dir / f"{mod_name}.lean"
            out_p.write_text(src, encoding="utf-8")
            created_paths.append(out_p)
            imports.append(f"import Certs.TmpAll7.{mod_name}")
            mod_names.append(f"Certs.TmpAll7.{mod_name}")
            thm_names.append(full_thm)
            print(f"  [GEN] {mod_name:28s} ({len(src)/1024:5.1f} KB) -> {full_thm}", flush=True)

        master_lean.write_text("\n".join(imports) + "\n", encoding="utf-8")

        # Build each module sequentially to avoid Windows parallel mmap virtual-commit pressure
        lake = _find_lean_tool("lake")
        leanchecker = _find_lean_tool("leanchecker")
        for mname, tname in zip(mod_names, thm_names):
            t_m = time.perf_counter()
            res = verify_lean_module(
                mname,
                [tname],
                lean_root=LEAN_ROOT,
                run_leanchecker=True,
                fresh_leanchecker=False,
            )
            dt_m = time.perf_counter() - t_m
            print(f"  [{'PASS' if res.ok else 'FAIL'}] {mname:36s} | {res.message}", flush=True)
            if not res.ok:
                return 1

        # Also replay the 3 new soundness library modules (`LP`, `QP`, `SOCP`) via leanchecker
        print("\n  Replaying FacetExLean.{LP, QP, SOCP} soundness libraries via `leanchecker`...", flush=True)
        for lib_mod in ("FacetExLean.LP", "FacetExLean.QP", "FacetExLean.SOCP"):
            p_lc = subprocess.run(
                [lake, "-d", str(LEAN_ROOT), "env", leanchecker, lib_mod],
                capture_output=True,
                text=True,
            )
            assert p_lc.returncode == 0, f"leanchecker failed on {lib_mod}:\n{p_lc.stdout}\n{p_lc.stderr}"
            print(f"  [PASS] leanchecker replayed {lib_mod}", flush=True)

        # =====================================================================
        # ADVERSARIAL SEMANTIC TAMPER TESTS (LP, QP, SOCP)
        # =====================================================================
        print("\n" + "=" * 78, flush=True)
        print("  ADVERSARIAL TAMPER TESTS: LP + QP + SOCP (MUST FAIL PYTHON & LEAN `decide`)", flush=True)
        print("=" * 78, flush=True)

        by_name = {nm: cert for nm, _, cert in cases}
        tampers = []

        # 1. Tamper LP OPTIMAL: falsify objective to 0
        c_lp_good = by_name["LP01_Optimal"]
        c_lp_bad = deepcopy(c_lp_good)
        c_lp_bad["witness"]["objective"] = "0"
        obj_lp_tok = cert_to_lean_source(c_lp_good, module_ns="TmpLP", thm_name="t")[0]
        # Extract exact `obj := ...` line
        lp_obj_line = next(ln.strip() for ln in obj_lp_tok.splitlines() if ln.strip().startswith("obj := "))
        lp_obj_val = lp_obj_line[len("obj := "):].rstrip(",")
        tampers.append((
            "Tamper_LP_FalseObj",
            c_lp_good,
            c_lp_bad,
            [(f"obj := {lp_obj_val}", "obj := Q.zero"), (f"ofQ ({lp_obj_val})", "ofQ (Q.zero)")],
        ))

        # 2. Tamper QP OPTIMAL (subLdl): falsify objective to 0
        c_qp_good = by_name["QP03_OptimalSubLdl"]
        c_qp_bad = deepcopy(c_qp_good)
        c_qp_bad["witness"]["objective"] = "0"
        qp_src = cert_to_lean_source(c_qp_good, module_ns="TmpQP", thm_name="t")[0]
        qp_obj_line = next(ln.strip() for ln in qp_src.splitlines() if ln.strip().startswith("obj := "))
        qp_obj_val = qp_obj_line[len("obj := "):].rstrip(",")
        tampers.append((
            "Tamper_QP_FalseObj",
            c_qp_good,
            c_qp_bad,
            [(f"obj := {qp_obj_val}", "obj := Q.zero"), (f"ofQ ({qp_obj_val})", "ofQ (Q.zero)")],
        ))

        # 3. Tamper SOCP OPTIMAL: falsify dual lower bound dObj to 999
        c_socp_good = by_name["SOCP01_OptimalMixed"]
        c_socp_bad = deepcopy(c_socp_good)
        c_socp_bad["witness"]["dual_objective"] = "999"
        socp_src = cert_to_lean_source(c_socp_good, module_ns="TmpSOCP", thm_name="t")[0]
        socp_dobj_line = next(ln.strip() for ln in socp_src.splitlines() if ln.strip().startswith("dObj := "))
        socp_dobj_val = socp_dobj_line[len("dObj := "):].rstrip(",")
        tampers.append((
            "Tamper_SOCP_FalseDualObj",
            c_socp_good,
            c_socp_bad,
            [(f"dObj := {socp_dobj_val}", "dObj := (Q.ofInt 999)"), (f"ofQ ({socp_dobj_val})", "ofQ ((Q.ofInt 999))"), (f"ofQ (K := K) ({socp_dobj_val})", "ofQ (K := K) ((Q.ofInt 999))")],
        ))

        for label, good_cert, bad_cert, repls in tampers:
            ok_py, _ = verify_certificate_dict(bad_cert)
            assert not ok_py, f"Python verifier unexpectedly accepted {label}!"
            src_good, _, _ = cert_to_lean_source(good_cert, module_ns=label, thm_name="tampered_thm", verify_first=True)
            src_bad = src_good
            for find_tok, repl_tok in repls:
                assert find_tok in src_bad, f"Could not find `{find_tok}` in generated Lean for {label}"
                src_bad = src_bad.replace(find_tok, repl_tok)
            p_chk = subprocess.run(
                [lake, "-d", str(LEAN_ROOT), "env", "lean", "--stdin"],
                input=src_bad,
                capture_output=True,
                text=True,
            )
            assert p_chk.returncode != 0, f"Lean 4 kernel unexpectedly accepted {label}!"
            err = (p_chk.stdout or "") + "\n" + (p_chk.stderr or "")
            assert (
                "Tactic `decide` proved that the proposition" in err
                or "tactic 'decide' failed" in err
            ), f"Expected semantic `decide` rejection for {label}, got:\n{err}"
            print(f"  [REJECTED] {label:30s} | Python: FAIL | Lean 4 kernel: FAIL (decide proved false)", flush=True)

        dt_total = time.perf_counter() - t0
        print("\n" + "=" * 78, flush=True)
        print(f"  ALL 12/12 LP+QP+SOCP KERNEL PROOFS + leanchecker + 3/3 TAMPERS PASSED ({dt_total:.2f}s)!", flush=True)
        print("=" * 78, flush=True)
        return 0
    finally:
        # Clean up temporary generated Lean test modules & compiled .olean caches
        import shutil
        if master_lean.exists():
            master_lean.unlink()
        if tmp_dir.exists():
            shutil.rmtree(tmp_dir, ignore_errors=True)
        for sub in (
            LEAN_ROOT / ".lake" / "build" / "lib" / "lean" / "Certs" / "TmpAll7",
            LEAN_ROOT / ".lake" / "build" / "ir" / "Certs" / "TmpAll7",
        ):
            if sub.exists():
                shutil.rmtree(sub, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
