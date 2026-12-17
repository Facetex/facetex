"""End-to-end verification suite for `facetex.cvxpy_adapter` across LP, QP, SOCP, and SDP."""
import json
import os
import sys
import tempfile
import cvxpy as cp
import numpy as np
import facetex as fx

fx.register_cvxpy_solver()


def _check_cert_scope(cert_path: str, expected_class: str):
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    meta = cert.get("metadata", {})
    assert meta.get("scope") == "cvxpy_canonical_problem", f"Bad cert scope: {meta}"
    assert meta.get("canonical_float64_mode") == "exact_dyadic", f"Bad float64 mode: {meta}"
    assert meta.get("problem_class") == expected_class, f"Bad problem_class: {meta}"
    ok, msg = fx.verify_certificate_file(cert_path)
    assert ok, msg
    return msg


def _check_close(name, p_fx, p_ref, tol=1e-5):
    assert p_fx.status == cp.OPTIMAL, f"{name}: expected OPTIMAL, got {p_fx.status}"
    assert p_ref.status == cp.OPTIMAL, f"{name}: ref status={p_ref.status}"
    diff_val = abs(p_fx.value - p_ref.value) / max(1.0, abs(p_ref.value))
    assert diff_val <= tol, f"{name}: obj mismatch fx={p_fx.value} ref={p_ref.value} rel={diff_val:.2e}"
    # Verify dual values match sign and magnitude!
    max_dual_err = 0.0
    for c_fx, c_ref in zip(p_fx.constraints, p_ref.constraints):
        if c_fx.dual_value is not None and c_ref.dual_value is not None:
            d1 = np.asarray(c_fx.dual_value, dtype=float)
            d2 = np.asarray(c_ref.dual_value, dtype=float)
            err = float(np.max(np.abs(d1 - d2))) / max(1.0, float(np.max(np.abs(d2))))
            max_dual_err = max(max_dual_err, err)
    assert max_dual_err <= 1e-4, f"{name}: dual mismatch max_rel={max_dual_err:.2e}"
    extra = p_fx.solver_stats.extra_stats if p_fx.solver_stats else {}
    assert extra.get("cert_scope") == "cvxpy_canonical_problem", f"{name}: missing cert_scope in {extra}"
    assert extra.get("canonical_float64_mode") == "exact_dyadic", f"{name}: missing float64 mode in {extra}"
    print(
        f"  [PASS] {name:26s} | obj={p_fx.value:11.6f} (rel={diff_val:.1e}, dual_rel={max_dual_err:.1e}) "
        f"| exact={extra.get('certified_exact')} shifted={extra.get('certified_shifted_psd', False)} "
        f"| {1000*p_fx.solver_stats.solve_time:6.1f} ms"
    )


def main():
    print("=== FacetEx CVXPY Adapter Verification Suite (LP / QP / SOCP / SDP) ===")
    with tempfile.TemporaryDirectory() as td:
        # 1. LP with eq, ineq, box bounds + SHA-256 cert export + canonical scope metadata
        rng = np.random.default_rng(42)
        c = rng.uniform(1, 5, size=12)
        A = rng.uniform(0, 1, size=(5, 12))
        x_feas = rng.uniform(0.5, 1.5, size=12)
        ax_f = A @ x_feas
        b_lo = np.maximum(0.1, ax_f - 0.5)
        b_hi = ax_f + 1.5
        s_tot = float(np.sum(x_feas))
        x1 = cp.Variable(12, nonneg=True)
        p1_fx = cp.Problem(cp.Minimize(c @ x1), [A @ x1 >= b_lo, A @ x1 <= b_hi, cp.sum(x1) == s_tot, x1 <= 4])
        x2 = cp.Variable(12, nonneg=True)
        p1_cl = cp.Problem(cp.Minimize(c @ x2), [A @ x2 >= b_lo, A @ x2 <= b_hi, cp.sum(x2) == s_tot, x2 <= 4])
        lp_cert = os.path.join(td, "lp.fxcert.json")
        p1_fx.solve(solver="FACETEX", cert_path=lp_cert)
        p1_cl.solve(solver="CLARABEL")
        _check_close("1. Bounded LP + Cert", p1_fx, p1_cl)
        assert p1_fx.solver_stats.extra_stats["certified_exact"] is True
        msg = _check_cert_scope(lp_cert, "LP")
        print(f"         LP cert verified: {msg}")

        # 1b. Dyadic consistency check across box-lifted bound (x <= 0.1) and multi-nnz row (x + y >= 0.1)
        xd = cp.Variable(2, nonneg=True)
        p_dy = cp.Problem(cp.Minimize(xd[0] + 2 * xd[1]), [xd[0] <= 0.1, xd[0] + xd[1] >= 0.1, xd[1] == 0])
        p_dy.solve(solver="FACETEX")
        assert p_dy.status == cp.OPTIMAL, f"Dyadic consistency failed: {p_dy.status}"
        assert p_dy.solver_stats.extra_stats["certified_exact"] is True
        print("  [PASS] 1b. Dyadic Bound Consistency | x <= 0.1 & x + y >= 0.1 (y=0) exact OPTIMAL")

        # 2. Convex QP (portfolio) + SHA-256 cert export
        n = 25
        mu = rng.standard_normal(n) * 0.05
        F = rng.standard_normal((n, 6)) * 0.1
        w1 = cp.Variable(n)
        p2_fx = cp.Problem(cp.Minimize(-mu @ w1 + cp.sum_squares(F.T @ w1)), [cp.sum(w1) == 1, w1 >= 0, w1 <= 0.25])
        w2 = cp.Variable(n)
        p2_cl = cp.Problem(cp.Minimize(-mu @ w2 + cp.sum_squares(F.T @ w2)), [cp.sum(w2) == 1, w2 >= 0, w2 <= 0.25])
        qp_cert = os.path.join(td, "qp.fxcert.json")
        p2_fx.solve(solver="FACETEX", cert_path=qp_cert)
        p2_cl.solve(solver="CLARABEL")
        _check_close("2. Convex QP + Cert", p2_fx, p2_cl)
        assert p2_fx.solver_stats.extra_stats["certified_exact"] is True
        msg = _check_cert_scope(qp_cert, "QP")
        print(f"         QP cert verified: {msg}")

        # 3. SOCP (robust portfolio with equality + nonneg + 2 SOC cones!) + SHA-256 cert export
        y1 = cp.Variable(15)
        mu_s = rng.standard_normal(15) * 0.05
        F_s = rng.standard_normal((15, 5)) * 0.1
        p3_fx = cp.Problem(cp.Maximize(mu_s @ y1), [cp.sum(y1) == 1, y1 >= 0, cp.norm2(F_s.T @ y1) <= 0.25, mu_s @ y1 - 0.05 * cp.norm2(y1) >= -0.05])
        y2 = cp.Variable(15)
        p3_cl = cp.Problem(cp.Maximize(mu_s @ y2), [cp.sum(y2) == 1, y2 >= 0, cp.norm2(F_s.T @ y2) <= 0.25, mu_s @ y2 - 0.05 * cp.norm2(y2) >= -0.05])
        socp_cert = os.path.join(td, "socp.fxcert.json")
        p3_fx.solve(solver="FACETEX", cert_path=socp_cert)
        p3_cl.solve(solver="CLARABEL")
        _check_close("3. Multi-Cone SOCP+Cert", p3_fx, p3_cl)
        assert p3_fx.solver_stats.extra_stats["certified_exact"] is True
        msg = _check_cert_scope(socp_cert, "SOCP")
        print(f"         SOCP cert verified: {msg}")

        # 4a. Small pure-LMI SDP standalone exact mode (no Clarabel!) + auto-routing on cert_path
        t_v = cp.Variable()
        C0 = np.array([[2.0, 1.0, 0.5], [1.0, 3.0, 0.2], [0.5, 0.2, 2.5]])
        p4a_fx = cp.Problem(cp.Maximize(t_v), [C0 - t_v * np.eye(3) >> 0])
        t_v2 = cp.Variable()
        p4a_cl = cp.Problem(cp.Maximize(t_v2), [C0 - t_v2 * np.eye(3) >> 0])
        sdp_cert = os.path.join(td, "sdp.fxcert.json")
        p4a_fx.solve(solver="FACETEX", fx_mode="exact", cert_path=sdp_cert)
        p4a_cl.solve(solver="CLARABEL")
        _check_close("4a. SDP Standalone Exact", p4a_fx, p4a_cl)
        assert p4a_fx.solver_stats.extra_stats["certified_exact"] is True
        assert p4a_fx.solver_stats.extra_stats["max_psd_shift"] == 0.0
        msg = _check_cert_scope(sdp_cert, "SDP")
        print(f"         SDP cert verified: {msg}")

        # Also verify pure-LMI SDP with default fx_mode="hybrid" + cert_path auto-routes to standalone exact!
        sdp_cert_auto = os.path.join(td, "sdp_auto.fxcert.json")
        t_v3 = cp.Variable()
        p4a_auto = cp.Problem(cp.Maximize(t_v3), [C0 - t_v3 * np.eye(3) >> 0])
        p4a_auto.solve(solver="FACETEX", cert_path=sdp_cert_auto)
        _check_close("4a2. SDP Auto-Cert Route", p4a_auto, p4a_cl)
        assert p4a_auto.solver_stats.extra_stats["certified_exact"] is True
        _check_cert_scope(sdp_cert_auto, "SDP")

        # 4b. 15x15 Max-Cut SDP (boundary SDP -> hybrid congruence shift honesty + strict_exact guard!)
        W = rng.uniform(0, 1, size=(15, 15))
        W = 0.5 * (W + W.T); np.fill_diagonal(W, 0.0)
        L = np.diag(W.sum(axis=1)) - W
        X1 = cp.Variable((15, 15), symmetric=True)
        p4b_fx = cp.Problem(cp.Maximize(0.25 * cp.trace(L @ X1)), [cp.diag(X1) == 1, X1 >> 0])
        X2 = cp.Variable((15, 15), symmetric=True)
        p4b_cl = cp.Problem(cp.Maximize(0.25 * cp.trace(L @ X2)), [cp.diag(X2) == 1, X2 >> 0])
        p4b_fx.solve(solver="FACETEX")
        p4b_cl.solve(solver="CLARABEL")
        _check_close("4b. Max-Cut SDP (15x15)", p4b_fx, p4b_cl)
        ex4b = p4b_fx.solver_stats.extra_stats
        if ex4b["max_psd_shift"] > 0.0:
            assert ex4b["certified_exact"] is False, "Must NEVER report certified_exact=True when shift > 0!"
            assert ex4b["certified_shifted_psd"] is True
            assert ex4b["cert_method"] == "shifted_rational_psd_congruence"
            # Verify strict_exact=True downgrades shifted boundary SDP to OPTIMAL_INACCURATE
            X1s = cp.Variable((15, 15), symmetric=True)
            p4b_strict = cp.Problem(cp.Maximize(0.25 * cp.trace(L @ X1s)), [cp.diag(X1s) == 1, X1s >> 0])
            p4b_strict.solve(solver="FACETEX", strict_exact=True)
            assert p4b_strict.status == cp.OPTIMAL_INACCURATE, f"Expected OPTIMAL_INACCURATE, got {p4b_strict.status}"
            print(f"  [PASS] 4b2. Shifted-SDP Honesty   | shift={ex4b['max_psd_shift']:.2e}, strict_exact -> OPTIMAL_INACCURATE")
        else:
            assert ex4b["certified_exact"] is True

        # 4c. Hybrid SDP cert_path must raise ValueError instead of silently writing nothing
        X1c = cp.Variable((15, 15), symmetric=True)
        p4c = cp.Problem(cp.Maximize(0.25 * cp.trace(L @ X1c)), [cp.diag(X1c) == 1, X1c >> 0])
        raised_val_err = False
        try:
            p4c.solve(solver="FACETEX", cert_path=os.path.join(td, "should_fail.fxcert.json"))
        except ValueError as e:
            raised_val_err = "pure-LMI" in str(e)
        assert raised_val_err, "Expected clear ValueError when cert_path passed on equality-constrained SDP"
        print("  [PASS] 4c. Hybrid cert_path Guard | raised clear ValueError (no silent drop)")

        # 4d. Standalone fx_mode="exact" on equality-constrained SDP must NOT silently call Clarabel
        X1e = cp.Variable((4, 4), symmetric=True)
        p4d = cp.Problem(cp.Maximize(cp.trace(X1e)), [cp.diag(X1e) == 1, X1e >> 0])
        got_solver_err = False
        try:
            p4d.solve(solver="FACETEX", fx_mode="exact")
        except cp.SolverError:
            got_solver_err = True
        assert got_solver_err or p4d.status == cp.SOLVER_ERROR, f"Expected SOLVER_ERROR, got {p4d.status}"
        print("  [PASS] 4d. Exact-Mode SDP Guard   | rejected unsupported eq-SDP cleanly (no silent Clarabel)")

        # 5. Optional clarabel absence fallback: pure-LMI SDP still succeeds standalone!
        saved_clarabel = sys.modules.get("clarabel", None)
        sys.modules["clarabel"] = None
        try:
            t_fb = cp.Variable()
            p5_fb = cp.Problem(cp.Maximize(t_fb), [C0 - t_fb * np.eye(3) >> 0])
            p5_fb.solve(solver="FACETEX")
            _check_close("5. Pure-LMI No-Clarabel", p5_fb, p4a_cl)
            assert p5_fb.solver_stats.extra_stats["certified_exact"] is True
            assert p5_fb.solver_stats.extra_stats["cert_method"] == "standalone_sdp_ldl"
        finally:
            if saved_clarabel is None:
                sys.modules.pop("clarabel", None)
            else:
                sys.modules["clarabel"] = saved_clarabel

    print("ALL CVXPY ADAPTER VERIFICATION TESTS PASSED (100% HONEST & EXACT VERIFIED)!")


if __name__ == "__main__":
    main()
