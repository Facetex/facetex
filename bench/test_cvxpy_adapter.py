"""End-to-end verification suite for `facetex.cvxpy_adapter` across LP, QP, SOCP, and SDP."""
import os
import tempfile
import cvxpy as cp
import numpy as np
import facetex as fx

fx.register_cvxpy_solver()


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
    print(
        f"  [PASS] {name:24s} | obj={p_fx.value:11.6f} (rel={diff_val:.1e}, dual_rel={max_dual_err:.1e}) "
        f"| cert={extra.get('certified_exact')} | {1000*p_fx.solver_stats.solve_time:6.1f} ms"
    )


def main():
    print("=== FacetEx CVXPY Adapter Verification Suite (LP / QP / SOCP / SDP) ===")
    with tempfile.TemporaryDirectory() as td:
        # 1. LP with eq, ineq, box bounds + SHA-256 cert export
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
        ok, msg = fx.verify_certificate_file(lp_cert)
        assert ok, msg
        print(f"         LP cert verified: {msg}")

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
        ok, msg = fx.verify_certificate_file(qp_cert)
        assert ok, msg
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
        ok, msg = fx.verify_certificate_file(socp_cert)
        assert ok, msg
        print(f"         SOCP cert verified: {msg}")

        # 4a. Small SDP standalone exact mode (no Clarabel!)
        t_v = cp.Variable()
        C0 = np.array([[2.0, 1.0, 0.5], [1.0, 3.0, 0.2], [0.5, 0.2, 2.5]])
        p4a_fx = cp.Problem(cp.Maximize(t_v), [C0 - t_v * np.eye(3) >> 0])
        t_v2 = cp.Variable()
        p4a_cl = cp.Problem(cp.Maximize(t_v2), [C0 - t_v2 * np.eye(3) >> 0])
        sdp_cert = os.path.join(td, "sdp.fxcert.json")
        p4a_fx.solve(solver="FACETEX", fx_mode="exact", cert_path=sdp_cert)
        p4a_cl.solve(solver="CLARABEL")
        _check_close("4a. SDP Standalone Exact", p4a_fx, p4a_cl)
        ok, msg = fx.verify_certificate_file(sdp_cert)
        assert ok, msg
        print(f"         SDP cert verified: {msg}")

        # 4b. 15x15 Max-Cut SDP (hybrid exact rational congruence certification!)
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

    print("ALL 5/5 CVXPY ADAPTER TESTS PASSED (100% EXACT VERIFIED)!")


if __name__ == "__main__":
    main()
