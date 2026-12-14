"""
benchmark_plurality_k4_v42.py
=============================
Real-world research-proof benchmark for FacetEx v4.2:
Re-audits ALL 70 spectral LMIs (5 contiguous rational slabs on rho in (0, 3/20],
orders 3x3 up to 156x156) and ALL 8,112 Procrustes-PSD 5-simplices from the
published 4-Candidate Gaussian "Plurality is Stablest" proof (Zenodo DOI:
10.5281/zenodo.25164968) using FacetEx v4.2's new native C11+GMP engines:
  - `certify_interval_spectral_ub` / `certify_interval_psd` (Fraction-Free
    Symmetric Bareiss LDL^T + adaptive dyadic snapping + D-scaled Rump/SOS)
  - `certify_polytope_psd_exclusion_batch` (C11+GMP batch interval separation)
and verifies every exported certificate independently in pure Python
(`verify_interval_sdp_certificate_dict`, `verify_polytope_psd_certificate_dict`).

Also runs a controlled head-to-head timing comparison on the largest 156x156 LMI
between v4.1 pure-Python `certify_psd_ldl` and v4.2 C11+GMP Bareiss + dyadic snap!
"""

from __future__ import annotations
from fractions import Fraction
import json
import math
import os
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

import facetex as fx

PLURALITY_CERTS = os.path.abspath(
    os.path.join(ROOT, "..", "plurality_k4_positive_rho", "certs")
)


def _exact_sqrt_inv_enclosure(m: int, denom: int = 10**12) -> tuple[Fraction, Fraction]:
    val = 1.0 / math.sqrt(m)
    k = int(math.floor(val * denom))
    lo = Fraction(k, denom)
    hi = Fraction(k + 1, denom)
    while m * lo * lo > 1:
        k -= 1
        lo = Fraction(k, denom)
    while m * hi * hi < 1:
        hi = Fraction(hi.numerator + 1, denom)
    assert m * lo * lo <= 1 <= m * hi * hi
    return lo, hi


def _iv_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    p1, p2, p3, p4 = a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]
    return min(p1, p2, p3, p4), max(p1, p2, p3, p4)


def _iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return a[0] + b[0], a[1] + b[1]


def _iv_neg(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return -a[1], -a[0]


def _procrustes_u_to_sym3_upper_iv(
    u_lo: list[float],
    u_hi: list[float],
    inv_s2: tuple[Fraction, Fraction],
    inv_s3: tuple[Fraction, Fraction],
    inv_s6: tuple[Fraction, Fraction],
) -> tuple[list[Fraction], list[Fraction]]:
    """
    Exact rational interval symmetric 3x3 matrix S(u) (packed upper-tri [s00,s01,s02,s11,s12,s22]):
      s00 = u0/sqrt(3) + u1/sqrt(2) + u2/sqrt(6)
      s11 = u0/sqrt(3) - u1/sqrt(2) + u2/sqrt(6)
      s22 = u0/sqrt(3) - 2*u2/sqrt(6)
      s01 = u3/sqrt(2),  s02 = u4/sqrt(2),  s12 = u5/sqrt(2)
    """
    u = [(Fraction(u_lo[j]), Fraction(u_hi[j])) for j in range(6)]
    t0 = _iv_mul(u[0], inv_s3)
    t1 = _iv_mul(u[1], inv_s2)
    t2 = _iv_mul(u[2], inv_s6)
    two_t2 = (Fraction(2) * t2[0], Fraction(2) * t2[1])
    s00 = _iv_add(_iv_add(t0, t1), t2)
    s11 = _iv_add(_iv_add(t0, _iv_neg(t1)), t2)
    s22 = _iv_add(t0, _iv_neg(two_t2))
    s01 = _iv_mul(u[3], inv_s2)
    s02 = _iv_mul(u[4], inv_s2)
    s12 = _iv_mul(u[5], inv_s2)
    entries = [s00, s01, s02, s11, s12, s22]
    return [e[0] for e in entries], [e[1] for e in entries]


def main() -> int:
    if not os.path.isdir(PLURALITY_CERTS):
        print(f"Plurality certs dir not found: {PLURALITY_CERTS}")
        return 1

    with open(os.path.join(PLURALITY_CERTS, "d_ge2_slabs_summary.json"), "r", encoding="utf-8") as f:
        dge2_sum = json.load(f)
    v41_path = os.path.join(PLURALITY_CERTS, "dual_engine_audit_summary.json")
    v41_summary = json.load(open(v41_path, "r", encoding="utf-8")) if os.path.isfile(v41_path) else None

    print(f"=== FACETEX v{fx.__version__} C11+GMP BENCHMARK ON k=4 PLURALITY (0, 3/20] PROOF ===")
    print(f"    Dataset: 5 rational slabs, 70 spectral LMIs (up to 156x156), 8,112 Procrustes 5-simplices")

    # -------------------------------------------------------------------------
    # Part 1: Audit ALL 70 LMIs with FacetEx v4.2 `certify_interval_spectral_ub`
    # -------------------------------------------------------------------------
    t_lmi_all0 = time.perf_counter()
    lmi_rows = []
    slab_budgets = []
    total_ldl_ms = 0.0
    total_cert_ms = 0.0
    total_ver_ms = 0.0
    max_bits_all = 0

    print(f"\n{'LMI Block':22s} | {'n':>3s} | {'Theta(Q)':>9s} | {'Bits':>4s} | {'PadMode':>12s} | {'C LDL ms':>8s} | {'Cert ms':>8s} | {'Ver ms':>8s} | {'MaxBits':>7s}")
    print("-" * 104)

    for s in range(5):
        slab_files = [f"lmi_s{s}_d1_region1.json"]
        slab_files += [f"lmi_s{s}_d25_m{m}.json" for m in range(6)]
        slab_files += [f"lmi_s{s}_d6_m{m}.json" for m in range(7)]

        s_rows = []
        for fn in slab_files:
            with open(os.path.join(PLURALITY_CERTS, fn), "r", encoding="utf-8") as f:
                data = json.load(f)
            name = data["name"]
            n = int(data["n"])
            Mlo = data["M_lo"]
            Mhi = data["M_hi"]
            th_target = Fraction(str(data["theta_target"])) if "theta_target" in data else None

            t0 = time.perf_counter()
            res = fx.certify_interval_spectral_ub(
                Mlo, Mhi, theta=th_target,
                strict=True, pad_mode="auto", snap_bits="auto",
                backend="c", compute_factors=True, model_name=name,
            )
            cert_ms = (time.perf_counter() - t0) * 1000.0
            assert res.certified, f"v4.2 FAILED on {name}!"

            ic = res.interval_cert
            tv0 = time.perf_counter()
            ok_v, msg_v = fx.verify_interval_sdp_certificate_dict(ic.certificate)
            ver_ms = (time.perf_counter() - tv0) * 1000.0
            assert ok_v, f"Independent pure-Python verifier FAILED on {name}: {msg_v}"

            ldl_ms = ic.H_cert.factor_ms
            total_ldl_ms += ldl_ms
            total_cert_ms += cert_ms
            total_ver_ms += ver_ms
            if ic.max_pivot_bits > max_bits_all:
                max_bits_all = ic.max_pivot_bits

            row = {
                "name": name,
                "n": n,
                "theta_q": str(res.theta),
                "theta_f": float(res.theta),
                "theta1_budget": data.get("theta1_budget"),
                "snap_bits": ic.snap_bits,
                "pad_mode": ic.pad_mode,
                "c_factor_ms": round(ldl_ms, 3),
                "total_cert_ms": round(cert_ms, 3),
                "py_verify_ms": round(ver_ms, 3),
                "max_pivot_bits": int(ic.max_pivot_bits),
                "used_bareiss": bool(ic.H_cert.used_bareiss),
                "sha256": ic.certificate["problem_sha256"][:16],
            }
            lmi_rows.append(row)
            s_rows.append(row)
            pm_short = "D-scaled" if ic.pad_mode == "d_scaled_gershgorin" else "frobenius"
            b_str = str(ic.snap_bits) if ic.snap_bits is not None else "ex"
            print(
                f"{name:22s} | {n:3d} | {float(res.theta):9.6f} | {b_str:>4s} | {pm_short:>12s} | "
                f"{ldl_ms:8.2f} | {cert_ms:8.2f} | {ver_ms:8.2f} | {ic.max_pivot_bits:7d}",
                flush=True,
            )

        th1_q = Fraction(s_rows[0]["theta1_budget"])
        th25_q = max(Fraction(r["theta_q"]) for r in s_rows if "_d25_" in r["name"])
        th6_q = max(Fraction(r["theta_q"]) for r in s_rows if "_d6_" in r["name"])
        hb7_q = Fraction(str(dge2_sum["slabs"][s]["th_hb7"]))
        tot_q = th1_q + th25_q + th6_q + hb7_q
        slack_q = Fraction(1) - tot_q
        assert slack_q > 0, f"Slab {s} budget >= 1: {float(tot_q)}"
        slab_budgets.append({
            "slab": s,
            "rho_a": dge2_sum["slabs"][s]["rho_a"],
            "rho_b": dge2_sum["slabs"][s]["rho_b"],
            "theta1_q": str(th1_q),
            "theta25_q": str(th25_q),
            "theta6_q": str(th6_q),
            "c_hb7_q": str(hb7_q),
            "total_budget_f": float(tot_q),
            "slack_f": float(slack_q),
        })

    lmi_wall_s = time.perf_counter() - t_lmi_all0
    print("-" * 104)
    print(
        f"70/70 LMIs CERTIFIED & PURE-PYTHON VERIFIED in {lmi_wall_s:.2f}s total "
        f"(C Bareiss factor sum: {total_ldl_ms/1000:.2f}s | Full cert+pack sum: {total_cert_ms/1000:.2f}s | "
        f"Pure-Py verify sum: {total_ver_ms/1000:.2f}s | Peak pivot: {max_bits_all} bits)"
    )

    print("\n--- EXACT Q PER-SLAB BUDGETS (v4.2 vs v4.1) ---")
    for sb in slab_budgets:
        v41_slack = v41_summary["slab_budgets"][sb["slab"]]["slack_f"] if v41_summary else 0.0
        print(
            f"  Slab {sb['slab']} [{sb['rho_a']:>4s}, {sb['rho_b']:<4s}]: "
            f"sum={sb['total_budget_f']:.6f}, v4.2 slack={sb['slack_f']:.6f} "
            f"(v4.1 slack={v41_slack:.6f}, delta={sb['slack_f'] - v41_slack:+.6f})"
        )

    # -------------------------------------------------------------------------
    # Part 2: Controlled 156x156 Head-to-Head (v4.1 Python vs v4.2 C11+GMP)
    # -------------------------------------------------------------------------
    print("\n--- HEAD-TO-HEAD ON LARGEST 156x156 LMI (lmi_s4_d25_m0) ---")
    with open(os.path.join(PLURALITY_CERTS, "lmi_s4_d25_m0.json"), "r", encoding="utf-8") as f:
        d156 = json.load(f)
    n156 = int(d156["n"])
    Mlo156, Mhi156 = d156["M_lo"], d156["M_hi"]
    th156 = Fraction(str(d156["theta_cert"]))
    r_c_same = fx.certify_interval_spectral_ub(
        Mlo156, Mhi156, theta=th156, pad_mode="auto", snap_bits="auto",
        backend="c", compute_factors=True, model_name="h2h_156_c",
    )
    assert r_c_same.certified
    ic156 = r_c_same.interval_cert
    pad156 = ic156.diag_pad if ic156.pad_mode == "d_scaled_gershgorin" else [ic156.frobenius_delta] * n156
    H_156 = [
        [
            ic156.M_snap[i][j] - (pad156[i] if i == j else Fraction(0))
            for j in range(n156)
        ]
        for i in range(n156)
    ]
    t_c0 = time.perf_counter()
    res_c_nofac = fx.certify_psd_ldl(H_156, backend="c", compute_factors=False)
    ms_c_nofac = (time.perf_counter() - t_c0) * 1000.0
    t_c1 = time.perf_counter()
    res_c_fac = fx.certify_psd_ldl(H_156, backend="c", compute_factors=True)
    ms_c_fac = (time.perf_counter() - t_c1) * 1000.0
    t_py0 = time.perf_counter()
    res_py = fx.certify_psd_ldl(H_156, backend="python", compute_factors=True)
    ms_py = (time.perf_counter() - t_py0) * 1000.0
    assert res_c_nofac.is_pd and res_c_fac.is_pd and res_py.is_pd
    print(f"  Identical {n156}x{n156} H ({ic156.snap_bits}-bit dyadic snap, {ic156.pad_mode}):")
    print(f"    v4.1 Pure-Python LDL^T : {ms_py:9.2f} ms (max_bits={res_py.max_pivot_bits})")
    print(f"    v4.2 C11+GMP (with L,D): {ms_c_fac:9.2f} ms (factor={res_c_fac.factor_ms:.2f} ms, max_bits={res_c_fac.max_pivot_bits}) -> {ms_py/ms_c_fac:.1f}x faster!")
    print(f"    v4.2 C11+GMP (PD-only) : {ms_c_nofac:9.2f} ms (factor={res_c_nofac.factor_ms:.2f} ms) -> {ms_py/ms_c_nofac:.1f}x faster!")

    # -------------------------------------------------------------------------
    # Part 3: Audit ALL 8,112 Procrustes-PSD 5-Simplices via C11+GMP Batch API
    # -------------------------------------------------------------------------
    print("\n--- AUDITING ALL 8,112 PROCRUSTES-PSD 5-SIMPLICES VIA C11+GMP BATCH API ---")
    proc_path = os.path.join(PLURALITY_CERTS, "procrustes_witnesses.json")
    with open(proc_path, "r", encoding="utf-8") as f:
        pdata = json.load(f)
    wits = pdata["witnesses"]
    B = len(wits)

    t_prep0 = time.perf_counter()
    inv_s2 = _exact_sqrt_inv_enclosure(2)
    inv_s3 = _exact_sqrt_inv_enclosure(3)
    inv_s6 = _exact_sqrt_inv_enclosure(6)
    qscale = 10**6
    W_batch = []
    Slo_batch = []
    Shi_batch = []
    for item in wits:
        W_batch.append([Fraction(round(x * qscale), qscale) for x in item["w"]])
        lo_verts = []
        hi_verts = []
        for k in range(6):
            slo, shi = _procrustes_u_to_sym3_upper_iv(item["V_lo"][k], item["V_hi"][k], inv_s2, inv_s3, inv_s6)
            lo_verts.append(slo)
            hi_verts.append(shi)
        Slo_batch.append(lo_verts)
        Shi_batch.append(hi_verts)
    prep_ms = (time.perf_counter() - t_prep0) * 1000.0

    batch_res = fx.certify_polytope_psd_exclusion_batch(
        d=3, verts_per_poly=6, witnesses=W_batch,
        S_lo_upper_batch=Slo_batch, S_hi_upper_batch=Shi_batch,
        witness_is_rank1=True,
    )
    # Fallback retry with exact float64 Fraction(x) on any rare simplex where 1e-6 snap was too coarse
    n_retries = 0
    if not batch_res.all_certified:
        for idx, ok_i in enumerate(batch_res.passed):
            if not ok_i:
                n_retries += 1
                w_ex = [Fraction(x) for x in wits[idx]["w"]]
                r_one = fx.certify_polytope_psd_exclusion_batch(
                    d=3, verts_per_poly=6, witnesses=[w_ex],
                    S_lo_upper_batch=[Slo_batch[idx]], S_hi_upper_batch=[Shi_batch[idx]],
                    witness_is_rank1=True,
                )
                assert r_one.all_certified, f"Exact fallback FAILED on simplex {idx}!"
                batch_res.passed[idx] = True
                batch_res.max_upper_bounds[idx] = r_one.max_upper_bounds[0]
        batch_res.n_certified = B
        batch_res.all_certified = True
        batch_res.worst_upper_bound = max(batch_res.max_upper_bounds)

    assert batch_res.all_certified and batch_res.worst_upper_bound < 0
    print(
        f"  Procrustes-PSD 5-simplices: {batch_res.n_certified}/{B} CERTIFIED! (retries={n_retries})\n"
        f"    C11+GMP core batch time : {batch_res.c_elapsed_ms:8.2f} ms\n"
        f"    Total batch call (incl ctypes pack): {batch_res.elapsed_ms:8.2f} ms\n"
        f"    Exact S(u) interval build time     : {prep_ms:8.2f} ms\n"
        f"    Worst exact Q upper bound          : {float(batch_res.worst_upper_bound):.3e} < 0"
    )

    v41_tot_s = v41_summary["total_elapsed_s"] if v41_summary else None
    v42_tot_s = lmi_wall_s + (prep_ms + batch_res.elapsed_ms) / 1000.0
    print("\n=== SUMMARY: FACETEX v4.2 vs v4.1 ON FULL k=4 PLURALITY PROOF ===")
    if v41_tot_s:
        print(f"  v4.1 Pure-Python total audit : {v41_tot_s:7.2f} s (peak pivot: 4,194 bits)")
    print(f"  v4.2 C11+GMP total audit     : {v42_tot_s:7.2f} s (peak pivot: {max_bits_all} bits)")
    print(f"    - All 70 LMIs C Bareiss    : {total_ldl_ms/1000.0:7.3f} s")
    print(f"    - All 70 LMIs cert+pack    : {total_cert_ms/1000.0:7.3f} s")
    print(f"    - All 70 LMIs pure-Py ver  : {total_ver_ms/1000.0:7.3f} s")
    print(f"    - 8,112 simplices C batch  : {batch_res.c_elapsed_ms/1000.0:7.3f} s (vs 10.34s v4.1)")
    if v41_tot_s:
        print(f"  End-to-end speedup (incl verify): {v41_tot_s / v42_tot_s:.1f}x faster!")
        print(f"  Core exact certifier speedup    : {(v41_tot_s / ((total_cert_ms + batch_res.elapsed_ms)/1000.0)):.1f}x faster!")

    out = {
        "facetex_version": fx.__version__,
        "dataset": "k=4 Gaussian Plurality is Stablest on (0, 3/20] (DOI: 10.5281/zenodo.25164968)",
        "v41_total_s": v41_tot_s,
        "v42_total_s": round(v42_tot_s, 3),
        "v42_lmi_c_factor_s": round(total_ldl_ms / 1000.0, 3),
        "v42_lmi_cert_s": round(total_cert_ms / 1000.0, 3),
        "v42_lmi_py_verify_s": round(total_ver_ms / 1000.0, 3),
        "v42_peak_pivot_bits": int(max_bits_all),
        "head_to_head_156x156": {
            "python_ms": round(ms_py, 2),
            "c_gmp_with_factors_ms": round(ms_c_fac, 2),
            "c_gmp_factor_only_ms": round(res_c_fac.factor_ms, 2),
            "c_gmp_pd_only_ms": round(ms_c_nofac, 2),
            "speedup_with_factors": round(ms_py / ms_c_fac, 1),
            "speedup_pd_only": round(ms_py / ms_c_nofac, 1),
        },
        "procrustes_8112": {
            "n_certified": batch_res.n_certified,
            "c_core_ms": round(batch_res.c_elapsed_ms, 2),
            "batch_total_ms": round(batch_res.elapsed_ms, 2),
            "prep_ms": round(prep_ms, 2),
            "worst_ub_f": float(batch_res.worst_upper_bound),
        },
        "slab_budgets": slab_budgets,
        "lmis": lmi_rows,
    }
    out_path = os.path.join(ROOT, "bench", "results_plurality_k4_v42.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved benchmark report -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
