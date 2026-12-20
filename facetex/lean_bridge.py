"""
FacetEx Lean 4 Kernel Proof Bridge (`facetex.lean_bridge`)
==========================================================
Compiles ANY of the 9 zero-trust `.fxcert.json` certificate formats:
  1. `FacetEx-Cert-v1`             (Exact Bounded LP: OPTIMAL / INFEASIBLE / UNBOUNDED)
  2. `FacetEx-QP-Cert-v1`          (Exact Convex QP: OPTIMAL / INFEASIBLE / UNBOUNDED)
  3. `FacetEx-SOCP-Cert-v1`        (Exact Zero-Sqrt SOCP: OPTIMAL / INFEASIBLE)
  4. `FacetEx-SDP-Cert-v1`         (Exact SDP Dual Bound / Optimal / Pataki FR)
  5. `FacetEx-SOS-Cert-v1`         (Exact Multivariate Polynomial Sum-of-Squares)
  6. `FacetEx-IntervalSDP-Cert-v1` (Continuous-Parameter Interval-Matrix PD / PSD)
  7. `FacetEx-PolytopePSD-Cert-v1` (Convex-Hull Polytope PSD-Exclusion)
  8. `FacetEx-Hybrid-ModP-Cert-v1` (Coupled `LP / SOS |><| Mod-p` Infeasibility)
  9. `FacetEx-ILP-Cert-v1`         (Exact 0-1 Binary / Mixed-Binary ILP Branch-and-Cut)

into a human-readable, zero-obfuscation Lean 4 theorem module proved purely inside
Lean 4's trusted kernel (ZERO `sorry`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`),
and independently audits the compiled `.olean` with:
  1. Pure-Python SHA-256 & rational check (`facetex.verify`),
  2. Lean 4 kernel compilation (`lake build` / `lake env lean`),
  3. Strict `#print axioms` gate (only `{propext, Classical.choice, Quot.sound}` allowed),
  4. Independent kernel replay via `leanchecker`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
from math import lcm
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from typing import List, Optional, Tuple

from .verify import verify_certificate_dict


LEAN_ROOT = Path(__file__).resolve().parent.parent / "lean"
FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
ALLOWED_STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _q(val) -> Fraction:
    return val if isinstance(val, Fraction) else Fraction(val)


def _fmt_q(val: Fraction) -> str:
    f = _q(val)
    if f.numerator == 0:
        return "Q.zero"
    if f.denominator == 1:
        if f.numerator == 1:
            return "Q.one"
        if f.numerator == 2:
            return "Q.two"
        return f"(Q.ofInt ({f.numerator}))" if f.numerator < 0 else f"(Q.ofInt {f.numerator})"
    num_s = f"({f.numerator})" if f.numerator < 0 else f"{f.numerator}"
    return f"(Q.ofFrac {num_s} {f.denominator})"


def _fmt_list(items: List[str], multiline: bool = False, indent: int = 2) -> str:
    if not items:
        return "[]"
    if not multiline:
        return "[" + ", ".join(items) + "]"
    pad = " " * indent
    return "[\n" + ",\n".join(f"{pad}{x}" for x in items) + "\n" + (" " * max(0, indent - 2)) + "]"


def _fmt_mat_q(M: List[List[Fraction]], indent: int = 4) -> str:
    rows = [_fmt_list([_fmt_q(v) for v in row]) for row in M]
    return _fmt_list(rows, multiline=True, indent=indent)


def _needs_steps(terms: List[Fraction], threshold_bits: int = 96) -> bool:
    """Decide whether to emit zero-GCD reduced partial sums to avoid denominator growth."""
    total_bits = 0
    nonzero_den = 0
    for t in terms:
        if t.denominator > 1:
            nonzero_den += 1
            total_bits += t.denominator.bit_length()
    return nonzero_den >= 2 and total_bits > threshold_bits


def _make_sum_witness(terms: List[Fraction], force_steps: bool = False) -> str:
    if not force_steps and not _needs_steps(terms):
        return "SumWitness.direct"
    acc = Fraction(0)
    steps: List[str] = []
    for t in terms:
        acc += t
        steps.append(_fmt_q(acc))
    return f"(SumWitness.steps {_fmt_list(steps)})"


def _unpack_upper_q(arr: List[str], n: int) -> List[List[Fraction]]:
    M = [[Fraction(0)] * n for _ in range(n)]
    idx = 0
    for i in range(n):
        for j in range(i, n):
            v = _q(arr[idx])
            M[i][j] = M[j][i] = v
            idx += 1
    return M


def _unpack_ldl_L(ldl: dict, n: int) -> List[List[Fraction]]:
    if "L_lower" in ldl:
        L_low = ldl["L_lower"]
        L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        off = 0
        for i in range(n):
            for j in range(i):
                L[i][j] = _q(L_low[off + j])
            off += i
        return L
    return [[_q(v) for v in row] for row in ldl["L"]]


def _emit_ldl_cert(
    ldl: dict,
    M: List[List[Fraction]],
    indent: int = 2,
    prefix: Optional[str] = None,
) -> Tuple[List[str], str]:
    """Emit helper top-level defs (to keep AST depth small) + LDLCert literal."""
    D = [_q(v) for v in ldl["D"]]
    n = len(D)
    perm = [int(p) for p in ldl["perm"]]
    perm_inv = [0] * n
    for i, p in enumerate(perm):
        perm_inv[p] = i
    L = _unpack_ldl_L(ldl, n)

    max_den_bits = max(
        [d.denominator.bit_length() for d in D]
        + [L[i][j].denominator.bit_length() for i in range(n) for j in range(n)],
        default=1,
    )
    use_ld = max_den_bits > 48
    ld_mat = [[L[i][t] * D[t] for t in range(n)] for i in range(n)]

    entry_sums: Optional[List[List[str]]] = None
    need_entry_sums = use_ld
    if not need_entry_sums:
        for i in range(n):
            for j in range(n):
                terms = [ld_mat[i][t] * L[j][t] for t in range(n)]
                if _needs_steps(terms):
                    need_entry_sums = True
                    break
            if need_entry_sums:
                break

    if need_entry_sums:
        entry_sums = []
        for i in range(n):
            row_w: List[str] = []
            for j in range(n):
                terms = [ld_mat[i][t] * L[j][t] for t in range(n)]
                row_w.append(_make_sum_witness(terms))
            entry_sums.append(row_w)

    helper_defs: List[str] = []
    if prefix is not None:
        l_rows = []
        for i in range(n):
            rname = f"{prefix}_L_{i}"
            helper_defs.append(f"def {rname} : List Q := {_fmt_list([_fmt_q(v) for v in L[i]])}")
            l_rows.append(rname)
        L_expr = _fmt_list(l_rows)
        if use_ld:
            ld_rows = []
            for i in range(n):
                rname = f"{prefix}_LD_{i}"
                helper_defs.append(f"def {rname} : List Q := {_fmt_list([_fmt_q(v) for v in ld_mat[i]])}")
                ld_rows.append(rname)
            LD_expr = f"some {_fmt_list(ld_rows)}"
        else:
            LD_expr = "none"
        if entry_sums is not None:
            es_rows = []
            for i in range(n):
                rname = f"{prefix}_ES_{i}"
                helper_defs.append(f"def {rname} : List SumWitness := {_fmt_list(entry_sums[i])}")
                es_rows.append(rname)
            ES_expr = f"some {_fmt_list(es_rows)}"
        else:
            ES_expr = "none"
    else:
        L_expr = _fmt_mat_q(L, indent=indent + 4)
        LD_expr = f"some {_fmt_mat_q(ld_mat, indent=indent + 4)}" if use_ld else "none"
        if entry_sums is not None:
            ES_expr = f"some {_fmt_list([_fmt_list(r) for r in entry_sums], multiline=True, indent=indent + 4)}"
        else:
            ES_expr = "none"

    pad = " " * indent
    lines = [
        "{",
        f"{pad}  perm := {_fmt_list([str(p) for p in perm])},",
        f"{pad}  permInv := {_fmt_list([str(p) for p in perm_inv])},",
        f"{pad}  L := {L_expr},",
        f"{pad}  D := {_fmt_list([_fmt_q(d) for d in D])},",
        f"{pad}  LD := {LD_expr},",
        f"{pad}  entrySum := {ES_expr}",
        f"{pad}}}",
    ]
    return helper_defs, "\n".join(lines)


def _sanitize_ident(name: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not s or s[0].isdigit():
        s = "cert_" + s
    return s


def _invert_unit_lower_tri(L: List[List[Fraction]]) -> List[List[Fraction]]:
    """Exact rational inverse of unit lower-triangular matrix L."""
    n = len(L)
    Linv = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            s = Fraction(0)
            for k in range(j, i):
                s += L[i][k] * Linv[k][j]
            Linv[i][j] = -s
    return Linv


def _mat_mul_q(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    m = len(A)
    k = len(A[0]) if m else 0
    n = len(B[0]) if B else 0
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a != 0:
                for j in range(n):
                    out[i][j] += a * B[t][j]
    return out


def _mat_T_q(A: List[List[Fraction]]) -> List[List[Fraction]]:
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def _generate_sos_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    d = len(prob["var_names"])
    zero_mon = [0] * d

    target_terms: List[Tuple[List[int], Fraction]] = [
        ([int(e) for e in mon], _q(val)) for mon, val in prob["terms"]
    ]
    lower_bound = _q(w["lower_bound"])
    sos_terms_data: List[Tuple[Fraction, List[Tuple[List[int], Fraction]]]] = []
    for t in w["sos_terms"]:
        dk = _q(t["weight"])
        qk = [([int(e) for e in mon], _q(val)) for mon, val in t["poly"]]
        sos_terms_data.append((dk, qk))

    # Mirror SOSCert.expandFull exactly to collect per-monomial term lists
    expanded: List[Tuple[List[int], Fraction]] = [(zero_mon, lower_bound)]
    for dk, qk in sos_terms_data:
        for ma, ca in qk:
            for mb, cb in qk:
                m_ab = [a + b for a, b in zip(ma, mb)]
                expanded.append((m_ab, dk * (ca * cb)))

    mon_set = sorted({tuple(m) for m, _ in target_terms} | {tuple(m) for m, _ in expanded})
    monomials = [list(m) for m in mon_set]

    coeff_checks: List[str] = []
    for m in monomials:
        t_list = [c for mon, c in target_terms if mon == m]
        e_list = [c for mon, c in expanded if mon == m]
        c_tgt = sum(t_list, Fraction(0))
        c_exp = sum(e_list, Fraction(0))
        if c_tgt != c_exp:
            raise ValueError(f"SOS mismatch at monomial {m}: {c_tgt} != {c_exp}")
        w_tgt = _make_sum_witness(t_list)
        w_exp = _make_sum_witness(e_list)
        coeff_checks.append(f"({_fmt_q(c_tgt)}, {w_tgt}, {w_exp})")

    def fmt_poly(pts: List[Tuple[List[int], Fraction]]) -> str:
        items = [f"({_fmt_list([str(e) for e in m])}, {_fmt_q(c)})" for m, c in pts]
        return _fmt_list(items, multiline=True, indent=4)

    sos_items = []
    for dk, qk in sos_terms_data:
        sos_items.append(f"{{ weight := {_fmt_q(dk)}, poly := {fmt_poly(qk)} }}")

    mon_items = [_fmt_list([str(e) for e in m]) for m in monomials]
    var_comment = ", ".join(prob["var_names"])

    use_modular = len(sos_items) >= 8 or len(coeff_checks) >= 24
    sos_helpers: List[str] = []
    if use_modular:
        term_names = []
        for idx, item in enumerate(sos_items):
            nm = f"sosTerm_{idx}"
            sos_helpers.append(f"def {nm} : SOSTerm := {item}")
            term_names.append(nm)
        terms_expr = _fmt_list(term_names)
        cc_names = []
        for idx, cc in enumerate(coeff_checks):
            nm = f"coeffChk_{idx}"
            sos_helpers.append(f"def {nm} : Q × SumWitness × SumWitness := {cc}")
            cc_names.append(nm)
        cc_expr = _fmt_list(cc_names)
    else:
        terms_expr = _fmt_list(sos_items, multiline=True, indent=4)
        cc_expr = _fmt_list(coeff_checks, multiline=True, indent=4)

    sos_helper_block = ("\n".join(sos_helpers) + "\n\n") if sos_helpers else ""
    sos_opts = ""
    if len(expanded) >= 64 or len(coeff_checks) >= 16:
        sos_opts = "set_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n\n"

    return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {cert['status']}
Problem SHA-256    : {cert['problem_sha256']}
Variables          : ({var_comment})
-/
import FacetExLean.SOS

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

{sos_opts}def targetPoly : PolyQ :=
  {fmt_poly(target_terms)}

{sos_helper_block}def sosCert : SOSCert := {{
  zeroMon := {_fmt_list([str(e) for e in zero_mon])},
  lowerBound := {_fmt_q(lower_bound)},
  terms := {terms_expr},
  monomials := {_fmt_list(mon_items)},
  coeffChecks := {cc_expr}
}}

theorem {thm_name}_check : SOSCert.checkSOS targetPoly sosCert = true := by
  decide

/-- Pure-kernel certified global lower bound over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    `∀ x : Nat → K, lowerBound ≤ p(x)`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] (x : Nat → K) :
    ofQ (K := K) ({_fmt_q(lower_bound)}) ≼ evalPoly x targetPoly :=
  SOSCert.checkSOS_sound targetPoly sosCert {thm_name}_check x

end FacetEx.Certs.{module_ns}
"""


def _generate_interval_sdp_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    n = int(prob["n"])
    strict_pd = cert["status"] == "CERTIFIED_INTERVAL_PD"
    M_lo = _unpack_upper_q(prob["M_lo_upper"], n)
    M_hi = _unpack_upper_q(prob["M_hi_upper"], n)
    M_snap = _unpack_upper_q(w["M_snap_upper"], n)
    H = [row[:] for row in M_snap]
    pm = w["pad_mode"]

    if pm == "d_scaled_gershgorin":
        d_vec = [_q(v) for v in w["scaling_d"]]
        r_vec = [_q(v) for v in w["diag_pad"]]
        for i in range(n):
            H[i][i] -= r_vec[i]
        row_ws: List[str] = []
        need_row_w = False
        for i in range(n):
            terms = []
            for j in range(n):
                if i == j:
                    terms.append(Fraction(0))
                else:
                    eij = max(M_hi[i][j] - M_snap[i][j], M_snap[i][j] - M_lo[i][j])
                    terms.append(eij * d_vec[j])
            if _needs_steps(terms):
                need_row_w = True
            row_ws.append(_make_sum_witness(terms))
        row_w_str = f"(some {_fmt_list(row_ws, multiline=True, indent=6)})" if need_row_w else "none"
        pad_str = (
            f"IntervalPadMode.dScaled\n"
            f"    {_fmt_list([_fmt_q(v) for v in d_vec])}\n"
            f"    {_fmt_list([_fmt_q(v) for v in r_vec])}\n"
            f"    {row_w_str}"
        )
    elif pm == "frobenius":
        delta = _q(w["frobenius_delta"])
        for i in range(n):
            H[i][i] -= delta
        sq_terms = []
        for i in range(n):
            for j in range(n):
                if i == j:
                    sq_terms.append(Fraction(0))
                else:
                    eij = max(M_hi[i][j] - M_snap[i][j], M_snap[i][j] - M_lo[i][j])
                    sq_terms.append(eij * eij)
        err_sq = sum(sq_terms, Fraction(0))
        err_w = _make_sum_witness(sq_terms)
        pad_str = f"IntervalPadMode.frobenius {_fmt_q(delta)} {_fmt_q(err_sq)} {err_w}"
    else:
        raise ValueError(f"Unsupported IntervalSDP pad_mode: {pm}")

    ldl_helpers, ldl_str = _emit_ldl_cert(w["H_ldl"], H, indent=2, prefix="hldl")
    mat_helpers: List[str] = []
    if n >= 16:
        def _mod_mat(pfx: str, mat: List[List[Fraction]]) -> str:
            rnames = []
            for ri, r in enumerate(mat):
                rn = f"{pfx}_{ri}"
                mat_helpers.append(f"def {rn} : List Q := {_fmt_list([_fmt_q(v) for v in r])}")
                rnames.append(rn)
            return _fmt_list(rnames)
        mlo_expr = _mod_mat("mlo_r", M_lo)
        mhi_expr = _mod_mat("mhi_r", M_hi)
        msnap_expr = _mod_mat("msnap_r", M_snap)
        hmat_expr = _mod_mat("hmat_r", H)
    else:
        mlo_expr = _fmt_mat_q(M_lo, indent=4)
        mhi_expr = _fmt_mat_q(M_hi, indent=4)
        msnap_expr = _fmt_mat_q(M_snap, indent=4)
        hmat_expr = _fmt_mat_q(H, indent=4)

    all_helpers = mat_helpers + ldl_helpers
    helper_block = ("\n".join(all_helpers) + "\n\n") if all_helpers else ""
    int_opts = "set_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n\n" if n >= 16 else ""
    chk_fn = "IntervalSDPCert.checkIntervalPD" if strict_pd else "IntervalSDPCert.checkIntervalPSD"
    snd_fn = "IntervalSDPCert.checkIntervalPD_sound" if strict_pd else "IntervalSDPCert.checkIntervalPSD_sound"
    prop_name = "IsPD" if strict_pd else "IsPSD"

    return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {cert['status']}
Problem SHA-256    : {cert['problem_sha256']}
Dimension / Pad    : n = {n}, pad_mode = {pm}
-/
import FacetExLean.IntervalSDP

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

{int_opts}{helper_block}def M_lo : List (List Q) :=
  {mlo_expr}

def M_hi : List (List Q) :=
  {mhi_expr}

def intervalCert : IntervalSDPCert := {{
  n := {n},
  strictPD := {"true" if strict_pd else "false"},
  Msnap := {msnap_expr},
  pad := {pad_str},
  Hmat := {hmat_expr},
  Hldl := {ldl_str}
}}

theorem {thm_name}_check : {chk_fn} M_lo M_hi intervalCert = true := by
  decide

/-- Pure-kernel certified continuous-parameter interval matrix theorem over ANY
    ordered field `K` (`ℚ`, `ℝ`, ...): EVERY symmetric `M ∈ [M_lo, M_hi]` satisfies `{prop_name} M`. -/
theorem {thm_name} {{K : Type}} [OrderedField K]
    (M : Fin {n} → Fin {n} → K)
    (hSym : IsSymMat M) (hBox : InIntervalBox M_lo M_hi M) :
    {prop_name} M :=
  {snd_fn} M_lo M_hi intervalCert {thm_name}_check M hSym hBox

end FacetEx.Certs.{module_ns}
"""


def _generate_polytope_psd_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    d = int(prob["d"])
    V = int(prob["n_vertices"])
    Slo_verts = [_unpack_upper_q(arr, d) for arr in prob["S_lo_verts_upper"]]
    Shi_verts = [_unpack_upper_q(arr, d) for arr in prob["S_hi_verts_upper"]]
    wtype = w["witness_type"]

    if wtype == "rank1":
        wv = [_q(x) for x in w["w"]]
        W_mat = [[wv[i] * wv[j] for j in range(d)] for i in range(d)]
        w_str = f"PolytopeWitness.rank1 {_fmt_list([_fmt_q(x) for x in wv])}"
    elif wtype == "psd_matrix":
        W_mat = _unpack_upper_q(w["W_upper"], d)
        _, w_ldl_str = _emit_ldl_cert(w["W_ldl"], W_mat, indent=4)
        w_str = f"PolytopeWitness.psdMatrix\n    {_fmt_mat_q(W_mat, indent=6)}\n    {w_ldl_str}"
    else:
        raise ValueError(f"Unsupported witness_type: {wtype}")

    v_ubs = [_q(x) for x in w["vertex_upper_bounds"]]
    max_ub = _q(w["max_upper_bound"])

    vert_sums: List[str] = []
    need_vs = False
    for k in range(V):
        terms = []
        for i in range(d):
            for j in range(d):
                wij = W_mat[i][j]
                terms.append(wij * (Shi_verts[k][i][j] if wij >= 0 else Slo_verts[k][i][j]))
        if _needs_steps(terms):
            need_vs = True
        vert_sums.append(_make_sum_witness(terms))

    vs_str = f"some {_fmt_list(vert_sums, multiline=True, indent=4)}" if need_vs else "none"
    slo_str = _fmt_list([_fmt_mat_q(S, indent=6) for S in Slo_verts], multiline=True, indent=4)
    shi_str = _fmt_list([_fmt_mat_q(S, indent=6) for S in Shi_verts], multiline=True, indent=4)

    return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {cert['status']}
Problem SHA-256    : {cert['problem_sha256']}
Dimension / Verts  : d = {d}, n_vertices = {V}, witness = {wtype}
-/
import FacetExLean.PolytopePSD

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

def S_lo_verts : List (List (List Q)) :=
  {slo_str}

def S_hi_verts : List (List (List Q)) :=
  {shi_str}

def polyCert : PolytopePSDCert := {{
  d := {d},
  nVerts := {V},
  witness := {w_str},
  vertexUBs := {_fmt_list([_fmt_q(u) for u in v_ubs])},
  vertexSums := {vs_str},
  maxUB := {_fmt_q(max_ub)}
}}

theorem {thm_name}_check : PolytopePSDCert.checkPolytope S_lo_verts S_hi_verts polyCert = true := by
  decide

/-- Pure-kernel certified Polytope PSD-Exclusion over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    `conv(⋃_k [S_lo^(k), S_hi^(k)]) ∩ S_+^{d} = ∅`. -/
theorem {thm_name} {{K : Type}} [OrderedField K]
    (lam : Fin {V} → K) (hNonneg : ∀ k, z ≼ lam k) (hSum : sumFin lam = o)
    (S : Fin {V} → Fin {d} → Fin {d} → K)
    (hBox : ∀ k : Fin {V},
      ∀ Slo Shi, S_lo_verts[k.val]? = some Slo → S_hi_verts[k.val]? = some Shi →
      InIntervalBox Slo Shi (S k)) :
    ¬ IsPSD (convexCombMat lam S) :=
  PolytopePSDCert.checkPolytope_sound S_lo_verts S_hi_verts polyCert {thm_name}_check lam hNonneg hSum S hBox

end FacetEx.Certs.{module_ns}
"""


def _generate_sdp_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    st = cert["status"]
    m = int(prob["m"])
    orders = [int(x) for x in prob["block_orders"]]
    if len(orders) != 1:
        raise NotImplementedError(f"Lean bridge currently supports single-block SDPs, got {len(orders)} blocks")
    n = orders[0]
    A_mats = [[[_q(v) for v in row] for row in prob["A_blocks"][i][0]] for i in range(m)]
    b_vec = [_q(v) for v in prob["b"]]
    C_mat = [[_q(v) for v in row] for row in prob["C_blocks"][0]]

    # Emit each constraint matrix A_i as its own top-level def to keep AST depth shallow on Windows
    a_defs = []
    a_names = []
    for i, Am in enumerate(A_mats):
        aname = f"matA_{i}"
        a_defs.append(f"def {aname} : List (List Q) :=\n  {_fmt_mat_q(Am, indent=4)}")
        a_names.append(aname)
    A_defs_block = "\n\n".join(a_defs)
    A_str = _fmt_list(a_names)
    b_str = _fmt_list([_fmt_q(v) for v in b_vec])
    C_str = _fmt_mat_q(C_mat, indent=4)

    if st in ("CERTIFIED_DUAL_BOUND", "EXACT_OPTIMAL"):
        y_vec = [_q(v) for v in w["y"]]
        S_mat = [
            [C_mat[r][c] - sum((y_vec[i] * A_mats[i][r][c] for i in range(m)), Fraction(0)) for c in range(n)]
            for r in range(n)
        ]
        dual_bound = _q(w["dual_bound"])
        helper_defs, S_ldl_str = _emit_ldl_cert(w["S_ldl"][0], S_mat, indent=2, prefix="sldl")

        need_slack_w = False
        slack_ws: List[List[str]] = []
        for r in range(n):
            row_w: List[str] = []
            for c in range(n):
                terms = [S_mat[r][c]] + [y_vec[i] * A_mats[i][r][c] for i in range(m)]
                if _needs_steps(terms):
                    need_slack_w = True
                row_w.append(_make_sum_witness(terms))
            slack_ws.append(row_w)
        if need_slack_w:
            sl_row_names = []
            for r in range(n):
                rname = f"slackW_{r}"
                helper_defs.append(f"def {rname} : List SumWitness := {_fmt_list(slack_ws[r])}")
                sl_row_names.append(rname)
            slack_w_str = f"some {_fmt_list(sl_row_names)}"
        else:
            slack_w_str = "none"
        dual_obj_terms = [b_vec[i] * y_vec[i] for i in range(m)]
        dual_obj_w = _make_sum_witness(dual_obj_terms)

        if st == "EXACT_OPTIMAL":
            X_mat = [[_q(v) for v in row] for row in w["X_blocks"][0]]
            x_helpers, X_ldl_str = _emit_ldl_cert(w["X_ldl"][0], X_mat, indent=4, prefix="xldl")
            helper_defs.extend(x_helpers)
            feas_ws = []
            need_feas_w = False
            for i in range(m):
                row_sums = [sum((A_mats[i][r][c] * X_mat[r][c] for c in range(n)), Fraction(0)) for r in range(n)]
                if _needs_steps(row_sums):
                    need_feas_w = True
                feas_ws.append(_make_sum_witness(row_sums))
            feas_w_str = f"some {_fmt_list(feas_ws)}" if need_feas_w else "none"
            pobj_row_sums = [sum((C_mat[r][c] * X_mat[r][c] for c in range(n)), Fraction(0)) for r in range(n)]
            pobj_w = _make_sum_witness(pobj_row_sums)
            x_fields = (
                f"  Xmat := some {_fmt_mat_q(X_mat, indent=4)},\n"
                f"  Xldl := some {X_ldl_str},\n"
                f"  feasSums := {feas_w_str},\n"
                f"  primalObjSum := {pobj_w}"
            )
            check_decl = f"""theorem {thm_name}_check : SDPSingleCert.checkExactOptimal problemA problemB problemC sdpCert = true := by
  decide

/-- Pure-kernel certified EXACT SDP OPTIMALITY (`gap == 0`) over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    1. Every primal-feasible PSD `X` satisfies `dualBound ≤ <C, X>`, AND
    2. There exists a symmetric PSD feasible `X*` attaining `<C, X*> = dualBound`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    (∀ X : Fin {n} → Fin {n} → K, IsPSD X →
      (∀ i : Fin {m},
        symInner (matOfListQ {n} (match problemA[i.val]? with | some M => M | none => [])) X =
        vecOfListQ {m} problemB i) →
      ofQ (K := K) ({_fmt_q(dual_bound)}) ≼ symInner (matOfListQ {n} problemC) X) ∧
    (∃ Xstar : Fin {n} → Fin {n} → K,
      IsSymMat Xstar ∧ IsPSD Xstar ∧
      (∀ i : Fin {m},
        symInner (matOfListQ {n} (match problemA[i.val]? with | some M => M | none => [])) Xstar =
        vecOfListQ {m} problemB i) ∧
      symInner (matOfListQ {n} problemC) Xstar = ofQ (K := K) ({_fmt_q(dual_bound)})) :=
  SDPSingleCert.checkExactOptimal_sound problemA problemB problemC sdpCert {thm_name}_check"""
        else:
            x_fields = "  Xmat := none,\n  Xldl := none,\n  feasSums := none,\n  primalObjSum := SumWitness.direct"
            check_decl = f"""theorem {thm_name}_check_slack :
    SDPSingleCert.checkDualSlack sdpCert.m sdpCert.n problemA problemC sdpCert.y sdpCert.Smat sdpCert.slackSums = true := by
  decide

theorem {thm_name}_check_psd :
    LDLCert.checkPSD sdpCert.n sdpCert.Smat sdpCert.Sldl = true := by
  decide

theorem {thm_name}_check_obj :
    checkSumWith (finList sdpCert.m (fun i => Q.mul (listGetQ problemB i.val) (listGetQ sdpCert.y i.val)))
      sdpCert.dualBound sdpCert.dualObjSum = true := by
  decide

theorem {thm_name}_check : SDPSingleCert.checkDualBound problemA problemB problemC sdpCert = true := by
  unfold SDPSingleCert.checkDualBound
  rw [{thm_name}_check_slack, {thm_name}_check_psd, {thm_name}_check_obj]
  rfl

/-- Pure-kernel certified SDP weak duality lower bound over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    Every primal-feasible PSD matrix `X` satisfies `dualBound ≤ <C, X>`. -/
theorem {thm_name} {{K : Type}} [OrderedField K]
    (X : Fin {n} → Fin {n} → K) (hPSD : IsPSD X)
    (hFeas : ∀ i : Fin {m},
      symInner (matOfListQ {n} (match problemA[i.val]? with | some M => M | none => [])) X =
      vecOfListQ {m} problemB i) :
    ofQ (K := K) ({_fmt_q(dual_bound)}) ≼ symInner (matOfListQ {n} problemC) X :=
  SDPSingleCert.checkDualBound_sound problemA problemB problemC sdpCert {thm_name}_check X hPSD hFeas"""

        rec_opt = "set_option maxRecDepth 4096\n\n" if (m >= 16 or n >= 10) else ""
        helper_block = ("\n".join(helper_defs) + "\n\n") if helper_defs else ""
        return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {st}
Problem SHA-256    : {cert['problem_sha256']}
Dimensions         : m = {m}, n = {n}
-/
import FacetExLean.SDP

{rec_opt}namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

{A_defs_block}

def problemA : List (List (List Q)) :=
  {A_str}

def problemB : List Q :=
  {b_str}

def problemC : List (List Q) :=
  {C_str}

{helper_block}def sdpCert : SDPSingleCert := {{
  m := {m},
  n := {n},
  y := {_fmt_list([_fmt_q(v) for v in y_vec])},
  Smat := {_fmt_mat_q(S_mat, indent=4)},
  Sldl := {S_ldl_str},
  dualBound := {_fmt_q(dual_bound)},
  slackSums := {slack_w_str},
  dualObjSum := {dual_obj_w},
{x_fields}
}}

{check_decl}

end FacetEx.Certs.{module_ns}
"""

    if st in ("EXACT_FR_OPTIMALITY", "EXACT_FR_INFEASIBILITY"):
        V = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
        r_cur = n
        step_strs: List[str] = []
        for st_dict in w["fr_steps"]:
            ys = [_q(v) for v in st_dict["y"]]
            Ay = [
                [sum((ys[s] * A_mats[s][p][q] for s in range(m)), Fraction(0)) for q in range(n)]
                for p in range(n)
            ]
            W = _mat_mul_q(_mat_mul_q(_mat_T_q(V), Ay), V)
            ldl = st_dict["ldl"]
            D = [_q(v) for v in ldl["D"]]
            perm = [int(p) for p in ldl["perm"]]
            perm_inv = [0] * r_cur
            for i, p in enumerate(perm):
                perm_inv[p] = i
            L = _unpack_ldl_L(ldl, r_cur)
            Linv = _invert_unit_lower_tri(L)
            # Binv[t][k] = L[perm_inv[k]][t]  (= L^T P^T)
            Binv = [[L[perm_inv[k]][t] for k in range(r_cur)] for t in range(r_cur)]
            # B[p][t] = Linv[t][perm_inv[p]]  (= P L^{-T})
            B = [[Linv[t][perm_inv[p]] for t in range(r_cur)] for p in range(r_cur)]
            zero_idx = [t for t in range(r_cur) if D[t] == 0]
            r_out = len(zero_idx)
            Kmat = [[B[p][t] for t in zero_idx] for p in range(r_cur)]
            Vnext = _mat_mul_q(V, Kmat) if r_out > 0 else [[] for _ in range(n)]
            _, ldl_s = _emit_ldl_cert(ldl, W, indent=6)
            step_strs.append(
                "{\n"
                f"      rIn := {r_cur},\n"
                f"      rOut := {r_out},\n"
                f"      y := {_fmt_list([_fmt_q(v) for v in ys])},\n"
                f"      Ay := {_fmt_mat_q(Ay, indent=8)},\n"
                f"      W := {_fmt_mat_q(W, indent=8)},\n"
                f"      ldl := {ldl_s},\n"
                f"      B := {_fmt_mat_q(B, indent=8)},\n"
                f"      Binv := {_fmt_mat_q(Binv, indent=8)},\n"
                f"      zeroIdx := {_fmt_list([str(z) for z in zero_idx])},\n"
                f"      Kmat := {_fmt_mat_q(Kmat, indent=8)},\n"
                f"      Vnext := {_fmt_mat_q(Vnext, indent=8)}\n"
                "    }"
            )
            V = Vnext
            r_cur = r_out

        if st == "EXACT_FR_OPTIMALITY":
            yr = [_q(v) for v in w["reduced_y"]]
            Sfull = [
                [C_mat[p][q] - sum((yr[s] * A_mats[s][p][q] for s in range(m)), Fraction(0)) for q in range(n)]
                for p in range(n)
            ]
            Sred = _mat_mul_q(_mat_mul_q(_mat_T_q(V), Sfull), V) if r_cur > 0 else []
            Sred_ldl_s = f"some {_emit_ldl_cert(w['reduced_S_ldl'], Sred, indent=4)[1]}" if r_cur > 0 else "none"
            opt_val = sum((b_vec[i] * yr[i] for i in range(m)), Fraction(0))
            Xr = [[_q(v) for v in row] for row in w["reduced_X"]] if r_cur > 0 else []
            Xf = _mat_mul_q(_mat_mul_q(V, Xr), _mat_T_q(V)) if r_cur > 0 else [[Fraction(0)] * n for _ in range(n)]
            Xr_ldl_s = f"some {_emit_ldl_cert(w['reduced_X_ldl'], Xr, indent=4)[1]}" if r_cur > 0 else "none"
            cert_body = (
                f"  reducedX := some {_fmt_mat_q(Xr, indent=4)},\n"
                f"  reducedXldl := {Xr_ldl_s},\n"
                f"  Xfull := some {_fmt_mat_q(Xf, indent=4)},\n"
                f"  reducedY := {_fmt_list([_fmt_q(v) for v in yr])},\n"
                f"  Sfull := {_fmt_mat_q(Sfull, indent=4)},\n"
                f"  Sred := {_fmt_mat_q(Sred, indent=4)},\n"
                f"  SredLdl := {Sred_ldl_s},\n"
                f"  optVal := {_fmt_q(opt_val)}"
            )
            thm_block = f"""theorem {thm_name}_check : SDPFRCert.checkFROptimality problemA problemB problemC frCert = true := by
  decide

/-- Pure-kernel certified Pataki/Ramana Facial-Reduction EXACT OPTIMALITY
    (`d_sing = {len(w['fr_steps'])}`) over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    Every primal-feasible symmetric PSD `X` satisfies `optVal ≤ <C, X>`,
    and there exists a feasible symmetric PSD `X*` attaining `<C, X*> = optVal`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    (∀ X : Fin {n} → Fin {n} → K, IsSymMat X → IsPSD X →
      (∀ i : Fin {m},
        symInner (matOfListQ {n} (match problemA[i.val]? with | some M => M | none => [])) X =
        vecOfListQ {m} problemB i) →
      ofQ (K := K) ({_fmt_q(opt_val)}) ≼ symInner (matOfListQ {n} problemC) X) ∧
    (∃ Xstar : Fin {n} → Fin {n} → K,
      IsSymMat Xstar ∧ IsPSD Xstar ∧
      (∀ i : Fin {m},
        symInner (matOfListQ {n} (match problemA[i.val]? with | some M => M | none => [])) Xstar =
        vecOfListQ {m} problemB i) ∧
      symInner (matOfListQ {n} problemC) Xstar = ofQ (K := K) ({_fmt_q(opt_val)})) :=
  SDPFRCert.checkFROptimality_sound problemA problemB problemC frCert {thm_name}_check"""
        else:
            yf = [_q(v) for v in w["reduced_farkas_y"]]
            Ayf = [
                [sum((yf[s] * A_mats[s][p][q] for s in range(m)), Fraction(0)) for q in range(n)]
                for p in range(n)
            ]
            Wf = _mat_mul_q(_mat_mul_q(_mat_T_q(V), Ayf), V) if r_cur > 0 else []
            Wf_ldl_s = f"some {_emit_ldl_cert(w['reduced_farkas_ldl'], Wf, indent=4)[1]}" if r_cur > 0 else "none"
            cert_body = (
                f"  reducedX := none,\n"
                f"  reducedXldl := none,\n"
                f"  Xfull := none,\n"
                f"  reducedY := {_fmt_list([_fmt_q(v) for v in yf])},\n"
                f"  Sfull := {_fmt_mat_q(Ayf, indent=4)},\n"
                f"  Sred := {_fmt_mat_q(Wf, indent=4)},\n"
                f"  SredLdl := {Wf_ldl_s},\n"
                f"  optVal := Q.zero"
            )
            thm_block = f"""theorem {thm_name}_check : SDPFRCert.checkFRInfeasibility problemA problemB frCert = true := by
  decide

/-- Pure-kernel certified Pataki/Ramana Facial-Reduction INFEASIBILITY over ANY ordered field `K`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    ¬ ∃ X : Fin {n} → Fin {n} → K,
        IsSymMat X ∧ IsPSD X ∧
        (∀ i : Fin {m},
          symInner (matOfListQ {n} (match problemA[i.val]? with | some M => M | none => [])) X =
          vecOfListQ {m} problemB i) :=
  SDPFRCert.checkFRInfeasibility_sound problemA problemB frCert {thm_name}_check"""

        return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {st}
Problem SHA-256    : {cert['problem_sha256']}
Dimensions         : m = {m}, n = {n}, d_sing = {len(w['fr_steps'])}
-/
import FacetExLean.SDP

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

{A_defs_block}

def problemA : List (List (List Q)) :=
  {A_str}

def problemB : List Q :=
  {b_str}

def problemC : List (List Q) :=
  {C_str}

def frCert : SDPFRCert := {{
  m := {m},
  n := {n},
  steps := {_fmt_list(step_strs, multiline=True, indent=4)},
  Vfinal := {_fmt_mat_q(V, indent=4)},
  rFinal := {r_cur},
{cert_body}
}}

{thm_block}

end FacetEx.Certs.{module_ns}
"""

    raise ValueError(f"Unsupported SDP status: {st}")


# =============================================================================
# Sparse Matrix & Pure-Python Pivoted LDL Helpers (for LP / QP / SOCP)
# =============================================================================

def _fmt_opt_q(val: Optional[Fraction]) -> str:
    if val is None:
        return "none"
    return f"(some {_fmt_q(val)})"


def _fmt_opt_nat(val: Optional[int]) -> str:
    if val is None:
        return "none"
    return f"(some {val})"


def _coo_to_sparse_rows(
    m: int,
    n: int,
    rows: List[int],
    cols: List[int],
    vals: List[Fraction],
    *,
    sym_upper: bool = False,
    desc_cols: bool = False,
) -> List[List[Tuple[int, Fraction]]]:
    """Merge COO triples into row-compressed `[(col, val)]` lists with zero entries dropped."""
    acc = [{} for _ in range(m)]
    for r, c, v in zip(rows, cols, vals):
        if v == 0:
            continue
        acc[r][c] = acc[r].get(c, Fraction(0)) + v
        if sym_upper and r != c:
            acc[c][r] = acc[c].get(r, Fraction(0)) + v
    out: List[List[Tuple[int, Fraction]]] = []
    for i in range(m):
        items = [(c, v) for c, v in acc[i].items() if v != 0]
        items.sort(key=lambda kv: kv[0], reverse=desc_cols)
        out.append(items)
    return out


def _transpose_sparse_rows_like_lean(
    m: int,
    n: int,
    Arows: List[List[Tuple[int, Fraction]]],
) -> List[List[Tuple[int, Fraction]]]:
    """
    Mirror `FacetExLean.LP.transposeSparse` EXACTLY:
    processes rows `k = 0, 1, ..., m-1` pushing `(k, v)` to the front of col `c`,
    so each column list is ordered by descending row index `k`.
    """
    cols: List[List[Tuple[int, Fraction]]] = [[] for _ in range(n)]
    for k in range(m):
        # `addRowToCols` recurses to the tail first, then conses head last,
        # so within the same row order matches `reversed`, then pushed on front.
        for c, v in reversed(Arows[k]):
            if 0 <= c < n:
                cols[c].insert(0, (k, v))
    return cols


def _emit_sparse_mat_defs(
    prefix: str,
    Arows: List[List[Tuple[int, Fraction]]],
) -> Tuple[List[str], str]:
    """Emit modular per-row `def <prefix>_row_i : SparseRowQ` to keep AST depth shallow."""
    defs: List[str] = []
    names: List[str] = []
    for i, row in enumerate(Arows):
        nm = f"{prefix}_row_{i}"
        items = [f"({c}, {_fmt_q(v)})" for c, v in row]
        defs.append(f"def {nm} : SparseRowQ := {_fmt_list(items)}")
        names.append(nm)
    return defs, _fmt_list(names)


def _emit_sparse_matvec_witnesses(
    rows: List[List[Tuple[int, Fraction]]],
    vec: List[Fraction],
    prefix: str,
) -> Tuple[List[str], str]:
    """Emit `Option (List SumWitness)` for `checkSparseMatVec` / `checkSparseMatTransVec`."""
    ws: List[str] = []
    need = False
    for row in rows:
        terms = [v * vec[c] for c, v in row]
        if _needs_steps(terms):
            need = True
        ws.append(_make_sum_witness(terms))
    if not need:
        return [], "none"
    defs: List[str] = []
    names: List[str] = []
    for i, w_s in enumerate(ws):
        nm = f"{prefix}_w_{i}"
        defs.append(f"def {nm} : SumWitness := {w_s}")
        names.append(nm)
    return defs, f"(some {_fmt_list(names)})"


def _pure_python_pivoted_ldl(M: List[List[Fraction]]) -> dict:
    """Zero-C-dependency exact rational complete-pivoting `P^T M P = L diag(D) L^T` for PSD `M`."""
    k = len(M)
    A = [[M[i][j] for j in range(k)] for i in range(k)]
    perm = list(range(k))
    L = [[Fraction(1 if i == j else 0) for j in range(k)] for i in range(k)]
    D = [Fraction(0)] * k
    for step in range(k):
        best = -1
        for i in range(step, k):
            if A[i][i] < 0:
                raise ValueError(f"Matrix is not PSD (negative pivot at step {step})")
            if A[i][i] > 0 and (best < 0 or A[i][i] > A[best][best]):
                best = i
        if best < 0:
            for i in range(step, k):
                for j in range(i + 1, k):
                    if A[i][j] != 0:
                        raise ValueError("Matrix is indefinite (nonzero off-diagonal under zero pivot)")
            break
        if best != step:
            A[step], A[best] = A[best], A[step]
            for r in range(k):
                A[r][step], A[r][best] = A[r][best], A[r][step]
            perm[step], perm[best] = perm[best], perm[step]
            for c in range(step):
                L[step][c], L[best][c] = L[best][c], L[step][c]
        piv = A[step][step]
        D[step] = piv
        for i in range(step + 1, k):
            if A[i][step] == 0:
                continue
            fac = A[i][step] / piv
            L[i][step] = fac
            for j in range(i, k):
                if A[step][j] == 0:
                    continue
                A[i][j] -= fac * A[step][j]
                if j != i:
                    A[j][i] = A[i][j]
    return {"perm": perm, "L": L, "D": D}


# =============================================================================
# 5. FacetEx-Cert-v1 (Exact Bounded LP)
# =============================================================================

def _generate_lp_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    st = cert["status"]
    m, n = int(prob["m"]), int(prob["n"])
    a_vals = [_q(v) for v in prob["vals"]]
    Arows = _coo_to_sparse_rows(m, n, prob["rows"], prob["cols"], a_vals)
    Acols = _transpose_sparse_rows_like_lean(m, n, Arows)
    b = [_q(v) for v in prob["b"]]
    c = [_q(v) for v in prob["c"]]
    lb = [None if v is None else _q(v) for v in prob["lb"]]
    ub = [None if v is None else _q(v) for v in prob["ub"]]

    A_defs, A_str = _emit_sparse_mat_defs("matA", Arows)
    extra_defs: List[str] = list(A_defs)
    if m >= 120 or n >= 120:
        rec_opt = "set_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n\n"
    elif m >= 24 or n >= 24:
        rec_opt = "set_option maxRecDepth 4096\nset_option maxHeartbeats 4000000\n\n"
    else:
        rec_opt = ""

    if st == "OPTIMAL":
        x = [_q(v) for v in w["x"]]
        y = [_q(v) for v in w["y"]]
        obj = _q(w["objective"])
        aty = [sum((v * y[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
        s = [c[j] - aty[j] for j in range(n)]

        ax_defs, ax_ws = _emit_sparse_matvec_witnesses(Arows, x, "ax")
        aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, y, "aty")
        extra_defs.extend(ax_defs)
        extra_defs.extend(aty_defs)
        obj_w = _make_sum_witness([c[j] * x[j] for j in range(n)])

        body = f"""def lpCert : LPOptCert := {{
  m := {m},
  n := {n},
  x := {_fmt_list([_fmt_q(v) for v in x])},
  y := {_fmt_list([_fmt_q(v) for v in y])},
  aty := {_fmt_list([_fmt_q(v) for v in aty])},
  s := {_fmt_list([_fmt_q(v) for v in s])},
  obj := {_fmt_q(obj)},
  axSums := {ax_ws},
  atySums := {aty_ws},
  objSum := {obj_w}
}}

theorem {thm_name}_check : LPOptCert.checkOptimal problemA problemB problemC problemLb problemUb lpCert = true := by
  decide

/-- Pure-kernel certified EXACT LP OPTIMALITY (zero duality gap) over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    `x*` is feasible with `<c, x*> = obj`, and every feasible `x'` satisfies `obj ≤ <c, x'>`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    (IsLPFeasible (K := K) {m} {n} problemA problemB problemLb problemUb (vecOfListQ {n} lpCert.x) ∧
      dotFin (vecOfListQ (K := K) {n} problemC) (vecOfListQ {n} lpCert.x) = ofQ ({_fmt_q(obj)})) ∧
    (∀ x' : Fin {n} → K,
      IsLPFeasible {m} {n} problemA problemB problemLb problemUb x' →
      ofQ ({_fmt_q(obj)}) ≼ dotFin (vecOfListQ {n} problemC) x') :=
  LPOptCert.checkOptimal_sound problemA problemB problemC problemLb problemUb lpCert {thm_name}_check"""

    elif st == "INFEASIBLE":
        y = [_q(v) for v in w["y_farkas"]]
        if all(yi == 0 for yi in y):
            bad_col = next(j for j in range(n) if lb[j] is not None and ub[j] is not None and lb[j] > ub[j])
            cert_def = f"def lpCert : LPInfeasCert := LPInfeasCert.badBounds {m} {n} {bad_col}"
        else:
            aty = [sum((v * y[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
            by_val = sum((b[i] * y[i] for i in range(m)), Fraction(0))
            bnd_terms: List[Fraction] = []
            for j in range(n):
                if aty[j] > 0:
                    bnd_terms.append(aty[j] * ub[j])
                elif aty[j] < 0:
                    bnd_terms.append(aty[j] * lb[j])
                else:
                    bnd_terms.append(Fraction(0))
            bnd_sum = sum(bnd_terms, Fraction(0))
            aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, y, "aty")
            extra_defs.extend(aty_defs)
            by_w = _make_sum_witness([b[i] * y[i] for i in range(m)])
            bnd_w = _make_sum_witness(bnd_terms)
            cert_def = f"""def lpCert : LPInfeasCert :=
  LPInfeasCert.farkas {m} {n}
    {_fmt_list([_fmt_q(v) for v in y])}
    {_fmt_list([_fmt_q(v) for v in aty])}
    {_fmt_q(by_val)}
    {_fmt_q(bnd_sum)}
    {aty_ws}
    {by_w}
    {bnd_w}"""
        body = f"""{cert_def}

theorem {thm_name}_check : LPInfeasCert.checkInfeasible problemA problemB problemLb problemUb lpCert = true := by
  decide

/-- Pure-kernel certified LP INFEASIBILITY over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    No `x : Fin {n} → K` satisfies `Ax = b` and `lb ≤ x ≤ ub`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    ¬ ∃ x : Fin {n} → K, IsLPFeasible {m} {n} problemA problemB problemLb problemUb x :=
  LPInfeasCert.checkInfeasible_sound problemA problemB problemLb problemUb lpCert {thm_name}_check"""

    elif st == "UNBOUNDED":
        x0 = [_q(v) for v in w["x0"]]
        ray = [_q(v) for v in w["ray"]]
        cr = sum((c[j] * ray[j] for j in range(n)), Fraction(0))
        ax0_defs, ax0_ws = _emit_sparse_matvec_witnesses(Arows, x0, "ax0")
        ar_defs, ar_ws = _emit_sparse_matvec_witnesses(Arows, ray, "ar")
        extra_defs.extend(ax0_defs)
        extra_defs.extend(ar_defs)
        cr_w = _make_sum_witness([c[j] * ray[j] for j in range(n)])
        body = f"""def lpCert : LPUnbCert := {{
  m := {m},
  n := {n},
  x0 := {_fmt_list([_fmt_q(v) for v in x0])},
  ray := {_fmt_list([_fmt_q(v) for v in ray])},
  cr := {_fmt_q(cr)},
  ax0Sums := {ax0_ws},
  arSums := {ar_ws},
  crSum := {cr_w}
}}

theorem {thm_name}_check : LPUnbCert.checkUnbounded problemA problemB problemC problemLb problemUb lpCert = true := by
  decide

/-- Pure-kernel certified LP UNBOUNDEDNESS BELOW over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    For every `M : K`, there exists a feasible `x` with `<c, x> < M`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    ∀ M : K, ∃ x : Fin {n} → K,
      IsLPFeasible {m} {n} problemA problemB problemLb problemUb x ∧
      dotFin (vecOfListQ {n} problemC) x ≺ M :=
  LPUnbCert.checkUnbounded_sound problemA problemB problemC problemLb problemUb lpCert {thm_name}_check"""
    else:
        raise ValueError(f"Unsupported LP status: {st}")

    defs_block = "\n".join(extra_defs)
    return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {st}
Problem SHA-256    : {cert['problem_sha256']}
Dimensions         : m = {m}, n = {n}
-/
import FacetExLean.LP

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

{rec_opt}{defs_block}

def problemA : SparseMatQ := {A_str}
def problemB : List Q := {_fmt_list([_fmt_q(v) for v in b])}
def problemC : List Q := {_fmt_list([_fmt_q(v) for v in c])}
def problemLb : List (Option Q) := {_fmt_list([_fmt_opt_q(v) for v in lb])}
def problemUb : List (Option Q) := {_fmt_list([_fmt_opt_q(v) for v in ub])}

{body}

end FacetEx.Certs.{module_ns}
"""


# =============================================================================
# 6. FacetEx-QP-Cert-v1 (Exact Convex QP)
# =============================================================================

def _build_qp_psd_proof(
    n: int,
    Qrows: List[List[Tuple[int, Fraction]]],
) -> Tuple[List[str], str]:
    """Select the lightest exact PSD proof mode (`zero` / `diag` / `gershgorin` / `subLdl`)."""
    all_zero = all(len(row) == 0 for row in Qrows)
    if all_zero:
        return [], "QPPSDProof.zero"

    is_diag = all(all(c == i and v >= 0 for c, v in Qrows[i]) for i in range(n))
    if is_diag:
        return [], "QPPSDProof.diag"

    # Try Gershgorin diagonal dominance
    diag_vals: List[Fraction] = []
    off_sums: List[Fraction] = []
    off_ws: List[str] = []
    need_off_w = False
    is_gersh = True
    for i in range(n):
        d_i = Fraction(0)
        off_terms: List[Fraction] = []
        for c, v in Qrows[i]:
            if c == i:
                d_i += v
            else:
                off_terms.append(abs(v))
        o_i = sum(off_terms, Fraction(0))
        if d_i < o_i:
            is_gersh = False
            break
        diag_vals.append(d_i)
        off_sums.append(o_i)
        if _needs_steps(off_terms):
            need_off_w = True
        off_ws.append(_make_sum_witness(off_terms))
    if is_gersh:
        ws_str = f"(some {_fmt_list(off_ws)})" if need_off_w else "none"
        return [], (
            f"QPPSDProof.gershgorin\n"
            f"    {_fmt_list([_fmt_q(v) for v in diag_vals])}\n"
            f"    {_fmt_list([_fmt_q(v) for v in off_sums])}\n"
            f"    {ws_str}"
        )

    # General exact pivoted LDL^T on active support of Q
    act = [i for i in range(n) if len(Qrows[i]) > 0]
    k = len(act)
    inv_act: List[Optional[int]] = [None] * n
    for pos, idx in enumerate(act):
        inv_act[idx] = pos
    M = [[Fraction(0)] * k for _ in range(k)]
    for pos, i in enumerate(act):
        for c, v in Qrows[i]:
            M[pos][inv_act[c]] = v
    ldl = _pure_python_pivoted_ldl(M)
    ldl_defs, ldl_str = _emit_ldl_cert(ldl, M, indent=4, prefix="qldl")
    m_defs = [f"def qSubM_{a} : List Q := {_fmt_list([_fmt_q(v) for v in M[a]])}" for a in range(k)]
    m_list = _fmt_list([f"qSubM_{a}" for a in range(k)])
    return ldl_defs + m_defs, (
        f"QPPSDProof.subLdl {k}\n"
        f"    {_fmt_list([str(i) for i in act])}\n"
        f"    {_fmt_list([_fmt_opt_nat(v) for v in inv_act])}\n"
        f"    {m_list}\n"
        f"    {ldl_str}"
    )


def _generate_qp_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    st = cert["status"]
    m, n = int(prob["m"]), int(prob["n"])
    q_is_upper = bool(int(prob.get("q_is_upper", 1)))
    q_vals = [_q(v) for v in prob["q_vals"]]
    # Sort Qrows in DESCENDING column order so `Qrows == transposeSparse n n Qrows` in O(nnz)!
    Qrows = _coo_to_sparse_rows(
        n, n, prob["q_rows"], prob["q_cols"], q_vals, sym_upper=q_is_upper, desc_cols=True
    )
    a_vals = [_q(v) for v in prob["a_vals"]]
    Arows = _coo_to_sparse_rows(m, n, prob["a_rows"], prob["a_cols"], a_vals)
    Acols = _transpose_sparse_rows_like_lean(m, n, Arows)
    b = [_q(v) for v in prob["b"]]
    c = [_q(v) for v in prob["c"]]
    lb = [None if v is None else _q(v) for v in prob["lb"]]
    ub = [None if v is None else _q(v) for v in prob["ub"]]

    Q_defs, Q_str = _emit_sparse_mat_defs("matQ", Qrows)
    A_defs, A_str = _emit_sparse_mat_defs("matA", Arows)
    extra_defs: List[str] = list(Q_defs) + list(A_defs)
    if m >= 120 or n >= 120:
        rec_opt = "set_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n\n"
    elif m >= 24 or n >= 24:
        rec_opt = "set_option maxRecDepth 4096\nset_option maxHeartbeats 4000000\n\n"
    else:
        rec_opt = ""

    if st == "OPTIMAL":
        x = [_q(v) for v in w["x"]]
        y = [_q(v) for v in w["y"]]
        zvec = [_q(v) for v in w["z"]]
        obj = _q(w["objective"])
        qx = [sum((v * x[col] for col, v in Qrows[i]), Fraction(0)) for i in range(n)]
        aty = [sum((v * y[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
        xqx = sum((x[j] * qx[j] for j in range(n)), Fraction(0))
        ctx = sum((c[j] * x[j] for j in range(n)), Fraction(0))

        psd_defs, psd_str = _build_qp_psd_proof(n, Qrows)
        ax_defs, ax_ws = _emit_sparse_matvec_witnesses(Arows, x, "ax")
        qx_defs, qx_ws = _emit_sparse_matvec_witnesses(Qrows, x, "qx")
        aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, y, "aty")
        extra_defs.extend(psd_defs + ax_defs + qx_defs + aty_defs)
        xqx_w = _make_sum_witness([x[j] * qx[j] for j in range(n)])
        ctx_w = _make_sum_witness([c[j] * x[j] for j in range(n)])

        body = f"""def qpCert : QPOptCert := {{
  m := {m},
  n := {n},
  Qpsd := {psd_str},
  x := {_fmt_list([_fmt_q(v) for v in x])},
  y := {_fmt_list([_fmt_q(v) for v in y])},
  zvec := {_fmt_list([_fmt_q(v) for v in zvec])},
  qx := {_fmt_list([_fmt_q(v) for v in qx])},
  aty := {_fmt_list([_fmt_q(v) for v in aty])},
  xqx := {_fmt_q(xqx)},
  ctx := {_fmt_q(ctx)},
  obj := {_fmt_q(obj)},
  axSums := {ax_ws},
  qxSums := {qx_ws},
  atySums := {aty_ws},
  xqxSum := {xqx_w},
  ctxSum := {ctx_w}
}}

theorem {thm_name}_check : QPOptCert.checkOptimal problemQ problemA problemB problemC problemLb problemUb qpCert = true := by
  decide

/-- Pure-kernel certified EXACT CONVEX QP OPTIMALITY (`Q = Q^T ⪰ 0`, zero gap) over ANY ordered field `K`:
    `x*` is feasible with `(1/2) x*^T Q x* + c^T x* = obj`, and every feasible `x'` satisfies `obj ≤ qpObj x'`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    (IsSymMat (sparseMat (K := K) {n} {n} problemQ) ∧
      IsPSD (sparseMat (K := K) {n} {n} problemQ)) ∧
    (IsLPFeasible (K := K) {m} {n} problemA problemB problemLb problemUb (vecOfListQ {n} qpCert.x) ∧
      qpObj (sparseMat (K := K) {n} {n} problemQ) (vecOfListQ {n} problemC) (vecOfListQ {n} qpCert.x) =
        ofQ ({_fmt_q(obj)})) ∧
    (∀ x' : Fin {n} → K,
      IsLPFeasible {m} {n} problemA problemB problemLb problemUb x' →
      ofQ ({_fmt_q(obj)}) ≼ qpObj (sparseMat {n} {n} problemQ) (vecOfListQ {n} problemC) x') :=
  QPOptCert.checkOptimal_sound problemQ problemA problemB problemC problemLb problemUb qpCert {thm_name}_check"""

    elif st == "INFEASIBLE":
        y = [_q(v) for v in w["y_farkas"]]
        if all(yi == 0 for yi in y):
            bad_col = next(j for j in range(n) if lb[j] is not None and ub[j] is not None and lb[j] > ub[j])
            cert_def = f"def qpCert : LPInfeasCert := LPInfeasCert.badBounds {m} {n} {bad_col}"
        else:
            aty = [sum((v * y[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
            by_val = sum((b[i] * y[i] for i in range(m)), Fraction(0))
            bnd_terms: List[Fraction] = []
            for j in range(n):
                if aty[j] > 0:
                    bnd_terms.append(aty[j] * ub[j])
                elif aty[j] < 0:
                    bnd_terms.append(aty[j] * lb[j])
                else:
                    bnd_terms.append(Fraction(0))
            bnd_sum = sum(bnd_terms, Fraction(0))
            aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, y, "aty")
            extra_defs.extend(aty_defs)
            by_w = _make_sum_witness([b[i] * y[i] for i in range(m)])
            bnd_w = _make_sum_witness(bnd_terms)
            cert_def = f"""def qpCert : LPInfeasCert :=
  LPInfeasCert.farkas {m} {n}
    {_fmt_list([_fmt_q(v) for v in y])}
    {_fmt_list([_fmt_q(v) for v in aty])}
    {_fmt_q(by_val)}
    {_fmt_q(bnd_sum)}
    {aty_ws}
    {by_w}
    {bnd_w}"""
        body = f"""{cert_def}

theorem {thm_name}_check : LPInfeasCert.checkInfeasible problemA problemB problemLb problemUb qpCert = true := by
  decide

/-- Pure-kernel certified QP INFEASIBILITY over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    ¬ ∃ x : Fin {n} → K, IsLPFeasible {m} {n} problemA problemB problemLb problemUb x :=
  LPInfeasCert.checkInfeasible_sound problemA problemB problemLb problemUb qpCert {thm_name}_check"""

    elif st == "UNBOUNDED":
        x0 = [_q(v) for v in w["x0"]]
        ray = [_q(v) for v in w["ray"]]
        cr = sum((c[j] * ray[j] for j in range(n)), Fraction(0))
        psd_defs, psd_str = _build_qp_psd_proof(n, Qrows)
        ax0_defs, ax0_ws = _emit_sparse_matvec_witnesses(Arows, x0, "ax0")
        ar_defs, ar_ws = _emit_sparse_matvec_witnesses(Arows, ray, "ar")
        qr_defs, qr_ws = _emit_sparse_matvec_witnesses(Qrows, ray, "qr")
        extra_defs.extend(psd_defs + ax0_defs + ar_defs + qr_defs)
        cr_w = _make_sum_witness([c[j] * ray[j] for j in range(n)])
        body = f"""def qpCert : QPUnbCert := {{
  m := {m},
  n := {n},
  Qpsd := {psd_str},
  x0 := {_fmt_list([_fmt_q(v) for v in x0])},
  ray := {_fmt_list([_fmt_q(v) for v in ray])},
  cr := {_fmt_q(cr)},
  ax0Sums := {ax0_ws},
  arSums := {ar_ws},
  qrSums := {qr_ws},
  crSum := {cr_w}
}}

theorem {thm_name}_check : QPUnbCert.checkUnbounded problemQ problemA problemB problemC problemLb problemUb qpCert = true := by
  decide

/-- Pure-kernel certified CONVEX QP UNBOUNDEDNESS BELOW over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    (IsSymMat (sparseMat (K := K) {n} {n} problemQ) ∧
      IsPSD (sparseMat (K := K) {n} {n} problemQ)) ∧
    (∀ M : K, ∃ x : Fin {n} → K,
      IsLPFeasible {m} {n} problemA problemB problemLb problemUb x ∧
      qpObj (sparseMat {n} {n} problemQ) (vecOfListQ {n} problemC) x ≺ M) :=
  QPUnbCert.checkUnbounded_sound problemQ problemA problemB problemC problemLb problemUb qpCert {thm_name}_check"""
    else:
        raise ValueError(f"Unsupported QP status: {st}")

    defs_block = "\n".join(extra_defs)
    return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {st}
Problem SHA-256    : {cert['problem_sha256']}
Dimensions         : m = {m}, n = {n}
-/
import FacetExLean.QP

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

{rec_opt}{defs_block}

def problemQ : SparseMatQ := {Q_str}
def problemA : SparseMatQ := {A_str}
def problemB : List Q := {_fmt_list([_fmt_q(v) for v in b])}
def problemC : List Q := {_fmt_list([_fmt_q(v) for v in c])}
def problemLb : List (Option Q) := {_fmt_list([_fmt_opt_q(v) for v in lb])}
def problemUb : List (Option Q) := {_fmt_list([_fmt_opt_q(v) for v in ub])}

{body}

end FacetEx.Certs.{module_ns}
"""


# =============================================================================
# 7. FacetEx-SOCP-Cert-v1 (Exact Zero-Sqrt Second-Order Cone Program)
# =============================================================================

def _emit_cone_witnesses(n_lin: int, cone_dims: List[int], vec: List[Fraction]) -> str:
    items: List[str] = []
    off = n_lin
    for k in cone_dims:
        sq_terms = [vec[off + r] * vec[off + r] for r in range(1, k)]
        sq_sum = sum(sq_terms, Fraction(0))
        sw = _make_sum_witness(sq_terms)
        items.append(f"{{ sqSum := {_fmt_q(sq_sum)}, sumW := {sw} }}")
        off += k
    return _fmt_list(items, multiline=True, indent=4)


def _generate_socp_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    st = cert["status"]
    m, n = int(prob["m"]), int(prob["n"])
    n_lin = int(prob["n_lin"])
    cone_dims = [int(k) for k in prob["cone_dims"]]
    a_vals = [_q(v) for v in prob["a_vals"]]
    Arows = _coo_to_sparse_rows(m, n, prob["a_rows"], prob["a_cols"], a_vals)
    Acols = _transpose_sparse_rows_like_lean(m, n, Arows)
    b = [_q(v) for v in prob["b"]]
    c = [_q(v) for v in prob["c"]]

    A_defs, A_str = _emit_sparse_mat_defs("matA", Arows)
    extra_defs: List[str] = list(A_defs)
    if m >= 120 or n >= 120:
        rec_opt = "set_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n\n"
    elif m >= 24 or n >= 24:
        rec_opt = "set_option maxRecDepth 4096\nset_option maxHeartbeats 4000000\n\n"
    else:
        rec_opt = ""

    if st == "OPTIMAL":
        x = [_q(v) for v in w["x"]]
        y = [_q(v) for v in w["y"]]
        s = [_q(v) for v in w["s"]]
        pobj = _q(w["primal_objective"])
        dobj = _q(w["dual_objective"])
        aty = [sum((v * y[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]

        ax_defs, ax_ws = _emit_sparse_matvec_witnesses(Arows, x, "ax")
        aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, y, "aty")
        extra_defs.extend(ax_defs + aty_defs)
        pobj_w = _make_sum_witness([c[j] * x[j] for j in range(n)])
        dobj_w = _make_sum_witness([b[i] * y[i] for i in range(m)])
        x_cones = _emit_cone_witnesses(n_lin, cone_dims, x)
        s_cones = _emit_cone_witnesses(n_lin, cone_dims, s)

        body = f"""def socpCert : SOCPOptCert := {{
  m := {m},
  n := {n},
  nLin := {n_lin},
  coneDims := {_fmt_list([str(k) for k in cone_dims])},
  x := {_fmt_list([_fmt_q(v) for v in x])},
  y := {_fmt_list([_fmt_q(v) for v in y])},
  s := {_fmt_list([_fmt_q(v) for v in s])},
  aty := {_fmt_list([_fmt_q(v) for v in aty])},
  pObj := {_fmt_q(pobj)},
  dObj := {_fmt_q(dobj)},
  xCones := {x_cones},
  sCones := {s_cones},
  axSums := {ax_ws},
  atySums := {aty_ws},
  pObjSum := {pobj_w},
  dObjSum := {dobj_w}
}}

theorem {thm_name}_check : SOCPOptCert.checkOptimal problemA problemB problemC socpCert = true := by
  decide

/-- Pure-kernel zero-sqrt certified SOCP PRIMAL+DUAL BRACKET `[dObj, pObj]` over ANY ordered field `K`:
    `x*` is SOCP-feasible with `<c, x*> = pObj`, and every feasible `x'` satisfies `dObj ≤ <c, x'>`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    (IsSOCPFeasible (K := K) {m} {n} {n_lin} problemConeDims problemA problemB (vecOfListQ {n} socpCert.x) ∧
      dotFin (vecOfListQ (K := K) {n} problemC) (vecOfListQ {n} socpCert.x) = ofQ ({_fmt_q(pobj)})) ∧
    (∀ x' : Fin {n} → K,
      IsSOCPFeasible {m} {n} {n_lin} problemConeDims problemA problemB x' →
      ofQ ({_fmt_q(dobj)}) ≼ dotFin (vecOfListQ {n} problemC) x') ∧
    (ofQ (K := K) ({_fmt_q(dobj)}) ≼ ofQ ({_fmt_q(pobj)})) :=
  SOCPOptCert.checkOptimal_sound problemA problemB problemC socpCert {thm_name}_check"""

    elif st == "INFEASIBLE":
        y = [_q(v) for v in w["y_farkas"]]
        s = [_q(v) for v in w["s_farkas"]]
        aty = [sum((v * y[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
        by_val = sum((b[i] * y[i] for i in range(m)), Fraction(0))
        aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, y, "aty")
        extra_defs.extend(aty_defs)
        by_w = _make_sum_witness([b[i] * y[i] for i in range(m)])
        s_cones = _emit_cone_witnesses(n_lin, cone_dims, s)
        body = f"""def socpCert : SOCPInfeasCert := {{
  m := {m},
  n := {n},
  nLin := {n_lin},
  coneDims := {_fmt_list([str(k) for k in cone_dims])},
  y := {_fmt_list([_fmt_q(v) for v in y])},
  s := {_fmt_list([_fmt_q(v) for v in s])},
  aty := {_fmt_list([_fmt_q(v) for v in aty])},
  byVal := {_fmt_q(by_val)},
  sCones := {s_cones},
  atySums := {aty_ws},
  bySum := {by_w}
}}

theorem {thm_name}_check : SOCPInfeasCert.checkInfeasible problemA problemB socpCert = true := by
  decide

/-- Pure-kernel zero-sqrt certified CONIC FARKAS SOCP INFEASIBILITY over ANY ordered field `K`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    ¬ ∃ x : Fin {n} → K,
      IsSOCPFeasible {m} {n} {n_lin} problemConeDims problemA problemB x :=
  SOCPInfeasCert.checkInfeasible_sound problemA problemB socpCert {thm_name}_check"""
    else:
        raise ValueError(f"Unsupported SOCP status: {st}")

    defs_block = "\n".join(extra_defs)
    return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {st}
Problem SHA-256    : {cert['problem_sha256']}
Dimensions         : m = {m}, n = {n}, n_lin = {n_lin}, cones = {cone_dims}
-/
import FacetExLean.SOCP

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

{rec_opt}{defs_block}

def problemConeDims : List Nat := {_fmt_list([str(k) for k in cone_dims])}
def problemA : SparseMatQ := {A_str}
def problemB : List Q := {_fmt_list([_fmt_q(v) for v in b])}
def problemC : List Q := {_fmt_list([_fmt_q(v) for v in c])}

{body}

end FacetEx.Certs.{module_ns}
"""


# =============================================================================
# 8. FacetEx-Hybrid-ModP-Cert-v1 (Coupled LP / SOS |><| Mod-p Infeasibility)
# =============================================================================

def _fmt_int(v: int) -> str:
    iv = int(v)
    return f"({iv})" if iv < 0 else str(iv)


def _fmt_modp_sys(sys_rows: List[Tuple[List[Tuple[int, int]], int]]) -> str:
    items = []
    for row, rhs in sys_rows:
        r_items = [f"({c}, {_fmt_int(v)})" for c, v in row]
        items.append(f"({_fmt_list(r_items)}, {_fmt_int(rhs)})")
    return _fmt_list(items, multiline=True, indent=4)


def _coo_to_modp_sys(
    m: int, n: int, p: int, rows: List[int], cols: List[int], vals: List[int], b: List[int]
) -> List[Tuple[List[Tuple[int, int]], int]]:
    acc = [{} for _ in range(m)]
    for r, c, v in zip(rows, cols, vals):
        ri, ci = int(r), int(c)
        acc[ri][ci] = (acc[ri].get(ci, 0) + int(v)) % p
    out: List[Tuple[List[Tuple[int, int]], int]] = []
    for i in range(m):
        items = sorted((c, v) for c, v in acc[i].items() if v != 0)
        out.append((items, int(b[i]) % p))
    return out


def _emit_dual_bound_witness_def(
    name: str,
    m: int,
    n: int,
    Arows: List[List[Tuple[int, Fraction]]],
    b: List[Fraction],
    lb: List[Optional[Fraction]],
    ub: List[Optional[Fraction]],
    c_q: List[Fraction],
    y_q: List[Fraction],
    extra_defs: List[str],
) -> str:
    Acols = _transpose_sparse_rows_like_lean(m, n, Arows)
    aty = [sum((v * y_q[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
    s = [c_q[j] - aty[j] for j in range(n)]
    by_val = sum((b[i] * y_q[i] for i in range(m)), Fraction(0))
    bnd_terms: List[Fraction] = []
    for j in range(n):
        if s[j] > 0:
            bnd_terms.append(s[j] * lb[j])
        elif s[j] < 0:
            bnd_terms.append(s[j] * ub[j])
        else:
            bnd_terms.append(Fraction(0))
    bnd_sum = sum(bnd_terms, Fraction(0))
    d_lb = by_val + bnd_sum
    aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, y_q, f"{name}_aty")
    extra_defs.extend(aty_defs)
    by_w = _make_sum_witness([b[i] * y_q[i] for i in range(m)])
    bnd_w = _make_sum_witness(bnd_terms)
    extra_defs.append(
        f"def {name} : DualBoundWitness := {{\n"
        f"  y := {_fmt_list([_fmt_q(v) for v in y_q])},\n"
        f"  aty := {_fmt_list([_fmt_q(v) for v in aty])},\n"
        f"  s := {_fmt_list([_fmt_q(v) for v in s])},\n"
        f"  byVal := {_fmt_q(by_val)},\n"
        f"  bndSum := {_fmt_q(bnd_sum)},\n"
        f"  dLb := {_fmt_q(d_lb)},\n"
        f"  atySums := {aty_ws},\n"
        f"  bySum := {by_w},\n"
        f"  bndSumW := {bnd_w}\n"
        f"}}"
    )
    return name


def _emit_lp_infeas_cert_def(
    name: str,
    m: int,
    n: int,
    Arows: List[List[Tuple[int, Fraction]]],
    b: List[Fraction],
    lb: List[Optional[Fraction]],
    ub: List[Optional[Fraction]],
    y_f: List[Fraction],
    extra_defs: List[str],
) -> str:
    if all(v == 0 for v in y_f):
        bad_col = next(j for j in range(n) if lb[j] is not None and ub[j] is not None and lb[j] > ub[j])
        extra_defs.append(f"def {name} : LPInfeasCert := LPInfeasCert.badBounds {m} {n} {bad_col}")
        return name
    Acols = _transpose_sparse_rows_like_lean(m, n, Arows)
    aty = [sum((v * y_f[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
    by_val = sum((b[i] * y_f[i] for i in range(m)), Fraction(0))
    bnd_terms: List[Fraction] = []
    for j in range(n):
        if aty[j] > 0:
            bnd_terms.append(aty[j] * ub[j])
        elif aty[j] < 0:
            bnd_terms.append(aty[j] * lb[j])
        else:
            bnd_terms.append(Fraction(0))
    bnd_sum = sum(bnd_terms, Fraction(0))
    aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, y_f, f"{name}_aty")
    extra_defs.extend(aty_defs)
    by_w = _make_sum_witness([b[i] * y_f[i] for i in range(m)])
    bnd_w = _make_sum_witness(bnd_terms)
    extra_defs.append(
        f"def {name} : LPInfeasCert :=\n"
        f"  LPInfeasCert.farkas {m} {n}\n"
        f"    {_fmt_list([_fmt_q(v) for v in y_f])}\n"
        f"    {_fmt_list([_fmt_q(v) for v in aty])}\n"
        f"    {_fmt_q(by_val)}\n"
        f"    {_fmt_q(bnd_sum)}\n"
        f"    {aty_ws}\n"
        f"    {by_w}\n"
        f"    {bnd_w}"
    )
    return name


def _emit_sos_bound_block_def(
    name: str,
    n: int,
    blk: dict,
    c_int: List[int],
    poly_eqs: List[List[Tuple[List[int], Fraction]]],
    poly_ineqs: List[List[Tuple[List[int], Fraction]]],
    extra_defs: List[str],
) -> str:
    sense = int(blk["sense"])
    gamma = _q(blk["gamma"])
    basis = [[int(e) for e in m] for m in blk["basis_monomials"]]
    N = len(basis)
    ldl = blk["Q_ldl"]
    D = [_q(v) for v in ldl["D"]]
    perm = [int(p) for p in ldl["perm"]]
    L = _unpack_ldl_L(ldl, N)

    # Expand v(x)^T Q v(x) = sum_{k: D[k]>0} D[k] * (sum_i L[i][k] * v_{perm[i]}(x))^2
    sos_terms: List[Tuple[Fraction, List[Tuple[List[int], Fraction]]]] = []
    for k in range(N):
        if D[k] > 0:
            qk = [(basis[perm[i]], L[i][k]) for i in range(N) if L[i][k] != 0]
            if qk:
                sos_terms.append((D[k], qk))

    bool_mu = sorted((int(k), _q(v)) for k, v in blk.get("bool_mu", {}).items() if _q(v) != 0)
    eq_mults: List[List[Tuple[List[int], Fraction]]] = [
        [([int(e) for e in m], _q(v)) for m, v in em] for em in blk.get("eq_multipliers", [])
    ]
    ineq_mults = [_q(v) for v in blk.get("ineq_multipliers", [])]

    # Mirror HybridModP.lean `linearTargetPoly` & `SOSBoundBlock.expandRHS` identically!
    zmon = [0] * n
    target_terms: List[Tuple[List[int], Fraction]] = [(zmon, Fraction(-sense) * gamma)]
    for j in range(n):
        um = [1 if t == j else 0 for t in range(n)]
        target_terms.append((um, Fraction(sense * c_int[j])))

    rhs_terms: List[Tuple[List[int], Fraction]] = []
    for dk, qk in sos_terms:
        for ma, ca in qk:
            for mb, cb in qk:
                rhs_terms.append(([a + b for a, b in zip(ma, mb)], dk * (ca * cb)))
    for j, mv in bool_mu:
        u2 = [2 if t == j else 0 for t in range(n)]
        u1 = [1 if t == j else 0 for t in range(n)]
        rhs_terms.append((u2, mv))
        rhs_terms.append((u1, -mv))
    for lm, h in zip(eq_mults, poly_eqs):
        for ma, ca in lm:
            for mb, cb in h:
                rhs_terms.append(([a + b for a, b in zip(ma, mb)], ca * cb))
    for tv, g in zip(ineq_mults, poly_ineqs):
        for mb, cb in g:
            rhs_terms.append((mb, tv * cb))

    mon_set = sorted({tuple(m) for m, _ in target_terms} | {tuple(m) for m, _ in rhs_terms})
    monomials = [list(m) for m in mon_set]

    coeff_checks: List[str] = []
    for m in monomials:
        t_list = [c for mon, c in target_terms if mon == m]
        r_list = [c for mon, c in rhs_terms if mon == m]
        c_tgt = sum(t_list, Fraction(0))
        c_rhs = sum(r_list, Fraction(0))
        if c_tgt != c_rhs:
            raise ValueError(f"Hybrid SOS mismatch at monomial {m}: {c_tgt} != {c_rhs}")
        coeff_checks.append(f"({_fmt_q(c_tgt)}, {_make_sum_witness(t_list)}, {_make_sum_witness(r_list)})")

    def fmt_poly_local(pts: List[Tuple[List[int], Fraction]]) -> str:
        return _fmt_list([f"({_fmt_list([str(e) for e in m])}, {_fmt_q(c)})" for m, c in pts])

    sos_items = [f"{{ weight := {_fmt_q(dk)}, poly := {fmt_poly_local(qk)} }}" for dk, qk in sos_terms]
    bm_items = [f"({j}, {_fmt_q(mv)})" for j, mv in bool_mu]
    em_items = [fmt_poly_local(em) for em in eq_mults]
    im_items = [_fmt_q(tv) for tv in ineq_mults]
    mon_items = [_fmt_list([str(e) for e in m]) for m in monomials]

    extra_defs.append(
        f"def {name} : SOSBoundBlock := {{\n"
        f"  sense := {_fmt_int(sense)},\n"
        f"  gamma := {_fmt_q(gamma)},\n"
        f"  sosTerms := {_fmt_list(sos_items, multiline=True, indent=4)},\n"
        f"  boolMu := {_fmt_list(bm_items)},\n"
        f"  eqMults := {_fmt_list(em_items, multiline=True, indent=4)},\n"
        f"  ineqMults := {_fmt_list(im_items)},\n"
        f"  monomials := {_fmt_list(mon_items)},\n"
        f"  coeffChecks := {_fmt_list(coeff_checks, multiline=True, indent=4)}\n"
        f"}}"
    )
    return name


def _generate_hybrid_modp_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    mode = prob["mode"]
    p = int(prob["modulus"])
    n = int(prob["n"])
    bin_vars = [int(j) for j in prob["binary_vars"]]
    bin_set = set(bin_vars)
    mp = prob["modp"]
    mp_sys = _coo_to_modp_sys(int(mp["m"]), n, p, mp["rows"], mp["cols"], mp["vals"], mp["b"])
    extra_defs: List[str] = []

    if mode == "LP_MODP":
        lp = prob["lp"]
        m_lp = int(lp["m"])
        Arows = _coo_to_sparse_rows(m_lp, n, lp["rows"], lp["cols"], [_q(v) for v in lp["vals"]])
        b_vec = [_q(v) for v in lp["b"]]
        lb = [None if v is None else _q(v) for v in lp["lb"]]
        ub = [None if v is None else _q(v) for v in lp["ub"]]
        for j in bin_set:
            if lb[j] is None or lb[j] < Fraction(0):
                lb[j] = Fraction(0)
            if ub[j] is None or ub[j] > Fraction(1):
                ub[j] = Fraction(1)

        A_defs, A_str = _emit_sparse_mat_defs("matA", Arows)
        extra_defs.extend(A_defs)

        cur_m = m_lp
        cur_Arows = [list(r) for r in Arows]
        cur_b = list(b_vec)
        step_exprs: List[str] = []

        for idx, st in enumerate(w.get("steps", [])):
            kind = st["kind"]
            if kind == "lp_row_modp":
                u_lp = [_q(v) for v in st["u_lp"]]
                c_int = [int(v) for v in st["c_int"]]
                g_int = int(st["gamma_int"])
                Acols = _transpose_sparse_rows_like_lean(cur_m, n, cur_Arows)
                aty = [sum((v * u_lp[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
                aty_defs, aty_ws = _emit_sparse_matvec_witnesses(Acols, u_lp, f"st{idx}_aty")
                extra_defs.extend(aty_defs)
                ub_w = _make_sum_witness([cur_b[i] * u_lp[i] for i in range(cur_m)])
                step_exprs.append(
                    f"HybridLPStep.lpRowModP {_fmt_list([_fmt_q(v) for v in u_lp])} "
                    f"{_fmt_list([_fmt_q(v) for v in aty])} "
                    f"{_fmt_list([_fmt_int(v) for v in c_int])} {_fmt_int(g_int)} {aty_ws} {ub_w}"
                )
            elif kind == "lp_dual_pinch":
                c_int = [int(v) for v in st["c_int"]]
                g_int = int(st["gamma_int"])
                c_q = [Fraction(v) for v in c_int]
                neg_c_q = [-v for v in c_q]
                lo_nm = _emit_dual_bound_witness_def(
                    f"st{idx}_lo", cur_m, n, cur_Arows, cur_b, lb, ub, c_q, [_q(v) for v in st["y_lo"]], extra_defs
                )
                hi_nm = _emit_dual_bound_witness_def(
                    f"st{idx}_hi", cur_m, n, cur_Arows, cur_b, lb, ub, neg_c_q, [_q(v) for v in st["y_hi"]], extra_defs
                )
                step_exprs.append(
                    f"HybridLPStep.lpDualPinch {_fmt_list([_fmt_int(v) for v in c_int])} {_fmt_int(g_int)} {lo_nm} {hi_nm}"
                )
                # Mirror `denseIntToSparseRowQ n cInt` exactly!
                cur_Arows.append([(j, Fraction(c_int[j])) for j in range(n)])
                cur_b.append(Fraction(g_int))
                cur_m += 1
            elif kind == "modp_unit_to_lp":
                col = int(st["col"])
                val = int(st["val"])
                y_mp = [int(v) % p for v in st["y_modp"]]
                step_exprs.append(
                    f"HybridLPStep.modPUnitToLP {col} {_fmt_int(val)} {_fmt_list([_fmt_int(v) for v in y_mp])}"
                )
                cur_Arows.append([(col, Fraction(1))])
                cur_b.append(Fraction(val))
                cur_m += 1
            elif kind == "mod2_pair_to_lp":
                c1, c2, rhs = int(st["col1"]), int(st["col2"]), int(st["rhs"])
                y_mp = [int(v) % p for v in st["y_modp"]]
                step_exprs.append(
                    f"HybridLPStep.mod2PairToLP {c1} {c2} {_fmt_int(rhs)} {_fmt_list([_fmt_int(v) for v in y_mp])}"
                )
                if rhs == 0:
                    cur_Arows.append([(c1, Fraction(1)), (c2, Fraction(-1))])
                    cur_b.append(Fraction(0))
                else:
                    cur_Arows.append([(c1, Fraction(1)), (c2, Fraction(1))])
                    cur_b.append(Fraction(1))
                cur_m += 1
            else:
                raise ValueError(f"Unsupported Hybrid LP step: {kind}")

        term = w["termination"]
        fin = w["final"]
        if term == "modp_refutation":
            term_expr = f"HybridLPTerm.modPRefutation {_fmt_list([_fmt_int(int(v) % p) for v in fin['y_refute']])}"
        elif term == "lp_farkas":
            fk_nm = _emit_lp_infeas_cert_def(
                "term_farkas", cur_m, n, cur_Arows, cur_b, lb, ub, [_q(v) for v in fin["y_farkas"]], extra_defs
            )
            term_expr = f"HybridLPTerm.lpFarkas {fk_nm}"
        elif term == "lp_integer_gap":
            c_int = [int(v) for v in fin["c_int"]]
            c_q = [Fraction(v) for v in c_int]
            neg_c_q = [-v for v in c_q]
            y_lo = [_q(v) for v in fin["y_lo"]]
            y_hi = [_q(v) for v in fin["y_hi"]]
            lo_nm = _emit_dual_bound_witness_def("term_lo", cur_m, n, cur_Arows, cur_b, lb, ub, c_q, y_lo, extra_defs)
            hi_nm = _emit_dual_bound_witness_def("term_hi", cur_m, n, cur_Arows, cur_b, lb, ub, neg_c_q, y_hi, extra_defs)
            # Compute integer witness kInt = floor(-d_hi)
            Acols = _transpose_sparse_rows_like_lean(cur_m, n, cur_Arows)
            aty_hi = [sum((v * y_hi[r] for r, v in Acols[j]), Fraction(0)) for j in range(n)]
            s_hi = [neg_c_q[j] - aty_hi[j] for j in range(n)]
            d_hi = sum((cur_b[i] * y_hi[i] for i in range(cur_m)), Fraction(0))
            for j in range(n):
                if s_hi[j] > 0:
                    d_hi += s_hi[j] * lb[j]
                elif s_hi[j] < 0:
                    d_hi += s_hi[j] * ub[j]
            neg_d_hi = -d_hi
            k_int = neg_d_hi.numerator // neg_d_hi.denominator
            term_expr = f"HybridLPTerm.lpIntGap {_fmt_list([_fmt_int(v) for v in c_int])} {_fmt_int(k_int)} {lo_nm} {hi_nm}"
        elif term == "binary_residue_contradiction":
            col = int(fin["col"])
            res = int(fin["residue"])
            y_mp = [int(v) % p for v in fin["y_modp"]]
            term_expr = f"HybridLPTerm.binaryResidue {col} {_fmt_int(res)} {_fmt_list([_fmt_int(v) for v in y_mp])}"
        else:
            raise ValueError(f"Unsupported Hybrid LP termination: {term}")

        defs_block = "\n".join(extra_defs)
        return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Mode / Status      : {mode} / {cert['status']}
Problem SHA-256    : {cert['problem_sha256']}
Dimensions         : m_lp = {m_lp}, n = {n}, p = {p}, steps = {len(step_exprs)}
-/
import FacetExLean.HybridModP

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

{defs_block}

def problemBinVars : List Nat := {_fmt_list([str(j) for j in bin_vars])}
def problemA : SparseMatQ := {A_str}
def problemB : List Q := {_fmt_list([_fmt_q(v) for v in b_vec])}
def problemLb : List (Option Q) := {_fmt_list([_fmt_opt_q(v) for v in lb])}
def problemUb : List (Option Q) := {_fmt_list([_fmt_opt_q(v) for v in ub])}
def problemModP : ModPSystem :=
  {_fmt_modp_sys(mp_sys)}

def hybridCert : HybridLPModPCert := {{
  steps := {_fmt_list(step_exprs, multiline=True, indent=4)},
  term := {term_expr}
}}

theorem {thm_name}_check :
    checkHybridLPModP {m_lp} {n} {_fmt_int(p)} problemBinVars problemA problemB problemLb problemUb problemModP hybridCert = true := by
  decide

/-- Pure-kernel certified Coupled `LP |><| Mod-{p}` Infeasibility over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    ¬ ∃ xInt : Fin {n} → Int,
      IsLPFeasible (K := K) {m_lp} {n} problemA problemB problemLb problemUb (fun j => ofInt (xInt j)) ∧
      IsBinaryInt problemBinVars xInt ∧
      SatModP {_fmt_int(p)} problemModP xInt :=
  checkHybridLPModP_sound {m_lp} {n} {_fmt_int(p)} problemBinVars problemA problemB problemLb problemUb problemModP hybridCert {thm_name}_check

end FacetEx.Certs.{module_ns}
"""

    if mode == "SOS_MODP":
        sos = prob["sos"]
        poly_eqs = [[([int(e) for e in m], _q(v)) for m, v in h] for h in sos["poly_eqs"]]
        poly_ineqs = [[([int(e) for e in m], _q(v)) for m, v in g] for g in sos["poly_ineqs"]]

        def fmt_poly_top(pts: List[Tuple[List[int], Fraction]]) -> str:
            return _fmt_list([f"({_fmt_list([str(e) for e in m])}, {_fmt_q(c)})" for m, c in pts])

        step_exprs: List[str] = []
        for idx, st in enumerate(w.get("steps", [])):
            c_int = [int(v) for v in st["c_int"]]
            g_int = int(st["gamma_int"])
            lo_nm = _emit_sos_bound_block_def(f"st{idx}_lo", n, st["lower_sos"], c_int, poly_eqs, poly_ineqs, extra_defs)
            hi_nm = _emit_sos_bound_block_def(f"st{idx}_hi", n, st["upper_sos"], c_int, poly_eqs, poly_ineqs, extra_defs)
            step_exprs.append(
                f"{{ cInt := {_fmt_list([_fmt_int(v) for v in c_int])}, gammaInt := {_fmt_int(g_int)}, loBlock := {lo_nm}, hiBlock := {hi_nm} }}"
            )

        y_ref = [int(v) % p for v in w["final"]["y_refute"]]
        defs_block = "\n".join(extra_defs)
        return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Mode / Status      : {mode} / {cert['status']}
Problem SHA-256    : {cert['problem_sha256']}
Dimensions         : n = {n}, deg = {sos['degree']}, p = {p}, steps = {len(step_exprs)}
-/
import FacetExLean.HybridModP

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

{defs_block}

def problemBinVars : List Nat := {_fmt_list([str(j) for j in bin_vars])}
def problemPolyEqs : List PolyQ := {_fmt_list([fmt_poly_top(h) for h in poly_eqs], multiline=True, indent=4)}
def problemPolyIneqs : List PolyQ := {_fmt_list([fmt_poly_top(g) for g in poly_ineqs], multiline=True, indent=4)}
def problemModP : ModPSystem :=
  {_fmt_modp_sys(mp_sys)}

def hybridCert : HybridSOSModPCert := {{
  steps := {_fmt_list(step_exprs, multiline=True, indent=4)},
  yRefute := {_fmt_list([_fmt_int(v) for v in y_ref])}
}}

theorem {thm_name}_check :
    checkHybridSOSModP {n} {_fmt_int(p)} problemBinVars problemPolyEqs problemPolyIneqs problemModP hybridCert = true := by
  decide

/-- Pure-kernel certified Coupled `SOS |><| Mod-{p}` Infeasibility over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    ¬ ∃ xInt : Fin {n} → Int,
      IsBinaryInt problemBinVars xInt ∧
      (∀ h ∈ problemPolyEqs, evalPoly (xIntToNatFun (K := K) xInt) h = z) ∧
      (∀ g ∈ problemPolyIneqs, z ≼ evalPoly (xIntToNatFun (K := K) xInt) g) ∧
      SatModP {_fmt_int(p)} problemModP xInt :=
  checkHybridSOSModP_sound {n} {_fmt_int(p)} problemBinVars problemPolyEqs problemPolyIneqs problemModP hybridCert {thm_name}_check

end FacetEx.Certs.{module_ns}
"""

    raise ValueError(f"Unsupported Hybrid ModP mode: {mode}")


# =============================================================================
# 9. FacetEx-ILP-Cert-v1 (Exact 0-1 Binary / Mixed-Binary ILP Branch-and-Cut)
# =============================================================================

def _generate_binary_ilp_lean(cert: dict, module_ns: str, thm_name: str, src_name: str) -> str:
    prob = cert["problem"]
    w = cert["witness"]
    st = cert["status"]
    m_init = int(prob["m_init"])
    n_tot = int(prob["n_tot"])
    p = int(prob["modulus"])
    bin_vars = [int(j) for j in prob["binary_vars"]]
    bin_set = set(bin_vars)

    Arows = _coo_to_sparse_rows(m_init, n_tot, prob["rows"], prob["cols"], [_q(v) for v in prob["vals"]])
    b_init = [_q(v) for v in prob["b"]]
    c_init = [_q(v) for v in prob["c"]]
    lb_init = [None if v is None else _q(v) for v in prob["lb"]]
    ub_init = [None if v is None else _q(v) for v in prob["ub"]]
    for j in bin_set:
        if lb_init[j] is None or lb_init[j] < Fraction(0):
            lb_init[j] = Fraction(0)
        if ub_init[j] is None or ub_init[j] > Fraction(1):
            ub_init[j] = Fraction(1)

    mp = prob["modp"]
    mp_sys = _coo_to_modp_sys(int(mp["m"]), n_tot, p, mp["rows"], mp["cols"], mp["vals"], mp["b"])

    extra_defs: List[str] = []
    A_defs, A_str = _emit_sparse_mat_defs("matA", Arows)
    extra_defs.extend(A_defs)

    # 1. LP-row-to-Mod-p integer lifts
    lift_exprs: List[str] = []
    for ri, sc in w.get("lp_int_modp_sources", []):
        ri, sc = int(ri), int(sc)
        c_int = [0] * n_tot
        for col, val in Arows[ri]:
            v_sc = val * sc
            c_int[col] += int(v_sc.numerator)
        g_int = int((b_init[ri] * sc).numerator)
        lift_exprs.append(
            f"{{ rowIdx := {ri}, scale := {_fmt_int(sc)}, cInt := {_fmt_list([_fmt_int(v) for v in c_int])}, gammaInt := {_fmt_int(g_int)} }}"
        )
    base_mp_len = len(mp_sys) + len(lift_exprs)

    # 2. Root Chvatal-Gomory cuts (mirroring BinaryILP.lean `applyCGCutState` bit-for-bit!)
    cur_m = m_init
    cur_n = n_tot
    cur_Arows = [list(r) for r in Arows]
    cur_b = list(b_init)
    cur_c = list(c_init)
    cur_lb = list(lb_init)
    cur_ub = list(ub_init)
    cut_exprs: List[str] = []

    for idx_c, ct in enumerate(w.get("cuts", [])):
        a_cut = [int(v) for v in ct["a_cut"]]
        beta_cut = int(ct["beta_cut"])
        u_dual = [_q(v) for v in ct["u_dual"]]
        neg_a_q = [Fraction(-a_cut[j]) if j < len(a_cut) else Fraction(0) for j in range(cur_n)]
        uw_nm = _emit_dual_bound_witness_def(
            f"cgCut_{idx_c}_uW", cur_m, cur_n, cur_Arows, cur_b, cur_lb, cur_ub, neg_a_q, u_dual, extra_defs
        )
        cut_exprs.append(
            f"{{ aCut := {_fmt_list([_fmt_int(v) for v in a_cut])}, betaCut := {_fmt_int(beta_cut)}, uW := {uw_nm} }}"
        )
        # Mirror `denseIntToSparseRowQ cur_n aCut ++ [(cur_n, Q.one)]`
        new_row = [(j, Fraction(a_cut[j] if j < len(a_cut) else 0)) for j in range(cur_n)] + [(cur_n, Fraction(1))]
        cur_Arows.append(new_row)
        cur_b.append(Fraction(beta_cut))
        cur_c.append(Fraction(0))
        cur_lb.append(Fraction(0))
        cur_ub.append(None)
        cur_m += 1
        cur_n += 1

    # 3. Recursive Branch-and-Cut Proof Tree emitter (tracking exact path fixings!)
    node_counter = [0]

    def _emit_tree_node(
        nd: dict,
        node_lb: List[Optional[Fraction]],
        node_ub: List[Optional[Fraction]],
        path_fixed: List[Tuple[int, int]],
    ) -> str:
        nid = node_counter[0]
        node_counter[0] += 1
        nm = f"ilpNode_{nid}"
        kind = nd["kind"]
        if kind == "branch":
            bvar = int(nd["var"])
            lb0, ub0 = list(node_lb), list(node_ub)
            lb0[bvar] = Fraction(0) if (lb0[bvar] is None or lb0[bvar] < 0) else lb0[bvar]
            ub0[bvar] = Fraction(0) if (ub0[bvar] is None or ub0[bvar] > 0) else ub0[bvar]
            l_nm = _emit_tree_node(nd["left_0"], lb0, ub0, path_fixed + [(bvar, 0)])
            lb1, ub1 = list(node_lb), list(node_ub)
            lb1[bvar] = Fraction(1) if (lb1[bvar] is None or lb1[bvar] < 1) else lb1[bvar]
            ub1[bvar] = Fraction(1) if (ub1[bvar] is None or ub1[bvar] > 1) else ub1[bvar]
            r_nm = _emit_tree_node(nd["right_1"], lb1, ub1, path_fixed + [(bvar, 1)])
            extra_defs.append(f"def {nm} : ILPNode := ILPNode.branch {bvar} {l_nm} {r_nm}")
            return nm
        if kind == "leaf_bound":
            dw_nm = _emit_dual_bound_witness_def(
                f"{nm}_dw", cur_m, cur_n, cur_Arows, cur_b, node_lb, node_ub, cur_c, [_q(v) for v in nd["y_dual"]], extra_defs
            )
            extra_defs.append(f"def {nm} : ILPNode := ILPNode.leafBound {dw_nm}")
            return nm
        if kind == "leaf_farkas":
            fk_nm = _emit_lp_infeas_cert_def(
                f"{nm}_fk", cur_m, cur_n, cur_Arows, cur_b, node_lb, node_ub, [_q(v) for v in nd["y_farkas"]], extra_defs
            )
            extra_defs.append(f"def {nm} : ILPNode := ILPNode.leafFarkas {fk_nm}")
            return nm
        if kind == "leaf_modp":
            y_ref = nd["y_refute"]
            sorted_cols = sorted(col for col, _ in path_fixed)
            col_to_y = {col: int(y_ref[base_mp_len + i]) % p for i, col in enumerate(sorted_cols)}
            y_path = [int(v) % p for v in y_ref[:base_mp_len]] + [col_to_y[col] for col, _ in path_fixed]
            extra_defs.append(f"def {nm} : ILPNode := ILPNode.leafModP {_fmt_list([_fmt_int(v) for v in y_path])}")
            return nm
        if kind == "leaf_modp_residue":
            col_b = int(nd["col"])
            res_b = int(nd["residue"])
            y_mp = nd["y_modp"]
            sorted_cols = sorted(col for col, _ in path_fixed)
            col_to_y = {col: int(y_mp[base_mp_len + i]) % p for i, col in enumerate(sorted_cols)}
            y_path = [int(v) % p for v in y_mp[:base_mp_len]] + [col_to_y[col] for col, _ in path_fixed]
            extra_defs.append(
                f"def {nm} : ILPNode := ILPNode.leafModPResidue {col_b} {_fmt_int(res_b)} {_fmt_list([_fmt_int(v) for v in y_path])}"
            )
            return nm
        raise ValueError(f"Unsupported ILP tree node kind: {kind}")

    root_nm = _emit_tree_node(w["tree"], cur_lb, cur_ub, [])

    if st == "OPTIMAL":
        x_opt = [_q(v) for v in w["x_opt"]]
        x_opt_int = [int(x_opt[j].numerator) if x_opt[j].denominator == 1 else 0 for j in range(n_tot)]
        obj = _q(w["objective"])
        ax_defs, ax_ws = _emit_sparse_matvec_witnesses(Arows, x_opt, "xopt_ax")
        extra_defs.extend(ax_defs)
        obj_w = _make_sum_witness([c_init[j] * x_opt[j] for j in range(n_tot)])

        obj_all_bin = all((j in bin_set) for j in range(cur_n) if cur_c[j] != 0)
        if obj_all_bin:
            den_lcm = 1
            for j in range(cur_n):
                if cur_c[j] != 0:
                    den_lcm = lcm(den_lcm, cur_c[j].denominator)
            obj_sc = int((obj * den_lcm).numerator)
            c_sc = [int((cur_c[j] * den_lcm).numerator) for j in range(cur_n)]
            int_step_expr = (
                f"some {{ denLcm := {den_lcm}, objScaled := {_fmt_int(obj_sc)}, "
                f"cScaled := {_fmt_list([_fmt_int(v) for v in c_sc])} }}"
            )
        else:
            int_step_expr = "none"

        body = f"""def ilpCert : BinaryILPOptCert := {{
  m := {m_init},
  n := {n_tot},
  p := {_fmt_int(p)},
  xOpt := {_fmt_list([_fmt_q(v) for v in x_opt])},
  xOptInt := {_fmt_list([_fmt_int(v) for v in x_opt_int])},
  obj := {_fmt_q(obj)},
  intStepInfo := {int_step_expr},
  lpIntLifts := {_fmt_list(lift_exprs, multiline=True, indent=4)},
  cuts := {_fmt_list(cut_exprs, multiline=True, indent=4)},
  tree := {root_nm},
  axSums := {ax_ws},
  objSum := {obj_w}
}}

theorem {thm_name}_check :
    ilpCert.checkOptimal problemA problemB problemC problemLb problemUb problemBinVars problemModP = true := by
  decide

/-- Pure-kernel certified EXACT 0-1 BINARY / MIXED-BINARY ILP OPTIMALITY over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    `xOpt` is feasible with `<c, xOpt> = obj`, and every feasible `(x, xInt)` satisfies `obj ≤ <c, x>`. -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    (IsBinaryILPFeasible (K := K) {m_init} {n_tot} problemA problemB problemLb problemUb problemBinVars {_fmt_int(p)} problemModP
        (vecOfListQ {n_tot} ilpCert.xOpt) (vecOfListInt {n_tot} ilpCert.xOptInt) ∧
      dotFin (vecOfListQ (K := K) {n_tot} problemC) (vecOfListQ {n_tot} ilpCert.xOpt) = ofQ ({_fmt_q(obj)})) ∧
    (∀ (x : Fin {n_tot} → K) (xInt : Fin {n_tot} → Int),
      IsBinaryILPFeasible {m_init} {n_tot} problemA problemB problemLb problemUb problemBinVars {_fmt_int(p)} problemModP x xInt →
      ofQ ({_fmt_q(obj)}) ≼ dotFin (vecOfListQ {n_tot} problemC) x) :=
  BinaryILPOptCert.checkOptimal_sound problemA problemB problemC problemLb problemUb problemBinVars problemModP ilpCert {thm_name}_check"""

    elif st == "INFEASIBLE":
        body = f"""def ilpCert : BinaryILPInfeasCert := {{
  m := {m_init},
  n := {n_tot},
  p := {_fmt_int(p)},
  lpIntLifts := {_fmt_list(lift_exprs, multiline=True, indent=4)},
  cuts := {_fmt_list(cut_exprs, multiline=True, indent=4)},
  tree := {root_nm}
}}

theorem {thm_name}_check :
    ilpCert.checkInfeasible problemA problemB problemC problemLb problemUb problemBinVars problemModP = true := by
  decide

/-- Pure-kernel certified EXACT 0-1 BINARY / MIXED-BINARY ILP INFEASIBILITY over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem {thm_name} {{K : Type}} [OrderedField K] :
    ¬ ∃ (x : Fin {n_tot} → K) (xInt : Fin {n_tot} → Int),
      IsBinaryILPFeasible {m_init} {n_tot} problemA problemB problemLb problemUb problemBinVars {_fmt_int(p)} problemModP x xInt :=
  BinaryILPInfeasCert.checkInfeasible_sound problemA problemB problemC problemLb problemUb problemBinVars problemModP ilpCert {thm_name}_check"""
    else:
        raise ValueError(f"Unsupported Binary ILP status: {st}")

    defs_block = "\n".join(extra_defs)
    return f"""/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : {src_name}
Format             : {cert['format']}
Status             : {st}
Problem SHA-256    : {cert['problem_sha256']}
Dimensions         : m_init = {m_init}, n_tot = {n_tot}, p = {p}, cuts = {len(cut_exprs)}, tree_nodes = {node_counter[0]}
-/
import FacetExLean.BinaryILP

namespace FacetEx.Certs.{module_ns}
open FacetEx FacetEx.OF

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

{defs_block}

def problemBinVars : List Nat := {_fmt_list([str(j) for j in bin_vars])}
def problemA : SparseMatQ := {A_str}
def problemB : List Q := {_fmt_list([_fmt_q(v) for v in b_init])}
def problemC : List Q := {_fmt_list([_fmt_q(v) for v in c_init])}
def problemLb : List (Option Q) := {_fmt_list([_fmt_opt_q(v) for v in lb_init])}
def problemUb : List (Option Q) := {_fmt_list([_fmt_opt_q(v) for v in ub_init])}
def problemModP : ModPSystem :=
  {_fmt_modp_sys(mp_sys)}

{body}

end FacetEx.Certs.{module_ns}
"""


def cert_to_lean_source(
    cert: dict,
    *,
    module_ns: Optional[str] = None,
    thm_name: Optional[str] = None,
    src_name: str = "<dict>",
    verify_first: bool = True,
) -> Tuple[str, str, str]:
    """
    Convert ANY of the 7 `.fxcert.json` certificate dicts into a standalone human-readable
    Lean 4 proof module. Returns `(lean_source, full_theorem_name, module_ns)`.
    """
    if verify_first:
        ok, msg = verify_certificate_dict(cert)
        if not ok:
            raise ValueError(f"Refusing to emit Lean proof for invalid certificate: {msg}")

    prob_name = cert.get("problem", {}).get("name", "unnamed_cert")
    ns = _sanitize_ident(module_ns or prob_name)
    thm = _sanitize_ident(thm_name or prob_name.lower())
    fmt = cert.get("format")

    if fmt == "FacetEx-Cert-v1":
        src = _generate_lp_lean(cert, ns, thm, src_name)
    elif fmt == "FacetEx-QP-Cert-v1":
        src = _generate_qp_lean(cert, ns, thm, src_name)
    elif fmt == "FacetEx-SOCP-Cert-v1":
        src = _generate_socp_lean(cert, ns, thm, src_name)
    elif fmt == "FacetEx-SOS-Cert-v1":
        src = _generate_sos_lean(cert, ns, thm, src_name)
    elif fmt == "FacetEx-IntervalSDP-Cert-v1":
        src = _generate_interval_sdp_lean(cert, ns, thm, src_name)
    elif fmt == "FacetEx-PolytopePSD-Cert-v1":
        src = _generate_polytope_psd_lean(cert, ns, thm, src_name)
    elif fmt == "FacetEx-SDP-Cert-v1":
        src = _generate_sdp_lean(cert, ns, thm, src_name)
    elif fmt == "FacetEx-Hybrid-ModP-Cert-v1":
        src = _generate_hybrid_modp_lean(cert, ns, thm, src_name)
    elif fmt == "FacetEx-ILP-Cert-v1":
        src = _generate_binary_ilp_lean(cert, ns, thm, src_name)
    else:
        raise NotImplementedError(f"Lean 4 bridge does not yet support format: {fmt}")

    return src, f"FacetEx.Certs.{ns}.{thm}", ns


def export_fxcert_to_lean(
    cert_path: str,
    lean_out_path: str,
    *,
    module_ns: Optional[str] = None,
    thm_name: Optional[str] = None,
    verify_first: bool = True,
) -> Tuple[str, str]:
    """Read `.fxcert.json` from `cert_path` and write a Lean 4 proof file to `lean_out_path`."""
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    src, full_thm, _ = cert_to_lean_source(
        cert,
        module_ns=module_ns,
        thm_name=thm_name,
        src_name=os.path.basename(cert_path),
        verify_first=verify_first,
    )
    out = Path(lean_out_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(src, encoding="utf-8")
    return str(out), full_thm


def _find_lean_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    elan_bin = Path.home() / ".elan" / "bin" / (name + (".exe" if os.name == "nt" else ""))
    if elan_bin.exists():
        return str(elan_bin)
    raise FileNotFoundError(f"Could not locate Lean 4 tool `{name}` on PATH or in ~/.elan/bin")


@dataclass
class LeanVerifyResult:
    ok: bool
    lean_path: str
    theorem_name: str
    axioms: List[str]
    leanchecker_ok: bool
    elapsed_s: float
    message: str


def verify_lean_module(
    module_name: str,
    theorem_names: List[str],
    *,
    lean_root: Optional[Path] = None,
    run_leanchecker: bool = True,
    fresh_leanchecker: bool = False,
) -> LeanVerifyResult:
    """
    Build `module_name` via `lake build`, audit `#print axioms` for every theorem in
    `theorem_names` (forbidding `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`),
    and replay the compiled `.olean` through `leanchecker` (using `--fresh` when
    `fresh_leanchecker=True` to replay all transitive imports from an empty kernel).
    """
    t0 = time.perf_counter()
    root = Path(lean_root) if lean_root is not None else LEAN_ROOT
    lake = _find_lean_tool("lake")
    leanchecker = _find_lean_tool("leanchecker") if run_leanchecker else None

    # 1. Build module with Lake
    proc = subprocess.run(
        [lake, "-d", str(root), "build", module_name],
        cwd=str(root),
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        return LeanVerifyResult(
            ok=False,
            lean_path=str(root),
            theorem_name=",".join(theorem_names),
            axioms=[],
            leanchecker_ok=False,
            elapsed_s=time.perf_counter() - t0,
            message=f"lake build failed:\n{proc.stdout}\n{proc.stderr}",
        )

    # 2. Strict `#print axioms` audit via `lake env lean --stdin`
    audit_code = f"import {module_name}\n" + "\n".join(f"#print axioms {t}" for t in theorem_names) + "\n"
    ax_proc = subprocess.run(
        [lake, "-d", str(root), "env", "lean", "--stdin"],
        cwd=str(root),
        input=audit_code,
        capture_output=True,
        text=True,
    )
    if ax_proc.returncode != 0:
        return LeanVerifyResult(
            ok=False,
            lean_path=str(root),
            theorem_name=",".join(theorem_names),
            axioms=[],
            leanchecker_ok=False,
            elapsed_s=time.perf_counter() - t0,
            message=f"axiom audit failed:\n{ax_proc.stdout}\n{ax_proc.stderr}",
        )

    found_axioms: set = set()
    audited_theorems: set = set()
    ax_out = ax_proc.stdout or ""
    for m_ax in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", ax_out, flags=re.S):
        audited_theorems.add(m_ax.group(1).strip())
        for item in m_ax.group(2).split(","):
            item = item.strip()
            if item:
                found_axioms.add(item)
    for m_none in re.finditer(r"'([^']+)'\s+does not depend on any axioms", ax_out):
        audited_theorems.add(m_none.group(1).strip())

    missing_theorems = [t for t in theorem_names if t not in audited_theorems]
    if missing_theorems:
        return LeanVerifyResult(
            ok=False,
            lean_path=str(root),
            theorem_name=",".join(theorem_names),
            axioms=sorted(found_axioms),
            leanchecker_ok=False,
            elapsed_s=time.perf_counter() - t0,
            message=f"Axiom audit failed closed — unparsed theorem(s) {missing_theorems} in:\n{ax_out}",
        )

    forbidden = found_axioms & FORBIDDEN_AXIOMS
    nonstandard = found_axioms - ALLOWED_STANDARD_AXIOMS
    if forbidden or nonstandard:
        return LeanVerifyResult(
            ok=False,
            lean_path=str(root),
            theorem_name=",".join(theorem_names),
            axioms=sorted(found_axioms),
            leanchecker_ok=False,
            elapsed_s=time.perf_counter() - t0,
            message=f"NON-STANDARD OR FORBIDDEN AXIOMS DETECTED: {sorted(nonstandard)}",
        )

    # 3. Independent kernel replay via `leanchecker`
    lc_ok = True
    if run_leanchecker and leanchecker is not None:
        lc_cmd = [lake, "-d", str(root), "env", leanchecker]
        if fresh_leanchecker:
            lc_cmd.append("--fresh")
        lc_cmd.append(module_name)
        lc_proc = subprocess.run(
            lc_cmd,
            cwd=str(root),
            capture_output=True,
            text=True,
        )
        if lc_proc.returncode != 0:
            lc_ok = False
            return LeanVerifyResult(
                ok=False,
                lean_path=str(root),
                theorem_name=",".join(theorem_names),
                axioms=sorted(found_axioms),
                leanchecker_ok=False,
                elapsed_s=time.perf_counter() - t0,
                message=f"leanchecker replay FAILED:\n{lc_proc.stdout}\n{lc_proc.stderr}",
            )

    dt = time.perf_counter() - t0
    ax_str = ", ".join(sorted(found_axioms)) if found_axioms else "NONE (axiom-free!)"
    lc_tag = "leanchecker --fresh" if (run_leanchecker and fresh_leanchecker) else ("leanchecker" if run_leanchecker else "no-replay")
    return LeanVerifyResult(
        ok=True,
        lean_path=str(root),
        theorem_name=",".join(theorem_names),
        axioms=sorted(found_axioms),
        leanchecker_ok=lc_ok,
        elapsed_s=dt,
        message=f"VERIFIED BY LEAN 4 KERNEL + {lc_tag} ({dt:.2f}s, axioms=[{ax_str}])",
    )


def verify_fxcert_dict_in_lean(
    cert: dict,
    *,
    src_name: str = "<dict>",
    lean_out_path: Optional[str] = None,
    module_ns: Optional[str] = None,
    thm_name: Optional[str] = None,
    lean_root: Optional[Path] = None,
    run_leanchecker: bool = True,
    fresh_leanchecker: bool = False,
) -> LeanVerifyResult:
    """
    End-to-end single-call Lean 4 kernel verification of ANY `.fxcert.json` dict (all 7 formats):
      1. Pure-Python SHA-256 & rational check (`facetex.verify`),
      2. Emit human-readable Lean 4 proof (optionally saved to `lean_out_path`),
      3. Compile inside `LEAN_ROOT/Certs` via `lake build`,
      4. Audit `#print axioms` (strictly standard axioms only),
      5. Replay compiled `.olean` through `leanchecker`,
      6. Clean up temporary build module & `.olean` files.
    """
    t0 = time.perf_counter()
    root = Path(lean_root) if lean_root is not None else LEAN_ROOT
    ok_py, msg_py = verify_certificate_dict(cert)
    if not ok_py:
        return LeanVerifyResult(
            ok=False,
            lean_path=str(lean_out_path or root),
            theorem_name="",
            axioms=[],
            leanchecker_ok=False,
            elapsed_s=time.perf_counter() - t0,
            message=f"Pure-Python verification failed: {msg_py}",
        )

    src, full_thm, _ = cert_to_lean_source(
        cert,
        module_ns=module_ns,
        thm_name=thm_name,
        src_name=src_name,
        verify_first=False,
    )
    if lean_out_path:
        out_p = Path(lean_out_path)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(src, encoding="utf-8")

    nonce = f"{os.getpid()}_{int(time.time() * 1e6) % 10000000}"
    tmp_mod = f"TmpVerify_{nonce}"
    tmp_lean = root / "Certs" / f"{tmp_mod}.lean"
    tmp_lean.parent.mkdir(parents=True, exist_ok=True)
    tmp_lean.write_text(src, encoding="utf-8")
    try:
        res = verify_lean_module(
            f"Certs.{tmp_mod}",
            [full_thm],
            lean_root=root,
            run_leanchecker=run_leanchecker,
            fresh_leanchecker=fresh_leanchecker,
        )
        return LeanVerifyResult(
            ok=res.ok,
            lean_path=str(lean_out_path or tmp_lean),
            theorem_name=full_thm,
            axioms=res.axioms,
            leanchecker_ok=res.leanchecker_ok,
            elapsed_s=time.perf_counter() - t0,
            message=res.message,
        )
    finally:
        for p in (
            tmp_lean,
            root / ".lake" / "build" / "lib" / "lean" / "Certs" / f"{tmp_mod}.olean",
            root / ".lake" / "build" / "lib" / "lean" / "Certs" / f"{tmp_mod}.olean.server",
            root / ".lake" / "build" / "lib" / "lean" / "Certs" / f"{tmp_mod}.olean.private",
            root / ".lake" / "build" / "lib" / "lean" / "Certs" / f"{tmp_mod}.ilean",
            root / ".lake" / "build" / "lib" / "lean" / "Certs" / f"{tmp_mod}.trace",
            root / ".lake" / "build" / "ir" / "Certs" / f"{tmp_mod}.c",
            root / ".lake" / "build" / "ir" / "Certs" / f"{tmp_mod}.setup.json",
        ):
            try:
                if p.exists():
                    p.unlink()
            except OSError:
                pass


def verify_fxcert_in_lean(
    cert_path: str,
    *,
    lean_out_path: Optional[str] = None,
    module_ns: Optional[str] = None,
    thm_name: Optional[str] = None,
    lean_root: Optional[Path] = None,
    run_leanchecker: bool = True,
    fresh_leanchecker: bool = False,
) -> LeanVerifyResult:
    """Read `.fxcert.json` from `cert_path` and verify it inside Lean 4's kernel + `leanchecker`."""
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    return verify_fxcert_dict_in_lean(
        cert,
        src_name=os.path.basename(cert_path),
        lean_out_path=lean_out_path,
        module_ns=module_ns,
        thm_name=thm_name,
        lean_root=lean_root,
        run_leanchecker=run_leanchecker,
        fresh_leanchecker=fresh_leanchecker,
    )

