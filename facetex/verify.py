"""
FacetEx Zero-Trust Independent Rational Proof Verifier (`facetex-verify`)
=========================================================================
ZERO external dependencies (pure Python stdlib `fractions.Fraction` + `hashlib` + `json`).
Does NOT import `libfacetex.dll`, GMP, NumPy, or any solver code.

An independent auditor can verify ANY `FacetEx-Cert-v1` (`.fxcert.json`) proof
certificate for ALL three exact LP outcomes:
  - OPTIMAL    : Exact Ax=b, lb<=x<=ub, complementary slackness, exact zero duality gap c^Tx == dual_obj
  - INFEASIBLE : Exact Farkas dual ray y proving b^T y > sum_{(A^Ty)>0} (A^Ty)u + sum_{(A^Ty)<0} (A^Ty)l
  - UNBOUNDED  : Exact feasible x0 + exact recession ray r proving Ar=0, unbounded direction, c^Tr < 0
"""
import argparse
from fractions import Fraction
import hashlib
import json
from math import lcm
import sys


def _q_to_str(val):
    if val is None:
        return None
    f = val if isinstance(val, Fraction) else Fraction(val)
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def _str_to_q(s):
    if s is None:
        return None
    return Fraction(s)


def compute_problem_sha256(problem_dict: dict) -> str:
    """Deterministic SHA-256 fingerprint of an exact rational LP specification."""
    canonical = json.dumps(
        {
            "m": problem_dict["m"],
            "n": problem_dict["n"],
            "rows": problem_dict["rows"],
            "cols": problem_dict["cols"],
            "vals": problem_dict["vals"],
            "b": problem_dict["b"],
            "c": problem_dict["c"],
            "lb": problem_dict["lb"],
            "ub": problem_dict["ub"],
            "sense_sign": problem_dict.get("sense_sign", 1),
            "obj_shift": problem_dict.get("obj_shift", "0"),
        },
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def build_certificate_dict(m, n, rows, cols, vals, b, c, lb, ub, result,
                           sense_sign: int = 1, obj_shift: Fraction = Fraction(0),
                           model_name: str = "unnamed") -> dict:
    """Build a self-contained `FacetEx-Cert-v1` exact rational proof certificate."""
    if not result.certified_exact:
        raise ValueError("Cannot build exact certificate from an uncertified result!")

    prob = {
        "name": model_name,
        "m": int(m),
        "n": int(n),
        "rows": [int(r) for r in rows],
        "cols": [int(col) for col in cols],
        "vals": [_q_to_str(v) for v in vals],
        "b": [_q_to_str(v) for v in b],
        "c": [_q_to_str(v) for v in c],
        "lb": [_q_to_str(v) for v in ([Fraction(0)] * n if lb is None else lb)],
        "ub": [_q_to_str(v) for v in ([None] * n if ub is None else ub)],
        "sense_sign": int(sense_sign),
        "obj_shift": _q_to_str(obj_shift),
    }

    status = getattr(result, "status_name", "OPTIMAL")
    if status == "OPTIMAL":
        orig_obj = sense_sign * (result.objective + obj_shift)
        witness = {
            "x": [_q_to_str(v) for v in result.x],
            "y": [_q_to_str(v) for v in result.y],
            "objective": _q_to_str(result.objective),
            "original_objective": _q_to_str(orig_obj),
        }
    elif status == "INFEASIBLE":
        witness = {"y_farkas": [_q_to_str(v) for v in result.y]}
    elif status == "UNBOUNDED":
        witness = {
            "x0": [_q_to_str(v) for v in result.x],
            "ray": [_q_to_str(v) for v in result.ray],
        }
    else:
        raise ValueError(f"Unsupported certificate status: {status}")

    return {
        "format": "FacetEx-Cert-v1",
        "status": status,
        "problem_sha256": compute_problem_sha256(prob),
        "problem": prob,
        "witness": witness,
    }


def export_certificate(cert_dict: dict, path: str) -> str:
    with open(path, "w", encoding="utf-8") as f:
        json.dump(cert_dict, f, indent=2)
    return path


def verify_certificate_dict(cert: dict) -> tuple:
    """
    Independently verify a `FacetEx-Cert-v1` (LP) or `FacetEx-QP-Cert-v1` (QP)
    proof certificate using ONLY exact Fraction math.
    Returns `(ok: bool, report: str)`.
    """
    fmt = cert.get("format")
    if fmt == "FacetEx-QP-Cert-v1":
        return verify_qp_certificate_dict(cert)
    if fmt == "FacetEx-SOCP-Cert-v1":
        return verify_socp_certificate_dict(cert)
    if fmt == "FacetEx-SDP-Cert-v1":
        return verify_sdp_certificate_dict(cert)
    if fmt == "FacetEx-SOS-Cert-v1":
        return verify_sos_certificate_dict(cert)
    if fmt == "FacetEx-IntervalSDP-Cert-v1":
        return verify_interval_sdp_certificate_dict(cert)
    if fmt == "FacetEx-PolytopePSD-Cert-v1":
        return verify_polytope_psd_certificate_dict(cert)
    if fmt == "FacetEx-Hybrid-ModP-Cert-v1":
        return verify_hybrid_modp_certificate_dict(cert)
    if fmt == "FacetEx-ILP-Cert-v1":
        return verify_ilp_certificate_dict(cert)
    if fmt != "FacetEx-Cert-v1":
        return False, f"Unknown certificate format: {fmt}"

    prob = cert["problem"]
    expected_sha = compute_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (problem payload altered)"

    m, n = int(prob["m"]), int(prob["n"])
    rows, cols = prob["rows"], prob["cols"]
    vals = [_str_to_q(v) for v in prob["vals"]]
    b = [_str_to_q(v) for v in prob["b"]]
    c = [_str_to_q(v) for v in prob["c"]]
    lb = [_str_to_q(v) for v in prob["lb"]]
    ub = [_str_to_q(v) for v in prob["ub"]]
    status = cert["status"]
    w = cert["witness"]

    if status == "OPTIMAL":
        x = [_str_to_q(v) for v in w["x"]]
        y = [_str_to_q(v) for v in w["y"]]
        claimed_obj = _str_to_q(w["objective"])
        if len(x) != n or len(y) != m:
            return False, "Witness vector dimension mismatch"
        for j in range(n):
            if lb[j] is not None and x[j] < lb[j]:
                return False, f"Primal lower bound violated at col {j}"
            if ub[j] is not None and x[j] > ub[j]:
                return False, f"Primal upper bound violated at col {j}"
        ax = [Fraction(0)] * m
        aty = [Fraction(0)] * n
        for r, col, v in zip(rows, cols, vals):
            if x[col] != 0:
                ax[r] += v * x[col]
            if y[r] != 0:
                aty[col] += v * y[r]
        for i in range(m):
            if ax[i] != b[i]:
                return False, f"Primal equality Ax=b violated at row {i}"
        dual_obj = sum(b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0)
        for j in range(n):
            sj = c[j] - aty[j]
            if (lb[j] is None or x[j] > lb[j]) and sj > 0:
                return False, f"Complementary slackness violated (sj>0, xj>lb) at col {j}"
            if (ub[j] is None or x[j] < ub[j]) and sj < 0:
                return False, f"Complementary slackness violated (sj<0, xj<ub) at col {j}"
            if sj > 0:
                if lb[j] is None:
                    return False, f"Dual infeasible (sj>0, lb=-inf) at col {j}"
                dual_obj += sj * lb[j]
            elif sj < 0:
                if ub[j] is None:
                    return False, f"Dual infeasible (sj<0, ub=+inf) at col {j}"
                dual_obj += sj * ub[j]
        primal_obj = sum(c[j] * x[j] for j in range(n) if c[j] != 0 and x[j] != 0)
        if primal_obj != dual_obj or primal_obj != claimed_obj:
            return False, f"Duality gap nonzero: primal={primal_obj} dual={dual_obj} claimed={claimed_obj}"
        max_den = max((v.denominator.bit_length() for v in x), default=1)
        return True, f"VERIFIED OPTIMAL (gap=0, max_den={max_den}b, sha256={expected_sha[:12]})"

    if status == "INFEASIBLE":
        y = [_str_to_q(v) for v in w["y_farkas"]]
        if len(y) != m:
            return False, "Farkas ray length mismatch"
        # Trivial inconsistent-bounds check (lb[j] > ub[j])
        if all(yi == 0 for yi in y):
            for j in range(n):
                if lb[j] is not None and ub[j] is not None and lb[j] > ub[j]:
                    return True, f"VERIFIED INFEASIBLE (contradictory bounds at col {j}, sha256={expected_sha[:12]})"
            return False, "Zero Farkas ray without contradictory bounds"
        aty = [Fraction(0)] * n
        for r, col, v in zip(rows, cols, vals):
            if y[r] != 0:
                aty[col] += v * y[r]
        bnd_sum = Fraction(0)
        for j in range(n):
            zj = aty[j]
            if zj > 0:
                if ub[j] is None:
                    return False, f"Farkas condition failed (A^T y > 0 with ub=+inf) at col {j}"
                bnd_sum += zj * ub[j]
            elif zj < 0:
                if lb[j] is None:
                    return False, f"Farkas condition failed (A^T y < 0 with lb=-inf) at col {j}"
                bnd_sum += zj * lb[j]
        by = sum(b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0)
        if by <= bnd_sum:
            return False, f"Farkas gap not strictly positive: b^Ty={by} <= bnd_sum={bnd_sum}"
        return True, f"VERIFIED INFEASIBLE (Farkas gap={float(by - bnd_sum):.4g} > 0, sha256={expected_sha[:12]})"

    if status == "UNBOUNDED":
        x0 = [_str_to_q(v) for v in w["x0"]]
        ray = [_str_to_q(v) for v in w["ray"]]
        if len(x0) != n or len(ray) != n:
            return False, "Unboundedness witness length mismatch"
        for j in range(n):
            if lb[j] is not None and x0[j] < lb[j]:
                return False, f"Base point x0 violates lb at col {j}"
            if ub[j] is not None and x0[j] > ub[j]:
                return False, f"Base point x0 violates ub at col {j}"
            if ray[j] < 0 and lb[j] is not None:
                return False, f"Ray violates finite lb at col {j}"
            if ray[j] > 0 and ub[j] is not None:
                return False, f"Ray violates finite ub at col {j}"
        ax0 = [Fraction(0)] * m
        ar = [Fraction(0)] * m
        for r, col, v in zip(rows, cols, vals):
            if x0[col] != 0:
                ax0[r] += v * x0[col]
            if ray[col] != 0:
                ar[r] += v * ray[col]
        for i in range(m):
            if ax0[i] != b[i]:
                return False, f"Base point Ax0=b failed at row {i}"
            if ar[i] != 0:
                return False, f"Recession ray Ar=0 failed at row {i}"
        cr = sum(c[j] * ray[j] for j in range(n) if c[j] != 0 and ray[j] != 0)
        if cr >= 0:
            return False, f"Ray does not strictly improve objective: c^Tr={cr} >= 0"
        return True, f"VERIFIED UNBOUNDED (c^Tr={float(cr):.4g} < 0, sha256={expected_sha[:12]})"

    return False, f"Unknown status: {status}"


def compute_qp_problem_sha256(problem_dict: dict) -> str:
    """Deterministic SHA-256 fingerprint of an exact rational QP specification."""
    canonical = json.dumps(
        {
            "m": problem_dict["m"],
            "n": problem_dict["n"],
            "q_rows": problem_dict["q_rows"],
            "q_cols": problem_dict["q_cols"],
            "q_vals": problem_dict["q_vals"],
            "q_is_upper": problem_dict.get("q_is_upper", 1),
            "a_rows": problem_dict["a_rows"],
            "a_cols": problem_dict["a_cols"],
            "a_vals": problem_dict["a_vals"],
            "b": problem_dict["b"],
            "c": problem_dict["c"],
            "lb": problem_dict["lb"],
            "ub": problem_dict["ub"],
        },
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def build_qp_certificate_dict(m, n, q_rows, q_cols, q_vals, q_is_upper,
                              a_rows, a_cols, a_vals, b, c, lb, ub, result,
                              model_name: str = "unnamed_qp") -> dict:
    """Build a self-contained `FacetEx-QP-Cert-v1` exact rational QP proof certificate."""
    if not result.certified_exact:
        raise ValueError("Cannot build exact QP certificate from an uncertified result!")
    prob = {
        "name": model_name,
        "m": int(m),
        "n": int(n),
        "q_rows": [int(r) for r in q_rows],
        "q_cols": [int(col) for col in q_cols],
        "q_vals": [_q_to_str(v) for v in q_vals],
        "q_is_upper": int(1 if q_is_upper else 0),
        "a_rows": [int(r) for r in a_rows],
        "a_cols": [int(col) for col in a_cols],
        "a_vals": [_q_to_str(v) for v in a_vals],
        "b": [_q_to_str(v) for v in b],
        "c": [_q_to_str(v) for v in c],
        "lb": [_q_to_str(v) for v in ([Fraction(0)] * n if lb is None else lb)],
        "ub": [_q_to_str(v) for v in ([None] * n if ub is None else ub)],
    }
    status = getattr(result, "status_name", "OPTIMAL")
    if status == "OPTIMAL":
        witness = {
            "x": [_q_to_str(v) for v in result.x],
            "y": [_q_to_str(v) for v in result.y],
            "z": [_q_to_str(v) for v in result.z],
            "objective": _q_to_str(result.objective),
        }
    elif status == "INFEASIBLE":
        witness = {"y_farkas": [_q_to_str(v) for v in result.y]}
    elif status == "UNBOUNDED":
        witness = {
            "x0": [_q_to_str(v) for v in result.x],
            "ray": [_q_to_str(v) for v in result.ray],
        }
    else:
        raise ValueError(f"Unsupported QP certificate status: {status}")
    return {
        "format": "FacetEx-QP-Cert-v1",
        "status": status,
        "problem_sha256": compute_qp_problem_sha256(prob),
        "problem": prob,
        "witness": witness,
    }


def _verify_q_psd_pure_python(n, q_rows, q_cols, q_vals, q_is_upper):
    """Independent zero-trust pure-Python Fraction check that symmetric Q >= 0 (PSD)."""
    if not q_vals:
        return True, "Q=0"
    sym_map = {}
    for r, col, v in zip(q_rows, q_cols, q_vals):
        if v == 0:
            continue
        sym_map[(r, col)] = sym_map.get((r, col), Fraction(0)) + v
        if q_is_upper and r != col:
            sym_map[(col, r)] = sym_map.get((col, r), Fraction(0)) + v
    if not q_is_upper:
        for (r, col), v in sym_map.items():
            if sym_map.get((col, r), Fraction(0)) != v:
                return False, f"Q not symmetric at ({r},{col})"
    # Fast diagonal / Gershgorin check
    act = sorted({r for (r, c), v in sym_map.items() if v != 0})
    is_diag = all(r == c for (r, c), v in sym_map.items() if v != 0)
    if is_diag:
        for i in act:
            if sym_map.get((i, i), Fraction(0)) < 0:
                return False, f"Q diagonal negative at {i}"
        return True, "diag"
    diag_dom = True
    for i in act:
        dii = sym_map.get((i, i), Fraction(0))
        if dii < 0:
            return False, f"Q diagonal negative at {i}"
        off = sum(abs(v) for (r, c), v in sym_map.items() if r == i and c != i)
        if dii == 0 and off > 0:
            return False, f"Q indefinite (zero diag, nonzero off-diag) at {i}"
        if dii < off:
            diag_dom = False
    if diag_dom:
        return True, "gershgorin"
    # Exact pivoted LDL^T on active submatrix
    k_act = len(act)
    pos = {idx: i for i, idx in enumerate(act)}
    M = [[Fraction(0)] * k_act for _ in range(k_act)]
    for (r, c), v in sym_map.items():
        if v != 0:
            M[pos[r]][pos[c]] = v
    for k in range(k_act):
        best = -1
        for i in range(k, k_act):
            if M[i][i] < 0:
                return False, f"Q negative Schur pivot at step {k}"
            if M[i][i] > 0 and (best < 0 or M[i][i] > M[best][best]):
                best = i
        if best < 0:
            for i in range(k, k_act):
                for j in range(i + 1, k_act):
                    if M[i][j] != 0:
                        return False, f"Q indefinite nonzero off-diag under zero pivot at ({i},{j})"
            break
        if best != k:
            M[k], M[best] = M[best], M[k]
            for i in range(k_act):
                M[i][k], M[i][best] = M[i][best], M[i][k]
        piv = M[k][k]
        for i in range(k + 1, k_act):
            if M[i][k] == 0:
                continue
            fac = M[i][k] / piv
            for j in range(i, k_act):
                if M[k][j] == 0:
                    continue
                M[i][j] -= fac * M[k][j]
                if j != i:
                    M[j][i] = M[i][j]
    return True, "ldl"


def verify_qp_certificate_dict(cert: dict) -> tuple:
    """Independently verify a `FacetEx-QP-Cert-v1` exact rational QP certificate (zero C imports)."""
    if cert.get("format") != "FacetEx-QP-Cert-v1":
        return False, f"Unknown QP certificate format: {cert.get('format')}"
    prob = cert["problem"]
    expected_sha = compute_qp_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (QP problem payload altered)"

    m, n = int(prob["m"]), int(prob["n"])
    q_rows, q_cols = prob["q_rows"], prob["q_cols"]
    q_vals = [_str_to_q(v) for v in prob["q_vals"]]
    q_is_upper = int(prob.get("q_is_upper", 1))
    a_rows, a_cols = prob["a_rows"], prob["a_cols"]
    a_vals = [_str_to_q(v) for v in prob["a_vals"]]
    b = [_str_to_q(v) for v in prob["b"]]
    c = [_str_to_q(v) for v in prob["c"]]
    lb = [_str_to_q(v) for v in prob["lb"]]
    ub = [_str_to_q(v) for v in prob["ub"]]
    status = cert["status"]
    w = cert["witness"]

    # Always verify Q >= 0 for OPTIMAL / UNBOUNDED
    if status in ("OPTIMAL", "UNBOUNDED"):
        psd_ok, psd_mode = _verify_q_psd_pure_python(n, q_rows, q_cols, q_vals, q_is_upper)
        if not psd_ok:
            return False, f"Convexity check failed: {psd_mode}"

    def _matvec_q(vec):
        out = [Fraction(0)] * n
        for r, col, v in zip(q_rows, q_cols, q_vals):
            if v == 0:
                continue
            if vec[col] != 0:
                out[r] += v * vec[col]
            if q_is_upper and r != col and vec[r] != 0:
                out[col] += v * vec[r]
        return out

    if status == "OPTIMAL":
        x = [_str_to_q(v) for v in w["x"]]
        y = [_str_to_q(v) for v in w["y"]]
        z = [_str_to_q(v) for v in w["z"]]
        claimed_obj = _str_to_q(w["objective"])
        if len(x) != n or len(y) != m or len(z) != n:
            return False, "QP witness dimension mismatch"
        for j in range(n):
            if lb[j] is not None and x[j] < lb[j]:
                return False, f"Primal lower bound violated at col {j}"
            if ub[j] is not None and x[j] > ub[j]:
                return False, f"Primal upper bound violated at col {j}"
        ax = [Fraction(0)] * m
        aty = [Fraction(0)] * n
        for r, col, v in zip(a_rows, a_cols, a_vals):
            if x[col] != 0:
                ax[r] += v * x[col]
            if y[r] != 0:
                aty[col] += v * y[r]
        for i in range(m):
            if ax[i] != b[i]:
                return False, f"Primal equality Ax=b violated at row {i}"
        qx = _matvec_q(x)
        bnd_sum = Fraction(0)
        for j in range(n):
            if qx[j] + c[j] - aty[j] != z[j]:
                return False, f"KKT stationarity Qx+c-A^Ty=z violated at col {j}"
            if z[j] > 0:
                if lb[j] is None or x[j] != lb[j]:
                    return False, f"Complementarity violated (z>0, x!=lb) at col {j}"
                bnd_sum += z[j] * lb[j]
            elif z[j] < 0:
                if ub[j] is None or x[j] != ub[j]:
                    return False, f"Complementarity violated (z<0, x!=ub) at col {j}"
                bnd_sum += z[j] * ub[j]
        half_xqx = sum(x[j] * qx[j] for j in range(n) if x[j] != 0 and qx[j] != 0) / 2
        ctx = sum(c[j] * x[j] for j in range(n) if c[j] != 0 and x[j] != 0)
        bty = sum(b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0)
        pobj = half_xqx + ctx
        dobj = -half_xqx + bty + bnd_sum
        if pobj != dobj or pobj != claimed_obj:
            return False, f"QP duality gap nonzero: primal={pobj} dual={dobj} claimed={claimed_obj}"
        max_den = max((v.denominator.bit_length() for v in x), default=1)
        return True, f"VERIFIED QP OPTIMAL (Q>=0[{psd_mode}], gap=0, max_den={max_den}b, sha256={expected_sha[:12]})"

    if status == "INFEASIBLE":
        y = [_str_to_q(v) for v in w["y_farkas"]]
        if len(y) != m:
            return False, "Farkas ray length mismatch"
        if all(yi == 0 for yi in y):
            for j in range(n):
                if lb[j] is not None and ub[j] is not None and lb[j] > ub[j]:
                    return True, f"VERIFIED QP INFEASIBLE (contradictory bounds at col {j}, sha256={expected_sha[:12]})"
            return False, "Zero Farkas ray without contradictory bounds"
        aty = [Fraction(0)] * n
        for r, col, v in zip(a_rows, a_cols, a_vals):
            if y[r] != 0:
                aty[col] += v * y[r]
        bnd_sum = Fraction(0)
        for j in range(n):
            zj = aty[j]
            if zj > 0:
                if ub[j] is None:
                    return False, f"Farkas condition failed (A^Ty>0, ub=+inf) at col {j}"
                bnd_sum += zj * ub[j]
            elif zj < 0:
                if lb[j] is None:
                    return False, f"Farkas condition failed (A^Ty<0, lb=-inf) at col {j}"
                bnd_sum += zj * lb[j]
        by = sum(b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0)
        if by <= bnd_sum:
            return False, f"Farkas gap not strictly positive: b^Ty={by} <= bnd_sum={bnd_sum}"
        return True, f"VERIFIED QP INFEASIBLE (Farkas gap={float(by - bnd_sum):.4g} > 0, sha256={expected_sha[:12]})"

    if status == "UNBOUNDED":
        x0 = [_str_to_q(v) for v in w["x0"]]
        ray = [_str_to_q(v) for v in w["ray"]]
        if len(x0) != n or len(ray) != n:
            return False, "QP unboundedness witness length mismatch"
        for j in range(n):
            if lb[j] is not None and x0[j] < lb[j]:
                return False, f"Base point x0 violates lb at col {j}"
            if ub[j] is not None and x0[j] > ub[j]:
                return False, f"Base point x0 violates ub at col {j}"
            if ray[j] < 0 and lb[j] is not None:
                return False, f"Ray violates finite lb at col {j}"
            if ray[j] > 0 and ub[j] is not None:
                return False, f"Ray violates finite ub at col {j}"
        ax0 = [Fraction(0)] * m
        ar = [Fraction(0)] * m
        for r, col, v in zip(a_rows, a_cols, a_vals):
            if x0[col] != 0:
                ax0[r] += v * x0[col]
            if ray[col] != 0:
                ar[r] += v * ray[col]
        for i in range(m):
            if ax0[i] != b[i]:
                return False, f"Base point Ax0=b failed at row {i}"
            if ar[i] != 0:
                return False, f"Recession ray Ar=0 failed at row {i}"
        qr = _matvec_q(ray)
        if any(v != 0 for v in qr):
            return False, "QP recession ray fails Qr=0 (quadratic curvature nonzero along ray)"
        cr = sum(c[j] * ray[j] for j in range(n) if c[j] != 0 and ray[j] != 0)
        if cr >= 0:
            return False, f"QP ray does not improve objective: c^Tr={cr} >= 0"
        return True, f"VERIFIED QP UNBOUNDED (Qr=0, Ar=0, c^Tr={float(cr):.4g} < 0, sha256={expected_sha[:12]})"

    return False, f"Unknown QP status: {status}"


def compute_socp_problem_sha256(problem_dict: dict) -> str:
    """Deterministic SHA-256 fingerprint of an exact rational SOCP specification."""
    canonical = json.dumps(
        {
            "m": int(problem_dict["m"]),
            "n": int(problem_dict["n"]),
            "n_lin": int(problem_dict["n_lin"]),
            "cone_dims": [int(k) for k in problem_dict["cone_dims"]],
            "a_rows": problem_dict["a_rows"],
            "a_cols": problem_dict["a_cols"],
            "a_vals": problem_dict["a_vals"],
            "b": problem_dict["b"],
            "c": problem_dict["c"],
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def build_socp_certificate_dict(
    m, n, n_lin, cone_dims, a_rows, a_cols, a_vals, b, c, result, cert_gap_tol: float = 1e-7
) -> dict:
    """Build a self-contained zero-trust JSON certificate (`FacetEx-SOCP-Cert-v1`)."""
    prob = {
        "m": int(m),
        "n": int(n),
        "n_lin": int(n_lin),
        "cone_dims": [int(k) for k in cone_dims],
        "a_rows": [int(r) for r in a_rows],
        "a_cols": [int(col) for col in a_cols],
        "a_vals": [_q_to_str(v) for v in a_vals],
        "b": [_q_to_str(v) for v in b],
        "c": [_q_to_str(v) for v in c],
    }
    status = getattr(result, "status_name", "OPTIMAL")
    if status == "OPTIMAL":
        witness = {
            "x": [_q_to_str(v) for v in result.x],
            "y": [_q_to_str(v) for v in result.y],
            "s": [_q_to_str(v) for v in result.s],
            "primal_objective": _q_to_str(result.primal_objective),
            "dual_objective": _q_to_str(result.dual_objective),
            "cert_gap_tol": _q_to_str(Fraction(str(cert_gap_tol))),
        }
    elif status == "INFEASIBLE":
        witness = {
            "y_farkas": [_q_to_str(v) for v in result.y],
            "s_farkas": [_q_to_str(v) for v in result.s],
        }
    else:
        raise ValueError(f"Unsupported SOCP certificate status: {status}")
    return {
        "format": "FacetEx-SOCP-Cert-v1",
        "status": status,
        "problem_sha256": compute_socp_problem_sha256(prob),
        "problem": prob,
        "witness": witness,
    }


def _check_socp_cone_exact(n_lin: int, cone_dims: list, vec: list, label: str) -> tuple:
    """Zero-trust pure-Python Fraction check: v in R_+^{n_lin} x prod Q_{k_q} (ZERO sqrt!)."""
    for j in range(n_lin):
        if vec[j] < 0:
            return False, f"{label} violates linear cone R_+ at index {j}: {vec[j]}"
    off = n_lin
    for q, k in enumerate(cone_dims):
        t = vec[off]
        if t < 0:
            return False, f"{label} violates Lorentz cone Q_{q} (t < 0): {t}"
        t2 = t * t
        u2 = sum(vec[off + i] * vec[off + i] for i in range(1, k))
        if t2 < u2:
            return False, f"{label} violates Lorentz cone Q_{q} (t^2 < ||u||^2)"
        off += k
    return True, "ok"


def _q_approx_str(q: Fraction, fmt: str = ".3e") -> str:
    """Overflow- and underflow-safe scientific string for arbitrary-precision Fractions (even 10^(+/-400)+)."""
    try:
        fv = float(q)
        if q != 0 and fv == 0.0:
            raise OverflowError("float64 underflow")
        return format(fv, fmt)
    except OverflowError:
        if q == 0:
            return "0.000e+00"
        sign = "-" if q < 0 else ""
        qa = abs(q)
        # Estimate base-10 exponent from bit_length
        exp10 = int((qa.numerator.bit_length() - qa.denominator.bit_length()) * 0.3010299956639812)
        if exp10 >= 0:
            mant = float(qa / (10 ** exp10))
        else:
            mant = float(qa * (10 ** (-exp10)))
        while mant >= 10.0:
            mant /= 10.0
            exp10 += 1
        while mant < 1.0 and mant > 0.0:
            mant *= 10.0
            exp10 -= 1
        return f"{sign}{mant:.3f}e{exp10:+d}"


def verify_socp_certificate_dict(cert: dict) -> tuple:
    """
    Independently verify a `FacetEx-SOCP-Cert-v1` exact rational SOCP certificate
    using ONLY pure Python `fractions.Fraction` quadratic arithmetic (ZERO floats, ZERO sqrt!).
    """
    if cert.get("format") != "FacetEx-SOCP-Cert-v1":
        return False, f"Unknown SOCP certificate format: {cert.get('format')}"
    prob = cert["problem"]
    expected_sha = compute_socp_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (SOCP problem payload altered)"

    m, n = int(prob["m"]), int(prob["n"])
    n_lin = int(prob["n_lin"])
    cone_dims = [int(k) for k in prob["cone_dims"]]
    if n_lin + sum(cone_dims) != n or any(k < 2 for k in cone_dims):
        return False, "Invalid SOCP cone partition dimensions"

    a_rows, a_cols = prob["a_rows"], prob["a_cols"]
    a_vals = [_str_to_q(v) for v in prob["a_vals"]]
    b = [_str_to_q(v) for v in prob["b"]]
    c = [_str_to_q(v) for v in prob["c"]]
    status = cert["status"]
    w = cert["witness"]

    if status == "OPTIMAL":
        x = [_str_to_q(v) for v in w["x"]]
        y = [_str_to_q(v) for v in w["y"]]
        s = [_str_to_q(v) for v in w["s"]]
        pobj_claimed = _str_to_q(w["primal_objective"])
        dobj_claimed = _str_to_q(w["dual_objective"])
        tol = _str_to_q(w.get("cert_gap_tol", "1/10000000"))
        if len(x) != n or len(y) != m or len(s) != n:
            return False, "SOCP witness vector dimension mismatch"

        # 1. Exact primal & dual cone membership via exact squares (no sqrt!)
        ok_x, msg_x = _check_socp_cone_exact(n_lin, cone_dims, x, "primal x")
        if not ok_x:
            return False, msg_x
        ok_s, msg_s = _check_socp_cone_exact(n_lin, cone_dims, s, "dual slack s")
        if not ok_s:
            return False, msg_s

        # 2. Exact primal equality Ax == b and dual stationarity A^T y + s == c
        ax = [Fraction(0)] * m
        aty = [Fraction(0)] * n
        for r, col, v in zip(a_rows, a_cols, a_vals):
            if x[col] != 0:
                ax[r] += v * x[col]
            if y[r] != 0:
                aty[col] += v * y[r]
        for i in range(m):
            if ax[i] != b[i]:
                return False, f"SOCP primal equality Ax=b failed at row {i}"
        for j in range(n):
            if aty[j] + s[j] != c[j]:
                return False, f"SOCP dual stationarity A^Ty + s = c failed at col {j}"

        # 3. Exact rational objectives & certified weak-duality gap interval [b^Ty, c^Tx]
        pobj = sum(c[j] * x[j] for j in range(n) if c[j] != 0 and x[j] != 0)
        dobj = sum(b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0)
        if pobj != pobj_claimed or dobj != dobj_claimed:
            return False, "Claimed primal/dual objectives do not match exact witness"
        gap = pobj - dobj
        if gap < 0:
            return False, f"Impossible negative duality gap: {gap}"
        scale = Fraction(1) + abs(pobj)
        if gap > tol * scale:
            return False, f"Certified relative gap {_q_approx_str(gap / scale)} exceeds tol {_q_approx_str(tol)}"
        return (
            True,
            f"VERIFIED SOCP OPTIMAL (exact Q gap={_q_approx_str(gap)}, rel={_q_approx_str(gap / scale)}, "
            f"cones={len(cone_dims)}, sha256={expected_sha[:12]})",
        )

    if status == "INFEASIBLE":
        y = [_str_to_q(v) for v in w["y_farkas"]]
        s = [_str_to_q(v) for v in w["s_farkas"]]
        if len(y) != m or len(s) != n:
            return False, "SOCP Farkas witness dimension mismatch"
        aty = [Fraction(0)] * n
        for r, col, v in zip(a_rows, a_cols, a_vals):
            if y[r] != 0:
                aty[col] += v * y[r]
        for j in range(n):
            if s[j] != -aty[j]:
                return False, f"SOCP Farkas identity s = -A^T y failed at col {j}"
        ok_s, msg_s = _check_socp_cone_exact(n_lin, cone_dims, s, "Farkas cone slack -A^T y")
        if not ok_s:
            return False, msg_s
        by = sum(b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0)
        if by <= 0:
            return False, f"SOCP Farkas violation: b^T y = {by} <= 0"
        return True, f"VERIFIED SOCP INFEASIBLE (conic Farkas b^Ty={_q_approx_str(by, '.4g')} > 0, sha256={expected_sha[:12]})"

    return False, f"Unknown SOCP status: {status}"


# =============================================================================
# FacetEx-SDP-Cert-v1 & FacetEx-SOS-Cert-v1 (Zero-Trust Pure-Q Verification)
# =============================================================================

def _mat_q_to_str(M):
    return [[_q_to_str(v) for v in row] for row in M]


def _str_to_mat_q(M):
    return [[_str_to_q(v) for v in row] for row in M]


def _sym_inner_q(A, B) -> Fraction:
    n = len(A)
    acc = Fraction(0)
    for i in range(n):
        acc += A[i][i] * B[i][i]
        for j in range(i + 1, n):
            acc += Fraction(2) * A[i][j] * B[i][j]
    return acc


def _mat_mul_q(A, B):
    m, k = len(A), len(A[0]) if A else 0
    n = len(B[0]) if B else 0
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a != 0:
                for j in range(n):
                    out[i][j] += a * B[t][j]
    return out


def _mat_T_q(A):
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def _check_ldl_psd_exact(M, ldl_dict: dict, label: str) -> tuple:
    """Zero-trust check of symmetric M >= 0 via P^T M P == L diag(D) L^T (D >= 0, zero sqrt!)."""
    n = len(M)
    for i in range(n):
        if len(M[i]) != n:
            return False, f"{label}: non-square matrix"
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False, f"{label}: asymmetric entry at ({i},{j})"
    perm = [int(p) for p in ldl_dict["perm"]]
    D = [_str_to_q(v) for v in ldl_dict["D"]]
    if sorted(perm) != list(range(n)) or len(D) != n:
        return False, f"{label}: invalid LDL dimensions/permutation"
    for i in range(n):
        if D[i] < 0:
            return False, f"{label}: negative diagonal pivot D[{i}] = {D[i]}"

    if "L_lower" in ldl_dict:
        L_low_raw = ldl_dict["L_lower"]
        if len(L_low_raw) != n * (n - 1) // 2:
            return False, f"{label}: invalid L_lower length {len(L_low_raw)}"
        L_tri = []
        off = 0
        for i in range(n):
            row_i = [_str_to_q(L_low_raw[off + j]) for j in range(i)]
            row_i.append(Fraction(1))
            off += i
            L_tri.append(row_i)
    else:
        L = _str_to_mat_q(ldl_dict["L"])
        if len(L) != n:
            return False, f"{label}: invalid L dimension"
        L_tri = []
        for i in range(n):
            if len(L[i]) != n or L[i][i] != 1:
                return False, f"{label}: L[{i}][{i}] != 1"
            for j in range(i + 1, n):
                if L[i][j] != 0:
                    return False, f"{label}: L not lower triangular at ({i},{j})"
            L_tri.append(L[i][: i + 1])

    # Exact triangular multiplication P^T M P == L diag(D) L^T (exploits L[i][t] == 0 for t > i)
    LD = [[L_tri[i][t] * D[t] for t in range(i + 1)] for i in range(n)]
    for i in range(n):
        LDi = LD[i]
        pi = perm[i]
        Mpi = M[pi]
        for j in range(i, n):
            Lj = L_tri[j]
            rhs = Fraction(0)
            for t in range(i + 1):
                a = LDi[t]
                if a != 0:
                    b = Lj[t]
                    if b != 0:
                        rhs += a * b
            if Mpi[perm[j]] != rhs:
                return False, f"{label}: P^T M P != L D L^T at ({i},{j})"
    return True, "ok"


def _ldl_kernel_matrix_q(ldl_dict: dict):
    """Reconstruct exact rational kernel basis matrix K (n x (n - rank)) of P L diag(D) L^T P^T."""
    perm = [int(p) for p in ldl_dict["perm"]]
    L = _str_to_mat_q(ldl_dict["L"])
    D = [_str_to_q(v) for v in ldl_dict["D"]]
    n = len(D)
    # Count positive pivots (pivots are ordered first in exact_ldl_psd_cert)
    zero_idxs = [t for t in range(n) if D[t] == 0]
    cols = []
    for t in zero_idxs:
        z = [Fraction(0)] * n
        z[t] = Fraction(1)
        for i in range(n - 1, -1, -1):
            s = z[i]
            for j in range(i + 1, n):
                if L[j][i] != 0:
                    s -= L[j][i] * z[j]
            z[i] = s
        v = [Fraction(0)] * n
        for i in range(n):
            v[perm[i]] = z[i]
        cols.append(v)
    if not cols:
        return [[] for _ in range(n)]
    return [[cols[c][r] for c in range(len(cols))] for r in range(n)]


def compute_sdp_problem_sha256(problem_dict: dict) -> str:
    canonical = json.dumps(
        {
            "m": problem_dict["m"],
            "block_orders": problem_dict["block_orders"],
            "A_blocks": problem_dict["A_blocks"],
            "b": problem_dict["b"],
            "C_blocks": problem_dict["C_blocks"],
        },
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def _serialize_ldl(ldl: dict) -> dict:
    return {
        "perm": [int(p) for p in ldl["perm"]],
        "L": _mat_q_to_str(ldl["L"]),
        "D": [_q_to_str(v) for v in ldl["D"]],
        "rank": int(ldl["rank"]),
    }


def build_sdp_certificate_dict(
    A_blocks,
    b,
    C_blocks,
    status: str,
    y=None,
    S_blocks=None,
    S_ldl=None,
    X_blocks=None,
    X_ldl=None,
    fr_ys=None,
    fr_steps_ldl=None,
    reduced_X=None,
    reduced_X_ldl=None,
    reduced_y=None,
    reduced_S_ldl=None,
    reduced_farkas_y=None,
    reduced_farkas_ldl=None,
    V_final=None,
    model_name: str = "unnamed_sdp",
) -> dict:
    m = len(b)
    k = len(C_blocks)
    block_orders = [len(C_blocks[j]) for j in range(k)]
    prob = {
        "name": model_name,
        "m": int(m),
        "block_orders": block_orders,
        "A_blocks": [[_mat_q_to_str(A_blocks[i][j]) for j in range(k)] for i in range(m)],
        "b": [_q_to_str(v) for v in b],
        "C_blocks": [_mat_q_to_str(C_blocks[j]) for j in range(k)],
    }
    witness = {}
    if status in ("EXACT_OPTIMAL", "CERTIFIED_DUAL_BOUND"):
        dual_obj = sum((bi * yi for bi, yi in zip(b, y)), Fraction(0))
        witness = {
            "y": [_q_to_str(v) for v in y],
            "S_ldl": [_serialize_ldl(d) for d in S_ldl],
            "dual_bound": _q_to_str(dual_obj),
        }
        if X_blocks is not None and X_ldl is not None:
            p_obj = sum((_sym_inner_q(C_blocks[j], X_blocks[j]) for j in range(k)), Fraction(0))
            witness["X_blocks"] = [_mat_q_to_str(X_blocks[j]) for j in range(k)]
            witness["X_ldl"] = [_serialize_ldl(d) for d in X_ldl]
            witness["primal_objective"] = _q_to_str(p_obj)
            witness["duality_gap"] = _q_to_str(p_obj - dual_obj)
    elif status == "EXACT_FR_OPTIMALITY":
        witness = {
            "fr_steps": [
                {
                    "y": [_q_to_str(v) for v in st["y"]],
                    "ldl": _serialize_ldl(st),
                }
                for st in fr_steps_ldl
            ],
            "reduced_X": _mat_q_to_str(reduced_X),
            "reduced_X_ldl": _serialize_ldl(reduced_X_ldl) if reduced_X_ldl is not None else None,
            "reduced_y": [_q_to_str(v) for v in reduced_y],
            "reduced_S_ldl": _serialize_ldl(reduced_S_ldl) if reduced_S_ldl is not None else None,
        }
    elif status == "EXACT_FR_INFEASIBILITY":
        witness = {
            "fr_steps": [
                {
                    "y": [_q_to_str(v) for v in st["y"]],
                    "ldl": _serialize_ldl(st),
                }
                for st in fr_steps_ldl
            ],
            "reduced_farkas_y": [_q_to_str(v) for v in reduced_farkas_y],
            "reduced_farkas_ldl": _serialize_ldl(reduced_farkas_ldl) if reduced_farkas_ldl is not None else None,
        }
    else:
        raise ValueError(f"Unsupported SDP certificate status: {status}")

    return {
        "format": "FacetEx-SDP-Cert-v1",
        "status": status,
        "problem_sha256": compute_sdp_problem_sha256(prob),
        "problem": prob,
        "witness": witness,
    }


def verify_sdp_certificate_dict(cert: dict) -> tuple:
    """
    Zero-trust independent verifier for `FacetEx-SDP-Cert-v1` using ONLY exact
    Fraction arithmetic and zero-square-root LDL^T factor checks.
    """
    if cert.get("format") != "FacetEx-SDP-Cert-v1":
        return False, f"Unknown SDP certificate format: {cert.get('format')}"
    prob = cert["problem"]
    expected_sha = compute_sdp_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (SDP problem payload altered)"

    m = int(prob["m"])
    orders = [int(n) for n in prob["block_orders"]]
    k = len(orders)
    A_blocks = [[_str_to_mat_q(prob["A_blocks"][i][j]) for j in range(k)] for i in range(m)]
    b = [_str_to_q(v) for v in prob["b"]]
    C_blocks = [_str_to_mat_q(prob["C_blocks"][j]) for j in range(k)]
    status = cert["status"]
    w = cert["witness"]

    if status in ("EXACT_OPTIMAL", "CERTIFIED_DUAL_BOUND"):
        y = [_str_to_q(v) for v in w["y"]]
        S_ldl = w["S_ldl"]
        if len(y) != m or len(S_ldl) != k:
            return False, "SDP dual witness dimension mismatch"
        for j in range(k):
            nj = orders[j]
            Sj = [[C_blocks[j][r][c] for c in range(nj)] for r in range(nj)]
            for i in range(m):
                yi = y[i]
                if yi != 0:
                    for r in range(nj):
                        for c in range(nj):
                            Sj[r][c] -= yi * A_blocks[i][j][r][c]
            ok, msg = _check_ldl_psd_exact(Sj, S_ldl[j], f"dual S[{j}]")
            if not ok:
                return False, msg
        dual_bound = sum((bi * yi for bi, yi in zip(b, y)), Fraction(0))
        if _str_to_q(w["dual_bound"]) != dual_bound:
            return False, "Claimed dual_bound does not match exact b^T y"

        if "X_blocks" in w and w["X_blocks"] is not None:
            X_blocks = [_str_to_mat_q(w["X_blocks"][j]) for j in range(k)]
            X_ldl = w["X_ldl"]
            for j in range(k):
                ok, msg = _check_ldl_psd_exact(X_blocks[j], X_ldl[j], f"primal X[{j}]")
                if not ok:
                    return False, msg
            for i in range(m):
                lhs = sum((_sym_inner_q(A_blocks[i][j], X_blocks[j]) for j in range(k)), Fraction(0))
                if lhs != b[i]:
                    return False, f"Primal equality A(X)=b failed at row {i}"
            p_obj = sum((_sym_inner_q(C_blocks[j], X_blocks[j]) for j in range(k)), Fraction(0))
            gap = p_obj - dual_bound
            if gap < 0:
                return False, f"Impossible negative SDP gap: {gap}"
            if status == "EXACT_OPTIMAL" and gap != 0:
                return False, f"EXACT_OPTIMAL requires gap == 0, got {gap}"
            return (
                True,
                f"VERIFIED SDP {status} (dual_bound={_q_approx_str(dual_bound, '.12g')}, "
                f"primal={_q_approx_str(p_obj, '.12g')}, gap={_q_approx_str(gap)}, sha256={expected_sha[:12]})",
            )
        if status == "EXACT_OPTIMAL":
            return False, "EXACT_OPTIMAL requires primal X_blocks witness"
        return (
            True,
            f"VERIFIED SDP CERTIFIED_DUAL_BOUND (p* >= {_q_approx_str(dual_bound, '.12g')} = {w['dual_bound']}, "
            f"blocks={orders}, sha256={expected_sha[:12]})",
        )

    if status in ("EXACT_FR_OPTIMALITY", "EXACT_FR_INFEASIBILITY"):
        if k != 1:
            return False, "FR chain certificate currently expects single-block SDP"
        n = orders[0]
        A_mats = [A_blocks[i][0] for i in range(m)]
        C = C_blocks[0]
        V = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
        r_dim = n
        for step_idx, st in enumerate(w["fr_steps"]):
            yst = [_str_to_q(v) for v in st["y"]]
            if sum((bi * yi for bi, yi in zip(b, yst)), Fraction(0)) != 0:
                return False, f"FR step {step_idx+1}: b^T y != 0"
            Ay = [[Fraction(0)] * n for _ in range(n)]
            for yi, Ai in zip(yst, A_mats):
                if yi != 0:
                    for r in range(n):
                        for c in range(n):
                            Ay[r][c] += yi * Ai[r][c]
            W = _mat_mul_q(_mat_mul_q(_mat_T_q(V), Ay), V)
            ok, msg = _check_ldl_psd_exact(W, st["ldl"], f"FR step {step_idx+1} W")
            if not ok:
                return False, msg
            if sum(1 for v in st["ldl"]["D"] if _str_to_q(v) > 0) == 0:
                return False, f"FR step {step_idx+1}: W is zero matrix"
            K = _ldl_kernel_matrix_q(st["ldl"])
            r_new = len(K[0]) if K else 0
            if r_new >= r_dim:
                return False, f"FR step {step_idx+1}: face did not shrink"
            V = _mat_mul_q(V, K) if r_new > 0 else [[] for _ in range(n)]
            r_dim = r_new

        if status == "EXACT_FR_INFEASIBILITY":
            yf = [_str_to_q(v) for v in w["reduced_farkas_y"]]
            byf = sum((bi * yi for bi, yi in zip(b, yf)), Fraction(0))
            if byf >= 0:
                return False, f"Reduced Farkas b^T y = {byf} >= 0"
            if r_dim > 0:
                Ayf = [[Fraction(0)] * n for _ in range(n)]
                for yi, Ai in zip(yf, A_mats):
                    if yi != 0:
                        for r in range(n):
                            for c in range(n):
                                Ayf[r][c] += yi * Ai[r][c]
                Wf = _mat_mul_q(_mat_mul_q(_mat_T_q(V), Ayf), V)
                ok, msg = _check_ldl_psd_exact(Wf, w["reduced_farkas_ldl"], "reduced Farkas W")
                if not ok:
                    return False, msg
            return True, f"VERIFIED SDP EXACT_FR_INFEASIBILITY (d_sing={len(w['fr_steps'])}, b^Ty={byf} < 0, sha256={expected_sha[:12]})"

        Xr = _str_to_mat_q(w["reduced_X"])
        yr = [_str_to_q(v) for v in w["reduced_y"]]
        if r_dim > 0:
            ok, msg = _check_ldl_psd_exact(Xr, w["reduced_X_ldl"], "reduced_X")
            if not ok:
                return False, msg
            X_full = _mat_mul_q(_mat_mul_q(V, Xr), _mat_T_q(V))
        else:
            X_full = [[Fraction(0)] * n for _ in range(n)]
        for i, Ai in enumerate(A_mats):
            if _sym_inner_q(Ai, X_full) != b[i]:
                return False, f"FR primal equality failed at row {i}"
        S_full = [[C[r][c] for c in range(n)] for r in range(n)]
        for yi, Ai in zip(yr, A_mats):
            if yi != 0:
                for r in range(n):
                    for c in range(n):
                        S_full[r][c] -= yi * Ai[r][c]
        if r_dim > 0:
            S_red = _mat_mul_q(_mat_mul_q(_mat_T_q(V), S_full), V)
            ok, msg = _check_ldl_psd_exact(S_red, w["reduced_S_ldl"], "reduced S")
            if not ok:
                return False, msg
        p_val = _sym_inner_q(C, X_full)
        d_val = sum((bi * yi for bi, yi in zip(b, yr)), Fraction(0))
        if p_val != d_val:
            return False, f"Reduced duality gap nonzero: {p_val} != {d_val}"
        return True, f"VERIFIED SDP EXACT_FR_OPTIMALITY (d_sing={len(w['fr_steps'])}, p*={p_val}, sha256={expected_sha[:12]})"

    return False, f"Unknown SDP status: {status}"


def compute_sos_problem_sha256(problem_dict: dict) -> str:
    canonical = json.dumps(
        {
            "var_names": problem_dict["var_names"],
            "terms": problem_dict["terms"],
        },
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def build_sos_certificate_dict(
    poly_q: dict,
    var_names: list,
    lower_bound: Fraction,
    weights: list,
    factors: list,
    model_name: str = "unnamed_sos",
) -> dict:
    terms = [[list(mon), _q_to_str(val)] for mon, val in sorted(poly_q.items()) if val != 0]
    prob = {
        "name": model_name,
        "var_names": list(var_names),
        "terms": terms,
    }
    sos_terms = []
    for dk, qk in zip(weights, factors):
        sos_terms.append({
            "weight": _q_to_str(dk),
            "poly": [[list(mon), _q_to_str(val)] for mon, val in sorted(qk.items()) if val != 0],
        })
    return {
        "format": "FacetEx-SOS-Cert-v1",
        "status": "CERTIFIED_SOS_LOWER_BOUND",
        "problem_sha256": compute_sos_problem_sha256(prob),
        "problem": prob,
        "witness": {
            "lower_bound": _q_to_str(lower_bound),
            "sos_terms": sos_terms,
        },
    }


def verify_sos_certificate_dict(cert: dict) -> tuple:
    """
    Zero-trust independent verifier for `FacetEx-SOS-Cert-v1`:
    Checks SHA-256, checks every weight d_k > 0 in Q, and expands
      lower_bound + sum_k d_k * (q_k(x))^2 == p(x)
    identically term-by-term in exact Fraction arithmetic!
    """
    if cert.get("format") != "FacetEx-SOS-Cert-v1":
        return False, f"Unknown SOS certificate format: {cert.get('format')}"
    prob = cert["problem"]
    expected_sha = compute_sos_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (SOS polynomial payload altered)"

    d = len(prob["var_names"])
    zero_mon = tuple([0] * d)
    target = {}
    for mon, val_s in prob["terms"]:
        mt = tuple(int(e) for e in mon)
        fv = _str_to_q(val_s)
        if fv != 0:
            target[mt] = target.get(mt, Fraction(0)) + fv

    w = cert["witness"]
    gamma = _str_to_q(w["lower_bound"])
    acc = {}
    if gamma != 0:
        acc[zero_mon] = gamma
    for idx, term in enumerate(w["sos_terms"]):
        dk = _str_to_q(term["weight"])
        if dk <= 0:
            return False, f"SOS term {idx} has non-positive weight {dk}"
        q_items = [(tuple(int(e) for e in mon), _str_to_q(val_s)) for mon, val_s in term["poly"]]
        for a, (ma, ca) in enumerate(q_items):
            p_aa = tuple(x + y for x, y in zip(ma, ma))
            acc[p_aa] = acc.get(p_aa, Fraction(0)) + dk * ca * ca
            for b_i in range(a + 1, len(q_items)):
                mb, cb = q_items[b_i]
                p_ab = tuple(x + y for x, y in zip(ma, mb))
                acc[p_ab] = acc.get(p_ab, Fraction(0)) + Fraction(2) * dk * ca * cb
    acc = {k: v for k, v in acc.items() if v != 0}
    if acc != target:
        return False, "Exact polynomial identity gamma + sum d_k q_k(x)^2 == p(x) FAILED"
    return (
        True,
        f"VERIFIED EXACT SOS (p(x) >= {w['lower_bound']} = {_q_approx_str(gamma, '.12g')}, "
        f"terms={len(w['sos_terms'])}, sha256={expected_sha[:12]})",
    )


# =============================================================================
# FacetEx-IntervalSDP-Cert-v1 & FacetEx-PolytopePSD-Cert-v1 (v4.2)
# =============================================================================

def _pack_upper_q_str(M) -> list:
    n = len(M)
    return [_q_to_str(M[i][j]) for i in range(n) for j in range(i, n)]


def _unpack_upper_str_q(arr: list, n: int):
    if len(arr) != n * (n + 1) // 2:
        raise ValueError(f"Expected {n * (n + 1) // 2} upper-triangular entries, got {len(arr)}")
    M = [[Fraction(0)] * n for _ in range(n)]
    idx = 0
    for i in range(n):
        for j in range(i, n):
            v = _str_to_q(arr[idx])
            M[i][j] = M[j][i] = v
            idx += 1
    return M


def _serialize_ldl_compact(ldl: dict) -> dict:
    L = ldl["L"]
    n = len(ldl["D"])
    L_lower = [_q_to_str(L[i][j]) for i in range(1, n) for j in range(i)]
    return {
        "perm": [int(p) for p in ldl["perm"]],
        "L_lower": L_lower,
        "D": [_q_to_str(v) for v in ldl["D"]],
        "rank": int(ldl["rank"]),
    }


def compute_interval_sdp_problem_sha256(problem_dict: dict) -> str:
    canonical = json.dumps(
        {
            "n": int(problem_dict["n"]),
            "M_lo_upper": problem_dict["M_lo_upper"],
            "M_hi_upper": problem_dict["M_hi_upper"],
        },
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def build_interval_sdp_certificate_dict(
    M_lo,
    M_hi,
    M_snap,
    H_ldl: dict,
    *,
    pad_mode: str,
    scaling_d=None,
    diag_pad=None,
    frobenius_delta: Fraction = None,
    strict_pd: bool = True,
    model_name: str = "unnamed_interval_sdp",
) -> dict:
    n = len(M_lo)
    prob = {
        "name": model_name,
        "n": int(n),
        "M_lo_upper": _pack_upper_q_str(M_lo),
        "M_hi_upper": _pack_upper_q_str(M_hi),
    }
    witness = {
        "pad_mode": pad_mode,
        "M_snap_upper": _pack_upper_q_str(M_snap),
        "H_ldl": _serialize_ldl_compact(H_ldl),
    }
    if pad_mode == "d_scaled_gershgorin":
        witness["scaling_d"] = [_q_to_str(v) for v in scaling_d]
        witness["diag_pad"] = [_q_to_str(v) for v in diag_pad]
    elif pad_mode == "frobenius":
        witness["frobenius_delta"] = _q_to_str(frobenius_delta)
    else:
        raise ValueError(f"Unsupported interval pad_mode: {pad_mode}")

    status = "CERTIFIED_INTERVAL_PD" if strict_pd else "CERTIFIED_INTERVAL_PSD"
    return {
        "format": "FacetEx-IntervalSDP-Cert-v1",
        "status": status,
        "problem_sha256": compute_interval_sdp_problem_sha256(prob),
        "problem": prob,
        "witness": witness,
    }


def verify_interval_sdp_certificate_dict(cert: dict) -> tuple:
    """
    Zero-trust independent verifier for `FacetEx-IntervalSDP-Cert-v1`:
    Proves in pure exact Fraction arithmetic (ZERO floats, ZERO square roots!) that
    EVERY symmetric matrix M with M_lo <= M <= M_hi entrywise satisfies M >= 0 (or M > 0).
    """
    if cert.get("format") != "FacetEx-IntervalSDP-Cert-v1":
        return False, f"Unknown IntervalSDP certificate format: {cert.get('format')}"
    status = cert.get("status")
    if status not in ("CERTIFIED_INTERVAL_PD", "CERTIFIED_INTERVAL_PSD"):
        return False, f"Unknown IntervalSDP status: {status}"
    prob = cert["problem"]
    expected_sha = compute_interval_sdp_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (IntervalSDP problem payload altered)"

    n = int(prob["n"])
    try:
        M_lo = _unpack_upper_str_q(prob["M_lo_upper"], n)
        M_hi = _unpack_upper_str_q(prob["M_hi_upper"], n)
        w = cert["witness"]
        M_snap = _unpack_upper_str_q(w["M_snap_upper"], n)
    except Exception as exc:
        return False, f"Invalid IntervalSDP upper-triangular data: {exc}"

    for i in range(n):
        if M_lo[i][i] > M_hi[i][i]:
            return False, f"Invalid interval at diagonal ({i},{i}): lo > hi"
        if M_snap[i][i] > M_lo[i][i]:
            return False, f"Unsafe diagonal snap at ({i},{i}): M_snap > M_lo"
        for j in range(i + 1, n):
            if M_lo[i][j] > M_hi[i][j]:
                return False, f"Invalid interval at ({i},{j}): lo > hi"

    pad_mode = w.get("pad_mode")
    H = [[M_snap[i][j] for j in range(n)] for i in range(n)]

    if pad_mode == "d_scaled_gershgorin":
        d_vec = [_str_to_q(v) for v in w["scaling_d"]]
        r_vec = [_str_to_q(v) for v in w["diag_pad"]]
        if len(d_vec) != n or len(r_vec) != n:
            return False, "scaling_d / diag_pad dimension mismatch"
        for i in range(n):
            if d_vec[i] <= 0:
                return False, f"Non-positive scaling weight d[{i}] = {d_vec[i]}"
            if r_vec[i] < 0:
                return False, f"Negative diagonal pad r[{i}] = {r_vec[i]}"
        # Check exact SOS inequality: r_i * d_i >= sum_{j != i} e_ij * d_j
        row_acc = [Fraction(0)] * n
        for i in range(n):
            for j in range(i + 1, n):
                e1 = M_hi[i][j] - M_snap[i][j]
                e2 = M_snap[i][j] - M_lo[i][j]
                eij = e1 if e1 >= e2 else e2
                if eij > 0:
                    row_acc[i] += eij * d_vec[j]
                    row_acc[j] += eij * d_vec[i]
        for i in range(n):
            if r_vec[i] * d_vec[i] < row_acc[i]:
                return False, f"D-scaled Rump/SOS diagonal pad insufficient at row {i}"
            H[i][i] -= r_vec[i]
    elif pad_mode == "frobenius":
        delta_f = _str_to_q(w["frobenius_delta"])
        if delta_f < 0:
            return False, f"Negative frobenius_delta = {delta_f}"
        err_sq = Fraction(0)
        for i in range(n):
            for j in range(i + 1, n):
                e1 = M_hi[i][j] - M_snap[i][j]
                e2 = M_snap[i][j] - M_lo[i][j]
                eij = e1 if e1 >= e2 else e2
                if eij > 0:
                    err_sq += Fraction(2) * eij * eij
        if delta_f * delta_f < err_sq:
            return False, "Frobenius pad delta^2 < 2 * sum_{i<j} e_ij^2"
        for i in range(n):
            H[i][i] -= delta_f
    else:
        return False, f"Unknown IntervalSDP pad_mode: {pad_mode}"

    ok, msg = _check_ldl_psd_exact(H, w["H_ldl"], "IntervalSDP H")
    if not ok:
        return False, msg
    D = [_str_to_q(v) for v in w["H_ldl"]["D"]]
    rank = sum(1 for v in D if v > 0)
    if status == "CERTIFIED_INTERVAL_PD" and rank != n:
        return False, f"CERTIFIED_INTERVAL_PD requires full rank {n}, got {rank}"
    return (
        True,
        f"VERIFIED INTERVAL SDP {status} (n={n}, rank={rank}, pad={pad_mode}, sha256={expected_sha[:12]})",
    )


def compute_polytope_psd_problem_sha256(problem_dict: dict) -> str:
    canonical = json.dumps(
        {
            "d": int(problem_dict["d"]),
            "n_vertices": int(problem_dict["n_vertices"]),
            "S_lo_verts_upper": problem_dict["S_lo_verts_upper"],
            "S_hi_verts_upper": problem_dict["S_hi_verts_upper"],
        },
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def build_polytope_psd_certificate_dict(
    S_lo_verts,
    S_hi_verts,
    vertex_upper_bounds: list,
    *,
    witness_type: str,
    w=None,
    W=None,
    W_ldl: dict = None,
    model_name: str = "unnamed_polytope_psd",
) -> dict:
    V = len(S_lo_verts)
    d = len(S_lo_verts[0])
    prob = {
        "name": model_name,
        "d": int(d),
        "n_vertices": int(V),
        "S_lo_verts_upper": [_pack_upper_q_str(S) for S in S_lo_verts],
        "S_hi_verts_upper": [_pack_upper_q_str(S) for S in S_hi_verts],
    }
    witness = {
        "witness_type": witness_type,
        "vertex_upper_bounds": [_q_to_str(q) for q in vertex_upper_bounds],
        "max_upper_bound": _q_to_str(max(vertex_upper_bounds)),
    }
    if witness_type == "rank1":
        witness["w"] = [_q_to_str(v) for v in w]
    elif witness_type == "psd_matrix":
        witness["W_upper"] = _pack_upper_q_str(W)
        witness["W_ldl"] = _serialize_ldl_compact(W_ldl)
    else:
        raise ValueError(f"Unsupported polytope witness_type: {witness_type}")

    return {
        "format": "FacetEx-PolytopePSD-Cert-v1",
        "status": "CERTIFIED_POLYTOPE_PSD_DISJOINT",
        "problem_sha256": compute_polytope_psd_problem_sha256(prob),
        "problem": prob,
        "witness": witness,
    }


def verify_polytope_psd_certificate_dict(cert: dict) -> tuple:
    """
    Zero-trust independent verifier for `FacetEx-PolytopePSD-Cert-v1`:
    Proves in pure exact Fraction arithmetic (ZERO floats, ZERO square roots!) that
    conv(U_k [S_lo^(k), S_hi^(k)]) cap S_+^d == empty via W >= 0 and max_k sup <W, S_k> < 0.
    """
    if cert.get("format") != "FacetEx-PolytopePSD-Cert-v1":
        return False, f"Unknown PolytopePSD certificate format: {cert.get('format')}"
    if cert.get("status") != "CERTIFIED_POLYTOPE_PSD_DISJOINT":
        return False, f"Unknown PolytopePSD status: {cert.get('status')}"
    prob = cert["problem"]
    expected_sha = compute_polytope_psd_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (PolytopePSD problem payload altered)"

    d = int(prob["d"])
    V = int(prob["n_vertices"])
    U = d * (d + 1) // 2
    if d <= 0 or V <= 0 or len(prob["S_lo_verts_upper"]) != V or len(prob["S_hi_verts_upper"]) != V:
        return False, "Invalid PolytopePSD vertex dimensions"

    w = cert["witness"]
    wtype = w.get("witness_type")
    if wtype == "rank1":
        wv = [_str_to_q(x) for x in w["w"]]
        if len(wv) != d:
            return False, "Rank-1 witness vector length mismatch"
        W_upper = [wv[i] * wv[j] for i in range(d) for j in range(i, d)]
    elif wtype == "psd_matrix":
        try:
            W_mat = _unpack_upper_str_q(w["W_upper"], d)
        except Exception as exc:
            return False, f"Invalid W_upper: {exc}"
        ok_w, msg_w = _check_ldl_psd_exact(W_mat, w["W_ldl"], "separating W")
        if not ok_w:
            return False, msg_w
        W_upper = [W_mat[i][j] for i in range(d) for j in range(i, d)]
    else:
        return False, f"Unknown PolytopePSD witness_type: {wtype}"

    claimed_ubs = [_str_to_q(x) for x in w["vertex_upper_bounds"]]
    claimed_max = _str_to_q(w["max_upper_bound"])
    if len(claimed_ubs) != V:
        return False, "vertex_upper_bounds length mismatch"

    max_q = None
    for k in range(V):
        lo_k = prob["S_lo_verts_upper"][k]
        hi_k = prob["S_hi_verts_upper"][k]
        if len(lo_k) != U or len(hi_k) != U:
            return False, f"Vertex {k} upper-tri length mismatch"
        acc = Fraction(0)
        u = 0
        for i in range(d):
            for j in range(i, d):
                lo_v = _str_to_q(lo_k[u])
                hi_v = _str_to_q(hi_k[u])
                if lo_v > hi_v:
                    return False, f"Invalid interval at vertex {k} entry ({i},{j}): lo > hi"
                wij = W_upper[u]
                if wij != 0:
                    term = wij * (hi_v if wij > 0 else lo_v)
                    acc += term if i == j else Fraction(2) * term
                u += 1
        if acc != claimed_ubs[k]:
            return False, f"Vertex {k} upper bound mismatch: computed {acc} != claimed {claimed_ubs[k]}"
        if acc >= 0:
            return False, f"Separation failed at vertex {k}: sup <W, S_k> = {acc} >= 0"
        if max_q is None or acc > max_q:
            max_q = acc

    if max_q != claimed_max or max_q >= 0:
        return False, f"max_upper_bound invalid: computed {max_q}, claimed {claimed_max}"
    return (
        True,
        f"VERIFIED POLYTOPE PSD EXCLUSION (d={d}, verts={V}, type={wtype}, "
        f"max_ub={_q_approx_str(max_q)}, sha256={expected_sha[:12]})",
    )


def _is_prime_int(p: int) -> bool:
    if p < 2:
        return False
    if p in (2, 3):
        return True
    if p % 2 == 0 or p % 3 == 0:
        return False
    d = 5
    while d * d <= p:
        if p % d == 0 or p % (d + 2) == 0:
            return False
        d += 6
    return True


def _serialize_poly_q(poly: dict) -> list:
    return [[list(mon), _q_to_str(val)] for mon, val in sorted(poly.items()) if val != 0]


def _deserialize_poly_q(terms: list, n: int) -> dict:
    out = {}
    for mon_list, val_str in terms:
        if len(mon_list) != n:
            raise ValueError(f"Monomial length {len(mon_list)} != n={n}")
        mt = tuple(int(e) for e in mon_list)
        if any(e < 0 for e in mt):
            raise ValueError("Negative exponent in polynomial")
        fv = _str_to_q(val_str)
        if fv != 0:
            out[mt] = out.get(mt, Fraction(0)) + fv
            if out[mt] == 0:
                del out[mt]
    return out


def _poly_add_q(a: dict, b: dict, scale: Fraction = Fraction(1)) -> dict:
    out = dict(a)
    for m, v in b.items():
        nv = out.get(m, Fraction(0)) + scale * v
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def _poly_mul_q(a: dict, b: dict) -> dict:
    out = {}
    for ma, va in a.items():
        if va == 0:
            continue
        for mb, vb in b.items():
            if vb == 0:
                continue
            mc = tuple(x + y for x, y in zip(ma, mb))
            nv = out.get(mc, Fraction(0)) + va * vb
            if nv == 0:
                out.pop(mc, None)
            else:
                out[mc] = nv
    return out


def compute_hybrid_modp_problem_sha256(problem_dict: dict) -> str:
    """Deterministic SHA-256 fingerprint of a Hybrid LP/SOS |><| Mod-p problem."""
    payload = {
        "mode": problem_dict["mode"],
        "modulus": problem_dict["modulus"],
        "n": problem_dict["n"],
        "binary_vars": problem_dict["binary_vars"],
        "modp": problem_dict["modp"],
    }
    if "lp" in problem_dict:
        payload["lp"] = problem_dict["lp"]
    if "sos" in problem_dict:
        payload["sos"] = problem_dict["sos"]
    canonical = json.dumps(payload, separators=(",", ":"), sort_keys=True).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def _serialize_sos_bound_block(blk: dict) -> dict:
    ldl_obj = blk["Q_ldl"]
    if not isinstance(ldl_obj, dict):
        ldl_obj = {
            "perm": list(ldl_obj.perm),
            "L": ldl_obj.L,
            "D": ldl_obj.D,
            "rank": int(ldl_obj.rank),
        }
    return {
        "sense": int(blk["sense"]),
        "gamma": _q_to_str(blk["gamma"]),
        "basis_monomials": [list(m) for m in blk["basis_monomials"]],
        "Q_upper": _pack_upper_q_str(blk["Q_mat"]),
        "Q_ldl": _serialize_ldl_compact(ldl_obj),
        "bool_mu": {str(int(k)): _q_to_str(v) for k, v in sorted(blk["bool_mu"].items()) if v != 0},
        "eq_multipliers": [_serialize_poly_q(p) for p in blk["eq_multipliers"]],
        "ineq_multipliers": [_q_to_str(v) for v in blk["ineq_multipliers"]],
    }


def build_hybrid_modp_certificate_dict(
    mode: str,
    modulus: int,
    n: int,
    binary_vars: list,
    modp_problem: dict,
    steps: list,
    termination: str,
    final_witness: dict,
    lp_problem: dict = None,
    sos_problem: dict = None,
    model_name: str = "unnamed_hybrid_modp",
) -> dict:
    """Build a self-contained `FacetEx-Hybrid-ModP-Cert-v1` zero-trust certificate."""
    p = int(modulus)
    prob = {
        "name": model_name,
        "mode": mode,
        "modulus": p,
        "n": int(n),
        "binary_vars": [int(j) for j in binary_vars],
        "modp": {
            "m": int(modp_problem["m"]),
            "n": int(modp_problem["n"]),
            "rows": [int(r) for r in modp_problem["rows"]],
            "cols": [int(c) for c in modp_problem["cols"]],
            "vals": [int(v) % p for v in modp_problem["vals"]],
            "b": [int(v) % p for v in modp_problem["b"]],
        },
    }
    if mode == "LP_MODP":
        prob["lp"] = {
            "m": int(lp_problem["m"]),
            "n": int(lp_problem["n"]),
            "rows": [int(r) for r in lp_problem["rows"]],
            "cols": [int(c) for c in lp_problem["cols"]],
            "vals": [_q_to_str(v) for v in lp_problem["vals"]],
            "b": [_q_to_str(v) for v in lp_problem["b"]],
            "lb": [_q_to_str(v) for v in lp_problem["lb"]],
            "ub": [_q_to_str(v) for v in lp_problem["ub"]],
        }
        status = "CERTIFIED_INFEASIBLE_HYBRID_LP_MODP"
    elif mode == "SOS_MODP":
        prob["sos"] = {
            "var_names": list(sos_problem["var_names"]),
            "degree": int(sos_problem["degree"]),
            "poly_eqs": [_serialize_poly_q(h) for h in sos_problem["poly_eqs"]],
            "poly_ineqs": [_serialize_poly_q(g) for g in sos_problem["poly_ineqs"]],
        }
        status = "CERTIFIED_INFEASIBLE_HYBRID_SOS_MODP"
    else:
        raise ValueError(f"Unsupported hybrid mode: {mode}")

    ser_steps = []
    for st in steps:
        kind = st["kind"]
        if kind == "lp_row_modp":
            ser_steps.append({
                "kind": kind,
                "u_lp": [_q_to_str(v) for v in st["u_lp"]],
                "c_int": [int(v) for v in st["c_int"]],
                "gamma_int": int(st["gamma_int"]),
            })
        elif kind == "lp_dual_pinch":
            ser_steps.append({
                "kind": kind,
                "c_int": [int(v) for v in st["c_int"]],
                "gamma_int": int(st["gamma_int"]),
                "y_lo": [_q_to_str(v) for v in st["y_lo"]],
                "y_hi": [_q_to_str(v) for v in st["y_hi"]],
            })
        elif kind == "modp_unit_to_lp":
            ser_steps.append({
                "kind": kind,
                "col": int(st["col"]),
                "val": int(st["val"]),
                "y_modp": [int(v) % p for v in st["y_modp"]],
            })
        elif kind == "mod2_pair_to_lp":
            ser_steps.append({
                "kind": kind,
                "col1": int(st["col1"]),
                "col2": int(st["col2"]),
                "rhs": int(st["rhs"]),
                "y_modp": [int(v) % p for v in st["y_modp"]],
            })
        elif kind == "sos_pinch":
            ser_steps.append({
                "kind": kind,
                "c_int": [int(v) for v in st["c_int"]],
                "gamma_int": int(st["gamma_int"]),
                "lower_sos": _serialize_sos_bound_block(st["lower_sos"]),
                "upper_sos": _serialize_sos_bound_block(st["upper_sos"]),
            })
        else:
            raise ValueError(f"Unknown hybrid step kind: {kind}")

    ser_final = {}
    if termination == "modp_refutation":
        ser_final["y_refute"] = [int(v) % p for v in final_witness["y_refute"]]
    elif termination == "lp_farkas":
        ser_final["y_farkas"] = [_q_to_str(v) for v in final_witness["y_farkas"]]
    elif termination == "lp_integer_gap":
        ser_final["c_int"] = [int(v) for v in final_witness["c_int"]]
        ser_final["y_lo"] = [_q_to_str(v) for v in final_witness["y_lo"]]
        ser_final["y_hi"] = [_q_to_str(v) for v in final_witness["y_hi"]]
    elif termination == "binary_residue_contradiction":
        ser_final["col"] = int(final_witness["col"])
        ser_final["residue"] = int(final_witness["residue"])
        ser_final["y_modp"] = [int(v) % p for v in final_witness["y_modp"]]
    else:
        raise ValueError(f"Unknown hybrid termination: {termination}")

    return {
        "format": "FacetEx-Hybrid-ModP-Cert-v1",
        "status": status,
        "problem_sha256": compute_hybrid_modp_problem_sha256(prob),
        "problem": prob,
        "witness": {
            "steps": ser_steps,
            "termination": termination,
            "final": ser_final,
        },
    }


def _check_modp_comb(A_mp: list, b_mp: list, y: list, target_a: list, target_b: int, p: int) -> tuple:
    m = len(b_mp)
    n = len(target_a)
    if len(y) != m:
        return False, f"Mod-p multiplier length {len(y)} != {m}"
    acc_a = [0] * n
    acc_b = 0
    for i in range(m):
        yi = int(y[i]) % p
        if yi == 0:
            continue
        acc_b = (acc_b + yi * b_mp[i]) % p
        row = A_mp[i]
        for j in range(n):
            if row[j]:
                acc_a[j] = (acc_a[j] + yi * row[j]) % p
    for j in range(n):
        if acc_a[j] != (target_a[j] % p):
            return False, f"Mod-p linear combination mismatch at col {j}: {acc_a[j]} != {target_a[j] % p}"
    if acc_b != (target_b % p):
        return False, f"Mod-p RHS mismatch: {acc_b} != {target_b % p}"
    return True, "OK"


def _lp_dual_lower_bound_verify(lp_A: list, lp_b: list, lb: list, ub: list, c_q: list, y_q: list):
    m = len(lp_b)
    n = len(c_q)
    if len(y_q) != m:
        return None, f"LP dual vector length {len(y_q)} != {m}"
    aty = [Fraction(0)] * n
    for i in range(m):
        yi = y_q[i]
        if yi == 0:
            continue
        for j, aij in lp_A[i].items():
            aty[j] += aij * yi
    dobj = sum((lp_b[i] * y_q[i] for i in range(m) if lp_b[i] != 0 and y_q[i] != 0), Fraction(0))
    for j in range(n):
        sj = c_q[j] - aty[j]
        if sj > 0:
            if lb[j] is None:
                return None, f"LP dual infeasible (s[{j}] > 0 with lb=-inf)"
            dobj += sj * lb[j]
        elif sj < 0:
            if ub[j] is None:
                return None, f"LP dual infeasible (s[{j}] < 0 with ub=+inf)"
            dobj += sj * ub[j]
    return dobj, "OK"


def _verify_sos_bound_block(blk: dict, n: int, bin_set: set, eqs_q: list, ineqs_q: list, c_int: list, expected_sense: int):
    sense = int(blk["sense"])
    if sense != expected_sense:
        return None, f"SOS block sense mismatch: {sense} != {expected_sense}"
    gamma = _str_to_q(blk["gamma"])
    basis = [tuple(int(e) for e in m) for m in blk["basis_monomials"]]
    N = len(basis)
    if N == 0:
        return None, "Empty SOS basis"
    try:
        Q_mat = _unpack_upper_str_q(blk["Q_upper"], N)
    except Exception as exc:
        return None, f"Invalid SOS Q_upper: {exc}"
    ok_q, msg_q = _check_ldl_psd_exact(Q_mat, blk["Q_ldl"], "Hybrid SOS Gram Q")
    if not ok_q:
        return None, msg_q

    # Expand v(x)^T Q v(x) identically in exact Fraction arithmetic
    rhs_poly = {}
    for i in range(N):
        for j in range(i, N):
            qij = Q_mat[i][j]
            if qij == 0:
                continue
            mult = qij if i == j else Fraction(2) * qij
            pm = tuple(a + b for a, b in zip(basis[i], basis[j]))
            nv = rhs_poly.get(pm, Fraction(0)) + mult
            if nv == 0:
                rhs_poly.pop(pm, None)
            else:
                rhs_poly[pm] = nv

    # Add sum_{j in bin} mu_j * (x_j^2 - x_j)
    for k_str, v_str in blk.get("bool_mu", {}).items():
        j = int(k_str)
        if j not in bin_set:
            return None, f"bool_mu references non-binary variable {j}"
        mv = _str_to_q(v_str)
        if mv != 0:
            m2 = tuple(2 if t == j else 0 for t in range(n))
            m1 = tuple(1 if t == j else 0 for t in range(n))
            rhs_poly = _poly_add_q(rhs_poly, {m2: Fraction(1), m1: Fraction(-1)}, mv)

    # Add sum_k lam_k(x) * h_k(x)
    eq_mults = blk.get("eq_multipliers", [])
    if len(eq_mults) != len(eqs_q):
        return None, "eq_multipliers count mismatch"
    for k, lm_terms in enumerate(eq_mults):
        lm = _deserialize_poly_q(lm_terms, n)
        if lm:
            rhs_poly = _poly_add_q(rhs_poly, _poly_mul_q(lm, eqs_q[k]), Fraction(1))

    # Add sum_l tau_l * g_l(x) with tau_l >= 0
    ineq_mults = [_str_to_q(v) for v in blk.get("ineq_multipliers", [])]
    if len(ineq_mults) != len(ineqs_q):
        return None, "ineq_multipliers count mismatch"
    for l, tv in enumerate(ineq_mults):
        if tv < 0:
            return None, f"Negative SOS inequality multiplier tau[{l}] = {tv}"
        if tv != 0:
            rhs_poly = _poly_add_q(rhs_poly, ineqs_q[l], tv)

    # Build exact target polynomial: sense * (c^T x - gamma)
    zero_mon = (0,) * n
    target_poly = {}
    c0 = -Fraction(sense) * gamma
    if c0 != 0:
        target_poly[zero_mon] = c0
    for j, cj in enumerate(c_int):
        if cj != 0:
            mj = tuple(1 if t == j else 0 for t in range(n))
            target_poly[mj] = Fraction(sense * cj)

    if rhs_poly != target_poly:
        return None, "SOS polynomial identity mismatch in exact Q[x]"
    return gamma, "OK"


def verify_hybrid_modp_certificate_dict(cert: dict) -> tuple:
    """
    Zero-trust independent verifier for `FacetEx-Hybrid-ModP-Cert-v1` (ZERO floats, ZERO C/DLL/solver!).
    Checks SHA-256 fingerprint, every LP/SOS-to-Mod-p and Mod-p-to-LP step in exact Fraction / F_p
    arithmetic, and the final exact contradiction (F_p refutation, LP Farkas, integer gap, or binary residue).
    """
    if cert.get("format") != "FacetEx-Hybrid-ModP-Cert-v1":
        return False, f"Unknown Hybrid ModP certificate format: {cert.get('format')}"
    prob = cert["problem"]
    expected_sha = compute_hybrid_modp_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (Hybrid ModP problem payload altered)"

    mode = prob.get("mode")
    p = int(prob["modulus"])
    n = int(prob["n"])
    if not _is_prime_int(p):
        return False, f"Modulus p={p} is not prime"
    if n < 0:
        return False, f"Invalid variable count n={n}"
    bin_list = [int(j) for j in prob["binary_vars"]]
    if any(j < 0 or j >= n for j in bin_list):
        return False, "binary_vars index out of range"
    bin_set = set(bin_list)

    mp = prob["modp"]
    m_mp = int(mp["m"])
    if int(mp["n"]) != n or len(mp["b"]) != m_mp:
        return False, "Invalid modp problem dimensions"
    cur_mp_A = [[0] * n for _ in range(m_mp)]
    for r, c, v in zip(mp["rows"], mp["cols"], mp["vals"]):
        ri, ci = int(r), int(c)
        if ri < 0 or ri >= m_mp or ci < 0 or ci >= n:
            return False, "Mod-p COO index out of range"
        cur_mp_A[ri][ci] = (cur_mp_A[ri][ci] + int(v)) % p
    cur_mp_b = [int(v) % p for v in mp["b"]]

    w = cert["witness"]
    steps = w.get("steps", [])
    term = w.get("termination")
    fin = w.get("final", {})

    if mode == "LP_MODP":
        if cert.get("status") != "CERTIFIED_INFEASIBLE_HYBRID_LP_MODP":
            return False, f"Unexpected LP_MODP status: {cert.get('status')}"
        lp = prob["lp"]
        m_lp = int(lp["m"])
        if int(lp["n"]) != n or len(lp["b"]) != m_lp or len(lp["lb"]) != n or len(lp["ub"]) != n:
            return False, "Invalid LP problem dimensions"
        cur_lp_A = [{} for _ in range(m_lp)]
        for r, c, v_s in zip(lp["rows"], lp["cols"], lp["vals"]):
            ri, ci = int(r), int(c)
            if ri < 0 or ri >= m_lp or ci < 0 or ci >= n:
                return False, "LP COO index out of range"
            fv = _str_to_q(v_s)
            if fv != 0:
                cur_lp_A[ri][ci] = cur_lp_A[ri].get(ci, Fraction(0)) + fv
        cur_lp_b = [_str_to_q(v) for v in lp["b"]]
        lb = [_str_to_q(v) for v in lp["lb"]]
        ub = [_str_to_q(v) for v in lp["ub"]]
        for j in bin_set:
            if lb[j] is None or lb[j] < Fraction(0):
                lb[j] = Fraction(0)
            if ub[j] is None or ub[j] > Fraction(1):
                ub[j] = Fraction(1)

        for idx, st in enumerate(steps):
            kind = st.get("kind")
            if kind == "lp_row_modp":
                u = [_str_to_q(v) for v in st["u_lp"]]
                if len(u) != len(cur_lp_b):
                    return False, f"Step {idx}: u_lp length mismatch"
                c_q = [Fraction(0)] * n
                g_q = Fraction(0)
                for i, ui in enumerate(u):
                    if ui == 0:
                        continue
                    g_q += ui * cur_lp_b[i]
                    for j, aij in cur_lp_A[i].items():
                        c_q[j] += ui * aij
                if any(v.denominator != 1 for v in c_q) or g_q.denominator != 1:
                    return False, f"Step {idx}: lp_row_modp produced non-integer row"
                c_int = [int(v.numerator) for v in c_q]
                g_int = int(g_q.numerator)
                if c_int != [int(v) for v in st["c_int"]] or g_int != int(st["gamma_int"]):
                    return False, f"Step {idx}: lp_row_modp claimed vector mismatch"
                cur_mp_A.append([v % p for v in c_int])
                cur_mp_b.append(g_int % p)

            elif kind == "lp_dual_pinch":
                c_int = [int(v) for v in st["c_int"]]
                g_int = int(st["gamma_int"])
                if len(c_int) != n:
                    return False, f"Step {idx}: c_int length mismatch"
                c_q = [Fraction(v) for v in c_int]
                neg_c_q = [-v for v in c_q]
                y_lo = [_str_to_q(v) for v in st["y_lo"]]
                y_hi = [_str_to_q(v) for v in st["y_hi"]]
                d_lo, m_lo = _lp_dual_lower_bound_verify(cur_lp_A, cur_lp_b, lb, ub, c_q, y_lo)
                if d_lo is None:
                    return False, f"Step {idx} (lower pinch): {m_lo}"
                d_hi, m_hi = _lp_dual_lower_bound_verify(cur_lp_A, cur_lp_b, lb, ub, neg_c_q, y_hi)
                if d_hi is None:
                    return False, f"Step {idx} (upper pinch): {m_hi}"
                if not (d_lo > Fraction(g_int - 1) and (-d_hi) < Fraction(g_int + 1)):
                    return False, f"Step {idx}: LP dual pinch [{d_lo}, {-d_hi}] does not uniquely pin integer {g_int}"
                cur_lp_A.append({j: Fraction(v) for j, v in enumerate(c_int) if v != 0})
                cur_lp_b.append(Fraction(g_int))
                cur_mp_A.append([v % p for v in c_int])
                cur_mp_b.append(g_int % p)

            elif kind == "modp_unit_to_lp":
                col = int(st["col"])
                val = int(st["val"])
                if col not in bin_set or val not in (0, 1):
                    return False, f"Step {idx}: invalid binary unit deduction col={col}, val={val}"
                tgt = [1 if j == col else 0 for j in range(n)]
                ok_c, msg_c = _check_modp_comb(cur_mp_A, cur_mp_b, st["y_modp"], tgt, val, p)
                if not ok_c:
                    return False, f"Step {idx} (modp_unit_to_lp): {msg_c}"
                cur_lp_A.append({col: Fraction(1)})
                cur_lp_b.append(Fraction(val))

            elif kind == "mod2_pair_to_lp":
                if p != 2:
                    return False, f"Step {idx}: mod2_pair_to_lp only valid for p=2"
                c1, c2, rhs = int(st["col1"]), int(st["col2"]), int(st["rhs"])
                if c1 not in bin_set or c2 not in bin_set or c1 == c2 or rhs not in (0, 1):
                    return False, f"Step {idx}: invalid binary pair lock ({c1}, {c2}, {rhs})"
                tgt = [1 if j in (c1, c2) else 0 for j in range(n)]
                ok_c, msg_c = _check_modp_comb(cur_mp_A, cur_mp_b, st["y_modp"], tgt, rhs, 2)
                if not ok_c:
                    return False, f"Step {idx} (mod2_pair_to_lp): {msg_c}"
                if rhs == 0:
                    cur_lp_A.append({c1: Fraction(1), c2: Fraction(-1)})
                    cur_lp_b.append(Fraction(0))
                else:
                    cur_lp_A.append({c1: Fraction(1), c2: Fraction(1)})
                    cur_lp_b.append(Fraction(1))
            else:
                return False, f"Step {idx}: unknown LP_MODP step kind {kind}"

        if term == "modp_refutation":
            ok_r, msg_r = _check_modp_comb(cur_mp_A, cur_mp_b, fin["y_refute"], [0] * n, 1, p)
            if not ok_r:
                return False, f"Final mod-p refutation failed: {msg_r}"
        elif term == "lp_farkas":
            yf = [_str_to_q(v) for v in fin["y_farkas"]]
            if len(yf) != len(cur_lp_b):
                return False, "Final LP Farkas ray length mismatch"
            if all(v == 0 for v in yf):
                if not any(lb[j] is not None and ub[j] is not None and lb[j] > ub[j] for j in range(n)):
                    return False, "Zero Farkas ray without contradictory bounds"
            else:
                aty = [Fraction(0)] * n
                for i, yi in enumerate(yf):
                    if yi != 0:
                        for j, aij in cur_lp_A[i].items():
                            aty[j] += aij * yi
                bnd = Fraction(0)
                for j in range(n):
                    zj = aty[j]
                    if zj > 0:
                        if ub[j] is None:
                            return False, f"Farkas condition failed (ub=+inf) at col {j}"
                        bnd += zj * ub[j]
                    elif zj < 0:
                        if lb[j] is None:
                            return False, f"Farkas condition failed (lb=-inf) at col {j}"
                        bnd += zj * lb[j]
                by = sum((cur_lp_b[i] * yf[i] for i in range(len(cur_lp_b)) if cur_lp_b[i] != 0 and yf[i] != 0), Fraction(0))
                if by <= bnd:
                    return False, f"Final LP Farkas gap not positive: {by} <= {bnd}"
        elif term == "lp_integer_gap":
            c_int = [int(v) for v in fin["c_int"]]
            c_q = [Fraction(v) for v in c_int]
            neg_c_q = [-v for v in c_q]
            d_lo, m_lo = _lp_dual_lower_bound_verify(cur_lp_A, cur_lp_b, lb, ub, c_q, [_str_to_q(v) for v in fin["y_lo"]])
            d_hi, m_hi = _lp_dual_lower_bound_verify(cur_lp_A, cur_lp_b, lb, ub, neg_c_q, [_str_to_q(v) for v in fin["y_hi"]])
            if d_lo is None or d_hi is None:
                return False, f"Final lp_integer_gap dual invalid: {m_lo} / {m_hi}"
            g_lo = (d_lo.numerator // d_lo.denominator) + (0 if d_lo.denominator == 1 else 1)
            neg_d_hi = -d_hi
            g_hi = neg_d_hi.numerator // neg_d_hi.denominator
            if g_lo <= g_hi:
                return False, f"Final lp_integer_gap invalid: integer exists in [{g_lo}, {g_hi}]"
        elif term == "binary_residue_contradiction":
            col = int(fin["col"])
            res = int(fin["residue"])
            if p < 3 or col not in bin_set or res < 2 or res >= p:
                return False, "Invalid binary_residue_contradiction parameters"
            tgt = [1 if j == col else 0 for j in range(n)]
            ok_c, msg_c = _check_modp_comb(cur_mp_A, cur_mp_b, fin["y_modp"], tgt, res, p)
            if not ok_c:
                return False, f"Final binary residue check failed: {msg_c}"
        else:
            return False, f"Unknown LP_MODP termination: {term}"

        return (
            True,
            f"VERIFIED HYBRID LP|><|MOD-{p} INFEASIBLE (n={n}, steps={len(steps)}, term={term}, sha256={expected_sha[:12]})",
        )

    if mode == "SOS_MODP":
        if cert.get("status") != "CERTIFIED_INFEASIBLE_HYBRID_SOS_MODP":
            return False, f"Unexpected SOS_MODP status: {cert.get('status')}"
        sos = prob["sos"]
        if len(sos["var_names"]) != n:
            return False, "SOS var_names length mismatch"
        try:
            eqs_q = [_deserialize_poly_q(t, n) for t in sos["poly_eqs"]]
            ineqs_q = [_deserialize_poly_q(t, n) for t in sos["poly_ineqs"]]
        except Exception as exc:
            return False, f"Invalid SOS problem polynomials: {exc}"

        for idx, st in enumerate(steps):
            if st.get("kind") != "sos_pinch":
                return False, f"Step {idx}: unknown SOS_MODP step kind {st.get('kind')}"
            c_int = [int(v) for v in st["c_int"]]
            g_int = int(st["gamma_int"])
            if len(c_int) != n:
                return False, f"Step {idx}: c_int length mismatch"
            g_lo, m_lo = _verify_sos_bound_block(st["lower_sos"], n, bin_set, eqs_q, ineqs_q, c_int, +1)
            if g_lo is None:
                return False, f"Step {idx} (lower SOS): {m_lo}"
            g_hi, m_hi = _verify_sos_bound_block(st["upper_sos"], n, bin_set, eqs_q, ineqs_q, c_int, -1)
            if g_hi is None:
                return False, f"Step {idx} (upper SOS): {m_hi}"
            if not (g_lo > Fraction(g_int - 1) and g_hi < Fraction(g_int + 1)):
                return False, f"Step {idx}: SOS bounds [{g_lo}, {g_hi}] do not uniquely pin integer {g_int}"
            cur_mp_A.append([v % p for v in c_int])
            cur_mp_b.append(g_int % p)

        if term != "modp_refutation":
            return False, f"Unsupported SOS_MODP termination: {term}"
        ok_r, msg_r = _check_modp_comb(cur_mp_A, cur_mp_b, fin["y_refute"], [0] * n, 1, p)
        if not ok_r:
            return False, f"Final mod-p refutation failed: {msg_r}"

        return (
            True,
            f"VERIFIED HYBRID SOS|><|MOD-{p} INFEASIBLE (n={n}, deg={sos['degree']}, steps={len(steps)}, sha256={expected_sha[:12]})",
        )

    return False, f"Unknown Hybrid ModP mode: {mode}"


# =============================================================================
# FacetEx-ILP-Cert-v1: Exact 0-1 Binary Branch-and-Cut + CG Cuts + Mod-p Proof Tree
# =============================================================================

def compute_ilp_problem_sha256(problem_dict: dict) -> str:
    """Deterministic SHA-256 fingerprint of an exact 0-1 Binary / Mixed-Binary ILP specification."""
    payload = {
        "n_orig": int(problem_dict["n_orig"]),
        "m_init": int(problem_dict["m_init"]),
        "n_tot": int(problem_dict["n_tot"]),
        "rows": problem_dict["rows"],
        "cols": problem_dict["cols"],
        "vals": problem_dict["vals"],
        "b": problem_dict["b"],
        "c": problem_dict["c"],
        "lb": problem_dict["lb"],
        "ub": problem_dict["ub"],
        "binary_vars": problem_dict["binary_vars"],
        "modulus": int(problem_dict["modulus"]),
        "modp": problem_dict["modp"],
    }
    canonical = json.dumps(payload, separators=(",", ":"), sort_keys=True).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def _serialize_ilp_tree(node: dict, p: int) -> dict:
    kind = node["kind"]
    if kind == "branch":
        return {
            "kind": "branch",
            "var": int(node["var"]),
            "left_0": _serialize_ilp_tree(node["left_0"], p),
            "right_1": _serialize_ilp_tree(node["right_1"], p),
        }
    if kind == "leaf_bound":
        return {"kind": "leaf_bound", "y_dual": [_q_to_str(v) for v in node["y_dual"]]}
    if kind == "leaf_farkas":
        return {"kind": "leaf_farkas", "y_farkas": [_q_to_str(v) for v in node["y_farkas"]]}
    if kind == "leaf_modp":
        return {"kind": "leaf_modp", "y_refute": [int(v) % p for v in node["y_refute"]]}
    if kind == "leaf_modp_residue":
        return {
            "kind": "leaf_modp_residue",
            "col": int(node["col"]),
            "residue": int(node["residue"]),
            "y_modp": [int(v) % p for v in node["y_modp"]],
        }
    raise ValueError(f"Unknown ILP proof-tree node kind: {kind}")


def build_ilp_certificate_dict(
    *,
    status: str,
    n_orig: int,
    m_init: int,
    n_tot: int,
    rows: list,
    cols: list,
    vals: list,
    b: list,
    c: list,
    lb: list,
    ub: list,
    binary_vars: list,
    modulus: int,
    modp_m: int,
    modp_rows: list,
    modp_cols: list,
    modp_vals: list,
    modp_b: list,
    lp_int_modp_sources: list,
    cuts: list,
    tree: dict,
    x_opt=None,
    objective=None,
    model_name: str = "unnamed_binary_ilp",
) -> dict:
    """Build a self-contained zero-trust `FacetEx-ILP-Cert-v1` Branch-and-Cut certificate."""
    p = int(modulus)
    if status not in ("OPTIMAL", "INFEASIBLE"):
        raise ValueError(f"Unsupported ILP certificate status: {status}")
    prob = {
        "name": model_name,
        "n_orig": int(n_orig),
        "m_init": int(m_init),
        "n_tot": int(n_tot),
        "rows": [int(r) for r in rows],
        "cols": [int(col) for col in cols],
        "vals": [_q_to_str(v) for v in vals],
        "b": [_q_to_str(v) for v in b],
        "c": [_q_to_str(v) for v in c],
        "lb": [_q_to_str(v) for v in lb],
        "ub": [_q_to_str(v) for v in ub],
        "binary_vars": [int(j) for j in binary_vars],
        "modulus": p,
        "modp": {
            "m": int(modp_m),
            "n": int(n_tot),
            "rows": [int(r) for r in modp_rows],
            "cols": [int(col) for col in modp_cols],
            "vals": [int(v) % p for v in modp_vals],
            "b": [int(v) % p for v in modp_b],
        },
    }
    ser_cuts = [
        {
            "a_cut": [int(v) for v in ct["a_cut"]],
            "beta_cut": int(ct["beta_cut"]),
            "u_dual": [_q_to_str(v) for v in ct["u_dual"]],
        }
        for ct in cuts
    ]
    witness = {
        "lp_int_modp_sources": [[int(r_i), int(sc)] for r_i, sc in lp_int_modp_sources],
        "cuts": ser_cuts,
        "tree": _serialize_ilp_tree(tree, p),
    }
    if status == "OPTIMAL":
        witness["x_opt"] = [_q_to_str(v) for v in x_opt]
        witness["objective"] = _q_to_str(objective)
    return {
        "format": "FacetEx-ILP-Cert-v1",
        "status": status,
        "problem_sha256": compute_ilp_problem_sha256(prob),
        "problem": prob,
        "witness": witness,
    }


def verify_ilp_certificate_dict(cert: dict) -> tuple:
    """
    Zero-trust independent verifier for `FacetEx-ILP-Cert-v1` (ZERO floats, ZERO C/DLL/solver!).
    Checks:
      1. SHA-256 problem integrity, prime modulus p, valid dimensions & binary_vars.
      2. Exact integer LP-row-to-Mod-p lifts (`lp_int_modp_sources`).
      3. Every root Chvatal-Gomory cut `a_cut^T x <= beta_cut` via exact bounded-LP dual `u_dual`
         proving `max a_cut^T x <= -d_lo < beta_cut + 1` with support(a_cut) subset binary_vars.
      4. If OPTIMAL: exact primal feasibility `A x_opt = b`, `lb <= x_opt <= ub`, `x_opt[j] in {0,1}`
         for all `j in binary_vars`, `A_modp x_opt == b_modp (mod p)`, and `c^T x_opt == objective`.
      5. Complete recursive verification of the Branch-and-Cut proof tree tracking exact path fixings
         (never trusting leaf metadata): every leaf is certified by an exact dual bound, Farkas ray,
         F_p refutation, or binary residue contradiction.
    """
    if cert.get("format") != "FacetEx-ILP-Cert-v1":
        return False, f"Unknown ILP certificate format: {cert.get('format')}"
    status = cert.get("status")
    if status not in ("OPTIMAL", "INFEASIBLE"):
        return False, f"Unknown ILP status: {status}"
    prob = cert["problem"]
    expected_sha = compute_ilp_problem_sha256(prob)
    if cert.get("problem_sha256") != expected_sha:
        return False, "SHA-256 integrity mismatch (ILP problem payload altered)"

    n_orig = int(prob["n_orig"])
    m_init = int(prob["m_init"])
    n_tot = int(prob["n_tot"])
    p = int(prob["modulus"])
    if not _is_prime_int(p):
        return False, f"ILP modulus p={p} is not prime"
    if n_orig < 0 or m_init < 0 or n_tot < n_orig:
        return False, "Invalid ILP problem dimensions"

    bin_list = [int(j) for j in prob["binary_vars"]]
    if len(set(bin_list)) != len(bin_list) or any(j < 0 or j >= n_orig for j in bin_list):
        return False, "Invalid binary_vars list"
    bin_set = set(bin_list)

    rows = prob["rows"]
    cols = prob["cols"]
    vals = [_str_to_q(v) for v in prob["vals"]]
    b_init = [_str_to_q(v) for v in prob["b"]]
    c_init = [_str_to_q(v) for v in prob["c"]]
    lb_init = [_str_to_q(v) for v in prob["lb"]]
    ub_init = [_str_to_q(v) for v in prob["ub"]]

    if not (len(rows) == len(cols) == len(vals) and len(b_init) == m_init and len(c_init) == n_tot and len(lb_init) == n_tot and len(ub_init) == n_tot):
        return False, "ILP array dimension mismatch"

    init_lp_A = [{} for _ in range(m_init)]
    for r, col, fv in zip(rows, cols, vals):
        ri, ci = int(r), int(col)
        if ri < 0 or ri >= m_init or ci < 0 or ci >= n_tot:
            return False, "ILP COO index out of range"
        if fv != 0:
            init_lp_A[ri][ci] = init_lp_A[ri].get(ci, Fraction(0)) + fv

    # Enforce binary bounds [0, 1] on binary_vars
    cur_lb = list(lb_init)
    cur_ub = list(ub_init)
    for j in bin_set:
        if cur_lb[j] is None or cur_lb[j] < Fraction(0):
            cur_lb[j] = Fraction(0)
        if cur_ub[j] is None or cur_ub[j] > Fraction(1):
            cur_ub[j] = Fraction(1)

    mp = prob["modp"]
    m_mp_init = int(mp["m"])
    if int(mp["n"]) != n_tot or len(mp["b"]) != m_mp_init:
        return False, "Invalid ILP modp dimensions"
    if not (len(mp["rows"]) == len(mp["cols"]) == len(mp["vals"])):
        return False, "Invalid ILP modp COO arrays"
    base_mp_A = [[0] * n_tot for _ in range(m_mp_init)]
    for r, col, v in zip(mp["rows"], mp["cols"], mp["vals"]):
        ri, ci = int(r), int(col)
        if ri < 0 or ri >= m_mp_init or ci < 0 or ci >= n_tot:
            return False, "ILP modp COO index out of range"
        base_mp_A[ri][ci] = (base_mp_A[ri][ci] + int(v)) % p
    base_mp_b = [int(v) % p for v in mp["b"]]

    w = cert["witness"]

    # Verify integer LP-row-to-Mod-p lifts
    for idx_s, pair in enumerate(w.get("lp_int_modp_sources", [])):
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            return False, f"Invalid lp_int_modp_sources entry {idx_s}"
        ri, sc = int(pair[0]), int(pair[1])
        if ri < 0 or ri >= m_init or sc == 0:
            return False, f"Invalid lp_int_modp_sources row/scale at {idx_s}"
        row_q = init_lp_A[ri]
        b_sc = b_init[ri] * sc
        if b_sc.denominator != 1:
            return False, f"lp_int_modp_sources {idx_s}: scaled RHS not integer"
        c_mod = [0] * n_tot
        for j, aij in row_q.items():
            if j not in bin_set:
                return False, f"lp_int_modp_sources {idx_s}: row touches non-binary col {j}"
            val_sc = aij * sc
            if val_sc.denominator != 1:
                return False, f"lp_int_modp_sources {idx_s}: scaled coeff not integer at col {j}"
            c_mod[j] = int(val_sc.numerator) % p
        base_mp_A.append(c_mod)
        base_mp_b.append(int(b_sc.numerator) % p)

    # Verify OPTIMAL primal incumbent before cuts (and independently against original LP + mod-p!)
    obj_target = None
    if status == "OPTIMAL":
        if "x_opt" not in w or "objective" not in w:
            return False, "OPTIMAL ILP certificate missing x_opt or objective"
        x_opt = [_str_to_q(v) for v in w["x_opt"]]
        obj_target = _str_to_q(w["objective"])
        if len(x_opt) != n_tot:
            return False, f"x_opt length {len(x_opt)} != {n_tot}"
        for j in range(n_tot):
            if lb_init[j] is not None and x_opt[j] < lb_init[j]:
                return False, f"x_opt violates lb at col {j}"
            if ub_init[j] is not None and x_opt[j] > ub_init[j]:
                return False, f"x_opt violates ub at col {j}"
            if j in bin_set and x_opt[j] not in (Fraction(0), Fraction(1)):
                return False, f"x_opt[{j}] = {x_opt[j]} not binary"
        for i in range(m_init):
            ax_i = sum((aij * x_opt[j] for j, aij in init_lp_A[i].items()), Fraction(0))
            if ax_i != b_init[i]:
                return False, f"x_opt violates initial equality row {i}: {ax_i} != {b_init[i]}"
        for i in range(m_mp_init):
            acc = 0
            for j, aij in enumerate(base_mp_A[i]):
                if aij != 0:
                    if x_opt[j].denominator != 1:
                        return False, f"x_opt[{j}] non-integer in mod-p row {i}"
                    acc = (acc + aij * int(x_opt[j].numerator)) % p
            if acc != base_mp_b[i]:
                return False, f"x_opt violates mod-p row {i}: {acc} != {base_mp_b[i]}"
        primal_obj = sum((c_init[j] * x_opt[j] for j in range(n_tot) if c_init[j] != 0 and x_opt[j] != 0), Fraction(0))
        if primal_obj != obj_target:
            return False, f"x_opt objective mismatch: c^T x_opt = {primal_obj} != {obj_target}"

    # Verify every root Chvatal-Gomory cut sequentially and append its slack column!
    cur_lp_A = [dict(r) for r in init_lp_A]
    cur_lp_b = list(b_init)
    cur_c = list(c_init)
    cur_n = n_tot

    cuts = w.get("cuts", [])
    for idx_c, ct in enumerate(cuts):
        a_cut = [int(v) for v in ct["a_cut"]]
        beta_cut = int(ct["beta_cut"])
        u_dual = [_str_to_q(v) for v in ct["u_dual"]]
        if len(a_cut) != n_tot:
            return False, f"CG cut {idx_c}: a_cut length {len(a_cut)} != {n_tot}"
        for j, av in enumerate(a_cut):
            if av != 0 and j not in bin_set:
                return False, f"CG cut {idx_c}: nonzero coeff on non-binary col {j}"
        neg_a_q = [Fraction(-a_cut[j]) if j < n_tot else Fraction(0) for j in range(cur_n)]
        d_lo, m_lo = _lp_dual_lower_bound_verify(cur_lp_A, cur_lp_b, cur_lb, cur_ub, neg_a_q, u_dual)
        if d_lo is None:
            return False, f"CG cut {idx_c} dual invalid: {m_lo}"
        ub_val = -d_lo
        if not (ub_val < Fraction(beta_cut + 1)):
            return False, f"CG cut {idx_c} invalid: dual upper bound {ub_val} >= beta+1 ({beta_cut + 1})"
        row_new = {j: Fraction(av) for j, av in enumerate(a_cut) if av != 0}
        row_new[cur_n] = Fraction(1)
        cur_lp_A.append(row_new)
        cur_lp_b.append(Fraction(beta_cut))
        cur_c.append(Fraction(0))
        cur_lb.append(Fraction(0))
        cur_ub.append(None)
        cur_n += 1

    # Objective integrality step (valid iff every nonzero c_j is on binary_vars)
    obj_all_int = all((j in bin_set) for j in range(cur_n) if cur_c[j] != 0)
    obj_step = None
    if obj_all_int:
        den_lcm = 1
        for j in range(cur_n):
            if cur_c[j] != 0:
                den_lcm = lcm(den_lcm, cur_c[j].denominator)
        obj_step = Fraction(1, den_lcm)

    cur_m = len(cur_lp_b)
    leaf_counts = {"bound": 0, "farkas": 0, "modp": 0, "branch": 0}

    def _verify_node(node: dict, fixed_map: dict) -> tuple:
        if not isinstance(node, dict) or "kind" not in node:
            return False, "Malformed ILP proof-tree node"
        kind = node["kind"]
        if kind == "branch":
            bvar = int(node["var"])
            if bvar not in bin_set:
                return False, f"Branch on non-binary variable {bvar}"
            if bvar in fixed_map:
                return False, f"Redundant branch on already-fixed variable {bvar}"
            if "left_0" not in node or "right_1" not in node:
                return False, f"Incomplete branch node on var {bvar}"
            leaf_counts["branch"] += 1
            f0 = dict(fixed_map); f0[bvar] = 0
            ok0, msg0 = _verify_node(node["left_0"], f0)
            if not ok0:
                return False, msg0
            f1 = dict(fixed_map); f1[bvar] = 1
            return _verify_node(node["right_1"], f1)

        # Build exact node bounds from verified path fixings!
        node_lb = list(cur_lb)
        node_ub = list(cur_ub)
        for col, val in fixed_map.items():
            fv = Fraction(val)
            if node_lb[col] is None or fv > node_lb[col]:
                node_lb[col] = fv
            if node_ub[col] is None or fv < node_ub[col]:
                node_ub[col] = fv

        if kind == "leaf_bound":
            if status != "OPTIMAL":
                return False, "leaf_bound not allowed in INFEASIBLE ILP certificate"
            y_dual = [_str_to_q(v) for v in node["y_dual"]]
            d_lb, msg_d = _lp_dual_lower_bound_verify(cur_lp_A, cur_lp_b, node_lb, node_ub, cur_c, y_dual)
            if d_lb is None:
                return False, f"leaf_bound dual invalid: {msg_d}"
            bound_ok = (d_lb >= obj_target) or (obj_step is not None and d_lb > obj_target - obj_step)
            if not bound_ok:
                return False, f"leaf_bound dual lower bound {d_lb} does not prune target {obj_target}"
            leaf_counts["bound"] += 1
            return True, "OK"

        if kind == "leaf_farkas":
            yf = [_str_to_q(v) for v in node["y_farkas"]]
            if len(yf) != cur_m:
                return False, f"leaf_farkas ray length {len(yf)} != {cur_m}"
            if all(v == 0 for v in yf):
                if not any(node_lb[j] is not None and node_ub[j] is not None and node_lb[j] > node_ub[j] for j in range(cur_n)):
                    return False, "leaf_farkas zero ray without contradictory node bounds"
                leaf_counts["farkas"] += 1
                return True, "OK"
            aty = [Fraction(0)] * cur_n
            for i, yi in enumerate(yf):
                if yi != 0:
                    for j, aij in cur_lp_A[i].items():
                        aty[j] += aij * yi
            bnd = Fraction(0)
            for j in range(cur_n):
                zj = aty[j]
                if zj > 0:
                    if node_ub[j] is None:
                        return False, f"leaf_farkas ub=+inf at col {j}"
                    bnd += zj * node_ub[j]
                elif zj < 0:
                    if node_lb[j] is None:
                        return False, f"leaf_farkas lb=-inf at col {j}"
                    bnd += zj * node_lb[j]
            by = sum((cur_lp_b[i] * yf[i] for i in range(cur_m) if cur_lp_b[i] != 0 and yf[i] != 0), Fraction(0))
            if by <= bnd:
                return False, f"leaf_farkas gap not positive: {by} <= {bnd}"
            leaf_counts["farkas"] += 1
            return True, "OK"

        if kind == "leaf_modp":
            fixed_items = sorted(fixed_map.items())
            node_mp_A = list(base_mp_A)
            node_mp_b = list(base_mp_b)
            for col, val in fixed_items:
                row_f = [0] * n_tot
                row_f[col] = 1
                node_mp_A.append(row_f)
                node_mp_b.append(val % p)
            ok_r, msg_r = _check_modp_comb(node_mp_A, node_mp_b, node["y_refute"], [0] * n_tot, 1, p)
            if not ok_r:
                return False, f"leaf_modp refutation failed: {msg_r}"
            leaf_counts["modp"] += 1
            return True, "OK"

        if kind == "leaf_modp_residue":
            col_b = int(node["col"])
            res_b = int(node["residue"])
            if p < 3 or col_b not in bin_set or res_b < 2 or res_b >= p:
                return False, "leaf_modp_residue invalid parameters"
            fixed_items = sorted(fixed_map.items())
            node_mp_A = list(base_mp_A)
            node_mp_b = list(base_mp_b)
            for col, val in fixed_items:
                row_f = [0] * n_tot
                row_f[col] = 1
                node_mp_A.append(row_f)
                node_mp_b.append(val % p)
            tgt = [1 if j == col_b else 0 for j in range(n_tot)]
            ok_r, msg_r = _check_modp_comb(node_mp_A, node_mp_b, node["y_modp"], tgt, res_b, p)
            if not ok_r:
                return False, f"leaf_modp_residue check failed: {msg_r}"
            leaf_counts["modp"] += 1
            return True, "OK"

        return False, f"Unknown ILP proof-tree node kind: {kind}"

    ok_t, msg_t = _verify_node(w["tree"], {})
    if not ok_t:
        return False, msg_t

    total_leaves = leaf_counts["bound"] + leaf_counts["farkas"] + leaf_counts["modp"]
    if status == "OPTIMAL":
        return (
            True,
            f"VERIFIED EXACT BINARY ILP OPTIMAL (obj={_q_to_str(obj_target)}, cuts={len(cuts)}, "
            f"branches={leaf_counts['branch']}, leaves={total_leaves} "
            f"[bound={leaf_counts['bound']},farkas={leaf_counts['farkas']},modp={leaf_counts['modp']}], "
            f"sha256={expected_sha[:12]})",
        )
    return (
        True,
        f"VERIFIED EXACT BINARY ILP INFEASIBLE (cuts={len(cuts)}, branches={leaf_counts['branch']}, "
        f"leaves={total_leaves} [farkas={leaf_counts['farkas']},modp={leaf_counts['modp']}], "
        f"sha256={expected_sha[:12]})",
    )


def verify_certificate_file(path: str) -> tuple:
    with open(path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    return verify_certificate_dict(cert)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="facetex-verify", description="Zero-Trust Exact Rational Proof Verifier")
    ap.add_argument("certificate", help="Path to .fxcert.json proof certificate")
    ap.add_argument("--lean-out", default=None, help="Export pure-kernel Lean 4 proof module (.lean)")
    ap.add_argument("--lean-verify", action="store_true", help="Also compile, axiom-audit, and leanchecker-replay in Lean 4")
    args = ap.parse_args(argv)
    ok, msg = verify_certificate_file(args.certificate)
    print(f"[{'PASS' if ok else 'FAIL'}] {msg}")
    if ok and (args.lean_verify or args.lean_out):
        from .lean_bridge import export_fxcert_to_lean, verify_fxcert_in_lean
        if args.lean_verify:
            lres = verify_fxcert_in_lean(args.certificate, lean_out_path=args.lean_out, run_leanchecker=True)
            if args.lean_out:
                print(f"[LEAN] Exported {lres.theorem_name} -> {args.lean_out}")
            print(f"[{'PASS' if lres.ok else 'FAIL'}] [LEAN] {lres.message}")
            ok = ok and lres.ok
        elif args.lean_out:
            lp, lthm = export_fxcert_to_lean(args.certificate, args.lean_out, verify_first=False)
            print(f"[LEAN] Exported {lthm} -> {lp}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
