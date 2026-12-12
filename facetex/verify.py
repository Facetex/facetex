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


def verify_certificate_file(path: str) -> tuple:
    with open(path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    return verify_certificate_dict(cert)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="facetex-verify", description="Zero-Trust Exact Rational Proof Verifier")
    ap.add_argument("certificate", help="Path to .fxcert.json proof certificate")
    args = ap.parse_args(argv)
    ok, msg = verify_certificate_file(args.certificate)
    print(f"[{'PASS' if ok else 'FAIL'}] {msg}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
