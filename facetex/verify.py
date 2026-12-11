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
    Independently verify a `FacetEx-Cert-v1` proof certificate using ONLY exact Fraction math.
    Returns `(ok: bool, report: str)`.
    """
    if cert.get("format") != "FacetEx-Cert-v1":
        return False, f"Unknown certificate format: {cert.get('format')}"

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
