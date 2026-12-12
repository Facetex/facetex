#!/usr/bin/env python3
"""
verify_fxcert_sdp_standalone.py
===============================
Ultra-compact, ZERO-DEPENDENCY, ZERO-TRUST referee verifier for
`FacetEx-SDP-Cert-v1` and `FacetEx-SOS-Cert-v1` mathematical proof certificates.

Uses ONLY Python 3 standard library (`fractions.Fraction`, `hashlib`, `json`, `sys`).
Does NOT import FacetEx, NumPy, SciPy, GMP, or ANY solver code.
Performs ZERO floating-point operations and ZERO square roots.

Usage:
    python verify_fxcert_sdp_standalone.py proof1.fxcert.json [proof2.fxcert.json ...]
"""
from fractions import Fraction
import hashlib
import json
import sys


def Q(s):
    return Fraction(s)


def mat_Q(M):
    return [[Q(v) for v in row] for row in M]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))] if A else []


def mat_mul(A, B):
    m, k, n = len(A), len(A[0]) if A else 0, len(B[0]) if B else 0
    C = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a != 0:
                for j in range(n):
                    C[i][j] += a * B[t][j]
    return C


def sym_inner(A, B):
    n = len(A)
    s = Fraction(0)
    for i in range(n):
        s += A[i][i] * B[i][i]
        for j in range(i + 1, n):
            s += Fraction(2) * A[i][j] * B[i][j]
    return s


def check_ldl_psd(M, ldl, name):
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False, f"{name}: asymmetric"
    perm = [int(p) for p in ldl["perm"]]
    L = mat_Q(ldl["L"])
    D = [Q(v) for v in ldl["D"]]
    if sorted(perm) != list(range(n)):
        return False, f"{name}: bad perm"
    for i in range(n):
        if D[i] < 0 or L[i][i] != 1 or any(L[i][j] != 0 for j in range(i + 1, n)):
            return False, f"{name}: bad L or D[{i}]={D[i]}"
    for i in range(n):
        for j in range(i, n):
            rhs = sum((L[i][t] * D[t] * L[j][t] for t in range(n)), Fraction(0))
            if M[perm[i]][perm[j]] != rhs:
                return False, f"{name}: P^T M P != L D L^T at ({i},{j})"
    return True, "ok"


def ldl_kernel_mat(ldl):
    perm = [int(p) for p in ldl["perm"]]
    L = mat_Q(ldl["L"])
    D = [Q(v) for v in ldl["D"]]
    n = len(D)
    cols = []
    for t in range(n):
        if D[t] == 0:
            z = [Fraction(0)] * n
            z[t] = Fraction(1)
            for i in range(n - 1, -1, -1):
                z[i] -= sum((L[j][i] * z[j] for j in range(i + 1, n)), Fraction(0))
            v = [Fraction(0)] * n
            for i in range(n):
                v[perm[i]] = z[i]
            cols.append(v)
    return [[cols[c][r] for c in range(len(cols))] for r in range(n)] if cols else [[] for _ in range(n)]


def verify_sdp(cert):
    prob = cert["problem"]
    sha = hashlib.sha256(json.dumps({
        "m": prob["m"], "block_orders": prob["block_orders"],
        "A_blocks": prob["A_blocks"], "b": prob["b"], "C_blocks": prob["C_blocks"],
    }, separators=(",", ":"), sort_keys=True).encode("utf-8")).hexdigest()
    if cert.get("problem_sha256") != sha:
        return False, "SHA-256 mismatch"
    m = int(prob["m"])
    orders = [int(x) for x in prob["block_orders"]]
    k = len(orders)
    A = [[mat_Q(prob["A_blocks"][i][j]) for j in range(k)] for i in range(m)]
    b = [Q(v) for v in prob["b"]]
    C = [mat_Q(prob["C_blocks"][j]) for j in range(k)]
    st, w = cert["status"], cert["witness"]

    if st in ("EXACT_OPTIMAL", "CERTIFIED_DUAL_BOUND"):
        y = [Q(v) for v in w["y"]]
        for j in range(k):
            nj = orders[j]
            Sj = [[C[j][r][c] - sum((y[i] * A[i][j][r][c] for i in range(m)), Fraction(0)) for c in range(nj)] for r in range(nj)]
            ok, msg = check_ldl_psd(Sj, w["S_ldl"][j], f"S[{j}]")
            if not ok:
                return False, msg
        d_obj = sum((bi * yi for bi, yi in zip(b, y)), Fraction(0))
        if Q(w["dual_bound"]) != d_obj:
            return False, "dual_bound mismatch"
        if w.get("X_blocks") is not None:
            X = [mat_Q(w["X_blocks"][j]) for j in range(k)]
            for j in range(k):
                ok, msg = check_ldl_psd(X[j], w["X_ldl"][j], f"X[{j}]")
                if not ok:
                    return False, msg
            for i in range(m):
                if sum((sym_inner(A[i][j], X[j]) for j in range(k)), Fraction(0)) != b[i]:
                    return False, f"A(X)!=b at row {i}"
            p_obj = sum((sym_inner(C[j], X[j]) for j in range(k)), Fraction(0))
            if p_obj < d_obj or (st == "EXACT_OPTIMAL" and p_obj != d_obj):
                return False, f"gap invalid: p={p_obj}, d={d_obj}"
            return True, f"SDP {st}: [{float(d_obj):.12g}, {float(p_obj):.12g}] gap={float(p_obj-d_obj):.3e} sha256={sha[:12]}"
        return True, f"SDP CERTIFIED_DUAL_BOUND: p* >= {w['dual_bound']} ({float(d_obj):.12g}) sha256={sha[:12]}"

    if st in ("EXACT_FR_OPTIMALITY", "EXACT_FR_INFEASIBILITY"):
        n = orders[0]
        Am = [A[i][0] for i in range(m)]
        V = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
        r_dim = n
        for idx, step in enumerate(w["fr_steps"]):
            ys = [Q(v) for v in step["y"]]
            if sum((bi * yi for bi, yi in zip(b, ys)), Fraction(0)) != 0:
                return False, f"FR step {idx+1}: b^T y != 0"
            Ay = [[sum((ys[i] * Am[i][r][c] for i in range(m)), Fraction(0)) for c in range(n)] for r in range(n)]
            W = mat_mul(mat_mul(mat_T(V), Ay), V)
            ok, msg = check_ldl_psd(W, step["ldl"], f"FR{idx+1}")
            if not ok:
                return False, msg
            K = ldl_kernel_mat(step["ldl"])
            r_new = len(K[0]) if K else 0
            if r_new >= r_dim:
                return False, f"FR step {idx+1}: face did not shrink"
            V = mat_mul(V, K) if r_new > 0 else [[] for _ in range(n)]
            r_dim = r_new
        if st == "EXACT_FR_INFEASIBILITY":
            yf = [Q(v) for v in w["reduced_farkas_y"]]
            byf = sum((bi * yi for bi, yi in zip(b, yf)), Fraction(0))
            if byf >= 0:
                return False, "Farkas b^T y >= 0"
            if r_dim > 0:
                Ayf = [[sum((yf[i] * Am[i][r][c] for i in range(m)), Fraction(0)) for c in range(n)] for r in range(n)]
                ok, msg = check_ldl_psd(mat_mul(mat_mul(mat_T(V), Ayf), V), w["reduced_farkas_ldl"], "Farkas")
                if not ok:
                    return False, msg
            return True, f"SDP EXACT_FR_INFEASIBILITY: d_sing={len(w['fr_steps'])}, b^Ty={byf} < 0 sha256={sha[:12]}"
        Xr = mat_Q(w["reduced_X"])
        yr = [Q(v) for v in w["reduced_y"]]
        if r_dim > 0:
            ok, msg = check_ldl_psd(Xr, w["reduced_X_ldl"], "X_red")
            if not ok:
                return False, msg
            Xf = mat_mul(mat_mul(V, Xr), mat_T(V))
        else:
            Xf = [[Fraction(0)] * n for _ in range(n)]
        for i in range(m):
            if sym_inner(Am[i], Xf) != b[i]:
                return False, f"FR primal row {i} failed"
        Sf = [[C[0][r][c] - sum((yr[i] * Am[i][r][c] for i in range(m)), Fraction(0)) for c in range(n)] for r in range(n)]
        if r_dim > 0:
            ok, msg = check_ldl_psd(mat_mul(mat_mul(mat_T(V), Sf), V), w["reduced_S_ldl"], "S_red")
            if not ok:
                return False, msg
        p_val = sym_inner(C[0], Xf)
        d_val = sum((bi * yi for bi, yi in zip(b, yr)), Fraction(0))
        if p_val != d_val:
            return False, "FR gap nonzero"
        return True, f"SDP EXACT_FR_OPTIMALITY: d_sing={len(w['fr_steps'])}, p*={p_val} sha256={sha[:12]}"
    return False, f"Unknown SDP status {st}"


def verify_sos(cert):
    prob = cert["problem"]
    sha = hashlib.sha256(json.dumps({
        "var_names": prob["var_names"], "terms": prob["terms"],
    }, separators=(",", ":"), sort_keys=True).encode("utf-8")).hexdigest()
    if cert.get("problem_sha256") != sha:
        return False, "SHA-256 mismatch"
    d = len(prob["var_names"])
    target = {tuple(int(e) for e in m): Q(v) for m, v in prob["terms"] if Q(v) != 0}
    w = cert["witness"]
    gamma = Q(w["lower_bound"])
    acc = {tuple([0] * d): gamma} if gamma != 0 else {}
    for term in w["sos_terms"]:
        dk = Q(term["weight"])
        if dk <= 0:
            return False, f"non-positive SOS weight {dk}"
        qs = [(tuple(int(e) for e in m), Q(v)) for m, v in term["poly"]]
        for a, (ma, ca) in enumerate(qs):
            p = tuple(x + y for x, y in zip(ma, ma))
            acc[p] = acc.get(p, Fraction(0)) + dk * ca * ca
            for b_i in range(a + 1, len(qs)):
                mb, cb = qs[b_i]
                p = tuple(x + y for x, y in zip(ma, mb))
                acc[p] = acc.get(p, Fraction(0)) + Fraction(2) * dk * ca * cb
    acc = {k: v for k, v in acc.items() if v != 0}
    if acc != target:
        return False, "polynomial identity mismatch"
    return True, f"SOS CERTIFIED: p(x) >= {w['lower_bound']} ({float(gamma):.12g}), {len(w['sos_terms'])} rational squares sha256={sha[:12]}"


def main():
    if len(sys.argv) < 2:
        print("Usage: python verify_fxcert_sdp_standalone.py <cert.fxcert.json> [...]")
        sys.exit(2)
    all_ok = True
    for path in sys.argv[1:]:
        with open(path, "r", encoding="utf-8") as f:
            cert = json.load(f)
        fmt = cert.get("format")
        ok, msg = verify_sdp(cert) if fmt == "FacetEx-SDP-Cert-v1" else verify_sos(cert) if fmt == "FacetEx-SOS-Cert-v1" else (False, f"Unsupported format {fmt}")
        print(f"[{'PASS' if ok else 'FAIL'}] {path}: {msg}")
        all_ok = all_ok and ok
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
