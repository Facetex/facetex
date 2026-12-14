#!/usr/bin/env python3
"""
verify_fxcert_sdp_standalone.py
===============================
Ultra-compact, ZERO-DEPENDENCY, ZERO-TRUST referee verifier for
`FacetEx-SDP-Cert-v1`, `FacetEx-SOS-Cert-v1`, `FacetEx-IntervalSDP-Cert-v1`,
and `FacetEx-PolytopePSD-Cert-v1` mathematical proof certificates.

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
    D = [Q(v) for v in ldl["D"]]
    if sorted(perm) != list(range(n)) or len(D) != n:
        return False, f"{name}: bad perm/D"
    for i in range(n):
        if D[i] < 0:
            return False, f"{name}: negative D[{i}]={D[i]}"
    if "L_lower" in ldl:
        L_low = ldl["L_lower"]
        if len(L_low) != n * (n - 1) // 2:
            return False, f"{name}: bad L_lower length"
        L_tri = []
        off = 0
        for i in range(n):
            row = [Q(L_low[off + j]) for j in range(i)]
            row.append(Fraction(1))
            off += i
            L_tri.append(row)
    else:
        L = mat_Q(ldl["L"])
        L_tri = []
        for i in range(n):
            if L[i][i] != 1 or any(L[i][j] != 0 for j in range(i + 1, n)):
                return False, f"{name}: bad L at row {i}"
            L_tri.append(L[i][: i + 1])
    LD = [[L_tri[i][t] * D[t] for t in range(i + 1)] for i in range(n)]
    for i in range(n):
        LDi, Mpi = LD[i], M[perm[i]]
        for j in range(i, n):
            Lj = L_tri[j]
            rhs = Fraction(0)
            for t in range(i + 1):
                if LDi[t] != 0 and Lj[t] != 0:
                    rhs += LDi[t] * Lj[t]
            if Mpi[perm[j]] != rhs:
                return False, f"{name}: P^T M P != L D L^T at ({i},{j})"
    return True, "ok"


def unpack_upper(arr, n):
    if len(arr) != n * (n + 1) // 2:
        raise ValueError("bad upper-tri length")
    M = [[Fraction(0)] * n for _ in range(n)]
    idx = 0
    for i in range(n):
        for j in range(i, n):
            v = Q(arr[idx])
            M[i][j] = M[j][i] = v
            idx += 1
    return M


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


def verify_interval_sdp(cert):
    st = cert.get("status")
    if st not in ("CERTIFIED_INTERVAL_PD", "CERTIFIED_INTERVAL_PSD"):
        return False, f"bad status {st}"
    prob = cert["problem"]
    sha = hashlib.sha256(json.dumps({
        "n": int(prob["n"]), "M_lo_upper": prob["M_lo_upper"], "M_hi_upper": prob["M_hi_upper"],
    }, separators=(",", ":"), sort_keys=True).encode("utf-8")).hexdigest()
    if cert.get("problem_sha256") != sha:
        return False, "SHA-256 mismatch"
    n = int(prob["n"])
    w = cert["witness"]
    M_lo = unpack_upper(prob["M_lo_upper"], n)
    M_hi = unpack_upper(prob["M_hi_upper"], n)
    M_snap = unpack_upper(w["M_snap_upper"], n)
    for i in range(n):
        if M_lo[i][i] > M_hi[i][i] or M_snap[i][i] > M_lo[i][i]:
            return False, f"unsafe diag interval at {i}"
        for j in range(i + 1, n):
            if M_lo[i][j] > M_hi[i][j]:
                return False, f"invalid interval at ({i},{j})"
    H = [row[:] for row in M_snap]
    pm = w.get("pad_mode")
    if pm == "d_scaled_gershgorin":
        d_vec = [Q(v) for v in w["scaling_d"]]
        r_vec = [Q(v) for v in w["diag_pad"]]
        if len(d_vec) != n or len(r_vec) != n or any(x <= 0 for x in d_vec) or any(x < 0 for x in r_vec):
            return False, "bad scaling_d / diag_pad"
        acc = [Fraction(0)] * n
        for i in range(n):
            for j in range(i + 1, n):
                eij = max(M_hi[i][j] - M_snap[i][j], M_snap[i][j] - M_lo[i][j])
                if eij > 0:
                    acc[i] += eij * d_vec[j]
                    acc[j] += eij * d_vec[i]
        for i in range(n):
            if r_vec[i] * d_vec[i] < acc[i]:
                return False, f"D-scaled pad insufficient at row {i}"
            H[i][i] -= r_vec[i]
    elif pm == "frobenius":
        delta = Q(w["frobenius_delta"])
        if delta < 0:
            return False, "negative frobenius_delta"
        err_sq = Fraction(0)
        for i in range(n):
            for j in range(i + 1, n):
                eij = max(M_hi[i][j] - M_snap[i][j], M_snap[i][j] - M_lo[i][j])
                if eij > 0:
                    err_sq += Fraction(2) * eij * eij
        if delta * delta < err_sq:
            return False, "frobenius delta^2 < 2*sum e_ij^2"
        for i in range(n):
            H[i][i] -= delta
    else:
        return False, f"unknown pad_mode {pm}"
    ok, msg = check_ldl_psd(H, w["H_ldl"], "IntervalSDP H")
    if not ok:
        return False, msg
    rank = sum(1 for v in w["H_ldl"]["D"] if Q(v) > 0)
    if st == "CERTIFIED_INTERVAL_PD" and rank != n:
        return False, f"PD requires rank {n}, got {rank}"
    return True, f"INTERVAL_SDP {st}: n={n}, rank={rank}, pad={pm} sha256={sha[:12]}"


def verify_polytope_psd(cert):
    if cert.get("status") != "CERTIFIED_POLYTOPE_PSD_DISJOINT":
        return False, f"bad status {cert.get('status')}"
    prob = cert["problem"]
    sha = hashlib.sha256(json.dumps({
        "d": int(prob["d"]), "n_vertices": int(prob["n_vertices"]),
        "S_lo_verts_upper": prob["S_lo_verts_upper"], "S_hi_verts_upper": prob["S_hi_verts_upper"],
    }, separators=(",", ":"), sort_keys=True).encode("utf-8")).hexdigest()
    if cert.get("problem_sha256") != sha:
        return False, "SHA-256 mismatch"
    d, V = int(prob["d"]), int(prob["n_vertices"])
    U = d * (d + 1) // 2
    w = cert["witness"]
    wtype = w.get("witness_type")
    if wtype == "rank1":
        wv = [Q(x) for x in w["w"]]
        if len(wv) != d:
            return False, "bad w length"
        W_up = [wv[i] * wv[j] for i in range(d) for j in range(i, d)]
    elif wtype == "psd_matrix":
        W_mat = unpack_upper(w["W_upper"], d)
        ok, msg = check_ldl_psd(W_mat, w["W_ldl"], "separating W")
        if not ok:
            return False, msg
        W_up = [W_mat[i][j] for i in range(d) for j in range(i, d)]
    else:
        return False, f"unknown witness_type {wtype}"
    claimed_ubs = [Q(x) for x in w["vertex_upper_bounds"]]
    claimed_max = Q(w["max_upper_bound"])
    max_q = None
    for k in range(V):
        lo_k, hi_k = prob["S_lo_verts_upper"][k], prob["S_hi_verts_upper"][k]
        if len(lo_k) != U or len(hi_k) != U:
            return False, f"bad vertex {k} length"
        acc, u = Fraction(0), 0
        for i in range(d):
            for j in range(i, d):
                lo_v, hi_v = Q(lo_k[u]), Q(hi_k[u])
                if lo_v > hi_v:
                    return False, f"vertex {k} lo > hi"
                wij = W_up[u]
                if wij != 0:
                    t = wij * (hi_v if wij > 0 else lo_v)
                    acc += t if i == j else Fraction(2) * t
                u += 1
        if acc != claimed_ubs[k] or acc >= 0:
            return False, f"vertex {k} bound invalid: {acc}"
        if max_q is None or acc > max_q:
            max_q = acc
    if max_q != claimed_max or max_q >= 0:
        return False, "max_upper_bound invalid"
    return True, f"POLYTOPE_PSD_DISJOINT: d={d}, verts={V}, type={wtype}, max_ub={float(max_q):.3e} sha256={sha[:12]}"


def main():
    if len(sys.argv) < 2:
        print("Usage: python verify_fxcert_sdp_standalone.py <cert.fxcert.json> [...]")
        sys.exit(2)
    all_ok = True
    for path in sys.argv[1:]:
        with open(path, "r", encoding="utf-8") as f:
            cert = json.load(f)
        fmt = cert.get("format")
        if fmt == "FacetEx-SDP-Cert-v1":
            ok, msg = verify_sdp(cert)
        elif fmt == "FacetEx-SOS-Cert-v1":
            ok, msg = verify_sos(cert)
        elif fmt == "FacetEx-IntervalSDP-Cert-v1":
            ok, msg = verify_interval_sdp(cert)
        elif fmt == "FacetEx-PolytopePSD-Cert-v1":
            ok, msg = verify_polytope_psd(cert)
        else:
            ok, msg = False, f"Unsupported format {fmt}"
        print(f"[{'PASS' if ok else 'FAIL'}] {path}: {msg}")
        all_ok = all_ok and ok
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
