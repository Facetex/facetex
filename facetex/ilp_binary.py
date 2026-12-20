"""
FacetEx v4.5 — General Exact 0-1 Binary / Mixed-Binary ILP Branch-and-Cut Optimizer
=================================================================================
Unifies FacetEx's three discrete & exact rational engines into a zero-float,
zero-external-dependency Branch-and-Cut 0-1 MIP solver:
  1. Exact Rational Bounded LP (`src/fx_bounded.c` / `solve_lp_bounded`) for
     exact dual lower bounds & Farkas infeasibility rays at every node.
  2. Native C11 Finite-Field (`F_p`) Parity-Lock & Refutation Engine (`src/fx_modp.c`
     / `solve_modp_linear`) for instant parity-conflict pruning, unit fixings,
     and binary 2-variable parity locks (`x_j = x_k`, `x_j + x_k = 1`).
  3. Exact Rational Chvatal-Gomory (CG) Fractional Cuts certified by explicit
     bounded-LP dual multipliers `u_dual` (proving `a_cut^T x < beta_cut + 1`
     so `a_cut^T x <= beta_cut` holds over Z with zero rounding trust).

Exports a completely self-contained, tamper-evident SHA-256 tree proof certificate
(`FacetEx-ILP-Cert-v1`) verified independently in pure-Python `fractions.Fraction`
and `% p` arithmetic (and in Lean 4's kernel via `FacetExLean.BinaryILP`!).
"""

from dataclasses import dataclass, field
from fractions import Fraction
import heapq
from math import gcd, lcm
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .hybrid_modp import solve_modp_linear
from .verify import (
    build_ilp_certificate_dict,
    export_certificate,
    verify_ilp_certificate_dict,
)


def _to_frac(v: Any) -> Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, int):
        return Fraction(v)
    if isinstance(v, str):
        return Fraction(v.strip())
    return Fraction(str(v))


def _floor_q(q: Fraction) -> int:
    return q.numerator // q.denominator


def _ceil_q(q: Fraction) -> int:
    return (q.numerator // q.denominator) + (0 if q.denominator == 1 else 1)


@dataclass
class BinaryIlpResult:
    certified_exact: bool
    status: str  # "OPTIMAL", "INFEASIBLE", "NODE_LIMIT"
    x: Optional[List[Fraction]] = None
    objective: Optional[Fraction] = None
    nodes_explored: int = 0
    cuts_added: int = 0
    modp_prunes: int = 0
    farkas_prunes: int = 0
    bound_prunes: int = 0
    elapsed_ms: float = 0.0
    certificate: Optional[dict] = None
    cert_path: Optional[str] = None
    verify_message: str = ""


def _dual_lower_bound(
    m: int,
    n: int,
    rows: Sequence[int],
    cols: Sequence[int],
    vals: Sequence[Fraction],
    b: Sequence[Fraction],
    c: Sequence[Fraction],
    lb: Sequence[Optional[Fraction]],
    ub: Sequence[Optional[Fraction]],
    y: Sequence[Fraction],
) -> Optional[Fraction]:
    aty = [Fraction(0)] * n
    for r, col, v in zip(rows, cols, vals):
        yr = y[r]
        if yr != 0:
            aty[col] += v * yr
    dobj = sum((b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0), Fraction(0))
    for j in range(n):
        sj = c[j] - aty[j]
        if sj > 0:
            if lb[j] is None:
                return None
            dobj += sj * lb[j]
        elif sj < 0:
            if ub[j] is None:
                return None
            dobj += sj * ub[j]
    return dobj


def _extract_exact_cg_cuts(
    m: int,
    n: int,
    rows: Sequence[int],
    cols: Sequence[int],
    vals: Sequence[Fraction],
    b: Sequence[Fraction],
    lb: Sequence[Optional[Fraction]],
    ub: Sequence[Optional[Fraction]],
    int_set: set,
    x_frac: Sequence[Fraction],
    max_cuts: int = 4,
) -> List[Tuple[List[int], int, List[Fraction]]]:
    """
    Derive exact rational Chvatal-Gomory cuts `a_cut^T x <= beta_cut` certified by
    exact LP dual multipliers `u_dual` (proving `max a_cut^T x <= dual_ub < beta_cut + 1`!).

    Uses exact Fraction RREF on the active simplex basis columns (non-fixed fractional
    variables first) to read off exact simplex tableau rows `u^T A x = u^T b`, then
    rounds down `a_j = floor(row_j)` for integer variables (zeroing continuous slacks
    with row_j >= 0 so `a_cut^T x <= row^T x = rhs`) and checks strict violation at `x_frac`!
    """
    if m == 0:
        return []
    # Build dense exact rational matrix A_orig (m x n), keep clean copy before RREF!
    A_orig = [[Fraction(0)] * n for _ in range(m)]
    for r, c, v in zip(rows, cols, vals):
        A_orig[r][c] += v
    A_d = [list(row) for row in A_orig]
    U = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    rhs = list(b)

    # Order pivot columns: fractional integer variables FIRST, then remaining basic/interior vars
    frac_cols = [j for j in range(n) if j in int_set and x_frac[j].denominator != 1]
    other_cols = [j for j in range(n) if j not in frac_cols]
    # Prefer interior variables (strictly between lb and ub) as pivots before bound-tight vars
    interior = [j for j in other_cols if (lb[j] is None or x_frac[j] > lb[j]) and (ub[j] is None or x_frac[j] < ub[j])]
    at_bnd = [j for j in other_cols if j not in interior]
    col_order = frac_cols + interior + at_bnd

    rank = 0
    piv_cols = []
    for col in col_order:
        if rank >= m:
            break
        piv = next((r for r in range(rank, m) if A_d[r][col] != 0), -1)
        if piv < 0:
            continue
        if piv != rank:
            A_d[rank], A_d[piv] = A_d[piv], A_d[rank]
            U[rank], U[piv] = U[piv], U[rank]
            rhs[rank], rhs[piv] = rhs[piv], rhs[rank]
        pv = A_d[rank][col]
        if pv != 1:
            A_d[rank] = [v / pv for v in A_d[rank]]
            U[rank] = [v / pv for v in U[rank]]
            rhs[rank] = rhs[rank] / pv
        for r in range(m):
            if r != rank and A_d[r][col] != 0:
                fac = A_d[r][col]
                A_d[r] = [A_d[r][j] - fac * A_d[rank][j] for j in range(n)]
                U[r] = [U[r][j] - fac * U[rank][j] for j in range(m)]
                rhs[r] = rhs[r] - fac * rhs[rank]
        piv_cols.append(col)
        rank += 1

    cuts: List[Tuple[List[int], int, List[Fraction]]] = []
    seen = set()

    # Build candidate multiplier vectors `u_cand` (each length m):
    # (1) RREF tableau rows `+- U[r]`, AND their fractional-part projections `u_i - floor(u_i)`
    #     on inequality rows (slack columns have lb=0, ub=+inf, so frac(u_i) >= 0 ALWAYS eliminates
    #     negative slack coefficients — e.g. immediately deriving odd-cycle cuts u=(1/2,...,1/2)!).
    # (2) Single-row positive divisor multipliers `u = e_i / d` for tight rows (knapsack cover cuts!).
    # Identify inequality rows: rows containing a continuous variable with ub=None and coeff +1
    row_has_slack = [False] * m
    for r_i, c_j, v_ij in zip(rows, cols, vals):
        if c_j not in int_set and ub[c_j] is None and v_ij > 0:
            row_has_slack[r_i] = True

    cand_u: List[List[Fraction]] = []
    for r in range(rank):
        for sgn in (1, -1):
            u_raw = [sgn * v for v in U[r]]
            cand_u.append(u_raw)
            # Fractional-part projection on slack rows so every slack coeff >= 0!
            u_frac = [
                (v - Fraction(_floor_q(v))) if row_has_slack[i] else v
                for i, v in enumerate(u_raw)
            ]
            if u_frac != u_raw and any(v != 0 for v in u_frac):
                cand_u.append(u_frac)

    # Single-row divisor candidates for tight knapsack / packing rows
    for i in range(m):
        if not row_has_slack[i]:
            continue
        # Collect distinct positive integer coefficients on active binary variables in row i
        pos_coeffs = sorted({
            A_orig[i][j]
            for j in int_set
            if A_orig[i][j] > 0 and x_frac[j] > 0
        })
        for d_val in pos_coeffs:
            u_div = [Fraction(0)] * m
            u_div[i] = Fraction(1) / d_val
            cand_u.append(u_div)

    for u_r in cand_u:
        if len(cuts) >= max_cuts:
            break
        # Compute exact row_r = u_r^T A_orig (length n)
        row_r = [Fraction(0)] * n
        for i, ui in enumerate(u_r):
            if ui != 0:
                Ai = A_orig[i]
                for j in range(n):
                    if Ai[j] != 0:
                        row_r[j] += ui * Ai[j]

        # Try two integer-rounding strategies:
        #   mode 0: standard floor (when lb>=0) / ceil (when ub<=0)
        #   mode 1: bound-aware MIR-style rounding (ceil when x_frac[j] > 1/2 and ub finite, else floor!)
        for mode in (0, 1):
            a_cut = [0] * n
            valid_cut = True
            for j in range(n):
                rj = row_r[j]
                if j in int_set:
                    if mode == 1 and ub[j] is not None and x_frac[j] > Fraction(1, 2):
                        a_cut[j] = _ceil_q(rj)
                    elif lb[j] is not None and lb[j] >= 0:
                        a_cut[j] = _floor_q(rj)
                    elif ub[j] is not None and ub[j] <= 0:
                        a_cut[j] = _ceil_q(rj)
                    else:
                        if rj.denominator != 1:
                            valid_cut = False
                            break
                        a_cut[j] = int(rj.numerator)
                else:
                    a_cut[j] = 0
            if not valid_cut or not any(a_cut):
                continue

            neg_a_q = [Fraction(-v) for v in a_cut]
            neg_u = [-v for v in u_r]
            d_lo = _dual_lower_bound(m, n, rows, cols, vals, b, neg_a_q, lb, ub, neg_u)
            if d_lo is None:
                continue
            ub_val = -d_lo
            beta_cut = _floor_q(ub_val)
            lhs_at_x = sum(Fraction(a_cut[j]) * x_frac[j] for j in range(n) if a_cut[j] != 0)
            if lhs_at_x > Fraction(beta_cut):
                g_all = 0
                for v in a_cut:
                    if v != 0:
                        g_all = gcd(g_all, abs(v))
                if g_all > 1:
                    a_cut = [v // g_all for v in a_cut]
                    neg_u = [v / g_all for v in neg_u]
                    ub_val = ub_val / g_all
                    beta_cut = _floor_q(ub_val)
                key = (tuple(a_cut), beta_cut)
                if key not in seen:
                    seen.add(key)
                    cuts.append((a_cut, beta_cut, neg_u))
                    break
    return cuts


def solve_ilp_binary(
    c: Sequence[Any],
    A_ub: Optional[Sequence[Sequence[Any]]] = None,
    b_ub: Optional[Sequence[Any]] = None,
    A_eq: Optional[Sequence[Sequence[Any]]] = None,
    b_eq: Optional[Sequence[Any]] = None,
    bounds: Optional[Sequence[Tuple[Any, Any]]] = None,
    binary_vars: Optional[Sequence[int]] = None,
    modp_rows: Optional[Sequence[int]] = None,
    modp_cols: Optional[Sequence[int]] = None,
    modp_vals: Optional[Sequence[int]] = None,
    modp_b: Optional[Sequence[int]] = None,
    modulus: int = 2,
    use_cg_cuts: bool = True,
    max_cg_rounds: int = 3,
    max_nodes: int = 5000,
    model_name: str = "unnamed_binary_ilp",
    cert_path: Optional[str] = None,
) -> BinaryIlpResult:
    """
    General Exact 0-1 Binary / Mixed-Binary ILP Branch-and-Cut Optimizer!

    Minimizes `c^T x` over:
      A_ub x <= b_ub,  A_eq x == b_eq,  lb <= x <= ub,
      x_j in {0, 1} for j in binary_vars (defaults to all original variables!),
      and optional modular linear congruences A_modp x == b_modp (mod p).

    Every bound, cut, parity deduction, and pruned leaf is certified in exact Q and F_p
    with ZERO floating-point reliance and exported as a SHA-256 `FacetEx-ILP-Cert-v1`
    proof tree verified independently by `facetex-verify`.
    """
    from . import solve_lp_bounded

    t0 = time.perf_counter()
    c_orig = [_to_frac(v) for v in c]
    n_orig = len(c_orig)
    p = int(modulus)

    if binary_vars is None:
        bin_vars = list(range(n_orig))
    else:
        bin_vars = sorted(set(int(j) for j in binary_vars))
    bin_set = set(bin_vars)

    if bounds is None:
        lb_orig = [Fraction(0) if j in bin_set else None for j in range(n_orig)]
        ub_orig = [Fraction(1) if j in bin_set else None for j in range(n_orig)]
    else:
        lb_orig = [None if b[0] is None else _to_frac(b[0]) for b in bounds]
        ub_orig = [None if b[1] is None else _to_frac(b[1]) for b in bounds]
        for j in bin_set:
            if lb_orig[j] is None or lb_orig[j] < Fraction(0):
                lb_orig[j] = Fraction(0)
            if ub_orig[j] is None or ub_orig[j] > Fraction(1):
                ub_orig[j] = Fraction(1)

    # Canonicalize to exact bounded equality form A x = b, lb <= x <= ub (adding slack s >= 0 for A_ub)
    n_ub = len(b_ub) if b_ub is not None else 0
    n_eq = len(b_eq) if b_eq is not None else 0
    n_tot = n_orig + n_ub
    m_init = n_ub + n_eq

    init_rows: List[int] = []
    init_cols: List[int] = []
    init_vals: List[Fraction] = []
    init_b: List[Fraction] = []

    r_idx = 0
    if A_ub is not None and b_ub is not None:
        for i in range(n_ub):
            for j in range(n_orig):
                fv = _to_frac(A_ub[i][j])
                if fv != 0:
                    init_rows.append(r_idx); init_cols.append(j); init_vals.append(fv)
            init_rows.append(r_idx); init_cols.append(n_orig + i); init_vals.append(Fraction(1))
            init_b.append(_to_frac(b_ub[i]))
            r_idx += 1
    if A_eq is not None and b_eq is not None:
        for i in range(n_eq):
            for j in range(n_orig):
                fv = _to_frac(A_eq[i][j])
                if fv != 0:
                    init_rows.append(r_idx); init_cols.append(j); init_vals.append(fv)
            init_b.append(_to_frac(b_eq[i]))
            r_idx += 1

    c_tot = list(c_orig) + [Fraction(0)] * n_ub
    lb_tot = list(lb_orig) + [Fraction(0)] * n_ub
    ub_tot = list(ub_orig) + [None] * n_ub

    # Objective integrality step: if every nonzero c_j is on binary_vars, c^T x lies in (1/L_c) Z!
    obj_all_int = all((j in bin_set) for j in range(n_tot) if c_tot[j] != 0)
    obj_den_lcm = 1
    if obj_all_int:
        for j in range(n_tot):
            if c_tot[j] != 0:
                obj_den_lcm = lcm(obj_den_lcm, c_tot[j].denominator)
    obj_step = Fraction(1, obj_den_lcm) if obj_all_int else None

    # Initial mod-p congruences (only over original binary/integer variables!)
    init_mp_rows = [int(r) for r in (modp_rows or [])]
    init_mp_cols = [int(col) for col in (modp_cols or [])]
    init_mp_vals = [int(v) % p for v in (modp_vals or [])]
    init_mp_b = [int(v) % p for v in (modp_b or [])]
    m_mp_init = len(init_mp_b)

    # Also record initial integer-only LP equalities (rows whose support lies strictly in bin_set)
    # so they automatically transfer into the C11 mod-p engine at every node!
    base_mp_A: List[List[int]] = [[0] * n_tot for _ in range(m_mp_init)]
    for r, col, v in zip(init_mp_rows, init_mp_cols, init_mp_vals):
        base_mp_A[r][col] = (base_mp_A[r][col] + v) % p
    base_mp_b: List[int] = list(init_mp_b)

    lp_int_modp_sources: List[Tuple[int, int, List[int], int]] = []  # (lp_row_idx, scale, c_int%p, b_int%p)
    dense_init = [[Fraction(0)] * n_tot for _ in range(m_init)]
    for r, col, v in zip(init_rows, init_cols, init_vals):
        dense_init[r][col] += v
    for i in range(m_init):
        if all((dense_init[i][j] == 0 or j in bin_set) for j in range(n_tot)):
            sc = init_b[i].denominator
            for j in range(n_tot):
                if dense_init[i][j] != 0:
                    sc = lcm(sc, dense_init[i][j].denominator)
            c_i = [int(dense_init[i][j] * sc) % p for j in range(n_tot)]
            b_i = int(init_b[i] * sc) % p
            if any(c_i) or b_i != 0:
                lp_int_modp_sources.append((i, sc, c_i, b_i))
                base_mp_A.append(c_i)
                base_mp_b.append(b_i)

    # Working LP (augmented with certified root CG cuts & slacks)
    cur_rows = list(init_rows)
    cur_cols = list(init_cols)
    cur_vals = list(init_vals)
    cur_b = list(init_b)
    cur_c = list(c_tot)
    cur_lb = list(lb_tot)
    cur_ub = list(ub_tot)
    cur_m = m_init
    cur_n = n_tot

    root_cuts: List[dict] = []

    def _solve_node_lp(node_lb, node_ub):
        # Fast trivial bound-contradiction check
        for j in range(cur_n):
            if node_lb[j] is not None and node_ub[j] is not None and node_lb[j] > node_ub[j]:
                return ("BAD_BOUNDS", None, None, None)
        if cur_m == 0:
            # Box-only LP: exact analytic solution!
            x_box = []
            for j in range(cur_n):
                if cur_c[j] > 0:
                    if node_lb[j] is None:
                        return ("UNBOUNDED", None, None, None)
                    x_box.append(node_lb[j])
                elif cur_c[j] < 0:
                    if node_ub[j] is None:
                        return ("UNBOUNDED", None, None, None)
                    x_box.append(node_ub[j])
                else:
                    x_box.append(node_lb[j] if node_lb[j] is not None else (node_ub[j] if node_ub[j] is not None else Fraction(0)))
            obj_box = sum((cur_c[j] * x_box[j] for j in range(cur_n) if cur_c[j] != 0), Fraction(0))
            return ("OPTIMAL", x_box, [], obj_box)
        res = solve_lp_bounded(cur_m, cur_n, cur_rows, cur_cols, cur_vals, cur_b, cur_c, node_lb, node_ub)
        if not res.certified_exact:
            return ("FAIL", None, None, None)
        if res.status_name == "INFEASIBLE":
            return ("INFEASIBLE", None, list(res.y), None)
        if res.status_name == "OPTIMAL":
            return ("OPTIMAL", list(res.x), list(res.y), res.objective)
        return (res.status_name, None, None, None)

    def _check_node_modp(fixed_map: Dict[int, int]):
        """Run native C11 `solve_modp_linear` on base_mp + node branch fixings x_j == v."""
        if not base_mp_A:
            return True, None, [], []
        m_tot_mp = len(base_mp_A) + len(fixed_map)
        rr, cc, vv, bb = [], [], [], list(base_mp_b)
        for i, row in enumerate(base_mp_A):
            for j, val in enumerate(row):
                if val != 0:
                    rr.append(i); cc.append(j); vv.append(val)
        fixed_items = sorted(fixed_map.items())
        for k_idx, (col, val) in enumerate(fixed_items):
            r_i = len(base_mp_A) + k_idx
            rr.append(r_i); cc.append(col); vv.append(1)
            bb.append(val % p)
        mp_res = solve_modp_linear(m_tot_mp, n_tot, p, rr, cc, vv, bb, need_deduction_certs=True)
        if not mp_res.feasible:
            return False, (mp_res.cert_y, fixed_items), [], []
        units = [(c, v, cy) for (c, v, cy) in mp_res.unit_deductions if c in bin_set]
        pairs = [(c1, c2, r, cy) for (c1, c2, r, cy) in mp_res.pair_deductions if c1 in bin_set and c2 in bin_set]
        return True, None, units, pairs

    def _is_modp_feasible_x(x_vec: Sequence[Fraction]) -> bool:
        for i, row in enumerate(base_mp_A):
            acc = sum(row[j] * int(x_vec[j].numerator) for j in range(n_tot) if row[j] != 0) % p
            if acc != base_mp_b[i]:
                return False
        return True

    # Phase 0: Root Exact Chvatal-Gomory Cuts!
    if use_cg_cuts and cur_m > 0:
        for _cg_rd in range(max_cg_rounds):
            st, x_r, _y_r, _obj_r = _solve_node_lp(cur_lb, cur_ub)
            if st != "OPTIMAL":
                break
            if all(x_r[j].denominator == 1 for j in bin_vars):
                break
            new_cuts = _extract_exact_cg_cuts(
                cur_m, cur_n, cur_rows, cur_cols, cur_vals, cur_b, cur_lb, cur_ub, bin_set, x_r, max_cuts=4
            )
            if not new_cuts:
                break
            for a_cut, beta_cut, u_dual in new_cuts:
                # Pad u_dual with zeros for any earlier cuts added in the same round!
                u_dual_padded = list(u_dual) + [Fraction(0)] * (cur_m - len(u_dual))
                cut_row_idx = cur_m
                slack_col = cur_n
                for j, av in enumerate(a_cut):
                    if av != 0:
                        cur_rows.append(cut_row_idx); cur_cols.append(j); cur_vals.append(Fraction(av))
                cur_rows.append(cut_row_idx); cur_cols.append(slack_col); cur_vals.append(Fraction(1))
                cur_b.append(Fraction(beta_cut))
                cur_c.append(Fraction(0))
                cur_lb.append(Fraction(0))
                cur_ub.append(None)
                root_cuts.append({
                    "a_cut": list(a_cut[:n_tot]),
                    "beta_cut": int(beta_cut),
                    "u_dual": u_dual_padded,
                })
                cur_m += 1
                cur_n += 1

    # Phase 1: Best-Bound Exact Branch-and-Bound with C11 Mod-p Pruning!
    # We keep an explicit node table so we can emit the COMPLETE exact proof tree at the end!
    best_obj: Optional[Fraction] = None
    best_x: Optional[List[Fraction]] = None
    nodes_explored = 0
    modp_prunes = 0
    farkas_prunes = 0
    bound_prunes = 0

    # Each node record in `tree_nodes[nid]` will be filled in as either branch or leaf!
    tree_nodes: Dict[int, dict] = {}
    # Priority queue items: (float_lb_priority, nid, fixed_map)
    root_fixed: Dict[int, int] = {}
    pq = [(float("-inf"), 0, root_fixed)]
    next_nid = 1
    hit_limit = False

    def _can_bound_prune(d_lb: Fraction, inc_obj: Fraction) -> bool:
        if d_lb >= inc_obj:
            return True
        if obj_step is not None and d_lb > inc_obj - obj_step:
            return True
        return False

    while pq:
        if nodes_explored >= max_nodes:
            hit_limit = True
            break
        _prio, nid, fixed_map = heapq.heappop(pq)
        nodes_explored += 1

        # 1. C11 Mod-p check FIRST (0.05 ms, prunes entire parity-dead subtrees without solving an LP!)
        mp_ok, mp_refute, mp_units, _mp_pairs = _check_node_modp(fixed_map)
        if not mp_ok:
            cert_y, fixed_items = mp_refute
            tree_nodes[nid] = {
                "kind": "leaf_modp",
                "fixed": [[col, val] for col, val in fixed_items],
                "y_refute": list(cert_y),
            }
            modp_prunes += 1
            continue

        # Check binary residue contradiction (for p >= 3, unit x_j == v >= 2 is impossible on binary var!)
        bad_res = next(((c, v, cy) for (c, v, cy) in mp_units if v >= 2), None)
        if bad_res is not None:
            col_b, val_b, cy_b = bad_res
            fixed_items = sorted(fixed_map.items())
            tree_nodes[nid] = {
                "kind": "leaf_modp_residue",
                "fixed": [[col, val] for col, val in fixed_items],
                "col": int(col_b),
                "residue": int(val_b),
                "y_modp": list(cy_b),
            }
            modp_prunes += 1
            continue

        # Fast parity unit propagation: if C11 mod-p already forces an unfixed binary variable
        # x_col == val (0 or 1), branch on it immediately (impossible child dies in 0.05ms via leaf_modp,
        # avoiding a redundant LP solve on the looser parent box!).
        forced_unit = next(((c, v) for (c, v, _cy) in mp_units if c not in fixed_map and v in (0, 1)), None)
        if forced_unit is not None:
            bvar_u = forced_unit[0]
            l_id = next_nid
            r_id = next_nid + 1
            next_nid += 2
            tree_nodes[nid] = {"kind": "branch", "var": int(bvar_u), "left_id": l_id, "right_id": r_id}
            f_left = dict(fixed_map); f_left[bvar_u] = 0
            f_right = dict(fixed_map); f_right[bvar_u] = 1
            heapq.heappush(pq, (_prio, l_id, f_left))
            heapq.heappush(pq, (_prio, r_id, f_right))
            continue

        # Build exact node bounds (incorporating branch fixings)
        node_lb = list(cur_lb)
        node_ub = list(cur_ub)
        for col, val in fixed_map.items():
            node_lb[col] = Fraction(val)
            node_ub[col] = Fraction(val)

        # 2. Exact Rational Bounded LP relaxation!
        st, x_sol, y_sol, obj_sol = _solve_node_lp(node_lb, node_ub)
        if st == "BAD_BOUNDS":
            tree_nodes[nid] = {"kind": "leaf_farkas", "y_farkas": [Fraction(0)] * cur_m}
            farkas_prunes += 1
            continue
        if st == "INFEASIBLE":
            tree_nodes[nid] = {"kind": "leaf_farkas", "y_farkas": list(y_sol)}
            farkas_prunes += 1
            continue
        if st != "OPTIMAL":
            hit_limit = True
            break

        # Exact dual lower bound
        d_lb = _dual_lower_bound(cur_m, cur_n, cur_rows, cur_cols, cur_vals, cur_b, cur_c, node_lb, node_ub, y_sol)
        if d_lb is None:
            hit_limit = True
            break

        # 3. Exact Dual-Bound Prune against incumbent!
        if best_obj is not None and _can_bound_prune(d_lb, best_obj):
            tree_nodes[nid] = {"kind": "leaf_bound", "y_dual": list(y_sol)}
            bound_prunes += 1
            continue

        # 4. Check integrality of binary variables!
        frac_vars = [j for j in bin_vars if x_sol[j].denominator != 1]
        if not frac_vars:
            # Check Mod-p feasibility of this integer solution!
            if _is_modp_feasible_x(x_sol):
                if best_obj is None or obj_sol < best_obj:
                    best_obj = obj_sol
                    best_x = list(x_sol[:n_orig])
                tree_nodes[nid] = {"kind": "leaf_bound", "y_dual": list(y_sol)}
                bound_prunes += 1
                continue
            else:
                # Integer point violates a Mod-p congruence! Branch on an unfixed binary variable
                # appearing in a violated congruence (since fixed_map + x_sol are integral, fixing unfixed
                # vars will drive C11 Mod-p directly to a refutation or feasible point!)
                unfixed = [j for j in bin_vars if j not in fixed_map]
                if not unfixed:
                    # All binary vars fixed -> C11 mod-p MUST refute! (Should have been caught above)
                    hit_limit = True
                    break
                # Prefer an unfixed binary variable appearing in a violated mod-p congruence
                viol_vars = []
                for i_mp, row_mp in enumerate(base_mp_A):
                    acc_mp = sum(row_mp[j] * int(x_sol[j].numerator) for j in range(n_tot) if row_mp[j] != 0) % p
                    if acc_mp != base_mp_b[i_mp]:
                        for j in range(n_tot):
                            if row_mp[j] != 0 and j in bin_set and j not in fixed_map:
                                viol_vars.append(j)
                        if viol_vars:
                            break
                bvar = viol_vars[0] if viol_vars else unfixed[0]
        else:
            # Pick most fractional variable (closest to 1/2), tie-break by largest |c_j|
            bvar = min(
                frac_vars,
                key=lambda j: (abs(x_sol[j] - Fraction(1, 2)), -abs(cur_c[j]), j),
            )

        # 5. Branch on `bvar in {0, 1}`!
        l_id = next_nid
        r_id = next_nid + 1
        next_nid += 2
        tree_nodes[nid] = {"kind": "branch", "var": int(bvar), "left_id": l_id, "right_id": r_id}

        f_left = dict(fixed_map)
        f_left[bvar] = 0
        f_right = dict(fixed_map)
        f_right[bvar] = 1
        prio_child = float(d_lb)
        heapq.heappush(pq, (prio_child, l_id, f_left))
        heapq.heappush(pq, (prio_child, r_id, f_right))

    if hit_limit:
        return BinaryIlpResult(
            certified_exact=False,
            status="NODE_LIMIT",
            x=best_x,
            objective=best_obj,
            nodes_explored=nodes_explored,
            cuts_added=len(root_cuts),
            modp_prunes=modp_prunes,
            farkas_prunes=farkas_prunes,
            bound_prunes=bound_prunes,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            verify_message="Reached max_nodes or encountered non-optimal LP relaxation",
        )

    # Assemble recursive nested proof tree from `tree_nodes[0]`
    def _assemble(nid: int) -> dict:
        nd = tree_nodes[nid]
        if nd["kind"] == "branch":
            return {
                "kind": "branch",
                "var": nd["var"],
                "left_0": _assemble(nd["left_id"]),
                "right_1": _assemble(nd["right_id"]),
            }
        return nd

    proof_tree = _assemble(0)
    status = "OPTIMAL" if best_x is not None else "INFEASIBLE"

    # Build full primal vector x_full (length n_tot = n_orig + n_ub) if OPTIMAL
    x_full_opt = None
    if best_x is not None:
        x_full_opt = list(best_x)
        # Compute exact slack values s_i = b_ub[i] - A_ub[i] x_opt
        if A_ub is not None and b_ub is not None:
            for i in range(n_ub):
                s_i = _to_frac(b_ub[i]) - sum(_to_frac(A_ub[i][j]) * best_x[j] for j in range(n_orig))
                x_full_opt.append(s_i)

    cert = build_ilp_certificate_dict(
        status=status,
        n_orig=n_orig,
        m_init=m_init,
        n_tot=n_tot,
        rows=init_rows,
        cols=init_cols,
        vals=init_vals,
        b=init_b,
        c=c_tot,
        lb=lb_tot,
        ub=ub_tot,
        binary_vars=bin_vars,
        modulus=p,
        modp_m=m_mp_init,
        modp_rows=init_mp_rows,
        modp_cols=init_mp_cols,
        modp_vals=init_mp_vals,
        modp_b=init_mp_b,
        lp_int_modp_sources=[(i, sc) for (i, sc, _, _) in lp_int_modp_sources],
        cuts=root_cuts,
        tree=proof_tree,
        x_opt=x_full_opt,
        objective=best_obj,
        model_name=model_name,
    )
    ok, msg = verify_ilp_certificate_dict(cert)
    if not ok:
        raise RuntimeError(f"Internal self-verification failed on ILP tree certificate: {msg}")
    saved = export_certificate(cert, cert_path) if cert_path else None
    return BinaryIlpResult(
        certified_exact=True,
        status=status,
        x=best_x,
        objective=best_obj,
        nodes_explored=nodes_explored,
        cuts_added=len(root_cuts),
        modp_prunes=modp_prunes,
        farkas_prunes=farkas_prunes,
        bound_prunes=bound_prunes,
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        certificate=cert,
        cert_path=saved,
        verify_message=msg,
    )
