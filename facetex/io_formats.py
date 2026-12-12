"""
Exact-Rational Industry File Format Readers for FacetEx:
  - MPS  (.mps)        : Standard fixed/free-format LP & MIP models (Netlib / MIPLIB)
  - QPS  (.qps)        : Standard MPS + QUADOBJ/QMATRIX/QSECTION symmetric Hessian for convex QP / PSD-LCP
  - LP   (.lp)         : Human-readable CPLEX LP format (Minimize/Maximize, Subject To, Bounds, Generals)
  - SDPA (.dat-s/.dat) : Standard sparse/dense Semidefinite Programming format (SDPLIB / Mittelmann SDP)
  - CBF  (.cbf)        : Conic Benchmark Format v1-v4 (CBLIB LP / SOCP / SDP)

CRITICAL DESIGN PRINCIPLE:
  Every numeric token is parsed directly via `fractions.Fraction(token)` (exact decimal
  rational arithmetic) — NEVER converted through IEEE-754 float64! Thus multi-scale
  coefficients like `1e-60` or `0.1234567890123456789` are preserved with ZERO rounding loss.
"""
from dataclasses import dataclass, field
from fractions import Fraction
import gzip
import os
import re


def _open_text(path: str):
    """Open plain text or .gz compressed model file transparently."""
    if path.lower().endswith(".gz"):
        return gzip.open(path, "rt", encoding="utf-8", errors="replace")
    return open(path, "r", encoding="utf-8", errors="replace")


def _strip_gz_ext(path: str) -> str:
    """Return lowercase primary extension, stripping trailing .gz if present."""
    low = path.lower()
    if low.endswith(".gz"):
        low = low[:-3]
    if low.endswith(".dat-s"):
        return ".dat-s"
    return os.path.splitext(low)[1]


def parse_exact_fraction(tok: str) -> Fraction:
    """Parse any decimal/scientific/rational token into an exact Fraction (zero float64 loss!)."""
    s = tok.strip().replace("D", "E").replace("d", "e")
    return Fraction(s)


@dataclass
class ParsedModel:
    name: str
    sense: str  # "min" or "max"
    var_names: list
    row_names: list
    row_types: dict         # row_name -> 'E' | 'L' | 'G'
    obj_coeffs: dict        # var_name -> Fraction
    obj_const: Fraction
    A_entries: dict         # (row_name, var_name) -> Fraction
    rhs: dict               # row_name -> Fraction
    ranges: dict            # row_name -> Fraction
    lb: dict                # var_name -> Fraction | None (-inf)
    ub: dict                # var_name -> Fraction | None (+inf)
    integrality: set        # set of integer var_names
    quad_obj: dict = field(default_factory=dict)  # (var_i, var_j) -> Fraction (symmetric Q)


def read_mps(path: str) -> ParsedModel:
    """
    Parse a standard MPS or QPS file into an exact rational `ParsedModel`.
    Supports both free-format whitespace-delimited and fixed-format MPS files,
    including OBJSENSE, ROWS, COLUMNS (with 'INTORG'/'INTEND'), RHS, RANGES,
    BOUNDS (LO, UP, FX, FR, MI, PL, BV, LI, UI), and QUADOBJ (for QPS).
    """
    name = "unnamed"
    sense = "min"
    section = None
    obj_row = None
    row_names = []
    row_types = {}
    var_names = []
    var_set = set()
    obj_coeffs = {}
    obj_const = Fraction(0)
    A_entries = {}
    rhs = {}
    ranges = {}
    lb = {}
    ub = {}
    integrality = set()
    quad_obj = {}

    in_int = False
    chosen_rhs = None
    chosen_range = None
    chosen_bound = None

    def ensure_var(v):
        if v not in var_set:
            var_set.add(v)
            var_names.append(v)
            lb[v] = Fraction(0)
            ub[v] = None
            obj_coeffs[v] = Fraction(0)

    with _open_text(path) as f:
        for raw_line in f:
            line = raw_line.rstrip("\r\n")
            if not line or line.startswith("*"):
                continue
            if not line[0].isspace():
                toks = line.split()
                head = toks[0].upper()
                if head == "NAME":
                    name = toks[1] if len(toks) > 1 else "unnamed"
                    section = "NAME"
                elif head in ("OBJSENSE", "ROWS", "COLUMNS", "RHS", "RANGES", "BOUNDS", "QUADOBJ", "QMATRIX", "QSECTION", "ENDATA"):
                    section = head
                    if head == "OBJSENSE" and len(toks) > 1:
                        if toks[1].upper().startswith("MAX"):
                            sense = "max"
                        elif toks[1].upper().startswith("MIN"):
                            sense = "min"
                    if head == "ENDATA":
                        break
                elif head == "MIN":
                    sense = "min"
                elif head == "MAX":
                    sense = "max"
                continue

            toks = line.split()
            if not toks:
                continue

            if section == "OBJSENSE":
                if toks[0].upper().startswith("MAX"):
                    sense = "max"
                elif toks[0].upper().startswith("MIN"):
                    sense = "min"

            elif section == "ROWS":
                rtype = toks[0].upper()
                rname = toks[1]
                if rtype == "N":
                    if obj_row is None:
                        obj_row = rname
                elif rtype in ("E", "L", "G"):
                    row_names.append(rname)
                    row_types[rname] = rtype
                    rhs[rname] = Fraction(0)

            elif section == "COLUMNS":
                if len(toks) >= 3 and toks[1].upper() == "'MARKER'":
                    marker = toks[2].upper()
                    if "INTORG" in marker:
                        in_int = True
                    elif "INTEND" in marker:
                        in_int = False
                    continue
                vname = toks[0]
                ensure_var(vname)
                if in_int:
                    integrality.add(vname)
                pairs = toks[1:]
                for k in range(0, len(pairs) - 1, 2):
                    rname = pairs[k]
                    val = parse_exact_fraction(pairs[k + 1])
                    if rname == obj_row:
                        obj_coeffs[vname] = obj_coeffs.get(vname, Fraction(0)) + val
                    elif rname in row_types:
                        key = (rname, vname)
                        A_entries[key] = A_entries.get(key, Fraction(0)) + val

            elif section == "RHS":
                # Free-format vs fixed-format: if len(toks) is odd, toks[0] is RHS vector name;
                # if len(toks) is even (unnamed RHS), toks[0] is row name!
                if len(toks) % 2 == 1:
                    vec_name = toks[0]
                    if chosen_rhs is None:
                        chosen_rhs = vec_name
                    if vec_name != chosen_rhs:
                        continue
                    pairs = toks[1:]
                else:
                    pairs = toks
                for k in range(0, len(pairs) - 1, 2):
                    rname = pairs[k]
                    val = parse_exact_fraction(pairs[k + 1])
                    if rname == obj_row:
                        obj_const = -val
                    elif rname in row_types:
                        rhs[rname] = val

            elif section == "RANGES":
                if len(toks) % 2 == 1:
                    vec_name = toks[0]
                    if chosen_range is None:
                        chosen_range = vec_name
                    if vec_name != chosen_range:
                        continue
                    pairs = toks[1:]
                else:
                    pairs = toks
                for k in range(0, len(pairs) - 1, 2):
                    rname = pairs[k]
                    val = parse_exact_fraction(pairs[k + 1])
                    if rname in row_types:
                        ranges[rname] = val

            elif section == "BOUNDS":
                btype = toks[0].upper()
                # Formats: "UP BNDNAME VAR VAL" or "FR BNDNAME VAR" or unnamed "UP VAR VAL"
                if btype in ("FR", "MI", "PL", "BV"):
                    if len(toks) >= 3:
                        bname, vname = toks[1], toks[2]
                        if chosen_bound is None:
                            chosen_bound = bname
                        if bname != chosen_bound:
                            continue
                    else:
                        vname = toks[1]
                    val = None
                else:
                    if len(toks) >= 4:
                        bname, vname, val = toks[1], toks[2], parse_exact_fraction(toks[3])
                        if chosen_bound is None:
                            chosen_bound = bname
                        if bname != chosen_bound:
                            continue
                    else:
                        vname, val = toks[1], parse_exact_fraction(toks[2])

                ensure_var(vname)
                if btype == "LO":
                    lb[vname] = val
                elif btype == "UP":
                    ub[vname] = val
                    if val < 0 and lb[vname] == Fraction(0):
                        lb[vname] = None
                elif btype == "FX":
                    lb[vname] = val
                    ub[vname] = val
                elif btype == "FR":
                    lb[vname] = None
                    ub[vname] = None
                elif btype == "MI":
                    lb[vname] = None
                elif btype == "PL":
                    ub[vname] = None
                elif btype == "BV":
                    lb[vname] = Fraction(0)
                    ub[vname] = Fraction(1)
                    integrality.add(vname)
                elif btype == "LI":
                    lb[vname] = val
                    integrality.add(vname)
                elif btype == "UI":
                    ub[vname] = val
                    integrality.add(vname)

            elif section in ("QUADOBJ", "QMATRIX", "QSECTION"):
                v1 = toks[0]
                ensure_var(v1)
                pairs = toks[1:]
                for k in range(0, len(pairs) - 1, 2):
                    v2 = pairs[k]
                    val = parse_exact_fraction(pairs[k + 1])
                    ensure_var(v2)
                    quad_obj[(v1, v2)] = quad_obj.get((v1, v2), Fraction(0)) + val
                    if v1 != v2 and section in ("QUADOBJ", "QSECTION"):
                        quad_obj[(v2, v1)] = quad_obj.get((v2, v1), Fraction(0)) + val

    return ParsedModel(
        name=name,
        sense=sense,
        var_names=var_names,
        row_names=row_names,
        row_types=row_types,
        obj_coeffs=obj_coeffs,
        obj_const=obj_const,
        A_entries=A_entries,
        rhs=rhs,
        ranges=ranges,
        lb=lb,
        ub=ub,
        integrality=integrality,
        quad_obj=quad_obj,
    )


read_qps = read_mps


def read_lp_file(path: str) -> ParsedModel:
    """
    Parse a human-readable CPLEX .lp file into an exact rational `ParsedModel`.
    Supports Minimize/Maximize, Subject To / s.t., Bounds, Generals / Integer, Binaries, End.
    """
    with _open_text(path) as f:
        lines = [ln.split("\\")[0].strip() for ln in f]

    sense = "min"
    section = None
    obj_tokens = []
    con_lines = []
    bnd_lines = []
    gen_vars = set()
    bin_vars = set()

    cur_con = []
    for ln in lines:
        if not ln:
            continue
        low = ln.lower()
        if low in ("minimize", "min", "minimum"):
            sense = "min"
            section = "OBJ"
            continue
        if low in ("maximize", "max", "maximum"):
            sense = "max"
            section = "OBJ"
            continue
        if low.startswith("subject to") or low in ("s.t.", "st", "such that"):
            section = "CON"
            rest = re.sub(r"^(subject to|s\.t\.|st|such that)\s*:?\s*", "", ln, flags=re.I)
            if rest:
                cur_con.append(rest)
            continue
        if low in ("bounds", "bound"):
            if cur_con:
                con_lines.append(" ".join(cur_con))
                cur_con = []
            section = "BND"
            continue
        if low in ("generals", "general", "integers", "integer", "gen"):
            if cur_con:
                con_lines.append(" ".join(cur_con))
                cur_con = []
            section = "GEN"
            continue
        if low in ("binaries", "binary", "bin"):
            if cur_con:
                con_lines.append(" ".join(cur_con))
                cur_con = []
            section = "BIN"
            continue
        if low == "end":
            if cur_con:
                con_lines.append(" ".join(cur_con))
                cur_con = []
            break

        if section == "OBJ":
            obj_tokens.append(ln)
        elif section == "CON":
            if any(op in ln for op in ("<=", ">=", "=")):
                cur_con.append(ln)
                con_lines.append(" ".join(cur_con))
                cur_con = []
            else:
                cur_con.append(ln)
        elif section == "BND":
            bnd_lines.append(ln)
        elif section == "GEN":
            gen_vars.update(ln.split())
        elif section == "BIN":
            bin_vars.update(ln.split())

    def parse_linear_expr(expr_str):
        # Strip optional label "name:"
        if ":" in expr_str:
            expr_str = expr_str.split(":", 1)[1]
        expr_str = expr_str.replace(" ", "")
        # Match signed terms like +3.5x1, -x2, 1e-40y3
        pattern = re.compile(r"([+-]?(?:\d+(?:\.\d*)?|\.\d+)?(?:[eEdD][+-]?\d+)?)([A-Za-z_][A-Za-z0-9_.$#()]*)")
        terms = {}
        for m in pattern.finditer(expr_str):
            coef_s, var = m.group(1), m.group(2)
            if coef_s in ("", "+"):
                coef = Fraction(1)
            elif coef_s == "-":
                coef = Fraction(-1)
            else:
                coef = parse_exact_fraction(coef_s)
            terms[var] = terms.get(var, Fraction(0)) + coef
        return terms

    var_names = []
    var_set = set()
    lb, ub, obj_coeffs = {}, {}, {}

    def ensure_var(v):
        if v not in var_set:
            var_set.add(v)
            var_names.append(v)
            lb[v] = Fraction(0)
            ub[v] = None
            obj_coeffs[v] = Fraction(0)

    obj_expr = parse_linear_expr(" ".join(obj_tokens))
    for v, c in obj_expr.items():
        ensure_var(v)
        obj_coeffs[v] = c

    row_names, row_types, rhs, A_entries = [], {}, {}, {}
    for idx, cln in enumerate(con_lines):
        if ":" in cln:
            rname, body = cln.split(":", 1)
            rname = rname.strip()
        else:
            rname, body = f"c{idx}", cln
        m_op = re.search(r"(<=|>=|=)", body)
        if not m_op:
            continue
        op = m_op.group(1)
        lhs_s, rhs_s = body[:m_op.start()], body[m_op.end():]
        rtype = {"<=": "L", ">=": "G", "=": "E"}[op]
        row_names.append(rname)
        row_types[rname] = rtype
        rhs[rname] = parse_exact_fraction(rhs_s)
        for v, c in parse_linear_expr(lhs_s).items():
            ensure_var(v)
            A_entries[(rname, v)] = A_entries.get((rname, v), Fraction(0)) + c

    for bln in bnd_lines:
        low = bln.lower()
        if "free" in low:
            v = bln.split()[0]
            ensure_var(v)
            lb[v] = None
            ub[v] = None
            continue
        parts = re.split(r"(<=|>=|=)", bln)
        parts = [p.strip() for p in parts if p.strip()]
        if len(parts) == 5 and parts[1] == "<=" and parts[3] == "<=":
            lo_s, v, hi_s = parts[0], parts[2], parts[4]
            ensure_var(v)
            lb[v] = None if "inf" in lo_s.lower() else parse_exact_fraction(lo_s)
            ub[v] = None if "inf" in hi_s.lower() else parse_exact_fraction(hi_s)
        elif len(parts) == 3:
            lhs_p, op, rhs_p = parts
            if re.match(r"^[A-Za-z_]", lhs_p):
                v, val_s = lhs_p, rhs_p
                ensure_var(v)
                val = None if "inf" in val_s.lower() else parse_exact_fraction(val_s)
                if op == "<=":
                    ub[v] = val
                elif op == ">=":
                    lb[v] = val
                elif op == "=":
                    lb[v] = val
                    ub[v] = val
            else:
                val_s, v = lhs_p, rhs_p
                ensure_var(v)
                val = None if "inf" in val_s.lower() else parse_exact_fraction(val_s)
                if op == "<=":
                    lb[v] = val
                elif op == ">=":
                    ub[v] = val

    integrality = set()
    for v in gen_vars:
        ensure_var(v)
        integrality.add(v)
    for v in bin_vars:
        ensure_var(v)
        lb[v] = Fraction(0)
        ub[v] = Fraction(1)
        integrality.add(v)

    return ParsedModel(
        name=path.split("\\")[-1].split("/")[-1],
        sense=sense,
        var_names=var_names,
        row_names=row_names,
        row_types=row_types,
        obj_coeffs=obj_coeffs,
        obj_const=Fraction(0),
        A_entries=A_entries,
        rhs=rhs,
        ranges={},
        lb=lb,
        ub=ub,
        integrality=integrality,
    )


@dataclass
class StandardFormLP:
    A: list                 # m x n list of Fraction
    b: list                 # m list of Fraction
    c: list                 # n list of Fraction (always minimization!)
    sense_sign: int         # +1 for min, -1 for max
    obj_shift: Fraction     # original_obj = sense_sign * (c^T x_std + obj_shift)
    var_map: dict           # orig_var -> (const_shift, [(std_idx, coeff), ...])
    std_names: list


@dataclass
class StandardFormSparseLP:
    m: int
    n: int
    rows: list              # COO row indices (length nnz)
    cols: list              # COO col indices (length nnz)
    vals: list              # COO exact Fraction values (length nnz)
    b: list                 # m list of Fraction
    c: list                 # n list of Fraction (always minimization!)
    sense_sign: int         # +1 for min, -1 for max
    obj_shift: Fraction     # original_obj = sense_sign * (c^T x_std + obj_shift)
    var_map: dict           # orig_var -> (const_shift, [(std_idx, coeff), ...])
    std_names: list


def canonicalize_to_sparse_standard_form(model: ParsedModel, prune_redundant: bool = True) -> StandardFormSparseLP:
    """
    Convert any `ParsedModel` into exact SPARSE standard-form minimization LP (zero dense m*n!):
      min c^T x_std   s.t.  A x_std = b,  x_std >= 0
    Handles fixed vars, nonzero lower bounds, upper bounds, free vars, L/G/E rows, RANGES,
    and fast sparse linear-row-dependency pruning!
    """
    sense_sign = 1 if model.sense == "min" else -1
    obj_shift = model.obj_const * sense_sign

    std_names = []
    c_std = []
    var_map = {}
    upper_bound_rows = []

    for v in model.var_names:
        lo = model.lb.get(v, Fraction(0))
        hi = model.ub.get(v, None)
        cv = model.obj_coeffs.get(v, Fraction(0)) * sense_sign

        if lo is not None and hi is not None and lo == hi:
            var_map[v] = (lo, [])
            obj_shift += cv * lo
        elif lo is not None:
            idx = len(std_names)
            std_names.append(v)
            c_std.append(cv)
            var_map[v] = (lo, [(idx, Fraction(1))])
            obj_shift += cv * lo
            if hi is not None:
                upper_bound_rows.append((idx, hi - lo))
        elif hi is not None:
            idx = len(std_names)
            std_names.append(f"{v}_neg")
            c_std.append(-cv)
            var_map[v] = (hi, [(idx, Fraction(-1))])
            obj_shift += cv * hi
        else:
            ip = len(std_names)
            std_names.append(f"{v}_pos")
            c_std.append(cv)
            im = len(std_names)
            std_names.append(f"{v}_neg")
            c_std.append(-cv)
            var_map[v] = (Fraction(0), [(ip, Fraction(1)), (im, Fraction(-1))])

    row_dicts = []
    b_list = []
    rows_by_name = {rn: [] for rn in model.row_names}
    for (rn, vn), val in model.A_entries.items():
        if val != 0 and rn in rows_by_name:
            rows_by_name[rn].append((vn, val))

    for rn in model.row_names:
        rd = {}
        rhs_val = model.rhs.get(rn, Fraction(0))
        for vn, a_val in rows_by_name[rn]:
            shift, terms = var_map[vn]
            rhs_val -= a_val * shift
            for sidx, coef in terms:
                nv = rd.get(sidx, Fraction(0)) + a_val * coef
                if nv == 0:
                    rd.pop(sidx, None)
                else:
                    rd[sidx] = nv

        rtype = model.row_types[rn]
        rng = model.ranges.get(rn, None)

        if rtype == "E":
            if rng is not None and rng != 0:
                s_idx = len(std_names)
                std_names.append(f"_rng_{rn}")
                c_std.append(Fraction(0))
                if rng > 0:
                    rd[s_idx] = Fraction(-1)
                    upper_bound_rows.append((s_idx, rng))
                else:
                    rd[s_idx] = Fraction(1)
                    upper_bound_rows.append((s_idx, -rng))
        elif rtype == "L":
            s_idx = len(std_names)
            std_names.append(f"_slk_{rn}")
            c_std.append(Fraction(0))
            rd[s_idx] = Fraction(1)
            if rng is not None and rng != 0:
                upper_bound_rows.append((s_idx, abs(rng)))
        elif rtype == "G":
            s_idx = len(std_names)
            std_names.append(f"_sur_{rn}")
            c_std.append(Fraction(0))
            rd[s_idx] = Fraction(-1)
            if rng is not None and rng != 0:
                upper_bound_rows.append((s_idx, abs(rng)))

        if not rd:
            if rhs_val != 0:
                raise ValueError(f"Row {rn} is trivially infeasible (0 == {rhs_val})!")
            continue
        row_dicts.append(rd)
        b_list.append(rhs_val)

    for sidx, uval in upper_bound_rows:
        if uval < 0:
            raise ValueError("Inconsistent variable bounds (ub < lb)!")
        u_slk = len(std_names)
        std_names.append(f"_ub_{std_names[sidx]}")
        c_std.append(Fraction(0))
        row_dicts.append({sidx: Fraction(1), u_slk: Fraction(1)})
        b_list.append(uval)

    n_std = len(std_names)
    m_raw = len(row_dicts)

    if prune_redundant:
        # Ultra-fast sparse modular (mod 2^31-1) row-echelon independence filter!
        # Never suffers rational bit-growth even on 25fv47 (m=821, n=1876)!
        P_MOD = 2147483647
        keep_rows = []
        piv_rows = {}  # col -> dict{col: val_mod}
        # Track insertion order of pivot columns for clean elimination
        piv_order = []
        for i in range(m_raw):
            # Convert row_dicts[i] mod P_MOD (clearing denominators via modular inverse)
            r = {}
            for j, v in row_dicts[i].items():
                val_m = ((v.numerator % P_MOD) * pow(v.denominator % P_MOD, P_MOD - 2, P_MOD)) % P_MOD
                if val_m != 0:
                    r[j] = val_m
            # Reduce against existing pivot rows that touch columns currently in r
            # Process in pivot order: check intersection!
            for pc in piv_order:
                if pc in r:
                    fac = r[pc]
                    er = piv_rows[pc]
                    for j, ev in er.items():
                        nv = (r.get(j, 0) - fac * ev) % P_MOD
                        if nv == 0:
                            r.pop(j, None)
                        else:
                            r[j] = nv
            if not r:
                continue
            # Pick column with largest index (prefers slack/singleton cols -> ZERO fill-in!)
            pc = max(r.keys())
            inv_p = pow(r[pc], P_MOD - 2, P_MOD)
            if inv_p != 1:
                r = {j: (v * inv_p) % P_MOD for j, v in r.items()}
            piv_rows[pc] = r
            piv_order.append(pc)
            keep_rows.append(i)
    else:
        keep_rows = list(range(m_raw))

    rows_coo, cols_coo, vals_coo = [], [], []
    b_final = []
    for new_i, old_i in enumerate(keep_rows):
        b_final.append(b_list[old_i])
        for j, v in row_dicts[old_i].items():
            if v != 0:
                rows_coo.append(new_i)
                cols_coo.append(j)
                vals_coo.append(v)

    return StandardFormSparseLP(
        m=len(keep_rows),
        n=n_std,
        rows=rows_coo,
        cols=cols_coo,
        vals=vals_coo,
        b=b_final,
        c=c_std,
        sense_sign=sense_sign,
        obj_shift=obj_shift,
        var_map=var_map,
        std_names=std_names,
    )


def canonicalize_to_standard_form(model: ParsedModel) -> StandardFormLP:
    sp_lp = canonicalize_to_sparse_standard_form(model, prune_redundant=True)
    A_dense = [[Fraction(0)] * sp_lp.n for _ in range(sp_lp.m)]
    for r, c, v in zip(sp_lp.rows, sp_lp.cols, sp_lp.vals):
        A_dense[r][c] = v
    return StandardFormLP(
        A=A_dense,
        b=sp_lp.b,
        c=sp_lp.c,
        sense_sign=sp_lp.sense_sign,
        obj_shift=sp_lp.obj_shift,
        var_map=sp_lp.var_map,
        std_names=sp_lp.std_names,
    )


@dataclass
class BoundedFormSparseLP:
    """Native bounded-variable sparse minimization LP: min c^T x  s.t.  A x = b,  lb <= x <= ub."""
    m: int
    n: int
    rows: list              # COO row indices (length nnz)
    cols: list              # COO col indices (length nnz)
    vals: list              # COO exact Fraction values (length nnz)
    b: list                 # m list of Fraction
    c: list                 # n list of Fraction (minimization)
    lb: list                # n list of Fraction | None (-inf)
    ub: list                # n list of Fraction | None (+inf)
    sense_sign: int         # +1 for min, -1 for max
    obj_shift: Fraction     # original_obj = sense_sign * (c^T x + obj_shift)
    var_names: list         # n names (original vars first, then row slacks)
    orig_var_names: list    # original model var names (indices 0..len(orig_var_names)-1)


def canonicalize_to_bounded_form(model: ParsedModel, prune_redundant: bool = True) -> BoundedFormSparseLP:
    """
    Convert any `ParsedModel` into exact NATIVE BOUNDED-VARIABLE sparse form:
      min c^T x   s.t.   A x = b,   lb <= x <= ub
    Zero upper-bound row bloat and zero free-variable splitting!
    """
    sense_sign = 1 if model.sense == "min" else -1
    obj_shift = model.obj_const * sense_sign

    var_names = list(model.var_names)
    orig_var_names = list(model.var_names)
    vidx = {v: i for i, v in enumerate(var_names)}
    c_list = [model.obj_coeffs.get(v, Fraction(0)) * sense_sign for v in var_names]
    lb_list = [model.lb.get(v, Fraction(0)) for v in var_names]
    ub_list = [model.ub.get(v, None) for v in var_names]

    rows_by_name = {rn: [] for rn in model.row_names}
    for (rn, vn), val in model.A_entries.items():
        if val != 0 and rn in rows_by_name:
            rows_by_name[rn].append((vn, val))

    row_dicts = []
    b_list = []
    for rn in model.row_names:
        rd = {}
        rhs_val = model.rhs.get(rn, Fraction(0))
        for vn, a_val in rows_by_name[rn]:
            j = vidx[vn]
            nv = rd.get(j, Fraction(0)) + a_val
            if nv == 0:
                rd.pop(j, None)
            else:
                rd[j] = nv

        rtype = model.row_types[rn]
        rng = model.ranges.get(rn, None)
        if rtype == "E":
            if rng is not None and rng != 0:
                s_idx = len(var_names)
                var_names.append(f"_rng_{rn}")
                c_list.append(Fraction(0))
                lb_list.append(Fraction(0))
                ub_list.append(abs(rng))
                rd[s_idx] = Fraction(-1) if rng > 0 else Fraction(1)
        elif rtype == "L":
            s_idx = len(var_names)
            var_names.append(f"_slk_{rn}")
            c_list.append(Fraction(0))
            lb_list.append(Fraction(0))
            ub_list.append(abs(rng) if (rng is not None and rng != 0) else None)
            rd[s_idx] = Fraction(1)
        elif rtype == "G":
            s_idx = len(var_names)
            var_names.append(f"_sur_{rn}")
            c_list.append(Fraction(0))
            lb_list.append(Fraction(0))
            ub_list.append(abs(rng) if (rng is not None and rng != 0) else None)
            rd[s_idx] = Fraction(-1)

        if not rd:
            if rhs_val == 0:
                continue
            # Keep a tiny fixed-zero slack so C engine returns exact Farkas INFEASIBLE!
            s_idx = len(var_names)
            var_names.append(f"_triv_{rn}")
            c_list.append(Fraction(0))
            lb_list.append(Fraction(0))
            ub_list.append(Fraction(0))
            rd[s_idx] = Fraction(1)
        row_dicts.append(rd)
        b_list.append(rhs_val)

    m_raw = len(row_dicts)
    if prune_redundant and m_raw > 0:
        P_MOD = 2147483647
        keep_rows = []
        piv_rows = {}
        piv_order = []
        for i in range(m_raw):
            r = {}
            for j, v in row_dicts[i].items():
                val_m = ((v.numerator % P_MOD) * pow(v.denominator % P_MOD, P_MOD - 2, P_MOD)) % P_MOD
                if val_m != 0:
                    r[j] = val_m
            for pc in piv_order:
                if pc in r:
                    fac = r[pc]
                    er = piv_rows[pc]
                    for j, ev in er.items():
                        nv = (r.get(j, 0) - fac * ev) % P_MOD
                        if nv == 0:
                            r.pop(j, None)
                        else:
                            r[j] = nv
            if not r:
                continue
            pc = max(r.keys())
            inv_p = pow(r[pc], P_MOD - 2, P_MOD)
            if inv_p != 1:
                r = {j: (v * inv_p) % P_MOD for j, v in r.items()}
            piv_rows[pc] = r
            piv_order.append(pc)
            keep_rows.append(i)
    else:
        keep_rows = list(range(m_raw))

    rows_coo, cols_coo, vals_coo = [], [], []
    b_final = []
    for new_i, old_i in enumerate(keep_rows):
        b_final.append(b_list[old_i])
        for j, v in row_dicts[old_i].items():
            if v != 0:
                rows_coo.append(new_i)
                cols_coo.append(j)
                vals_coo.append(v)

    return BoundedFormSparseLP(
        m=len(keep_rows),
        n=len(var_names),
        rows=rows_coo,
        cols=cols_coo,
        vals=vals_coo,
        b=b_final,
        c=c_list,
        lb=lb_list,
        ub=ub_list,
        sense_sign=sense_sign,
        obj_shift=obj_shift,
        var_names=var_names,
        orig_var_names=orig_var_names,
    )


def recover_original_solution(std_lp: StandardFormLP, x_std: list, std_obj: Fraction):
    """Map exact standard-form solution x_std back to original named variables & exact objective."""
    x_orig = {}
    for v, (shift, terms) in std_lp.var_map.items():
        val = shift
        for sidx, coef in terms:
            val += coef * x_std[sidx]
        x_orig[v] = val
    orig_obj = std_lp.sense_sign * (std_obj + std_lp.obj_shift)
    return x_orig, orig_obj


@dataclass
class BoundedFormSparseQP:
    """Native bounded-variable sparse convex minimization QP:
      min  0.5 * x^T Q x + c^T x   s.t.   A x = b,   lb <= x <= ub
    where Q is stored in exact upper-triangular COO format (`q_rows[k] <= q_cols[k]`).
    """
    m: int
    n: int
    q_rows: list            # Upper-triangular COO row indices of Q
    q_cols: list            # Upper-triangular COO col indices of Q
    q_vals: list            # Exact Fraction values of Q (minimization-scaled)
    rows: list              # COO row indices of A
    cols: list              # COO col indices of A
    vals: list              # Exact Fraction values of A
    b: list                 # m list of Fraction
    c: list                 # n list of Fraction (minimization-scaled)
    lb: list                # n list of Fraction | None
    ub: list                # n list of Fraction | None
    sense_sign: int         # +1 for min, -1 for max
    obj_shift: Fraction     # original_obj = sense_sign * (qp_obj + obj_shift)
    var_names: list         # n names (original vars first, then row slacks)
    orig_var_names: list    # original model var names (indices 0..len(orig_var_names)-1)


def canonicalize_to_bounded_qp(model: ParsedModel, prune_redundant: bool = True) -> BoundedFormSparseQP:
    """
    Convert any `ParsedModel` (from .qps / .mps) into exact NATIVE BOUNDED-VARIABLE sparse QP:
      min  0.5 * x^T Q x + c^T x   s.t.   A x = b,   lb <= x <= ub
    Zero float64 rounding loss; preserves exact symmetry and objective constant offset.
    """
    bp = canonicalize_to_bounded_form(model, prune_redundant=prune_redundant)
    vidx = {v: i for i, v in enumerate(bp.orig_var_names)}

    # Symmetrize & validate exact Q entries on original variables (scaled by sense_sign)
    sym_q = {}
    for (v1, v2), val in model.quad_obj.items():
        if val == 0:
            continue
        i, j = vidx[v1], vidx[v2]
        sym_q[(i, j)] = sym_q.get((i, j), Fraction(0)) + val * bp.sense_sign

    q_rows, q_cols, q_vals = [], [], []
    visited = set()
    for (i, j) in sorted(sym_q.keys()):
        r, c = (i, j) if i <= j else (j, i)
        if (r, c) in visited:
            continue
        visited.add((r, c))
        if r == c:
            qv = sym_q.get((r, r), Fraction(0))
        else:
            v_rc = sym_q.get((r, c), Fraction(0))
            v_cr = sym_q.get((c, r), Fraction(0))
            # If symmetric QMATRIX gave both triangles (equal), take v_rc;
            # if asymmetric (e.g. unsymmetrized QMATRIX), exact symmetric part is (Q + Q^T)/2.
            qv = (v_rc + v_cr) / 2
        if qv != 0:
            q_rows.append(r)
            q_cols.append(c)
            q_vals.append(qv)

    return BoundedFormSparseQP(
        m=bp.m,
        n=bp.n,
        q_rows=q_rows,
        q_cols=q_cols,
        q_vals=q_vals,
        rows=bp.rows,
        cols=bp.cols,
        vals=bp.vals,
        b=bp.b,
        c=bp.c,
        lb=bp.lb,
        ub=bp.ub,
        sense_sign=bp.sense_sign,
        obj_shift=bp.obj_shift,
        var_names=bp.var_names,
        orig_var_names=bp.orig_var_names,
    )


# =============================================================================
# SDPA Sparse (.dat-s) & Dense (.dat) Exact-Rational Reader (SDPLIB / Mittelmann)
# =============================================================================

_EXACT_NUM_RE = re.compile(
    r"[+-]?\d+/\d+|[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eEdD][+-]?\d+)?"
)


@dataclass
class ParsedSDPA:
    """
    Exact-rational SDPA problem mapped into FacetEx canonical SDP form:

      SDPA Primal (P):  min  c^T x_sdpa        s.t.  sum_{i=1}^m F_i x_sdpa[i] - F_0 >= 0
      SDPA Dual   (D):  max  <F_0, Y>          s.t.  <F_i, Y> = c_i,  Y >= 0

      FacetEx Canonical SDP (exact dual negation: C = -F_0, A_i = F_i, b = c):
        Primal:  min  <C, X>   s.t.  <A_i, X> = b_i,  X >= 0     (= -SDPA Dual)
        Dual  :  max  b^T y    s.t.  C - sum y_i A_i >= 0         (= -SDPA Primal, x_sdpa = -y)

    Therefore:
      - `sdpa_primal_obj = -facetex_dual_bound`  (rigorous upper bound on SDPA opt; x_sdpa = -y)
      - `sdpa_dual_obj   = -facetex_primal_obj`  (rigorous lower bound on SDPA opt; Y_sdpa = X)
      - Negative SDPA diagonal blocks `-d` are split exactly into `d` 1x1 PSD blocks.
    """
    name: str
    m: int
    raw_block_struct: list   # signed SDPA block sizes, e.g. [2, -3, 4]
    block_orders: list       # expanded FacetEx PSD block orders, e.g. [2, 1, 1, 1, 4]
    A_blocks: list           # m x k symmetric Fraction matrices (F_1 .. F_m)
    b: list                  # m Fraction values (SDPA c vector)
    C_blocks: list           # k symmetric Fraction matrices (-F_0)
    comments: list = field(default_factory=list)


def read_sdpa(path: str) -> ParsedSDPA:
    """
    Parse an SDPA sparse (`.dat-s`) or dense (`.dat`) file in exact rational arithmetic
    (ZERO float64 conversion). Supports comments (`"` / `*`), `{ } ( ) , ;` delimiters,
    positive PSD blocks, and negative diagonal (LP) blocks.
    """
    with _open_text(path) as f:
        raw_lines = f.readlines()

    comments = []
    idx = 0
    n_lines = len(raw_lines)
    while idx < n_lines:
        s = raw_lines[idx].strip()
        if not s:
            idx += 1
            continue
        if s.startswith('"') or s.startswith("*"):
            comments.append(s)
            idx += 1
            continue
        break

    def next_nonempty():
        nonlocal idx
        while idx < n_lines:
            s = raw_lines[idx].strip()
            idx += 1
            if not s or s.startswith('"') or s.startswith("*"):
                continue
            return s
        return None

    m_line = next_nonempty()
    if m_line is None:
        raise ValueError(f"SDPA file {path} is empty or missing mDIM")
    m_match = re.match(r"^[+-]?\d+", m_line)
    if not m_match:
        raise ValueError(f"Invalid SDPA mDIM line: {m_line!r}")
    m = int(m_match.group(0))

    nb_line = next_nonempty()
    if nb_line is None:
        raise ValueError(f"SDPA file {path} is missing nBLOCK")
    nb_match = re.match(r"^[+-]?\d+", nb_line)
    if not nb_match:
        raise ValueError(f"Invalid SDPA nBLOCK line: {nb_line!r}")
    n_block = int(nb_match.group(0))

    raw_block_struct = []
    while len(raw_block_struct) < n_block:
        ln = next_nonempty()
        if ln is None:
            raise ValueError(f"SDPA file {path} truncated while reading bLOCKsTRUCT")
        # Strip inline comment after * or "
        ln_clean = re.split(r'[*"]', ln, maxsplit=1)[0]
        raw_block_struct.extend(int(t) for t in re.findall(r"[+-]?\d+", ln_clean))
    if len(raw_block_struct) != n_block:
        raise ValueError(f"Expected {n_block} entries in bLOCKsTRUCT, got {len(raw_block_struct)}")

    b_vec = []
    while len(b_vec) < m:
        ln = next_nonempty()
        if ln is None:
            raise ValueError(f"SDPA file {path} truncated while reading c vector")
        ln_clean = re.split(r'[*"]', ln, maxsplit=1)[0]
        b_vec.extend(parse_exact_fraction(t) for t in _EXACT_NUM_RE.findall(ln_clean))
    if len(b_vec) != m:
        raise ValueError(f"Expected {m} entries in SDPA c vector, got {len(b_vec)}")

    # Map 1-based SDPA block index -> (start_fx_block, signed_size)
    block_orders = []
    sdpa_to_fx = {}
    for blk_1based, sz in enumerate(raw_block_struct, start=1):
        if sz == 0:
            raise ValueError(f"Invalid zero block size at SDPA block {blk_1based}")
        start_fx = len(block_orders)
        sdpa_to_fx[blk_1based] = (start_fx, sz)
        if sz > 0:
            block_orders.append(sz)
        else:
            block_orders.extend([1] * (-sz))

    k_fx = len(block_orders)

    def _zero_blocks():
        return [[[Fraction(0)] * d for _ in range(d)] for d in block_orders]

    # F_mats[0] = F_0, F_mats[1..m] = F_1..F_m
    F_mats = [_zero_blocks() for _ in range(m + 1)]

    # Gather remaining non-empty non-comment body lines
    body_lines = []
    while True:
        ln = next_nonempty()
        if ln is None:
            break
        ln_clean = re.split(r'[*"]', ln, maxsplit=1)[0].strip()
        if ln_clean:
            body_lines.append(ln_clean)

    # Detect dense (.dat) vs sparse (.dat-s)
    is_dense = False
    if body_lines:
        first_line = body_lines[0]
        if "{" in first_line or "(" in first_line:
            is_dense = True
        else:
            toks0 = [t for t in re.split(r"[\s,;]+", first_line) if t]
            if len(toks0) != 5 or not all(re.match(r"^[+-]?\d+$", t) for t in toks0[:4]):
                is_dense = True

    if is_dense:
        # Dense SDPA .dat: m+1 matrices, each with n_block blocks
        all_nums = []
        for ln in body_lines:
            all_nums.extend(parse_exact_fraction(t) for t in _EXACT_NUM_RE.findall(ln))
        pos = 0
        for matno in range(m + 1):
            for blk_1based, sz in enumerate(raw_block_struct, start=1):
                start_fx, _ = sdpa_to_fx[blk_1based]
                if sz > 0:
                    need = sz * sz
                    if pos + need > len(all_nums):
                        raise ValueError(f"Truncated dense SDPA matrix F_{matno} block {blk_1based}")
                    M = F_mats[matno][start_fx]
                    for r in range(sz):
                        for c in range(sz):
                            M[r][c] = all_nums[pos]
                            pos += 1
                    # Symmetrize defensively if file only populated one triangle
                    for r in range(sz):
                        for c in range(r + 1, sz):
                            if M[r][c] != M[c][r]:
                                if M[c][r] == 0:
                                    M[c][r] = M[r][c]
                                elif M[r][c] == 0:
                                    M[r][c] = M[c][r]
                                else:
                                    avg = (M[r][c] + M[c][r]) / 2
                                    M[r][c] = M[c][r] = avg
                else:
                    d = -sz
                    if pos + d > len(all_nums):
                        raise ValueError(f"Truncated dense SDPA diagonal block F_{matno} block {blk_1based}")
                    for r in range(d):
                        F_mats[matno][start_fx + r][0][0] = all_nums[pos]
                        pos += 1
    else:
        # Sparse SDPA .dat-s: "matno blkno i j val"
        for ln in body_lines:
            toks = [t for t in re.split(r"[\s,;]+", ln) if t]
            if not toks:
                continue
            if len(toks) < 5:
                raise ValueError(f"Malformed sparse SDPA triplet line: {ln!r}")
            matno = int(toks[0])
            blkno = int(toks[1])
            i_1 = int(toks[2])
            j_1 = int(toks[3])
            val = parse_exact_fraction(toks[4])
            if not (0 <= matno <= m):
                raise ValueError(f"SDPA matrix index out of range: {matno} (m={m})")
            if blkno not in sdpa_to_fx:
                raise ValueError(f"SDPA block index out of range: {blkno} (nBLOCK={n_block})")
            if val == 0:
                continue
            start_fx, sz = sdpa_to_fx[blkno]
            if sz > 0:
                if not (1 <= i_1 <= sz and 1 <= j_1 <= sz):
                    raise ValueError(f"SDPA entry ({i_1},{j_1}) out of range for block size {sz}")
                r, c = (i_1 - 1, j_1 - 1) if i_1 <= j_1 else (j_1 - 1, i_1 - 1)
                M = F_mats[matno][start_fx]
                M[r][c] += val
                if r != c:
                    M[c][r] += val
            else:
                d = -sz
                if i_1 != j_1 or not (1 <= i_1 <= d):
                    raise ValueError(f"SDPA diagonal block {blkno} (size {sz}) got off-diagonal/invalid ({i_1},{j_1})")
                F_mats[matno][start_fx + i_1 - 1][0][0] += val

    # Exact canonical sign mapping: C = -F_0, A_i = F_{i+1}, b = c
    C_blocks = [
        [[-v for v in row] for row in F_mats[0][j]]
        for j in range(k_fx)
    ]
    A_blocks = [F_mats[i + 1] for i in range(m)]

    return ParsedSDPA(
        name=os.path.basename(path),
        m=m,
        raw_block_struct=raw_block_struct,
        block_orders=block_orders,
        A_blocks=A_blocks,
        b=b_vec,
        C_blocks=C_blocks,
        comments=comments,
    )


# =============================================================================
# Conic Benchmark Format (.cbf / .cbf.gz, v1-v4) Exact-Rational Reader (CBLIB)
# =============================================================================

_CBF_KEYWORDS = {
    "VER", "OBJSENSE", "VAR", "INT", "CON", "PSDVAR", "PSDCON",
    "OBJACOORD", "OBJFCOORD", "OBJBCOORD",
    "ACOORD", "BCOORD", "FCOORD", "HCOORD", "DCOORD",
    "POWCONES", "POWSTARCONES",
}


def _norm_cbf_domain(tok: str) -> str:
    t = tok.strip().upper()
    if t == "QUAD":
        return "Q"
    if t == "RQUAD":
        return "QR"
    return t


@dataclass
class ParsedCBF:
    """Exact-rational representation of a Conic Benchmark Format (.cbf) model."""
    name: str
    version: int
    sense: str               # "min" or "max"
    n_vars: int
    var_cones: list          # list of (domain_str, dim) tuples
    int_vars: set            # set of integer variable indices
    n_cons: int
    con_cones: list          # list of (domain_str, dim) tuples
    psd_vars: list           # list of PSD variable matrix orders
    psd_cons: list           # list of PSD constraint matrix orders
    obj_a: dict              # j -> Fraction
    obj_f: dict              # (k, r, c) with r >= c -> Fraction
    obj_b: Fraction          # objective constant term
    a_coord: dict            # (i, j) -> Fraction
    b_coord: dict            # i -> Fraction
    f_coord: dict            # (i, k, r, c) with r >= c -> Fraction
    h_coord: dict            # (l, j, r, c) with r >= c -> Fraction
    d_coord: dict            # (l, r, c) with r >= c -> Fraction

    @property
    def sense_sign(self) -> int:
        return 1 if self.sense == "min" else -1

    @property
    def problem_class(self) -> str:
        all_doms = {d for d, _ in self.var_cones} | {d for d, _ in self.con_cones}
        supported = {"F", "L+", "L-", "L=", "Q", "QR"}
        if not all_doms.issubset(supported):
            return "unsupported"
        if self.psd_vars or self.psd_cons:
            return "sdp"
        if "Q" in all_doms or "QR" in all_doms:
            return "socp"
        return "lp"


def read_cbf(path: str) -> ParsedCBF:
    """
    Parse a Conic Benchmark Format (`.cbf` or `.cbf.gz`, versions 1-4) file into an
    exact rational `ParsedCBF` with ZERO float64 rounding loss.
    """
    with _open_text(path) as f:
        lines = []
        for raw in f:
            s = raw.split("#", 1)[0].strip()
            if s:
                lines.append(s)

    version = 3
    sense = "min"
    n_vars = 0
    var_cones = []
    int_vars = set()
    n_cons = 0
    con_cones = []
    psd_vars = []
    psd_cons = []
    obj_a = {}
    obj_f = {}
    obj_b = Fraction(0)
    a_coord = {}
    b_coord = {}
    f_coord = {}
    h_coord = {}
    d_coord = {}

    idx = 0
    n_lines = len(lines)

    def read_tokens(count: int) -> list:
        nonlocal idx
        out = []
        while len(out) < count:
            if idx >= n_lines:
                raise ValueError(f"Unexpected EOF in CBF file {path}")
            out.extend(lines[idx].split())
            idx += 1
        return out

    while idx < n_lines:
        toks = lines[idx].split()
        head = toks[0].upper()
        rest = toks[1:]
        idx += 1

        if head == "VER":
            ver_tok = rest[0] if rest else read_tokens(1)[0]
            version = int(ver_tok)
        elif head == "OBJSENSE":
            s_tok = (rest[0] if rest else read_tokens(1)[0]).upper()
            sense = "max" if s_tok.startswith("MAX") else "min"
        elif head == "VAR":
            hdr = rest if len(rest) >= 2 else read_tokens(2)
            n_vars = int(hdr[0])
            n_k = int(hdr[1])
            for _ in range(n_k):
                if idx >= n_lines:
                    raise ValueError(f"Truncated VAR section in {path}")
                ct = lines[idx].split()
                idx += 1
                var_cones.append((_norm_cbf_domain(ct[0]), int(ct[1])))
        elif head == "INT":
            cnt = int(rest[0]) if rest else int(read_tokens(1)[0])
            if cnt > 0:
                iv = read_tokens(cnt)
                int_vars.update(int(v) for v in iv)
        elif head == "CON":
            hdr = rest if len(rest) >= 2 else read_tokens(2)
            n_cons = int(hdr[0])
            n_k = int(hdr[1])
            for _ in range(n_k):
                if idx >= n_lines:
                    raise ValueError(f"Truncated CON section in {path}")
                ct = lines[idx].split()
                idx += 1
                con_cones.append((_norm_cbf_domain(ct[0]), int(ct[1])))
        elif head == "PSDVAR":
            cnt = int(rest[0]) if rest else int(read_tokens(1)[0])
            if cnt > 0:
                pv = read_tokens(cnt)
                psd_vars.extend(int(v) for v in pv)
        elif head == "PSDCON":
            cnt = int(rest[0]) if rest else int(read_tokens(1)[0])
            if cnt > 0:
                pc = read_tokens(cnt)
                psd_cons.extend(int(v) for v in pc)
        elif head == "OBJBCOORD":
            val_tok = rest[0] if rest else read_tokens(1)[0]
            obj_b += parse_exact_fraction(val_tok)
        elif head == "OBJACOORD":
            nnz = int(rest[0]) if rest else int(read_tokens(1)[0])
            for _ in range(nnz):
                et = lines[idx].split()
                idx += 1
                j = int(et[0])
                v = parse_exact_fraction(et[1])
                if v != 0:
                    obj_a[j] = obj_a.get(j, Fraction(0)) + v
        elif head == "OBJFCOORD":
            nnz = int(rest[0]) if rest else int(read_tokens(1)[0])
            for _ in range(nnz):
                et = lines[idx].split()
                idx += 1
                k, r, c = int(et[0]), int(et[1]), int(et[2])
                if r < c:
                    r, c = c, r
                v = parse_exact_fraction(et[3])
                if v != 0:
                    key = (k, r, c)
                    obj_f[key] = obj_f.get(key, Fraction(0)) + v
        elif head == "ACOORD":
            nnz = int(rest[0]) if rest else int(read_tokens(1)[0])
            for _ in range(nnz):
                et = lines[idx].split()
                idx += 1
                i, j = int(et[0]), int(et[1])
                v = parse_exact_fraction(et[2])
                if v != 0:
                    key = (i, j)
                    a_coord[key] = a_coord.get(key, Fraction(0)) + v
        elif head == "BCOORD":
            nnz = int(rest[0]) if rest else int(read_tokens(1)[0])
            for _ in range(nnz):
                et = lines[idx].split()
                idx += 1
                i = int(et[0])
                v = parse_exact_fraction(et[1])
                if v != 0:
                    b_coord[i] = b_coord.get(i, Fraction(0)) + v
        elif head == "FCOORD":
            nnz = int(rest[0]) if rest else int(read_tokens(1)[0])
            for _ in range(nnz):
                et = lines[idx].split()
                idx += 1
                i, k, r, c = int(et[0]), int(et[1]), int(et[2]), int(et[3])
                if r < c:
                    r, c = c, r
                v = parse_exact_fraction(et[4])
                if v != 0:
                    key = (i, k, r, c)
                    f_coord[key] = f_coord.get(key, Fraction(0)) + v
        elif head == "HCOORD":
            nnz = int(rest[0]) if rest else int(read_tokens(1)[0])
            for _ in range(nnz):
                et = lines[idx].split()
                idx += 1
                l, j, r, c = int(et[0]), int(et[1]), int(et[2]), int(et[3])
                if r < c:
                    r, c = c, r
                v = parse_exact_fraction(et[4])
                if v != 0:
                    key = (l, j, r, c)
                    h_coord[key] = h_coord.get(key, Fraction(0)) + v
        elif head == "DCOORD":
            nnz = int(rest[0]) if rest else int(read_tokens(1)[0])
            for _ in range(nnz):
                et = lines[idx].split()
                idx += 1
                l, r, c = int(et[0]), int(et[1]), int(et[2])
                if r < c:
                    r, c = c, r
                v = parse_exact_fraction(et[3])
                if v != 0:
                    key = (l, r, c)
                    d_coord[key] = d_coord.get(key, Fraction(0)) + v
        elif head in ("POWCONES", "POWSTARCONES"):
            # Skip power cone exponent table while keeping parser resilient
            hdr = rest if len(rest) >= 2 else read_tokens(2)
            n_exp = int(hdr[1])
            read_tokens(n_exp)
        else:
            raise ValueError(f"Unknown CBF section keyword {head!r} in {path}")

    return ParsedCBF(
        name=os.path.basename(path),
        version=version,
        sense=sense,
        n_vars=n_vars,
        var_cones=var_cones,
        int_vars=int_vars,
        n_cons=n_cons,
        con_cones=con_cones,
        psd_vars=psd_vars,
        psd_cons=psd_cons,
        obj_a=obj_a,
        obj_f=obj_f,
        obj_b=obj_b,
        a_coord=a_coord,
        b_coord=b_coord,
        f_coord=f_coord,
        h_coord=h_coord,
        d_coord=d_coord,
    )


def canonicalize_cbf_to_lp(cbf: ParsedCBF, prune_redundant: bool = True) -> BoundedFormSparseLP:
    """Convert a pure-linear `ParsedCBF` directly into exact native `BoundedFormSparseLP`."""
    if cbf.problem_class != "lp":
        raise ValueError(f"CBF model {cbf.name} is class '{cbf.problem_class}', not pure LP")

    var_names = [f"x{j}" for j in range(cbf.n_vars)]
    lb = {}
    ub = {}
    pos = 0
    for dom, dim in cbf.var_cones:
        for _ in range(dim):
            v = var_names[pos]
            if dom == "F":
                lb[v], ub[v] = None, None
            elif dom == "L+":
                lb[v], ub[v] = Fraction(0), None
            elif dom == "L-":
                lb[v], ub[v] = None, Fraction(0)
            elif dom == "L=":
                lb[v], ub[v] = Fraction(0), Fraction(0)
            else:
                raise ValueError(f"Unsupported LP variable cone domain: {dom}")
            pos += 1

    obj_coeffs = {var_names[j]: cbf.obj_a.get(j, Fraction(0)) for j in range(cbf.n_vars)}
    row_names = []
    row_types = {}
    rhs = {}
    row_idx_to_name = {}
    pos = 0
    for dom, dim in cbf.con_cones:
        for _ in range(dim):
            i = pos
            pos += 1
            if dom == "F":
                continue
            rn = f"c{i}"
            row_names.append(rn)
            row_idx_to_name[i] = rn
            # CBF: A_i x + b_i in dom  =>  A_i x {=, >=, <=} -b_i
            rhs[rn] = -cbf.b_coord.get(i, Fraction(0))
            if dom == "L=":
                row_types[rn] = "E"
            elif dom == "L+":
                row_types[rn] = "G"
            elif dom == "L-":
                row_types[rn] = "L"
            else:
                raise ValueError(f"Unsupported LP constraint cone domain: {dom}")

    A_entries = {}
    for (i, j), val in cbf.a_coord.items():
        if val != 0 and i in row_idx_to_name:
            A_entries[(row_idx_to_name[i], var_names[j])] = val

    model = ParsedModel(
        name=cbf.name,
        sense=cbf.sense,
        var_names=var_names,
        row_names=row_names,
        row_types=row_types,
        obj_coeffs=obj_coeffs,
        obj_const=cbf.obj_b,
        A_entries=A_entries,
        rhs=rhs,
        ranges={},
        lb=lb,
        ub=ub,
        integrality={var_names[j] for j in cbf.int_vars},
    )
    return canonicalize_to_bounded_form(model, prune_redundant=prune_redundant)


@dataclass
class StandardFormSOCP:
    """
    Exact standard-form SOCP for `solve_socp` / `solve_socp_multiscale`:
      min  c^T z   s.t.   A z = b,   z in R_+^{n_lin} x prod Q_{cone_dims[q]}
    Uses exact zero-square-root rational bijection for rotated cones QR:
      z0 = (t + w1)/2,  z1 = t - w1,  u = w[2:]   <=>   2*z0*z1 >= ||u||^2, z0,z1 >= 0.
    """
    name: str
    m: int
    n: int
    n_lin: int
    cone_dims: list          # list of Lorentz cone dimensions (>= 2)
    a_rows: list
    a_cols: list
    a_vals: list             # exact Fraction list
    b: list                  # m Fraction values
    c: list                  # n Fraction values (minimization-scaled)
    sense_sign: int          # +1 for min, -1 for max
    obj_shift: Fraction      # original_obj = sense_sign * (std_obj + obj_shift)
    n_orig_vars: int
    var_map: list            # list of length n_orig_vars: (Fraction_shift, [(std_col, Fraction_coeff), ...])


def canonicalize_cbf_to_socp(cbf: ParsedCBF) -> StandardFormSOCP:
    """
    Convert any LP/SOCP `ParsedCBF` (supporting F, L+, L-, L=, Q, and rotated QR cones
    in both VAR and CON) into exact standard-form SOCP with ZERO square roots and ZERO float64.
    Free (`F`) variables are eliminated exactly via sparse rational Gaussian elimination to
    preserve dual Slater interiority and avoid `x = x+ - x-` degeneracy!
    """
    if cbf.psd_vars or cbf.psd_cons:
        raise ValueError(f"CBF model {cbf.name} contains PSD variables/constraints; use canonicalize_cbf_to_sdp")
    if cbf.problem_class == "unsupported":
        raise NotImplementedError(f"CBF model {cbf.name} uses unsupported cone domains (e.g. EXP/POW)")

    sense_sign = cbf.sense_sign
    obj_shift = cbf.obj_b * sense_sign

    n_lin = 0
    cone_dims = []
    free_vars = []  # original indices of F variables

    def alloc_lin():
        nonlocal n_lin
        ref = ("lin", n_lin)
        n_lin += 1
        return ref

    def alloc_cone(dim: int):
        q_idx = len(cone_dims)
        cone_dims.append(dim)
        return q_idx

    # Step 1: Map original VAR indices to symbolic (free / lin / cone) references
    sym_var_map = [[] for _ in range(cbf.n_vars)]
    pos = 0
    for dom, dim in cbf.var_cones:
        if dom == "L+":
            for r in range(dim):
                sym_var_map[pos + r] = [(alloc_lin(), Fraction(1))]
        elif dom == "L-":
            for r in range(dim):
                sym_var_map[pos + r] = [(alloc_lin(), Fraction(-1))]
        elif dom == "L=":
            for r in range(dim):
                sym_var_map[pos + r] = []
        elif dom == "F":
            for r in range(dim):
                j = pos + r
                f_idx = len(free_vars)
                free_vars.append(j)
                sym_var_map[j] = [(("free", f_idx), Fraction(1))]
        elif dom == "Q":
            if dim == 1:
                sym_var_map[pos] = [(alloc_lin(), Fraction(1))]
            else:
                q_idx = alloc_cone(dim)
                for r in range(dim):
                    sym_var_map[pos + r] = [(("cone", q_idx, r), Fraction(1))]
        elif dom == "QR":
            if dim == 2:
                # 2*z0*z1 >= 0, z0>=0, z1>=0  <=>  z0>=0, z1>=0
                sym_var_map[pos] = [(alloc_lin(), Fraction(1))]
                sym_var_map[pos + 1] = [(alloc_lin(), Fraction(1))]
            elif dim >= 3:
                # Exact zero-sqrt bijection: z0 = (t+w1)/2, z1 = t-w1, u = w[2:]
                q_idx = alloc_cone(dim)
                sym_var_map[pos] = [(("cone", q_idx, 0), Fraction(1, 2)), (("cone", q_idx, 1), Fraction(1, 2))]
                sym_var_map[pos + 1] = [(("cone", q_idx, 0), Fraction(1)), (("cone", q_idx, 1), Fraction(-1))]
                for r in range(2, dim):
                    sym_var_map[pos + r] = [(("cone", q_idx, r), Fraction(1))]
            else:
                raise ValueError(f"Invalid QR cone dimension: {dim}")
        else:
            raise NotImplementedError(f"Unsupported CBF variable cone domain: {dom}")
        pos += dim

    # Group A entries by constraint row
    rows_by_con = [[] for _ in range(cbf.n_cons)]
    for (i, j), val in cbf.a_coord.items():
        if val != 0:
            rows_by_con[i].append((j, val))

    # Step 2: Build equality rows from CON (A_i x + b_i in dom)
    sym_rows = []
    b_list = []

    def build_base_row(i: int) -> dict:
        rd = {}
        for j, a_val in rows_by_con[i]:
            for ref, coef in sym_var_map[j]:
                nv = rd.get(ref, Fraction(0)) + a_val * coef
                if nv == 0:
                    rd.pop(ref, None)
                else:
                    rd[ref] = nv
        return rd

    pos = 0
    for dom, dim in cbf.con_cones:
        if dom == "F":
            pos += dim
            continue
        if dom == "L=":
            for r in range(dim):
                i = pos + r
                rd = build_base_row(i)
                rhs_val = -cbf.b_coord.get(i, Fraction(0))
                if not rd and rhs_val == 0:
                    continue
                sym_rows.append(rd)
                b_list.append(rhs_val)
        elif dom == "L+":
            for r in range(dim):
                i = pos + r
                rd = build_base_row(i)
                s_ref = alloc_lin()
                rd[s_ref] = Fraction(-1)
                sym_rows.append(rd)
                b_list.append(-cbf.b_coord.get(i, Fraction(0)))
        elif dom == "L-":
            for r in range(dim):
                i = pos + r
                rd = build_base_row(i)
                s_ref = alloc_lin()
                rd[s_ref] = Fraction(1)
                sym_rows.append(rd)
                b_list.append(-cbf.b_coord.get(i, Fraction(0)))
        elif dom == "Q":
            if dim == 1:
                i = pos
                rd = build_base_row(i)
                rd[alloc_lin()] = Fraction(-1)
                sym_rows.append(rd)
                b_list.append(-cbf.b_coord.get(i, Fraction(0)))
            else:
                q_idx = alloc_cone(dim)
                for r in range(dim):
                    i = pos + r
                    rd = build_base_row(i)
                    rd[("cone", q_idx, r)] = Fraction(-1)
                    sym_rows.append(rd)
                    b_list.append(-cbf.b_coord.get(i, Fraction(0)))
        elif dom == "QR":
            if dim == 2:
                for r in range(2):
                    i = pos + r
                    rd = build_base_row(i)
                    rd[alloc_lin()] = Fraction(-1)
                    sym_rows.append(rd)
                    b_list.append(-cbf.b_coord.get(i, Fraction(0)))
            elif dim >= 3:
                q_idx = alloc_cone(dim)
                # Row 0: A_{i0} x - (t + w1)/2 = -b_{i0}
                rd0 = build_base_row(pos)
                rd0[("cone", q_idx, 0)] = Fraction(-1, 2)
                rd0[("cone", q_idx, 1)] = Fraction(-1, 2)
                sym_rows.append(rd0)
                b_list.append(-cbf.b_coord.get(pos, Fraction(0)))
                # Row 1: A_{i1} x - t + w1 = -b_{i1}
                rd1 = build_base_row(pos + 1)
                rd1[("cone", q_idx, 0)] = Fraction(-1)
                rd1[("cone", q_idx, 1)] = Fraction(1)
                sym_rows.append(rd1)
                b_list.append(-cbf.b_coord.get(pos + 1, Fraction(0)))
                # Rows 2..dim-1: A_{ir} x - w_r = -b_{ir}
                for r in range(2, dim):
                    i = pos + r
                    rdr = build_base_row(i)
                    rdr[("cone", q_idx, r)] = Fraction(-1)
                    sym_rows.append(rdr)
                    b_list.append(-cbf.b_coord.get(i, Fraction(0)))
            else:
                raise ValueError(f"Invalid QR constraint cone dimension: {dim}")
        else:
            raise NotImplementedError(f"Unsupported CBF constraint cone domain: {dom}")
        pos += dim

    # Step 2.5: Exact sparse rational Gaussian elimination of free (`F`) variables!
    # Preserves dual Slater interiority and avoids degenerate x = x+ - x- splitting.
    sym_obj = {}
    for j, val in cbf.obj_a.items():
        if val != 0:
            sc = val * sense_sign
            for ref, coef in sym_var_map[j]:
                nv = sym_obj.get(ref, Fraction(0)) + sc * coef
                if nv == 0:
                    sym_obj.pop(ref, None)
                else:
                    sym_obj[ref] = nv

    free_expr = {}  # ("free", f_idx) -> (const_shift, {non_free_ref: coeff})
    if free_vars:
        m_cur = len(sym_rows)
        used_rows = set()
        pivot_list = []  # (f_ref, row_idx)
        for f_idx in range(len(free_vars)):
            f_ref = ("free", f_idx)
            # Pick shortest unused row containing f_ref (Markowitz minimum fill-in)
            piv_r = None
            best_len = None
            for r_idx in range(m_cur):
                if r_idx in used_rows:
                    continue
                if f_ref in sym_rows[r_idx]:
                    rlen = len(sym_rows[r_idx])
                    if best_len is None or rlen < best_len:
                        best_len = rlen
                        piv_r = r_idx
            if piv_r is None:
                continue
            used_rows.add(piv_r)
            pivot_list.append((f_ref, piv_r))
            piv_val = sym_rows[piv_r][f_ref]
            if piv_val != 1:
                inv_p = Fraction(1) / piv_val
                sym_rows[piv_r] = {k: v * inv_p for k, v in sym_rows[piv_r].items()}
                b_list[piv_r] *= inv_p
            pr = sym_rows[piv_r]
            pb = b_list[piv_r]
            # Eliminate f_ref from ALL other rows (Jordan elimination -> direct RREF!)
            for r_idx in range(m_cur):
                if r_idx == piv_r:
                    continue
                rd = sym_rows[r_idx]
                fac = rd.get(f_ref, Fraction(0))
                if fac != 0:
                    for k, v in pr.items():
                        nv = rd.get(k, Fraction(0)) - fac * v
                        if nv == 0:
                            rd.pop(k, None)
                        else:
                            rd[k] = nv
                    b_list[r_idx] -= fac * pb

        # Any remaining un-eliminated free variables have no constraints left;
        # fix at 0 if zero reduced cost, else fall back to nonnegative split
        unelim_refs = {("free", fi) for fi in range(len(free_vars))} - {fr for fr, _ in pivot_list}
        fallback_split = {}
        for f_ref, piv_r in pivot_list:
            # f_ref = b_list[piv_r] - sum_{k != f_ref} pr[k] * k
            pr = sym_rows[piv_r]
            rhs_p = b_list[piv_r]
            c_f = sym_obj.pop(f_ref, Fraction(0))
            if c_f != 0:
                obj_shift += c_f * rhs_p
                for k, v in pr.items():
                    if k == f_ref:
                        continue
                    nv = sym_obj.get(k, Fraction(0)) - c_f * v
                    if nv == 0:
                        sym_obj.pop(k, None)
                    else:
                        sym_obj[k] = nv

        for u_ref in sorted(unelim_refs):
            if sym_obj.get(u_ref, Fraction(0)) != 0:
                p_ref = alloc_lin()
                m_ref = alloc_lin()
                fallback_split[u_ref] = [(p_ref, Fraction(1)), (m_ref, Fraction(-1))]
                cu = sym_obj.pop(u_ref)
                sym_obj[p_ref] = sym_obj.get(p_ref, Fraction(0)) + cu
                sym_obj[m_ref] = sym_obj.get(m_ref, Fraction(0)) - cu
            else:
                fallback_split[u_ref] = []

        for f_ref, piv_r in pivot_list:
            pr = sym_rows[piv_r]
            rhs_p = b_list[piv_r]
            terms = {}
            for k, v in pr.items():
                if k == f_ref:
                    continue
                if k in fallback_split:
                    for sk, sc in fallback_split[k]:
                        nv = terms.get(sk, Fraction(0)) - v * sc
                        if nv == 0:
                            terms.pop(sk, None)
                        else:
                            terms[sk] = nv
                else:
                    terms[k] = terms.get(k, Fraction(0)) - v
            free_expr[f_ref] = (rhs_p, terms)

        for u_ref, split_terms in fallback_split.items():
            free_expr[u_ref] = (Fraction(0), {k: c for k, c in split_terms})

        # Keep only non-pivot rows (all free variables are now completely absent from them!)
        new_rows, new_b = [], []
        for r_idx in range(m_cur):
            if r_idx in used_rows:
                continue
            rd = sym_rows[r_idx]
            if not rd and b_list[r_idx] == 0:
                continue
            new_rows.append(rd)
            new_b.append(b_list[r_idx])
        sym_rows, b_list = new_rows, new_b

    # Step 3: Finalize integer column indices (n_lin linear cols first, then cone blocks)
    cone_offsets = []
    cur = n_lin
    for d in cone_dims:
        cone_offsets.append(cur)
        cur += d
    n_tot = cur

    def resolve_ref(ref) -> int:
        if ref[0] == "lin":
            return ref[1]
        return cone_offsets[ref[1]] + ref[2]

    var_map = []
    for entries in sym_var_map:
        if len(entries) == 1 and entries[0][0][0] == "free":
            sh, terms = free_expr[entries[0][0]]
            var_map.append((sh, [(resolve_ref(ref), coef) for ref, coef in terms.items()]))
        else:
            var_map.append((Fraction(0), [(resolve_ref(ref), coef) for ref, coef in entries]))

    c_std = [Fraction(0)] * n_tot
    for ref, val in sym_obj.items():
        if val != 0:
            c_std[resolve_ref(ref)] += val

    a_rows, a_cols, a_vals = [], [], []
    for r_idx, rd in enumerate(sym_rows):
        for ref, val in rd.items():
            if val != 0:
                a_rows.append(r_idx)
                a_cols.append(resolve_ref(ref))
                a_vals.append(val)

    return StandardFormSOCP(
        name=cbf.name,
        m=len(sym_rows),
        n=n_tot,
        n_lin=n_lin,
        cone_dims=cone_dims,
        a_rows=a_rows,
        a_cols=a_cols,
        a_vals=a_vals,
        b=b_list,
        c=c_std,
        sense_sign=sense_sign,
        obj_shift=obj_shift,
        n_orig_vars=cbf.n_vars,
        var_map=var_map,
    )


def recover_cbf_socp_solution(std_socp: StandardFormSOCP, x_std: list) -> list:
    """Recover exact original CBF scalar variables x from standard-form SOCP solution x_std."""
    x_orig = []
    for shift, entries in std_socp.var_map:
        val = shift
        for col, coef in entries:
            val += coef * x_std[col]
        x_orig.append(val)
    return x_orig


@dataclass
class CanonicalSDP:
    """
    Exact canonical SDP mapped from a `.cbf` file into FacetEx SDP form:
      min  sum_j <C_j, X_j>   s.t.   sum_j <A_{i,j}, X_j> = b_i,   X_j >= 0

    - If `is_lmi_dual == False` (Primal `PSDVAR` form):
        original_cbf_obj = sense_sign * (facetex_primal_obj + obj_shift)
    - If `is_lmi_dual == True` (Dual/LMI `PSDCON` form):
        z = -y_facetex,  x_cbf = lmi_x0 + lmi_null @ z,
        original_cbf_obj = sense_sign * (-facetex_dual_bound + obj_shift)
    """
    name: str
    m: int
    block_orders: list
    A_blocks: list
    b: list
    C_blocks: list
    sense_sign: int
    obj_shift: Fraction
    is_lmi_dual: bool = False
    lmi_x0: list = field(default_factory=list)
    lmi_null: list = field(default_factory=list)


def canonicalize_cbf_to_sdp(cbf: ParsedCBF) -> CanonicalSDP:
    """
    Convert a Semidefinite `ParsedCBF` (either primal `PSDVAR` form or dual/LMI `PSDCON` form)
    into exact rational FacetEx canonical SDP form with ZERO float64 rounding loss.
    """
    all_doms = {d for d, _ in cbf.var_cones} | {d for d, _ in cbf.con_cones}
    if not all_doms.issubset({"F", "L+", "L-", "L="}):
        raise NotImplementedError(
            f"CBF SDP model {cbf.name} mixes PSD with non-linear scalar cones {sorted(all_doms - {'F', 'L+', 'L-', 'L='})}"
        )
    if cbf.psd_vars and cbf.psd_cons:
        raise NotImplementedError(
            f"CBF model {cbf.name} mixes both PSDVAR and PSDCON simultaneously"
        )

    sense_sign = cbf.sense_sign
    obj_shift = cbf.obj_b * sense_sign

    # --- Case 1: Primal PSDVAR form ---
    if cbf.psd_vars:
        block_orders = list(cbf.psd_vars)
        scalar_var_map = [[] for _ in range(cbf.n_vars)]
        pos = 0
        for dom, dim in cbf.var_cones:
            for r in range(dim):
                j = pos + r
                if dom == "L+":
                    blk = len(block_orders)
                    block_orders.append(1)
                    scalar_var_map[j] = [(blk, Fraction(1))]
                elif dom == "L-":
                    blk = len(block_orders)
                    block_orders.append(1)
                    scalar_var_map[j] = [(blk, Fraction(-1))]
                elif dom == "L=":
                    scalar_var_map[j] = []
                elif dom == "F":
                    bp = len(block_orders)
                    block_orders.append(1)
                    bm = len(block_orders)
                    block_orders.append(1)
                    scalar_var_map[j] = [(bp, Fraction(1)), (bm, Fraction(-1))]
            pos += dim

        # Allocate 1x1 slack blocks for L+/L- constraints
        active_rows = []  # list of (con_idx, slack_blk_or_None, slack_sign)
        pos = 0
        for dom, dim in cbf.con_cones:
            for r in range(dim):
                i = pos + r
                if dom == "F":
                    continue
                elif dom == "L=":
                    active_rows.append((i, None, Fraction(0)))
                elif dom == "L+":
                    blk = len(block_orders)
                    block_orders.append(1)
                    active_rows.append((i, blk, Fraction(-1)))
                elif dom == "L-":
                    blk = len(block_orders)
                    block_orders.append(1)
                    active_rows.append((i, blk, Fraction(1)))
            pos += dim

        k_tot = len(block_orders)
        m_tot = len(active_rows)
        con_to_row = {ci: r_idx for r_idx, (ci, _, _) in enumerate(active_rows)}

        def _zero_blks():
            return [[[Fraction(0)] * d for _ in range(d)] for d in block_orders]

        C_blocks = _zero_blks()
        for (k, r, c), val in cbf.obj_f.items():
            sv = val * sense_sign
            C_blocks[k][r][c] += sv
            if r != c:
                C_blocks[k][c][r] += sv
        for j, val in cbf.obj_a.items():
            sv = val * sense_sign
            for blk, coef in scalar_var_map[j]:
                C_blocks[blk][0][0] += sv * coef

        A_blocks = [_zero_blks() for _ in range(m_tot)]
        b_vec = [Fraction(0)] * m_tot
        for r_idx, (ci, s_blk, s_sgn) in enumerate(active_rows):
            b_vec[r_idx] = -cbf.b_coord.get(ci, Fraction(0))
            if s_blk is not None:
                A_blocks[r_idx][s_blk][0][0] = s_sgn

        for (ci, k, r, c), val in cbf.f_coord.items():
            if ci in con_to_row and val != 0:
                ri = con_to_row[ci]
                A_blocks[ri][k][r][c] += val
                if r != c:
                    A_blocks[ri][k][c][r] += val

        for (ci, j), val in cbf.a_coord.items():
            if ci in con_to_row and val != 0:
                ri = con_to_row[ci]
                for blk, coef in scalar_var_map[j]:
                    A_blocks[ri][blk][0][0] += val * coef

        return CanonicalSDP(
            name=cbf.name,
            m=m_tot,
            block_orders=block_orders,
            A_blocks=A_blocks,
            b=b_vec,
            C_blocks=C_blocks,
            sense_sign=sense_sign,
            obj_shift=obj_shift,
            is_lmi_dual=False,
        )

    # --- Case 2: Dual / LMI PSDCON form ---
    if not cbf.psd_cons:
        raise ValueError(f"CBF model {cbf.name} has neither PSDVAR nor PSDCON")

    from .sdp_exact import _solve_linear_exact

    # Identify scalar variable domains & build equality constraints (L= vars & L= cons)
    var_doms = []
    for dom, dim in cbf.var_cones:
        var_doms.extend([dom] * dim)

    eq_A = []
    eq_b = []
    ineq_1x1 = []  # list of (coeffs_dict: j->Fraction, const: Fraction) representing sum c_j x_j + const >= 0

    for j, dom in enumerate(var_doms):
        if dom == "L=":
            row = [Fraction(0)] * cbf.n_vars
            row[j] = Fraction(1)
            eq_A.append(row)
            eq_b.append(Fraction(0))
        elif dom == "L+":
            ineq_1x1.append(({j: Fraction(1)}, Fraction(0)))
        elif dom == "L-":
            ineq_1x1.append(({j: Fraction(-1)}, Fraction(0)))

    rows_by_con = [[] for _ in range(cbf.n_cons)]
    for (i, j), val in cbf.a_coord.items():
        if val != 0:
            rows_by_con[i].append((j, val))

    pos = 0
    for dom, dim in cbf.con_cones:
        for r in range(dim):
            i = pos + r
            bi = cbf.b_coord.get(i, Fraction(0))
            if dom == "F":
                continue
            elif dom == "L=":
                row = [Fraction(0)] * cbf.n_vars
                for j, v in rows_by_con[i]:
                    row[j] += v
                eq_A.append(row)
                eq_b.append(-bi)
            elif dom == "L+":
                cd = {}
                for j, v in rows_by_con[i]:
                    cd[j] = cd.get(j, Fraction(0)) + v
                ineq_1x1.append((cd, bi))
            elif dom == "L-":
                cd = {}
                for j, v in rows_by_con[i]:
                    cd[j] = cd.get(j, Fraction(0)) - v
                ineq_1x1.append((cd, -bi))
        pos += dim

    if eq_A:
        x0, null_basis = _solve_linear_exact(eq_A, eq_b)
        if x0 is None:
            raise ValueError(f"CBF LMI model {cbf.name} has inconsistent scalar equality constraints")
    else:
        x0 = [Fraction(0)] * cbf.n_vars
        null_basis = [
            [Fraction(1 if j == k else 0) for j in range(cbf.n_vars)]
            for k in range(cbf.n_vars)
        ]

    m_red = len(null_basis)
    # Transform objective: min (sense_sign * obj_a)^T (x0 + sum z_k null_basis[k]) + obj_shift
    lmi_obj_shift = obj_shift
    for j, val in cbf.obj_a.items():
        lmi_obj_shift += sense_sign * val * x0[j]

    b_vec = [Fraction(0)] * m_red
    for k in range(m_red):
        acc = Fraction(0)
        nk = null_basis[k]
        for j, val in cbf.obj_a.items():
            if nk[j] != 0:
                acc += sense_sign * val * nk[j]
        b_vec[k] = acc

    block_orders = list(cbf.psd_cons) + [1] * len(ineq_1x1)
    k_tot = len(block_orders)

    def _zero_blks():
        return [[[Fraction(0)] * d for _ in range(d)] for d in block_orders]

    C_blocks = _zero_blks()
    A_blocks = [_zero_blks() for _ in range(m_red)]

    # Populate D_l -> C_blocks[l]
    for (l, r, c), val in cbf.d_coord.items():
        C_blocks[l][r][c] += val
        if r != c:
            C_blocks[l][c][r] += val

    # Populate H_{l,j} into C_blocks (via x0) and A_blocks (via null_basis)
    for (l, j, r, c), val in cbf.h_coord.items():
        if val == 0:
            continue
        if x0[j] != 0:
            dx = val * x0[j]
            C_blocks[l][r][c] += dx
            if r != c:
                C_blocks[l][c][r] += dx
        for k in range(m_red):
            nkj = null_basis[k][j]
            if nkj != 0:
                hv = val * nkj
                A_blocks[k][l][r][c] += hv
                if r != c:
                    A_blocks[k][l][c][r] += hv

    # Populate 1x1 scalar inequality blocks
    base_1x1 = len(cbf.psd_cons)
    for idx_in, (cd, cnst) in enumerate(ineq_1x1):
        blk = base_1x1 + idx_in
        cval = cnst
        for j, v in cd.items():
            if x0[j] != 0:
                cval += v * x0[j]
        C_blocks[blk][0][0] = cval
        for k in range(m_red):
            nk = null_basis[k]
            aval = Fraction(0)
            for j, v in cd.items():
                if nk[j] != 0:
                    aval += v * nk[j]
            A_blocks[k][blk][0][0] = aval

    return CanonicalSDP(
        name=cbf.name,
        m=m_red,
        block_orders=block_orders,
        A_blocks=A_blocks,
        b=b_vec,
        C_blocks=C_blocks,
        sense_sign=sense_sign,
        obj_shift=lmi_obj_shift,
        is_lmi_dual=True,
        lmi_x0=x0,
        lmi_null=null_basis,
    )
