"""
Exact-Rational Industry File Format Readers for FacetEx:
  - MPS  (.mps): Standard fixed/free-format LP & MIP models (Netlib / MIPLIB)
  - QPS  (.qps): Standard MPS + QUADOBJ symmetric Hessian for convex QP / PSD-LCP
  - LP   (.lp) : Human-readable CPLEX LP format (Minimize/Maximize, Subject To, Bounds, Generals)

CRITICAL DESIGN PRINCIPLE:
  Every numeric token is parsed directly via `fractions.Fraction(token)` (exact decimal
  rational arithmetic) — NEVER converted through IEEE-754 float64! Thus multi-scale
  coefficients like `1e-60` or `0.1234567890123456789` are preserved with ZERO rounding loss.
"""
from dataclasses import dataclass, field
from fractions import Fraction
import re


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

    with open(path, "r", encoding="utf-8", errors="replace") as f:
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
                elif head in ("OBJSENSE", "ROWS", "COLUMNS", "RHS", "RANGES", "BOUNDS", "QUADOBJ", "QMATRIX", "ENDATA"):
                    section = head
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
                    if rname in row_types:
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

            elif section in ("QUADOBJ", "QMATRIX"):
                v1, v2, val = toks[0], toks[1], parse_exact_fraction(toks[2])
                ensure_var(v1)
                ensure_var(v2)
                quad_obj[(v1, v2)] = quad_obj.get((v1, v2), Fraction(0)) + val
                if v1 != v2 and section == "QUADOBJ":
                    quad_obj[(v2, v1)] = quad_obj.get((v2, v1), Fraction(0)) + val

    return ParsedModel(
        name=name,
        sense=sense,
        var_names=var_names,
        row_names=row_names,
        row_types=row_types,
        obj_coeffs=obj_coeffs,
        obj_const=Fraction(0),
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
    with open(path, "r", encoding="utf-8", errors="replace") as f:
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
