"""Low-level ctypes interface to the bundled C11+GMP libfacetex shared library."""
import ctypes
from fractions import Fraction
import os

_DLL_HANDLES = []


def _find_dll():
    pkg_dir = os.path.dirname(os.path.abspath(__file__))
    root_dir = os.path.dirname(pkg_dir)
    for base in (pkg_dir, root_dir):
        if hasattr(os, "add_dll_directory") and os.path.isdir(base):
            _DLL_HANDLES.append(os.add_dll_directory(base))
        for name in ("libfacetex.dll", "libfacetex.so", "libfacetex.dylib"):
            p = os.path.join(base, name)
            if os.path.exists(p):
                return p
    raise FileNotFoundError("Could not locate compiled libfacetex shared library!")


_lib = ctypes.CDLL(_find_dll())

FX_OK = 0
FX_ERR_INVALID_ARG = -1
FX_ERR_SINGULAR = -2
FX_ERR_NO_CONVERGE = -3
FX_ERR_INFEASIBLE = -4
FX_ERR_UNBOUNDED = -5

FX_VSTAT_BASIC = 0
FX_VSTAT_AT_LO = 1
FX_VSTAT_AT_UP = 2
FX_VSTAT_FIXED = 3
FX_VSTAT_FREE = 4

FX_SDP_OK_PSD = 0
FX_SDP_FAIL_NEG_DIAG = 1
FX_SDP_FAIL_OFFDIAG_ZERO_DIAG = 2


class PlcpStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("rounds", ctypes.c_int),
        ("total_ipm_iters", ctypes.c_int),
        ("max_ipm_per_rd", ctypes.c_int),
        ("pivots_done", ctypes.c_int),
        ("deletions_done", ctypes.c_int),
        ("squaring_guesses", ctypes.c_int),
        ("elapsed_ms", ctypes.c_double),
        ("ipm_ms", ctypes.c_double),
        ("exact_ms", ctypes.c_double),
    ]


class PlcpBaseStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("certified_exact", ctypes.c_int),
        ("iters_or_pivots", ctypes.c_int),
        ("elapsed_ms", ctypes.c_double),
        ("max_f64_err", ctypes.c_double),
    ]


class LpStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("certified_exact", ctypes.c_int),
        ("rounds", ctypes.c_int),
        ("total_ipm_iters", ctypes.c_int),
        ("cleanup_steps", ctypes.c_int),
        ("elapsed_ms", ctypes.c_double),
        ("ipm_ms", ctypes.c_double),
        ("exact_ms", ctypes.c_double),
    ]


class IlpStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("certified_exact", ctypes.c_int),
        ("basis_det", ctypes.c_int64),
        ("used_gomory_collapse", ctypes.c_int),
        ("dijkstra_pops", ctypes.c_int),
        ("lp_rounds", ctypes.c_int),
        ("elapsed_ms", ctypes.c_double),
        ("lp_ms", ctypes.c_double),
        ("group_ms", ctypes.c_double),
    ]


class QpStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("certified_exact", ctypes.c_int),
        ("q_psd_certified", ctypes.c_int),
        ("q_rank", ctypes.c_int),
        ("admm_iters", ctypes.c_int),
        ("exact_kkt_solves", ctypes.c_int),
        ("n_active_bounds", ctypes.c_int),
        ("elapsed_ms", ctypes.c_double),
        ("warm_ms", ctypes.c_double),
        ("exact_ms", ctypes.c_double),
    ]


class SocpStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("certified_exact", ctypes.c_int),
        ("fr_rounds", ctypes.c_int),
        ("cones_zeroed", ctypes.c_int),
        ("cones_collapsed", ctypes.c_int),
        ("ipm_iters", ctypes.c_int),
        ("certified_gap", ctypes.c_double),
        ("elapsed_ms", ctypes.c_double),
        ("fr_ms", ctypes.c_double),
        ("ipm_ms", ctypes.c_double),
        ("exact_ms", ctypes.c_double),
    ]


class SdpLdlStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("is_psd", ctypes.c_int),
        ("is_pd", ctypes.c_int),
        ("rank", ctypes.c_int),
        ("used_bareiss", ctypes.c_int),
        ("fail_reason", ctypes.c_int),
        ("max_pivot_bits", ctypes.c_int),
        ("elapsed_ms", ctypes.c_double),
        ("factor_ms", ctypes.c_double),
        ("export_ms", ctypes.c_double),
    ]


class SdpPolytopeStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("n_polytopes", ctypes.c_int),
        ("n_certified", ctypes.c_int),
        ("elapsed_ms", ctypes.c_double),
    ]


class ModPStats(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("is_infeasible", ctypes.c_int),
        ("rank", ctypes.c_int),
        ("used_bitpack", ctypes.c_int),
        ("n_units", ctypes.c_int),
        ("n_pairs", ctypes.c_int),
        ("n_projected", ctypes.c_int),
        ("elapsed_ms", ctypes.c_double),
    ]


_lib.fx_free_str.argtypes = [ctypes.c_void_p]
_lib.fx_free_str.restype = None
_lib.fx_free_str_array.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_int]
_lib.fx_free_str_array.restype = None

_lib.fx_solve_plcp_str.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.c_double,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(PlcpStats),
]
_lib.fx_solve_plcp_str.restype = ctypes.c_int

_lib.fx_baseline_plcp_direct_ipm_str.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(PlcpBaseStats),
]
_lib.fx_baseline_plcp_direct_ipm_str.restype = ctypes.c_int

_lib.fx_baseline_plcp_murty_str.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(PlcpBaseStats),
]
_lib.fx_baseline_plcp_murty_str.restype = ctypes.c_int

_lib.fx_baseline_plcp_lemke_str.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(PlcpBaseStats),
]
_lib.fx_baseline_plcp_lemke_str.restype = ctypes.c_int

_lib.fx_solve_lp_str.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(LpStats),
]
_lib.fx_solve_lp_str.restype = ctypes.c_int

_lib.fx_solve_lp_sparse_str.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(LpStats),
]
_lib.fx_solve_lp_sparse_str.restype = ctypes.c_int

_lib.fx_solve_lp_bounded_str.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(LpStats),
]
_lib.fx_solve_lp_bounded_str.restype = ctypes.c_int

_lib.fx_solve_ilp_delta_str.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(IlpStats),
]
_lib.fx_solve_ilp_delta_str.restype = ctypes.c_int

_lib.fx_solve_qp_bounded_str.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(QpStats),
]
_lib.fx_solve_qp_bounded_str.restype = ctypes.c_int

_lib.fx_solve_socp_str.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.c_double,
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(SocpStats),
]
_lib.fx_solve_socp_str.restype = ctypes.c_int

_lib.fx_sdp_certify_psd_ldl_str.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(SdpLdlStats),
]
_lib.fx_sdp_certify_psd_ldl_str.restype = ctypes.c_int

_lib.fx_sdp_certify_polytope_excl_str.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_char_p),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_void_p),
    ctypes.POINTER(SdpPolytopeStats),
]
_lib.fx_sdp_certify_polytope_excl_str.restype = ctypes.c_int

_lib.fx_modp_rref_and_cert.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int64,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ModPStats),
]
_lib.fx_modp_rref_and_cert.restype = ctypes.c_int


def to_c_qstr(val):
    if isinstance(val, int):
        return str(val).encode("ascii")
    if isinstance(val, Fraction):
        if val.denominator == 1:
            return str(val.numerator).encode("ascii")
        return f"{val.numerator}/{val.denominator}".encode("ascii")
    if isinstance(val, str):
        f = Fraction(val.strip())
    else:
        f = Fraction(str(val))
    return f"{f.numerator}/{f.denominator}".encode("ascii") if f.denominator != 1 else str(f.numerator).encode("ascii")


def pack_flat_matrix(M):
    items = [to_c_qstr(v) for row in M for v in row]
    arr = (ctypes.c_char_p * len(items))(*items)
    return arr, items


def pack_upper_sym_matrix(M):
    n = len(M)
    items = [to_c_qstr(M[i][j]) for i in range(n) for j in range(i, n)]
    arr = (ctypes.c_char_p * max(1, len(items)))(*(items if items else [b"0"]))
    return arr, items


def pack_vec(v):
    items = [to_c_qstr(x) for x in v]
    arr = (ctypes.c_char_p * len(items))(*items)
    return arr, items


def pack_opt_vec(v):
    items = [None if x is None else to_c_qstr(x) for x in v]
    arr = (ctypes.c_char_p * len(items))(*items)
    return arr, items


def unpack_q_array(ptrs, n):
    res = []
    for i in range(n):
        s = ctypes.cast(ptrs[i], ctypes.c_char_p).value.decode("ascii")
        res.append(Fraction(s))
    _lib.fx_free_str_array(ptrs, n)
    return res
