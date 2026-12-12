#!/usr/bin/env python
# -*- coding: utf-8 -*-
#
# SPDX-License-Identifier: LGPL-3.0-or-later

"""Drop-in `qpsolvers` solver interface for FacetEx v4.0 (Exact Rational Q Convex QP).

Usage with `qpsolvers` (once registered in `qpsolvers/solvers/facetex_.py`):
    from qpsolvers import Problem, solve_problem
    sol = solve_problem(problem, solver="facetex")

Standalone usage (even without `qpsolvers` installed):
    from facetex.qpsolvers_adapter import facetex_solve_qp, facetex_solve_problem
"""

from __future__ import annotations

from dataclasses import dataclass, field
import time
from typing import TYPE_CHECKING, Any, Optional, Union
import warnings

if TYPE_CHECKING:
    import numpy as np
    import scipy.sparse as spa

from .adapters import quadprog_exact

try:
    from qpsolvers.problem import Problem as _QpsProblem
    from qpsolvers.solution import Solution as _QpsSolution
    _HAS_QPSOLVERS = True
except ImportError:
    _QpsProblem = None
    _QpsSolution = None
    _HAS_QPSOLVERS = False


@dataclass
class _StandaloneSolution:
    """Lightweight mirror of `qpsolvers.Solution` when `qpsolvers` is not installed."""
    problem: Any
    x: Optional[np.ndarray] = None
    y: Optional[np.ndarray] = None
    z: Optional[np.ndarray] = None
    z_box: Optional[np.ndarray] = None
    obj: Optional[float] = None
    found: bool = False
    extras: dict = field(default_factory=dict)
    build_time: float = 0.0
    solve_time: float = 0.0


def _make_solution(problem):
    if _HAS_QPSOLVERS and isinstance(problem, _QpsProblem):
        return _QpsSolution(problem)
    return _StandaloneSolution(problem=problem)


def _unpack_problem(problem):
    if hasattr(problem, "unpack"):
        return problem.unpack()
    return (
        problem.P,
        problem.q,
        getattr(problem, "G", None),
        getattr(problem, "h", None),
        getattr(problem, "A", None),
        getattr(problem, "b", None),
        getattr(problem, "lb", None),
        getattr(problem, "ub", None),
    )


def facetex_solve_problem(
    problem: Any,
    initvals: Optional[np.ndarray] = None,
    verbose: bool = False,
    *,
    method: str = "hybrid",
    cert_path: Optional[str] = None,
    **kwargs,
):
    r"""Solve a convex quadratic program in exact rational arithmetic (Q) using FacetEx.

    Solves:
        min  0.5 * x^T P x + q^T x
        s.t. G x <= h
             A x = b
             lb <= x <= ub

    Certifies exact Q >= 0 (PSD), exact KKT stationarity, exact primal feasibility,
    and exact zero duality gap (`gap == 0` in arbitrary-precision GMP rationals),
    with optional SHA-256 `FacetEx-QP-Cert-v1` proof export via `cert_path`.
    """
    build_start = time.perf_counter()
    import numpy as np

    if initvals is not None and verbose:
        warnings.warn("FacetEx: primal initvals are ignored (uses exact KKT + PDAS)")
    if kwargs and verbose:
        warnings.warn(f"FacetEx: ignoring unused solver options {sorted(kwargs.keys())}")

    P, q, G, h, A, b, lb, ub = _unpack_problem(problem)
    q_arr = np.asarray(q, dtype=float).ravel()
    n = q_arr.shape[0]

    bounds = []
    for j in range(n):
        lo = None if (lb is None or not np.isfinite(lb[j])) else float(lb[j])
        hi = None if (ub is None or not np.isfinite(ub[j])) else float(ub[j])
        bounds.append((lo, hi))

    A_ub = G if (G is not None and h is not None and len(h) > 0) else None
    b_ub = h if A_ub is not None else None
    A_eq = A if (A is not None and b is not None and len(b) > 0) else None
    b_eq = b if A_eq is not None else None
    mineq = len(b_ub) if b_ub is not None else 0
    meq = len(b_eq) if b_eq is not None else 0

    solve_start = time.perf_counter()
    res = quadprog_exact(
        P,
        q_arr,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=bounds,
        method=method,
        cert_path=cert_path,
        model_name=getattr(problem, "name", "qpsolvers_qp"),
    )
    solve_end = time.perf_counter()

    sol = _make_solution(problem)
    sol.found = bool(res.certified_exact and res.status_name == "OPTIMAL")
    sol.build_time = solve_start - build_start
    sol.solve_time = solve_end - solve_start
    sol.extras = {
        "status": res.status_name,
        "certified_exact": bool(res.certified_exact),
        "q_psd_certified": bool(res.q_psd_certified),
        "q_rank": int(res.q_rank),
        "exact_kkt_solves": int(res.exact_kkt_solves),
        "admm_iters": int(res.admm_iters),
        "elapsed_ms": float(res.elapsed_ms),
    }

    if sol.found:
        sol.x = np.array([float(res.x[j]) for j in range(n)], dtype=float)
        # Exact sign mapping from FacetEx (Qx + c - A^T y = z) to qpsolvers (Px + q + A^T y + G^T z + z_box = 0)
        sol.z = (
            np.array([-float(res.y[i]) for i in range(mineq)], dtype=float)
            if mineq > 0
            else np.empty((0,), dtype=float)
        )
        sol.y = (
            np.array([-float(res.y[mineq + i]) for i in range(meq)], dtype=float)
            if meq > 0
            else np.empty((0,), dtype=float)
        )
        sol.z_box = (
            np.array([-float(res.z[j]) for j in range(n)], dtype=float)
            if (lb is not None or ub is not None)
            else np.empty((0,), dtype=float)
        )
        sol.obj = float(res.objective)
        sol.extras["objective_exact"] = str(res.objective)
        sol.extras["x_exact"] = [str(res.x[j]) for j in range(n)]
    else:
        if verbose:
            warnings.warn(f"FacetEx terminated with status {res.status_name}")

    return sol


def facetex_solve_qp(
    P: Union[np.ndarray, spa.csc_matrix],
    q: np.ndarray,
    G: Optional[Union[np.ndarray, spa.csc_matrix]] = None,
    h: Optional[np.ndarray] = None,
    A: Optional[Union[np.ndarray, spa.csc_matrix]] = None,
    b: Optional[np.ndarray] = None,
    lb: Optional[np.ndarray] = None,
    ub: Optional[np.ndarray] = None,
    initvals: Optional[np.ndarray] = None,
    verbose: bool = False,
    *,
    method: str = "hybrid",
    cert_path: Optional[str] = None,
    **kwargs,
) -> Optional[np.ndarray]:
    """Drop-in `qpsolvers.solve_qp` backend powered by FacetEx exact rational Q engine."""
    if _HAS_QPSOLVERS:
        problem = _QpsProblem(P, q, G, h, A, b, lb, ub)
    else:
        from types import SimpleNamespace
        problem = SimpleNamespace(P=P, q=q, G=G, h=h, A=A, b=b, lb=lb, ub=ub, name="facetex_qp")
    sol = facetex_solve_problem(
        problem, initvals=initvals, verbose=verbose, method=method, cert_path=cert_path, **kwargs
    )
    return sol.x if sol.found else None
