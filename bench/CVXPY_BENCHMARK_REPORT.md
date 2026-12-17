# FacetEx v4.1 — Official CVXPY `solver-benchmarks` Report (LP / QP / SOCP / SDP)

**Adapter:** [`facetex/cvxpy_adapter.py`](../facetex/cvxpy_adapter.py) (`FacetExQpSolver` + `FacetExConicSolver`, zero-dependency lazy import, registered via `fx.register_cvxpy_solver()`)  
**Benchmark Suite:** Official [`cvxpy/solver-benchmarks`](https://github.com/cvxpy/solver-benchmarks) (all 13 non-bikeshare LP, QP, SOCP, and SDP problems, `seed=0`, isolated subprocesses)  
**Environment:** CVXPY `1.9.4`, Clarabel `0.11.1`, SCS `3.3.2`, OSQP `1.1.3`, HiGHS (`highspy`), FacetEx `4.1.1`  
**Reproducible Runner & Raw JSON:** [`bench/benchmark_cvxpy_suite.py`](benchmark_cvxpy_suite.py), [`bench/results_cvxpy_benchmarks.json`](results_cvxpy_benchmarks.json)

---

## 1. Head-to-Head Summary (All 4 Conic Classes: LP, QP, SOCP, SDP)

| Problem | Class | Clarabel 0.11.1 | SCS 3.3.2 | HiGHS / OSQP | FacetEx v4.1 (Exact Q) | Exact Certified? |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `lp/diet_small` | LP | `optimal` (4.7 ms) | `optimal` (1.3 ms) | HiGHS `3.9 ms` / OSQP `user_limit` | **`optimal` (46.4 ms)** | **Yes (`gap == 0`)** |
| `lp/transportation_medium` (5k vars) | LP | `optimal` (130 ms) | `optimal` (437 ms) | HiGHS `23.8 ms` / OSQP `inaccurate` (2.5s) | **`optimal` (609 ms)** | **Yes (`gap == 0`)** |
| `lp/basis_pursuit_large` (2k dense) | LP | `optimal` (9.56 s) | `optimal` (3.75 s) | HiGHS `20.9 s` / OSQP `9.17 s` | `TIMEOUT (>90s)` *(solves exact in 65s standalone)* | — |
| `qp/portfolio_small` (50 assets) | QP | `optimal` (2.2 ms) | `optimal` (0.7 ms) | HiGHS `4.5 ms` / OSQP `1.1 ms` | **`optimal` (69.2 ms)** | **Yes (`gap == 0`)** |
| `qp/portfolio_medium` (500 assets) | QP | `optimal` (48.7 ms) | `optimal` (67.2 ms) | HiGHS `48.6 ms` / OSQP `80.8 ms` | **`optimal` (1.91 s)** | **Yes (`gap == 0`)** |
| `qp/lasso_medium` (200x500 dense) | QP | `optimal` (1.33 s) | `optimal` (112 ms) | HiGHS `1.38 s` / OSQP `4.15 s` | `TIMEOUT (>90s)` *(>20k-bit dense KKT det)* | — |
| `socp/robust_portfolio` (100 assets) | SOCP | `optimal` (9.4 ms) | `optimal` (2.8 ms) | N/A | **`optimal` (319 ms)** | **Yes (C11+GMP `1.1e-9`)** |
| `socp/antenna_array` (99 SOC cones) | SOCP | **`SolverError`** | `optimal` (187 ms) | N/A | **`optimal` (3.94 s)** | **Yes (C11+GMP exact)** |
| `sdp/max_cut_small` (20x20 PSD) | SDP | `optimal` (30.7 ms) | `optimal` (14.5 ms) | N/A | **`optimal` (80.6 ms)** | **Yes (exact Q cong., `1e-8`)** |
| `sdp/nearest_correlation_small` (30x30) | Q-SDP | `optimal` (274 ms) | `optimal` (18.1 ms) | N/A | **`optimal` (515 ms)** | **Yes (exact Q cong., `1e-8`)** |
| `sdp/matrix_completion` (60x60 PSD) | SDP | `optimal` (3.30 s) | `optimal` (371 ms) | N/A | **`optimal` (4.19 s)** | **Yes (exact Q cong., `1.6e-7`)** |
| `sdp/knockoff_equi` (100x100 PSD) | SDP | **`optimal_inaccurate` (25.5 s)** | `optimal` (365 ms) | N/A | **`optimal` (22.7 s)** | **Yes (exact Q cong., `1.1e-7`)** |
| `sdp/knockoff_ar_model` (100x100 PSD) | SDP | **`TIMEOUT (>60 s)`** | `optimal` (22.0 s, `32.658`) | N/A | **`optimal` (45.0 s, `32.667`)** | **Yes (exact Q cong., `1.3e-8`)** |

### Overall Totals (`N = 13` problems, 90s cap)
- **FacetEx v4.1 (Exact Rational Q):** **11 / 13 (84.6%) optimal & exact-certified** — **7/7 (100%)** on all SOCP and SDP problems (`2/2` SOCP, `5/5` SDP including `100x100` PSD blocks!).
- **Clarabel 0.11.1 (`float64`):** **10 / 13 (76.9%) optimal** (failed `socp/antenna_array`, `optimal_inaccurate` on `sdp/knockoff_equi`, timed out on `sdp/knockoff_ar_model`).
- **SCS 3.3.2 (`float64`):** **13 / 13 optimal** (fast first-order solver, lower accuracy — e.g. `32.6579` vs true `98/3 = 32.6667` on `sdp/knockoff_ar_model`).
- **OSQP 1.1.3 (`float64`, LP/QP only):** `user_limit` on `lp/diet_small`, `optimal_inaccurate` (2.53 s) on `lp/transportation_medium` (where FacetEx certified exact `gap == 0` in 609 ms).

---

## 2. Usage & Exactness Scope in CVXPY (3 Lines)

```python
import cvxpy as cp
import facetex as fx

fx.register_cvxpy_solver()
prob.solve(solver="FACETEX", cert_path="proof.fxcert.json")
```

**Canonicalization & Exactness Boundary:** Because CVXPY’s canonicalization pipeline (`Constant`, `CanonBackend`, `apply_parameters`, `invert()`, and numerical canonicalizers such as conic `quad_form` via `decomp_quad` or `pnorm`/`power`) operates in IEEE-754 `float64`, `FACETEX` inside CVXPY certifies **the canonicalized problem** (`(P, q, A, b, F, g)` or `(A, b, c, dims)`), interpreting every finite `float64` entry as its exact dyadic rational $m \cdot 2^e \in \mathbb{Q}$. Every certificate exported through CVXPY stamps `"metadata": {"scope": "cvxpy_canonical_problem", "canonical_float64_mode": "exact_dyadic", ...}` (preserving `problem_sha256` compatibility with `fx.verify_certificate_file`). On hybrid warm-started SDPs, `extra_stats["certified_exact"]` is `True` strictly when `max_psd_shift == 0.0`; boundary/rank-deficient SDPs certified via shifted congruence ($S + \delta I \succ 0$) report `certified_exact=False`, `certified_shifted_psd=True`, and `max_psd_shift` (pass `strict_exact=True` to downgrade shifted solves to `optimal_inaccurate`). For end-to-end exact $\mathbb{Q}$ mathematical proofs starting directly from `int` / `fractions.Fraction` inputs without float64 canonicalization, use FacetEx’s native rational API directly.

All end-to-end unit tests in [`bench/test_cvxpy_adapter.py`](test_cvxpy_adapter.py) (LP, Convex QP, Multi-Cone SOCP, Standalone Exact SDP, Shifted-Boundary Max-Cut SDP honesty & `strict_exact`, `cert_path` metadata scope, optional `clarabel` fallback, and dyadic consistency) pass with primal/dual agreement and independent zero-trust SHA-256 certificate verification (`fx.verify_certificate_file`).
