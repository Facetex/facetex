# FacetEx v4.0 — Official Maros–Mészáros Convex QP Benchmark Report

**Engine:** FacetEx v4.0.0 (`libfacetex.dll`, C11 + dynamic GNU GMP, 61-bit Mersenne M61 Sparse Markowitz Dixon + Exact Rational $Q \succeq 0$ Certificate + Goldfarb–Idnani Dual-Ratio-Test Active-Set + $O(1)$-SVD Optimal-Face Nullspace Crush)  
**Benchmark Dataset:** Official [`qpsolvers/maros_meszaros_qpbenchmark`](https://github.com/qpsolvers/maros_meszaros_qpbenchmark) (138 `.mat` problems; `maros_meszaros_dense`: 62 problems with $`n \le 1000,\; m_{\mathrm{cnt}} \le 1000`$; `maros_meszaros_dense_posdef`: 23 Cholesky-PD instances, strictly containing the official 19-problem PD subset)  
**Reproducible Runner:** [`bench/benchmark_maros_meszaros.py`](benchmark_maros_meszaros.py) | **Raw JSONs:** [`results_maros_meszaros_dense.json`](results_maros_meszaros_dense.json), [`results_maros_meszaros_dense_posdef.json`](results_maros_meszaros_dense_posdef.json)

---

## 1. Executive Leaderboard Comparison (`high_accuracy`: residual & gap $\le 10^{-9}$)

Official `qpsolvers/maros_meszaros_qpbenchmark` published `high_accuracy` success rates (`qpsolvers v4.3.3`) alongside our head-to-head Clarabel 0.11.1 and FacetEx v4.0 runs:

| Solver | Arithmetic | `maros_meszaros_dense` (62) | `maros_meszaros_dense_posdef` | Exact $\mathbb{Q}$ Proof? |
| :--- | :--- | :---: | :---: | :---: |
| **FacetEx v4.0 (Exact $\mathbb{Q}$)** | **Exact $\mathbb{Q}$ (`gap == 0`)** | **87.1% (54/62)** *(88.5% of 61 convex)* | **100.0% (23/23)** *(19/19 official)* | **Yes (SHA-256)** |
| **FacetEx v4.0 (`float64` cast)** | Exact $\mathbb{Q} \to$ `float64` | **77.4% (48/62)** *(see ULP floor below)* | **91.3% (21/23)** | **Yes (SHA-256)** |
| PIQP 0.4.1 *(official #1)* | `float64` | 80.6% (50/62) | 84.2% (16/19) | No |
| ProxQP 0.6.6 *(official #2)* | `float64` | 75.8% (47/62) | 78.9% (15/19) | No |
| Clarabel 0.11.1 *(head-to-head)* | `float64` | 74.2% (46/62) | 82.6% (19/23) | No |
| SCS 3.2.6 | `float64` | 67.7% (42/62) | 84.2% (16/19) | No |
| QPALM 1.2.3 | `float64` | 46.8% (29/62) | 68.4% (13/19) | No |
| Clarabel 0.9.0 *(official)* | `float64` | 43.5% (27/62) | 68.4% (13/19) | No |
| OSQP 0.6.7 | `float64` | 41.9% (26/62) | 63.2% (12/19) | No |
| HPIPM 0.2 | `float64` | 41.9% (26/62) | 57.9% (11/19) | No |
| quadprog 0.1.12 | `float64` | 25.8% (16/62) | 78.9% (15/19) | No |
| DAQP 0.5.1 | `float64` | 24.2% (15/62) | 78.9% (15/19) | No |
| qpOASES 3.2.1 | `float64` | 19.4% (12/62) | 52.6% (10/19) | No |
| Gurobi 11.0.3 | `float64` | 16.1% (10/62) | 10.5% (2/19) | No |
| CVXOPT 1.3.2 | `float64` | 8.1% (5/62) | 5.3% (1/19) | No |
| HiGHS 1.7.2 | `float64` | 0.0% (0/62) | 0.0% (0/19) | No |
| ECOS 2.0.14 | `float64` | 0.0% (0/62) | 0.0% (0/19) | No |

### Key Speed & Exactness Metrics on `maros_meszaros_dense` (54 certified instances)
- **Median certification time:** `86.5 ms` (90th percentile: `1,157.8 ms`; max: `5,227.5 ms`)
- **1-shot exact KKT certifications (`kkt = 1`):** **47 / 54 (87.0%)**; **$\le 2$ KKT solves:** **52 / 54 (96.3%)**
- **Head-to-head wins over Clarabel 0.11.1 (`high_accuracy`):** **11 instances** certified exact $\mathbb{Q}$ (`gap == 0`) where Clarabel 0.11.1 failed `high_accuracy`:
  `DUALC1`, `QSCAGR7`, `QISRAEL`, `QPCBOEI2`, `DUALC8`, `QBEACONF`, `QGROW7`, `QPCBOEI1`, `QSCFXM1`, `QPCSTAIR`, `QSCAGR25`.
- **Zero-trust external verification:** **15 / 15** showcase SHA-256 `FacetEx-QP-Cert-v1` proofs independently verified by the pure-Python `fractions.Fraction` verifier (`fx.verify_certificate_file`), with exact denominator bit-lengths up to **2,999 bits** (`QPCSTAIR`), **2,873 bits** (`QPCBOEI1`), and **1,976 bits** (`QGROW7`).

---

## 2. Three Major Benchmark Findings Worth Publishing

### Finding 1: `VALUES.mat` in the Official "Convex QP" Benchmark Is Mathematically Non-Convex
FacetEx's exact rational $Q \succeq 0$ verifier rejected `VALUES.mat` ($n = 202$) with `NONCONVEX_Q`. Independent spectral inspection (`numpy.linalg.eigvalsh`) confirms that **`VALUES.mat` has 60 strictly negative eigenvalues equal to `-1.2734e-05`** ($`\lambda_{\max} = 10.765`$). Floating-point solvers (Clarabel, PIQP, ProxQP, etc.) silently regularize or ignore the negative curvature and report `PASS` on a non-convex instance. Excluding `VALUES.mat`, FacetEx certifies **54 / 61 (88.5%)** of all genuinely convex QPs in `maros_meszaros_dense`.

### Finding 2: IEEE-754 `float64` ULP Floor Makes `qpbenchmark`'s `duality_gap <= 1e-9` Unreachable on Large-Objective Instances
All **6** instances where FacetEx certified the exact global optimum over $\mathbb{Q}$ (`gap == 0`, exact $Q \succeq 0$, exact $Ax = b$, exact $Qx + c - A^T y = z$) yet failed `qpbenchmark`'s `float64` `high_accuracy` check (`Q_DRIFT`) are caused strictly by IEEE-754 `float64` quantization at `1–4 ULPs` of $`\lvert f^* \rvert`$:

| Problem | Exact $\mathbb{Q}$ Gap | Optimal Objective $`f^*`$ | `1 ULP of f*` | `f64` Primal Res | `f64` Dual Res | `f64` Duality Gap | Ratio to `1 ULP` | Clarabel 0.11.1 HA |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `QISRAEL` | **`0`** | `+2.534784e+07` | `3.725e-09` | `9.09e-13` | `7.28e-12` | `1.49e-08` | `4.0 ULP` | Failed (`AlmostSolved`) |
| `QPCBOEI2` | **`0`** | `+8.171962e+06` | `9.313e-10` | `1.82e-12` | `2.91e-11` | `1.86e-09` | `2.0 ULP` | Failed (`Solved`) |
| `QGROW7` | **`0`** | `-4.279871e+07` | `7.451e-09` | `2.33e-10` | `1.42e-14` | `7.45e-09` | `1.0 ULP` | Failed (`Solved`) |
| `QPCBOEI1` | **`0`** | `+1.150391e+07` | `1.863e-09` | `1.14e-13` | `4.73e-11` | `2.86e-09` | `1.5 ULP` | Failed (`Solved`) |
| `QSTAIR` | **`0`** | `+7.985453e+06` | `9.313e-10` | `2.84e-14` | `7.28e-12` | `1.86e-09` | `2.0 ULP` | Passed |
| `QSCAGR25` | **`0`** | `+2.017379e+08` | `2.980e-08` | `3.64e-12` | `1.46e-11` | `5.96e-08` | `2.0 ULP` | Failed (`AlmostSolved`) |

On `QGROW7`, `QPCBOEI1`, `QISRAEL`, and `QSCAGR25`, **even 1 ULP of $`\lvert f^* \rvert`$ exceeds `1e-9` by `1.9x–30x`**. Any solver returning an exact solution cast to IEEE-754 `float64` cannot reliably pass an *unnormalized* absolute gap tolerance of `1e-9` without accidental bit cancellation.

### Finding 3: 15/15 Independent Zero-Trust `FacetEx-QP-Cert-v1` Proof Certificates
Every certified solve exports a standalone JSON certificate containing exact rational $`(x^*, y^*, z^*)`$, an exact rational $Q \succeq 0$ proof (`diag`, `gershgorin`, or exact rational `LDL^T`), and a SHA-256 integrity hash, verified independently without touching C code:

- `QPCBLEND`: `VERIFIED QP OPTIMAL (Q>=0[diag], gap=0, max_den=412b, 72 KB)`
- `DUALC1`: `VERIFIED QP OPTIMAL (Q>=0[ldl], gap=0, max_den=74b, 105 KB)`
- `DUALC8`: `VERIFIED QP OPTIMAL (Q>=0[ldl], gap=0, max_den=77b, 231 KB)`
- `QSCAGR7`: `VERIFIED QP OPTIMAL (Q>=0[gershgorin], gap=0, max_den=105b, 36 KB)`
- `QISRAEL`: `VERIFIED QP OPTIMAL (Q>=0[ldl], gap=0, max_den=177b, 169 KB)`
- `QPCBOEI2`: `VERIFIED QP OPTIMAL (Q>=0[diag], gap=0, max_den=1143b, 207 KB)`
- `QPCBOEI1`: `VERIFIED QP OPTIMAL (Q>=0[diag], gap=0, max_den=2873b, 1377 KB)`
- `QPCSTAIR`: `VERIFIED QP OPTIMAL (Q>=0[diag], gap=0, max_den=2999b, 1569 KB)`
- `QBEACONF`: `VERIFIED QP OPTIMAL (Q>=0[gershgorin], gap=0, max_den=111b, 170 KB)`
- `QBRANDY`: `VERIFIED QP OPTIMAL (Q>=0[gershgorin], gap=0, max_den=553b, 205 KB)` *(all 166 rows verified exact despite 27 redundant equality constraints!)*
- `QGROW7`: `VERIFIED QP OPTIMAL (Q>=0[ldl], gap=0, max_den=1976b, 354 KB)`
- `QSCFXM1`: `VERIFIED QP OPTIMAL (Q>=0[ldl], gap=0, max_den=806b, 286 KB)`
- `QSCAGR25`: `VERIFIED QP OPTIMAL (Q>=0[gershgorin], gap=0, max_den=140b, 146 KB)`
- `QE226`: `VERIFIED QP OPTIMAL (Q>=0[ldl], gap=0, max_den=634b, 270 KB)`
- `QSHARE2B`: `VERIFIED QP OPTIMAL (Q>=0[gershgorin], gap=0, max_den=189b, 56 KB)`

---

## 3. Remaining Uncertified Instances (7 Convex + 1 Non-Convex)

Out of 62 problems in `maros_meszaros_dense`:
- **1 proven non-convex:** `VALUES` (`NONCONVEX_Q`, 60 eigenvalues at `-1.2734e-05`).
- **7 uncertified rank-deficient PSD QPs:** `QRECIPE`, `QSHARE1B`, `QBORE3D`, `QCAPRI`, `QFORPLAN`, `QSCORPIO`, `QSCSD1` (note: Clarabel 0.11.1 also failed `high_accuracy` on 5 of these 7: `QRECIPE`, `QSHARE1B`, `QBORE3D`, `QCAPRI`, `QFORPLAN`).

---

## 4. Reproducibility & Regression Verification

### Reproduce the Maros–Mészáros Benchmark
```powershell
.\.venv\Scripts\python.exe bench\benchmark_maros_meszaros.py dense_posdef
.\.venv\Scripts\python.exe bench\benchmark_maros_meszaros.py dense
```

### Full Regression Matrix (100% PASS, 0 Failures)
- `qpsolvers` adapter end-to-end (`facetex_solve_problem`, `facetex_solve_qp`, exact dual signs, cert verify, `VALUES` rejection): **8/8 PASS**
- `bench/test_io_formats_v4.py` (`.mps`, `.qps`, `.dat-s`/`.dat`, `.cbf`, `.gz`, CLI): **4/4 suites PASS**
- `bench/fuzz_qp_v3.py` (QP exact + hybrid + Farkas + ray + tamper + 40 fuzz QPs): **9/9 PASS (40/40 fuzz)**
- `bench/test_sdp_v4_exact.py` (SDP / SOS / SDP-IFR / $10^{120}$ multiscale): **5/5 PASS**
- `bench/test_socp_v3.py` (SOCP Lorentz-IFR + Pataki collapse + 20 fuzz SOCPs): **9/9 PASS (20/20 fuzz)**
- `bench/fuzz_and_verify_v2.py` (Bounded LP + Netlib + P-LCP + $\Delta$-ILP): **210/210 PASS**

---

## 5. Submission Playbook: Getting FacetEx onto `qpsolvers` & the Official Leaderboard

### Step A — Publish `facetex` Wheel / Package on PyPI
Before `qpsolvers` CI can import `facetex`, publish `facetex` to PyPI (`pip install facetex`) with dynamic GNU GMP (`libgmp-10.dll` on Windows / `libgmp.so.10` on Linux, keeping LGPLv3 compliance).

### Step B — Open a PR to [`qpsolvers/qpsolvers`](https://github.com/qpsolvers/qpsolvers)
[`facetex/qpsolvers_adapter.py`](../facetex/qpsolvers_adapter.py) is already written with the exact `SPDX-License-Identifier: LGPL-3.0-or-later` header and `qpsolvers` signature (`facetex_solve_problem`, `facetex_solve_qp`, exact dual sign conventions `Px + q + G^T z + A^T y + z_box = 0`). To register it in `qpsolvers`:
1. Copy `facetex/qpsolvers_adapter.py` into `qpsolvers/solvers/facetex_.py` (importing `quadprog_exact` from `facetex`).
2. Register `"facetex"` in `qpsolvers/solvers/__init__.py` (`dense_solvers`, `sparse_solvers`, `available_solvers`, `solve_function`).
3. Add `"facetex"` to `qpsolvers/solvers/README.md` and `tests/test_solve_problem.py`.

### Step C — Open a PR + High-Signal Discussion on [`qpsolvers/maros_meszaros_qpbenchmark`](https://github.com/qpsolvers/maros_meszaros_qpbenchmark)
1. **Leaderboard PR:** Once `qpsolvers` ships `facetex`, add `"facetex"` to `qpbenchmark` settings (with `high_accuracy` and exact $\mathbb{Q}$ mode) and submit results to `maros_meszaros_dense` and `maros_meszaros_dense_posdef`.
2. **High-Visibility Technical Issue / Post (do this right away!):** Open a concise, evidence-backed issue/discussion on `qpsolvers/maros_meszaros_qpbenchmark` titled:
   > *"Exact rational ($\mathbb{Q}$) audit of `maros_meszaros_dense`: `VALUES.mat` has 60 negative eigenvalues (`-1.27e-5`) and 6 instances hit an IEEE-754 `float64` ULP floor at `duality_gap <= 1e-9`"*
   
   Attach the eigenvalue printout for `VALUES.mat` and the 6-row ULP table above (`QISRAEL`, `QPCBOEI2`, `QGROW7`, `QPCBOEI1`, `QSTAIR`, `QSCAGR25`), plus a link to FacetEx's reproducible benchmark script and SHA-256 verifiable exact certificates. That gives immediate, unassailable technical visibility to the `qpsolvers` maintainers (Stéphane Caron et al.) and the broader numerical optimization community (JuliaOpt, OR-Exchange, Hacker News, Optimization Online).
