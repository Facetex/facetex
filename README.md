# FacetEx v3.1 — Commercial C11 + GMP Exact Rational Conic, QP & LP Optimization Engine

**FacetEx v3.1** is a production-ready 64-bit C11 + GNU GMP exact rational optimization and zero-trust proof-certification SDK spanning **Bounded LP**, **Sparse Convex QP**, **Fat-Tail Robust Regression & Exact Best-$K$ Cardinality Selection**, **Facial-Reduction & $10^{400}$ Multi-Scale Lorentz-IFR SOCP**, **Exact Single-Cone $\mathcal{L}_n$ / $\mathcal{L}_n \times \mathbb{R}_+^p$ Feasibility**, **Exact $P$-Matrix LCP**, and **$\Delta$-Modular ILP**.

## Key Capabilities

1. **Drop-In `+1.3%` Exact Rational LP Certification (`facetex.adapters`):** Certifies any float64 HiGHS/simplex basis in exact $\mathbb{Q}$ via **61-bit Mersenne $M_{61} = 2^{61}-1$ Sparse Markowitz Dixon lifting** — adding only **22.0 ms (`+1.3%` overhead)** on a 5,000-variable sparse LP (`1,200×5,000`), and beating official SCIP/SoPlex-Exact (GMP) by **2.2×–9.4×** on Linux Netlib benchmarks.
2. **Exact Rational Sparse Convex QP Engine (`src/fx_qp.c`, `FacetEx-QP-Cert-v1`):** Solves $\min \frac{1}{2} x^\top Q x + c^\top x\text{ s.t. }Ax=b,\; l \le x \le u$ in exact $\mathbb{Q}$ with:
   - Exact rational PSD convexity certificate ($Q \succeq 0$ via diagonal/Gershgorin/complete-pivoting $LDL^\top$),
   - Fast C11 float64 Proximal ADMM warm-start + **61-bit $M_{61}$ Sparse Markowitz Dixon KKT certification** + exact rational Primal Active-Set repair,
   - Zero-trust pure-Python verification (`FacetEx-QP-Cert-v1`) covering `OPTIMAL` (exact `gap = 0`), `INFEASIBLE` (Farkas ray), and `UNBOUNDED` ($Qr=0, Ar=0, c^\top r < 0$), plus `certify_clarabel_qp` / `quadprog_exact` adapters.
3. **Fat-Tail Robust Signal Fitters & Exact Best-$K$ Cardinality Selector (`facetex/robust.py`):**
   - `fit_robust_l1` (exact LAD/L1 LP), `fit_quantile_lp` (exact Koenker–Bassett quantile LP), and `fit_huber_qp` (exact convex Huber M-estimation QP) — **40.8×–71.5×** more accurate than OLS under extreme fat-tail outliers,
   - `select_best_k_portfolio` (Exact Global Branch-and-Bound over `FacetEx-LP` CVaR and `FacetEx-QP` MinVar) — prunes **82.5%–97.3%** of subsets to provable global optimality with exact rational match to brute-force enumeration.
4. **Exact Facial-Reduction & Multi-Scale Lorentz-IFR SOCP Engine (`src/fx_socp.c`, `facetex/socp_exact.py`, `FacetEx-SOCP-Cert-v1`):**
   - **Native C11+GMP Facial-Reduction SOCP (`solve_socp`):** Iterative exact rational Lorentz-cone facial reduction (solving Pataki non-attainment & hidden pair-row Slater-failing SOCPs in **0.09–0.20 ms** where float64 Clarabel stalls at `AlmostSolved`) + HSD Nesterov–Todd IPM + exact rational squared-cone certification (`t_q^2 >= ||u_q||^2`, zero `sqrt` rounding!) + `solve_robust_socp_portfolio`.
   - **New in v3.1 — Exact Real-RAM Single-Cone & $\mathcal{L}_n \times \mathbb{R}_+^p$ Solvers (Paper 5 Theorems 3.1 & 3.2):** `solve_single_cone_socp` classifies 4-way feasibility over $\mathcal{L}_n$ in $O(n^3)$ with **zero square roots** and solves single-cone optimization exactly in $\mathbb{Q}(\sqrt{D})$ ($\le 1\sqrt{\cdot}$) with exact rational inner certificates; `certify_single_cone_lp_feasibility` decides exact 4-way feasibility + explicit conic Farkas certificates for $\mathcal{L}_n \times \mathbb{R}_+^p$ accelerated by native C11+GMP `solve_lp_bounded` & `solve_qp_bounded`.
   - **New in v3.1 — $10^{10}\text{–}10^{400}$ Block-Scale-Invariant `Lorentz-IFR` (`solve_socp_multiscale`, Paper 5 Theorem 6.2):** Interior-regularized probes + exact rational block facial peeling + native C11+GMP core certification achieves **strictly spread-invariant `25` Newton steps** across $10^{10}\text{–}10^{300}$ (exact `gap = 0`) and produces **zero-trust SHA-256 verified rational proofs** across $10^{400}$ dynamic range on irreducible $S_6$ ($\mathcal{L}_3^2$) and $S_{12}$ ($\mathcal{L}_3^3$) Galois cores where Rust Clarabel falsely reports `PrimalInfeasible` or `NumericalError`.
5. **Zero-Trust Proof Certificates (`facetex-verify` / `facetex/verify.py`):** Exports SHA-256 tamper-evident JSON certificates (`FacetEx-Cert-v1`, `FacetEx-QP-Cert-v1`, `FacetEx-SOCP-Cert-v1`) independently verified by a standalone pure-Python `fractions.Fraction` auditor with zero C/DLL/solver dependencies (**280+ fuzz, conic, and tamper-rejection checks PASS**).
6. **Specialized Exact Engines & LGPLv3 Packaging:** Extreme $10^{16}\text{–}10^{200}$ Multi-Scale LP (`src/fx_lp.c`), Exact $P$-Matrix LCP (`src/fx_plcp.c`), Exact $\Delta$-Modular ILP (`src/fx_ilp.c`), and dynamically linked GNU GMP (`libgmp-10.dll` / `libgmp.so.10`) with cross-platform CI.

---

## Verified v3.0 Exact Benchmarks (QP, Robust/Best-K & Facial-Reduction SOCP)

Every FacetEx result below was independently verified by the zero-trust pure-Python `fractions.Fraction` verifier (`facetex.verify.verify_certificate_dict`).

### Engine 4 (`FacetEx-QP`) — Exact Rational Convex QP vs. Rust Clarabel (`float64`)

| Benchmark Family | Size (`m × n`) | FacetEx-QP Alone ($\mathbb{Q}$) | FacetEx-QP Hybrid ($\mathbb{Q}$, cert) | Clarabel (`f64`) | Max Den | Exact Gap |
|---|---:|---:|---:|---:|---:|---:|
| Sparse Banded Control QP | `10×50` | **1.08 ms** | 2.91 ms | 1.81 ms | 28b | `0` |
| Sparse Banded Control QP | `100×1,000` | 43.87 ms | 55.66 ms | 15.18 ms | 263b | `0` |
| Factor-Model Portfolio QP | `30A, 5F` | **1.35 ms** | 3.07 ms | 1.85 ms | 133b | `0` |
| Factor-Model Portfolio QP | `200A, 10F` | 9.48 ms | 18.44 ms | 8.96 ms | 246b | `0` |
| L1+L2 Execution Netter QP | `60A (61×180)` | **8.21 ms** | 12.15 ms (7.16) | 4.99 ms | 238b | `0` |
| L1+L2 Execution Netter QP | `120A (121×360)` | **12.99 ms** | 22.87 ms | 9.88 ms | 239b | `0` |
| Extreme Ill-Conditioned QP ($\kappa = 10^{24}$) | `5×20` | **1.41 ms** | — | `f64` drift | 201b | `0` |

*40/40 random fuzz QPs (20 hybrid + 20 standalone) 100% zero-trust verified. On a multi-asset 400-level L2 orderbook execution benchmark (60 assets), adding exact L2 quadratic market-impact costs cut L2 book-walk slippage by **-85.7%** (`58.3 bp` vs. `406.9 bp`) and delivered **2.97× higher net realized alpha** vs. greedy IOC (`15.1 ms` exact QP).*

### Engine 5 (`FacetEx-SOCP`) — Facial-Reduction SOCP vs. Rust Clarabel (`float64`)

| Test Case | FR Rounds / Peels | FacetEx-SOCP ($\mathbb{Q}$) | Exact $\mathbb{Q}$ Gap | Clarabel (`f64`) |
|---|---|---:|---:|---|
| Classic Lorentz Cone (`Q_3`) | `0` | **0.37 ms** (`7 it`) | `6.00e-09` | `Solved` (`12.74 ms`) |
| Slater-Failing Zero-Face (`Q_4 -> {0}`) | `1` (`1 zeroed`) | **0.17 ms** | `6.00e-09` | `Solved` |
| **Pataki Non-Attainment (`Q_3 -> R_+`)** | `1` (`1 collapsed`) | **0.09 ms** (exact `x=[1,1,0]`) | **`1.00e-09`** | **`AlmostSolved`** (`-2.17e-8`, `29 it`) |
| **Hidden Pair-Row FR (zero-free RHS)** | `1` (`1 collapsed`) | **0.20 ms** (exact `obj=5`) | **`1.00e-09`** | **`AlmostSolved`** (`29 it`) |
| Conic Farkas Infeasibility | `0` | **0.03 ms** | `b^T y = 2 > 0` | `PrimalInfeasible` |
| 20 Random Mixed-Cone Fuzz SOCPs | `0` | **1.19 ms** median | `<= 1e-07` (**20/20 PASS**) | `0.79 ms` median |
| Goldfarb–Iyengar Robust Portfolio (`5A` / `30A`) | `0` | **9–27 ms** / **384 ms** | `1.00e-09` (**VERIFIED**) | `Solved` |

### New in v3.1 (`Lorentz-IFR`) — Extreme Multi-Scale SOCP ($10^{10} \to 10^{400}$) vs. Direct NT-IPM & Rust Clarabel (`float64`)

Reproduced in `bench/test_socp_v31_realram.py` (`bench/results_socp_v31_realram.json`), implementing [Paper 5 (`10.5281/zenodo.25121480`)](https://doi.org/10.5281/zenodo.25121480):

| Multi-Scale SOCP Family | Scale Spread | FacetEx v3.1 `Lorentz-IFR` ($\mathbb{Q}$) | Exact Cert & Gap | Direct `f64` NT-IPM | Rust Clarabel (`f64`) |
|---|---:|---|---|---|---|
| 6-Cone Coupled Ladder ($\mathcal{L}_3^6$) | `1e10` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `OPTIMAL` (`23 it`) | **`PrimalInfeasible` (false!)** |
| 6-Cone Coupled Ladder ($\mathcal{L}_3^6$) | `1e30` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `OPTIMAL` (`34 it`) | **`PrimalInfeasible` (false!)** |
| 6-Cone Coupled Ladder ($\mathcal{L}_3^6$) | `1e60` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `OPTIMAL` (`50 it`) | **`PrimalInfeasible` (false!)** |
| 6-Cone Coupled Ladder ($\mathcal{L}_3^6$) | `1e150` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `MAX_ITER` (`100 it`) | **`PrimalInfeasible` (false!)** |
| 6-Cone Coupled Ladder ($\mathcal{L}_3^6$) | `1e300` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `NUMERICAL_FAIL` | `InsufficientProgress` |
| Hybrid + 1-Cone $\mathbb{Q}(\sqrt{5})$ Core | `1e400` | **`8` it, `2` rds** (`20.6 ms`, Thm 3.1) | **SHA-256 VERIFIED, `gap = 6.2e-439`** | `OVERFLOW` | `NumericalError` |
| Hybrid + Irreducible $S_6$ Core ($\mathcal{L}_3^2$) | `1e400` | **`34` it, `2` rds** (`59.3 ms`, Native $\mathbb{Q}$) | **SHA-256 VERIFIED, `gap = 6.4e-409`** | `OVERFLOW` | `NumericalError` |
| Hybrid + Irreducible $S_{12}$ Core ($\mathcal{L}_3^3$) | `1e400` | **`28` it, `2` rds** (`103.5 ms`, Native $\mathbb{Q}$) | **SHA-256 VERIFIED, `gap = 8.6e-409`** | `OVERFLOW` | `NumericalError` |

*Plus Theorem 3.1 (`13/13` zero-$\sqrt{\cdot}$ single-cone feasibility + `9/9` exact $\mathbb{Q}(\sqrt{D})$ optimization), Theorem 3.2 (`27/27` structured+random $\mathcal{L}_n \times \mathbb{R}_+^p$ exact Farkas + `L_5 x R_+^30` in `28–68 ms` via C11+GMP), and zero-false-positive dovetailing reject-and-retry.*

---

## Verified v2.0 Exact-vs-Exact LP Benchmarks

### Official Linux Head-to-Head — FacetEx vs. SCIP/SoPlex-Exact (`GMP=ON`, GitHub Actions `ubuntu-latest`)

Reproduced publicly in [GitHub Actions Run #48793137852](https://github.com/Facetex/facetex/actions/runs/48793137852) (`bench/results_vs_soplex_linux.json`). SoPlex ran with `-X --int:solvemode=2 --int:syncmode=0 --real:feastol=0 --real:opttol=0`.

| Instance | Bounded Size | FacetEx Alone ($\mathbb{Q}$) | FacetEx Hybrid ($\mathbb{Q}$, cert) | SoPlex-Exact Solve ($\mathbb{Q}$) | SoPlex Wall | FX Hybrid vs. SoPlex |
|---|---:|---:|---:|---:|---:|---:|
| `avgas` | 10×18 | **0.11 ms** | 0.54 ms (0.06) | `<10 ms` (0.00s) | 4.78 ms | sub-ms |
| `afiro` | 27×51 | **0.18 ms** | 0.46 ms (0.16) | `<10 ms` (0.00s) | 4.49 ms | sub-ms |
| `flugpl` | 18×30 | **0.14 ms** | 0.39 ms (0.10) | `<10 ms` (0.00s) | 3.99 ms | sub-ms |
| `lseu` | 28×117 | **0.39 ms** | 0.82 ms (0.22) | `<10 ms` (0.00s) | 4.35 ms | sub-ms |
| `egout` | 97×196 | **0.63 ms** | 0.97 ms (0.48) | `<10 ms` (0.00s) | 5.57 ms | sub-ms |
| `adlittle` | 56×138 | **1.28 ms** | 1.60 ms (0.58) | `<10 ms` (0.00s) | 7.14 ms | <2 ms |
| `e226` | 223×472 | **13.35 ms** | **13.78 ms** (7.83) | 30.0 ms | 37.33 ms | **2.18× faster** |
| `shell` | 535×1,777 | 10.57 ms | **7.88 ms** (2.69) | 10.0 ms | 18.16 ms | **1.27× faster** |
| `25fv47` | 820×1,876 | **731.48 ms** | **299.72 ms** (176.88) | 940.0 ms | 981.88 ms | **3.14× faster** |
| `stair` | 356×614 | **168.80 ms** | **158.13 ms** (148.44) | 1,490.0 ms | 1,515.84 ms | **9.42× faster** |

### Large-Scale Sparse Exact LPs (`1,000 → 5,000` Variables) & Extreme Multi-Scale LPs (`10^16 → 10^200`)

- **`1,200×5,000` Sparse LP (`16,784 NNZ`)**: FacetEx Hybrid certifies HiGHS (`1,718.9 ms`) in **`+22.0 ms` (`+1.3%` overhead)**; FacetEx Standalone solves exact in **`1,539.7 ms`** (faster than float64 HiGHS!) while GLPK Pure & Z3 time out.
- **Extreme Multi-Scale (`10^16 → 10^200`, up to `80×200`)**: FacetEx solves 7/7 instances exact (`8.39 ms` → `1,096.1 ms`), beating Z3 across all 7 cases (`1.1×–20.8×` faster) while HiGHS & GLPK overflow.

---

## Quickstart (Python & CLI)

```python
import facetex as fx

# 1. Exact Rational LP + Zero-Trust Proof Certificate
res = fx.linprog_exact(
    c=[-3, -2], A_ub=[[2, 1], [1, 2]], b_ub=[10, 10],
    bounds=[(0, None), (0, None)], method="hybrid", cert_path="proof.fxcert.json",
)
ok, msg = fx.verify_certificate_file("proof.fxcert.json")
assert ok, msg

# 2. Exact Rational Convex QP (with exact Q >= 0 PSD certificate!)
qp = fx.quadprog_exact(
    Q=[[2, 0], [0, 4]], c=[-2, -8], A_eq=[[1, 1]], b_eq=[3],
    bounds=[(0, 3), (0, 3)], cert_path="qp.fxcert.json",
)
assert fx.verify_certificate_file("qp.fxcert.json")[0]

# 3. Fat-Tail Robust Huber-QP Signal Fitter & Exact Best-K Cardinality Selector
fit = fx.fit_huber_qp(X, y, delta=1.0, l2_reg=0.05, l1_reg=0.01)
best_k = fx.select_best_k_portfolio(returns_matrix, K=3, mode="minvar", w_min_active=0.15, w_max=0.60)

# 4. Exact Facial-Reduction SOCP & Goldfarb-Iyengar Robust Ellipsoidal Portfolio
port = fx.solve_robust_socp_portfolio(
    mu=mu, Sigma=Sigma, n_obs=100, kappa=1.5, vol_cap=0.14,
    lb=0.0, ub=0.35, sum_eq=1.0, cert_path="socp.fxcert.json",
)
assert port.certified_exact and port.verified_ok

# 5. New in v3.1: Exact Single-Cone Q(sqrt(D)), L_n x R_+^p Feasibility & 10^400 Lorentz-IFR
sc = fx.solve_single_cone_socp([[0, 1, 0], [0, 0, 1]], [1, 2], [1, 0, 0])  # exact sqrt(5) in O(n^3)
feas = fx.certify_single_cone_lp_feasibility([[1, 0, 0], [0, 1, 0]], [[1], [0]], [5, 1])
ms = fx.solve_socp_multiscale(A_q, b_q, c_q, cone_dims=[3, 3, 3, 3], cert_path="ms_socp.fxcert.json")
assert ms.certified_exact and fx.verify_certificate_file("ms_socp.fxcert.json")[0]
```

## Research Foundation (Zenodo Preprints)

- **Paper 1:** Active-Window Amortization for Monotone Circuit Walks — [DOI: 10.5281/zenodo.25065383](https://doi.org/10.5281/zenodo.25065383)
- **Paper 2:** Iterative Scale-Invariant Facial Reduction for Multi-Scale LP — [DOI: 10.5281/zenodo.25067036](https://doi.org/10.5281/zenodo.25067036)
- **Paper 3:** Exact Large-RHS $\Delta$-Modular ILP via Gomory Group Collapse — [DOI: 10.5281/zenodo.25068002](https://doi.org/10.5281/zenodo.25068002)
- **Paper 4:** Exact $q$-Independent $P$-Matrix LCP via Principal Facial Reduction — [DOI: 10.5281/zenodo.25068796](https://doi.org/10.5281/zenodo.25068796)
- **Paper 5 (v3.1):** The Algebraic and Geometric Frontier of Real-RAM Second-Order Cone Programming: Galois Obstructions, Failure of Conic Stewart–Todd Finiteness, and Scale-Invariant Block Facial Reduction — [DOI: 10.5281/zenodo.25121480](https://doi.org/10.5281/zenodo.25121480)

## Build & Verify from Source

```powershell
# Build dynamically linked LGPL-compliant libfacetex.dll (0 warnings)
C:\msys64\mingw64\bin\gcc.exe -shared -O3 -std=c11 -Wall -Wextra -static-libgcc `
  -I include -I src -o libfacetex.dll `
  src/fx_core.c src/fx_plcp.c src/fx_lp.c src/fx_sparse.c src/fx_bounded.c src/fx_ilp.c src/fx_qp.c src/fx_socp.c `
  -lgmp -lm

# Run complete v2.0 + v3.0 + v3.1 zero-trust verification suites
.\.venv\Scripts\python.exe bench\fuzz_and_verify_v2.py
.\.venv\Scripts\python.exe bench\fuzz_qp_v3.py
.\.venv\Scripts\python.exe bench\test_robust_bestk_v3.py
.\.venv\Scripts\python.exe bench\test_socp_v3.py
.\.venv\Scripts\python.exe bench\test_socp_v31_realram.py
```
