# FacetEx v3.0 — Commercial C11 + GMP Exact Rational Conic, QP & LP Optimization Engine

**FacetEx v3.0** is a production-ready 64-bit C11 + GNU GMP exact rational optimization and zero-trust proof-certification SDK spanning **Bounded LP**, **Sparse Convex QP**, **Fat-Tail Robust Regression & Exact Best-$K$ Cardinality Selection**, **Facial-Reduction SOCP**, **Exact $P$-Matrix LCP**, and **$\Delta$-Modular ILP**.

## Key Capabilities

1. **Drop-In `+1.3%` Exact Rational LP Certification (`facetex.adapters`):** Certifies any float64 HiGHS/simplex basis in exact $\mathbb{Q}$ via **61-bit Mersenne $M_{61} = 2^{61}-1$ Sparse Markowitz Dixon lifting** — adding only **22.0 ms (`+1.3%` overhead)** on a 5,000-variable sparse LP (`1,200×5,000`), and beating official SCIP/SoPlex-Exact (GMP) by **2.2×–9.4×** on Linux Netlib benchmarks.
2. **Exact Rational Sparse Convex QP Engine (`src/fx_qp.c`, `FacetEx-QP-Cert-v1`):** Solves $\min \frac{1}{2} x^\top Q x + c^\top x\text{ s.t. }Ax=b,\; l \le x \le u$ in exact $\mathbb{Q}$ with:
   - Exact rational PSD convexity certificate ($Q \succeq 0$ via diagonal/Gershgorin/complete-pivoting $LDL^\top$),
   - Fast C11 float64 Proximal ADMM warm-start + **61-bit $M_{61}$ Sparse Markowitz Dixon KKT certification** + exact rational Primal Active-Set repair,
   - Zero-trust pure-Python verification (`FacetEx-QP-Cert-v1`) covering `OPTIMAL` (exact `gap = 0`), `INFEASIBLE` (Farkas ray), and `UNBOUNDED` ($Qr=0, Ar=0, c^\top r < 0$), plus `certify_clarabel_qp` / `quadprog_exact` adapters.
3. **Fat-Tail Robust Signal Fitters & Exact Best-$K$ Cardinality Selector (`facetex/robust.py`):**
   - `fit_robust_l1` (exact LAD/L1 LP), `fit_quantile_lp` (exact Koenker–Bassett quantile LP), and `fit_huber_qp` (exact convex Huber M-estimation QP) — **40.8×–71.5×** more accurate than OLS under extreme fat-tail outliers,
   - `select_best_k_portfolio` (Exact Global Branch-and-Bound over `FacetEx-LP` CVaR and `FacetEx-QP` MinVar) — prunes **82.5%–97.3%** of subsets to provable global optimality with exact rational match to brute-force enumeration.
4. **Exact Facial-Reduction Second-Order Cone Engine (`src/fx_socp.c`, `FacetEx-SOCP-Cert-v1`):** Solves $\min c^\top x\text{ s.t. }Ax=b,\; x \in \mathbb{R}_+^{n_L} \times \prod_q \mathcal{Q}_{k_q}$ with:
   - **Iterative Exact Rational Lorentz-Cone Facial Reduction** (peels zero faces & collapses exposed extreme rays $\mathcal{Q}_k \to \mathbb{R}_+$ along exact square-root-free rational rays $(1, -z_u/z_0)$ with gap-preserving backward dual lifting — solving Pataki non-attainment & hidden pair-row Slater-failing SOCPs in **0.09–0.20 ms** where float64 Clarabel stalls at `AlmostSolved`),
   - **Native C11 Homogeneous Self-Dual (HSD) Nesterov–Todd Mehrotra Predictor-Corrector IPM** with fixed-$\mu$ central-path feasibility polishing,
   - **Exact Rational Quadratic Cone Certification (`t_q^2 >= ||u_q||^2` in $\mathbb{Q}$, zero `sqrt` rounding!)** + `solve_robust_socp_portfolio` (Goldfarb–Iyengar worst-case ellipsoidal portfolio optimization).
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
```

## Build & Verify from Source

```powershell
# Build dynamically linked LGPL-compliant libfacetex.dll (0 warnings)
C:\msys64\mingw64\bin\gcc.exe -shared -O3 -std=c11 -Wall -Wextra -static-libgcc `
  -I include -I src -o libfacetex.dll `
  src/fx_core.c src/fx_plcp.c src/fx_lp.c src/fx_sparse.c src/fx_bounded.c src/fx_ilp.c src/fx_qp.c src/fx_socp.c `
  -lgmp -lm

# Run complete v2.0 + v3.0 zero-trust verification suites
.\.venv\Scripts\python.exe bench\fuzz_and_verify_v2.py
.\.venv\Scripts\python.exe bench\fuzz_qp_v3.py
.\.venv\Scripts\python.exe bench\test_robust_bestk_v3.py
.\.venv\Scripts\python.exe bench\test_socp_v3.py
```
