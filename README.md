# FacetEx v4.5 — Exact Rational Conic, Native C11+GMP Interval-SDP, Coupled LP/SOS $\bowtie$ Mod-$p$, 0–1 Binary ILP Branch-and-Cut & Zero-Dependency 9/9 Lean 4 Proof Engine

[![Zenodo Lean 4 Kernel Proof Archive (Live CI)](https://github.com/Facetex/facetex/actions/workflows/lean-zenodo-archive.yml/badge.svg)](https://github.com/Facetex/facetex/actions/runs/49613622278)
[![FacetEx Core & 9/9 Lean 4 CI](https://github.com/Facetex/facetex/actions/workflows/ci-and-wheels.yml/badge.svg)](https://github.com/Facetex/facetex/actions/runs/50650173094)
[![Live Interactive Verifier](https://img.shields.io/badge/Live%20Lean%204%20%26%20Browser%20Verifier-facetex.github.io-00d4aa)](https://facetex.github.io/facetex/#lean-live)

> **Verified Green CI Runs:**
> - **v4.5.0 Core + All 9/9 Lean 4 Formats (incl. `Hybrid-ModP` & `0-1 Binary ILP`):** https://github.com/Facetex/facetex/actions/runs/50650173094
> - **Full Zenodo Archive Lean 4 + `leanchecker` Run (All 78 Zenodo Certs + 41-File Unconditional CHC `0.3441` Proof):** https://github.com/Facetex/facetex/actions/runs/49613622278

**FacetEx v4.5** is an exact rational optimization and **dual-kernel (Pure-Python + Zero-Dependency Lean 4)** mathematical proof-certification SDK spanning **all 9/9 Lean 4 kernel-verified certificate formats**: **Native C11+GMP Semidefinite Programming (Fraction-Free Bareiss $LDL^\top$, Continuous-Parameter Interval-SDP & Polytope PSD-Exclusion, `SDP-IFR`)**, **Coupled `LP / SOS` $\bowtie$ `Mod-p` Hybrid Proofs (`src/fx_modp.c`, `FacetEx-Hybrid-ModP-Cert-v1`)**, **General Exact 0–1 Binary / Mixed-Binary ILP Branch-and-Cut with Chvátal–Gomory Cuts & $\mathbb{F}_p$ Parity Pruning (`facetex/ilp_binary.py`, `FacetEx-ILP-Cert-v1`)**, **Sum-of-Squares (`SOS`) Global Polynomial Certification**, **Facial-Reduction & $10^{400}$ Multi-Scale `Lorentz-IFR` SOCP**, **Bounded LP**, **Sparse Convex QP**, **Fat-Tail Robust Regression & Exact Best-$K$ Selection**, **Exact $P$-Matrix LCP**, and **$\Delta$-Modular ILP**, with native **`.mps`, `.qps`, `.lp`, `.cbf`, SDPA `.dat-s`/`.dat` (+ `.gz`)** readers and drop-in **`qpsolvers` / `CVXPY`** adapters.

---

## Live Lean 4 Proof Archive — Watch the Zenodo Proofs Check in Your Browser

No installation required. Every proof in **`lean/ZenodoArchive/`** (`78` published Zenodo certificate theorems across `5` papers), **`lean/CHCLean/`** (`41`-file unconditional Order-5 Caccetta–Häggkvist `0.3441 < 0.3465` theorem), and **`lean/LiveDemos/`** (`6` zero-import standalone Lean 4 files) uses **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, and **zero `Lean.ofReduceBool`** — audited strictly to `[Classical.choice, Quot.sound, propext]` and replayed by independent `leanchecker` in [live GitHub Actions CI](https://github.com/Facetex/facetex/actions/workflows/lean-zenodo-archive.yml).

👉 **Interactive Landing Page + Client-Side Exact `BigInt` Verifier:** https://facetex.github.io/facetex/#lean-live

### One-Click Live Lean 4 Web Demos (`live.lean-lang.org` — 1 Complete Theorem Each)
Because `live.lean-lang.org` loads one standalone `.lean` file per URL, each link below runs **1 complete self-contained theorem** from its paper live in your browser (check **`All Messages`** on the right for `#print axioms`, or change any digit near the bottom to watch Lean's kernel reject it). To see **every theorem in every paper compile in full**, open the green Linux CI run: https://github.com/Facetex/facetex/actions/runs/49613622278.

| Live Demo (Click to Run in Lean 4 Web) | Zenodo Paper | Format |
|---|---|---|
| [Run Live: BMN Matrix Quantum Gravity (`λ=1` SOS)](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Facetex/facetex/main/lean/LiveDemos/Demo01_QuantumGravity_BMN_SOS.lean) | Matrix Quantum Gravity v3 ([25195961](https://zenodo.org/records/25195961)) | `FacetEx-SOS-Cert-v1` |
| [Run Live: CHC Order-6 Bernstein Global SOS](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Facetex/facetex/main/lean/LiveDemos/Demo02_CHC_Bernstein_SOS.lean) | Caccetta–Häggkvist Order-6 v1 ([25220293](https://zenodo.org/records/25220293)) | `FacetEx-SOS-Cert-v1` |
| [Run Live: MAX-4-CUT Sharp UG-Hardness SDP](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Facetex/facetex/main/lean/LiveDemos/Demo03_MAX4CUT_SDP.lean) | MAX-4-CUT (`ρ=-1/3`) v2.0 ([25140322](https://zenodo.org/records/25140322)) | `FacetEx-SDP-Cert-v1` |
| [Run Live: 4-Candidate Plurality is Stablest SDP](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Facetex/facetex/main/lean/LiveDemos/Demo04_Plurality_k4_SDP.lean) | Plurality is Stablest v1.0 ([25164968](https://zenodo.org/records/25164968)) | `FacetEx-SDP-Cert-v1` |
| [Run Live: `m=4` Amplituhedra Putinar Interval-SDP](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Facetex/facetex/main/lean/LiveDemos/Demo05_Amplituhedra_Putinar_IntervalSDP.lean) | `m=4` Tree Amplituhedra v5.0 ([25242044](https://zenodo.org/records/25242044)) | `FacetEx-IntervalSDP-Cert-v1` |
| [Run Live: `m=4` Amplituhedra Polytope PSD-Exclusion](https://live.lean-lang.org/#url=https://raw.githubusercontent.com/Facetex/facetex/main/lean/LiveDemos/Demo06_Amplituhedra_PolytopePSD.lean) | `m=4` Tree Amplituhedra v5.0 ([25242044](https://zenodo.org/records/25242044)) | `FacetEx-PolytopePSD-Cert-v1` |

### Complete Unconditional Caccetta–Häggkvist Theorem in Lean 4 (`lean/CHCLean/MainTheorem.lean`)
```lean
theorem CHCLean.caccetta_haggkvist_k3_pure (n : Nat) (hn : 0 < n)
    (adj : Fin n → Fin n → Bool)
    (hIrrefl : ∀ v, adj v v = false)
    (hAsym : ∀ u v, adj u v = true → adj v u = false)
    (hTriFree : ∀ u v w, adj u v = true → adj v w = true → adj w u = false) :
    ∃ v : Fin n, 10000 * outDeg adj v < 3441 * n
```
Proved unconditionally for **all $n \ge 1$** (beating Hladký–Král'–Norin 2017's `0.3465`) over `317` triangle-free 5-vertex host digraphs and `7` exact PSD blocks, with axioms strictly `[Classical.choice, Quot.sound, propext]`.

### Zenodo Paper Lean 4 Archive Summary (`lean/ZenodoArchive/`)

| Zenodo Paper | Record & Version | Lean 4 Kernel Theorems | Source Directory |
|---|---|---:|---|
| **MAX-4-CUT Sharp UG-Hardness (`ρ = -1/3`)** | [25140322](https://zenodo.org/records/25140322) (`v2.0`) | **5 / 5** SDP certs | `lean/ZenodoArchive/Max4Cut_25140322/` |
| **4-Candidate Plurality is Stablest (`ρ ∈ (0, 3/20]`)** | [25164968](https://zenodo.org/records/25164968) (`v1.0`) | **7 / 7** SDP certs | `lean/ZenodoArchive/Plurality_25164968/` |
| **Matrix Quantum Gravity (BMN, 9D YM 97.18% Lüscher, 24D Hessian)** | [25195961](https://zenodo.org/records/25195961) (`v3`) | **33 / 33** single-block SOS/SOCP/SDP/Hessian certs | `lean/ZenodoArchive/QuantumGravity_25195961/` |
| **Caccetta–Häggkvist Order-6 (`0.3420`) & Pure Order-5 (`0.3441`)** | [25220293](https://zenodo.org/records/25220293) (`v1`) | **22 / 22** Bernstein SOS + **End-to-End `CHCLean` Theorem** | `lean/ZenodoArchive/CHC_25220293/` & `lean/CHCLean/` |
| **`m=4` Tree Amplituhedra (Exact 4-Format Certification, v6.0)** | [25251312](https://zenodo.org/records/25251312) (`v6.0`, prev [25242044](https://zenodo.org/records/25242044)) | **52 / 52** in v6.0 bundle (**11** core hosted in repo) | `lean/ZenodoArchive/Amplituhedra_25242044/` |
| **MAX-5-CUT Sharp UG-Hardness (`ρ = -1/4`, `k = 5`)** | [25302201](https://zenodo.org/records/25302201) (`v1.0`) | **36** Lean 4 modules + **105** `.fxcert.json` (`14` LMIs $\le 480\times 480$, `113` 4D SOS) | Zenodo `simplex_k5_max5cut_lean4.tar.xz` |
| **4D Causal Sets & Emergent Spacetime Trilogy (Papers 14–16)** | [25425294](https://zenodo.org/records/25425294) / [25441430](https://zenodo.org/records/25441430) / [25442090](https://zenodo.org/records/25442090) | **67** Lean 4 theorems (`25 + 22 + 20`) + **12** FacetEx SOS/SDP certs | Zenodo Verification Bundles |
| **Composite-Modulus $\mathrm{AC}^0[m]$ & FacetEx v4.5 Formats 8–9** | [25457459](https://zenodo.org/records/25457459) (`v1.0`) | **8 / 8** Hybrid `LP/SOS ⋈ Mod-p` & `0-1 Binary ILP` Lean 4 proofs | `bench/test_lean_v45_hybrid_ilp.py` |
| **Total Ecosystem (17 Zenodo Papers + 12 Science Certs)** | **220+ Lean 4 Kernel Proofs** | **78 Zenodo + CHC `0.3441` + 6 LiveDemos + 12 Science + 8 v4.5 in Repo CI** | `bench/verify_zenodo_lean_archive.py` |

## Key Capabilities

1. **Drop-In `+1.3%` Exact Rational LP Certification (`facetex.adapters`):** Certifies any float64 HiGHS/simplex basis in exact $\mathbb{Q}$ via **61-bit Mersenne $`M_{61} = 2^{61}-1`$ Sparse Markowitz Dixon lifting** — adding only **22.0 ms (`+1.3%` overhead)** on a 5,000-variable sparse LP (`1,200×5,000`), and beating official SCIP/SoPlex-Exact (GMP) by **2.2×–9.4×** on Linux Netlib benchmarks.
2. **Exact Rational Sparse Convex QP Engine (`src/fx_qp.c`, `FacetEx-QP-Cert-v1`):** Solves $`\min \frac{1}{2} x^\top Q x + c^\top x\;\text{s.t.}\;Ax=b,\; l \le x \le u`$ in exact $\mathbb{Q}$ with:
   - Exact rational PSD convexity certificate ($Q \succeq 0$ via diagonal/Gershgorin/complete-pivoting $LDL^\top$),
   - Fast C11 float64 Proximal ADMM warm-start + **61-bit $`M_{61}`$ Sparse Markowitz Dixon KKT certification** + exact rational Primal Active-Set repair,
   - Zero-trust pure-Python verification (`FacetEx-QP-Cert-v1`) covering `OPTIMAL` (exact `gap = 0`), `INFEASIBLE` (Farkas ray), and `UNBOUNDED` ($Qr=0, Ar=0, c^\top r < 0$), plus `certify_clarabel_qp` / `quadprog_exact` adapters.
3. **Fat-Tail Robust Signal Fitters & Exact Best-$K$ Cardinality Selector (`facetex/robust.py`):**
   - `fit_robust_l1` (exact LAD/L1 LP), `fit_quantile_lp` (exact Koenker–Bassett quantile LP), and `fit_huber_qp` (exact convex Huber M-estimation QP) — **40.8×–71.5×** more accurate than OLS under extreme fat-tail outliers,
   - `select_best_k_portfolio` (Exact Global Branch-and-Bound over `FacetEx-LP` CVaR and `FacetEx-QP` MinVar) — prunes **82.5%–97.3%** of subsets to provable global optimality with exact rational match to brute-force enumeration.
4. **Exact Facial-Reduction & Multi-Scale Lorentz-IFR SOCP Engine (`src/fx_socp.c`, `facetex/socp_exact.py`, `FacetEx-SOCP-Cert-v1`):**
   - **Native C11+GMP Facial-Reduction SOCP (`solve_socp`):** Iterative exact rational Lorentz-cone facial reduction (solving Pataki non-attainment & hidden pair-row Slater-failing SOCPs in **0.09–0.20 ms** where float64 Clarabel stalls at `AlmostSolved`) + HSD Nesterov–Todd IPM + exact rational squared-cone certification (`t_q^2 >= ||u_q||^2`, zero `sqrt` rounding!) + `solve_robust_socp_portfolio`.
   - **New in v3.1 — Exact Real-RAM Single-Cone & $`\mathcal{L}_n \times \mathbb{R}_+^p`$ Solvers (Paper 5 Theorems 3.1 & 3.2):** `solve_single_cone_socp` classifies 4-way feasibility over $`\mathcal{L}_n`$ in $O(n^3)$ with **zero square roots** and solves single-cone optimization exactly in $\mathbb{Q}(\sqrt{D})$ ($`\le 1\sqrt{\cdot}`$) with exact rational inner certificates; `certify_single_cone_lp_feasibility` decides exact 4-way feasibility + explicit conic Farkas certificates for $`\mathcal{L}_n \times \mathbb{R}_+^p`$ accelerated by native C11+GMP `solve_lp_bounded` & `solve_qp_bounded`.
   - **New in v3.1 — $10^{10}$–$10^{400}$ Block-Scale-Invariant `Lorentz-IFR` (`solve_socp_multiscale`, Paper 5 Theorem 6.2):** Interior-regularized probes + exact rational block facial peeling + native C11+GMP core certification achieves **strictly spread-invariant `25` Newton steps** across $10^{10}$–$10^{300}$ (exact `gap = 0`) and produces **zero-trust SHA-256 verified rational proofs** across $10^{400}$ dynamic range on irreducible $`S_6`$ ($`\mathcal{L}_3^2`$) and $`S_{12}`$ ($`\mathcal{L}_3^3`$) Galois cores where Rust Clarabel falsely reports `PrimalInfeasible` or `NumericalError`.
5. **New in v4.0 — Exact Zero-Square-Root SDP, Sum-of-Squares (SOS) & $10^{400}$ `SDP-IFR` (`facetex/sdp_exact.py`, `FacetEx-SDP-Cert-v1`, `FacetEx-SOS-Cert-v1`, [Paper 6](https://doi.org/10.5281/zenodo.25131088)):**
   - **Zero-Square-Root $O(n^3)$ Pivoted Congruence (`certify_psd_ldl`):** Decides $`X \in \mathbb{S}_+^n`$ / $`\mathbb{S}_{++}^n`$ in pure field arithmetic $(+,-,\times,\div)$ with exact rational $`P^\top X P = L\,\mathrm{diag}(D)\,L^\top`$ factors, exact rational kernel/range bases, or explicit separation witnesses $v^\top X v < 0$.
   - **Rigorous Dual-Bound & Pataki Facial-Reduction Certification (`certify_sdp_dual_bound`, `certify_sdp_fr_chain`):** Converts floating-point SDP solutions into 100% rigorous zero-float-error exact $\mathbb{Q}$ upper/lower bounds (`5.05e-13` on Quantum CHSH, `2.02e-10` on NPA `1+AB` Tilted CHSH, `3.22e-13` on Lovász $`\vartheta(C_5)`$, exact `gap = 0` on Petersen $`\vartheta(P_{10})=4`$) and resolves Pataki high-singularity-degree ($`d_{\mathrm{sing}} \le n-1`$) positive-duality-gap and weakly infeasible SDPs where direct `float64` NT-IPM silently returns 100%-wrong false optima.
   - **Exact Rational Sum-of-Squares (`certify_sos_polynomial`):** Peyrl–Parrilo minimum-norm orthogonal rational Gram projection + exact zero-sqrt $LDL^\top$ yields explicit human-checkable identities $`p(x) - \gamma \equiv \sum_k d_k q_k(x)^2`$ ($`d_k \in \mathbb{Q}_{>0},\; q_k \in \mathbb{Q}[x]`$) verified term-by-term over $\mathbb{Q}$.
   - **Scale-Invariant Multi-Block `SDP-IFR` (`solve_sdp_multiscale`):** Strictly spread-invariant `24` Newton steps across $10^{10}$–$10^{300}$ (`EXACT_Q`), exact non-Lorentz $`(\mathbb{S}_+^3)^4`$ at $10^{150}$, and $10^{400}$-spread hybrids coupled to non-solvable $`S_6`$ $`\mathbb{S}_+^3`$ cores.
6. **Zero-Trust Proof Certificates (`facetex-verify`, `facetex/verify.py`, `bench/verify_fxcert_sdp_standalone.py`):** Exports SHA-256 tamper-evident JSON certificates across all **9/9 formats** (`FacetEx-Cert-v1`, `FacetEx-QP-Cert-v1`, `FacetEx-SOCP-Cert-v1`, `FacetEx-SDP-Cert-v1`, `FacetEx-SOS-Cert-v1`, `FacetEx-IntervalSDP-Cert-v1`, `FacetEx-PolytopePSD-Cert-v1`, `FacetEx-Hybrid-ModP-Cert-v1`, `FacetEx-ILP-Cert-v1`) independently verified by pure-Python `fractions.Fraction` auditors with zero C/DLL/solver dependencies (including a standalone zero-dependency referee script).
7. **New in v4.2 — Native C11+GMP Interval-SDP & Polytope PSD-Exclusion (`src/fx_sdp.c`, `FacetEx-IntervalSDP-Cert-v1`, `FacetEx-PolytopePSD-Cert-v1`):**
   - **Fraction-Free Symmetric Bareiss $O(n^3)$ $LDL^\top$ (`fx_sdp_certify_psd_ldl_str`):** Zero inner-loop GCDs over $\mathbb{Z}$ with Markowitz min-degree + bitsize pivoting and automatic `mpq_t` fallback for ultra-wide prime LCMs.
   - **Continuous-Parameter Interval-Matrix PSD Certification (`certify_interval_psd`, `certify_interval_spectral_ub`):** Margin-aware adaptive dyadic snapping, exact asymmetric diagonal flooring, and relative-diagonal Perron–Frobenius $D$-scaled Rump/SOS diagonal padding (strictly dominating unscaled Gershgorin and Frobenius on multi-scale matrices, with zero square roots!).
   - **Polytope / Simplex PSD-Exclusion (`certify_polytope_psd_exclusion`, `certify_polytope_psd_exclusion_batch`):** Certifies $`\mathrm{conv}(\bigcup_k [S_{\mathrm{lo}}^{(k)}, S_{\mathrm{hi}}^{(k)}]) \cap \mathbb{S}_+^d = \emptyset`$ using rank-1 ($w w^\top$) or automatically discovered higher-rank spectraplex PSD witnesses ($W \succeq 0$), plus high-throughput native C11+GMP batch verification.
8. **Zero-Dependency Lean 4 Kernel Proof Bridge (`lean/FacetExLean/`, `facetex/lean_bridge.py`, `--lean-verify` — Upgraded in v4.5 to `9/9` Formats!):**
   - Formally proves soundness over **any ordered field `[OrderedField K]`** ($\mathbb{Q}, \mathbb{R}, \dots$) for **all `9/9` FacetEx `.fxcert.json` formats** (LP, Convex QP, Zero-Sqrt SOCP, SDP + Pataki FR, SOS, Continuous Interval-SDP, Polytope PSD-Exclusion, Coupled `LP/SOS` $\bowtie$ `Mod-p`, and Exact 0–1 Binary/Mixed-Binary ILP Branch-and-Cut) with **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, and **zero `Lean.ofReduceBool`**.
   - Compiles any `.fxcert.json` into a clean, human-readable `.lean` proof module (`--lean-out`) and verifies it end-to-end inside Lean 4's kernel + `#print axioms` + independent `leanchecker` replay (`facetex-verify proof.fxcert.json --lean-verify` or `facetex-cli ... --lean-verify`).
9. **Native C11 $\mathbb{F}_p$ Engine & Coupled `LP / SOS` $\bowtie$ `Mod-p` Hybrid Proof Engine (`src/fx_modp.c`, `facetex/hybrid_modp.py`, `lean/FacetExLean/HybridModP.lean`, `FacetEx-Hybrid-ModP-Cert-v1`):**
   - **Native C11 Finite-Field Elimination & Proof Tracker (`solve_modp_linear`):** 64-bit bit-packed XOR Gauss–Jordan RREF fast path for $p = 2$ and overflow-free modular RREF for any prime $2 < p < 2^{30}$, tracking exact row combinations $T$ to emit self-verified $\mathbb{F}_p$ Nullstellensatz refutations ($y^\top A \equiv 0,\; y^\top b \equiv 1 \pmod p$), exact unit deductions, exact binary 2-variable parity locks ($x_j + x_k \equiv r \pmod 2$), and elimination-order projected congruences.
   - **Coupled `LP` $\bowtie$ `Mod-p` & `SOS_2` $\bowtie$ `Mod-p` Zero-Trust Refutation (`certify_hybrid_lp_modp_infeasibility`, `certify_hybrid_sos_modp_infeasibility`):** Eliminates the parity/XOR blind spot of pure LP and pure Sum-of-Squares without external Python dependencies (pure stdlib + `libfacetex.dll`!). Exports SHA-256 `FacetEx-Hybrid-ModP-Cert-v1` certificates verified in pure Python AND in Lean 4 (`FacetExLean.HybridModP` + `leanchecker`).
   - **Verified Showcase (`bench/test_hybrid_modp_v44.py`, `6/6` + `6/6` tamper rejections PASS):** On the 40–44-variable Möbius–Kantor $\mathrm{PHP}_4^4 + \text{Tseitin 3-XOR}$ instance (where pure LP, pure $\mathrm{SOS}_2$, and pure $\mathbb{F}_2$ are each individually feasible/blind!), coupled `LP` $\bowtie$ `Mod-2` certifies infeasibility with **zero hints in `16.3 ms`** and coupled `SOS_2` $\bowtie$ `Mod-2` certifies with **zero hints in `45.1 ms`**.
10. **New in v4.5 — General Exact 0–1 Binary / Mixed-Binary ILP Branch-and-Cut Optimizer (`facetex/ilp_binary.py`, `lean/FacetExLean/BinaryILP.lean`, `FacetEx-ILP-Cert-v1`):**
   - **Unified Exact Branch-and-Cut (`solve_ilp_binary`):** Combines FacetEx's exact bounded LP (`src/fx_bounded.c`), exact rational **Chvátal–Gomory (CG) fractional cuts** certified by explicit bounded-LP dual multipliers $u_{\text{dual}}$ (tightening fractional LP vertices like Knapsack-8 and Odd-Cycle MIS-7 down to **1 node / 0 branches**!), and native C11 $\mathbb{F}_p$ parity pruning (`src/fx_modp.c`) with zero external Python dependencies.
   - **Complete Proof-Tree Certificates (`FacetEx-ILP-Cert-v1`):** Exports a tamper-evident SHA-256 recursive proof tree (`branch`, `leaf_bound`, `leaf_farkas`, `leaf_modp`, `leaf_modp_residue`) + root CG cuts + integer LP-to-Mod-$p$ lifts, verified independently in pure Python (`bench/test_ilp_binary_v45.py`, `7/7` + `7/7` tamper rejections PASS) AND inside Lean 4's kernel over any ordered field `K` (`bench/test_lean_v45_hybrid_ilp.py`, `8/8` Formats 8 & 9 PASS with `leanchecker` replay!).
11. **Specialized Exact Engines & LGPLv3 Packaging:** Extreme $10^{16}$–$10^{200}$ Multi-Scale LP (`src/fx_lp.c`), Exact $P$-Matrix LCP (`src/fx_plcp.c`), Exact $\Delta$-Modular ILP (`src/fx_ilp.c`), and dynamically linked GNU GMP (`libgmp-10.dll` / `libgmp.so.10`) with cross-platform CI (including a dedicated `lean-kernel-verify` Linux CI job).

---

## New in v4.2 — Real-World Open-Problem Proof Audit: 4-Candidate "Plurality is Stablest" on $\rho \in (0, 3/20]$

Reproduced in `bench/benchmark_plurality_k4_v42.py` (`bench/results_plurality_k4_v42.json`) re-auditing all **70 spectral LMIs** (5 contiguous rational slabs covering $\rho \in (0, 3/20]$, orders `3×3` up to `156×156`) and all **8,112 Procrustes-PSD 5-simplices** (`48,672` interval $3 \times 3$ matrices) from [Henry (2026), DOI: 10.5281/zenodo.25164968](https://doi.org/10.5281/zenodo.25164968):

| Metric (Full $k=4$ Plurality Dual-Engine Audit) | FacetEx v4.1 (Pure-Python `Fraction`) | FacetEx v4.2 (Native C11+GMP Bareiss) | Speedup / Improvement |
|---|---:|---:|---:|
| **All 70 LMIs C Bareiss $LDL^\top$ core** | ~210 s (pure Python) | **1.839 s** (`70/70 PASS`) | **>100× faster core** |
| **All 70 LMIs cert + pack + pure-Python SHA-256 verify** | 413.92 s | **24.91 s** (`12.67s` cert + `11.75s` verify) | **16.6× faster** |
| **Peak exact rational pivot bit-length (`156×156`)** | 4,194 bits | **921 bits** (dyadic snap + $D$-scaled SOS) | **4.55× smaller pivots** |
| **All 8,112 Procrustes-PSD 5-simplices (core batch)** | 10.34 s | **0.413 s** (`8,112/8,112`, `0` retries) | **25.0× faster** |
| **Total end-to-end audit (incl. all pure-Python verifications)** | 424.26 s | **34.42 s** (core cert: `13.97 s`) | **12.3× end-to-end (`30.4×` core)** |
| **Exact $\mathbb{Q}$ slab budget slack (Slabs 1–4)** | `0.001867–0.002257` | **`0.001874–0.002273`** (`70/70` $D$-scaled) | **Strictly tighter on all 4 slabs** |

---

## New in v4.1 — Official Maros–Mészáros Convex QP Benchmark (`high_accuracy` $\le 10^{-9}$), Industry Formats & `qpsolvers` Adapter

Reproduced in `bench/benchmark_maros_meszaros.py` (full report in [`bench/MAROS_MESZAROS_REPORT.md`](bench/MAROS_MESZAROS_REPORT.md)) on the official [`qpsolvers/maros_meszaros_qpbenchmark`](https://github.com/qpsolvers/maros_meszaros_qpbenchmark) suite (`high_accuracy`: primal, dual, and duality gap $\le 10^{-9}$):

| Solver | Arithmetic | `maros_meszaros_dense` (62) | `maros_meszaros_dense_posdef` | Exact $\mathbb{Q}$ Proof? |
|---|---|---:|---:|---|
| **FacetEx v4.1 (Exact $\mathbb{Q}$)** | **Exact $\mathbb{Q}$ (`gap == 0`)** | **87.1% (54/62)** *(88.5% of 61 convex)* | **100.0% (23/23)** *(19/19 official)* | **Yes (SHA-256)** |
| **FacetEx v4.1 (`float64` cast)** | Exact $\mathbb{Q} \to$ `float64` | **77.4% (48/62)** *(6 ULP-floor cases)* | **91.3% (21/23)** | **Yes (SHA-256)** |
| PIQP 0.4.1 *(official #1)* | `float64` | 80.6% (50/62) | 84.2% (16/19) | No |
| ProxQP 0.6.6 *(official #2)* | `float64` | 75.8% (47/62) | 78.9% (15/19) | No |
| Clarabel 0.11.1 *(head-to-head)* | `float64` | 74.2% (46/62) | 82.6% (19/23) | No |
| SCS 3.2.6 | `float64` | 67.7% (42/62) | 84.2% (16/19) | No |
| OSQP / Gurobi / HiGHS *(official)* | `float64` | 41.9% / 16.1% / 0.0% | 63.2% / 10.5% / 0.0% | No |

- **Median exact certification time (`dense`):** `86.5 ms` (**47/54** in 1 KKT solve; **52/54** in $\le 2$ KKT solves); **11 wins** certified exact $\mathbb{Q}$ where Clarabel 0.11.1 fails `high_accuracy`; **15/15** showcase SHA-256 `FacetEx-QP-Cert-v1` proofs independently verified (up to 2,999-bit denominators on `QPCSTAIR`).
- **Exact benchmark discoveries:** `VALUES.mat` in the official convex QP suite is mathematically non-convex (60 negative eigenvalues at `-1.2734e-05`, proved `NONCONVEX_Q`); and 6 certified instances (`QISRAEL`, `QPCBOEI2`, `QGROW7`, `QPCBOEI1`, `QSTAIR`, `QSCAGR25`) hit a `1–4 ULP` IEEE-754 `float64` quantization floor above `1e-9` even at the exact $\mathbb{Q}$ optimum (`gap == 0`).
- **Industry Formats & `qpsolvers` Drop-In:** Added full exact-rational `.mps`/`.qps` (constrained QP + `N`-row RHS offset), SDPA `.dat-s`/`.dat`, CBF `.cbf` (LP, SOCP `Q`/`QR`, Primal `PSDVAR`, Dual `PSDCON`), transparent `.gz` support, upgraded `facetex-cli`, and `facetex.qpsolvers_adapter` (`facetex_solve_problem`, `facetex_solve_qp`).

---

## Certified Mathematical & Scientific Proofs (`bench/science_certs/` & `lean/Certs/`)

Reproduced in `bench/certify_science_bounds.py` and independently audited (`12/12 PASS`) across **two independent trust bases**:
1. The standalone zero-dependency pure-Python `fractions.Fraction` referee script `bench/verify_fxcert_sdp_standalone.py`.
2. **Zero-Dependency Lean 4 Kernel Verification (`lean/FacetExLean/`, `facetex/lean_bridge.py`, `bench/verify_science_certs_lean.py`):** All `12/12` certificates compile to human-readable, zero-obfuscation Lean 4.37.0 theorems valid over **any ordered field** `[OrderedField K]` ($\mathbb{Q}, \mathbb{R}, \dots$), proved strictly inside Lean's kernel via `by decide` (**zero** Mathlib, **zero** `sorry`, **zero** `native_decide`, **zero** `Lean.ofReduceBool`), audited via `#print axioms` (`[propext, Classical.choice, Quot.sound]` only), independently replayed from an empty environment via `leanchecker --fresh Certs.AllScienceCerts`, and verified against `4/4` adversarial tamper rejections (all semantically rejected by `decide`).

| # | Domain / Theorem | Certified Exact $\mathbb{Q}$ Bound / Identity | Gap / Excess | Certificate |
|---:|---|---|---:|---|
| 1 | **Quantum Physics:** CHSH / Tsirelson Bound ($2\sqrt{2}$) | $\mathrm{CHSH} \le 2.828427124746696$ | `5.05e-13` | `01_quantum_chsh_tsirelson.fxcert.json` |
| 2 | **Quantum Physics:** Tilted CHSH ($\alpha=1$, NPA $1+AB$, $`\mathbb{S}_+^9`$) | $`\mathrm{CHSH}_{\alpha=1} \le 3.162277660370216`$ ($\sqrt{10}$) | `2.02e-10` | `02_quantum_tilted_chsh_npa1ab.fxcert.json` |
| 3 | **Info Theory:** Shannon Capacity / Lovász $`\vartheta(C_5)`$ ($\sqrt{5}$) | $`\Theta(C_5) \le \frac{2205578569}{986364722} = 2.236067977500112`$ | `3.22e-13` | `03_lovasz_theta_C5_shannon.fxcert.json` |
| 4 | **Combinatorics:** Petersen Graph $`\vartheta(P_{10})`$ | **EXACT OPTIMAL** $`\alpha(P_{10}) = \vartheta(P_{10}) = 4`$ | `0` (exact) | `04_lovasz_theta_petersen_exact4.fxcert.json` |
| 5 | **Global Opt (SOS):** Six-Hump Camel on $\mathbb{R}^2$ | $`f(x,y) \ge -\frac{1011237826}{980234429} = -1.031628553418`$ (`7` squares) | `9.99e-08` | `05_sos_six_hump_camel_global_bound.fxcert.json` |
| 6 | **Hilbert's 17th (SOS):** Motzkin $(x^2+y^2+1)M(x,y) \ge 0$ | Exact $\mathbb{Q}$ SOS identity (`5` rational squares) | `0` (exact) | `06_sos_hilbert17_motzkin.fxcert.json` |
| 7 | **Nonlinear Control (SOS):** Global Lyapunov $-\dot{V} \ge 0$ | Exact $\mathbb{Q}$ SOS identity (`5` rational squares) | `0` (exact) | `07_sos_nonlinear_lyapunov_stability.fxcert.json` |
| 8 | **Degenerate SDP:** Pataki $`d_{\mathrm{sing}} = 3`$ Duality Gap | **EXACT FR OPTIMAL** $`p^* = 1`$ (std dual $`d^* = 0`$) | `0` (reduced) | `08_pataki_dsing3_duality_gap.fxcert.json` |
| 9 | **Discrete Geometry:** 8D $`E_8`$ Kissing Number $`\tau_8 \le 240`$ | Exact 8D Gegenbauer $\ge 0$, $`f(1)/c_0 = 240`$, exact SOS | `0` (exact) | `09_sos_e8_kissing_number_240.fxcert.json` |
| 10 | **Harmonic Analysis (Interval-SDP):** $k=4$ Plurality Slab $[7/50, 3/20]$ LMI | Uniform $`I_6 - M(\rho) \succ 0`$ (`10b` snap, $D$-scaled SOS) | `0` (exact slab) | `10_plurality_k4_slab4_region1_interval_lmi.fxcert.json` |
| 11 | **Geometric Inequality (Polytope-PSD):** $k=4$ Plurality Procrustes 5-Simplex | $`\mathrm{conv}(\bigcup_k [S_{\mathrm{lo}}^{(k)}, S_{\mathrm{hi}}^{(k)}]) \cap \mathbb{S}_+^3 = \emptyset`$ (`w^T S w <= -0.0313`) | `0` (exact $\mathbb{Q}$) | `11_plurality_k4_procrustes_simplex_exclusion.fxcert.json` |
| 12 | **Conic Geometry (Polytope-PSD):** Rank-2-Only Spectraplex Exclusion | Auto-discovered $`W \succeq 0`$ (rank 2, no rank-1 exists!), `<= -49/100` | `0` (exact $\mathbb{Q}$) | `12_polytope_rank2_spectraplex_exclusion.fxcert.json` |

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
| 6-Cone Coupled Ladder ($`\mathcal{L}_3^6`$) | `1e10` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `OPTIMAL` (`23 it`) | **`PrimalInfeasible` (false!)** |
| 6-Cone Coupled Ladder ($`\mathcal{L}_3^6`$) | `1e30` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `OPTIMAL` (`34 it`) | **`PrimalInfeasible` (false!)** |
| 6-Cone Coupled Ladder ($`\mathcal{L}_3^6`$) | `1e60` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `OPTIMAL` (`50 it`) | **`PrimalInfeasible` (false!)** |
| 6-Cone Coupled Ladder ($`\mathcal{L}_3^6`$) | `1e150` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `MAX_ITER` (`100 it`) | **`PrimalInfeasible` (false!)** |
| 6-Cone Coupled Ladder ($`\mathcal{L}_3^6`$) | `1e300` | **`25` it, `3` rds** (`CERTIFIED_EXACT_Q`) | **SHA-256 VERIFIED, `gap = 0`** | `NUMERICAL_FAIL` | `InsufficientProgress` |
| Hybrid + 1-Cone $\mathbb{Q}(\sqrt{5})$ Core | `1e400` | **`8` it, `2` rds** (`20.6 ms`, Thm 3.1) | **SHA-256 VERIFIED, `gap = 6.2e-439`** | `OVERFLOW` | `NumericalError` |
| Hybrid + Irreducible $`S_6`$ Core ($`\mathcal{L}_3^2`$) | `1e400` | **`34` it, `2` rds** (`59.3 ms`, Native $\mathbb{Q}$) | **SHA-256 VERIFIED, `gap = 6.4e-409`** | `OVERFLOW` | `NumericalError` |
| Hybrid + Irreducible $`S_{12}`$ Core ($`\mathcal{L}_3^3`$) | `1e400` | **`28` it, `2` rds** (`103.5 ms`, Native $\mathbb{Q}$) | **SHA-256 VERIFIED, `gap = 8.6e-409`** | `OVERFLOW` | `NumericalError` |

*Plus Theorem 3.1 (`13/13` zero-$`\sqrt{\cdot}`$ single-cone feasibility + `9/9` exact $\mathbb{Q}(\sqrt{D})$ optimization), Theorem 3.2 (`27/27` structured+random $`\mathcal{L}_n \times \mathbb{R}_+^p`$ exact Farkas + `L_5 x R_+^30` in `28–68 ms` via C11+GMP), and zero-false-positive dovetailing reject-and-retry.*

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

# 5. Exact Single-Cone Q(sqrt(D)), L_n x R_+^p Feasibility & 10^400 Lorentz-IFR
sc = fx.solve_single_cone_socp([[0, 1, 0], [0, 0, 1]], [1, 2], [1, 0, 0])  # exact sqrt(5) in O(n^3)
feas = fx.certify_single_cone_lp_feasibility([[1, 0, 0], [0, 1, 0]], [[1], [0]], [5, 1])
ms = fx.solve_socp_multiscale(A_q, b_q, c_q, cone_dims=[3, 3, 3, 3], cert_path="ms_socp.fxcert.json")
assert ms.certified_exact and fx.verify_certificate_file("ms_socp.fxcert.json")[0]

# 6. Exact Zero-Sqrt SDP Dual Bounds, SOS Polynomial Proofs & v4.2 Interval-SDP / Polytope Exclusion
sos = fx.certify_sos_polynomial(
    {(4,): 1, (3,): -4, (2,): 6, (1,): -4, (0,): 2}, ["x"], [(0,), (1,), (2,)],
    target_lower_bound=1, cert_path="sos_proof.fxcert.json",
)
iv = fx.certify_interval_spectral_ub(M_lo, M_hi, theta=1, cert_path="slab_lmi.fxcert.json")
poly = fx.certify_polytope_psd_exclusion(S_lo_verts, S_hi_verts, cert_path="poly_excl.fxcert.json")
assert sos.certified_exact and iv.certified and poly.certified

# 7. New in v4.4: Native C11 F_p Solver & Coupled LP / SOS |><| Mod-p Hybrid Proofs
mp = fx.solve_modp_linear(m=3, n=2, p=2, rows=[0, 0, 1, 2], cols=[0, 1, 0, 1], vals=[1, 1, 1, 1], b=[1, 1, 1])
assert (not mp.feasible) and mp.cert_y == [1, 1, 1]  # self-verified GF(2) refutation!
hyb = fx.certify_hybrid_lp_modp_infeasibility(
    n=n, lp_rows=lp_r, lp_cols=lp_c, lp_vals=lp_v, lp_b=lp_b, lb=lb, ub=ub,
    modp_rows=mp_r, modp_cols=mp_c, modp_vals=mp_v, modp_b=mp_b, p=2,
    cert_path="hybrid_modp.fxcert.json",
)
assert hyb.certified_exact and fx.verify_certificate_file("hybrid_modp.fxcert.json")[0]
# 8. New in v4.5: Exact 0-1 Binary / Mixed-Binary ILP Branch-and-Cut + 9/9 Lean 4 Bridge
ilp = fx.solve_ilp_binary(
    c=[-10, -13, -18, -31], A_ub=[[2, 3, 4, 7]], b_ub=[9],
    use_cg_cuts=True, cert_path="knapsack_ilp.fxcert.json",
)
assert fx.verify_certificate_file("knapsack_ilp.fxcert.json")[0]
assert fx.verify_fxcert_in_lean("knapsack_ilp.fxcert.json").ok
```

## Research Foundation (17 Zenodo Preprints)

- **Paper 1:** Active-Window Amortization for Monotone Circuit Walks — [DOI: 10.5281/zenodo.25065383](https://doi.org/10.5281/zenodo.25065383)
- **Paper 2:** Iterative Scale-Invariant Facial Reduction for Multi-Scale LP — [DOI: 10.5281/zenodo.25067036](https://doi.org/10.5281/zenodo.25067036)
- **Paper 3:** Exact Large-RHS $\Delta$-Modular ILP via Gomory Group Collapse — [DOI: 10.5281/zenodo.25068002](https://doi.org/10.5281/zenodo.25068002)
- **Paper 4:** Exact $q$-Independent $P$-Matrix LCP via Principal Facial Reduction — [DOI: 10.5281/zenodo.25068796](https://doi.org/10.5281/zenodo.25068796)
- **Paper 5 (v3.1):** The Algebraic and Geometric Frontier of Real-RAM Second-Order Cone Programming: Galois Obstructions, Failure of Conic Stewart–Todd Finiteness, and Scale-Invariant Block Facial Reduction — [DOI: 10.5281/zenodo.25121480](https://doi.org/10.5281/zenodo.25121480)
- **Paper 6 (v4.0):** The Algebraic and Geometric Frontier of Real-RAM Semidefinite Programming: Single-Cone Galois Obstructions, Failure of PSD Stewart–Todd Finiteness, and Scale-Invariant Matrix Facial Reduction — [DOI: 10.5281/zenodo.25131088](https://doi.org/10.5281/zenodo.25131088)
- **Paper 7 (Matrix Quantum Gravity, v3):** Zero-Trust Exact Rational Certification in Matrix Quantum Gravity: Emergent 3D Fuzzy-Sphere Geometry, Hilbert-17th Duality, and Degree-8 Planar Bootstraps (`78` exact $\mathbb{Q}$ certificates, `33/33` single-block SOS/SOCP/SDP/24D-Hessian theorems Lean 4 kernel-verified, `97.18%` of Lüscher's 9D massless $SU(2)$ Yang–Mills mass gap, first $\mathbb{Q}$-proofs of strict spontaneous 3D chiral emergence $`w_3 < 0`$) — [DOI: 10.5281/zenodo.25195961](https://doi.org/10.5281/zenodo.25195961)
- **Paper 8 (MAX-4-CUT Sharp UG-Hardness, $k=4, \rho=-1/3$, v2.0):** Dual-Engine Computer-Assisted Proof of the $4$-Candidate Gaussian Simplex Noise-Stability Conjecture at $\rho = -1/3$ Across All Dimensions $\mathbb{R}^n$ (`5/5` Lean 4 kernel-verified) — [DOI: 10.5281/zenodo.25140322](https://doi.org/10.5281/zenodo.25140322)
- **Paper 9 (4-Candidate Plurality is Stablest, v1.0):** Dual-Engine Computer-Assisted Proof of the $4$-Candidate Gaussian "Plurality is Stablest" Conjecture for $\rho \in (0, 3/20]$ Across All Dimensions $\mathbb{R}^n$ (`70` continuous-slab LMIs up to `156×156`, `8,112` Procrustes-PSD 5-simplices, `7/7` core SDPs Lean 4 kernel-verified) — [DOI: 10.5281/zenodo.25164968](https://doi.org/10.5281/zenodo.25164968)
- **Paper 10 (Planar Unit-Distance $m_1(\mathbb{R}^2)$, v1.0):** Zero-Trust Exact Rational Certification of the Planar Unit-Distance Independence Bound $m_1(\mathbb{R}^2) \le 0.243784$ — [DOI: 10.5281/zenodo.25156794](https://doi.org/10.5281/zenodo.25156794)
- **Paper 11 (Caccetta–Häggkvist $k=3$, v1):** Unconditional Order-6 Flag-Algebraic Proof of $0.3420$ (`22/22` Bernstein SOS Lean 4 kernel-verified) + Full End-to-End Lean 4 Formalization of Order-5 Pure Bound `0.3441 < 0.3465` (`CHCLean.caccetta_haggkvist_k3_pure`) — [DOI: 10.5281/zenodo.25220293](https://doi.org/10.5281/zenodo.25220293)
- **Paper 12 (`m=4` Tree Amplituhedra, v6.0):** Positive Geometry of Physical `m=4` Tree Amplituhedra: Eight Infinite Families (`A_{n,7,4}`), All-`b` Excess-`<=3`, 32-Dimensional `A_{15,8,4}(Z)`, and **52/52 Standalone Zero-Mathlib Lean 4 Kernel Proofs** (`FacetExLean.LPFast` up to `40×3,210` LPs, SOS, Continuous Interval-SDP & Polytope PSD-Exclusion) — [DOI: 10.5281/zenodo.25251312](https://doi.org/10.5281/zenodo.25251312)
- **Paper 13 (MAX-5-CUT Sharp UG-Hardness, $k=5, \rho=-1/4$):** The Standard Simplex Conjecture for $k = 5$ at $\rho = -1/4$ and Sharp Unique-Games Hardness of MAX-5-CUT: Triple-Layer Directed-Rounding, FacetEx Exact $\mathbb{Q}/\mathbb{Z}$ (`14/14` LMIs up to `480×480`, `113/113` 4D Putinar/Schmüdgen SOS proofs, `105/105` `.fxcert.json` certs), and `36` Lean 4.37.0 Kernel Modules Across All Dimensions $\mathbb{R}^n$ — [DOI: 10.5281/zenodo.25302201](https://doi.org/10.5281/zenodo.25302201)
- **Paper 14 (Discrete Causal Sets I, v2.0):** Coordinate-Free Reconstruction of Full 4D Vacuum Weyl Curvature, Bel–Robinson Flux, and Black-Hole Mass & Spin in Discrete Causal Sets via 4-Clock Volume Reverse Ptolemy (`25` Lean 4.37.0 theorems + `4` SHA-256 FacetEx v4.3 SOS/SDP certificates) — [DOI: 10.5281/zenodo.25425294](https://doi.org/10.5281/zenodo.25425294)
- **Paper 15 (Emergent Spacetime II):** Emergent Four-Dimensional Minkowski Spacetime and Positive-Energy Quantum Gravity from Unimodular Convex Causal Cones, Composite Lie Closure, and Entangled Channels (`22` Lean 4.37.0 theorems + `4` SHA-256 FacetEx v4.3 SOS/SDP certificates) — [DOI: 10.5281/zenodo.25441430](https://doi.org/10.5281/zenodo.25441430)
- **Paper 16 (Discrete Causal Sets III):** Complete 20-Component Non-Vacuum 4D Curvature and Stress-Energy Reconstruction, Simultaneous Charged Black-Hole Weighing, and a Kleitman–Rothschild-Suppressing Concyclicity Action in Discrete Causal Sets (`20` Lean 4.37.0 theorems + `4` SHA-256 FacetEx v4.3 SOS/SDP coercivity certificates) — [DOI: 10.5281/zenodo.25442090](https://doi.org/10.5281/zenodo.25442090)
- **Paper 17 (Composite-Modulus $\mathrm{AC}^0[m]$ Rigidity — Directly Drove FacetEx v4.4 & v4.5):** Cross-Characteristic Walsh Uncertainty, Universal Krawtchouk–Cantor Rigidity, and Divided-Power Frobenius–Wilson Obstructions for Composite-Modulus Polynomials (operationalized in FacetEx v4.4–v4.5 via native C11 `src/fx_modp.c`, Coupled `LP/SOS` $\bowtie$ `Mod-p` Möbius–Kantor refutation, Exact 0–1 Binary ILP Branch-and-Cut `solve_ilp_binary`, and Zero-Dependency Lean 4 Formats 8 & 9) — [DOI: 10.5281/zenodo.25457459](https://doi.org/10.5281/zenodo.25457459)

## Build & Verify from Source

```powershell
# Build dynamically linked LGPL-compliant libfacetex.dll (0 warnings)
C:\msys64\mingw64\bin\gcc.exe -shared -O3 -std=c11 -Wall -Wextra -static-libgcc `
  -I include -I src -o libfacetex.dll `
  src/fx_core.c src/fx_plcp.c src/fx_lp.c src/fx_sparse.c src/fx_bounded.c src/fx_ilp.c src/fx_qp.c src/fx_socp.c src/fx_sdp.c src/fx_modp.c `
  -lgmp -lm

# Run complete v2.0 -> v4.5 zero-trust verification suites
.\.venv\Scripts\python.exe bench\fuzz_and_verify_v2.py
.\.venv\Scripts\python.exe bench\fuzz_qp_v3.py
.\.venv\Scripts\python.exe bench\test_robust_bestk_v3.py
.\.venv\Scripts\python.exe bench\test_socp_v3.py
.\.venv\Scripts\python.exe bench\test_socp_v31_realram.py
.\.venv\Scripts\python.exe bench\test_sdp_v4_exact.py
.\.venv\Scripts\python.exe bench\test_sdp_v42_interval_gmp.py
.\.venv\Scripts\python.exe bench\test_hybrid_modp_v44.py
.\.venv\Scripts\python.exe bench\test_ilp_binary_v45.py
.\.venv\Scripts\python.exe bench\certify_science_bounds.py

# Export/verify any .fxcert.json in Lean 4's kernel + leanchecker (all 9/9 formats!)
.\.venv\Scripts\python.exe -m facetex.verify bench\science_certs\09_sos_e8_kissing_number_240.fxcert.json --lean-verify
.\.venv\Scripts\python.exe bench\verify_science_certs_lean.py
.\.venv\Scripts\python.exe bench\test_lean_v45_hybrid_ilp.py
# Verify the full Zenodo Lean 4 Kernel Archive (6 LiveDemos + 78 Zenodo cert theorems + optional CHC 0.3441)
.\.venv\Scripts\python.exe bench\verify_zenodo_lean_archive.py
.\.venv\Scripts\python.exe bench\verify_zenodo_lean_archive.py --chc-only
```
