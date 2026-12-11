# FacetEx v2.0 — Go-To-Market & First-Customer Launch Playbook

Use this playbook once your GitHub repository, GitHub Pages site, Linux SoPlex CI benchmark, and checkout links are live.

---

## 1. Show HN Post (Hacker News — Best Technical Launch Channel)

**Title:** `Show HN: FacetEx – Certify float64 LPs in exact rationals (+1.3% overhead at 5k vars)`

**Body:**
> Hi HN — I built **FacetEx**, a C11 + GNU GMP exact rational optimization and proof-certification engine based on four research preprints on iterative facial reduction and $p$-adic exact linear algebra.
>
> **Why:** Float64 LP solvers (HiGHS, Gurobi, Clarabel) are extraordinarily fast, but silent floating-point rounding bugs still break formal verification, neural-network verification, aerospace control bounds, and regulated quant risk checks. Existing exact rational solvers (Z3, GLPK `--exact`) are often 50×–300× slower or time out past a few hundred variables.
>
> **How FacetEx v2.0 works:**
> - Uses a **61-bit Mersenne prime ($2^{61}-1$) Sparse Markowitz LU + Dixon $p$-adic lifter** to certify any float64 basis in exact $\mathbb{Q}$ (solving both $A_B x_B = b$ and $A_B^\top y = c_B$ from one modular LU factorization).
> - Native bounded variables ($l \le x \le u$) + Devex steepest-edge simplex, certifying all 3 outcomes: **OPTIMAL** (zero duality gap), **INFEASIBLE** (exact Farkas dual ray), and **UNBOUNDED** (exact recession ray).
> - Exports SHA-256 tamper-evident `.fxcert.json` certificates verified by a zero-dependency pure-Python `fractions.Fraction` auditor (`facetex-verify`)—you can test the verifier directly in your browser on the landing page.
> - Also includes exact multi-scale facial peeling ($10^{16}\text{–}10^{200}$ dynamic range), exact $P$-LCP/USO, and $\Delta$-modular ILP engines.
>
> **Headline numbers (single-threaded, independently verified in Python `Fraction`):**
> - **1,200×5,000 sparse LP:** Exact certification adds **22.0 ms (+1.3%)** on top of HiGHS `float64`; standalone FacetEx (`1.54s`) beats HiGHS `f64` (`1.72s`) while GLPK-Pure and Z3 time out.
> - **Netlib/MIPLIB 10/10:** `stair` (2,320-bit denominators) in `294 ms` standalone (1.57× faster than warm-started GLPK-exact); `e226` in `23 ms` hybrid (78× faster than pure GLPK-exact).
> - **Multi-scale $10^{200}$ (`12×28` to `80×200`):** 7/7 exact wins over Z3 while HiGHS and GLPK overflow.
>
> **Honest limits:** On highly degenerate large MPS (`25fv47`), warm-started GLPK-exact (`424 ms`) is still ~20% faster than FacetEx hybrid (`531 ms`); Linux exact-SoPlex benchmarks run automatically in CI.
>
> Live browser verifier + code + Zenodo papers: `https://facetex.github.io/facetex/`

---

## 2. Targeted Communities to Post (Week 1)
1. **OR-Exchange / Operations Research Discourse & `r/OperationsResearch`**: Focus on `+1.3%` exact rational certification on top of HiGHS + 2,320-bit Netlib `stair` / `25fv47` results.
2. **Julia Discourse (Optimization / JuMP section)** & **SciPy community**: Highlight the drop-in `linprog_exact(...)` adapter and zero-trust `.fxcert.json` proof format.
3. **SMT / Formal Verification (Z3 discussions, Lean Zulip, Formal Verification Slack/Discord)**: Highlight the 35×–374× exact LP speedup over `z3.Optimize()` and 100% independent Farkas/ray proof verification.

---

## 3. Direct Enterprise Outreach Emails (Send 20–30 Tailored Emails in Weeks 1–2)

### Target Group A: Formal Verification / AI Safety / Neural-Network Verification Leads
> **Subject:** Free exact rational LP audit for `<Company/Lab>` (22 ms exact certs at 5k vars)
>
> Hi `<Name>`,
>
> I noticed `<Company/Lab>` relies on linear relaxations / SMT queries (`Z3` / `HiGHS` / `Gurobi`) in `<specific tool/paper>`.
>
> I just released **FacetEx v2.0** (C11 + dynamically linked GMP), which certifies HiGHS/simplex bases in exact arbitrary-precision rationals—including exact Farkas infeasibility rays and unboundedness rays—at **+1.3% overhead** (`22 ms` at 5,000 variables) and **35×–374× faster than Z3** on Netlib benchmarks. Every run exports a SHA-256 tamper-evident `.fxcert.json` certificate verified by a 150-line zero-dependency pure-Python `Fraction` auditor.
>
> If you have 2–3 `.mps` or `.lp` instances where Z3 times out or float64 soundness is a concern, send them over (or test via `pip install facetex`) and I'll benchmark and return independently verified rational proof certificates within 24 hours.
>
> Live browser proof verifier & benchmarks: `https://facetex.github.io/facetex/`
>
> Best,
> Kias Henry

### Target Group B: Quant Risk / Regulatory Audit / Portfolio Optimization R&D
> **Subject:** Machine-checkable exact rational LP proofs (+1.3% over HiGHS)
>
> Hi `<Name>`,
>
> When optimization outputs feed capital/margin models or ill-conditioned multi-scale subproblems, silent IEEE-754 rounding errors are notoriously hard to audit.
>
> We built **FacetEx v2.0**—a native C11+GMP drop-in certifier for HiGHS/SciPy that certifies optimal solutions and Farkas infeasibility proofs in exact $\mathbb{Q}$ with ~1.3% overhead at 5,000 variables (and handles $10^{16}\text{–}10^{200}$ spreads where float64 solvers pick wrong bases). It dynamically links GMP (LGPLv3-clean) and supports air-gapped offline commercial licensing with zero telemetry.
>
> Happy to share a 30-day closed-source evaluation build or run a blind benchmark on an anonymized `.mps` model if useful.
>
> Benchmarks & live verifier: `https://facetex.github.io/facetex/`
>
> Best,
> Kias Henry
