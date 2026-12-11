# FacetEx v2.0 — Go-To-Market & First-Customer Launch Playbook

Use this playbook once your GitHub repository, GitHub Pages site, Linux SoPlex CI benchmark, and checkout links are live.

---

## 1. Show HN Post (Hacker News — Best Technical Launch Channel)

**Title:** `Show HN: FacetEx – Exact rational LP certification, up to 9.4x faster than SoPlex-exact`

**Body:**
> Hi HN — I built **FacetEx** (`pip install facetex`), a C11 + dynamically linked GNU GMP exact rational optimization and proof-certification engine based on four research preprints on iterative facial reduction and p-adic exact linear algebra.
>
> **Why:** Float64 LP solvers (HiGHS, Gurobi, Clarabel) are extraordinarily fast, but silent floating-point rounding bugs still break formal verification, neural-network verification, aerospace control bounds, and regulated quant risk checks. Existing exact rational solvers (SoPlex-exact, GLPK --exact, Z3) are often much slower or time out on large sparse / extreme-scale models.
>
> **How FacetEx v2.0 works:**
> - Uses a **61-bit Mersenne prime (2^61 - 1) Sparse Markowitz LU + Dixon p-adic lifter** to certify any float64 basis in exact rationals (solving both A_B x_B = b and A_B^T y = c_B from one modular LU factorization).
> - Native bounded variables (l <= x <= u) + Devex steepest-edge simplex, certifying all 3 outcomes: **OPTIMAL** (zero duality gap), **INFEASIBLE** (exact Farkas dual ray), and **UNBOUNDED** (exact recession ray).
> - Exports SHA-256 tamper-evident `.fxcert.json` certificates verified by a zero-dependency pure-Python `fractions.Fraction` auditor (`facetex-verify`)—you can test the exact `BigInt` verifier directly in your browser on the landing page.
> - Also includes exact multi-scale facial peeling (10^16 to 10^200 dynamic range), exact P-LCP/USO, and Delta-modular ILP engines.
>
> **Headline numbers (publicly reproducible in GitHub Actions Linux CI, every answer independently verified in Python `Fraction`):**
> - **vs. Official SCIP/SoPlex-Exact (GMP=ON) on Linux (`ubuntu-latest`, comparing against SoPlex's own internal solve timer):**
>   - `stair` (356x614, 2,320-bit denominators): **158 ms** hybrid / **169 ms** standalone vs. SoPlex **1,490 ms** (**9.4x faster**).
>   - `25fv47` (820x1,876, 1,731-bit denominators): **300 ms** hybrid / **731 ms** standalone vs. SoPlex **940 ms** (**3.1x faster**).
>   - `e226` (223x472): **13.3 ms** standalone vs. SoPlex **30.0 ms** (**2.2x faster**).
>   - `shell` (535x1,777): **7.88 ms** hybrid (`2.69 ms` exact cert) vs. SoPlex **10.0 ms** (**1.27x faster**).
> - **1,200x5,000 sparse LP:** Exact certification adds **22.0 ms (+1.3%)** on top of HiGHS float64; standalone FacetEx (`1.54s`) beats HiGHS f64 (`1.72s`) while GLPK-Pure and Z3 time out.
> - **Multi-scale 10^200 (12x28 to 80x200):** 7/7 exact wins over Z3 while HiGHS and GLPK overflow.
>
> Live browser verifier, Linux SoPlex CI run, wheels (`pip install facetex`), and Zenodo papers: https://facetex.github.io/facetex/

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

### Target Group B: Quant Risk / Execution / Portfolio Optimization R&D
> **Subject:** Sub-4 ms exact LP execution netter (-23.7% spread/fee drag, Farkas risk fail-safe)
>
> Hi `<Name>`,
>
> When live execution netters or margin/risk models rely on greedy heuristics or uncertified `float64` solvers, two costly things happen: micro-churn bleeds spread/fees on noisy ticks, and conflicting risk limits can trigger silent limit breaches or rounding errors that are painful to audit.
>
> We built **FacetEx v2.0**—a native C11 + dynamically linked GNU GMP exact rational LP engine & drop-in HiGHS/SciPy certifier (`pip install facetex`, zero Python bloat via `libfacetex.so`). In a live-style 60-asset cross-margin execution netter (`243 × 483`, `903 NNZ` with hard per-asset, gross, and beta-neutrality caps plus exact L1 spread+fee costs), pure-exact FacetEx solved in **3.87 ms median (`6.56 ms` max, zero duality gap)**, cutting execution cost by **-23.7%**, order churn by **-72.4%**, peak beta drift by **4.7×–5.3×**, and catching impossible risk conflicts in **4.18 ms** with a machine-checkable **Farkas infeasibility certificate**.
>
> On standard industrial Netlib LPs, it also certifies HiGHS bases in exact $\mathbb{Q}$ at **+1.3% overhead** (`22 ms` at 5,000 vars), runs up to **9.4× faster than SoPlex-exact** on Linux, and handles $10^{16}\text{–}10^{200}$ spreads where float64 solvers pick wrong bases. Dynamic LGPL GMP linking, zero telemetry, and air-gapped commercial licensing.
>
> Happy to share a 30-day closed-source evaluation build or run a blind benchmark on an anonymized `.mps` model if useful.
>
> Case study, Linux SoPlex CI benchmarks & live browser proof verifier: `https://facetex.github.io/facetex/#case-study`
>
> Best,
> Kias Henry
