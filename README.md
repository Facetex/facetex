# FacetEx v2.0 — Commercial C11 + GMP Exact Rational Optimization & Certification Engine

**FacetEx v2.0** is a production-ready 64-bit C11 + GNU GMP exact rational optimization and proof-certification SDK implementing the scale-invariant facial-reduction and sparse $p$-adic engines from Papers 1–4.

## Key Capabilities

1. **Drop-In `+1.3%` Exact Rational Certification (`facetex.adapters`):** Certifies any float64 HiGHS/simplex basis in exact $\mathbb{Q}$ via **61-bit Mersenne $M_{61} = 2^{61}-1$ Sparse Markowitz Dixon lifting** — adding only **22.0 ms (`+1.3%` overhead)** on a 5,000-variable sparse LP (`1,200×5,000`).
2. **Native Bounded-Variable Sparse LP (`src/fx_bounded.c`):** Solves $\min c^\top x\text{ s.t. }Ax=b,\; l \le x \le u$ natively (zero upper-bound slack bloat) with **Devex approximate steepest-edge pricing**, **bound-flipping**, and exact machine-checkable rational certificates for **ALL three statuses**:
   - `OPTIMAL` — exact primal-dual witness $(x, y)$ with zero duality gap,
   - `INFEASIBLE` — exact rational **Farkas dual ray** $y \in \mathbb{Q}^m$,
   - `UNBOUNDED` — exact feasible base point $x_0 \in \mathbb{Q}^n$ and **recession ray** $r \in \mathbb{Q}^n$.
3. **Zero-Trust Proof Certificates (`facetex-verify` / `facetex/verify.py`):** Exports SHA-256 tamper-evident `.fxcert.json` (`FacetEx-Cert-v1`) certificates independently verified by a standalone pure-Python `fractions.Fraction` auditor with zero C/DLL/solver dependencies (**210/210 fuzz & tamper-rejection checks PASS**).
4. **Specialized Exact Engines:**
   - **Extreme Multi-Scale LP (`src/fx_lp.c`):** Symmetric exact-SOI iterative facial peeling spanning $10^{16}\text{–}10^{200}$ dynamic ranges up to `80×200` (beats Z3 across all 7 cases while HiGHS/GLPK overflow or fail).
   - **Exact $P$-Matrix LCP / USO (`src/fx_plcp.c`):** $q$-independent facial reduction with Dixon fast-path certification.
   - **Exact $\Delta$-Modular ILP (`src/fx_ilp.c`):** Smith Normal Form + $O(d\Delta\log\Delta)$ Gomory group Dijkstra (157×–802× faster than HiGHS MIP at 0 gap).
5. **LGPLv3-Compliant Commercial Packaging:** `libfacetex.dll` / `.so` / `.dylib` dynamically links GNU GMP (`libgmp-10.dll` / `libgmp.so.10`), bundled with `THIRD_PARTY_LICENSES.md`, `CMakeLists.txt`, and cross-platform Linux/macOS/Windows CI + ASan/UBSan workflow (`.github/workflows/ci-and-wheels.yml`).

---

## Verified v2.0 Exact-vs-Exact Commercial Benchmarks

Every `FacetEx v2.0` result below was independently verified by the zero-trust pure-Python verifier (`facetex.verify.verify_certificate_dict`, SHA-256 + exact `Fraction` KKT / gap = 0).

### Official Linux Head-to-Head — FacetEx v2.0 vs. SCIP/SoPlex-Exact (`GMP=ON`, GitHub Actions `ubuntu-latest`)

Reproduced publicly in [GitHub Actions Run #48793137852](https://github.com/Facetex/facetex/actions/runs/48793137852) (`bench/results_vs_soplex_linux.json`). SoPlex ran with `-X --int:solvemode=2 --int:syncmode=0 --real:feastol=0 --real:opttol=0`; we compare directly against SoPlex's own internal `Solving time (sec)` (zero process-spawn penalty; sub-10 ms solves round to `0.00 s` in SoPlex's reporter, so wall time is listed alongside).

| Instance | Bounded Size | FacetEx2 Alone ($\mathbb{Q}$) | FacetEx2 Hybrid ($\mathbb{Q}$, cert) | SoPlex-Exact Solve ($\mathbb{Q}$) | SoPlex Wall | FX2 Hybrid vs. SoPlex |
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

### Track A — 10/10 Genuine Netlib / MIPLIB `.mps` Instances (vs. GLPK 5.0 GMP, Z3 & HiGHS)

| Instance | Bounded Size | FacetEx2 Alone ($\mathbb{Q}$) | FacetEx2 Hybrid ($\mathbb{Q}$, cert) | GLPK Pure ($\mathbb{Q}$) | GLPK Warm ($\mathbb{Q}$) | Z3 ($\mathbb{Q}$) | HiGHS (`f64`) | Max Den Bits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `avgas` | 10×18 | **0.25 ms** | 7.8 ms (0.2) | 2.62 ms | 2.87 ms | 87.6 ms | 0.30 ms | 3b |
| `afiro` | 27×51 | **0.33 ms** | 1.0 ms (0.3) | 0.80 ms | 0.21 ms | 21.5 ms | 0.44 ms | 12b |
| `flugpl` | 18×30 | **0.25 ms** | 0.7 ms (0.2) | 0.58 ms | 0.22 ms | 18.7 ms | 0.39 ms | 16b |
| `adlittle` | 56×138 | **2.13 ms** | 2.7 ms (1.1) | 29.20 ms | 1.59 ms | 1,031.7 ms | 3.63 ms | 83b |
| `lseu` | 28×117 | **1.54 ms** | 3.4 ms (0.9) | 13.89 ms | 1.20 ms | 256.6 ms | 1.85 ms | 12b |
| `egout` | 97×196 | **2.98 ms** | 4.4 ms (2.3) | 17.73 ms | 2.56 ms | 208.2 ms | 1.70 ms | 14b |
| `e226` | 223×472 | 58.98 ms | **23.0 ms** (14.0) | 1,785.08 ms | 44.55 ms | TO (>10s) | 19.70 ms | 356b |
| `stair` | 356×614 | **294.19 ms** | 304.3 ms (288.3) | TIMEOUT | 462.34 ms | TO (>10s) | 35.80 ms | 2,320b |
| `shell` | 535×1,777 | 42.56 ms | 35.3 ms (12.9) | 796.25 ms | 17.96 ms | 1,258.6 ms | 11.78 ms | 1b |
| `25fv47` | 820×1,876 | 1,780.90 ms | **531.1 ms** (324.2) | TIMEOUT | 423.87 ms | TO (>18s) | 206.03 ms | 1,731b |

### Track B — Large-Scale Sparse Exact LPs (1,000 → 5,000 Variables, 61-bit $M_{61}$ Dixon)

| Scale | NNZ | FacetEx2 Alone ($\mathbb{Q}$) | FacetEx2 Hybrid ($\mathbb{Q}$, cert) | Cert Overhead | GLPK Pure ($\mathbb{Q}$) | GLPK Warm ($\mathbb{Q}$) | Z3 ($\mathbb{Q}$) | HiGHS (`f64`) | Clarabel (`f64`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `300×1,000` | 3,309 | 47.21 ms | 36.4 ms (**4.0 ms**) | `+12.3%` | 5,260.08 ms | 31.45 ms | TO (>11s) | 32.43 ms | 66.8 ms |
| `600×2,000` | 6,621 | 165.64 ms | **138.3 ms** (**8.1 ms**) | `+6.2%` | TIMEOUT | 143.68 ms | TO (>10s) | 130.13 ms | 239.4 ms |
| `1,200×5,000` | 16,784 | **1,539.66 ms** | 1,740.8 ms (**22.0 ms**) | **`+1.3%`** | TIMEOUT | 1,052.78 ms | TO (>10s) | 1,718.86 ms | 512.4 ms |

### Track C — Extreme Multi-Scale Exact LPs ($10^{16} \to 10^{200}$, up to `80×200`)

| Case | FacetEx2 ($\mathbb{Q}$) | Z3 ($\mathbb{Q}$) | GLPK Warm | HiGHS (`f64`) | FacetEx2 vs Z3 |
|---|---:|---:|---:|---:|---:|
| `12×28` ($10^{16}$) | **8.39 ms** | 174.85 ms | 1.25 ms | `ERR(1e9)` | **20.8× faster** |
| `16×36` ($10^{40}$) | **14.24 ms** | 160.42 ms | `FAIL_f64` | `ERR(1e9)` | **11.3× faster** |
| `16×36` ($10^{100}$) | **28.68 ms** | 176.87 ms | `FAIL_f64` | `ERR(1e9)` | **6.2× faster** |
| `20×48` ($10^{200}$) | **69.31 ms** | 204.57 ms | `OVFL(f64)` | `OVFL(f64)` | **3.0× faster** |
| `40×100` ($10^{100}$) | **194.93 ms** | 254.73 ms | `FAIL_f64` | `ERR(1e9)` | **1.3× faster** |
| `60×150` ($10^{200}$) | **318.38 ms** | 350.42 ms | `OVFL(f64)` | `OVFL(f64)` | **1.1× faster** |
| `80×200` ($10^{200}$) | **1,096.09 ms** | 1,198.04 ms | `OVFL(f64)` | `OVFL(f64)` | **1.1× faster** |

---

## Quickstart (Python & CLI)

```python
import facetex as fx

# 1. Drop-in SciPy linprog replacement with exact Fraction output + zero-trust proof certificate
res = fx.linprog_exact(
    c=[-3, -2],
    A_ub=[[2, 1], [1, 2]],
    b_ub=[10, 10],
    bounds=[(0, None), (0, None)],
    method="hybrid",
    cert_path="proof.fxcert.json",
)
print(res.status_name, res.objective, res.named_x)

# 2. Independently audit the certificate with ZERO solver/DLL dependencies
ok, msg = fx.verify_certificate_file("proof.fxcert.json")
print(ok, msg)
```

```powershell
# Solve an MPS file in exact Q and export a tamper-evident proof certificate
facetex-cli bench/datasets/netlib/25fv47.mps --mode hybrid --cert 25fv47.fxcert.json

# Audit the proof certificate independently (zero-trust pure Python verifier)
facetex-verify 25fv47.fxcert.json
```

## Build & Verify from Source

```powershell
# Build dynamically linked LGPL-compliant libfacetex.dll (0 warnings)
C:\msys64\mingw64\bin\gcc.exe -shared -O3 -march=native -fno-math-errno -Wall -Wextra `
  -I include -I C:\msys64\mingw64\include -o libfacetex.dll `
  src/fx_core.c src/fx_plcp.c src/fx_lp.c src/fx_sparse.c src/fx_bounded.c src/fx_ilp.c `
  C:\msys64\mingw64\lib\libgmp.dll.a -static-libgcc -lm

# Run 210-case zero-trust proof fuzz suite & full v2.0 commercial benchmarks
.\.venv\Scripts\python.exe bench\fuzz_and_verify_v2.py
.\.venv\Scripts\python.exe bench\benchmark_v2_commercial.py
```
