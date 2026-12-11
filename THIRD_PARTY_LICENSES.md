# Third-Party Licenses & LGPLv3 Compliance Notice

## FacetEx Core
FacetEx (`src/*.c`, `include/*.h`, `facetex/*.py`) is original software authored by Kias Henry.
It is offered under a **dual-licensing model**:
- **Open-Source / Academic Evaluation License:** AGPL-3.0-or-later (or Apache-2.0 where explicitly granted).
- **Commercial Enterprise License:** Closed-source commercial redistribution, SLA support, and custom solver integration without AGPL copyleft obligations.

## GNU Multiple Precision Arithmetic Library (GMP) — LGPLv3
FacetEx uses **GNU GMP** (`libgmp-10.dll` on Windows, `libgmp.so.10` on Linux, `libgmp.10.dylib` on macOS) strictly via **dynamic linking** (`-lgmp` / `libgmp.dll.a`).

In compliance with **GNU Lesser General Public License v3 (LGPLv3 §4(d)(1))**:
1. `libfacetex` is dynamically linked against the shared GMP library and never statically embeds `libgmp.a` in commercial builds.
2. End users may freely replace the bundled `libgmp-10.dll` / `libgmp.so.10` / `libgmp.10.dylib` with any ABI-compatible modified version of GNU GMP.
3. Official GNU GMP source code is publicly available at https://gmplib.org/ (and distributed alongside any binary release upon request).

## Benchmark-Only Dependencies (Not Bundled in FacetEx Wheel)
The scripts under `bench/` optionally compare against third-party solvers installed separately in a benchmark environment:
- **HiGHS** (MIT License)
- **Clarabel** (Apache-2.0 License)
- **GNU GLPK 5.0** (GPLv3 — strictly isolated to `bench/baselines/`, never linked into `libfacetex` or distributed in the wheel)
- **Microsoft Z3** (MIT License)
