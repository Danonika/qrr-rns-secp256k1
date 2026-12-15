# QRR-RNS Native C#/.NET Benchmark Suite

Offline benchmark suite with zero external dependencies (pure C# 5 compiled against `.NET Framework 4.x` `csc.exe` + `System.Numerics.dll`, deterministic PRNG seed `20261214`).

## Quick Start (Windows)

```powershell
powershell -ExecutionPolicy Bypass -File benchmarks\run_benchmarks.ps1
```

This compiles `benchmarks\QrrBtnBenchmark.cs` into `benchmarks\QrrBtnBenchmark.exe` (do not commit the `.exe`) and generates three CSV files inside `benchmarks\`:

1. **`results_surjectivity.csv`**
   Compares ordinary single-coset factor bases `F_0 = (0, X)` against `3^m`-fold mixed-coset Eisenstein/GLV orbit factor bases `F_0 \sqcup F_1 \sqcup F_2` over primes `p \equiv 7 \pmod{12}` (`p \in \{43, 67, 79, 103, 127, 139, 151, 163, 199, 211, 223, 271\}` for `m = 3`, plus `p \le 127` for `m = 5`) strictly in the pairwise-disjoint coset regime (`cosets_disjoint = 1`). Reports exact target coverage fraction, mean multiplicity, and coverage gain ratio (`NA` when ordinary coverage is `0`; maximum finite measured ratio is `23.00x` at `p = 271, m = 3, X = 7`).

2. **`results_dpll_counts.csv`**
   Independent exact counting validator comparing backtracking/unit-propagation `#SAT` purely over integer QRR-RNS congruences (`L_k \equiv (q'_k - B p) p \pmod{m_j}` over coprime RNS moduli with `\prod m_j > 2 B p^2`) and shifted quotient bounds against exhaustive `E(\mathbb{F}_p)` affine group-law enumeration for both `ordinary` and `mixed_glv` modes across `p \in \{43, 67, 79, 103, 127\}` (including non-factor-base targets such as `p = 43, R = (17, 12)` and `R = (42, 36)`; the paper's Lean kernel witness in `QRR/ConcreteExample.lean` uses `R = (32, 40)`). Exits non-zero if any discrepancy is detected (`discrepancy = 0` on all rows).

3. **`results_gate_treewidth.csv`**
   - **`secp256k1_lean_formula_crosscheck`**: Numerically cross-checks and logs the closed-form gate, check, edge, and specified cost-model ratio formulas from `QRR/GateBTN.lean` (`m = 3, 5, 7`, ordinary single-coset QRR circuits) rather than constructing or simulating the full 6.56M–20.02M-gate circuits in C#.
   - **`scaled_surrogate_treewidth`**: Builds a synthetic surrogate witness graph across six finite bit-widths (`b \in \{8, 12, 16, 20, 24, 32\}`, `m = 3`) using deterministic PRNG-shifted residue-lane couplings (`BuildScaledQrrRnsPrimalGraph`) — not extracted from the exact incidence graph of `qrrDeg3BTN_m` — and reports Min-Fill upper bounds (`tw_minfill`), surrogate MMD+ lower bounds (`tw_mmd_lb`), and balanced witness vertex separator sizes (`crt_cut_bits`), showing empirical behavior consistent with linear growth in `b` across those six finite sizes (not a proven asymptotic lower bound).
