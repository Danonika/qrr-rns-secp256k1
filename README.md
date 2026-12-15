# QRR-RNS for `secp256k1` — Formalized Mathematics, Tensor Compilation & Benchmarks

Unconditional **Lean 4.34.1 + Mathlib** formalization, algebraic extensions, and offline native `.NET` benchmark suite for Quadratic Riemann–Roch Residue Number System (**QRR–RNS**) point-decomposition systems on `secp256k1` ($E/\mathbb{F}_p: y^2 = x^3 + 7$, $p = 2^{256} - 2^{32} - 977$), situated alongside recent BTN-based ECDLP/DLP analyses (OpenAI Theorem D.1, Akshima et al. ePrint `2026/3187`, Liu–Zhang–Ren ePrint `2026/3020`, Dias–Lima `arXiv:2611.00517`).

## Key Contributions

1. **Mixed-Coset Eisenstein-Ring QRR–RNS (`QRR/EisensteinGLV.lean`):**
   - Proves naive mixed GLV integer instantiation overflows the 576-bit 9-prime RNS basis even at $m = 3$ (`naive_glv_rep_overflow`: $\beta_{\mathrm{secp}}^m > 2^{254m} > M_9$).
   - Lifts symmetric sums into $\mathbb{Z}[\omega]/(\omega^2+\omega+1)$ with pre-reduced modulo-$p$ multipliers, restoring tight bounds $B_{\max} \in \{12, 8, 24, 15, 23\}$ and expanding combinatorial candidate abscissa-tuple counts by up to $3^m$ (distinct from actual on-curve point counts or guaranteed target relations).
   - Crosses the $m = 7, r = 37$ candidate threshold from $>200\times$ below $p_{\mathrm{secp}}$ (under homogeneous 3-coset GLV) to $>3p_{\mathrm{secp}}$, compresses factor-base bit bounds by 1 bit ($86 \to 85$, $52 \to 51$), and yields exact-counting word-level mixed BTNs (`qrrMixedGLV_*`, $\Delta^{10} \le |E|^9$; distinct from degree-3 compilation).
2. **Universal Degree-3 BTN Compiler & Cost-Model Comparisons (`QRR/GateBTN.lean`):**
   - Compiles any 2-input Boolean DAG with assertions into a `BipartiteBTN` of uniform degree $\Delta \le 3$ (local truth-table size $\le 8$, `edgeCount = 2 + nIn + 7 * nGates + 3 * nChecks`).
   - Verified 2-fold 64-bit pseudo-Mersenne RNS library compiles the **ordinary single-coset** QRR systems (`L3/L5/L7`, separate from `QRR/EisensteinGLV.lean`) into concrete degree-3 BTNs (`6,558,503 / 12,336,769 / 20,024,776` gates; `45,912,027 / 86,360,999 / 140,178,155` edges), proving machine-checked numerical comparisons against specified arithmetic cost models (`47.42x / 42.23x / 36.50x` schoolbook functional EC model, `26.68x / 23.76x / 20.53x` 9-product Karatsuba-2 model, `2.10x / 2.07x / 1.87x` relational Jacobian schoolbook model), rather than general circuit lower bounds.
3. **Offline Native C#/.NET Validation (`benchmarks/`):**
   - Zero-dependency C# 5 suite (`QrrBtnBenchmark.cs`, seed `20261214`) measuring surjectivity expansion (maximum finite measured ratio `23.00x`; `NA` when ordinary coverage is `0`), `0` counting discrepancies across `30/30` exact RNS vs. $E(\mathbb{F}_p)$ tests, numerical cross-checks of the closed-form Lean gate/edge/ratio formulas, and empirical Min-Fill / MMD+ / witness-cut observations on a synthetic surrogate witness graph across six finite sizes ($b \in \{8, 12, 16, 20, 24, 32\}$) consistent with linear growth in `b` (not a proven asymptotic lower bound for `qrrDeg3BTN_m`).

## Quick Verification

```bash
lake exe cache get
lake build QRR
lake env lean scripts/audit_qrr_axioms.lean
```

Run the offline benchmark suite on Windows:

```powershell
powershell -ExecutionPolicy Bypass -File benchmarks\run_benchmarks.ps1
```

## Build & Axiom Audit Status

- **14** library modules in `QRR/*.lean` (`19,474` lines; `19,677` lines across all `16` Lean files, `664` theorems/lemmas, `436` definitions/structures/instances).
- `lake build QRR`: passes all `2,038` build jobs with zero warnings.
- `scripts/audit_qrr_axioms.lean`: verifies all `174` audited declarations depend strictly on `{propext, Classical.choice, Quot.sound}` — zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- Paper draft: [`paper/qrr_rns_secp256k1.tex`](paper/qrr_rns_secp256k1.tex) and [`QRR_RNS_PAPER.md`](QRR_RNS_PAPER.md) (compiled PDF published via GitHub Actions).
