# QRR-RNS for `secp256k1` — Formalized Mathematics, Circuit Complexity & Benchmarks

Unconditional **Lean 4.34.1 + Mathlib** formalization, mathematical novelty extensions, and offline native `.NET` benchmark suite for Quadratic Riemann–Roch Residue Number System (**QRR–RNS**) point-decomposition systems on `secp256k1` ($E/\mathbb{F}_p: y^2 = x^3 + 7$, $p = 2^{256} - 2^{32} - 977$).

## Key Contributions Beyond Formalization

1. **Mixed-Coset Eisenstein-Ring QRR–RNS (`QRR/EisensteinGLV.lean`):**
   - Proves naive mixed GLV integer instantiation overflows the 576-bit 9-prime RNS basis even at $m = 3$ (`naive_glv_rep_overflow`: $\beta_{\mathrm{secp}}^m > 2^{254m} > M_9$).
   - Lifts symmetric sums into $\mathbb{Z}[\omega]/(\omega^2+\omega+1)$ with pre-reduced modulo-$p$ multipliers, restoring tight bounds $B_{\max} \in \{12, 8, 24, 15, 23\}$ and achieving $3^m$-fold relation density expansion.
   - Rescues $(m, r) = (7, 37)$ from $>200\times$ below threshold under homogeneous 3-coset GLV to $>3p$ above threshold, and compresses single-coset factor-base bit bounds by 1 bit ($86 \to 85$, $52 \to 51$) while keeping $\Delta^{10} \le |E|^9$.
2. **Universal Degree-3 BTN Compiler & Gate Separation (`QRR/GateBTN.lean`):**
   - Compiles any 2-input Boolean DAG with assertions into a `BipartiteBTN` of uniform degree $\Delta \le 3$ (local truth-table size $\le 8$, `edgeCount = 2 + nIn + 7 * nGates + 3 * nChecks`).
   - Verified 2-fold 64-bit pseudo-Mersenne RNS library compiles end-to-end `secp256k1` degree-3 BTNs (`6,558,503 / 12,336,769 / 20,024,776` gates, `45,912,027 / 86,360,999 / 140,178,155` edges), formally proving `47x / 42x / 36x` (schoolbook) and `26x / 23x / 20x` (Karatsuba-2 lower bound) gate-count reductions over functional EC verification circuits.
3. **Offline Native C#/.NET Validation (`benchmarks/`):**
   - Zero-dependency C# 5 suite (`QrrBtnBenchmark.cs`, seed `20261214`) reproducing surjectivity expansion (up to `23.00x`), `0` counting discrepancies across `30/30` exact RNS vs. $E(\mathbb{F}_p)$ tests, and the surviving $\Omega(b)$ global treewidth / CRT-cut barrier at scaled bit-widths $b \in \{8,\dots,32\}$.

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

- **14** library modules in `QRR/*.lean` (`19,462` lines; `19,665` lines across all `16` Lean files, `664` theorems/lemmas, `436` definitions/structures/instances).
- `lake build QRR`: passes all `2,038` build jobs with zero warnings.
- `scripts/audit_qrr_axioms.lean`: verifies all `174` audited declarations depend strictly on `{propext, Classical.choice, Quot.sound}` — zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- Paper draft: [`paper/qrr_rns_secp256k1.tex`](paper/qrr_rns_secp256k1.tex) and [`QRR_RNS_PAPER.md`](QRR_RNS_PAPER.md) (compiled PDF published via GitHub Actions).
