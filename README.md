# QRR–RNS for `secp256k1` (Lean 4 Formalization & Paper)

Formal Lean 4.34.1 + Mathlib development and companion paper for **Quadratic Riemann–Roch Residue-Number-System (QRR–RNS)** reductions of bounded-$x$-coordinate point-decomposition systems on `secp256k1` ($y^2 = x^3 + 7$ over $\mathbb{F}_p$, $p = 2^{256} - 2^{32} - 977$).

## Build & Verification

Requires Lean toolchain `leanprover/lean4:v4.34.1` (pinned in [lean-toolchain](lean-toolchain)) and Mathlib commit `d13f23b` (pinned in [lakefile.lean](lakefile.lean) and [lake-manifest.json](lake-manifest.json)):

```bash
lake exe cache get
lake build
lake env lean scripts/audit_qrr_axioms.lean
```

- **Build:** Verified on `leanprover/lean4:v4.34.1` with `0` errors and `0` warnings.
- **Axiom audit ([scripts/audit_qrr_axioms.lean](scripts/audit_qrr_axioms.lean)):** All `81` audited headline declarations depend strictly on subsets of `{propext, Classical.choice, Quot.sound}` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, `0` custom axioms).
- **Lean proof CI ([.github/workflows/verify-lean.yml](.github/workflows/verify-lean.yml)):** Builds the pinned Lean project and enforces the three-axiom allowlist on the `QRR` import root. The separate headline-declaration report is printed for inspection. [First successful run](https://github.com/Danonika/qrr-rns-secp256k1/actions/runs/48685021657).
- **Preprint PDF CI ([.github/workflows/build-paper.yml](.github/workflows/build-paper.yml)):** Automatically compiles `paper/qrr_rns_secp256k1.tex` (`amsart`, TikZ figures, Semaev-vs-QRR comparison & Lean 4 artifact tables) and uploads `qrr-rns-secp256k1-pdf`.

## Repository Structure

| Component | Description |
| :--- | :--- |
| [QRR.lean](QRR.lean) | Umbrella module importing all 9 QRR modules |
| [QRR/Semaev2Term.lean](QRR/Semaev2Term.lean) | Short Weierstrass curve `secpCurve`, discriminant smoothness, and exact $m = 2$ Semaev identity (`S3_eq_symmetric`, `S3_eq_zero_iff_collinear`) |
| [QRR/Soundness.lean](QRR/Soundness.lean) | Automatic non-vanishing, automatic on-curve membership, coordinate-ring class-group soundness, and exact Riemann–Roch bijection (`qrr_bijection`) |
| [QRR/PolyElim.lean](QRR/PolyElim.lean) | Pre-reduced `TargetPowers`, coefficient interleavings `abOfC_{3,5,7}`, explicit quadratic integer systems `L3`/`L5`/`L7`, and modular equivalence (`coeff_equiv_m{3,5,7}`) |
| [QRR/RNSLift.lean](QRR/RNSLift.lean) | Sharp integer bounds ($B_{\max} \in \{12, 24, 23\}$), RNS/CRT quotient uniqueness, and the $9$-prime $64$-bit basis `secpRnsModuli` ($M > 48 p^2$) |
| [QRR/SecpPrime.lean](QRR/SecpPrime.lean) | Depth-bounded `ChainTree` evaluator, generalized Pocklington $N-1$ criterion, and Morrison $N+1$ criterion over `QuadExt` |
| [QRR/SecpPrimeCerts.lean](QRR/SecpPrimeCerts.lean) | Kernel-checked unconditional primality proofs `p_secp_prime`, `p_secp_fact_prime`, `secpCurve_secp_isElliptic`, and `secpRnsModuli_prime` |
| [QRR/HalfDim.lean](QRR/HalfDim.lean) | Monic approximate square root `approxSqrt`, half-dimension collapse `qrr_half_dim_bijection`, and single-scalar $m = 3$ equivalence `qrr_m3_single_scalar_equiv` |
| [QRR/BTN.lean](QRR/BTN.lean) | RNS-fused and bit-exposed Bipartite BTNs, degree/interface bounds ($\Delta^{10} \le |E|^9$), $K_{3m+2,9}$ biclique & local support counts, and unconditional `Z = |Relations|` bijections |
| [QRR/ConcreteExample.lean](QRR/ConcreteExample.lean) | End-to-end concrete witness instantiation on $E/\mathbb{F}_{43}$ (`example43_sum_eq_R`, `example43_half_dim_matches`) |
| [scripts/audit_qrr_axioms.lean](scripts/audit_qrr_axioms.lean) | `#print axioms` audit across all 81 headline declarations |
| [QRR_RNS_PAPER.md](QRR_RNS_PAPER.md) | Markdown companion paper |
| [paper/qrr_rns_secp256k1.tex](paper/qrr_rns_secp256k1.tex) | IACR ePrint / arXiv `amsart` preprint source (+ [paper/references.bib](paper/references.bib)) |
| [.github/workflows/build-paper.yml](.github/workflows/build-paper.yml) | Automated GitHub Actions LaTeX PDF build & artifact workflow |

## Scope, Limitations, and Non-Claims

This formalization establishes exact algebraic, decision, and $\#\mathsf{P}$-preserving counting reductions. No sub-exponential or polynomial-time classical tensor-network contraction algorithm, asymptotic contraction lower bound, or cryptographic break of `secp256k1` is claimed. The exhibited $K_{3m+2,9}$ has one side fixed at nine; its presence alone does not prove growing treewidth.
