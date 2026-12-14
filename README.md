# Exact-Counting QRR–RNS BTNs for `secp256k1` (Lean 4 Formalization & Paper)

Unconditional **Lean 4.34.1 + Mathlib** development and companion paper compiling bounded-$x$-coordinate point-decomposition systems on `secp256k1` ($y^2 = x^3 + 7$ over $\mathbb{F}_p$, $p = 2^{256} - 2^{32} - 977$) into three partition-equivalent Bipartite Boolean Tensor Network (**BTN**) topologies ($Z(\mathcal{N}_m^{\mathrm{split}}) = Z(\mathcal{N}_m^{\mathrm{bit}}) = Z(\mathcal{N}_m) = |\mathcal{R}_{m,r}(R)|$) via **Quadratic Riemann–Roch Residue-Number-System (QRR–RNS)** reductions built on the divisor-norm identity of Joux and Vitse (ePrint 2010/157, Prop. 5) and positioned against late-2026 BTN/ETH work (OpenAI Oct 2026 Thm D.1, Anthropic Oct 2026 `#3-SAT`, Akshima et al. ePrint 2026/3187, Dias–Lima arXiv:2611.00517) and `secp256k1` GLV symmetry.

## Build & Verification

Requires Lean toolchain `leanprover/lean4:v4.34.1` (pinned in [lean-toolchain](lean-toolchain)) and Mathlib commit `d13f23b` (pinned in [lakefile.lean](lakefile.lean) and [lake-manifest.json](lake-manifest.json)):

```bash
lake exe cache get
lake build
lake env lean scripts/audit_qrr_axioms.lean
```

- **Build:** `lake build QRR` exited `0` (`2036` jobs, `0` errors, `0` warnings across all 12 library modules, `10,262` lines, `375` theorems/lemmas, `242` definitions/structures/instances).
- **Axiom audit ([scripts/audit_qrr_axioms.lean](scripts/audit_qrr_axioms.lean)):** All `126` audited headline declarations depend strictly on subsets of `{propext, Classical.choice, Quot.sound}` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, `0` custom axioms).
- **Preprint PDF CI ([.github/workflows/build-paper.yml](.github/workflows/build-paper.yml)):** Compiles `paper/qrr_rns_secp256k1.tex` (`amsart`, TikZ architecture & log–log $(|E|, \Delta)$ Pareto frontier figures, comparison & 12-module inventory tables) and uploads `qrr-rns-secp256k1-pdf`.

## Repository Structure

| Component | Description |
| :--- | :--- |
| [QRR.lean](QRR.lean) | Umbrella module importing all 12 `QRR.*` modules |
| [QRR/Semaev2Term.lean](QRR/Semaev2Term.lean) | Short Weierstrass curve `secpCurve`, discriminant smoothness, and exact $m = 2$ Semaev identity (`S3_eq_symmetric`, `S3_eq_zero_iff_collinear`) |
| [QRR/Soundness.lean](QRR/Soundness.lean) | Automatic non-vanishing, automatic on-curve membership, coordinate-ring class-group soundness, and exact Riemann–Roch bijection (`qrr_bijection`) |
| [QRR/PolyElim.lean](QRR/PolyElim.lean) | Pre-reduced `TargetPowers`, coefficient interleavings `abOfC_{3,5,7}`, explicit quadratic integer systems `L3`/`L5`/`L7`, and modular equivalence (`coeff_equiv_m{3,5,7}`) |
| [QRR/RNSLift.lean](QRR/RNSLift.lean) | Sharp integer bounds ($B_{\max} \in \{12, 24, 23\}$), RNS/CRT quotient uniqueness, and the $9$-prime $64$-bit basis `secpRnsModuli` ($M > 48 p^2$) |
| [QRR/SecpPrime.lean](QRR/SecpPrime.lean) | Depth-bounded `ChainTree` evaluator, generalized Pocklington $N-1$ criterion, and Morrison $N+1$ criterion over `QuadExt` |
| [QRR/SecpPrimeCerts.lean](QRR/SecpPrimeCerts.lean) | Kernel-checked unconditional primality proofs `p_secp_prime`, `p_secp_fact_prime`, `secpCurve_secp_isElliptic`, and `secpRnsModuli_prime` |
| [QRR/HalfDim.lean](QRR/HalfDim.lean) | Monic approximate square root `approxSqrt`, fixed-$x$ collapse `qrr_half_dim_bijection` (degree $4d$), and fixed-$x$ `(H1)`-assisted $m = 3$ quartic equivalence `qrr_m3_single_scalar_equiv` |
| [QRR/BTN.lean](QRR/BTN.lean) | RNS-fused and bit-exposed Bipartite BTNs, degree/interface bounds ($\Delta^{10} \le |E|^9$), $K_{3m+2,9}$ biclique & local support counts, and unconditional `Z = |Relations|` bijections |
| [QRR/ConcreteExample.lean](QRR/ConcreteExample.lean) | End-to-end concrete witness instantiation on $E/\mathbb{F}_{43}$ (`example43_sum_eq_R`, `example43_half_dim_matches`) |
| [QRR/GLV.lean](QRR/GLV.lean) | Kernel-verified CM cube root `beta_secp`, `glvEndo` `AddMonoidHom`, `S3_glv_scale`, negation invariance (`Z(-R) = Z(R)`), Eisenstein norm disjointness ($r \le 127$), and exact 3-coset orbit sum (`qrrBTN_{3,5,7}_glv_orbit_sum`) |
| [QRR/DegreeSep.lean](QRR/DegreeSep.lean) | Formal multivariate weighted-degree invariant (`4d - 2k`), exact tightness (`4d ∈ {8, 12, 16}` separating `12 ≠ 2^3`), `(H1)`-assisted `4 < 8` separation, and uncollapsed quadratic/multilinear degree bounds |
| [QRR/BTNPareto.lean](QRR/BTNPareto.lean) | Per-equation split BTN (`mkQRRSplitBTN`, single-bit hubs support `2`, $\Delta \in \{448,644,771\}$, $\Delta^3 \le |E|^2$), exact $Z$ equivalence, factored `7/19/37` var-var RNS evaluators, and truth-table barrier $2^{448} > p_{\mathrm{secp}}$ |
| [scripts/audit_qrr_axioms.lean](scripts/audit_qrr_axioms.lean) | `#print axioms` audit across all 126 headline declarations |
| [QRR_RNS_PAPER.md](QRR_RNS_PAPER.md) | Markdown companion paper |
| [paper/qrr_rns_secp256k1.tex](paper/qrr_rns_secp256k1.tex) | IACR ePrint / arXiv `amsart` preprint source (+ [paper/references.bib](paper/references.bib)) |
| [.github/workflows/build-paper.yml](.github/workflows/build-paper.yml) | Automated GitHub Actions LaTeX PDF build & artifact workflow |

## Scope, Limitations, and Non-Claims

This formalization establishes exact algebraic, decision, and $\#\mathsf{P}$-preserving counting reductions. Consistent with Dias–Lima (`arXiv:2611.00517`) and Akshima et al. (ePrint `2026/3187`), the concrete `secp256k1` edge counts (`6,594`–`118,088`) sit orders of magnitude below asymptotic sub-exponential crossover, explicit truth tables for local constraints (`2^448 > 2^256 > p_secp`) exceed the group order, Theorem D.1's contraction runtime is not itself re-formalized in Lean, and no cryptographic break of `secp256k1` is claimed.
