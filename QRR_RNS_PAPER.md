# Unconditional Exact-Counting Bipartite Boolean Tensor Networks for Point-Decomposition Systems on `secp256k1`

**Quadratic Riemann–Roch RNS Theory, GLV 3-Coset Symmetry, and Pareto-Split Topologies**

> **Abstract.** Motivated by recent sub-exponential contraction bounds for sparse Bipartite Boolean Tensor Networks (**BTNs**) — notably OpenAI's Theorem D.1 ($\Delta \le \lceil |E|^{9/10} \rceil$) and Akshima et al.'s asymptotic ECDLP-to-BTN reduction (Cryptology ePrint 2026/3187) — we present an unconditional, kernel-verified **Lean 4.34.1 + Mathlib** compilation of bounded-$x$-coordinate point-decomposition systems on `secp256k1` ($E/\mathbb{F}_p : y^2 = x^3 + 7$, $p = 2^{256} - 2^{32} - 977$) into three partition-equivalent BTN families. For $(m, r) \in \{(3, 86), (5, 52), (7, 37)\}$ and every target $R = (x_R, y_R) \in E(\mathbb{F}_p)$ with $x_R \notin (0, 2^r)$, RNS-fused networks ($|E| \in \{6594, 9512, 11806\}$, $\Delta \in \{704, 1028, 1283\}$), bit-exposed networks ($|E_{\mathrm{bit}}| \in \{8672, 12626, 15956\}$, $\Delta_{\mathrm{bit}} \in \{838, 1028, 1283\}$), and per-equation split networks ($|E_{\mathrm{split}}| \in \{49856, 83564, 118088\}$, $\Delta_{\mathrm{split}} \in \{448, 644, 771\}$) all have partition functions equal to $|\mathcal{R}_{m,r}(R)|$ unconditionally (**Section 6**, `qrrBTN_*`, `qrrBitExposed_*`, `qrrSplit_*`), while `qrrSplit_m` additionally satisfies $\Delta^3 \le |E|^2$ with single-bit hubs of local support `2` and variable degree $\le 10$.
>
> Building on the divisor-norm identity of Joux and Vitse (ePrint 2010/157, Prop. 5) with $-R$ adjoined, we carry the construction end-to-end in Lean 4: coordinate-ring class-group soundness, automatic non-vanishing, and rational $y_i = -P(x_i)/Q(x_i)$ recovery with zero QR checks (**Theorem 3.1**); multivariate and univariate exact degree separation between `approxSqrt_d` (residual degree $4d \in \{8, 12, 16\}$) and `(H1)`-assisted $m = 3$ elimination (degree $4 < 8$, **Theorem 3.3**); unconditional GLV $\mathbb{Z}[\zeta_3]$ endomorphism equivariance, $Z(-R) = Z(R)$, and Eisenstein-norm disjoint $3$-coset orbit counting across $F_0 \sqcup F_1 \sqcup F_2$ (**Section 5**); kernel-verified primality of `p_secp` and all nine $64$-bit RNS primes ($M > 48 p^2$) via `ChainTree` Morrison/Pocklington certificates without `native_decide` (**Section 4**); factored RNS evaluators using `7/19/37` variable–variable multiplications per modulus (`63/171/333` total); and explicit truth-table barriers $2^{448}, 2^{644}, 2^{771} > 2^{256} > p_{\mathrm{secp}}$. All **12** library modules (`10,262` total lines, `375` theorems/lemmas, `242` definitions/structures/instances) compile cleanly (`lake build QRR`, `2036` jobs, `0` warnings), and all **126** audited declarations depend strictly on `{propext, Classical.choice, Quot.sound}`.

---

## 1. Global Setup and Parameters

- **Field prime (`secp256k1`):** $p = 2^{256} - 2^{32} - 977$, unconditionally kernel-certified prime (`p_secp_prime`), satisfying $p > 3$, $p \ne 7$, $p \equiv 3 \pmod 4$, $p \equiv 1 \pmod 3$, and $p \equiv 1 \pmod 7$.
- **Elliptic curve:** Short Weierstrass model $E/\mathbb{F}_p : y^2 = x^3 + 7$ ($a_1 = a_2 = a_3 = a_4 = 0$, $a_6 = 7$), discriminant $\Delta(E) = -21168 = -2^4 \cdot 3^3 \cdot 7^2$, yielding global instances `p_secp_fact_prime` and `secpCurve_secp_isElliptic`.
- **Target point & factor-base bounds:** Affine target $R = (x_R, y_R) \in E(\mathbb{F}_p)$, odd arity $m = 2d - 1 \ge 3$ with $(m, d, r) \in \{(3, 2, 86), (5, 3, 52), (7, 4, 37)\}$, strictly ordered abscissae $0 < x_0 < \cdots < x_{m-1} < 2^r$, and $x_R \notin (0, 2^r)$.

> **Scope and Non-Claims:** Consistent with Dias–Lima (`arXiv:2611.00517`) and Akshima et al. (ePrint `2026/3187`), this paper establishes an **exact algebraic, decision, and $\#\mathsf{P}$-preserving counting reduction** only. Our `secp256k1` instances lie orders of magnitude below asymptotic sub-exponential crossover thresholds, retain implicit local constraint degrees $448$–$1283$ ($2^{448} > 2^{256} > p$), and claim **no cryptographic break of `secp256k1`** (Section 10).

---

## 2. Exact 2-Term Symmetric Semaev Identity (`m = 2`)

- **Lemma 2.1 (`S3_eq_symmetric`):** $S_3(x_1, x_2, x_3) = (x_1 - x_2)^2 x_3^2 - 2\bigl((x_1 + x_2) x_1 x_2 + 14\bigr) x_3 + (x_1 x_2)^2 - 28(x_1 + x_2) = e_2^2 - 4 e_1 (e_3 + 7)$ over $\mathbb{Z}[x_1, x_2, x_3]$.
- **Theorem 2.2 (`S3_eq_zero_iff_collinear`):** Over any field $F$ with $2 \ne 0$, distinct $x_1, x_2, x_3 \in F$ with $y_i^2 = x_i^3 + 7$ admit signs $\varepsilon_i \in \{\pm 1\}$ such that $\sum (x_i, \varepsilon_i y_i) = O$ iff $e_2^2 - 4 e_1 (e_3 + 7) = 0$.

---

## 3. Quadratic Riemann–Roch Bijection & Degree Separation (`m = 2d - 1 >= 3`)

Following Joux and Vitse (ePrint 2010/157, Prop. 5) specialized to $y^2 = x^3 + 7$ with $-R$ adjoined, define $P_a(x) = x^d + \sum_{k=0}^{d-1} a_k x^k$ and $Q_b(x) = \sum_{k=0}^{d-2} b_k x^k$, subject to
$$\text{(H1)}\;\; P(x_R) - Q(x_R)y_R = 0, \qquad \text{(H2)}\;\; P(x)^2 - Q(x)^2(x^3 + 7) = (x - x_R)\prod_{i=0}^{m-1}(x - x_i).$$

- **Theorem 3.1 (`QRR/Soundness.lean`):** (H1)–(H2) force $Q(x_i) \ne 0$, $Q(x_R) \ne 0$, automatic on-curve $y_i := -P(x_i)/Q(x_i)$ with zero QR checks (`onCurve_of_H2`), group-law soundness via $\mathrm{Cl}(F[E]) \simeq E(F)$, and exact 1-to-1 bijection (`qrr_bijection`).
- **Theorem 3.2 (`QRR/HalfDim.lean`):** For fixed pairwise distinct $x_0, \dots, x_{m-1} \in F \setminus \{x_R\}$ ($2 \ne 0$): (i) `approxSqrt` uniquely recovers $P^*(b)$ with $\deg(P^*(b)^2 - H_b) < d$ (`qrr_half_dim_bijection`, leaving $d-1$ unknowns $b$); (ii) `(H1)`-assisted $m = 3$ collapse (`qrr_m3_single_scalar_equiv`) recovers $a_1(b_0)$ and $a_0(b_0)$ quadratically into three equations of degree $\le 4$ in $b_0$.
- **Theorem 3.3 — Formal Degree Separation (`QRR/DegreeSep.lean`):**
  - `approxSqrtRing_residual_totalDegree_le` & `G_mv_degree_bounds`: general multivariate `approxSqrt_d` residuals satisfy $\operatorname{totalDegree} \le 4d - 2k \le 4d$.
  - `approxSqrtRing_d{2,3,4}_tight`, `m3H1_degrees_le_4`, `secp_m3_m5_m7_exact_degrees`: over `ZMod p_secp` (`2 ≠ 0, 5 ≠ 0`), general `approxSqrt_d` hits exact residual degree $4d \in \{8, 12, 16\}$ (strictly separating $4\cdot 3 = 12 \ne 2^3 = 8$ at $d = 3$), whereas `(H1)`-assisted $m = 3$ achieves exact degree $4 < 8$.
  - `esym3_totalDegree_le`, `esym5_totalDegree_le`, `L3_totalDegree_bounds`: uncollapsed `L3` has $c$-degree $\le 1$ on $L_R$, $\le 2$ on all $L_k$, and $x$-degree $\le j$ on $e_j$.

---

## 4. Polynomial Elimination, RNS Lifting, and Kernel Primality (`QRR/PolyElim.lean`, `RNSLift.lean`, `SecpPrime*.lean`)

- **Integer equations `L3`, `L5`, `L7`:** $m + 2$ quadratic-in-$c$, multilinear-in-$x$ equations divisible by $p$ iff (H1)–(H2) hold mod $p$ (`coeff_equiv_m{3,5,7}`), bounded on `secp256k1` by $|L^{(m)}_k| < B_{\max} p^2$ with $B_{\max} \in \{12, 24, 23\}$ (tight `(3, 1, 3, 4, 8, 14, 24) p^2` for $m = 5$).
- **Exact RNS lifting (`rns_iff_existsUnique_shifted`):** Nine $64$-bit primes `secpRnsModuli` ($m_j = 2^{64} - \delta_j$ for $\delta = (59, 83, 95, 179, 189, 257, 279, 323, 353)$) satisfy $M > 2^{567} > 48 p^2$ and bijectively encode divisibility by $p$ into unique $262$-bit shifted quotients $q'_k \in [0, 2Bp)$.
- **Unconditional kernel primality (`Theorem 4.4`):** Depth-$\le 7$ balanced 4-bit `ChainTree` certificates prove `secpRnsModuli_prime` (Pocklington $N-1$) and `p_secp_prime` (Morrison $N+1$ with $56$-digit factor $q_1 \mid p_{\mathrm{secp}}+1$) strictly in Lean's kernel without `native_decide`.

---

## 5. GLV Endomorphism Symmetry & Unconditional 3-Coset Counting (`QRR/GLV.lean`)

1. **Concrete CM cube root (`beta_secp`):** Kernel-verified `beta_secp_nat = 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee` satisfies $\beta_{\mathrm{secp}}^2 + \beta_{\mathrm{secp}} + 1 = 0$, $\beta_{\mathrm{secp}}^3 = 1$, $\beta_{\mathrm{secp}} \ne 1$, and $\beta_{\mathrm{secp}}^{-1} = \beta_{\mathrm{secp}}^2$.
2. **Endomorphism & Witness Equivariance (`glvEndo`, `S3_glv_scale`, `qrr_glv_witness_equiv`, `qrr_neg_witness_equiv`, `qrrBTN_*_Z_neg_eq`):** $\varphi_\omega(x, y) = (\omega x, y)$ is an `AddMonoidHom` with $\varphi_\omega^3 = \mathrm{id}$ and $\varphi_\omega^2 + \varphi_\omega + \mathrm{id} = 0$; $S_3(\omega x_1,\omega x_2,\omega x_3) = \omega S_3(x_1,x_2,x_3)$; scaling $(a_k, b_k)$ and negating $Q \mapsto -Q$ preserve QRR solutions (`Z(-R) = Z(R)`).
3. **Eisenstein Norm Disjointness & 3-Coset Sum (`glv_coset_disjoint_*`, `qrrBTN_{3,5,7}_glv_orbit_sum`):** Because $0 < x^2 + xy + y^2 < 3(2^r)^2 \le p_{\mathrm{secp}}$ holds for all $r \le 127$ (hence $r \in \{86, 52, 37\}$), $F_0, F_1, F_2$ ($F_k = \beta_{\mathrm{secp}}^k \cdot (0, 2^r)$) are pairwise disjoint in $\mathbb{Z}/p_{\mathrm{secp}}\mathbb{Z}$. When $x_R \notin F_0 \cup F_1 \cup F_2$, summing $Z$ of `qrrBTN_m` over $\{R, \varphi_\beta^2(R), \varphi_\beta(R)\}$ equals `Nat.card (ThreeCosetDecomps r m hR)` with zero overlap.

---

## 6. Three BTN Topologies, Pareto Frontier, RNS Multiplications, and Explicit Barrier (`QRR/BTN.lean`, `QRR/BTNPareto.lean`)

| $(m, d, r)$ | $B_{\max}$ | Fused $|E|$ / $\Delta$ | Bit-Exposed $|E|$ / $\Delta$ | Split $|E_{\mathrm{split}}|$ / $\Delta_{\mathrm{split}}$ | $\Delta^{10} \le |E|^9$ | $\Delta^3 \le |E|^2$ | Var-Var RNS Mults (per mod / 9 mods) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(3, 2, 86)$ | $12$ | `6,594` / `704` | `8,672` / `838` | `49,856` / `448` | Verified (all 3) | Verified (Split) | `7` / `63` |
| $(5, 3, 52)$ | $24$ | `9,512` / `1,028` | `12,626` / `1,028` | `83,564` / `644` | Verified (all 3) | Verified (Split) | `19` / `171` |
| $(7, 4, 37)$ | $23$ | `11,806` / `1,283` | `15,956` / `1,283` | `118,088` / `771` | Verified (all 3) | Verified (Split) | `37` / `333` |

- **Partition-function equality (`Corollary 6.3`, `qrrSplit_{3,5,7}_Z_eq_card_relations`):** For all $(m, r) \in \{(3, 86), (5, 52), (7, 37)\}$, `Z(qrrSplit_m) = Z(mkQRRBitExposedBTN) = Z(qrrBTN_m) = |Relations|`.
- **Single-bit hubs (`splitBTN_var_support_eq_two`):** In `mkQRRSplitBTN`, every variable node represents a single bit (`support = 2`, degree $\le 10$) and check nodes split per equation (`eqCheck k j`) with $\Delta_{\mathrm{split}} \in \{448, 644, 771\}$.
- **Explicit truth-table barrier (`explicit_table_exceeds_group_order`):** $2^{255} < p_{\mathrm{secp}} < 2^{256} < 2^{448} < 2^{644} < 2^{771}$, proving bit-level lookup tables exceed $p_{\mathrm{secp}}$.

---

## 7. Concrete End-to-End Instantiation over $E/\mathbb{F}_{43}$ (`QRR/ConcreteExample.lean`)

Over $E/\mathbb{F}_{43}: y^2 = x^3 + 7$ with $x = (2, 7, 12)$, $y = (12, 7, 12)$, $R = (32, 40)$, $c = (41, 29, 38)$:
- `L3 x c tp = (-12, -31, 3, 150, -321) * 43`, $(2, 12) + (7, 7) + (12, 12) = (32, 40)$, and $b_0 = 38$ recovers $a_1(38) = 29$, $a_0(38) = 41$.

---

## 8. Verification Inventory (`lake build QRR` & `scripts/audit_qrr_axioms.lean`)

| File | Lines | Theorems / Lemmas | Defs / Structs / Insts | Role |
| :--- | ---: | ---: | ---: | :--- |
| [QRR.lean](file:///c:/Users/User/Downloads/FFT/QRR.lean) | 12 | 0 | 0 | Root umbrella importing all 12 modules |
| [QRR/Semaev2Term.lean](file:///c:/Users/User/Downloads/FFT/QRR/Semaev2Term.lean) | 392 | 14 | 5 | Curve setup & 2-term Semaev identity |
| [QRR/Soundness.lean](file:///c:/Users/User/Downloads/FFT/QRR/Soundness.lean) | 974 | 26 | 7 | Class-group QRR bijection & automatic on-curve $y_i$ |
| [QRR/PolyElim.lean](file:///c:/Users/User/Downloads/FFT/QRR/PolyElim.lean) | 636 | 51 | 24 | `TargetPowers`, `abOfC`, quadratic integer systems `L3/5/7` |
| [QRR/RNSLift.lean](file:///c:/Users/User/Downloads/FFT/QRR/RNSLift.lean) | 763 | 42 | 3 | Tight bounds $B_{\max}\in\{12,24,23\}$ & 9-prime RNS lifting |
| [QRR/SecpPrime.lean](file:///c:/Users/User/Downloads/FFT/QRR/SecpPrime.lean) | 587 | 19 | 28 | `ChainTree` verifier, Pocklington $N-1$, Morrison $N+1$ |
| [QRR/SecpPrimeCerts.lean](file:///c:/Users/User/Downloads/FFT/QRR/SecpPrimeCerts.lean) | 781 | 34 | 77 | Kernel certificates for `p_secp` & `secpRnsModuli` |
| [QRR/HalfDim.lean](file:///c:/Users/User/Downloads/FFT/QRR/HalfDim.lean) | 439 | 10 | 8 | Fixed-$x$ `approxSqrt` & `(H1)`-assisted $m=3$ collapse |
| [QRR/BTN.lean](file:///c:/Users/User/Downloads/FFT/QRR/BTN.lean) | 1,993 | 62 | 31 | RNS-fused & bit-exposed BTNs, $K_{3m+2,9}$, exact $Z$ |
| [QRR/ConcreteExample.lean](file:///c:/Users/User/Downloads/FFT/QRR/ConcreteExample.lean) | 184 | 11 | 8 | End-to-end $E/\mathbb{F}_{43}$ witness |
| [QRR/GLV.lean](file:///c:/Users/User/Downloads/FFT/QRR/GLV.lean) | 1,336 | 60 | 21 | `beta_secp`, `glvEndo`, `Z(-R)=Z(R)`, 3-coset orbit sum |
| [QRR/DegreeSep.lean](file:///c:/Users/User/Downloads/FFT/QRR/DegreeSep.lean) | 1,017 | 19 | 9 | Exact degree separation ($4 < 8$, $4d \in \{8, 12, 16\}$) |
| [QRR/BTNPareto.lean](file:///c:/Users/User/Downloads/FFT/QRR/BTNPareto.lean) | 1,009 | 27 | 21 | Per-equation split BTN ($\Delta^3 \le E^2$), `7/19/37` mults, barrier |
| [scripts/audit_qrr_axioms.lean](file:///c:/Users/User/Downloads/FFT/scripts/audit_qrr_axioms.lean) | 139 | 0 | 0 | `#print axioms` audit across all 126 declarations |
| **Total** | **10,262** | **375** | **242** | **2,036 build jobs, 0 warnings, standard axioms only** |
