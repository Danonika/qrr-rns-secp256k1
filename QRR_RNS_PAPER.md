# Mixed-Coset Eisenstein QRR–RNS, Degree-3 Boolean Tensor Compilation, and Unconditional Gate-Complexity Separation for `secp256k1`

> **Abstract.** Motivated by sub-exponential contraction results for sparse Bipartite Boolean Tensor Networks (**BTNs**) — notably OpenAI's Theorem D.1 ($\Delta \le \lceil |E|^{9/10} \rceil$) and Akshima et al.'s asymptotic ECDLP-to-BTN framework (Cryptology ePrint 2026/3187) — we present three standalone mathematical and circuit-complexity contributions on `secp256k1` ($E/\mathbb{F}_p : y^2 = x^3 + 7$, $p = 2^{256} - 2^{32} - 977$), paired with a complete **Lean 4.34.1 + Mathlib** formalization and offline native `.NET` benchmark validation:
>
> 1. **Mixed-Coset Eisenstein-Ring QRR–RNS Theory ([QRR/EisensteinGLV.lean](file:///c:/Users/User/Downloads/FFT/QRR/EisensteinGLV.lean)):** Naive integer instantiation of mixed GLV factor-base points overflows the 576-bit 9-prime RNS basis already at $m = 3$ ($\beta_{\mathrm{secp}}^m > 2^{254m} > M_9$). Lifting elementary symmetric sums into the Eisenstein ring $\mathbb{Z}[\omega]/(\omega^2 + \omega + 1)$ with pre-reduced modulo-$p$ multipliers restores sharp bounds $B_{\max} \in \{12, 8, 24, 15, 23\}$, expands combinatorial relation density by up to $3^m$, rescues $m = 7, r = 37$ from being $>200\times$ sub-threshold under homogeneous 3-coset GLV to $>3p$ above threshold, compresses factor-base bit-widths ($r = 86 \to 85$, $r = 52 \to 51$), and yields exact-counting mixed BTNs satisfying $\Delta^{10} \le |E|^9$.
> 2. **Universal Degree-3 BTN Compiler & Gate-Complexity Separation ([QRR/GateBTN.lean](file:///c:/Users/User/Downloads/FFT/QRR/GateBTN.lean)):** Resolving the explicit truth-table barrier $2^{448} > p_{\mathrm{secp}}$ on split RNS constraints, our daisy-chain compiler `CheckedDAG.toDegree3BTN` translates any 2-input Boolean DAG with checks into an exact-counting BTN with uniform degree $\Delta \le 3$ and local tensor table size $\le 8$ (`edgeCount = 2 + nIn + 7 * nGates + 3 * nChecks`). Compiling our verified 2-fold 64-bit pseudo-Mersenne RNS gate library gives concrete `secp256k1` degree-3 BTNs with `(6,558,503; 12,336,769; 20,024,776)` gates and `(45,912,027; 86,360,999; 140,178,155)` edges — achieving formal gate-count separations of `47x / 42x / 36x` (schoolbook) and `26x / 23x / 20x` (Karatsuba-2 lower bound) over functional square-root + projective EC circuits (while remaining below relational EC schoolbook gates).
> 3. **Empirical Validation & Honest Complexity Boundary (`benchmarks/`):** Offline C# 5 benchmarks (seed `20261214`) measure up to `23x` target-coverage gains across primes $p \equiv 7 \pmod{12}$ (`100%` surjectivity where ordinary bases cover `0–23%`), `0` counting discrepancies across all `30` exact RNS vs. $E(\mathbb{F}_p)$ tests, and an $\Omega(b)$ global treewidth and CRT-cutwidth barrier across scaled $b$-bit witness primal graphs ($b \in \{8, \dots, 32\}$) despite local degree $\Delta = 3$.
>
> All **14** library modules in `QRR/` (`19,462` lines; `19,665` lines across all `16` Lean files with `664` theorems/lemmas and `436` definitions/structures/instances) compile cleanly (`lake build QRR`, `2,038` build jobs, `0` warnings), and all **174** audited declarations depend strictly on `{propext, Classical.choice, Quot.sound}`.

---

## 1. Global Setup and Parameters

- **Field prime (`secp256k1`):** $p = 2^{256} - 2^{32} - 977$, unconditionally kernel-certified prime (`p_secp_prime`), satisfying $p > 3$, $p \ne 7$, $p \equiv 3 \pmod 4$, $p \equiv 1 \pmod 3$, and $p \equiv 1 \pmod 7$.
- **Elliptic curve:** Short Weierstrass model $E/\mathbb{F}_p : y^2 = x^3 + 7$ ($a_1 = a_2 = a_3 = a_4 = 0$, $a_6 = 7$), discriminant $\Delta(E) = -21168 = -2^4 \cdot 3^3 \cdot 7^2$, yielding global instances `p_secp_fact_prime` and `secpCurve_secp_isElliptic`.
- **Target point & factor-base bounds:** Affine target $R = (x_R, y_R) \in E(\mathbb{F}_p)$, odd arity $m = 2d - 1 \ge 3$ with $(m, d, r) \in \{(3, 2, 86), (5, 3, 52), (7, 4, 37)\}$ (plus compressed $r \in \{85, 51\}$ under mixed GLV), strictly ordered abscissae, and $x_R$ outside the selected factor base.

> **Scope and Non-Claims:** Consistent with Dias–Lima (`arXiv:2611.00517`) and Akshima et al. (ePrint `2026/3187`), this work establishes exact algebraic, decision, $\#\mathsf{P}$-preserving counting, and gate-complexity separations only. While `qrrDeg3BTN_m` eliminates local table size down to $\le 8$ ($\Delta \le 3$), global treewidth and CRT cutwidth grow as $\Omega(b)$, and **no cryptographic break of `secp256k1` is claimed**.

---

## 2. Core QRR Algebra, Degree Separation, RNS Lifting & Kernel Primality

- **Semaev $m=2$ Identity (`QRR/Semaev2Term.lean`):** `S3_eq_symmetric` and `S3_eq_zero_iff_collinear`.
- **Uncollapsed QRR Class-Group Bijection (`QRR/Soundness.lean`):** Specializing Joux–Vitse (ePrint 2010/157, Prop. 5) to $y^2 = x^3 + 7$ with $-R$ adjoined gives (H1)–(H2), automatically forcing $Q(x_i) \ne 0$, $Q(x_R) \ne 0$, and $y_i = -P(x_i)/Q(x_i) \in E(F)$ with zero QR checks (`qrr_bijection`).
- **Fixed-$x$ Elimination Degree Separation (`QRR/HalfDim.lean`, `QRR/DegreeSep.lean`):** General $d$-step `approxSqrt_d` hits exact residual degree $4d \in \{8, 12, 16\}$ (`12 != 2^3` at $d=3$), whereas `(H1)`-assisted $m = 3$ collapse reaches exact degree $4 < 8$.
- **9-Prime RNS Lifting & Kernel Primality (`QRR/PolyElim.lean`, `RNSLift.lean`, `SecpPrime*.lean`):** Sharp integer bounds $B_{\max} \in \{12, 24, 23\}$ (`< 48 p^2 < M_9`), unique 262-bit shifted quotients $q'_k \in [0, 2Bp)$, and `ChainTree` Morrison/Pocklington primality proofs with zero `native_decide`.
- **Fused, Bit-Exposed, and Split BTNs (`QRR/BTN.lean`, `QRR/BTNPareto.lean`):**

| $(m, d, r)$ | $B_{\max}$ | Fused $|E|$ / $\Delta$ | Bit-Exposed $|E|$ / $\Delta$ | Split $|E_{\mathrm{split}}|$ / $\Delta_{\mathrm{split}}$ | $\Delta^{10} \le |E|^9$ | $\Delta^3 \le |E|^2$ | Var-Var RNS Mults (1 mod / 9 mods) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(3, 2, 86)$ | $12$ | `6,594` / `704` | `8,672` / `838` | `49,856` / `448` | Verified (all 3) | Verified (Split) | `7` / `63` |
| $(5, 3, 52)$ | $24$ | `9,512` / `1,028` | `12,626` / `1,028` | `83,564` / `644` | Verified (all 3) | Verified (Split) | `19` / `171` |
| $(7, 4, 37)$ | $23$ | `11,806` / `1,283` | `15,956` / `1,283` | `118,088` / `771` | Verified (all 3) | Verified (Split) | `37` / `333` |

---

## 3. Pillar 1 — $3^m$-Fold Mixed-Coset Eisenstein QRR–RNS (`QRR/EisensteinGLV.lean`)

- **Dynamic-Range Overflow Separation (`naive_glv_rep_overflow`):** $2^{254} < \beta_{\mathrm{secp}}$ and $\prod_{j=0}^8 m_j < \beta_{\mathrm{secp}}^m$ for all $m \ge 3$ — naively plugging mixed coset points into RNS overflows $M_9$ even at $x_i = 1, m = 3$.
- **Symbolic $\mathbb{Z}[\omega]$ Lift & Karatsuba Identity (`eisenstein_mul_karatsuba`, `abs_L*_eis_lt_*`):** Evaluating symmetric sums symbolically in $\mathbb{Z}[\omega]/(\omega^2 + \omega + 1)$ (`3`-product multiplication) with pre-reduced modulo-$p$ multipliers gives tight bounds $B_{\max}(3,86)=12$, $B_{\max}(3,85)=8$, $B_{\max}(5,52)=24$, $B_{\max}(5,51)=15$, $B_{\max}(7,37)=23$.
- **Threshold Rescue & 1-Bit Compression (`mixed_density_*`):**
  - $(3, 86)$: $\binom{2^{86}-1}{3} < p < 17p < \binom{3(2^{86}-1)}{3}$; compressed $(3, 85)$: $10\binom{2^{85}-1}{3} < p < 2p < \binom{3(2^{85}-1)}{3}$.
  - $(5, 52)$: $7\binom{2^{52}-1}{5} < p < 32p < \binom{3(2^{52}-1)}{5}$; compressed $(5, 51)$: $200\binom{2^{51}-1}{5} < p < \binom{3(2^{51}-1)}{5}$.
  - **$(7, 37)$ Rescue:** Homogeneous 3-coset GLV is $>200\times$ below threshold ($200 \cdot 3\binom{2^{37}-1}{7} < p$), whereas $3^7$-fold mixed Eisenstein GLV crosses above $3p$.
- **Exact Mixed-Coset BTN Metrics (`qrrMixedGLV_metrics`, `+20m` selector wires):** `(3,86)`: `|E| = 6,654`, `Δ = 710`; `(3,85)`: `6,651 / 710`; `(5,52)`: `9,612 / 1,038`; `(5,51)`: `9,562 / 1,033`; `(7,37)`: `11,946 / 1,297` — all satisfying $\Delta^{10} \le |E|^9$ and exact `Z = Nat.card MixedCosetDecomps`.

---

## 4. Pillar 2 — Universal Degree-3 BTN Compiler & Gate-Complexity Separation (`QRR/GateBTN.lean`)

- **Daisy-Chain Degree-3 Compiler (`CheckedDAG.toDegree3BTN`):** Compiles any `CheckedDAG` into a `BipartiteBTN` with `maxDegree <= 3`, local truth-table size `<= 8`, `edgeCount = 2 + nIn + 7*nGates + 3*nChecks`, and exact `Z`.
- **Verified 2-Fold Pseudo-Mersenne RNS Gate Library (`2^64 - δ`, `0 < δ < 2^10`):** `reduce65_pm64` (`582`), `mod128_pm64` (`5,772`), `modAdd64` (`902`), `modSub64` (`960`), `modMul64` (`30,348`).
- **Concrete `secp256k1` Degree-3 BTNs & Separation (`qrr_vs_functional_ec_gate_reduction`):**
  Functional EC verification requires at least `255*m + 12*(m-1) + 2` `256`-bit muls (`791 / 1325 / 1859`, with `(mulDAG 256 256).nGates = 393,216` schoolbook and `karatsuba2_256LowerBound = 221,184`), while relational EC needs `3*m + 12*(m-1) + 2` (`35 / 65 / 95` muls):

| $m$ | RNS Muls/Mod | RNS Gates/Mod | Total DAG Gates $G_m$ | Checks | Deg-3 Edges $|E|$ | vs. Func EC (Schoolbook) | vs. Func EC (Karatsuba-2 LB) | vs. Rel EC (Schoolbook) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $3$ | $17$ | `542,508` | `6,558,503` | `56` | `45,912,027` | **`> 47x`** (`47.42x`) | **`> 26x`** (`26.68x`) | `2.10x` (`13,762,560`) |
| $5$ | $35$ | `1,120,334` | `12,336,769` | `80` | `86,360,999` | **`> 42x`** (`42.23x`) | **`> 23x`** (`23.76x`) | `2.07x` (`25,559,040`) |
| $7$ | $59$ | `1,893,050` | `20,024,776` | `104` | `140,178,155` | **`> 36x`** (`36.50x`) | **`> 20x`** (`20.53x`) | `1.87x` (`37,355,520`) |

---

## 5. Pillar 3 — Offline Native Benchmarks (`benchmarks/`, Seed `20261214`)

- **`results_surjectivity.csv`:** Mixed Eisenstein cosets achieve up to `23.00x` target-coverage gain (`100%` coverage at `p=67 m=5 X=6`, `p=103 m=3 X=5`, `p=127 m=5 X=6`, `p=151 m=3 X=7`, `p=163 m=3 X=6`, `p=223 m=3 X=6` where ordinary bases cover `0%–23.19%`).
- **`results_dpll_counts.csv`:** All `30/30` runs across `p ∈ {43, 67, 79, 103, 127}` (ordinary + mixed GLV, including `p=43, R=(17, 12)` and `(42, 36)`) achieve **`0` discrepancies** against independent exhaustive $E(\mathbb{F}_p)$ enumeration.
- **`results_gate_treewidth.csv`:** Scaled bit-exposed witness primal graphs (`b ∈ {8, 12, 16, 20, 24, 32}`, `m=3`) confirm `tw_minfill = 21, 22, 36, 41, 39, 50` (`1.563b–2.625b`), `tw_mmd_lb = 12, 13, 18, 19, 20, 25` (`0.781b–1.500b`), and balanced CRT vertex cuts `28, 41, 50, 64, 78, 105`, establishing an explicit $\Omega(b)$ global barrier despite $\Delta = 3$.

---

## 6. Verification Inventory (`lake build QRR` & `scripts/audit_qrr_axioms.lean`)

| File | Lines | Theorems / Lemmas | Defs / Structs / Insts | Role |
| :--- | ---: | ---: | ---: | :--- |
| [QRR.lean](file:///c:/Users/User/Downloads/FFT/QRR.lean) | 14 | 0 | 0 | Root umbrella importing all 14 modules |
| [QRR/Semaev2Term.lean](file:///c:/Users/User/Downloads/FFT/QRR/Semaev2Term.lean) | 392 | 14 | 5 | Curve setup & 2-term Semaev identity |
| [QRR/Soundness.lean](file:///c:/Users/User/Downloads/FFT/QRR/Soundness.lean) | 974 | 26 | 7 | Class-group QRR bijection & automatic on-curve $y_i$ |
| [QRR/PolyElim.lean](file:///c:/Users/User/Downloads/FFT/QRR/PolyElim.lean) | 636 | 51 | 24 | `TargetPowers`, `abOfC`, quadratic integer systems `L3/5/7` |
| [QRR/RNSLift.lean](file:///c:/Users/User/Downloads/FFT/QRR/RNSLift.lean) | 763 | 42 | 3 | Tight bounds $B_{\max}\in\{12,24,23\}$ & 9-prime RNS lifting |
| [QRR/SecpPrime.lean](file:///c:/Users/User/Downloads/FFT/QRR/SecpPrime.lean) | 587 | 19 | 26 | `ChainTree` verifier, Pocklington $N-1$, Morrison $N+1$ |
| [QRR/SecpPrimeCerts.lean](file:///c:/Users/User/Downloads/FFT/QRR/SecpPrimeCerts.lean) | 781 | 34 | 77 | Kernel certificates for `p_secp` & `secpRnsModuli` |
| [QRR/HalfDim.lean](file:///c:/Users/User/Downloads/FFT/QRR/HalfDim.lean) | 439 | 10 | 8 | Fixed-$x$ `approxSqrt` & `(H1)`-assisted $m=3$ collapse |
| [QRR/BTN.lean](file:///c:/Users/User/Downloads/FFT/QRR/BTN.lean) | 1,993 | 62 | 28 | RNS-fused & bit-exposed BTNs, $K_{3m+2,9}$, exact $Z$ |
| [QRR/ConcreteExample.lean](file:///c:/Users/User/Downloads/FFT/QRR/ConcreteExample.lean) | 184 | 11 | 8 | End-to-end $E/\mathbb{F}_{43}$ witness |
| [QRR/GLV.lean](file:///c:/Users/User/Downloads/FFT/QRR/GLV.lean) | 1,336 | 60 | 19 | `beta_secp`, `glvEndo`, `Z(-R)=Z(R)`, 3-coset orbit sum |
| [QRR/DegreeSep.lean](file:///c:/Users/User/Downloads/FFT/QRR/DegreeSep.lean) | 1,017 | 19 | 9 | Exact degree separation ($4 < 8$, $4d \in \{8, 12, 16\}$) |
| [QRR/BTNPareto.lean](file:///c:/Users/User/Downloads/FFT/QRR/BTNPareto.lean) | 1,009 | 27 | 20 | Per-equation split BTN ($\Delta^3 \le E^2$), `7/19/37` mults, barrier |
| [QRR/EisensteinGLV.lean](file:///c:/Users/User/Downloads/FFT/QRR/EisensteinGLV.lean) | 2,380 | 68 | 47 | $3^m$ mixed-coset Eisenstein QRR–RNS, overflow & $m=7$ rescue |
| [QRR/GateBTN.lean](file:///c:/Users/User/Downloads/FFT/QRR/GateBTN.lean) | 6,971 | 221 | 155 | Daisy-chain $\Delta \le 3$ BTN compiler, PM-64 RNS library, $47\times$ sep |
| [scripts/audit_qrr_axioms.lean](file:///c:/Users/User/Downloads/FFT/scripts/audit_qrr_axioms.lean) | 189 | 0 | 0 | `#print axioms` audit across all 174 declarations |
| **Total** | **19,665** | **664** | **436** | **2,038 build jobs, 0 warnings, standard axioms only** |
