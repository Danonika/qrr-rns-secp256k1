# Unconditional Exact-Counting Bipartite Boolean Tensor Networks for Point-Decomposition Systems on `secp256k1`

**Quadratic Riemann–Roch RNS Theory, Fixed-Abscissa Eliminations, and Kernel-Verified Lean 4 Formalization**

> **Abstract.** We present and unconditionally machine-verify in **Lean 4.34.1 + Mathlib** an exact-counting compilation of bounded-$x$-coordinate point-decomposition problems on the `secp256k1` elliptic curve $E/\mathbb{F}_p : y^2 = x^3 + 7$ ($p = 2^{256} - 2^{32} - 977$) into RNS-fused ($|E| \in \{6594, 9512, 11806\}$, $\Delta \in \{704, 1028, 1283\}$) and bit-exposed ($|E_{\mathrm{bit}}| \in \{8672, 12626, 15956\}$, $\Delta_{\mathrm{bit}} \in \{838, 1028, 1283\}$) **Bipartite Boolean Tensor Networks**. For $(m, r) \in \{(3, 86), (5, 52), (7, 37)\}$ and every valid target $R = (x_R, y_R) \in E(\mathbb{F}_p)$ with $x_R \notin (0, 2^r)$, our main theorem establishes $Z(\mathcal{N}_m^{\mathrm{bit}}) = Z(\mathcal{N}_m) = |\mathcal{R}_{m,r}(R)|$ unconditionally—counting every strictly ordered decomposition $\sum_{i=0}^{m-1} (x_i, y_i) = R$ ($0 < x_0 < \cdots < x_{m-1} < 2^r$) exactly once—alongside $\Delta^{10} \le |E|^9$, formalized $K_{3m+2, 9}$ biclique connectivity, and exact local variable support counts $\{2^r, p, 2Bp\}$ (**Section 5**).
>
> Our algebraic starting point is the principal-divisor norm identity of Joux and Vitse (Cryptology ePrint Archive 2010/157, Prop. 5), specialized to $y^2 = x^3 + 7$ with target $-R$ adjoined: $g(x,y) = P(x) + Q(x)y$ with monic $P$ of degree $d = (m+1)/2$ and $\deg Q \le d - 2$ ($m = 2d - 1 \ge 3$). Our genuine contribution carries this construction unconditionally end-to-end in Lean 4 through Mathlib's coordinate-ring class group: we prove automatic non-vanishing ($Q(x_i) \ne 0$, $Q(x_R) \ne 0$), rational sign recovery $y_i = -P(x_i)/Q(x_i)$ with zero quadratic-residuosity checks, and exact bijection onto ordered decompositions (**Theorem 3.1**); derive integer equations $L^{(m)}_k(x, c)$ that are quadratic in $c$ and multilinear (total degree $\le m$) in $x$, with sharp bounds $|L^{(m)}_k| < B_{\max} p^2$ for $B_{\max} \in \{12, 24, 23\}$ (tight constants $\{3, 1, 3, 4, 8, 14, 24\}$ for $m=5$); lift divisibility by $p$ to unique bounded shifted quotients across a $9$-prime $64$-bit RNS basis satisfying $M = \prod_{j=0}^{8} m_j > 48 p^2$ (**Theorem 4.3**); and verify **unconditional kernel primality** of $p_{\mathrm{secp}}$ (Morrison $N+1$) and all nine RNS moduli (Pocklington $N-1$) via balanced $4$-bit trace trees (`ChainTree`) without `native_decide` (**Theorem 4.4**).
>
> For **fixed** pairwise distinct abscissae $x_0, \dots, x_{m-1} \in F \setminus \{x_R\}$ (when $2 \ne 0$), we also formalize two distinct eliminations of $P$: a general $d$-step approximate square root reducing the $m$ auxiliary unknowns $(a, b)$ to $d-1$ unknowns $b \in F^{d-1}$ at maximum residual degree $4d$ in $b$ (degree $8$ already for $m=3$), and a dedicated `(H1)`-assisted $m=3$ collapse recovering $a_0(b_0)$ linearly so the three fixed-$x$ equations have degree at most $4$ in $b_0$ (**Theorem 3.2**), plus an end-to-end witness on $E/\mathbb{F}_{43}$ (**Section 6**). All **81** audited declarations compile cleanly across **9** Lean modules (`2032` build jobs, 0 warnings) with zero `sorry`, zero `admit`, and zero custom or reflection axioms.

---

## 1. Global Setup and Parameters

- **Field prime (`secp256k1`):** $p = 2^{256} - 2^{32} - 977$, unconditionally kernel-certified prime (`p_secp_prime`), satisfying $p > 3$, $p \ne 7$, $p \equiv 3 \pmod 4$, $p \equiv 1 \pmod 3$, and $p \equiv 1 \pmod 7$.
- **Elliptic curve:** Short Weierstrass model $E/\mathbb{F}_p : y^2 = x^3 + 7$ ($a_1 = a_2 = a_3 = a_4 = 0$, $a_6 = 7$). Its Weierstrass discriminant is $\Delta(E) = -21168 = -2^4 \cdot 3^3 \cdot 7^2$, yielding global instances `p_secp_fact_prime` and `secpCurve_secp_isElliptic` (`secpCurve_delta`, `secpCurve_isElliptic`, `secpCurve_zmod_isElliptic`, `secpCurve_secp_isElliptic`).
- **Target point:** Affine point $R = (x_R, y_R) \in E(\mathbb{F}_p)$, so $y_R^2 = x_R^3 + 7$ and $-R = (x_R, -y_R) \in E(\mathbb{F}_p)$.
- **Factor-base arity and bounds:** Odd arity $m = 2d - 1 \ge 3$ with $d = (m+1)/2$, concrete instances $(m, d, r) \in \{(3, 2, 86), (5, 3, 52), (7, 4, 37)\}$, bound $X = 2^r$, strictly ordered abscissae $0 < x_0 < x_1 < \cdots < x_{m-1} < 2^r$ (`StrictOrdered r x`), and $x_R \notin (0, 2^r)$ modulo $p$ so $x_R \ne x_i$.

> **Indexing convention:** For $m=2$ (Section 2) we write $x_1, x_2, x_3$; for general $m = 2d-1$ and the concrete systems $L^{(3)}, L^{(5)}, L^{(7)}$ in Lean `Fin m`, indices run from $0$ to $m-1$.

> **Explicit Non-Claims:** This paper establishes an **exact algebraic, decision, and $\#\mathsf{P}$-preserving counting reduction** only. We make **no claim** of sub-exponential or polynomial-time classical tensor network contraction, low treewidth (indeed we prove a $K_{3m+2, 9}$ biclique subgraph), or any cryptographic break of `secp256k1` (see Section 9).

---

## 2. Exact 2-Term Symmetric Semaev Identity (`m = 2`)

For $x_1, x_2, x_3$ in a commutative ring, write the elementary symmetric polynomials:

$$
e_1 = x_1 + x_2 + x_3, \qquad e_2 = x_1 x_2 + x_2 x_3 + x_1 x_3, \qquad e_3 = x_1 x_2 x_3.
$$

### Lemma 2.1 (`S3_eq_symmetric`)
In $\mathbb{Z}[x_1, x_2, x_3]$ (and any commutative ring):

$$
S_3(x_1, x_2, x_3) := (x_1 - x_2)^2 x_3^2 - 2\bigl((x_1 + x_2) x_1 x_2 + 14\bigr) x_3 + (x_1 x_2)^2 - 28(x_1 + x_2) = e_2^2 - 4 e_1 (e_3 + 7).
$$

### Theorem 2.2 (`S3_eq_zero_iff_collinear`)
Over any field $F$ with $2 \ne 0$, let $x_1, x_2, x_3 \in F$ be pairwise distinct and suppose $y_i^2 = x_i^3 + 7$ for $i \in \{1, 2, 3\}$. Then there exist signs $\varepsilon_1, \varepsilon_2, \varepsilon_3 \in \{1, -1\} \subset F$ such that

$$
(x_1, \varepsilon_1 y_1) + (x_2, \varepsilon_2 y_2) + (x_3, \varepsilon_3 y_3) = O \quad \text{in } E(F)
$$

if and only if $e_2^2 - 4 e_1 (e_3 + 7) = 0$ in $F$. $\square$

---

## 3. Exact Quadratic Riemann–Roch Bijection and Fixed-Abscissa Eliminations (`m = 2d - 1 >= 3`)

Fix a field $F$ where $E: y^2 = x^3 + 7$ is elliptic, $d \ge 2$, $m = 2d - 1$, $R = (x_R, y_R) \in E(F)$, and pairwise distinct $x_0, \dots, x_{m-1} \in F \setminus \{x_R\}$. Following Joux and Vitse (ePrint 2010/157, Prop. 5) specialized to $a = 0, b = 7$ with $-R$ adjoined, for $(a, b) \in F^d \times F^{d-1}$ ($m$ auxiliary field parameters) define

$$
P_a(x) := x^d + \sum_{k=0}^{d-1} a_k x^k, \qquad Q_b(x) := \sum_{k=0}^{d-2} b_k x^k, \qquad F_{P,Q}(x) := P(x)^2 - Q(x)^2 (x^3 + 7),
$$

and consider the system (quadratic in $(a, b)$, multilinear of total degree $\le m$ in $x$):

$$
\text{(H1)}\;\; P(x_R) - Q(x_R) y_R = 0 \quad \text{in } F, \qquad
\text{(H2)}\;\; F_{P,Q}(x) = (x - x_R)\prod_{i=0}^{m-1} (x - x_i) \quad \text{in } F[x].
$$

Because $\deg(P_a^2) = 2d = m + 1$ and $\deg(Q_b^2(x^3+7)) \le 2(d-2)+3 = m < m+1$, $F_{P_a, Q_b}$ is monic of exact degree $m+1$, every nontrivial coefficient condition has total degree $\le 2$ in $(a, b)$, and $x$ enters only additively via pure-$x$ elementary symmetric polynomials $e_1, \dots, e_m$.

### Theorem 3.1 (`QRR/Soundness.lean`)
Under the setup above:
1. **Automatic Non-Vanishing (`Q_eval_ne_zero_of_H2`, `Q_eval_xR_ne_zero_of_H1_H2`):** (H2) forces $Q(x_i) \ne 0$ for all $i$; (H1) and (H2) together force $Q(x_R) \ne 0$.
2. **Automatic On-Curve Membership (`onCurve_of_H2`):** Evaluating (H2) at $x_i$ and dividing by $Q(x_i)^2 \ne 0$ yields $y_i^2 = x_i^3 + 7$ for $y_i := -P(x_i)/Q(x_i) \in F$, eliminating quadratic-residuosity checks completely.
3. **Group-Law Soundness (`sum_eq_target_of_H1_H2`):** Setting $g = P(x) + Q(x)y \in F[E]$, comaximal maximal ideals $I(x_R, -y_R)$ and $I(x_i, y_i)$, and ideal norm dimension comparison proves $\langle g \rangle = I(x_R, -y_R)\prod_{i=0}^{m-1} I(x_i, y_i)$ in $F[E]$, hence $\sum_{i=0}^{m-1} (x_i, y_i) = R$ via $\mathrm{Cl}(F[E]) \simeq E(F)$.
4. **Completeness, Uniqueness & Exact Bijection (`exists_unique_monic_of_sum_eq_target`, `qrr_bijection`):** Every tuple $(y_0,\dots,y_{m-1}) \in F^m$ with $(x_i, y_i) \in E(F)$ summing to $R$ corresponds bijectively to a unique monic witness pair $(a, b) \in F^d \times F^{d-1}$ satisfying (H1)–(H2) and $y_i = -P_a(x_i)/Q_b(x_i)$.

### Theorem 3.2 — Fixed-Abscissa Eliminations (`QRR/HalfDim.lean`)
Whenever $(2 : F) \ne 0$, $d \ge 2$, and **the pairwise distinct abscissae $x_0, \dots, x_{m-1} \in F \setminus \{x_R\}$ are fixed**:
1. **Polynomial Approximate Square Root (`approxSqrt`, `approxSqrt_sq_sub_coeff_ge`, `approxSqrt_unique`, `existsUnique_monic_sq_sub_deg_lt`):** Every monic degree-$2d$ polynomial $H \in F[x]$ admits a unique monic degree-$d$ polynomial $P = \operatorname{approxSqrt}_d(H)$ satisfying $\deg(P^2 - H) < d$, computed by a $d$-step downward triangular linear recursion.
2. **General Fixed-$x$ Elimination via $\operatorname{approxSqrt}_d$ (`qrr_half_dim_bijection`):** Setting $H_b(x) := (x - x_R)\prod_{i=0}^{m-1}(x - x_i) + Q_b(x)^2(x^3+7)$ and $P^*(b) := \operatorname{approxSqrt}_d(H_b)$, valid $m$-point decompositions over the fixed tuple $x$ summing to $R$ correspond bijectively to $(d - 1)$-tuples $b \in F^{d-1}$ satisfying $H_1(P^*(b), Q_b) = 0$ and $\forall k < d,\; \operatorname{coeff}_k(P^*(b)^2 - H_b) = 0$ (retaining $m + d - 1$ total unknowns when $x$ is unknown, with residual degree $4d$ in $b$, i.e., degree $8$ already at $d = 2$).
3. **Dedicated `(H1)`-Assisted $m = 3$ Quartic Collapse (`qrr_m3_single_scalar_equiv`):** For $m = 3$ ($d = 2$) and fixed $x_0, x_1, x_2 \in F \setminus \{x_R\}$, valid $3$-point decompositions correspond bijectively to single auxiliary scalars $b_0 \in F$ via closed-form recovery

$$
a_1(b_0) := \frac{b_0^2 - e_1 - x_R}{2}, \qquad a_0(b_0) := y_R b_0 - x_R a_1(b_0) - x_R^2
$$

subject to three degree-$4$ equations in $b_0$: $a_1^2 + 2 a_0 - e_2 - x_R e_1 = 0$, $2 a_1 a_0 + e_3 + x_R e_2 = 0$, and $a_0^2 - 7 b_0^2 - x_R e_3 = 0$ (or a 4-variable system in $(x_0, x_1, x_2, b_0)$ of $b_0$-degree $\le 4$ and total $x$-degree $3$ when $x$ is unknown).

- **Degree Separation & Algebraic–RNS Duality:** General $\operatorname{approxSqrt}_d$ gives leading term $\binom{1/2}{r} b_{d-2}^{2r}$ in $a_{d-r}(b)$ (already $a_1 \sim \frac{1}{2}b_0^2$ and $a_0 \sim -\frac{1}{8}b_0^4$ at $d=2$), so $a_0^2$ raises $\operatorname{coeff}_0(P^*(b)^2 - H_b)$ to degree $4d$ ($8, 12, 16$ for $m=3,5,7$) and per-$x_i$ degree $2d$ (via $e_1^{2d}$). Using `(H1)` for $a_0$ in the $m=3$ construction avoids the $b_0^4$ term and genuinely keeps all three residuals at degree $\le 4$ in $b_0$ (total $x$-degree $3$). By contrast, keeping the uncollapsed $(a, b)$ presentation preserves degree $\le 2$ in $(a, b)$ and multilinear degree $\le 1$ per $x_i$ (total $x$-degree $\le m$ with $(2^r)^m = O(p)$), keeping integer values bounded below $B_{\max} p^2$ for 9-prime 64-bit RNS lifting.

---

## 4. Polynomial Elimination, Sharp Bounds, Kernel Primality, and Exact RNS/CRT Lifting

To eliminate polynomial ring structure into explicit integer equations for $m \in \{3, 5, 7\}$, pack pre-reduced target powers into `TargetPowers`:
$\bigl(x_R,\, y_R,\, x_R^{(2)},\, x_R^{(3)},\, x_R^{(4)},\, (x_R y_R)^{(1)},\, (x_R^2 y_R)^{(1)}\bigr) \in \mathbb{Z}^7$, and interleave $(a, b)$ into $c \in \mathbb{F}_p^m$ via:
- `abOfC_3`: $a = (c_0, c_1),\; b = (c_2)$
- `abOfC_5`: $a = (c_0, c_1, c_3),\; b = (c_2, c_4)$
- `abOfC_7`: $a = (c_0, c_1, c_3, c_5),\; b = (c_2, c_4, c_6)$

### 4.1 Explicit Integer Equations `L3`, `L5`, `L7` (Quadratic in $c$, Multilinear in $x$)

With $e_1, \dots, e_m$ denoting the elementary symmetric polynomials in $(x_0, \dots, x_{m-1})$ (degree $\le 1$ per $x_i$, total degree $\le m$ in $x$, and zero $c$-by-$x$ cross terms):

**Case $m = 3$ (`L3`, 5 equations):**

$$
\begin{aligned}
L^{(3)}_0 &= c_0 + x_R c_1 - y_R c_2 + x_R^{(2)} \\
L^{(3)}_1 &= 2 c_1 - c_2^2 + e_1 + x_R \\
L^{(3)}_2 &= c_1^2 + 2 c_0 - e_2 - x_R e_1 \\
L^{(3)}_3 &= 2 c_1 c_0 + e_3 + x_R e_2 \\
L^{(3)}_4 &= c_0^2 - 7 c_2^2 - x_R e_3
\end{aligned}
$$

**Case $m = 5$ (`L5`, 7 equations):**

$$
\begin{aligned}
L^{(5)}_0 &= c_0 + x_R c_1 - y_R c_2 + x_R^{(2)} c_3 - (x_R y_R)^{(1)} c_4 + x_R^{(3)} \\
L^{(5)}_1 &= 2 c_3 - c_4^2 + e_1 + x_R \\
L^{(5)}_2 &= c_3^2 + 2 c_1 - 2 c_4 c_2 - e_2 - x_R e_1 \\
L^{(5)}_3 &= 2 c_3 c_1 + 2 c_0 - c_2^2 + e_3 + x_R e_2 \\
L^{(5)}_4 &= c_1^2 + 2 c_3 c_0 - 7 c_4^2 - e_4 - x_R e_3 \\
L^{(5)}_5 &= 2 c_1 c_0 - 14 c_4 c_2 + e_5 + x_R e_4 \\
L^{(5)}_6 &= c_0^2 - 7 c_2^2 - x_R e_5
\end{aligned}
$$

**Case $m = 7$ (`L7`, 9 equations):**

$$
\begin{aligned}
L^{(7)}_0 &= c_0 + x_R c_1 - y_R c_2 + x_R^{(2)} c_3 - (x_R y_R)^{(1)} c_4 + x_R^{(3)} c_5 - (x_R^2 y_R)^{(1)} c_6 + x_R^{(4)} \\
L^{(7)}_1 &= 2 c_5 - c_6^2 + e_1 + x_R \\
L^{(7)}_2 &= c_5^2 + 2 c_3 - 2 c_6 c_4 - e_2 - x_R e_1 \\
L^{(7)}_3 &= 2 c_5 c_3 + 2 c_1 - c_4^2 - 2 c_6 c_2 + e_3 + x_R e_2 \\
L^{(7)}_4 &= c_3^2 + 2 c_5 c_1 + 2 c_0 - 2 c_4 c_2 - 7 c_6^2 - e_4 - x_R e_3 \\
L^{(7)}_5 &= 2 c_3 c_1 + 2 c_5 c_0 - c_2^2 - 14 c_6 c_4 + e_5 + x_R e_4 \\
L^{(7)}_6 &= c_1^2 + 2 c_3 c_0 - 7 c_4^2 - 14 c_6 c_2 - e_6 - x_R e_5 \\
L^{(7)}_7 &= 2 c_1 c_0 - 14 c_4 c_2 + e_7 + x_R e_6 \\
L^{(7)}_8 &= c_0^2 - 7 c_2^2 - x_R e_7
\end{aligned}
$$

### Lemma 4.1 (`coeff_equiv_m3`, `coeff_equiv_m5`, `coeff_equiv_m7`)
For $m \in \{3, 5, 7\}$, valid `TargetPowers`, and $x, c \in \mathbb{Z}^m$, $(\forall k,\, p \mid L^{(m)}_k(x,c))$ holds if and only if (H1) and (H2) hold over $\mathbb{Z}/p\mathbb{Z}$ under `(a, b) = abOfC_m (c mod p)`.

### Lemma 4.2 — Sharp Magnitude Bounds (`abs_L3_lt`, `abs_L5_tight_lt`, `abs_L5_lt`, `abs_L7_lt`)
For $p = 2^{256} - 2^{32} - 977$, $0 \le x_i < 2^r$, $0 \le c_i, x_R, y_R < p$, and valid `TargetPowers`:
- **$(m, r) = (3, 86)$:** $(2^{86})^3 < 5p$ and $|L^{(3)}_k| < 12 p^2$ for all $k \in \{0,\dots,4\}$.
- **$(m, r) = (5, 52)$:** $(2^{52})^5 < 17p$, tight per-equation bounds $|L^{(5)}_k| < B_k p^2$ with $(B_0,\dots,B_6) = (3, 1, 3, 4, 8, 14, 24)$, hence uniformly $|L^{(5)}_k| < 24 p^2$.
- **$(m, r) = (7, 37)$:** $(2^{37})^7 < 9p$ and $|L^{(7)}_k| < 23 p^2$ for all $k \in \{0,\dots,8\}$.

### Theorem 4.3 — Exact RNS/CRT Soundness, Completeness & 9-Prime Basis (`QRR/RNSLift.lean`)
1. (`rns_iff_dvd_p`, `rns_quotient_unique`, `rns_iff_existsUnique_shifted`, `rns_shifted_unique`): Let $p, B > 0$ and let $m_0, \dots, m_{t-1}$ be pairwise coprime with $M = \prod_{j=0}^{t-1} m_j > 2 B p^2$. For any integer $L$ with $|L| < B p^2$:

$$
p \mid L \iff \exists!\, q' \in [0, 2Bp) \cap \mathbb{N} \text{ such that } \forall j,\; m_j \mid \bigl(L - (q' - Bp)p\bigr).
$$

2. **Concrete $9$-prime $64$-bit RNS basis (`secpRnsModuli`):** Defining $m_j = 2^{64} - \delta_j$ for $\delta = (59, 83, 95, 179, 189, 257, 279, 323, 353)$, we have $2^{63} < m_j < 2^{64}$, pairwise coprimality (`secpRnsModuli_coprime`), and

$$
M = \prod_{j=0}^8 m_j \ge (2^{63}+1)^9 > 2^{567} > 2^{518} > 48 p^2 \ge 2 B_{\max} p^2 \qquad (B_{\max} \in \{12, 24, 23\}),
$$

(`any_nine_64bit_prod_gt`, `secpRnsModuli_prod_gt_48p2`). Moreover $24p < 2^{261}$ and $46p, 48p < 2^{262}$, so $q'$ always fits in $262$ bits.

### Theorem 4.4 — Unconditional Kernel-Verified Primality (`QRR/SecpPrime.lean`, `QRR/SecpPrimeCerts.lean`)
Using balanced binary trace trees (`ChainTree`) checking $4$-bit modular exponentiation steps (`powCheck4`, `quadCheck4`) at depth $\le 7$, with zero `native_decide` and zero `Lean.ofReduceBool`:
1. **Generalized Pocklington $N-1$ Criterion (`pocklington_of_tree_certs`)** certifies all nine $64$-bit RNS primes `secpRnsModuli` unconditionally (`secpRnsModuli_prime`).
2. **Morrison $N+1$ Criterion (`morrison_of_trees`)** over `QuadExt (ZMod r) 3` with $(u,v) = (2,1)$ and the $56$-decimal-digit recursively certified prime factor $q_1 = 21759506893163426790183529804034058295931507131047955271 \mid (p_{\mathrm{secp}}+1)$ certifies `p_secp_prime`, synthesizing global `p_secp_fact_prime` and `secpCurve_secp_isElliptic` instances.

---

## 5. Bipartite Boolean Tensor Network Construction & Partition Function Equivalence

A **Bipartite Boolean Tensor Network (`BipartiteBTN`)** $\mathcal{N} = (V_{\mathrm{var}}, V_{\mathrm{con}}, E, \mathrm{src}, \mathrm{dst}, \phi_{\mathrm{var}}, \phi_{\mathrm{con}})$ assigns a Boolean indicator predicate to each variable node and constraint node; its partition function $Z(\mathcal{N})$ equals the exact number of globally valid Boolean edge assignments $\sigma : E \to \{0,1\}$ (`Z_eq_card_valid`). Following Holant and $\#\mathsf{CSP}$ formulations, $\Delta(\mathcal{N})^{10} \le |E|^9$ quantifies a bounded degree-to-edge interface ratio across both topologies.

For $(m, r, B) \in \{(3, 86, 12), (5, 52, 24), (7, 37, 23)\}$:
1. **Primary RNS-Fused Domain-Encoder BTN (`mkQRRBTN` -> `qrrBTN_3/5/7`):**
   - $|V_{\mathrm{var}}| = 3m + 2$ variable nodes: $x_i$ ($m$), $c_i$ ($m$), $q'_k$ ($m+2$).
   - $|V_{\mathrm{con}}| = 10$ constraint nodes: $1$ strict-ordering node ($0 < x_0 < \cdots < x_{m-1} < 2^r$) and $9$ fused RNS check nodes ($m_j \mid L^{(m)}_k(x, c) - (q'_k - B p)p$ for all $k$).
   - Edges: $E(m, r) = m r + 9\bigl(m\min(r, 64) + 64m + 64(m+2)\bigr)$, with $\deg(u_x(i)) = r + 9\min(r, 64)$, $\deg(u_c(i)) = \deg(u_q(k)) = 576$, $\deg(v_{\mathrm{ord}}) = mr$, and $\deg(v_{\mathrm{rns}}(j)) = m\min(r, 64) + 64m + 64(m+2)$.
2. **Secondary Bit-Exposed Range-Check BTN (`mkQRRBitExposedBTN`):** Adds $256m + 262(m+2)$ explicit bit-wires enforcing $c_i < p$ and $q'_k < 2Bp$ directly at $2m+2$ dedicated range-check constraint nodes (`degVar c_i = 832`, `degVar q'_k = 838`).

| $(m, d, r)$ | $B_{\max}$ | Fused $E$ | Fused $\Delta$ | $\Delta^{10} \le E^9$ | Bit-Exposed $E_{\mathrm{bit}}$ | Bit-Exposed $\Delta_{\mathrm{bit}}$ | $\Delta_{\mathrm{bit}}^{10} \le E_{\mathrm{bit}}^9$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(3, 2, 86)$ | $12$ | `6594` | `704` | Verified | `8672` | `838` | Verified |
| $(5, 3, 52)$ | $24$ | `9512` | `1028` | Verified | `12626` | `1028` | Verified |
| $(7, 4, 37)$ | $23$ | `11806` | `1283` | Verified | `15956` | `1283` | Verified |

### Proposition 5.1 — $K_{3m+2, 9}$ Biclique & Local Variable Support (`QRR/BTN.lean`)
In `mkQRRBTN`:
1. (`mkQRRBTN_card_var`, `mkQRRBTN_complete_rns_biclique`): $|V_{\mathrm{var}}| = 3m + 2$, and every variable node shares $\ge \min(r, 64)$ parallel wires with every RNS check node $v_{\mathrm{rns}}(j)$ ($j \in \text{Fin } 9$).
2. (`mkQRRBTN_var_support_x`, `mkQRRBTN_var_support_c`, `mkQRRBTN_var_support_q`): For $B \le 24$, the exact valid local assignment counts are $2^r$ at $u_x(i)$, $p_{\mathrm{secp}}$ at $u_c(i)$, and $2 B p_{\mathrm{secp}}$ at $u_q(k)$.

### Corollary 5.2 — Unconditional Equivalence (`qrrBTN_m_Z_*`, `qrrBitExposed_m_Z_*`)
Unconditionally on `secp256k1` (zero primality hypotheses required), given valid `TargetPowers` with $0 \le x_R, y_R < p$, $R = (x_R, y_R) \in E(\mathbb{F}_p)$, and $x_R \notin (0, 2^r)$:

$$
Z(\mathrm{mkQRRBitExposedBTN}) = Z(\mathrm{qrrBTN}_m) = \Bigl|\Bigl\{(x, y) \in \mathbb{N}^m \times \mathbb{F}_p^m : 0 < x_0 < \cdots < x_{m-1} < 2^r,\; (x_i, y_i) \in E(\mathbb{F}_p),\; \sum_{i=0}^{m-1} (x_i, y_i) = R\Bigr\}\Bigr|,
$$

and $Z(\mathrm{qrrBTN}_m) > 0 \iff$ such a strict ordered $r$-bit factor-base decomposition of $R$ exists.

---

## 6. Concrete Non-Vacuous End-to-End Instantiation over $E/\mathbb{F}_{43}$ (`QRR/ConcreteExample.lean`)

Over $E/\mathbb{F}_{43} : y^2 = x^3 + 7$ (`43 ≡ 3 mod 4, 43 ≡ 1 mod 3, 43 ≡ 1 mod 7`):
- **Points:** $x = (2, 7, 12)$ (`StrictOrdered 4`), $y = (12, 7, 12)$, $R = (32, 40) \in E(\mathbb{F}_{43})$.
- **Witness polynomial pair:** $c = (41, 29, 38)$, i.e., $P(x) = x^2 + 29x + 41$ and $Q(x) = 38$.
- **Exact `L3` evaluation (`example43_L3_values`, `example43_L3_dvd`):** $(-12, -31, 3, 150, -321) \cdot 43$, divisible by $43$ at all five indices $k \in \text{Fin } 5$.
- **Curve group addition (`example43_H1_H2`, `example43_sum_eq_R`):** $(2, 12) + (7, 7) + (12, 12) = (32, 40)$ in $E(\mathbb{F}_{43})$.
- **Half-dimension check (`example43_half_dim_matches`):** For fixed abscissae $x = (2, 7, 12)$, the single auxiliary scalar $b_0 = 38$ recovers $a_1(38) = 29$, $a_0(38) = 41$, and `collapsedP` equals $X^2 + 29 X + 41$ over $\mathbb{F}_{43}$.

---

## 7. Lean 4.34.1 Verification Summary

| File | Verified Headline Symbols |
| :--- | :--- |
| [Semaev2Term.lean](file:///c:/Users/User/Downloads/FFT/QRR/Semaev2Term.lean) | `secpCurve`, `secpCurve_delta`, `secpCurve_isElliptic`, `secpCurve_zmod_isElliptic`, `S3_eq_symmetric`, `S3_eq_zero_iff_collinear` |
| [Soundness.lean](file:///c:/Users/User/Downloads/FFT/QRR/Soundness.lean) | `Q_eval_ne_zero_of_H2`, `Q_eval_xR_ne_zero_of_H1_H2`, `onCurve_of_H2`, `sum_eq_target_of_H1_H2`, `exists_unique_monic_of_sum_eq_target`, `qrr_bijection` |
| [PolyElim.lean](file:///c:/Users/User/Downloads/FFT/QRR/PolyElim.lean) | `TargetPowers`, `abOfC_3`, `abOfC_5`, `abOfC_7`, `L3`, `L5`, `L7`, `coeff_equiv_m3`, `coeff_equiv_m5`, `coeff_equiv_m7` |
| [RNSLift.lean](file:///c:/Users/User/Downloads/FFT/QRR/RNSLift.lean) | `p_secp_mod_4`, `p_secp_mod_3`, `p_secp_mod_7`, `abs_L3_lt`, `abs_L5_tight_lt`, `abs_L5_lt`, `abs_L7_lt`, `rns_iff_dvd_p`, `rns_quotient_unique`, `rns_iff_existsUnique_shifted`, `rns_shifted_unique`, `any_nine_64bit_prod_gt`, `secpRnsModuli_range`, `secpRnsModuli_coprime`, `secpRnsModuli_prod_gt_48p2` |
| [SecpPrime.lean](file:///c:/Users/User/Downloads/FFT/QRR/SecpPrime.lean) | `ChainTree`, `ChainTree.sound`, `PockCert`, `pocklington_of_tree_certs`, `QuadExt`, `morrison_of_trees` |
| [SecpPrimeCerts.lean](file:///c:/Users/User/Downloads/FFT/QRR/SecpPrimeCerts.lean) | `p_secp_prime`, `p_secp_fact_prime`, `secpCurve_secp_isElliptic`, `secpRnsModuli_prime` |
| [HalfDim.lean](file:///c:/Users/User/Downloads/FFT/QRR/HalfDim.lean) | `approxSqrt`, `approxSqrt_sq_sub_coeff_ge`, `approxSqrt_unique`, `existsUnique_monic_sq_sub_deg_lt`, `collapsedTarget`, `collapsedP`, `qrr_half_dim_bijection`, `m3_a1`, `m3_a0`, `qrr_m3_single_scalar_equiv` |
| [BTN.lean](file:///c:/Users/User/Downloads/FFT/QRR/BTN.lean) | `BipartiteBTN.Z_eq_card_valid`, `qrrBTN_3/5/7_edgeCount/maxDegree/degree_interface`, `qrrBitExposed_3/5/7_metrics/maxDegree/degree_interface`, `mkQRRBTN_card_var`, `mkQRRBTN_complete_rns_biclique`, `mkQRRBTN_var_support_x/c/q`, `mkQRRBitExposedBTN_Z_eq_mkQRRBTN_Z`, `qrrBitExposed_3/5/7_Z_eq_qrrBTN_Z`, `qrrBTN_3/5/7_Z_eq_card_relations`, `qrrBTN_3/5/7_Z_pos_iff_exists_decomposition`, `qrrBitExposed_3/5/7_Z_eq_card_relations` |
| [ConcreteExample.lean](file:///c:/Users/User/Downloads/FFT/QRR/ConcreteExample.lean) | `example43_prime`, `example43_strictOrdered`, `example43_onCurve`, `example43_target_onCurve`, `example43_L3_values`, `example43_L3_dvd`, `example43_H1_H2`, `example43_sum_eq_R`, `example43_half_dim_matches` |

- **Build:** `lake build QRR` (importing [QRR.lean](file:///c:/Users/User/Downloads/FFT/QRR.lean)) exited `0` (`2032` jobs, `0` errors, `0` warnings).
- **Axiom audit:** `lake env lean` on [audit_qrr_axioms.lean](file:///c:/Users/User/Downloads/FFT/scripts/audit_qrr_axioms.lean) exited `0` across all `81` audited declarations, reporting strictly subsets of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
- **Source hygiene:** Zero `sorry`, zero `admit` tactic calls, zero `native_decide` proof calls, and zero `axiom` declarations across `QRR.lean` and `QRR/*.lean`.

---

## 8. Related Work

Summation-polynomial index calculus for ECDLP was introduced by Semaev (2004) and extended by Gaudry (2009), Diem (2011), Joux–Vitse (2013; ePrint 2010/157), and Galbraith–Gebregiyorgis (2014). In particular, Proposition 5 of Joux and Vitse (ePrint 2010/157) already forms $g(x,y) = P(x) + Q(x)y$, takes the norm $P(x)^2 - (x^3 + ax + b)Q(x)^2$, and matches its coefficients with elementary symmetric polynomials in the point abscissae before solving via $F_4$ Gröbner bases over extension fields; specializing $(a,b) = (0,7)$ and adjoining $-R$ produces our (H2), with (H1) fixing the target sign. Our Lean 4 contribution builds end-to-end on that parameterization: proving automatic non-vanishing and rational sign recovery $y_i = -P(x_i)/Q(x_i)$ via Mathlib's coordinate-ring class group, bounding integer residuals below $B_{\max} p^2$, certifying unique unsigned shifted quotients across a kernel-checked $9$-prime $64$-bit RNS basis alongside Morrison $N+1$ primality for `p_secp`, separating the general degree-$4d$ `approxSqrt_d` collapse from the `(H1)`-assisted quartic $m=3$ collapse for fixed abscissae, and compiling into exact-counting `BipartiteBTN` partition functions satisfying $\Delta^{10} \le |E|^9$ and $K_{3m+2, 9}$ biclique connectivity in the style of Holant and `#CSP` frameworks (Cai–Lu–Xia, 2011).

---

## 9. Scope, Limitations, and Non-Claims

1. **Exact algebraic / decision / counting reduction only:** Corollary 5.2 establishes an exact bijection between strictly ordered $r$-bit factor-base decompositions $\mathcal{R}_{m,r}(R)$ and valid BTN edge assignments counted by $Z(\mathrm{qrrBTN}_m) = Z(\mathrm{mkQRRBitExposedBTN})$.
2. **No classical BTN contraction speedup or bounded treewidth claimed:** Satisfying $\Delta^{10} \le |E|^9$ proves a bounded local degree-to-edge interface ratio, not low treewidth. By Proposition 5.1 (`mkQRRBTN_complete_rns_biclique`), every RNS check node $v_{\mathrm{rns}}(j)$ shares $\ge \min(r, 64)$ wires with all $3m+2$ variable nodes (forming a $K_{3m+2, 9}$ biclique with constraint degrees $704$, $1028$, or $1283$), so generic classical tensor contraction scales exponentially without further structural decomposition not established here.
3. **No cryptographic break of `secp256k1`:** This work neither lowers generic $O(\sqrt{n})$ ECDLP complexity nor improves asymptotic Gröbner-basis index calculus bounds.
4. **Existence of $r$-bit relations is external:** The parameters $r \in \{86, 52, 37\}$ follow index-calculus density heuristics ($\binom{2^r}{m} \approx p$). Whether a specific target $R$ admits a non-empty $\mathcal{R}_{m,r}(R)$ is not claimed unconditionally; Corollary 5.2 proves that $Z(\mathrm{qrrBTN}_m)$ and $Z(\mathrm{mkQRRBitExposedBTN})$ equal $|\mathcal{R}_{m,r}(R)|$ identically on the entire factor-base domain.
