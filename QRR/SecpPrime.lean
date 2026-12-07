import QRR.RNSLift
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Unconditional Kernel-Verified Primality Theory (`ChainTree` + Pocklington + Morrison)

This module provides a zero-`native_decide`, zero-custom-axiom framework for certifying large
primes directly inside Lean 4's kernel:

1. `ChainTree α`: Balanced binary trace tree checking 4-bit literal-checkpoint transitions
   (`powCheck4` / `quadCheck4`), keeping kernel recursion depth logarithmic (`≤ 7`) even for
   256-bit arithmetic (`≤ 16` modular multiplications per leaf).
2. `pocklington_of_tree_certs`: Generalized Pocklington primality criterion over a list of
   prime factor certificates `(q, res, s, t, tDiv)` for `N - 1`, using Bézout witnesses
   `s * (res - 1) = 1 + t * N`.
3. `morrison_of_trees`: Morrison `N + 1` primality criterion over `QuadExt (ZMod r) D`
   (`r = N.minFac`) proved via Freshman's dream (`add_pow_char`) and Fermat's little theorem
   (`ZMod.pow_card_sub_one_eq_one`).
-/

namespace QRR

section ChainTreeDef

/-- Balanced binary trace tree verifying a deterministic state-transition chain starting from
`start` and ending at `finish`, with literal intermediate checkpoints. -/
inductive ChainTree (α : Type) where
  | single (s₁ s₂ : α) : ChainTree α
  | node (s₁ mid s₂ : α) (left right : ChainTree α) : ChainTree α

def ChainTree.start {α : Type} : ChainTree α → α
  | .single s₁ _ => s₁
  | .node s₁ _ _ _ _ => s₁

def ChainTree.finish {α : Type} : ChainTree α → α
  | .single _ s₂ => s₂
  | .node _ _ s₂ _ _ => s₂

def ChainTree.check {α : Type} [BEq α] (step : α → α → Bool) : ChainTree α → Bool
  | .single s₁ s₂ => step s₁ s₂
  | .node s₁ mid s₂ left right =>
    (s₁ == left.start) && (left.finish == mid) &&
    (mid == right.start) && (right.finish == s₂) &&
    left.check step && right.check step

lemma ChainTree.sound {α : Type} [BEq α] [LawfulBEq α]
    {step : α → α → Bool} {rel : α → α → Prop}
    (hstep : ∀ x y, step x y = true → rel x y)
    (htrans : ∀ {x y z}, rel x y → rel y z → rel x z)
    (t : ChainTree α) (hchk : t.check step = true) :
    rel t.start t.finish := by
  induction t with
  | single s₁ s₂ => exact hstep s₁ s₂ hchk
  | node s₁ mid s₂ left right ihl ihr =>
    simp only [ChainTree.check, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hl⟩, hr⟩
    have hleft : rel s₁ mid := by simpa [h1, h2] using ihl hl
    have hright : rel mid s₂ := by simpa [h3, h4] using ihr hr
    exact htrans hleft hright

end ChainTreeDef

section KernelArithmetic

private lemma zmod_cast_mod_of_dvd {r N m : ℕ} (hdvd : r ∣ N) :
    ((m % N : ℕ) : ZMod r) = (m : ZMod r) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hmod : (m % (r * k) : ℕ) ≡ m [MOD r] := by
    have hdiv := Nat.div_add_mod m (r * k)
    rw [Nat.ModEq]
    calc
      (m % (r * k)) % r = (r * (k * (m / (r * k))) + m % (r * k)) % r := by
        rw [Nat.mul_add_mod_self_left]
      _ = m % r := by rw [← mul_assoc, hdiv]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

private lemma not_dvd_of_bezout {r A N s t : ℕ} (hr : 2 ≤ r) (hdvdN : r ∣ N)
    (hbez : s * A = 1 + t * N) : ¬ (r ∣ A) := by
  intro hA
  have hsA : r ∣ s * A := hA.mul_left s
  have htN : r ∣ t * N := hdvdN.mul_left t
  rw [hbez, add_comm] at hsA
  have hr1 : r ∣ 1 := (Nat.dvd_add_right htN).mp hsA
  have hle := Nat.le_of_dvd (by decide) hr1
  omega

/-- State `(acc, b, e)` for modular exponentiation mod `N`. -/
abbrev PowState := ℕ × ℕ × ℕ

/-- One binary square-and-multiply step modulo `N`. -/
def powStep1 (N : ℕ) (s : PowState) : PowState :=
  if s.2.2 = 0 then (s.1 % N, s.2.1 % N, 0)
  else
    (if s.2.2 % 2 = 1 then (s.1 * s.2.1) % N else s.1 % N,
      (s.2.1 * s.2.1) % N,
      s.2.2 / 2)

/-- Four consecutive `powStep1` transitions (4 exponent bits). -/
def powRun4 (N : ℕ) (s : PowState) : PowState :=
  powStep1 N (powStep1 N (powStep1 N (powStep1 N s)))

/-- Leaf transition checker for `ChainTree PowState`. -/
def powCheck4 (N : ℕ) (s₁ s₂ : PowState) : Bool :=
  powRun4 N s₁ == s₂

private def PowRel (r : ℕ) (s₁ s₂ : PowState) : Prop :=
  (s₁.1 : ZMod r) * (s₁.2.1 : ZMod r) ^ s₁.2.2 =
  (s₂.1 : ZMod r) * (s₂.2.1 : ZMod r) ^ s₂.2.2

private lemma powStep1_rel {r N : ℕ} (hdvd : r ∣ N) (s : PowState) :
    PowRel r s (powStep1 N s) := by
  rcases s with ⟨acc, b, e⟩
  unfold powStep1 PowRel
  by_cases he0 : e = 0
  · subst he0
    simp [zmod_cast_mod_of_dvd hdvd]
  · simp only [he0, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
    · rw [ite_eq_right (fun _ => by omega)]
      simp only [zmod_cast_mod_of_dvd hdvd, Nat.cast_mul]
      have hdecomp : 2 * (e / 2) = e := by omega
      calc
        (acc : ZMod r) * (b : ZMod r) ^ e
            = (acc : ZMod r) * (b : ZMod r) ^ (2 * (e / 2)) := by rw [hdecomp]
        _ = (acc : ZMod r) * ((b : ZMod r) * (b : ZMod r)) ^ (e / 2) := by rw [pow_mul, sq]
    · simp only [h1, ↓reduceIte, zmod_cast_mod_of_dvd hdvd, Nat.cast_mul]
      have hdecomp : 2 * (e / 2) + 1 = e := by omega
      calc
        (acc : ZMod r) * (b : ZMod r) ^ e
            = (acc : ZMod r) * (b : ZMod r) ^ (2 * (e / 2) + 1) := by rw [hdecomp]
        _ = ((acc : ZMod r) * (b : ZMod r)) *
              ((b : ZMod r) * (b : ZMod r)) ^ (e / 2) := by
              rw [pow_add, pow_one, pow_mul, sq]; ring

private lemma powCheck4_rel {r N : ℕ} (hdvd : r ∣ N) {s₁ s₂ : PowState}
    (h : powCheck4 N s₁ s₂ = true) : PowRel r s₁ s₂ := by
  simp only [powCheck4, beq_iff_eq] at h
  rw [← h]
  unfold powRun4
  let a := powStep1 N s₁
  let b := powStep1 N a
  let c := powStep1 N b
  have h1 : PowRel r s₁ a := powStep1_rel hdvd s₁
  have h2 : PowRel r a b := powStep1_rel hdvd a
  have h3 : PowRel r b c := powStep1_rel hdvd b
  have h4 : PowRel r c (powStep1 N c) := powStep1_rel hdvd c
  exact ((h1.trans h2).trans h3).trans h4

lemma zmod_pow_eq_of_chainTree {r N a e res bEnd : ℕ} (hdvd : r ∣ N)
    (t : ChainTree PowState)
    (hstart : t.start = (1, a % N, e))
    (hfinish : t.finish = (res, bEnd, 0))
    (hchk : t.check (powCheck4 N) = true) :
    (a : ZMod r) ^ e = (res : ZMod r) := by
  have hrel : PowRel r t.start t.finish :=
    ChainTree.sound (rel := PowRel r) (fun _ _ h => powCheck4_rel hdvd h)
      (fun h1 h2 => h1.trans h2) t hchk
  rw [hstart, hfinish] at hrel
  simpa [PowRel, zmod_cast_mod_of_dvd hdvd] using hrel

lemma zmod_pow_ne_one_of_chainTree_bezout {r N a e res bEnd s t : ℕ}
    (hr : 2 ≤ r) (hdvd : r ∣ N) (tr : ChainTree PowState)
    (hstart : tr.start = (1, a % N, e))
    (hfinish : tr.finish = (res, bEnd, 0))
    (hchk : tr.check (powCheck4 N) = true)
    (hpos : 1 ≤ res)
    (hbez : s * (res - 1) = 1 + t * N) :
    (a : ZMod r) ^ e ≠ 1 := by
  have hcast : (a : ZMod r) ^ e = (res : ZMod r) :=
    zmod_pow_eq_of_chainTree hdvd tr hstart hfinish hchk
  intro h1
  rw [hcast] at h1
  have hsub : ((res - 1 : ℕ) : ZMod r) = 0 := by
    have : ((res : ZMod r) - 1) = 0 := sub_eq_zero.mpr h1
    rwa [← Nat.cast_one, ← Nat.cast_sub hpos] at this
  have hdvd_res : r ∣ res - 1 := (ZMod.natCast_eq_zero_iff (res - 1) r).mp hsub
  exact not_dvd_of_bezout hr hdvd hbez hdvd_res

end KernelArithmetic

section Pocklington

private lemma coprime_list_prod_dvd {r : ℕ} {qs : List ℕ}
    (hprime : ∀ q ∈ qs, q.Prime) (hnodup : qs.Nodup) (hdvd : ∀ q ∈ qs, q ∣ r) :
    qs.prod ∣ r := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hprime hnodup hdvd ⊢
    have htail : qs.prod ∣ r := ih hprime.2 hnodup.2 hdvd.2
    have hcop : Nat.Coprime q qs.prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q' hq'
      have hne : q ≠ q' := fun heq => hnodup.1 (heq ▸ hq')
      exact (Nat.coprime_primes hprime.1 (hprime.2 q' hq')).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd.1 htail

private lemma prime_dvd_orderOf_of_pow_div {G : Type*} [Group G] {g : G} {M q : ℕ}
    (hq : q.Prime) (hqM : q ∣ M) (hfull : g ^ M = 1) (hdiv : g ^ (M / q) ≠ 1) :
    q ∣ orderOf g := by
  have hk_dvd : orderOf g ∣ M := orderOf_dvd_iff_pow_eq_one.mpr hfull
  have hk_ndvd : ¬ (orderOf g ∣ M / q) := fun h => hdiv (orderOf_dvd_iff_pow_eq_one.mp h)
  rcases hk_dvd with ⟨m, hm⟩
  have hqm : q ∣ orderOf g * m := hm ▸ hqM
  by_contra hnq
  rcases hq.dvd_mul.mp hqm with hq1 | ⟨t, ht⟩
  · exact hnq hq1
  · apply hk_ndvd
    have hdiv_eq : M / q = orderOf g * t := by
      rw [hm, ht, mul_left_comm, Nat.mul_div_cancel_left _ hq.pos]
    exact ⟨t, hdiv_eq⟩

/-- Certificate entry `(q, res, bEnd, s, t, trace)` proving `gcd(a^((N-1)/q) - 1, N) = 1`. -/
structure PockCert where
  q : ℕ
  res : ℕ
  bEnd : ℕ
  s : ℕ
  t : ℕ
  trace : ChainTree PowState

/-- **Generalized Pocklington Primality Criterion** via balanced 4-bit `ChainTree` traces
and Bézout witnesses. -/
theorem pocklington_of_tree_certs (N a bEndFull : ℕ)
    (tFull : ChainTree PowState) (certs : List PockCert)
    (hN2 : 2 ≤ N)
    (hFull_s : tFull.start = (1, a % N, N - 1))
    (hFull_f : tFull.finish = (1, bEndFull, 0))
    (hFull_c : tFull.check (powCheck4 N) = true)
    (hqs_prime : ∀ c ∈ certs, c.q.Prime)
    (hqs_nodup : (certs.map PockCert.q).Nodup)
    (hqs_dvd : ∀ c ∈ certs, c.q ∣ N - 1)
    (hc_s : ∀ c ∈ certs, c.trace.start = (1, a % N, (N - 1) / c.q))
    (hc_f : ∀ c ∈ certs, c.trace.finish = (c.res, c.bEnd, 0))
    (hc_c : ∀ c ∈ certs, c.trace.check (powCheck4 N) = true)
    (hpos : ∀ c ∈ certs, 1 ≤ c.res)
    (hbez : ∀ c ∈ certs, c.s * (c.res - 1) = 1 + c.t * N)
    (hsq : N < (certs.map PockCert.q).prod ^ 2) :
    N.Prime := by
  by_contra hnot
  set r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_fact : Fact r.Prime := ⟨hr⟩
  have hr_dvd : r ∣ N := Nat.minFac_dvd N
  have hr_sq : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have ha_full : (a : ZMod r) ^ (N - 1) = 1 := by
    simpa using zmod_pow_eq_of_chainTree hr_dvd tFull hFull_s hFull_f hFull_c
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro ha0
    have hpos_e : 0 < N - 1 := by omega
    rw [ha0, zero_pow (Nat.ne_of_gt hpos_e)] at ha_full
    exact zero_ne_one ha_full
  let a' : (ZMod r)ˣ := Units.mk0 (a : ZMod r) ha_ne0
  have ha'_full : a' ^ (N - 1) = 1 := by ext; simp [a', ha_full]
  have hord_dvd_r : orderOf a' ∣ r - 1 := ZMod.orderOf_units_dvd_card_sub_one a'
  have hq_dvd_r1 : ∀ q ∈ certs.map PockCert.q, q ∣ r - 1 := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨c, hc, rfl⟩
    have ha_div_ne1 : (a : ZMod r) ^ ((N - 1) / c.q) ≠ 1 :=
      zmod_pow_ne_one_of_chainTree_bezout hr.two_le hr_dvd c.trace
        (hc_s c hc) (hc_f c hc) (hc_c c hc) (hpos c hc) (hbez c hc)
    have ha'_div_ne1 : a' ^ ((N - 1) / c.q) ≠ 1 := by
      intro h1
      apply ha_div_ne1
      have := congrArg Units.val h1
      simpa [a'] using this
    have hq_ord : c.q ∣ orderOf a' :=
      prime_dvd_orderOf_of_pow_div (hqs_prime c hc) (hqs_dvd c hc) ha'_full ha'_div_ne1
    exact hq_ord.trans hord_dvd_r
  have hqs_prime' : ∀ q ∈ certs.map PockCert.q, q.Prime := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨c, hc, rfl⟩
    exact hqs_prime c hc
  have hprod_dvd : (certs.map PockCert.q).prod ∣ r - 1 :=
    coprime_list_prod_dvd hqs_prime' hqs_nodup hq_dvd_r1
  have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
  have hprod_le : (certs.map PockCert.q).prod ≤ r - 1 := Nat.le_of_dvd hr1_pos hprod_dvd
  have hprod_lt : (certs.map PockCert.q).prod < r := by omega
  have hprod_sq_lt : (certs.map PockCert.q).prod ^ 2 < r ^ 2 :=
    Nat.pow_lt_pow_left hprod_lt (by decide)
  omega

end Pocklington

section Morrison

/-- Quadratic extension ring `R[√D]`. -/
@[ext]
structure QuadExt (R : Type*) (D : R) where
  re : R
  im : R

namespace QuadExt

section RingInst
variable {R : Type*} [CommRing R] {D : R}

instance : Zero (QuadExt R D) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt R D) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt R D) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadExt R D) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadExt R D) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadExt R D) :=
  ⟨fun x y => ⟨x.re * y.re + D * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : NatCast (QuadExt R D) := ⟨fun n => ⟨(n : R), 0⟩⟩
instance : IntCast (QuadExt R D) := ⟨fun z => ⟨(z : R), 0⟩⟩

@[simp] lemma zero_re : (0 : QuadExt R D).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadExt R D).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadExt R D).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadExt R D).im = 0 := rfl
@[simp] lemma add_re (x y : QuadExt R D) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadExt R D) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QuadExt R D) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadExt R D) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QuadExt R D) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadExt R D) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QuadExt R D) :
    (x * y).re = x.re * y.re + D * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QuadExt R D) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma natCast_re (n : ℕ) : ((n : QuadExt R D)).re = (n : R) := rfl
@[simp] lemma natCast_im (n : ℕ) : ((n : QuadExt R D)).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : ((z : QuadExt R D)).re = (z : R) := rfl
@[simp] lemma intCast_im (z : ℤ) : ((z : QuadExt R D)).im = 0 := rfl

instance : CommRing (QuadExt R D) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance instCharP (p : ℕ) [CharP R p] : CharP (QuadExt R D) p where
  cast_eq_zero_iff n := by
    rw [QuadExt.ext_iff, natCast_re, natCast_im, zero_re, zero_im, CharP.cast_eq_zero_iff R p]
    simp

lemma scalar_mul (c x y : R) :
    (⟨c, 0⟩ : QuadExt R D) * ⟨x, y⟩ = ⟨c * x, c * y⟩ := by
  ext <;> simp

lemma scalar_pow (c : R) (k : ℕ) :
    (⟨c, 0⟩ : QuadExt R D) ^ k = ⟨c ^ k, 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [pow_succ]

lemma eps_sq : (⟨0, 1⟩ : QuadExt R D) ^ 2 = ⟨D, 0⟩ := by
  rw [sq]; ext <;> simp

lemma eps_odd_pow (k : ℕ) :
    (⟨0, 1⟩ : QuadExt R D) ^ (2 * k + 1) = ⟨0, D ^ k⟩ := by
  rw [pow_add, pow_one, pow_mul, eps_sq, scalar_pow, scalar_mul, mul_zero, mul_one]

end RingInst

/-- Canonical cast of `(x, y)` into `QuadExt (ZMod r) (D : ZMod r)`. -/
def toZMod (r D x y : ℕ) : QuadExt (ZMod r) (D : ZMod r) :=
  ⟨(x : ZMod r), (y : ZMod r)⟩

/-- State `(rx, ry, bx, by_, e)` for `QuadExt` modular exponentiation. -/
abbrev QuadState := ℕ × ℕ × ℕ × ℕ × ℕ

/-- One modular multiplication step in `ℤ[√D] / (N)`. -/
def quadStepMul (D N ax ay bx by_ : ℕ) : ℕ × ℕ :=
  ((ax * bx + D * ((ay * by_) % N)) % N, (ax * by_ + ay * bx) % N)

/-- One binary square-and-multiply step in `ℤ[√D] / (N)`. -/
def quadStep1 (D N : ℕ) (s : QuadState) : QuadState :=
  let (rx, ry, bx, by_, e) := s
  if e = 0 then (rx % N, ry % N, bx % N, by_ % N, 0)
  else
    let r' := if e % 2 = 1 then quadStepMul D N rx ry bx by_ else (rx % N, ry % N)
    let b' := quadStepMul D N bx by_ bx by_
    (r'.1, r'.2, b'.1, b'.2, e / 2)

/-- Four consecutive `quadStep1` transitions (4 exponent bits). -/
def quadRun4 (D N : ℕ) (s : QuadState) : QuadState :=
  quadStep1 D N (quadStep1 D N (quadStep1 D N (quadStep1 D N s)))

/-- Leaf transition checker for `ChainTree QuadState`. -/
def quadCheck4 (D N : ℕ) (s₁ s₂ : QuadState) : Bool :=
  quadRun4 D N s₁ == s₂

private def QuadRel (r D : ℕ) (s₁ s₂ : QuadState) : Prop :=
  toZMod r D s₁.1 s₁.2.1 * (toZMod r D s₁.2.2.1 s₁.2.2.2.1) ^ s₁.2.2.2.2 =
  toZMod r D s₂.1 s₂.2.1 * (toZMod r D s₂.2.2.1 s₂.2.2.2.1) ^ s₂.2.2.2.2

private lemma toZMod_quadStepMul {r N : ℕ} (hdvd : r ∣ N) (D ax ay bx by_ : ℕ) :
    let p := quadStepMul D N ax ay bx by_
    toZMod r D p.1 p.2 = toZMod r D ax ay * toZMod r D bx by_ := by
  dsimp only [quadStepMul, toZMod]
  ext <;> simp only [mul_re, mul_im, zmod_cast_mod_of_dvd hdvd, Nat.cast_add, Nat.cast_mul, mul_assoc]

private lemma quadStep1_rel {r N : ℕ} (hdvd : r ∣ N) (D : ℕ) (s : QuadState) :
    QuadRel r D s (quadStep1 D N s) := by
  rcases s with ⟨rx, ry, bx, by_, e⟩
  unfold quadStep1 QuadRel
  by_cases he0 : e = 0
  · subst he0
    simp only [↓reduceIte, pow_zero, mul_one]
    ext <;> simp [toZMod, zmod_cast_mod_of_dvd hdvd]
  · simp only [he0, ↓reduceIte]
    have hsq_cast :
        let b' := quadStepMul D N bx by_ bx by_
        toZMod r D b'.1 b'.2 = toZMod r D bx by_ * toZMod r D bx by_ :=
      toZMod_quadStepMul hdvd D bx by_ bx by_
    rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
    · rw [ite_eq_right (fun _ => by omega)]
      have hr_cast : toZMod r D (rx % N) (ry % N) = toZMod r D rx ry := by
        ext <;> simp [toZMod, zmod_cast_mod_of_dvd hdvd]
      rw [hr_cast, hsq_cast]
      have hdecomp : 2 * (e / 2) = e := by omega
      conv_lhs => rw [← hdecomp, pow_mul, sq]
    · simp only [h1, ↓reduceIte]
      have hr_cast := toZMod_quadStepMul hdvd D rx ry bx by_
      dsimp only at hr_cast hsq_cast
      rw [hr_cast, hsq_cast]
      have hdecomp : 2 * (e / 2) + 1 = e := by omega
      conv_lhs => rw [← hdecomp, pow_add, pow_one, pow_mul, sq]
      ring

private lemma quadCheck4_rel {r N : ℕ} (hdvd : r ∣ N) (D : ℕ) {s₁ s₂ : QuadState}
    (h : quadCheck4 D N s₁ s₂ = true) : QuadRel r D s₁ s₂ := by
  simp only [quadCheck4, beq_iff_eq] at h
  rw [← h]
  unfold quadRun4
  let a := quadStep1 D N s₁
  let b := quadStep1 D N a
  let c := quadStep1 D N b
  have h1 : QuadRel r D s₁ a := quadStep1_rel hdvd D s₁
  have h2 : QuadRel r D a b := quadStep1_rel hdvd D a
  have h3 : QuadRel r D b c := quadStep1_rel hdvd D b
  have h4 : QuadRel r D c (quadStep1 D N c) := quadStep1_rel hdvd D c
  exact ((h1.trans h2).trans h3).trans h4

lemma quad_pow_eq_of_chainTree {r N D u v e resX resY bxEnd byEnd : ℕ}
    (hdvd : r ∣ N) (t : ChainTree QuadState)
    (hstart : t.start = (1, 0, u % N, v % N, e))
    (hfinish : t.finish = (resX, resY, bxEnd, byEnd, 0))
    (hchk : t.check (quadCheck4 D N) = true) :
    (toZMod r D u v) ^ e = toZMod r D resX resY := by
  have hrel : QuadRel r D t.start t.finish :=
    ChainTree.sound (rel := QuadRel r D) (fun _ _ h => quadCheck4_rel hdvd D h)
      (fun h1 h2 => h1.trans h2) t hchk
  rw [hstart, hfinish] at hrel
  have h10 : toZMod r D 1 0 = (1 : QuadExt (ZMod r) (D : ZMod r)) := by
    ext <;> simp [toZMod]
  have huv : toZMod r D (u % N) (v % N) = toZMod r D u v := by
    ext <;> simp [toZMod, zmod_cast_mod_of_dvd hdvd]
  simpa [QuadRel, h10, huv] using hrel

end QuadExt

/-- **Morrison `N + 1` Primality Criterion** over `QuadExt (ZMod r) D` using balanced 4-bit
`ChainTree` traces and Bézout witnesses. -/
theorem morrison_of_trees (N q D u v sD tD resX resY bxPart byPart sIm tIm bxFull byFull : ℕ)
    (tFull tPart : ChainTree QuadExt.QuadState)
    (hN2 : 2 ≤ N)
    (hN_odd : N % 2 = 1)
    (hq : q.Prime)
    (hq_dvd : q ∣ N + 1)
    (hsq : N < (q - 1) ^ 2)
    (hpell : u ^ 2 = D * v ^ 2 + 1)
    (hD_bez : sD * D = 1 + tD * N)
    (hFull_s : tFull.start = (1, 0, u % N, v % N, N + 1))
    (hFull_f : tFull.finish = (1, 0, bxFull, byFull, 0))
    (hFull_c : tFull.check (QuadExt.quadCheck4 D N) = true)
    (hPart_s : tPart.start = (1, 0, u % N, v % N, (N + 1) / q))
    (hPart_f : tPart.finish = (resX, resY, bxPart, byPart, 0))
    (hPart_c : tPart.check (QuadExt.quadCheck4 D N) = true)
    (him_bez : sIm * resY = 1 + tIm * N) :
    N.Prime := by
  by_contra hnot
  set r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_fact : Fact r.Prime := ⟨hr⟩
  have hr_dvd : r ∣ N := Nat.minFac_dvd N
  have hr_sq : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hr_odd : r % 2 = 1 := by
    by_contra hev
    have hr2 : r = 2 := by
      rcases hr.eq_two_or_odd with h2 | hodd
      · exact h2
      · exact absurd hodd hev
    rw [hr2] at hr_dvd
    omega
  have hr_D_ndvd : ¬ (r ∣ D) := not_dvd_of_bezout hr.two_le hr_dvd hD_bez
  have hD_ne0 : (D : ZMod r) ≠ 0 := fun h0 => hr_D_ndvd ((ZMod.natCast_eq_zero_iff D r).mp h0)
  have hD_fermat : (D : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hD_ne0
  have hr1_even : r - 1 = 2 * ((r - 1) / 2) := by omega
  have hs_sq : ((D : ZMod r) ^ ((r - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hr1_even, hD_fermat]
  let α : QuadExt (ZMod r) (D : ZMod r) := QuadExt.toZMod r D u v
  let αbar : QuadExt (ZMod r) (D : ZMod r) := ⟨(u : ZMod r), -(v : ZMod r)⟩
  have hnorm : α * αbar = 1 := by
    ext
    · simp only [α, αbar, QuadExt.toZMod, QuadExt.mul_re, QuadExt.one_re]
      have hcast : ((u ^ 2 : ℕ) : ZMod r) = ((D * v ^ 2 + 1 : ℕ) : ZMod r) :=
        congrArg (Nat.cast : ℕ → ZMod r) hpell
      push_cast at hcast
      linear_combination hcast
    · simp only [α, αbar, QuadExt.toZMod, QuadExt.mul_im, QuadExt.one_im]
      ring
  have hnorm' : αbar * α = 1 := (mul_comm αbar α).trans hnorm
  let α' : (QuadExt (ZMod r) (D : ZMod r))ˣ := ⟨α, αbar, hnorm, hnorm'⟩
  have h_α_frob : α ^ r = ⟨(u : ZMod r), (v : ZMod r) * (D : ZMod r) ^ ((r - 1) / 2)⟩ := by
    have hsplit : α = ⟨(u : ZMod r), 0⟩ + ⟨(v : ZMod r), 0⟩ * ⟨0, 1⟩ := by
      ext <;> simp [α, QuadExt.toZMod]
    have hchr : r = 2 * ((r - 1) / 2) + 1 := by omega
    have heps : (⟨0, 1⟩ : QuadExt (ZMod r) (D : ZMod r)) ^ r =
        ⟨0, (D : ZMod r) ^ ((r - 1) / 2)⟩ := by
      rw [show (⟨0, 1⟩ : QuadExt (ZMod r) (D : ZMod r)) ^ r =
        ⟨0, 1⟩ ^ (2 * ((r - 1) / 2) + 1) from congrArg (_ ^ ·) hchr]
      exact QuadExt.eps_odd_pow _
    rw [hsplit, add_pow_char, QuadExt.scalar_pow, mul_pow, QuadExt.scalar_pow, ZMod.pow_card,
      ZMod.pow_card, heps]
    ext <;> simp
  have hord_dvd_rp_or_rm : orderOf α' ∣ r - 1 ∨ orderOf α' ∣ r + 1 := by
    rcases sq_eq_one_iff.mp hs_sq with hs1 | hsm1
    · left
      rw [orderOf_dvd_iff_pow_eq_one]
      have hα_r : α ^ r = α := by rw [h_α_frob, hs1, mul_one]; rfl
      have h1 : α' ^ r = α' := Units.ext (by simpa [α'] using hα_r)
      have h2 : α' ^ (r - 1) * α' = 1 * α' := by
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hr.one_lt.le, h1]
      exact mul_right_cancel h2
    · right
      rw [orderOf_dvd_iff_pow_eq_one]
      have hα_r : α ^ r = αbar := by rw [h_α_frob, hsm1, mul_neg_one]
      exact Units.ext (by simpa [α', pow_succ, hα_r] using hnorm')
  have hα_full : α ^ (N + 1) = 1 := by
    have h := QuadExt.quad_pow_eq_of_chainTree hr_dvd tFull hFull_s hFull_f hFull_c
    calc
      α ^ (N + 1) = QuadExt.toZMod r D 1 0 := h
      _ = 1 := by ext <;> simp [QuadExt.toZMod]
  have hα'_full : α' ^ (N + 1) = 1 := Units.ext (by simpa [α'] using hα_full)
  have hpart_eq : α ^ ((N + 1) / q) = QuadExt.toZMod r D resX resY :=
    QuadExt.quad_pow_eq_of_chainTree hr_dvd tPart hPart_s hPart_f hPart_c
  have hα_part_ne1 : α ^ ((N + 1) / q) ≠ 1 := by
    intro h1
    rw [hpart_eq] at h1
    have him_eq := congrArg QuadExt.im h1
    simp only [QuadExt.toZMod, QuadExt.one_im] at him_eq
    have hdvd_im : r ∣ resY := (ZMod.natCast_eq_zero_iff resY r).mp him_eq
    exact not_dvd_of_bezout hr.two_le hr_dvd him_bez hdvd_im
  have hα'_part_ne1 : α' ^ ((N + 1) / q) ≠ 1 := by
    intro h1
    apply hα_part_ne1
    have := congrArg Units.val h1
    simpa [α'] using this
  have hq_ord : q ∣ orderOf α' :=
    prime_dvd_orderOf_of_pow_div hq hq_dvd hα'_full hα'_part_ne1
  have hq_le : q - 1 ≤ r := by
    rcases hord_dvd_rp_or_rm with hrm | hrp
    · have hq1 : q ≤ r - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) (hq_ord.trans hrm)
      omega
    · have hq1 : q ≤ r + 1 := Nat.le_of_dvd (by positivity) (hq_ord.trans hrp)
      omega
  have hsq_le : (q - 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hq_le 2
  omega

end Morrison

end QRR
