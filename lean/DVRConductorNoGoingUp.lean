import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.Tactic.Ring

/-!
# Formal Algebraic Descent, Localization Transfer, and Conditional Genus Squeeze (`DVRConductorNoGoingUp.lean`)

Pure-Mathlib, 5-checker-verifiable formalization of the commutative-algebraic and conditional
arithmetic core underlying Paper 4 (*Genus Bounds, Symmetric Monodromy, Cover Rigidity, and
Formal Algebraic Descent for the Curve of Simultaneous Reality*):

1. **Universal No-Going-Up Integral-Closure Theorem (`dvr_integral_closed_in_away_of_reduced_quotient`):**
   Let `A` be ANY commutative ring (NO Noetherian hypothesis, NO Krull dimension theory,
   NO Going-Up theorem!), let `ϖ : A` be a non-zero-divisor (`∀ x, ϖ * x = 0 → x = 0`),
   and suppose the special fiber `A ⧸ Ideal.span {ϖ}` is **reduced** (`IsReduced`).
   Then `A` is **integrally closed in `Localization.Away ϖ`**: every element
   `x ∈ Localization.Away ϖ` that is integral over `A` already lies in the image of
   `A →+* Localization.Away ϖ`.
2. **Global Normalization Transfer (`normal_of_reduced_special_fiber_and_normal_generic_fiber`):**
   If `A` is `ϖ`-torsion-free, `A ⧸ Ideal.span {ϖ}` is reduced, and `Localization.Away ϖ` embeds
   injectively into an ambient `A`-algebra `B` containing every `A`-integral element of `B` in its
   image (normal generic fiber), then every `A`-integral element of `B` already lies in the image
   of `A →+* B`. (Both reduced special fiber and normal generic fiber are required hypotheses;
   reduced/smooth special fiber alone does not imply generic-fiber normality.)
3. **Exact Bidegree `(1156, 269)` Arithmetic Genus & Conditional Zero-Remainder Squeeze:**
   - `bidegreeArithmeticGenus (d₁ d₂ : ℕ) := (d₁ - 1) * (d₂ - 1)`.
   - `cm_curve_bidegree_pa`: `bidegreeArithmeticGenus 1156 269 = 309540`.
   - `cm_curve_exact_genus_6631`: conditional arithmetic implication showing that given the external
     geometric bounds `6631 ≤ g_C` and
     `g_C + (250035 + 4704 + 38231 + 4856 + 69 + 5014) ≤ bidegreeArithmeticGenus 1156 269`
     (where the final `9,939 = 4,856 + 69 + 5,014` units represent the conditional arithmetic
     integrality lifts over the remaining 125 special base places), necessarily `g_C = 6631`.
   - `genus_squeeze_exact`: general conditional upper/lower squeeze (`g_p ≤ g_C`,
     `g_C + deltaTotal ≤ p_a`, and `p_a = g_p + deltaTotal` implies `g_C = g_p`).
-/

open Polynomial Ideal

namespace DVRConductorNoGoingUp

/-! ## Part 1: Universal No-Going-Up Integral-Closure Criterion Over a Non-Zero-Divisor `ϖ` -/

/-- Elementary power-cancellation for a non-zero-divisor `ϖ : A`. -/
lemma pow_mul_cancel_of_nonZeroDivisor {A : Type*} [CommRing A] {ϖ : A}
    (hϖ : ∀ x : A, ϖ * x = 0 → x = 0) :
    ∀ (k : ℕ) {x : A}, ϖ ^ k * x = 0 → x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ, mul_assoc] at hx
    exact hϖ x (ih hx)

/-- Core descent lemma: if `A ⧸ Ideal.span {ϖ}` is reduced and `a : A` satisfies a cleared monic
    relation `a ^ d + ∑ i ∈ Finset.range d, c i * a ^ i * ϖ ^ (k * (d - i)) = 0` with `1 ≤ k`
    and any `d : ℕ` (including `d = 0`, where `1 = 0` forces the zero ring), then `ϖ ∣ a`. -/
theorem dvd_of_cleared_monic_relation {A : Type*} [CommRing A] {ϖ a : A}
    (hred : IsReduced (A ⧸ Ideal.span {ϖ}))
    {d k : ℕ} (hk : 1 ≤ k) (c : ℕ → A)
    (hrel : a ^ d + ∑ i ∈ Finset.range d, c i * a ^ i * ϖ ^ (k * (d - i)) = 0) :
    ϖ ∣ a := by
  -- Show `a ^ d ∈ Ideal.span {ϖ}`
  have had_mem : a ^ d ∈ Ideal.span {ϖ} := by
    have hsum_mem : ∑ i ∈ Finset.range d, c i * a ^ i * ϖ ^ (k * (d - i)) ∈ Ideal.span {ϖ} := by
      refine Ideal.sum_mem _ (fun i hi => ?_)
      have hid : i < d := Finset.mem_range.mp hi
      have hexp : 1 ≤ k * (d - i) := Nat.mul_pos hk (Nat.sub_pos_of_lt hid)
      have hϖ_dvd : ϖ ∣ ϖ ^ (k * (d - i)) := dvd_pow_self ϖ (by omega)
      rcases hϖ_dvd with ⟨u, hu⟩
      rw [hu]
      have heq : c i * a ^ i * (ϖ * u) = (c i * a ^ i * u) * ϖ := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton ϖ))
    have hneg : a ^ d = -(∑ i ∈ Finset.range d, c i * a ^ i * ϖ ^ (k * (d - i))) :=
      eq_neg_of_add_eq_zero_left hrel
    rw [hneg]
    exact neg_mem hsum_mem
  -- Pass to the reduced quotient `A ⧸ Ideal.span {ϖ}`: `(mk a) ^ d = 0 → mk a = 0`!
  have hq_pow : (Ideal.Quotient.mk (Ideal.span {ϖ}) a) ^ d = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact had_mem
  have hq_zero : Ideal.Quotient.mk (Ideal.span {ϖ}) a = 0 :=
    hred.eq_zero _ ⟨d, hq_pow⟩
  have ha_mem : a ∈ Ideal.span {ϖ} := Ideal.Quotient.eq_zero_iff_mem.mp hq_zero
  exact Ideal.mem_span_singleton.mp ha_mem

/-- **Universal No-Going-Up Integral-Closure Theorem:**
    Let `A` be ANY commutative ring, `ϖ : A` a non-zero-divisor, and suppose the special fiber
    `A ⧸ Ideal.span {ϖ}` is reduced (`IsReduced`).
    Then `A` is integrally closed in `Localization.Away ϖ`:
    for every `x : Localization.Away ϖ`, if `IsIntegral A x`, then
    `∃ a : A, algebraMap A (Localization.Away ϖ) a = x`.
    (Zero Noetherian assumption, zero Krull dimension, zero Going-Up.) -/
theorem dvr_integral_closed_in_away_of_reduced_quotient {A : Type*} [CommRing A] {ϖ : A}
    (hϖ : ∀ x : A, ϖ * x = 0 → x = 0)
    (hred : IsReduced (A ⧸ Ideal.span {ϖ}))
    {x : Localization.Away ϖ} (hint : IsIntegral A x) :
    ∃ a : A, algebraMap A (Localization.Away ϖ) a = x := by
  let pwk (n : ℕ) : Submonoid.powers ϖ := ⟨ϖ ^ n, ⟨n, rfl⟩⟩
  have hrep : ∃ (k : ℕ) (a : A), Localization.mk a (pwk k) = x := by
    induction x using Localization.induction_on with
    | H p =>
      rcases p with ⟨a, ⟨s, k, rfl⟩⟩
      exact ⟨k, a, rfl⟩
  obtain ⟨k, a, rfl⟩ := hrep
  induction k generalizing a with
  | zero =>
    refine ⟨a, ?_⟩
    have h1 : pwk 0 = (1 : Submonoid.powers ϖ) := Subtype.ext (pow_zero ϖ)
    rw [h1, Localization.mk_one_eq_algebraMap]
  | succ k ih =>
    -- Extract a monic polynomial `p : Polynomial A` with `aeval (mk a (pwk (k+1))) p = 0`
    obtain ⟨p, hp_monic, hp_eval⟩ := hint
    set d := p.natDegree
    set f := algebraMap A (Localization.Away ϖ)
    have hfx : f (ϖ ^ (k + 1)) * Localization.mk a (pwk (k + 1)) = f a := by
      change Localization.mk (ϖ ^ (k + 1)) (1 : Submonoid.powers ϖ) *
          Localization.mk a (pwk (k + 1)) = Localization.mk a (1 : Submonoid.powers ϖ)
      rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp [pwk, mul_comm]
    have hmul0 : f (ϖ ^ ((k + 1) * d)) *
        Polynomial.aeval (Localization.mk a (pwk (k + 1))) p = 0 := by
      have haev : Polynomial.aeval (Localization.mk a (pwk (k + 1))) p = 0 := hp_eval
      rw [haev, mul_zero]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at hmul0
    have hterm : ∀ i ∈ Finset.range (d + 1),
        f (ϖ ^ ((k + 1) * d)) *
          (p.coeff i • (Localization.mk a (pwk (k + 1))) ^ i) =
        f (p.coeff i * a ^ i * ϖ ^ ((k + 1) * (d - i))) := by
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Algebra.smul_def]
      have hexp : (k + 1) * d = (k + 1) * (d - i) + (k + 1) * i := by
        rw [← mul_add, Nat.sub_add_cancel hid]
      have hsplit : f (ϖ ^ ((k + 1) * d)) =
          f (ϖ ^ ((k + 1) * (d - i))) * f (ϖ ^ (k + 1)) ^ i := by
        rw [hexp, pow_add, map_mul]
        congr 1
        rw [pow_mul, map_pow]
      rw [hsplit]
      calc f (ϖ ^ ((k + 1) * (d - i))) * f (ϖ ^ (k + 1)) ^ i *
            (f (p.coeff i) * (Localization.mk a (pwk (k + 1))) ^ i)
          = f (p.coeff i) * (f (ϖ ^ (k + 1)) * Localization.mk a (pwk (k + 1))) ^ i *
            f (ϖ ^ ((k + 1) * (d - i))) := by rw [mul_pow]; ring
        _ = f (p.coeff i) * f a ^ i * f (ϖ ^ ((k + 1) * (d - i))) := by rw [hfx]
        _ = f (p.coeff i * a ^ i * ϖ ^ ((k + 1) * (d - i))) := by
            simp only [map_mul, map_pow]
    rw [Finset.sum_congr rfl hterm, ← map_sum] at hmul0
    have hf_inj : Function.Injective f := by
      intro u v huv
      have hmk : Localization.mk u (1 : Submonoid.powers ϖ) =
          Localization.mk v (1 : Submonoid.powers ϖ) := by
        simpa [f, Localization.mk_one_eq_algebraMap] using huv
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmk
      rcases hmk with ⟨⟨s, m, rfl⟩, hs⟩
      simp only [OneMemClass.coe_one, one_mul] at hs
      have hsub : ϖ ^ m * (u - v) = 0 := by rw [mul_sub, hs, sub_self]
      exact sub_eq_zero.mp (pow_mul_cancel_of_nonZeroDivisor hϖ m hsub)
    have hsum0 : ∑ i ∈ Finset.range (d + 1), p.coeff i * a ^ i * ϖ ^ ((k + 1) * (d - i)) = 0 :=
      hf_inj (by rwa [map_zero])
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, mul_one,
        show p.coeff d = 1 from hp_monic.coeff_natDegree, one_mul, add_comm] at hsum0
    have hdvd : ϖ ∣ a := dvd_of_cleared_monic_relation hred (Nat.succ_pos k) p.coeff hsum0
    rcases hdvd with ⟨a', rfl⟩
    have hcancel : Localization.mk (ϖ * a') (pwk (k + 1)) = Localization.mk a' (pwk k) := by
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [pwk, OneMemClass.coe_one, one_mul, pow_succ]
      ring
    rw [hcancel] at hp_eval ⊢
    exact ih a' ⟨p, hp_monic, hp_eval⟩

/-- **Global Normalization Transfer (No-Going-Up Curve Criterion):**
    Suppose `A` is a commutative ring, `ϖ : A` is a non-zero-divisor, `A ⧸ Ideal.span {ϖ}` is reduced,
    and `B` is an `A`-algebra containing `Localization.Away ϖ` (via `φ : Localization.Away ϖ →ₐ[A] B`)
    such that every `x : B` integral over `A` already lies in the image of `φ` (i.e., the generic fiber
    `A[1/ϖ]` is normal). Then every `x : B` integral over `A` already lies in the image of `A → B`. -/
theorem normal_of_reduced_special_fiber_and_normal_generic_fiber
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {ϖ : A}
    (hϖ : ∀ x : A, ϖ * x = 0 → x = 0)
    (hred : IsReduced (A ⧸ Ideal.span {ϖ}))
    (φ : Localization.Away ϖ →ₐ[A] B) (hφ_inj : Function.Injective φ)
    (hgen_normal : ∀ x : B, IsIntegral A x → ∃ y : Localization.Away ϖ, φ y = x)
    {x : B} (hint : IsIntegral A x) :
    ∃ a : A, algebraMap A B a = x := by
  obtain ⟨y, rfl⟩ := hgen_normal x hint
  have hy_int : IsIntegral A y := by
    rcases hint with ⟨p, hp_monic, hp_eval⟩
    refine ⟨p, hp_monic, hφ_inj ?_⟩
    change φ (Polynomial.aeval y p) = φ 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact hp_eval
  obtain ⟨a, ha⟩ := dvr_integral_closed_in_away_of_reduced_quotient hϖ hred hy_int
  refine ⟨a, ?_⟩
  rw [← ha, φ.commutes a]

/-! ## Part 2: Exact Genus Squeeze & Conditional Bidegree `(1156, 269)` Genus Partition -/

/-- Arithmetic genus of a plane curve of bidegree `(d₁, d₂)` in `ℙ¹ × ℙ¹`: `p_a = (d₁ - 1)(d₂ - 1)`. -/
def bidegreeArithmeticGenus (d₁ d₂ : ℕ) : ℕ :=
  (d₁ - 1) * (d₂ - 1)

/-- **Exact Upper/Lower Genus Squeeze (`REM = 0` Principle):**
    If geometric genus `g_C` satisfies `g_p ≤ g_C` (upper semicontinuity / good-reduction lower bound)
    and `g_C + deltaTotal ≤ p_a` (elimination of disjoint singular clusters of total delta-invariant
    `deltaTotal`), and the remaining budget vanishes (`p_a = g_p + deltaTotal`), then `g_C = g_p`. -/
theorem genus_squeeze_exact {g_C g_p p_a deltaTotal : ℕ}
    (hlower : g_p ≤ g_C) (hupper : g_C + deltaTotal ≤ p_a) (hrem0 : p_a = g_p + deltaTotal) :
    g_C = g_p := by
  omega

/-- Arithmetic genus of the simultaneous-reality curve `E(R, b)` of bidegree `(1156, 269)` is `309,540`. -/
theorem cm_curve_bidegree_pa :
    bidegreeArithmeticGenus 1156 269 = 309540 := by decide

/-- Conditional arithmetic zero-remainder implication for the simultaneous-reality curve `E(R, b)`:
    given the lower bound `6631 ≤ g_C` and the external upper bound
    `g_C + (250035 + 4704 + 38231 + 4856 + 69 + 5014) ≤ bidegreeArithmeticGenus 1156 269`
    (where `250035 + 4704 + 38231 = 292970` delta units are resolved on the arithmetic normalization
    assuming Global Inputs (G1)--(G3) in Paper 4, Theorem 3.6, while the remaining
    `4856 + 69 + 5014 = 9939` units represent the conditional arithmetic integrality lifts over
    the remaining 125 special base places), necessarily `g_C = 6631`. -/
theorem cm_curve_exact_genus_6631 {g_C : ℕ}
    (hlower : 6631 ≤ g_C)
    (hupper : g_C + (250035 + 4704 + 38231 + 4856 + 69 + 5014) ≤ bidegreeArithmeticGenus 1156 269) :
    g_C = 6631 :=
  genus_squeeze_exact hlower hupper (by decide)

end DVRConductorNoGoingUp

#print axioms DVRConductorNoGoingUp.dvd_of_cleared_monic_relation
#print axioms DVRConductorNoGoingUp.dvr_integral_closed_in_away_of_reduced_quotient
#print axioms DVRConductorNoGoingUp.normal_of_reduced_special_fiber_and_normal_generic_fiber
#print axioms DVRConductorNoGoingUp.genus_squeeze_exact
#print axioms DVRConductorNoGoingUp.cm_curve_bidegree_pa
#print axioms DVRConductorNoGoingUp.cm_curve_exact_genus_6631
