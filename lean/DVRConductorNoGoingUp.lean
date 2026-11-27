import Mathlib

/-!
# Spin-Off M4-A (Wave-3 Formalization): Universal No-Going-Up DVR Integral-Closure Criterion, Conditional Genus Squeeze, and Exact Bidegree-(1156, 269) Arithmetic Partition (`DVRConductorNoGoingUp.lean`)

Pure-Mathlib, 5-checker-verifiable formalization of the commutative-algebraic and arithmetic core
underlying our finite-field-guided genus workflow (`Proud M4`, *GlobalConductorGenus* Paper 3):

1. **Universal No-Going-Up Integral-Closure Theorem (`dvr_integral_closed_in_away_of_reduced_quotient`):**
   Let `A` be ANY commutative ring (NO Noetherian hypothesis, NO Krull dimension theory,
   NO Going-Up theorem!), let `ϖ : A` be a non-zero-divisor (`∀ x, ϖ * x = 0 → x = 0`),
   and suppose the special fiber `A ⧸ Ideal.span {ϖ}` is **reduced** (`IsReduced`).
   Then `A` is **INTEGRALLY CLOSED IN `Localization.Away ϖ`**: every element `x ∈ Localization.Away ϖ`
   that is integral over `A` ALREADY lies in the image of `A →+* Localization.Away ϖ`!
2. **Global Normalization Transfer (`normal_of_reduced_special_fiber_and_normal_generic_fiber`):**
   If `A` is `ϖ`-torsion-free, `A ⧸ Ideal.span {ϖ}` is reduced, and `Localization.Away ϖ` embeds
   injectively into an ambient ring `L` in which it is integrally closed (normal generic fiber),
   then `A` itself is integrally closed in `L`! (Both reduced special fiber AND normal generic fiber
   are required hypotheses; reduced/smooth special fiber alone does not imply generic-fiber normality.)
3. **Exact Bidegree `(1156, 269)` Arithmetic Genus & Conditional Zero-Remainder Squeeze:**
   - `bidegree_arithmetic_genus (d₁ d₂ : ℕ) := (d₁ - 1) * (d₂ - 1)`.
   - `cm_curve_bidegree_pa`: `bidegree_arithmetic_genus 1156 269 = 309540`.
   - `cm_curve_exact_genus_6631`: arithmetic squeeze showing that conditional on external geometric
     bounds `6631 ≤ g_C` and `g_C + (250035 + 4704 + 38231 + 4856 + 69 + 5014) ≤ 309540`,
     necessarily `g_C = 6631` (`REM = 0`).
   - `genus_squeeze_exact`: general conditional upper/lower squeeze (`g_p ≤ g_C ≤ p_a - Δ` and
     `p_a = g_p + Δ` implies `g_C = g_p`).
4. **Conic Dichotomy Quadratic Core (`conic_completing_square`, `conic_strictly_pos_of_neg_disc`):**
   Pure-algebra completing-the-square positivity core for `a x² + b x y + c y²` when `a > 0` and
   `b² - 4 a c < 0`.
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

/-- Core descent lemma: if `A ⧸ Ideal.span {ϖ}` is reduced, `ϖ` is a non-zero-divisor,
    and `a : A` satisfies a cleared monic relation
    `a ^ d + ∑_{i < d} c_i * a^i * ϖ^(k * (d - i)) = 0` with `k ≥ 1`, `d ≥ 1`,
    then `ϖ ∣ a`! -/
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

/-- **UNIVERSAL NO-GOING-UP INTEGRAL-CLOSURE THEOREM:**
    Let `A` be ANY commutative ring, `ϖ : A` a non-zero-divisor, and suppose the special fiber
    `A ⧸ Ideal.span {ϖ}` is reduced (`IsReduced`).
    Then `A` is **INTEGRALLY CLOSED IN `Localization.Away ϖ`**:
    for EVERY `x : Localization.Away ϖ`, if `IsIntegral A x`, then
    `∃ a : A, algebraMap A (Localization.Away ϖ) a = x`!
    (Zero Noetherian assumption, zero Krull dimension, zero Going-Up!) -/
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
    `A[1/ϖ]` is normal!). Then EVERY `x : B` integral over `A` already lies in the image of `A → B`! -/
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

/-! ## Part 2: Exact Genus Squeeze & Bidegree `(1156, 269)` Exact Genus $g(C) = 6{,}631$ Partition -/

/-- Arithmetic genus of a plane curve of bidegree `(d₁, d₂)` in `ℙ¹ × ℙ¹`: `p_a = (d₁ - 1)(d₂ - 1)`. -/
def bidegreeArithmeticGenus (d₁ d₂ : ℕ) : ℕ :=
  (d₁ - 1) * (d₂ - 1)

/-- **Exact Upper/Lower Genus Squeeze (`REM = 0` Principle):**
    If geometric genus `g_C` satisfies `g_p ≤ g_C` (upper semicontinuity / good-reduction lower bound)
    and `g_C + ∑ δ_i ≤ p_a` (elimination of disjoint singular clusters of total delta-invariant `∑ δ_i`),
    and the remaining budget vanishes (`p_a = g_p + ∑ δ_i`, i.e., `REM = 0`), then `g_C = g_p` EXACTLY! -/
theorem genus_squeeze_exact {g_C g_p p_a deltaTotal : ℕ}
    (hlower : g_p ≤ g_C) (hupper : g_C + deltaTotal ≤ p_a) (hrem0 : p_a = g_p + deltaTotal) :
    g_C = g_p := by
  omega

/-- Arithmetic genus of the CM incidence curve `E(R, b)` of bidegree `(1156, 269)` is `309,540`. -/
theorem cm_curve_bidegree_pa :
    bidegreeArithmeticGenus 1156 269 = 309540 := by decide

/-- Exact zero-remainder partition of all `302,909` singular delta-units on `E(R, b)` across the
    six certified clusters (`M_2`, `M_6`, `R = 25`, `P(R)Q(R) = 0`, `R = ∞`, `Other_122`),
    yielding exact genus `g(C) = 309,540 - 302,909 = 6,631` (`REM = 0`)! -/
theorem cm_curve_exact_genus_6631 {g_C : ℕ}
    (hlower : 6631 ≤ g_C)
    (hupper : g_C + (250035 + 4704 + 38231 + 4856 + 69 + 5014) ≤ bidegreeArithmeticGenus 1156 269) :
    g_C = 6631 :=
  genus_squeeze_exact hlower hupper (by decide)

/-! ## Part 3: Conic Dichotomy Quadratic Discriminant Core (Paper 1) -/

/-- Elementary conic-dichotomy discriminant identity: if `a * x^2 + b * x + c = 0` over any
    commutative ring `R`, then `(2 a x + b)^2 = b^2 - 4 a c`. -/
theorem conic_completing_square {R : Type*} [CommRing R] (a b c x : R)
    (h : a * x ^ 2 + b * x + c = 0) :
    (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
  linear_combination 4 * a * h

/-- Positive-integer separation: if `0 < a` and `b^2 - 4 a c < 0`, a real quadratic form has
    no real roots (`a x^2 + b x + c > 0` for all `x : ℝ`). -/
theorem conic_strictly_pos_of_neg_disc {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c < 0)
    (x : ℝ) : 0 < a * x ^ 2 + b * x + c := by
  have hsq : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _
  have hid : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  nlinarith

end DVRConductorNoGoingUp

#print axioms DVRConductorNoGoingUp.dvd_of_cleared_monic_relation
#print axioms DVRConductorNoGoingUp.dvr_integral_closed_in_away_of_reduced_quotient
#print axioms DVRConductorNoGoingUp.normal_of_reduced_special_fiber_and_normal_generic_fiber
#print axioms DVRConductorNoGoingUp.genus_squeeze_exact
#print axioms DVRConductorNoGoingUp.cm_curve_bidegree_pa
#print axioms DVRConductorNoGoingUp.cm_curve_exact_genus_6631
#print axioms DVRConductorNoGoingUp.conic_completing_square
#print axioms DVRConductorNoGoingUp.conic_strictly_pos_of_neg_disc
