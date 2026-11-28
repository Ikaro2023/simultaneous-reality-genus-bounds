import LocalClusterLemmas

/-!
# Valuation–`ZMod 1000003` Bridge for Paper 4 (`LocalClusterZModBridge.lean`)

Closes cross-audit caveat **P-C4** (`CROSS_AUDIT_CLAUDE_WAVE2.md` §1.2): connects the
`ZMod 1000003` Bézout unit certificates proved in `LocalClusterLemmas.lean` directly to the
multiplicative valuation hypotheses `v (ℓ : K) = 1` used throughout Lemmas 3.2, 3.3, and
Appendix A/B of Paper 4.

## Main Results
1. `valuation_eq_one_of_bezout_lt_one`: For any field `K`, linearly ordered commutative group
   with zero `Γ₀`, valuation `v : Valuation K Γ₀`, and integers `p, r, u, w : ℤ`, if
   `v (p : K) < 1` and `r * u + p * w = 1`, then `v (r : K) = 1`.
2. `valuation_eq_one_of_isUnit_zmod`: General transfer from `IsUnit (r : ZMod p)` and
   `v (p : K) < 1` to `v (r : K) = 1` (works for every natural modulus `p : ℕ`).
3. `val_primes_eq_one_at_pMod` & `val_leading_coeffs_eq_one_at_pMod`: Concrete Bézout-discharged
   unit proofs for all six excluded primes `{2, 3, 5, 11, 17, 41}` and the two triple-pole
   leading coefficients `{-272, -164}` at `p = 1,000,003`.
4. `val_all_seven_paper4_constants_eq_one_at_pMod`: Discharges `v (c : K) = 1` for all seven
   Paper 4 resultants and norms `(1625620480, 79298560, 419430400, -2048000, 19360, -500, -26240000)`
   directly from `LocalClusterLemmas.all_seven_paper4_constants_units_mod_p`.
5. End-to-end `p = 1,000,003` specializations of `LocalClusterLemmas` Theorems
   `lemma_3_2_L1_integral`, `lemma_3_2_L2_congruences_and_separation`,
   `lemma_3_2_L4_not_both_integral_neg_one`, `lemma_3_2_L4_not_both_integral_neg_half`,
   `lemma_3_3_a_double_pole_equal_depth` (`γ = -1` and `γ = -1/2`),
   `lemma_3_3_b_triple_pole_depth_m1`, and `lemma_3_3_b_triple_pole_depth_mh`,
   replacing all raw `v ℓ = 1` assumptions with the single residue-characteristic hypothesis
   `hp : v (pMod : K) < 1`.

Zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace LocalClusterZModBridge

open LocalClusterLemmas

section CoreBridge

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Core Bézout-to-Valuation Bridge (P-C4):**
    If `v (p : K) < 1` (i.e., `p ∈ 𝔪_v`) and `r * u + p * w = 1` in `ℤ`, then `v (r : K) = 1`
    (i.e., `r ∈ 𝒪_vˣ`). -/
theorem valuation_eq_one_of_bezout_lt_one (v : Valuation K Γ₀)
    {p r u w : ℤ} (hp : v (p : K) < 1) (hbez : r * u + p * w = 1) :
    v (r : K) = 1 := by
  have hr_le : v (r : K) ≤ 1 := val_intCast_le_one v r
  have hu_le : v (u : K) ≤ 1 := val_intCast_le_one v u
  have hw_le : v (w : K) ≤ 1 := val_intCast_le_one v w
  have hcast : (r : K) * (u : K) + (p : K) * (w : K) = 1 := by
    have hc := congrArg (Int.castRingHom K) hbez
    simpa [map_add, map_mul, map_one] using hc
  have hpw_lt : v ((p : K) * (w : K)) < 1 :=
    val_mul_lt_one_of_lt_of_le v hp hw_le
  apply le_antisymm hr_le
  by_contra hlt
  have hr_lt : v (r : K) < 1 := lt_of_not_ge hlt
  have hru_lt : v ((r : K) * (u : K)) < 1 :=
    val_mul_lt_one_of_lt_of_le v hr_lt hu_le
  have hsum_lt : v ((r : K) * (u : K) + (p : K) * (w : K)) < 1 :=
    v.map_add_lt hru_lt hpw_lt
  rw [hcast, v.map_one] at hsum_lt
  exact lt_irrefl 1 hsum_lt

/-- **Nat-modulus Bézout variant:** convenience wrapper when `p : ℕ`. -/
theorem valuation_eq_one_of_bezout_nat_lt_one (v : Valuation K Γ₀)
    {p : ℕ} {r u w : ℤ} (hp : v (p : K) < 1) (hbez : r * u + (p : ℤ) * w = 1) :
    v (r : K) = 1 := by
  have hpz : v ((p : ℤ) : K) < 1 := by simpa using hp
  exact valuation_eq_one_of_bezout_lt_one v hpz hbez

/-- **`ZMod p` Unit-to-Valuation Bridge:**
    Any unit `IsUnit (r : ZMod p)` formally discharges `v (r : K) = 1` for every valuation `v`
    with `v (p : K) < 1`. -/
theorem valuation_eq_one_of_isUnit_zmod (v : Valuation K Γ₀)
    {p : ℕ} (hp : v (p : K) < 1) {r : ℤ} (hu : IsUnit (r : ZMod p)) :
    v (r : K) = 1 := by
  rcases isUnit_iff_exists_inv.mp hu with ⟨u_z, hmul⟩
  rcases ZMod.intCast_surjective u_z with ⟨u, rfl⟩
  have hzero : ((r * u - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hmul, sub_self]
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (r * u - 1) p).mp hzero with ⟨k, hk⟩
  have hbez : r * u + (p : ℤ) * (-k) = 1 := by
    linarith
  exact valuation_eq_one_of_bezout_nat_lt_one v hp hbez

end CoreBridge

section Paper4ConstantsAtPMod

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- At `p = 1,000,003` (`v (pMod : K) < 1`), all six excluded primes `{2, 3, 5, 11, 17, 41}`
    are valuation units, certified directly via explicit integer Bézout identities. -/
theorem val_primes_eq_one_at_pMod (v : Valuation K Γ₀) (hp : v (pMod : K) < 1) :
    v (2 : K) = 1 ∧ v (3 : K) = 1 ∧ v (5 : K) = 1 ∧
    v (11 : K) = 1 ∧ v (17 : K) = 1 ∧ v (41 : K) = 1 := by
  have h2 : v (2 : K) = 1 := by
    simpa using valuation_eq_one_of_bezout_nat_lt_one v (r := 2) (u := 500002) (w := -1) hp (by norm_num)
  have h3 : v (3 : K) = 1 := by
    simpa using valuation_eq_one_of_bezout_nat_lt_one v (r := 3) (u := 666669) (w := -2) hp (by norm_num)
  have h5 : v (5 : K) = 1 := by
    simpa using valuation_eq_one_of_bezout_nat_lt_one v (r := 5) (u := 600002) (w := -3) hp (by norm_num)
  have h11 : v (11 : K) = 1 := by
    simpa using valuation_eq_one_of_bezout_nat_lt_one v (r := 11) (u := 727275) (w := -8) hp (by norm_num)
  have h17 : v (17 : K) = 1 := by
    simpa using valuation_eq_one_of_bezout_nat_lt_one v (r := 17) (u := 411766) (w := -7) hp (by norm_num)
  have h41 : v (41 : K) = 1 := by
    simpa using valuation_eq_one_of_bezout_nat_lt_one v (r := 41) (u := 536587) (w := -22) hp (by norm_num)
  exact ⟨h2, h3, h5, h11, h17, h41⟩

/-- The two triple-pole leading coefficients `-272 = -2^4 * 17` (`γ = -1`) and
    `-164 = -2^2 * 41` (`γ = -1/2`) (flagged by P-C3) are valuation units whenever
    `v (pMod : K) < 1`, certified directly via integer Bézout witnesses. -/
theorem val_leading_coeffs_eq_one_at_pMod (v : Valuation K Γ₀) (hp : v (pMod : K) < 1) :
    v ((-272 : ℤ) : K) = 1 ∧ v ((-164 : ℤ) : K) = 1 :=
  ⟨valuation_eq_one_of_bezout_nat_lt_one v (r := -272) (u := 99265) (w := 27) hp (by norm_num),
   valuation_eq_one_of_bezout_nat_lt_one v (r := -164) (u := 115854) (w := 19) hp (by norm_num)⟩

/-- **All Seven Paper 4 Resultants & Norms as Valuation Units at `p = 1,000,003`:**
    Directly converts `LocalClusterLemmas.all_seven_paper4_constants_units_mod_p`
    (over `ZMod 1000003`) into exact valuation unit equations `v (c : K) = 1` for every
    valuation `v` with `v (1000003 : K) < 1`. -/
theorem val_all_seven_paper4_constants_eq_one_at_pMod (v : Valuation K Γ₀)
    (hp : v (pMod : K) < 1) :
    v ((1625620480 : ℤ) : K) = 1 ∧
    v ((79298560 : ℤ) : K) = 1 ∧
    v ((419430400 : ℤ) : K) = 1 ∧
    v ((-2048000 : ℤ) : K) = 1 ∧
    v ((19360 : ℤ) : K) = 1 ∧
    v ((-500 : ℤ) : K) = 1 ∧
    v ((-26240000 : ℤ) : K) = 1 := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := all_seven_paper4_constants_units_mod_p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact valuation_eq_one_of_isUnit_zmod v hp (by simpa using h1)
  · exact valuation_eq_one_of_isUnit_zmod v hp (by simpa using h2)
  · exact valuation_eq_one_of_isUnit_zmod v hp (by simpa using h3)
  · exact valuation_eq_one_of_isUnit_zmod v hp (by simpa using h4)
  · exact valuation_eq_one_of_isUnit_zmod v hp (by simpa using h5)
  · exact valuation_eq_one_of_isUnit_zmod v hp (by simpa using h6)
  · exact valuation_eq_one_of_isUnit_zmod v hp (by simpa using h7)

end Paper4ConstantsAtPMod

section DischargedPaper4LemmasAtPMod

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Lemma 3.2(L1) at `p = 1,000,003`:** `v 2 = 1` and `v 3 = 1` discharged from `v (pMod : K) < 1`. -/
theorem lemma_3_2_L1_integral_at_pMod (v : Valuation K Γ₀) (hp : v (pMod : K) < 1)
    {a1 a2 p2 p3 p4 : K} (hp2 : v p2 = 1)
    (ha1 : v a1 ≤ 1) (ha2 : v a2 ≤ 1) (hp3 : v p3 ≤ 1) (hp4 : v p4 ≤ 1) :
    v (hSharp a1 a2 p2 p3 p4) ≤ 1 := by
  have ⟨h2, h3, _, _, _, _⟩ := val_primes_eq_one_at_pMod v hp
  exact lemma_3_2_L1_integral v h2 h3 hp2 ha1 ha2 hp3 hp4

/-- **Lemma 3.2(L2) at `p = 1,000,003`:** `v 2 = v 3 = v 5 = 1` discharged from `v (pMod : K) < 1`. -/
theorem lemma_3_2_L2_congruences_and_separation_at_pMod (v : Valuation K Γ₀)
    (hp : v (pMod : K) < 1)
    {x B Bp R4 a1 a2 rB rBp rB2 ra1 ra2 : K}
    (hx0 : x ≠ 0) (hxm : v x < 1) (hB : v B = 1)
    (hBp : v Bp ≤ 1) (hR4 : v R4 ≤ 1) (ha1 : v a1 ≤ 1) (ha2 : v a2 ≤ 1)
    (hrB : v rB ≤ 1) (hrBp : v rBp ≤ 1) (hrB2 : v rB2 ≤ 1)
    (hra1 : v ra1 ≤ 1) (hra2 : v ra2 ≤ 1) :
    let B2 := B - x * Bp + x ^ 2 * rB
    let Bp2 := Bp + x * rBp
    let h1 := hSharp a1 a2 (x * B) (2 * B + 2 * x * Bp) (6 * Bp + x * R4)
    let h2v := hSharp (a1 + x * ra1) (a2 + x * ra2) (-x * B2) (2 * B2 - 2 * x * Bp2)
      (6 * Bp2 - 3 * x * rB2)
    let chi := a1 / B - Bp / (2 * B ^ 2)
    v (x ^ 3 * (h1 - h2v) - (-5 / (3 * B))) < 1 ∧
    v (x ^ 2 * (h1 + h2v) - 2 * chi) < 1 ∧
    1 < v h1 ∧ 1 < v h2v ∧ h1 ≠ h2v := by
  have ⟨h2, h3, h5, _, _, _⟩ := val_primes_eq_one_at_pMod v hp
  exact lemma_3_2_L2_congruences_and_separation v h2 h3 h5 hx0 hxm hB hBp hR4 ha1 ha2
    hrB hrBp hrB2 hra1 hra2

/-- **Lemma 3.2(L4) (`γ = -1`) at `p = 1,000,003`:** `v 2 = v 3 = v 5 = v 11 = 1` discharged from
    `v (pMod : K) < 1`. -/
theorem lemma_3_2_L4_not_both_integral_neg_one_at_pMod (v : Valuation K Γ₀)
    (hp : v (pMod : K) < 1)
    {ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 B0_2 B1_2 B2_2 α0_2 α1_2 : K}
    (hξ1_ne : ξ1 ≠ 0) (hξ2_ne : ξ2 ≠ 0) (hdiff_ne : ξ1 ≠ ξ2)
    (hξ1_lt : v ξ1 < 1) (hξ2_lt : v ξ2 < 1)
    (hB0_1 : v B0_1 = 1) (hB1_1 : v B1_1 ≤ 1) (hB2_1 : v B2_1 ≤ 1)
    (hα0_1 : v α0_1 ≤ 1) (hα1_1 : v α1_1 ≤ 1)
    (hB0_2 : v B0_2 = 1) (hB1_2 : v B1_2 ≤ 1) (hB2_2 : v B2_2 ≤ 1)
    (hα0_2 : v α0_2 ≤ 1) (hα1_2 : v α1_2 ≤ 1) :
    let γ : K := -1
    let h1 := hSharp (γ / ξ1 + α0_1) (γ * (γ - 1) / ξ1 ^ 2 + 2 * γ * α0_1 / ξ1 + (α0_1 ^ 2 + α1_1))
      (((ξ1 - ξ2) * B0_1) / ξ1)
      ((ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) - 2 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 2)
      ((ξ1 ^ 2 * (6 * B1_1 + 3 * (ξ1 - ξ2) * B2_1) - 3 * ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) +
        6 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 3)
    let h2v := hSharp (γ / ξ2 + α0_2) (γ * (γ - 1) / ξ2 ^ 2 + 2 * γ * α0_2 / ξ2 + (α0_2 ^ 2 + α1_2))
      (((ξ2 - ξ1) * B0_2) / ξ2)
      ((ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) - 2 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 2)
      ((ξ2 ^ 2 * (6 * B1_2 + 3 * (ξ2 - ξ1) * B2_2) - 3 * ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) +
        6 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 3)
    ¬ (v h1 ≤ 1 ∧ v h2v ≤ 1) := by
  have ⟨h2, h3, h5, h11, _, _⟩ := val_primes_eq_one_at_pMod v hp
  exact lemma_3_2_L4_not_both_integral_neg_one v h2 h3 h5 h11
    hξ1_ne hξ2_ne hdiff_ne hξ1_lt hξ2_lt
    hB0_1 hB1_1 hB2_1 hα0_1 hα1_1 hB0_2 hB1_2 hB2_2 hα0_2 hα1_2

/-- **Lemma 3.2(L4) (`γ = -1/2`) at `p = 1,000,003`:** `v 2 = v 3 = v 5 = 1` discharged from
    `v (pMod : K) < 1`. -/
theorem lemma_3_2_L4_not_both_integral_neg_half_at_pMod (v : Valuation K Γ₀)
    (hp : v (pMod : K) < 1)
    {ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 B0_2 B1_2 B2_2 α0_2 α1_2 : K}
    (hξ1_ne : ξ1 ≠ 0) (hξ2_ne : ξ2 ≠ 0) (hdiff_ne : ξ1 ≠ ξ2)
    (hξ1_lt : v ξ1 < 1) (hξ2_lt : v ξ2 < 1)
    (hB0_1 : v B0_1 = 1) (hB1_1 : v B1_1 ≤ 1) (hB2_1 : v B2_1 ≤ 1)
    (hα0_1 : v α0_1 ≤ 1) (hα1_1 : v α1_1 ≤ 1)
    (hB0_2 : v B0_2 = 1) (hB1_2 : v B1_2 ≤ 1) (hB2_2 : v B2_2 ≤ 1)
    (hα0_2 : v α0_2 ≤ 1) (hα1_2 : v α1_2 ≤ 1) :
    let γ : K := -(1 / 2)
    let h1 := hSharp (γ / ξ1 + α0_1) (γ * (γ - 1) / ξ1 ^ 2 + 2 * γ * α0_1 / ξ1 + (α0_1 ^ 2 + α1_1))
      (((ξ1 - ξ2) * B0_1) / ξ1)
      ((ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) - 2 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 2)
      ((ξ1 ^ 2 * (6 * B1_1 + 3 * (ξ1 - ξ2) * B2_1) - 3 * ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) +
        6 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 3)
    let h2v := hSharp (γ / ξ2 + α0_2) (γ * (γ - 1) / ξ2 ^ 2 + 2 * γ * α0_2 / ξ2 + (α0_2 ^ 2 + α1_2))
      (((ξ2 - ξ1) * B0_2) / ξ2)
      ((ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) - 2 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 2)
      ((ξ2 ^ 2 * (6 * B1_2 + 3 * (ξ2 - ξ1) * B2_2) - 3 * ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) +
        6 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 3)
    ¬ (v h1 ≤ 1 ∧ v h2v ≤ 1) := by
  have ⟨h2, h3, h5, _, _, _⟩ := val_primes_eq_one_at_pMod v hp
  exact lemma_3_2_L4_not_both_integral_neg_half v h2 h3 h5
    hξ1_ne hξ2_ne hdiff_ne hξ1_lt hξ2_lt
    hB0_1 hB1_1 hB2_1 hα0_1 hα1_1 hB0_2 hB1_2 hB2_2 hα0_2 hα1_2

/-- **Lemma 3.3(a) Double-Pole Equal Depth (`γ = -1`) at `p = 1,000,003`:**
    All prime unit assumptions discharged from `v (pMod : K) < 1`. -/
theorem lemma_3_3_a_double_pole_equal_depth_m1_at_pMod (v : Valuation K Γ₀)
    (hp : v (pMod : K) < 1)
    {ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 B0_2 B1_2 B2_2 α0_2 α1_2 : K}
    (hξ1_ne : ξ1 ≠ 0) (hξ2_ne : ξ2 ≠ 0) (hdiff_ne : ξ1 ≠ ξ2)
    (hξ1_lt : v ξ1 < 1) (hξ2_lt : v ξ2 < 1)
    (hB0_1 : v B0_1 = 1) (hB1_1 : v B1_1 ≤ 1) (hB2_1 : v B2_1 ≤ 1)
    (hα0_1 : v α0_1 ≤ 1) (hα1_1 : v α1_1 ≤ 1)
    (hB0_2 : v B0_2 = 1) (hB1_2 : v B1_2 ≤ 1) (hB2_2 : v B2_2 ≤ 1)
    (hα0_2 : v α0_2 ≤ 1) (hα1_2 : v α1_2 ≤ 1)
    (heq_h :
      hSharp ((-1 : K) / ξ1 + α0_1) ((-1 : K) * (-1 - 1) / ξ1 ^ 2 + 2 * (-1) * α0_1 / ξ1 + (α0_1 ^ 2 + α1_1))
        (((ξ1 - ξ2) * B0_1) / ξ1)
        ((ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) - 2 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 2)
        ((ξ1 ^ 2 * (6 * B1_1 + 3 * (ξ1 - ξ2) * B2_1) - 3 * ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) +
          6 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 3) =
      hSharp ((-1 : K) / ξ2 + α0_2) ((-1 : K) * (-1 - 1) / ξ2 ^ 2 + 2 * (-1) * α0_2 / ξ2 + (α0_2 ^ 2 + α1_2))
        (((ξ2 - ξ1) * B0_2) / ξ2)
        ((ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) - 2 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 2)
        ((ξ2 ^ 2 * (6 * B1_2 + 3 * (ξ2 - ξ1) * B2_2) - 3 * ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) +
          6 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 3)) :
    v ξ1 = v ξ2 := by
  have ⟨h2, h3, _, _, _, _⟩ := val_primes_eq_one_at_pMod v hp
  have ⟨_, _, _, _, _, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have ha : v ((-24 : ℤ) : K) = 1 := by simp [h24]
  have hc : v ((-2 : ℤ) : K) = 1 := by simp [h2]
  exact lemma_3_3_a_double_pole_equal_depth v h2 h3 (by simp) (-24) 6 (-2)
    (fun X Y => by rw [qDoublePole_neg_one]; push_cast; ring)
    ha hc hξ1_ne hξ2_ne hdiff_ne hξ1_lt hξ2_lt
    hB0_1 hB1_1 hB2_1 hα0_1 hα1_1 hB0_2 hB1_2 hB2_2 hα0_2 hα1_2 heq_h

/-- **Lemma 3.3(a) Double-Pole Equal Depth (`γ = -1/2`) at `p = 1,000,003`:**
    All prime unit assumptions discharged from `v (pMod : K) < 1`. -/
theorem lemma_3_3_a_double_pole_equal_depth_mh_at_pMod (v : Valuation K Γ₀)
    (hp : v (pMod : K) < 1)
    {ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 B0_2 B1_2 B2_2 α0_2 α1_2 : K}
    (hξ1_ne : ξ1 ≠ 0) (hξ2_ne : ξ2 ≠ 0) (hdiff_ne : ξ1 ≠ ξ2)
    (hξ1_lt : v ξ1 < 1) (hξ2_lt : v ξ2 < 1)
    (hB0_1 : v B0_1 = 1) (hB1_1 : v B1_1 ≤ 1) (hB2_1 : v B2_1 ≤ 1)
    (hα0_1 : v α0_1 ≤ 1) (hα1_1 : v α1_1 ≤ 1)
    (hB0_2 : v B0_2 = 1) (hB1_2 : v B1_2 ≤ 1) (hB2_2 : v B2_2 ≤ 1)
    (hα0_2 : v α0_2 ≤ 1) (hα1_2 : v α1_2 ≤ 1)
    (heq_h :
      hSharp ((-(1 / 2 : K)) / ξ1 + α0_1) ((-(1 / 2 : K)) * (-(1 / 2) - 1) / ξ1 ^ 2 + 2 * (-(1 / 2)) * α0_1 / ξ1 + (α0_1 ^ 2 + α1_1))
        (((ξ1 - ξ2) * B0_1) / ξ1)
        ((ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) - 2 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 2)
        ((ξ1 ^ 2 * (6 * B1_1 + 3 * (ξ1 - ξ2) * B2_1) - 3 * ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) +
          6 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 3) =
      hSharp ((-(1 / 2 : K)) / ξ2 + α0_2) ((-(1 / 2 : K)) * (-(1 / 2) - 1) / ξ2 ^ 2 + 2 * (-(1 / 2)) * α0_2 / ξ2 + (α0_2 ^ 2 + α1_2))
        (((ξ2 - ξ1) * B0_2) / ξ2)
        ((ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) - 2 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 2)
        ((ξ2 ^ 2 * (6 * B1_2 + 3 * (ξ2 - ξ1) * B2_2) - 3 * ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) +
          6 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 3)) :
    v ξ1 = v ξ2 := by
  have ⟨h2, h3, _, _, _, _⟩ := val_primes_eq_one_at_pMod v hp
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have ⟨_, _, _, h9, _, _, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hγ : v (-(1 / 2 : K)) ≤ 1 := by
    rw [v.map_neg, v.map_div, v.map_one, h2, div_one]
  have ha : v ((-9 : ℤ) : K) = 1 := by simp [h9]
  have hc : v ((1 : ℤ) : K) = 1 := by simp
  exact lemma_3_3_a_double_pole_equal_depth v h2 h3 hγ (-9) (-12) 1
    (fun X Y => by rw [qDoublePole_neg_half h2ne]; push_cast; field_simp [h2ne]; ring)
    ha hc hξ1_ne hξ2_ne hdiff_ne hξ1_lt hξ2_lt
    hB0_1 hB1_1 hB2_1 hα0_1 hα1_1 hB0_2 hB1_2 hB2_2 hα0_2 hα1_2 heq_h

/-- **Lemma 3.3(b) Triple-Pole Depth (`γ = -1`) at `p = 1,000,003`:**
    All six prime unit assumptions `{2, 3, 5, 11, 17, 41}` discharged from `v (pMod : K) < 1`. -/
theorem lemma_3_3_b_triple_pole_depth_m1_at_pMod (v : Valuation K Γ₀)
    (hp : v (pMod : K) < 1)
    {x y z b0_y b1_y b2_y α0_y α1_y b0_z b1_z b2_z α0_z α1_z : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hxy : y ≠ x) (hyz : y ≠ z) (hzx : z ≠ x)
    (hvx : v x < 1) (hvy : v y < 1) (hvz : v z < 1)
    (hb0_y : v b0_y = 1) (hb1_y : v b1_y ≤ 1) (hb2_y : v b2_y ≤ 1)
    (hα0_y : v α0_y ≤ 1) (hα1_y : v α1_y ≤ 1)
    (hb0_z : v b0_z = 1) (hb1_z : v b1_z ≤ 1) (hb2_z : v b2_z ≤ 1)
    (hα0_z : v α0_z ≤ 1) (hα1_z : v α1_z ≤ 1) :
    let cy := (y - x) * (y - z)
    let sy := 2 * y - x - z
    let P2y := b0_y * cy
    let P3y := y * (2 * (b0_y * sy + b1_y * cy)) - 2 * P2y
    let P4y := y ^ 2 * (6 * (b0_y + b1_y * sy + b2_y * cy)) - 3 * y * (2 * (b0_y * sy + b1_y * cy)) + 6 * P2y
    let h_y := hSharp (-1 / y + α0_y) (2 / y ^ 2 - 2 * α0_y / y + (α0_y ^ 2 + α1_y))
      (P2y / y) (P3y / y ^ 2) (P4y / y ^ 3)
    let cz := (z - x) * (z - y)
    let sz := 2 * z - x - y
    let P2z := b0_z * cz
    let P3z := z * (2 * (b0_z * sz + b1_z * cz)) - 2 * P2z
    let P4z := z ^ 2 * (6 * (b0_z + b1_z * sz + b2_z * cz)) - 3 * z * (2 * (b0_z * sz + b1_z * cz)) + 6 * P2z
    let h_z := hSharp (-1 / z + α0_z) (2 / z ^ 2 - 2 * α0_z / z + (α0_z ^ 2 + α1_z))
      (P2z / z) (P3z / z ^ 2) (P4z / z ^ 3)
    v h_y ≤ 1 → v h_z ≤ 1 → v x = v y ∧ v y = v z := by
  have ⟨h2, h3, h5, h11, h17, h41⟩ := val_primes_eq_one_at_pMod v hp
  exact lemma_3_3_b_triple_pole_depth_m1 v h2 h3 h5 h11 h17 h41
    hx0 hy0 hz0 hxy hyz hzx hvx hvy hvz
    hb0_y hb1_y hb2_y hα0_y hα1_y hb0_z hb1_z hb2_z hα0_z hα1_z

/-- **Lemma 3.3(b) Triple-Pole Depth (`γ = -1/2`) at `p = 1,000,003`:**
    All four prime unit assumptions `{2, 3, 5, 41}` discharged from `v (pMod : K) < 1`. -/
theorem lemma_3_3_b_triple_pole_depth_mh_at_pMod (v : Valuation K Γ₀)
    (hp : v (pMod : K) < 1)
    {x y z b0_y b1_y b2_y α0_y α1_y b0_z b1_z b2_z α0_z α1_z : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hxy : y ≠ x) (hyz : y ≠ z) (hzx : z ≠ x)
    (hvx : v x < 1) (hvy : v y < 1) (hvz : v z < 1)
    (hb0_y : v b0_y = 1) (hb1_y : v b1_y ≤ 1) (hb2_y : v b2_y ≤ 1)
    (hα0_y : v α0_y ≤ 1) (hα1_y : v α1_y ≤ 1)
    (hb0_z : v b0_z = 1) (hb1_z : v b1_z ≤ 1) (hb2_z : v b2_z ≤ 1)
    (hα0_z : v α0_z ≤ 1) (hα1_z : v α1_z ≤ 1) :
    let cy := (y - x) * (y - z)
    let sy := 2 * y - x - z
    let P2y := b0_y * cy
    let P3y := y * (2 * (b0_y * sy + b1_y * cy)) - 2 * P2y
    let P4y := y ^ 2 * (6 * (b0_y + b1_y * sy + b2_y * cy)) - 3 * y * (2 * (b0_y * sy + b1_y * cy)) + 6 * P2y
    let h_y := hSharp (-(1 / 2) / y + α0_y) ((3 / 4) / y ^ 2 - α0_y / y + (α0_y ^ 2 + α1_y))
      (P2y / y) (P3y / y ^ 2) (P4y / y ^ 3)
    let cz := (z - x) * (z - y)
    let sz := 2 * z - x - y
    let P2z := b0_z * cz
    let P3z := z * (2 * (b0_z * sz + b1_z * cz)) - 2 * P2z
    let P4z := z ^ 2 * (6 * (b0_z + b1_z * sz + b2_z * cz)) - 3 * z * (2 * (b0_z * sz + b1_z * cz)) + 6 * P2z
    let h_z := hSharp (-(1 / 2) / z + α0_z) ((3 / 4) / z ^ 2 - α0_z / z + (α0_z ^ 2 + α1_z))
      (P2z / z) (P3z / z ^ 2) (P4z / z ^ 3)
    v h_y ≤ 1 → v h_z ≤ 1 → v x = v y ∧ v y = v z := by
  have ⟨h2, h3, h5, _, _, h41⟩ := val_primes_eq_one_at_pMod v hp
  exact lemma_3_3_b_triple_pole_depth_mh v h2 h3 h5 h41
    hx0 hy0 hz0 hxy hyz hzx hvx hvy hvz
    hb0_y hb1_y hb2_y hα0_y hα1_y hb0_z hb1_z hb2_z hα0_z hα1_z

end DischargedPaper4LemmasAtPMod

end LocalClusterZModBridge

#print axioms LocalClusterZModBridge.valuation_eq_one_of_bezout_lt_one
#print axioms LocalClusterZModBridge.valuation_eq_one_of_bezout_nat_lt_one
#print axioms LocalClusterZModBridge.valuation_eq_one_of_isUnit_zmod
#print axioms LocalClusterZModBridge.val_primes_eq_one_at_pMod
#print axioms LocalClusterZModBridge.val_leading_coeffs_eq_one_at_pMod
#print axioms LocalClusterZModBridge.val_all_seven_paper4_constants_eq_one_at_pMod
#print axioms LocalClusterZModBridge.lemma_3_2_L1_integral_at_pMod
#print axioms LocalClusterZModBridge.lemma_3_2_L2_congruences_and_separation_at_pMod
#print axioms LocalClusterZModBridge.lemma_3_2_L4_not_both_integral_neg_one_at_pMod
#print axioms LocalClusterZModBridge.lemma_3_2_L4_not_both_integral_neg_half_at_pMod
#print axioms LocalClusterZModBridge.lemma_3_3_a_double_pole_equal_depth_m1_at_pMod
#print axioms LocalClusterZModBridge.lemma_3_3_a_double_pole_equal_depth_mh_at_pMod
#print axioms LocalClusterZModBridge.lemma_3_3_b_triple_pole_depth_m1_at_pMod
#print axioms LocalClusterZModBridge.lemma_3_3_b_triple_pole_depth_mh_at_pMod
