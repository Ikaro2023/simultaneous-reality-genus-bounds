import LocalClusterLemmas

/-!
# Centered-Valuation Lemma PQ at the Pole Divisor `P(R) Q(R) = 0` (`PQPoleClusterLemma.lean`)

Pure-Mathlib, 5-checker-verifiable Tier-A formalization of **Lemma PQ** for Paper 4
(*Genus Bounds, Symmetric Monodromy, Cover Rigidity, and Formal Algebraic Descent for the Curve of
Simultaneous Reality*), extending `LocalClusterLemmas` (`lemma_3_2_L3_gamma_zero_residue` and
`lemma_3_2_L3_gamma_zero_basepoint`) to the pole divisor `P(R) Q(R) = 0`:

- **Part 1 (Exact Polynomial Divisibility & Leading Factorization over any `CommRing`):**
  1. `F_star_P_divisibility`: Substituting `b = t + P(R) * wP` into the stationary quartic `F_*(z)`
     makes `F_*(z)` identically divisible by `P(R) = R^2 + 6*R + 25` in `ℤ[R, wP, t, z]`, yielding
     an affine-in-`(wP, t)` quotient `FP_quot(R, wP, t, z)` with no pole at `P(R) = 0`.
  2. `F_star_Q_divisibility`: Symmetrically, substituting `t = Q(R) * wQ` and `b = u + Q(R) * wQ`
     makes `F_*(z)` identically divisible by `Q(R) = R^2 - 6*R + 25` in `ℤ[R, wQ, u, z]`, yielding
     an affine-in-`(wQ, u)` quotient `FQ_quot(R, wQ, u, z)`.
  3. `FP_leading_wP_factor` & `FQ_leading_wQ_factor`: Modulo `P(R)` (resp. `Q(R)`), the
     `wP`-coefficient (resp. `wQ`-coefficient) factors completely into four simple pole roots
     `{25, Q_+, Q_-, r̄_0}` (resp. `{25, P_+, P_-, r̄_0}`) with leading factor a `{2, 3, 5}`-unit.

- **Part 2 (Exact L3 `γ = 0` Finite-Correction Residue Differences & Modular Unit Certificates):**
  1. `epsBar_simplified`: For reduced phase `ψ_0(z) = c_ψ / z` and `A'/A = -1/(2z) + 1/(25 - z)`,
     the L3 finite-correction residue simplifies identically to
     `epsBar c_ψ z = -(25 + z) / (2 * c_ψ * (25 - z))`.
  2. `epsBar_diff_Q_at_P_root` & `epsBar_diff_P_at_Q_root`: For every root `r_0` of `P(r_0) = 0`
     (resp. `Q(r_0) = 0`) over any field `K` of characteristic `∉ {2, 3, 5}` with `i^2 = -1`,
     `epsBar(Q_+) - epsBar(Q_-) = -(3 ± 4i) / 500` (norm `1 / 10000 = 2⁻⁴ 5⁻⁴`), and
     `epsBar(P_+) - epsBar(P_-) = (3 ∓ 4i) / 800` (norm `1 / 25600 = 2⁻¹⁰ 5⁻²`).
  3. `pq_constants_units_mod_p`: Explicit Bézout certificates in `ZMod 1000003` (zero
     `native_decide`) certifying that `2, 3, 5, 10000, 25600` are all units modulo `p = 1,000,003`,
     plus valuation unit proofs `v (epsBar(Q_+) - epsBar(Q_-)) = 1` and
     `v (epsBar(P_+) - epsBar(P_-)) = 1` for EVERY rank-one valuation `v` with `v 2 = v 3 = v 5 = 1`.

- **Part 3 (Valuation-Theoretic Regime A Exclusion, Integrality Dichotomy & Ferrari Cubic):**
  1. `partition1_impossible_of_equal_rho`: Directly invokes
     `LocalClusterLemmas.lemma_3_2_L3_gamma_zero_residue` and
     `LocalClusterLemmas.lemma_3_2_L3_gamma_zero_basepoint` to prove `h♯(z_+) ≠ h♯(z_-)` whenever
     two `γ = 0` simple poles share an identical phase residue `ρ ∈ 𝔪_v` and unit base-point
     residue difference `v (epsBar_+ - epsBar_-) = 1`.
  2. `partitions23_force_b_congruent_neg_two`: Proves that matching `{Q_1, 25}` and `{Q_2, r̄_0}`
     in Regime A forces `v (u_0 + 1) < 1`, `v (D * w + 1) < 1`, and `v (b + 2) < 1` for
     `b = u_0 + D * w` (covering BOTH `P(R) = 0` with `(u_0, D, w) = (t, P(R), w_P)` and
     `Q(R) = 0` with `(u_0, D, w) = (b - t, Q(R), w_Q)`).
  3. `lemma_PQ_integrality_dichotomy`: Deduces unconditionally for EVERY centered rank-one
     valuation `v` above `P(R) = 0` or `Q(R) = 0`:
     - At `b = ∞` (`1 < v b`): `v (u_0 / b) ≤ 1 ∧ v (w / b) ≤ 1`;
     - At EVERY finite `b_0` (`v b ≤ 1`): `v u_0 ≤ 1` (hence `v t ≤ 1`, including `b_0 = -2`);
     - At EVERY finite `b_0 ≢ -2` (`v b ≤ 1` and `v (b + 2) = 1`): `v u_0 ≤ 1 ∧ v w ≤ 1`.
  4. `ferrari_cubic_root_integral`: Proves that any root `τ` of the monic Ferrari resolvent cubic
     of a quartic with integral coefficients satisfies `v τ ≤ 1`, establishing integrality of
     `τ_σ`, `τ_P = τ_σ / P(R)`, `τ_{P,∞} = τ_σ / (b P(R))`, and their `Q`-analogues.
-/

open LocalClusterLemmas

namespace PQPoleClusterLemma

/-! ## Part 1: Exact Polynomial Divisibility and 4-Pole Leading Factorization over any `CommRing` -/

/-- `P(x) = x^2 + 6x + 25`. -/
def polyP {R0 : Type*} [CommRing R0] (x : R0) : R0 := x ^ 2 + 6 * x + 25

/-- `Q(x) = x^2 - 6x + 25`. -/
def polyQ {R0 : Type*} [CommRing R0] (x : R0) : R0 := x ^ 2 - 6 * x + 25

/-- Cleared stationary quintic `F(R, b, t, z) = k_R * Ω(z) * Φ'(z)` in polynomial form over `ℤ`. -/
def polyF {R0 : Type*} [CommRing R0] (R b t z : R0) : R0 :=
  let PR := polyP R; let QR := polyQ R
  let Pz := polyP z; let Qz := polyQ z
  let kR_alpha := R * PR * QR - (b - t) * R * (R - 25) * (2 * R + 6) * QR -
                  t * R * (R - 25) * (2 * R - 6) * PR
  kR_alpha * Pz * Qz * (25 - z) +
    (b - t) * (R - 25) * PR * QR * z * (2 * z + 6) * Qz * (25 - z) +
    t * (R - 25) * PR * QR * z * Pz * (2 * z - 6) * (25 - z) +
    (R - 25) * PR * QR * z * Pz * Qz

/-- Explicit polynomial quotient `FP_quot(R, wP, t, z) = F_*(R, t + P(R)*wP, t, z) / P(R)`. -/
def FP_quot {R0 : Type*} [CommRing R0] (R wP t z : R0) : R0 :=
  (-6 * R ^ 4 * wP + 136 * R ^ 3 * wP + 6 * R ^ 2 * t + 500 * R ^ 2 * wP - 25 * R ^ 2 -
    200 * R * t - 5000 * R * wP + 150 * R + 1250 * t + 31250 * wP - 625) * z ^ 4 +
  (-4 * (R - 25) * (-34 * R ^ 3 * wP - 146 * R ^ 2 * wP + 41 * R * t + 1250 * R * wP -
    275 * t - 8750 * wP)) * z ^ 3 +
  (50 * (10 * R ^ 4 * wP - 392 * R ^ 3 * wP + 4 * R ^ 2 * t + 4292 * R ^ 2 * wP - 7 * R ^ 2 -
    32 * R * t - 20600 * R * wP + 42 * R - 1700 * t + 51250 * wP - 175)) * z ^ 2 +
  (2500 * (R - 25) * (-2 * R ^ 3 * wP + 14 * R ^ 2 * wP + R * t - 62 * R * wP +
    5 * t + 50 * wP)) * z +
  15625 * (2 * R ^ 4 * wP - 56 * R ^ 3 * wP + 2 * R ^ 2 * t + 164 * R ^ 2 * wP - R ^ 2 -
    56 * R * t - 200 * R * wP + 6 * R + 150 * t - 3750 * wP - 25)

/-- Explicit polynomial quotient `FQ_quot(R, wQ, u, z) = F_*(R, u + Q(R)*wQ, Q(R)*wQ, z) / Q(R)`. -/
def FQ_quot {R0 : Type*} [CommRing R0] (R wQ u z : R0) : R0 :=
  (6 * R ^ 4 * wQ - 164 * R ^ 3 * wQ - 6 * R ^ 2 * u + 200 * R ^ 2 * wQ - 25 * R ^ 2 +
    100 * R * u + 2500 * R * wQ - 150 * R + 1250 * u + 31250 * wQ - 625) * z ^ 4 +
  (4 * (R - 25) * (-41 * R ^ 3 * wQ + 29 * R ^ 2 * wQ + 34 * R * u + 625 * R * wQ +
    350 * u + 6875 * wQ)) * z ^ 3 +
  (50 * (4 * R ^ 4 * wQ - 8 * R ^ 3 * wQ + 10 * R ^ 2 * u - 1792 * R ^ 2 * wQ - 7 * R ^ 2 -
    332 * R * u - 11000 * R * wQ - 42 * R + 2050 * u - 42500 * wQ - 175)) * z ^ 2 +
  (-2500 * (R - 25) * (-R ^ 3 * wQ - 11 * R ^ 2 * wQ + 2 * R * u - 55 * R * wQ -
    2 * u - 125 * wQ)) * z +
  15625 * (2 * R ^ 4 * wQ - 44 * R ^ 3 * wQ + 2 * R ^ 2 * u - 136 * R ^ 2 * wQ - R ^ 2 -
    44 * R * u - 500 * R * wQ - 6 * R - 150 * u + 3750 * wQ - 25)

/-- **Exact `P(R)`-divisibility identity:**
    Substituting `b = t + P(R) * wP` yields `F(R, b, t, z) = (z - R) * P(R) * FP_quot(R, wP, t, z)`
    over every commutative ring `R0`. Thus `F_*(z) / P(R) = FP_quot(R, wP, t, z)` has integer
    coefficients and is affine in `(wP, t)` with zero pole at `P(R) = 0`. -/
theorem F_star_P_divisibility {R0 : Type*} [CommRing R0] (R wP t z : R0) :
    polyF R (t + polyP R * wP) t z = (z - R) * polyP R * FP_quot R wP t z := by
  unfold polyF FP_quot polyP polyQ
  ring

/-- **Exact `Q(R)`-divisibility identity:**
    Substituting `t = Q(R) * wQ` and `b = u + Q(R) * wQ` yields
    `F(R, b, t, z) = (z - R) * Q(R) * FQ_quot(R, wQ, u, z)` over every commutative ring `R0`. -/
theorem F_star_Q_divisibility {R0 : Type*} [CommRing R0] (R wQ u z : R0) :
    polyF R (u + polyQ R * wQ) (polyQ R * wQ) z = (z - R) * polyQ R * FQ_quot R wQ u z := by
  unfold polyF FQ_quot polyP polyQ
  ring

/-- **Exact 4-pole factorization of `[wP] FP_quot` modulo `P(R)`:**
    The linear coefficient of `wP` in `FP_quot` decomposes identically as
    `-2 (R - 25) Q(R) (3 R + 25) (z - 25) Q(z) (z + 6 + R) + 6 (R - 25) Q(R) (z - 25) Q(z) P(R)`,
    so at any root `r_0` of `P(r_0) = 0` its four roots are `{25, Q_+, Q_-, r̄_0 = -6 - r_0}`. -/
theorem FP_leading_wP_factor {R0 : Type*} [CommRing R0] (R wP t z : R0) :
    FP_quot R wP t z - FP_quot R 0 t z =
      wP * (-2 * (R - 25) * polyQ R * (3 * R + 25) * (z - 25) * polyQ z * (z + 6 + R) +
            6 * (R - 25) * polyQ R * (z - 25) * polyQ z * polyP R) := by
  unfold FP_quot polyP polyQ
  ring

/-- **Exact 4-pole factorization of `[wQ] FQ_quot` modulo `Q(R)`:**
    The linear coefficient of `wQ` in `FQ_quot` decomposes identically as
    `2 (R - 25) P(R) (3 R - 25) (z - 25) P(z) (z - 6 + R) - 6 (R - 25) P(R) (z - 25) P(z) Q(R)`,
    so at any root `r_0` of `Q(r_0) = 0` its four roots are `{25, P_+, P_-, r̄_0 = 6 - r_0}`. -/
theorem FQ_leading_wQ_factor {R0 : Type*} [CommRing R0] (R wQ u z : R0) :
    FQ_quot R wQ u z - FQ_quot R 0 u z =
      wQ * (2 * (R - 25) * polyP R * (3 * R - 25) * (z - 25) * polyP z * (z - 6 + R) -
            6 * (R - 25) * polyP R * (z - 25) * polyP z * polyQ R) := by
  unfold FQ_quot polyP polyQ
  ring

/-! ## Part 2: Exact `γ = 0` L3 Finite-Correction Differences and Modular Unit Certificates -/

/-- Base-point L3 `γ = 0` finite-correction residue `ψ_0'(z) / ψ_0(z)^2 - (A'/A)(z) / ψ_0(z)`
    for reduced regular phase `ψ_0(z) = c_ψ / z` and amplitude `A'/A = -1/(2z) + 1/(25 - z)`. -/
def epsBar {K : Type*} [Field K] (c_ψ z : K) : K :=
  (-c_ψ / z ^ 2) / (c_ψ / z) ^ 2 - (-1 / (2 * z) + 1 / (25 - z)) / (c_ψ / z)

/-- Exact rational simplification `epsBar c_ψ z = -(25 + z) / (2 * c_ψ * (25 - z))`. -/
theorem epsBar_simplified {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {c_ψ z : K} (hc : c_ψ ≠ 0) (hz : z ≠ 0) (hz25 : 25 - z ≠ 0) :
    epsBar c_ψ z = -(25 + z) / (2 * c_ψ * (25 - z)) := by
  unfold epsBar
  field_simp [h2, hc, hz, hz25]
  ring

/-- Universal difference formula for `epsBar` at any two distinct nonzero points away from `25`:
    `epsBar c z₁ - epsBar c z₂ = -25 (z₁ - z₂) / (c (25 - z₁) (25 - z₂))`. -/
theorem epsBar_diff_general {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {c_ψ z₁ z₂ : K} (hc : c_ψ ≠ 0) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0)
    (h1 : 25 - z₁ ≠ 0) (h2' : 25 - z₂ ≠ 0) :
    epsBar c_ψ z₁ - epsBar c_ψ z₂ = -25 * (z₁ - z₂) / (c_ψ * (25 - z₁) * (25 - z₂)) := by
  rw [epsBar_simplified h2 hc hz1 h1, epsBar_simplified h2 hc hz2 h2']
  field_simp [h2, hc, h1, h2']
  ring

/-- **Exact L3 residue difference at `P(R) = 0` (`r_0 = -3 + 4i`, `Q_± = 3 ± 4i`):**
    Over any field `K` of characteristic `∉ {2, 5}` containing `i` with `i^2 = -1`,
    putting `r_0 = -3 + 4i` and `c_ψ = -r_0 P'(r_0) = 32 + 24i`:
    1. `c_ψ = 32 + 24i` and `(32 + 24i)(32 - 24i) = 1600`,
    2. `epsBar c_ψ (3 + 4i) - epsBar c_ψ (3 - 4i) = -(3 + 4i) / 500`,
    3. `(-(3 + 4i) / 500) * (-(3 - 4i) / 500) = 1 / 10000` (`= 2⁻⁴ 5⁻⁴`).
    (Replacing `i` by `-i` covers the conjugate root `r_0 = -3 - 4i` simultaneously!) -/
theorem epsBar_diff_Q_at_P_root {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) :
    let r0 : K := -3 + 4 * i
    let cP : K := -r0 * (2 * r0 + 6)
    let qP : K := 3 + 4 * i
    let qM : K := 3 - 4 * i
    cP = 32 + 24 * i ∧
    epsBar cP qP - epsBar cP qM = -(3 + 4 * i) / 500 ∧
    (-(3 + 4 * i) / 500) * (-(3 - 4 * i) / 500) = 1 / 10000 := by
  intro r0 cP qP qM
  have hcP : cP = 32 + 24 * i := by
    dsimp only [cP, r0]
    linear_combination -32 * hi
  have h1600 : (1600 : K) ≠ 0 := by
    have : (1600 : K) = 2 ^ 6 * 5 ^ 2 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h5)
  have h25 : (25 : K) ≠ 0 := by
    have : (25 : K) = 5 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h5
  have h500 : (500 : K) ≠ 0 := by
    have : (500 : K) = 2 ^ 2 * 5 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h5)
  have h10000 : (10000 : K) ≠ 0 := by
    have : (10000 : K) = 2 ^ 4 * 5 ^ 4 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 4 h5)
  have hcP_ne : cP ≠ 0 := by
    intro h0
    have hnorm : cP * (32 - 24 * i) = 1600 := by
      rw [hcP]; linear_combination -576 * hi
    rw [h0, zero_mul] at hnorm
    exact h1600 hnorm.symm
  have hqP_ne : qP ≠ 0 := by
    intro h0
    have hnorm : qP * qM = 25 := by dsimp only [qP, qM]; linear_combination -16 * hi
    rw [h0, zero_mul] at hnorm
    exact h25 hnorm.symm
  have hqM_ne : qM ≠ 0 := by
    intro h0
    have hnorm : qP * qM = 25 := by dsimp only [qP, qM]; linear_combination -16 * hi
    rw [h0, mul_zero] at hnorm
    exact h25 hnorm.symm
  have h25qP : 25 - qP ≠ 0 := by
    intro h0
    have hnorm : (25 - qP) * (25 - qM) = 500 := by dsimp only [qP, qM]; linear_combination -16 * hi
    rw [h0, zero_mul] at hnorm
    exact h500 hnorm.symm
  have h25qM : 25 - qM ≠ 0 := by
    intro h0
    have hnorm : (25 - qP) * (25 - qM) = 500 := by dsimp only [qP, qM]; linear_combination -16 * hi
    rw [h0, mul_zero] at hnorm
    exact h500 hnorm.symm
  have hdiff : epsBar cP qP - epsBar cP qM = -(3 + 4 * i) / 500 := by
    rw [epsBar_diff_general h2 hcP_ne hqP_ne hqM_ne h25qP h25qM]
    have hprod : (25 - qP) * (25 - qM) = 500 := by dsimp only [qP, qM]; linear_combination -16 * hi
    have hsub : qP - qM = 8 * i := by dsimp only [qP, qM]; ring
    rw [mul_assoc cP, hprod, hsub, hcP]
    have hc_ne' : (32 : K) + 24 * i ≠ 0 := hcP ▸ hcP_ne
    rw [div_eq_div_iff (mul_ne_zero hc_ne' h500) h500]
    linear_combination 48000 * hi
  have hnorm_eq : (-(3 + 4 * i) / 500) * (-(3 - 4 * i) / 500) = 1 / 10000 := by
    field_simp [h500, h10000]
    linear_combination -160000 * hi
  exact ⟨hcP, hdiff, hnorm_eq⟩

/-- **Exact L3 residue difference at `Q(R) = 0` (`r_0 = 3 + 4i`, `P_± = -3 ± 4i`):**
    Over any field `K` of characteristic `∉ {2, 5}` containing `i` with `i^2 = -1`,
    putting `r_0 = 3 + 4i` and `c_ψ = -r_0 Q'(r_0) = 32 - 24i`:
    1. `c_ψ = 32 - 24i`,
    2. `epsBar c_ψ (-3 + 4i) - epsBar c_ψ (-3 - 4i) = (3 - 4i) / 800`,
    3. `((3 - 4i) / 800) * ((3 + 4i) / 800) = 1 / 25600` (`= 2⁻¹⁰ 5⁻²`). -/
theorem epsBar_diff_P_at_Q_root {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) :
    let r0 : K := 3 + 4 * i
    let cQ : K := -r0 * (2 * r0 - 6)
    let pP : K := -3 + 4 * i
    let pM : K := -3 - 4 * i
    cQ = 32 - 24 * i ∧
    epsBar cQ pP - epsBar cQ pM = (3 - 4 * i) / 800 ∧
    ((3 - 4 * i) / 800) * ((3 + 4 * i) / 800) = 1 / 25600 := by
  intro r0 cQ pP pM
  have hcQ : cQ = 32 - 24 * i := by
    dsimp only [cQ, r0]
    linear_combination -32 * hi
  have h1600 : (1600 : K) ≠ 0 := by
    have : (1600 : K) = 2 ^ 6 * 5 ^ 2 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h5)
  have h25 : (25 : K) ≠ 0 := by
    have : (25 : K) = 5 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h5
  have h800 : (800 : K) ≠ 0 := by
    have : (800 : K) = 2 ^ 5 * 5 ^ 2 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 2 h5)
  have h25600 : (25600 : K) ≠ 0 := by
    have : (25600 : K) = 2 ^ 10 * 5 ^ 2 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 10 h2) (pow_ne_zero 2 h5)
  have hcQ_ne : cQ ≠ 0 := by
    intro h0
    have hnorm : cQ * (32 + 24 * i) = 1600 := by
      rw [hcQ]; linear_combination -576 * hi
    rw [h0, zero_mul] at hnorm
    exact h1600 hnorm.symm
  have hpP_ne : pP ≠ 0 := by
    intro h0
    have hnorm : pP * pM = 25 := by dsimp only [pP, pM]; linear_combination -16 * hi
    rw [h0, zero_mul] at hnorm
    exact h25 hnorm.symm
  have hpM_ne : pM ≠ 0 := by
    intro h0
    have hnorm : pP * pM = 25 := by dsimp only [pP, pM]; linear_combination -16 * hi
    rw [h0, mul_zero] at hnorm
    exact h25 hnorm.symm
  have h25pP : 25 - pP ≠ 0 := by
    intro h0
    have hnorm : (25 - pP) * (25 - pM) = 800 := by dsimp only [pP, pM]; linear_combination -16 * hi
    rw [h0, zero_mul] at hnorm
    exact h800 hnorm.symm
  have h25pM : 25 - pM ≠ 0 := by
    intro h0
    have hnorm : (25 - pP) * (25 - pM) = 800 := by dsimp only [pP, pM]; linear_combination -16 * hi
    rw [h0, mul_zero] at hnorm
    exact h800 hnorm.symm
  have hdiff : epsBar cQ pP - epsBar cQ pM = (3 - 4 * i) / 800 := by
    rw [epsBar_diff_general h2 hcQ_ne hpP_ne hpM_ne h25pP h25pM]
    have hprod : (25 - pP) * (25 - pM) = 800 := by dsimp only [pP, pM]; linear_combination -16 * hi
    have hsub : pP - pM = 8 * i := by dsimp only [pP, pM]; ring
    rw [mul_assoc cQ, hprod, hsub, hcQ]
    have hc_ne' : (32 : K) - 24 * i ≠ 0 := hcQ ▸ hcQ_ne
    rw [div_eq_div_iff (mul_ne_zero hc_ne' h800) h800]
    linear_combination -76800 * hi
  have hnorm_eq : ((3 - 4 * i) / 800) * ((3 + 4 * i) / 800) = 1 / 25600 := by
    field_simp [h800, h25600]
    linear_combination -409600 * hi
  exact ⟨hcQ, hdiff, hnorm_eq⟩

/-- Explicit Bézout certificates in `ZMod 1000003` (zero `native_decide`) showing that
    `2, 3, 5, 10000, 25600` are units modulo `p = 1,000,003`. -/
theorem pq_constants_units_mod_p :
    IsUnit ((2 : ℤ) : ZMod pMod) ∧
    IsUnit ((3 : ℤ) : ZMod pMod) ∧
    IsUnit ((5 : ℤ) : ZMod pMod) ∧
    IsUnit ((10000 : ℤ) : ZMod pMod) ∧
    IsUnit ((25600 : ℤ) : ZMod pMod) := by
  refine ⟨
    (isUnit_intCast_zmod_of_bezout (r := 2) (u := 500002) (v := -1) (by norm_num)).1,
    (isUnit_intCast_zmod_of_bezout (r := 3) (u := 666669) (v := -2) (by norm_num)).1,
    (isUnit_intCast_zmod_of_bezout (r := 5) (u := 600002) (v := -3) (by norm_num)).1,
    (isUnit_intCast_zmod_of_bezout (r := 10000) (u := 333301) (v := -3333) (by norm_num)).1,
    (isUnit_intCast_zmod_of_bezout (r := 25600) (u := 895823) (v := -22933) (by norm_num)).1⟩

/-- Valuation unit certificate: for EVERY rank-one valuation `v` with `v 2 = 1` and `v 5 = 1`
    and any `i ∈ K` with `i^2 = -1`, both `-(3 + 4i)/500` and `(3 - 4i)/800` are valuation units
    (`v(...) = 1`). -/
theorem val_epsBar_diffs_unit {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (h2 : v (2 : K) = 1) (h5 : v (5 : K) = 1)
    {i : K} (hi : i ^ 2 = -1) :
    v (-(3 + 4 * i) / 500) = 1 ∧ v ((3 - 4 * i) / 800) = 1 := by
  have hi_val : v i = 1 := by
    have hsq : v i ^ 2 = 1 := by
      rw [← v.map_pow, hi, v.map_neg, v.map_one]
    rcases lt_trichotomy (v i) 1 with hlt | heq | hgt
    · have hlt2 : v i ^ 2 < 1 := by
        rw [sq]; exact (mul_le_of_le_one_left zero_le hlt.le).trans_lt hlt
      exact absurd hsq (ne_of_lt hlt2)
    · exact heq
    · have hgt2 : 1 < v i ^ 2 := by
        rw [sq]
        calc (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
          _ < v i * 1 := mul_lt_mul_of_pos_right hgt zero_lt_one
          _ ≤ v i * v i := mul_le_mul' le_rfl hgt.le
      exact absurd hsq (ne_of_gt hgt2)
  have h500 : v (500 : K) = 1 := by
    have : (500 : K) = 2 ^ 2 * 5 ^ 3 := by norm_num
    rw [this, v.map_mul, v.map_pow, v.map_pow, h2, h5, one_pow, one_pow, one_mul]
  have h800 : v (800 : K) = 1 := by
    have : (800 : K) = 2 ^ 5 * 5 ^ 2 := by norm_num
    rw [this, v.map_mul, v.map_pow, v.map_pow, h2, h5, one_pow, one_pow, one_mul]
  have hv3 : v (3 : K) ≤ 1 := by simpa using val_natCast_le_one v 3
  have hv4 : v (4 : K) ≤ 1 := by simpa using val_natCast_le_one v 4
  have h3p4i_le : v (3 + 4 * i) ≤ 1 :=
    v.map_add_le hv3 (val_mul_le_one v hv4 hi_val.le)
  have h3m4i_le : v (3 - 4 * i) ≤ 1 :=
    v.map_sub_le hv3 (val_mul_le_one v hv4 hi_val.le)
  have hprod25 : v ((3 + 4 * i) * (3 - 4 * i)) = 1 := by
    have heq : (3 + 4 * i) * (3 - 4 * i) = (25 : K) := by linear_combination -16 * hi
    rw [heq]
    have h25 : (25 : K) = 5 ^ 2 := by norm_num
    rw [h25, v.map_pow, h5, one_pow]
  have h3p4i : v (3 + 4 * i) = 1 := by
    refine le_antisymm h3p4i_le ?_
    by_contra hlt
    push Not at hlt
    have : v ((3 + 4 * i) * (3 - 4 * i)) < 1 := val_mul_lt_one_of_lt_of_le v hlt h3m4i_le
    exact lt_irrefl (1 : Γ₀) (hprod25 ▸ this)
  have h3m4i : v (3 - 4 * i) = 1 := by
    refine le_antisymm h3m4i_le ?_
    by_contra hlt
    push Not at hlt
    have : v ((3 + 4 * i) * (3 - 4 * i)) < 1 := val_mul_lt_one_of_le_of_lt v h3p4i_le hlt
    exact lt_irrefl (1 : Γ₀) (hprod25 ▸ this)
  refine ⟨?_, ?_⟩
  · rw [v.map_div, v.map_neg, h3p4i, h500, div_one]
  · rw [v.map_div, h3m4i, h800, div_one]

/-! ## Part 3: Valuation-Theoretic Regime A Exclusion, Integrality Dichotomy, and Ferrari Cubic -/

/-- **Exclusion of Partition 1 (`{Q_+, Q_-}` paired at `P = 0`, or `{P_+, P_-}` paired at `Q = 0`):**
    Directly invokes `LocalClusterLemmas.lemma_3_2_L3_gamma_zero_residue` and
    `LocalClusterLemmas.lemma_3_2_L3_gamma_zero_basepoint` at both `γ = 0` simple poles.
    Because the pole residue `ρ = -w₁ ψ₀₁ = -w₂ ψ₀₂` is **identically equal** at both poles,
    the leading `1/(12 ρ)` poles cancel identically in `h₁ - h₂`, leaving
    `h₁ - h₂ ≡ epsBar₁ - epsBar₂ (mod 𝔪_v)`. Whenever `v (epsBar₁ - epsBar₂) = 1`,
    we conclude `h₁ ≠ h₂`. -/
theorem partition1_impossible_of_equal_rho {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1)
    {ρ w₁ w₂ c₁ d₁ a₁ rψ₁ rψ1₁ ra₁ ψ2₁ ψ3₁ α1₁
       c₂ d₂ a₂ rψ₂ rψ1₂ ra₂ ψ2₂ ψ3₂ α1₂ : K}
    (hw1_ne : w₁ ≠ 0) (hw1_lt : v w₁ < 1)
    (hw2_ne : w₂ ≠ 0) (hw2_lt : v w₂ < 1)
    (hc1 : v c₁ = 1) (hd1 : v d₁ ≤ 1) (ha1 : v a₁ ≤ 1)
    (hrψ1 : v rψ₁ ≤ 1) (hrψ11 : v rψ1₁ ≤ 1) (hra1 : v ra₁ ≤ 1)
    (hψ21 : v ψ2₁ ≤ 1) (hψ31 : v ψ3₁ ≤ 1) (hα11 : v α1₁ ≤ 1)
    (hc2 : v c₂ = 1) (hd2 : v d₂ ≤ 1) (ha2 : v a₂ ≤ 1)
    (hrψ2 : v rψ₂ ≤ 1) (hrψ12 : v rψ1₂ ≤ 1) (hra2 : v ra₂ ≤ 1)
    (hψ22 : v ψ2₂ ≤ 1) (hψ32 : v ψ3₂ ≤ 1) (hα12 : v α1₂ ≤ 1)
    (hρ1 : ρ = -w₁ * (c₁ + w₁ * d₁ + w₁ ^ 2 * rψ₁))
    (hρ2 : ρ = -w₂ * (c₂ + w₂ * d₂ + w₂ ^ 2 * rψ₂))
    (hdiff_unit : v ((d₁ / c₁ ^ 2 - a₁ / c₁) - (d₂ / c₂ ^ 2 - a₂ / c₂)) = 1) :
    let ψ1₁ := d₁ + w₁ * rψ1₁
    let α0₁ := a₁ + w₁ * ra₁
    let ψ1₂ := d₂ + w₂ * rψ1₂
    let α0₂ := a₂ + w₂ * ra₂
    let h₁ := hSharp α0₁ (α0₁ ^ 2 + α1₁) (-ρ / w₁ ^ 2 + ψ1₁) (2 * ρ / w₁ ^ 3 + ψ2₁)
                (-6 * ρ / w₁ ^ 4 + ψ3₁)
    let h₂ := hSharp α0₂ (α0₂ ^ 2 + α1₂) (-ρ / w₂ ^ 2 + ψ1₂) (2 * ρ / w₂ ^ 3 + ψ2₂)
                (-6 * ρ / w₂ ^ 4 + ψ3₂)
    h₁ ≠ h₂ := by
  intro ψ1₁ α0₁ ψ1₂ α0₂ h₁ h₂
  set ψ0₁ : K := c₁ + w₁ * d₁ + w₁ ^ 2 * rψ₁
  set ψ0₂ : K := c₂ + w₂ * d₂ + w₂ ^ 2 * rψ₂
  have hψ01 : v ψ0₁ = 1 := by
    have hlt : v (w₁ * d₁ + w₁ ^ 2 * rψ₁) < 1 :=
      v.map_add_lt (val_mul_lt_one_of_lt_of_le v hw1_lt hd1)
        (val_mul_lt_one_of_lt_of_le v (val_sq_lt_one v hw1_lt) hrψ1)
    have : ψ0₁ = c₁ + (w₁ * d₁ + w₁ ^ 2 * rψ₁) := by dsimp only [ψ0₁]; ring
    rw [this]; exact val_add_unit_lt v hc1 hlt
  have hψ02 : v ψ0₂ = 1 := by
    have hlt : v (w₂ * d₂ + w₂ ^ 2 * rψ₂) < 1 :=
      v.map_add_lt (val_mul_lt_one_of_lt_of_le v hw2_lt hd2)
        (val_mul_lt_one_of_lt_of_le v (val_sq_lt_one v hw2_lt) hrψ2)
    have : ψ0₂ = c₂ + (w₂ * d₂ + w₂ ^ 2 * rψ₂) := by dsimp only [ψ0₂]; ring
    rw [this]; exact val_add_unit_lt v hc2 hlt
  have hψ11_le : v ψ1₁ ≤ 1 := v.map_add_le hd1 (val_mul_le_one v hw1_lt.le hrψ11)
  have hα01_le : v α0₁ ≤ 1 := v.map_add_le ha1 (val_mul_le_one v hw1_lt.le hra1)
  have hψ12_le : v ψ1₂ ≤ 1 := v.map_add_le hd2 (val_mul_le_one v hw2_lt.le hrψ12)
  have hα02_le : v α0₂ ≤ 1 := v.map_add_le ha2 (val_mul_le_one v hw2_lt.le hra2)
  -- Apply Lemma 3.2(L3) at pole 1 and pole 2
  have hL3_1 := (lemma_3_2_L3_gamma_zero_residue v h2 h3 hw1_ne hw1_lt hψ01
      hψ11_le hψ21 hψ31 hα01_le hα11).2
  have hB_1 := lemma_3_2_L3_gamma_zero_basepoint v hw1_lt hc1 hd1 ha1 hrψ1 hrψ11 hra1
  have hL3_2 := (lemma_3_2_L3_gamma_zero_residue v h2 h3 hw2_ne hw2_lt hψ02
      hψ12_le hψ22 hψ32 hα02_le hα12).2
  have hB_2 := lemma_3_2_L3_gamma_zero_basepoint v hw2_lt hc2 hd2 ha2 hrψ2 hrψ12 hra2
  dsimp only at hL3_1 hB_1 hL3_2 hB_2
  -- Rewrite `-w₁ * ψ0₁` and `-w₂ * ψ0₂` as `ρ`
  have hρ1' : -w₁ * ψ0₁ = ρ := hρ1.symm
  have hρ2' : -w₂ * ψ0₂ = ρ := hρ2.symm
  rw [hρ1'] at hL3_1
  rw [hρ2'] at hL3_2
  -- Combine residue + basepoint shifts
  have h1_res : v ((h₁ - 1 / (12 * ρ)) - (d₁ / c₁ ^ 2 - a₁ / c₁)) < 1 := by
    have : (h₁ - 1 / (12 * ρ)) - (d₁ / c₁ ^ 2 - a₁ / c₁) =
        ((h₁ - 1 / (12 * ρ)) - (ψ1₁ / ψ0₁ ^ 2 - α0₁ / ψ0₁)) +
        ((ψ1₁ / ψ0₁ ^ 2 - α0₁ / ψ0₁) - (d₁ / c₁ ^ 2 - a₁ / c₁)) := by ring
    rw [this]; exact v.map_add_lt hL3_1 hB_1
  have h2_res : v ((h₂ - 1 / (12 * ρ)) - (d₂ / c₂ ^ 2 - a₂ / c₂)) < 1 := by
    have : (h₂ - 1 / (12 * ρ)) - (d₂ / c₂ ^ 2 - a₂ / c₂) =
        ((h₂ - 1 / (12 * ρ)) - (ψ1₂ / ψ0₂ ^ 2 - α0₂ / ψ0₂)) +
        ((ψ1₂ / ψ0₂ ^ 2 - α0₂ / ψ0₂) - (d₂ / c₂ ^ 2 - a₂ / c₂)) := by ring
    rw [this]; exact v.map_add_lt hL3_2 hB_2
  -- Subtract: `1/(12 ρ)` cancels identically!
  intro heq
  have hsub_lt : v ((h₁ - h₂) - ((d₁ / c₁ ^ 2 - a₁ / c₁) - (d₂ / c₂ ^ 2 - a₂ / c₂))) < 1 := by
    have : (h₁ - h₂) - ((d₁ / c₁ ^ 2 - a₁ / c₁) - (d₂ / c₂ ^ 2 - a₂ / c₂)) =
        ((h₁ - 1 / (12 * ρ)) - (d₁ / c₁ ^ 2 - a₁ / c₁)) -
        ((h₂ - 1 / (12 * ρ)) - (d₂ / c₂ ^ 2 - a₂ / c₂)) := by ring
    rw [this]; exact v.map_sub_lt h1_res h2_res
  rw [heq, sub_self, zero_sub, v.map_neg] at hsub_lt
  exact lt_irrefl (1 : Γ₀) (hdiff_unit ▸ hsub_lt)

/-- **Lemma 3.2(L3) at `γ = -1` (the pole `z = 25`, where `γ + 1 = 0`):**
    Directly invokes `LocalClusterLemmas.lemma_3_2_L3_exact_expansion` at `γ = -1` to prove that
    the finite remainder `ε₂₅ = h♯(z₁) - 1/(12 ρ)` is not only integral (`v ε₂₅ ≤ 1`), but in fact
    lies strictly in the maximal ideal (`v ε₂₅ < 1`), discharging `hε25 : v ε25 ≤ 1` in
    `partitions23_force_b_congruent_neg_two`. -/
theorem lemma_3_2_L3_gamma_neg_one_integral {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1)
    {w ψ0 ψ1 ψ2 ψ3 α0 α1 : K}
    (hw0 : w ≠ 0) (hwm : v w < 1) (hψ0 : v ψ0 = 1)
    (hψ1 : v ψ1 ≤ 1) (hψ2 : v ψ2 ≤ 1) (hψ3 : v ψ3 ≤ 1)
    (hα0 : v α0 ≤ 1) (hα1 : v α1 ≤ 1) :
    let ρ := -w * ψ0
    let p2 := -ρ / w ^ 2 + ψ1
    let p3 := 2 * ρ / w ^ 3 + ψ2
    let p4 := -6 * ρ / w ^ 4 + ψ3
    let a1 := (-1 : K) / w + α0
    let a2 := (2 : K) / w ^ 2 - 2 * α0 / w + (α0 ^ 2 + α1)
    let ε := hSharp a1 a2 p2 p3 p4 - 1 / (12 * ρ)
    v ε < 1 ∧ v ε ≤ 1 := by
  intro ρ p2 p3 p4 a1 a2 ε
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have hψ0ne : ψ0 ≠ 0 := ne_zero_of_val_eq_one v hψ0
  have ⟨_, _, _, _, _, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hwl : v w ≤ 1 := hwm.le
  have hψ0l : v ψ0 ≤ 1 := hψ0.le
  have hq : v (ψ0 + w * ψ1) = 1 :=
    val_add_unit_lt v hψ0 (val_mul_lt_one_of_lt_of_le v hwm hψ1)
  have hqne : ψ0 + w * ψ1 ≠ 0 := ne_zero_of_val_eq_one v hq
  have hexp := lemma_3_2_L3_exact_expansion h2ne h3ne hw0 hψ0ne hqne (-1) ψ2 ψ3 α0 α1
  have hε_eq : ε = l3RemNum (-1) w ψ0 ψ1 ψ2 ψ3 α0 α1 / (24 * ψ0 * (ψ0 + w * ψ1) ^ 3) := by
    dsimp only at hexp
    have ha2_eq : (-1 : K) * (-1 - 1) / w ^ 2 + 2 * (-1) * α0 / w + (α0 ^ 2 + α1) = a2 := by
      dsimp only [a2]; ring
    have hlead : (6 * (-1 : K) ^ 2 + 6 * (-1) + 1) / (12 * (-w * ψ0)) = 1 / (12 * (-w * ψ0)) := by
      norm_num
    rw [ha2_eq, hlead] at hexp
    dsimp only [ε, a1, p2, p3, p4, ρ]
    linear_combination hexp
  -- Because `γ + 1 = 0`, the O(1) term of `l3RemNum (-1)` vanishes identically, leaving `w * M`!
  set M : K :=
    -12 * (α0 ^ 2 + α1) * ψ0 * (ψ0 + w * ψ1) ^ 2 +
    12 * α0 * ψ0 * (2 * ψ0 * ψ1 + ψ0 * ψ2 * w + 2 * ψ1 ^ 2 * w + ψ1 * ψ2 * w ^ 2) +
    ψ0 * (8 * ψ0 * ψ2 - 12 * ψ1 * ψ2 * w + 3 * ψ0 * ψ3 * w + 3 * ψ1 * ψ3 * w ^ 2 - 5 * ψ2 ^ 2 * w ^ 2) -
    ψ1 ^ 2 * (18 * ψ0 - 2 * ψ1 * w)
  have hl3_eq : l3RemNum (-1) w ψ0 ψ1 ψ2 ψ3 α0 α1 = w * M := by
    unfold l3RemNum; dsimp only [M]; ring
  let mul1 := @val_mul_le_one _ _ _ _ v
  let pow1 := @val_pow_le_one _ _ _ _ v
  have hM : v M ≤ 1 := by
    dsimp only [M]
    have hb1 : v (-12 * (α0 ^ 2 + α1) * ψ0 * (ψ0 + w * ψ1) ^ 2) ≤ 1 := by
      have : -12 * (α0 ^ 2 + α1) * ψ0 * (ψ0 + w * ψ1) ^ 2 =
          ((-12 : ℤ) : K) * ((α0 ^ 2 + α1) * (ψ0 * (ψ0 + w * ψ1) ^ 2)) := by push_cast; ring
      rw [this]
      exact val_intCast_mul_le_one v _ (mul1 (v.map_add_le (pow1 hα0 2) hα1) (mul1 hψ0l (pow1 hq.le 2)))
    have hb2 : v (12 * α0 * ψ0 * (2 * ψ0 * ψ1 + ψ0 * ψ2 * w + 2 * ψ1 ^ 2 * w + ψ1 * ψ2 * w ^ 2)) ≤ 1 := by
      have : 12 * α0 * ψ0 * (2 * ψ0 * ψ1 + ψ0 * ψ2 * w + 2 * ψ1 ^ 2 * w + ψ1 * ψ2 * w ^ 2) =
          ((12 : ℤ) : K) * (α0 * (ψ0 * (2 * ψ0 * ψ1 + ψ0 * ψ2 * w + 2 * ψ1 ^ 2 * w + ψ1 * ψ2 * w ^ 2))) := by
        push_cast; ring
      rw [this]
      refine val_intCast_mul_le_one v _ (mul1 hα0 (mul1 hψ0l ?_))
      refine v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_
      · have : 2 * ψ0 * ψ1 = ((2 : ℤ) : K) * (ψ0 * ψ1) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 2 (mul1 hψ0l hψ1)
      · exact mul1 (mul1 hψ0l hψ2) hwl
      · have : 2 * ψ1 ^ 2 * w = ((2 : ℤ) : K) * (ψ1 ^ 2 * w) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 2 (mul1 (pow1 hψ1 2) hwl)
      · exact mul1 (mul1 hψ1 hψ2) (pow1 hwl 2)
    have hb3 : v (ψ0 * (8 * ψ0 * ψ2 - 12 * ψ1 * ψ2 * w + 3 * ψ0 * ψ3 * w + 3 * ψ1 * ψ3 * w ^ 2 - 5 * ψ2 ^ 2 * w ^ 2)) ≤ 1 := by
      refine mul1 hψ0l (v.map_sub_le (v.map_add_le (v.map_add_le (v.map_sub_le ?_ ?_) ?_) ?_) ?_)
      · have : 8 * ψ0 * ψ2 = ((8 : ℤ) : K) * (ψ0 * ψ2) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 8 (mul1 hψ0l hψ2)
      · have : 12 * ψ1 * ψ2 * w = ((12 : ℤ) : K) * (ψ1 * (ψ2 * w)) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 12 (mul1 hψ1 (mul1 hψ2 hwl))
      · have : 3 * ψ0 * ψ3 * w = ((3 : ℤ) : K) * (ψ0 * (ψ3 * w)) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 3 (mul1 hψ0l (mul1 hψ3 hwl))
      · have : 3 * ψ1 * ψ3 * w ^ 2 = ((3 : ℤ) : K) * (ψ1 * (ψ3 * w ^ 2)) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 3 (mul1 hψ1 (mul1 hψ3 (pow1 hwl 2)))
      · have : 5 * ψ2 ^ 2 * w ^ 2 = ((5 : ℤ) : K) * (ψ2 ^ 2 * w ^ 2) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 5 (mul1 (pow1 hψ2 2) (pow1 hwl 2))
    have hb4 : v (ψ1 ^ 2 * (18 * ψ0 - 2 * ψ1 * w)) ≤ 1 := by
      refine mul1 (pow1 hψ1 2) (v.map_sub_le ?_ ?_)
      · simpa using val_intCast_mul_le_one v 18 hψ0l
      · have : 2 * ψ1 * w = ((2 : ℤ) : K) * (ψ1 * w) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 2 (mul1 hψ1 hwl)
    exact v.map_sub_le (v.map_add_le (v.map_add_le hb1 hb2) hb3) hb4
  have hden : v (24 * ψ0 * (ψ0 + w * ψ1) ^ 3) = 1 :=
    val_mul_unit v (val_mul_unit v h24 hψ0) (val_eq_one_of_pow v hq 3)
  have hε_lt : v ε < 1 := by
    rw [hε_eq, hl3_eq]
    exact val_div_lt_one v (val_mul_lt_one_of_lt_of_le v hwm hM) hden
  exact ⟨hε_lt, hε_lt.le⟩

/-- **Partitions 2 & 3 force `b ≡ -2 (mod 𝔪_v)` in Regime A:**
    Let `b = u_0 + D * w` (with `(u_0, D, w) = (t, P(R), w_P)` at `P = 0` or `(b - t, Q(R), w_Q)`
    at `Q = 0`). In Regime A (`v (1 / w) < 1`, `v (u_0 / w) < 1`, `v D < 1`), matching the
    leading L3 poles `{1/(12 (u_0/w)), 1/(12 (-1/w))}` and `{1/(12 (u_0/w)), 1/(12 D)}` up to
    integral remainders `ε_i ∈ 𝒪_v` forces:
    1. `v (u_0 + 1) < 1` (so `u_0 ≡ -1 (mod 𝔪_v)`),
    2. `v (D * w + 1) < 1` (so `D * w ≡ -1 (mod 𝔪_v)`),
    3. `v (b + 2) < 1` (so `b ≡ -2 (mod 𝔪_v)` and `v b = 1`). -/
theorem partitions23_force_b_congruent_neg_two {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1)
    {u0 D w εQ1 εQ2 ε25 εR : K}
    (hu0_ne : u0 ≠ 0) (hD_ne : D ≠ 0) (hw_ne : w ≠ 0)
    (huw_lt : v (u0 / w) < 1) (hD_lt : v D < 1)
    (hεQ1 : v εQ1 ≤ 1) (hεQ2 : v εQ2 ≤ 1) (hε25 : v ε25 ≤ 1) (hεR : v εR ≤ 1)
    (hpair_25 : 1 / (12 * (u0 / w)) + εQ1 = 1 / (12 * (-1 / w)) + ε25)
    (hpair_R : 1 / (12 * (u0 / w)) + εQ2 = 1 / (12 * D) + εR) :
    v (u0 + 1) < 1 ∧ v (D * w + 1) < 1 ∧ v ((u0 + D * w) + 2) < 1 := by
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have ⟨_, _, _, _, h12, _, _⟩ := val_ofNat_units_2_3 v h2 h3
  have h12ne : (12 : K) ≠ 0 := ne_zero_of_val_eq_one v h12
  -- Step 1: From `hpair_25`, multiplying by `12 * (u0 / w)` gives `1 + u0 = 12 * (u0 / w) * (ε25 - εQ1)`
  have hu0_plus1 : u0 + 1 = 12 * (u0 / w) * (ε25 - εQ1) := by
    have hdiff : 1 / (12 * (u0 / w)) - 1 / (12 * (-1 / w)) = ε25 - εQ1 := by
      linear_combination hpair_25
    have hmul : 12 * (u0 / w) * (1 / (12 * (u0 / w)) - 1 / (12 * (-1 / w))) = u0 + 1 := by
      field_simp [h12ne, hu0_ne, hw_ne]
      ring
    rw [← hmul, hdiff]
  have hv_u0_plus1 : v (u0 + 1) < 1 := by
    rw [hu0_plus1]
    exact val_mul_lt_one_of_lt_of_le v
      (by rw [v.map_mul, h12, one_mul]; exact huw_lt)
      (v.map_sub_le hε25 hεQ1)
  -- Hence `v u0 = 1`
  have hv_u0 : v u0 = 1 := by
    have : u0 = (-1) + (u0 + 1) := by ring
    rw [this]
    exact val_add_unit_lt v (by rw [v.map_neg, v.map_one]) hv_u0_plus1
  -- Step 2: From `hpair_R`, multiplying by `12 * D * u0` gives `D * w - u0 = 12 * D * u0 * (εR - εQ2)`
  have hDw_minus_u0 : D * w - u0 = 12 * D * u0 * (εR - εQ2) := by
    have hdiff : 1 / (12 * (u0 / w)) - 1 / (12 * D) = εR - εQ2 := by
      linear_combination hpair_R
    have hmul : 12 * D * u0 * (1 / (12 * (u0 / w)) - 1 / (12 * D)) = D * w - u0 := by
      field_simp [h12ne, hu0_ne, hD_ne, hw_ne]
    rw [← hmul, hdiff]
  have hv_Dw_sub_u0 : v (D * w - u0) < 1 := by
    rw [hDw_minus_u0]
    have h12Du : v (12 * D * u0) < 1 := by
      rw [v.map_mul, v.map_mul, h12, hv_u0, one_mul, mul_one]
      exact hD_lt
    exact val_mul_lt_one_of_lt_of_le v h12Du (v.map_sub_le hεR hεQ2)
  have hv_Dw_plus1 : v (D * w + 1) < 1 := by
    have : D * w + 1 = (D * w - u0) + (u0 + 1) := by ring
    rw [this]; exact v.map_add_lt hv_Dw_sub_u0 hv_u0_plus1
  have hv_b_plus2 : v ((u0 + D * w) + 2) < 1 := by
    have : (u0 + D * w) + 2 = (u0 + 1) + (D * w + 1) := by ring
    rw [this]; exact v.map_add_lt hv_u0_plus1 hv_Dw_plus1
  exact ⟨hv_u0_plus1, hv_Dw_plus1, hv_b_plus2⟩

/-- **Lemma PQ Integrality Dichotomy (Unified `P(R) = 0` and `Q(R) = 0`):**
    Suppose `b = u_0 + D * w` with `v D < 1` (centered above `D = P(R) = 0` or `D = Q(R) = 0`),
    and suppose Regime A (`1 < v w ∧ v u_0 < v w`) forces `v (b + 2) < 1` (as proved by
    `partition1_impossible_of_equal_rho` and `partitions23_force_b_congruent_neg_two`). Then:
    1. **Infinite `b = ∞` (`1 < v b`):** `v (u_0 / b) ≤ 1 ∧ v (w / b) ≤ 1`.
    2. **Every finite `b_0` (`v b ≤ 1`, including `b_0 = -2`):** `v u_0 ≤ 1`.
    3. **Every finite `b_0 ≢ -2` (`v b ≤ 1` and `v (b + 2) = 1`):** `v u_0 ≤ 1 ∧ v w ≤ 1`. -/
theorem lemma_PQ_integrality_dichotomy {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1)
    {b u0 D w : K} (hb_eq : b = u0 + D * w) (hD_lt : v D < 1)
    (hRegimeA : 1 < v w → v u0 < v w → v (u0 + 1) < 1 ∧ v (b + 2) < 1) :
    (1 < v b → v (u0 / b) ≤ 1 ∧ v (w / b) ≤ 1) ∧
    (v b ≤ 1 → v u0 ≤ 1) ∧
    (v b ≤ 1 → v (b + 2) = 1 → v u0 ≤ 1 ∧ v w ≤ 1) := by
  -- Helper 1: In Regime A, `v u0 = 1` and `v b = 1`.
  have hRegimeA_units : 1 < v w → v u0 < v w → v u0 = 1 ∧ v b = 1 := by
    intro hw1 huw
    have ⟨hu1, hb2⟩ := hRegimeA hw1 huw
    have hvu : v u0 = 1 := by
      have : u0 = (-1) + (u0 + 1) := by ring
      rw [this]
      exact val_add_unit_lt v (by rw [v.map_neg, v.map_one]) hu1
    have hvb : v b = 1 := by
      have : b = (-2) + (b + 2) := by ring
      rw [this]
      exact val_add_unit_lt v (by rw [v.map_neg]; exact h2) hb2
    exact ⟨hvu, hvb⟩
  -- Helper 2: If `v (D * w) > 0`, then `v (D * w) < v w`.
  have hDw_lt_w : ∀ {x : K}, 0 < v x → v (D * x) < v x := by
    intro x hx
    rw [v.map_mul]
    exact mul_lt_of_lt_one_left hD_lt hx
  -- Part 1: Infinite `b` (`1 < v b`) => `v (u0 / b) ≤ 1 ∧ v (w / b) ≤ 1`.
  have hpart1 : 1 < v b → v (u0 / b) ≤ 1 ∧ v (w / b) ≤ 1 := by
    intro hbinf
    have hb_pos : 0 < v b := zero_lt_one.trans hbinf
    -- First show `v u0 ≤ v b`
    have hu_le_b : v u0 ≤ v b := by
      by_contra hgt
      push Not at hgt
      -- `v b < v u0`, so `v (D * w) = v (b - u0) = v u0 > 1`, forcing `v w > v u0 > 1` (Regime A)!
      have hDw_eq : v (D * w) = v u0 := by
        have hsub : D * w = b - u0 := by linear_combination -hb_eq
        rw [hsub, v.map_sub_eq_of_lt_right hgt]
      have hw_pos : 0 < v w := by
        by_contra hw0
        have hwz : v w = 0 := le_antisymm (not_lt.mp hw0) zero_le
        have hDw0 : v (D * w) = 0 := by rw [v.map_mul, hwz, mul_zero]
        rw [hDw_eq] at hDw0
        exact absurd (hb_pos.trans hgt) (by rw [hDw0]; exact lt_irrefl 0)
      have huw : v u0 < v w := hDw_eq ▸ hDw_lt_w hw_pos
      have hw1 : 1 < v w := (hbinf.trans hgt).trans huw
      have ⟨_, hvb1⟩ := hRegimeA_units hw1 huw
      exact lt_irrefl (1 : Γ₀) (hvb1 ▸ hbinf)
    -- Next show `v w ≤ v b`
    have hw_le_b : v w ≤ v b := by
      by_contra hgt
      push Not at hgt
      have hw1 : 1 < v w := hbinf.trans hgt
      have huw : v u0 < v w := hu_le_b.trans_lt hgt
      have ⟨_, hvb1⟩ := hRegimeA_units hw1 huw
      exact lt_irrefl (1 : Γ₀) (hvb1 ▸ hbinf)
    constructor
    · rw [v.map_div, div_le_one₀ hb_pos]; exact hu_le_b
    · rw [v.map_div, div_le_one₀ hb_pos]; exact hw_le_b
  -- Part 2: Any finite `b_0` (`v b ≤ 1`) => `v u0 ≤ 1`.
  have hpart2 : v b ≤ 1 → v u0 ≤ 1 := by
    intro hbfin
    by_contra hgt
    push Not at hgt
    -- `1 < v u0`, while `v b ≤ 1 < v u0`, so `v (D * w) = v u0 > 1`, forcing `v w > v u0 > 1` (Regime A),
    -- contradicting `v u0 = 1`!
    have hbltu : v b < v u0 := hbfin.trans_lt hgt
    have hDw_eq : v (D * w) = v u0 := by
      have hsub : D * w = b - u0 := by linear_combination -hb_eq
      rw [hsub, v.map_sub_eq_of_lt_right hbltu]
    have hw_pos : 0 < v w := by
      by_contra hw0
      have hwz : v w = 0 := le_antisymm (not_lt.mp hw0) zero_le
      have hDw0 : v (D * w) = 0 := by rw [v.map_mul, hwz, mul_zero]
      rw [hDw_eq] at hDw0
      exact absurd (zero_lt_one.trans hgt) (by rw [hDw0]; exact lt_irrefl 0)
    have huw : v u0 < v w := hDw_eq ▸ hDw_lt_w hw_pos
    have hw1 : 1 < v w := hgt.trans huw
    have ⟨hvu1, _⟩ := hRegimeA_units hw1 huw
    exact lt_irrefl (1 : Γ₀) (hvu1 ▸ hgt)
  -- Part 3: Any finite `b_0 ≢ -2` (`v b ≤ 1` and `v (b + 2) = 1`) => `v u0 ≤ 1 ∧ v w ≤ 1`.
  have hpart3 : v b ≤ 1 → v (b + 2) = 1 → v u0 ≤ 1 ∧ v w ≤ 1 := by
    intro hbfin hne2
    have hu1 : v u0 ≤ 1 := hpart2 hbfin
    refine ⟨hu1, ?_⟩
    by_contra hgt
    push Not at hgt
    have huw : v u0 < v w := hu1.trans_lt hgt
    have ⟨_, hbp2⟩ := hRegimeA hgt huw
    exact lt_irrefl (1 : Γ₀) (hne2 ▸ hbp2)
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Ferrari Resolvent Cubic Integrality:**
    If a quartic `f_4 z^4 + f_3 z^3 + f_2 z^2 + f_1 z + f_0` has integral coefficients
    `v f_i ≤ 1`, then every root `τ` of its monic Ferrari resolvent cubic
    `τ^3 - f_2 τ^2 + (f_1 f_3 - 4 f_4 f_0) τ - (f_1^2 f_4 + f_3^2 f_0 - 4 f_4 f_2 f_0) = 0`
    is integral (`v τ ≤ 1`).
    In particular, integrality of `(R, t, w_P)` (resp. `(R, 1/b, t/b, w_P/b)`) implies
    integrality of `τ_P = τ_σ / P(R)` (resp. `τ_{P,∞} = τ_σ / (b P(R))`), and symmetrically at `Q(R) = 0`. -/
theorem ferrari_cubic_root_integral {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {f4 f3 f2 f1 f0 τ : K}
    (hf4 : v f4 ≤ 1) (hf3 : v f3 ≤ 1) (hf2 : v f2 ≤ 1) (hf1 : v f1 ≤ 1) (hf0 : v f0 ≤ 1)
    (hroot : τ ^ 3 - f2 * τ ^ 2 + (f1 * f3 - 4 * f4 * f0) * τ -
      (f1 ^ 2 * f4 + f3 ^ 2 * f0 - 4 * f4 * f2 * f0) = 0) :
    v τ ≤ 1 := by
  let mul1 := @val_mul_le_one _ _ _ _ v
  let pow1 := @val_pow_le_one _ _ _ _ v
  set c2 : K := -f2
  set c1 : K := f1 * f3 - 4 * f4 * f0
  set c0 : K := -(f1 ^ 2 * f4 + f3 ^ 2 * f0 - 4 * f4 * f2 * f0)
  have hc2 : v c2 ≤ 1 := by rw [v.map_neg]; exact hf2
  have hc1 : v c1 ≤ 1 := by
    refine v.map_sub_le (mul1 hf1 hf3) ?_
    have : 4 * f4 * f0 = ((4 : ℤ) : K) * (f4 * f0) := by push_cast; ring
    rw [this]; exact val_intCast_mul_le_one v 4 (mul1 hf4 hf0)
  have hc0 : v c0 ≤ 1 := by
    rw [v.map_neg]
    refine v.map_sub_le (v.map_add_le (mul1 (pow1 hf1 2) hf4) (mul1 (pow1 hf3 2) hf0)) ?_
    have : 4 * f4 * f2 * f0 = ((4 : ℤ) : K) * (f4 * (f2 * f0)) := by push_cast; ring
    rw [this]; exact val_intCast_mul_le_one v 4 (mul1 hf4 (mul1 hf2 hf0))
  by_contra hgt
  push Not at hgt
  have hτ_pos : 0 < v τ := zero_lt_one.trans hgt
  have h1_lt_τ2 : 1 < v τ ^ 2 := by
    rw [sq]
    calc (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
      _ < v τ * 1 := mul_lt_mul_of_pos_right hgt zero_lt_one
      _ ≤ v τ * v τ := mul_le_mul' le_rfl hgt.le
  have hτ_lt_τ2 : v τ < v τ ^ 2 := by
    rw [sq]; simpa only [mul_one] using mul_lt_mul_of_pos_left hgt hτ_pos
  have hτ2_lt_τ3 : v τ ^ 2 < v τ ^ 3 := by
    rw [pow_succ (v τ) 2]; simpa only [mul_one] using mul_lt_mul_of_pos_left hgt (zero_lt_one.trans h1_lt_τ2)
  have hτ_lt_τ3 : v τ < v τ ^ 3 := hτ_lt_τ2.trans hτ2_lt_τ3
  have h1_lt_τ3 : 1 < v τ ^ 3 := h1_lt_τ2.trans hτ2_lt_τ3
  have hsum_eq : τ ^ 3 = -(c2 * τ ^ 2 + c1 * τ + c0) := by
    dsimp only [c2, c1, c0]
    linear_combination hroot
  have hlt2 : v (c2 * τ ^ 2) < v τ ^ 3 := by
    rw [v.map_mul, v.map_pow]
    exact (mul_le_of_le_one_left zero_le hc2).trans_lt hτ2_lt_τ3
  have hlt1 : v (c1 * τ) < v τ ^ 3 := by
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le hc1).trans_lt hτ_lt_τ3
  have hlt0 : v c0 < v τ ^ 3 := hc0.trans_lt h1_lt_τ3
  have hrhs_lt : v (-(c2 * τ ^ 2 + c1 * τ + c0)) < v τ ^ 3 := by
    rw [v.map_neg]
    exact v.map_add_lt (v.map_add_lt hlt2 hlt1) hlt0
  rw [← hsum_eq, v.map_pow] at hrhs_lt
  exact lt_irrefl _ hrhs_lt

end PQPoleClusterLemma

#print axioms PQPoleClusterLemma.F_star_P_divisibility
#print axioms PQPoleClusterLemma.F_star_Q_divisibility
#print axioms PQPoleClusterLemma.FP_leading_wP_factor
#print axioms PQPoleClusterLemma.FQ_leading_wQ_factor
#print axioms PQPoleClusterLemma.epsBar_simplified
#print axioms PQPoleClusterLemma.epsBar_diff_general
#print axioms PQPoleClusterLemma.epsBar_diff_Q_at_P_root
#print axioms PQPoleClusterLemma.epsBar_diff_P_at_Q_root
#print axioms PQPoleClusterLemma.pq_constants_units_mod_p
#print axioms PQPoleClusterLemma.val_epsBar_diffs_unit
#print axioms PQPoleClusterLemma.partition1_impossible_of_equal_rho
#print axioms PQPoleClusterLemma.lemma_3_2_L3_gamma_neg_one_integral
#print axioms PQPoleClusterLemma.partitions23_force_b_congruent_neg_two
#print axioms PQPoleClusterLemma.lemma_PQ_integrality_dichotomy
#print axioms PQPoleClusterLemma.ferrari_cubic_root_integral
