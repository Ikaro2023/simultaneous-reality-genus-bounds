import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Local Cluster Expansions, Pairing Invariants, Triple-Pole Depth, and Appendix A Resultants (`LocalClusterLemmas.lean`)

Pure-Mathlib, 5-checker-verifiable Tier-A formalization of Paper 4:
*Genus Bounds, Symmetric Monodromy, Cover Rigidity, and Formal Algebraic Descent for the Curve of
Simultaneous Reality*, specifically:

- **Part 0:** Valuation utilities, modular-unit Bézout certificates over `ZMod 1000003`, the
  exact `4 × 4` quadratic Sylvester matrix/resultant, and the universal reciprocal quadratic
  Bézout identity over any commutative ring `R`.
- **Part 1:** Base saddle correction formula `hSharp` (Eq. `eq:correction`) and **Lemma 3.2(L1)**
  (integrality and residue stability at a simple regular zero).
- **Part 2:** **Lemma 3.2(L2)** (regular double collision exact rational expansions at `z₁` and
  `z₂ = z₁ - x`, leading-order congruences for `x³ (h(z₁) - h(z₂))` and `x² (h(z₁) + h(z₂))`,
  non-integrality of both jets, and jet separation `h(z₁) ≠ h(z₂)`).
- **Part 3:** **Lemma 3.2(L3)** (exact simple-pole expansion `h♯ = (6γ² + 6γ + 1)/(12 ρ) + ε`
  and exact `γ = 0` finite correction residue `ψ'/ψ² - (A'/A)/ψ`).
- **Part 4:** **Lemma 3.2(L4)** (exact double-pole cluster identity
  `12 B(ξ₁) ξ₁ (ξ₁ - ξ₂)³ h♯(ξ₁) = q_γ(ξ₁, ξ₂) + remainder`, explicit `q_{-1}` and `q_{-1/2}`,
  exact Sylvester resultants `19360` and `-500` with Bézout polynomial witnesses and `ZMod 1000003`
  unit certificates, and the valuation theorem that `h♯(ξ₁)` and `h♯(ξ₂)` cannot both be integral
  for `γ ∈ {-1, -1/2}`).
- **Part 5:** **Lemma 3.3** quartic Vieta expansion and pairing invariant `ϑ` (Eq. `eq:theta`).
- **Part 6:** **Lemma 3.3(a)** double-pole cross-matching factorizations for `γ = -1/2` and
  `γ = -1`, plus equal-valuation depth consequence `h♯(ξ₁) = h♯(ξ₂) → v ξ₁ = v ξ₂`.
- **Part 7:** **Lemma 3.3(b)** exact triple-pole identity over `ℤ` (Eq. `eq:triple`), explicit
  homogeneous quartics `Q_{-1}, Q_{-1/2}` with `(y⁴, x² z²)` coefficients and `(s, 3s, 4s)` spot
  values, exact 3-block remainder decomposition `Θ`, ALL FOUR Appendix A boundary polynomials
  `q_C, q_B` and signed Sylvester resultants (`1625620480`, `79298560`, `419430400`, `-2048000`)
  with Bézout witnesses, the `ℚ(√41)` norm `-26240000`, `ZMod 1000003` unit proofs for all 7
  constants, and the **Triple-Pole Valuation Depth Theorem** (`v x = v y = v z` for
  `γ ∈ {-1, -1/2}`).

## Valuation Convention
Throughout, `v : Valuation K Γ₀` is a Mathlib multiplicative valuation on a field `K` valued in a
linearly ordered commutative group with zero `Γ₀`:
- `v x ≤ 1` means `x ∈ 𝒪_v` (integral, additive valuation `≥ 0`),
- `v x < 1` means `x ∈ 𝔪_v` (maximal ideal, additive valuation `> 0`),
- `v x = 1` means `x ∈ 𝒪_vˣ` (unit, additive valuation `= 0`),
- `1 < v x` means `x ∉ 𝒪_v` (non-integral, additive valuation `< 0`).
-/

open Polynomial Matrix

namespace LocalClusterLemmas

/-- Commutative-monoid equality tactic for `Γ₀` (multiplicative value group with zero). -/
macro "cmul" : tactic =>
  `(tactic| (simp only [mul_pow, pow_mul, pow_succ, pow_zero, sq, mul_one, one_mul, mul_assoc]; try ac_rfl))

lemma ne_zero_of_2_3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (4 : K) ≠ 0 ∧ (6 : K) ≠ 0 ∧ (8 : K) ≠ 0 ∧ (12 : K) ≠ 0 ∧ (24 : K) ≠ 0 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 4 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h4 h2
  have h12 : (12 : K) ≠ 0 := by
    have : (12 : K) = 2 * 6 := by norm_num
    rw [this]; exact mul_ne_zero h2 h6
  have h24 : (24 : K) ≠ 0 := by
    have : (24 : K) = 2 * 12 := by norm_num
    rw [this]; exact mul_ne_zero h2 h12
  exact ⟨h4, h6, h8, h12, h24⟩


/-! ## Part 0: Valuation Helpers, Modular-Unit Witness, and Quadratic Sylvester Resultant -/

section ValuationHelpers

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

lemma mul_le_mul_left' {a b : Γ₀} (h : a ≤ b) (c : Γ₀) : c * a ≤ c * b := mul_le_mul' le_rfl h

lemma mul_le_mul_right' {a b : Γ₀} (h : a ≤ b) (c : Γ₀) : a * c ≤ b * c := mul_le_mul' h le_rfl

lemma ne_zero_of_val_eq_one (v : Valuation K Γ₀) {x : K} (hx : v x = 1) : x ≠ 0 :=
  v.ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)

lemma val_natCast_le_one (v : Valuation K Γ₀) : ∀ n : ℕ, v (n : K) ≤ 1
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_succ]
    exact v.map_add_le (val_natCast_le_one v n) (by simp)

lemma val_intCast_le_one (v : Valuation K Γ₀) (n : ℤ) : v (n : K) ≤ 1 := by
  cases n with
  | ofNat m => simpa using val_natCast_le_one v m
  | negSucc m =>
    rw [Int.cast_negSucc, v.map_neg]
    exact val_natCast_le_one v (m + 1)

lemma val_mul_le_one (v : Valuation K Γ₀) {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a * b) ≤ 1 := by
  rw [v.map_mul]
  calc v a * v b ≤ 1 * 1 := mul_le_mul' ha hb
    _ = 1 := one_mul 1

lemma val_mul_lt_one_of_le_of_lt (v : Valuation K Γ₀) {a b : K} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a * b) < 1 := by
  rw [v.map_mul]
  exact (mul_le_of_le_one_left zero_le ha).trans_lt hb

lemma val_mul_lt_one_of_lt_of_le (v : Valuation K Γ₀) {a b : K} (ha : v a < 1) (hb : v b ≤ 1) :
    v (a * b) < 1 := by
  rw [mul_comm]
  exact val_mul_lt_one_of_le_of_lt v hb ha

lemma val_sq_lt_one (v : Valuation K Γ₀) {a : K} (ha : v a < 1) : v (a ^ 2) < 1 := by
  rw [sq]
  exact val_mul_lt_one_of_lt_of_le v ha ha.le

lemma val_pow_le_one (v : Valuation K Γ₀) {a : K} (ha : v a ≤ 1) : ∀ n : ℕ, v (a ^ n) ≤ 1
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    exact val_mul_le_one v (val_pow_le_one v ha n) ha

lemma val_intCast_mul_le (v : Valuation K Γ₀) (n : ℤ) {x : K} {g : Γ₀} (hx : v x ≤ g) :
    v ((n : K) * x) ≤ g := by
  rw [v.map_mul]
  exact (mul_le_of_le_one_left zero_le (val_intCast_le_one v n)).trans hx

lemma val_intCast_mul_lt (v : Valuation K Γ₀) (n : ℤ) {x : K} {g : Γ₀} (hx : v x < g) :
    v ((n : K) * x) < g := by
  rw [v.map_mul]
  exact (mul_le_of_le_one_left zero_le (val_intCast_le_one v n)).trans_lt hx

lemma val_intCast_mul_le_one (v : Valuation K Γ₀) (n : ℤ) {x : K} (hx : v x ≤ 1) :
    v ((n : K) * x) ≤ 1 :=
  val_intCast_mul_le v n hx

lemma val_intCast_mul_lt_one (v : Valuation K Γ₀) (n : ℤ) {x : K} (hx : v x < 1) :
    v ((n : K) * x) < 1 :=
  val_intCast_mul_lt v n hx

lemma val_div_le_one (v : Valuation K Γ₀) {a b : K} (ha : v a ≤ 1) (hb : v b = 1) :
    v (a / b) ≤ 1 := by
  rw [v.map_div, hb, div_one]
  exact ha

lemma val_div_lt_one (v : Valuation K Γ₀) {a b : K} (ha : v a < 1) (hb : v b = 1) :
    v (a / b) < 1 := by
  rw [v.map_div, hb, div_one]
  exact ha

lemma val_eq_one_of_pow (v : Valuation K Γ₀) {a : K} (ha : v a = 1) (n : ℕ) :
    v (a ^ n) = 1 := by
  rw [v.map_pow, ha, one_pow]

lemma val_mul_unit (v : Valuation K Γ₀) {a b : K} (ha : v a = 1) (hb : v b = 1) :
    v (a * b) = 1 := by
  rw [v.map_mul, ha, hb, one_mul]

lemma val_add_unit_lt (v : Valuation K Γ₀) {a b : K} (ha : v a = 1) (hb : v b < 1) :
    v (a + b) = 1 := by
  rw [v.map_add_eq_of_lt_left (hb.trans_eq ha.symm), ha]

lemma val_sub_unit_lt (v : Valuation K Γ₀) {a b : K} (ha : v a = 1) (hb : v b < 1) :
    v (a - b) = 1 := by
  rw [v.map_sub_eq_of_lt_left (hb.trans_eq ha.symm), ha]

lemma val_pow_lt_of_lt_one {g : Γ₀} (hg0 : 0 < g) (hg1 : g < 1) {m n : ℕ} (hmn : m < n) :
    g ^ n < g ^ m := by
  induction n with
  | zero => exact absurd hmn (Nat.not_lt_zero m)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
    · have h1 : g ^ (k + 1) < g ^ k := by
        rw [pow_succ]
        simpa only [mul_one] using mul_lt_mul_of_pos_left hg1 (pow_pos hg0 k)
      exact h1.trans (ih hlt)
    · rw [pow_succ]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hg1 (pow_pos hg0 m)

lemma mul_lt_of_lt_one_left {a b : Γ₀} (ha : a < 1) (hb0 : 0 < b) : a * b < b := by
  simpa only [one_mul] using mul_lt_mul_of_pos_right ha hb0

lemma mul_lt_of_lt_one_right {a b : Γ₀} (ha0 : 0 < a) (hb : b < 1) : a * b < a := by
  simpa only [mul_one] using mul_lt_mul_of_pos_left hb ha0

lemma val_ofNat_units_2_3 (v : Valuation K Γ₀) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) :
    v (4 : K) = 1 ∧ v (6 : K) = 1 ∧ v (8 : K) = 1 ∧ v (9 : K) = 1 ∧
      v (12 : K) = 1 ∧ v (24 : K) = 1 ∧ v (96 : K) = 1 := by
  have h4 : v (4 : K) = 1 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this, v.map_mul, h2, one_mul]
  have h6 : v (6 : K) = 1 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this, v.map_mul, h2, h3, one_mul]
  have h8 : v (8 : K) = 1 := by
    have : (8 : K) = 4 * 2 := by norm_num
    rw [this, v.map_mul, h4, h2, one_mul]
  have h9 : v (9 : K) = 1 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this, v.map_mul, h3, one_mul]
  have h12 : v (12 : K) = 1 := by
    have : (12 : K) = 4 * 3 := by norm_num
    rw [this, v.map_mul, h4, h3, one_mul]
  have h24 : v (24 : K) = 1 := by
    have : (24 : K) = 8 * 3 := by norm_num
    rw [this, v.map_mul, h8, h3, one_mul]
  have h96 : v (96 : K) = 1 := by
    have : (96 : K) = 24 * 4 := by norm_num
    rw [this, v.map_mul, h24, h4, one_mul]
  exact ⟨h4, h6, h8, h9, h12, h24, h96⟩

lemma val_pow_le_of_le {a b : Γ₀} (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul' (val_pow_le_of_le hab n) hab

end ValuationHelpers

/-! ### Modular Unit Certificate Helper over `ZMod 1000003` -/

/-- Exact prime modulus `p = 1,000,003` of Paper 4. -/
abbrev pMod : ℕ := 1000003

/-- An explicit integer Bézout relation `r * u + pMod * v = 1` certifies directly (with zero
    `native_decide` and zero large kernel reduction) that `(r : ZMod pMod)` is a unit and nonzero. -/
theorem isUnit_intCast_zmod_of_bezout {r u v : ℤ} (h : r * u + (pMod : ℤ) * v = 1) :
    IsUnit (r : ZMod pMod) ∧ (r : ZMod pMod) ≠ 0 := by
  have hmul : (r : ZMod pMod) * (u : ZMod pMod) = 1 := by
    have hc := congrArg (Int.castRingHom (ZMod pMod)) h
    simp only [map_add, map_mul, map_one, eq_intCast, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero] at hc
    exact hc
  have hu : IsUnit (r : ZMod pMod) := isUnit_iff_exists_inv.mpr ⟨(u : ZMod pMod), hmul⟩
  have hne : (r : ZMod pMod) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    have h01 : (0 : ZMod pMod) ≠ 1 := by decide
    exact h01 hmul
  exact ⟨hu, hne⟩

/-! ### Universal `4 × 4` Quadratic Sylvester Resultant and Reciprocal Bézout Identity -/

/-- The `4 × 4` Sylvester matrix of two quadratics `a s² + b s + c` and `d s² + e s + f`
    over an arbitrary commutative ring `R`. -/
def sylvesterQuadMatrix {R : Type*} [CommRing R] (a b c d e f : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, b, c, 0;
     0, a, b, c;
     d, e, f, 0;
     0, d, e, f]

/-- The exact signed Sylvester resultant of two quadratics, defined as `Matrix.det` of the
    `4 × 4` Sylvester matrix. -/
def sylvesterQuadRes {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (sylvesterQuadMatrix a b c d e f).det

/-- Closed-form determinant expansion of the `4 × 4` quadratic Sylvester matrix over any
    commutative ring `R`. -/
theorem sylvesterQuadRes_eq {R : Type*} [CommRing R] (a b c d e f : R) :
    sylvesterQuadRes a b c d e f =
      a ^ 2 * f ^ 2 - a * b * e * f - 2 * a * c * d * f + a * c * e ^ 2 +
        b ^ 2 * d * f - b * c * d * e + c ^ 2 * d ^ 2 := by
  unfold sylvesterQuadRes sylvesterQuadMatrix
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Universal factored resultant of a quadratic `a s² + b s + c` against its reciprocal
    `c s² + b s + a`: `Res_s(q, q^∨) = (a - c)² (a - b + c)(a + b + c)`. -/
theorem sylvesterQuadRes_reciprocal {R : Type*} [CommRing R] (a b c : R) :
    sylvesterQuadRes a b c c b a = (a - c) ^ 2 * (a - b + c) * (a + b + c) := by
  rw [sylvesterQuadRes_eq]
  ring

/-- Universal scalar Bézout identity expressing `Res_s(q, q^∨)` as an `R[s]`-linear combination
    of `q(s) = a s² + b s + c` and `q^∨(s) = c s² + b s + a` over any commutative ring `R`. -/
theorem reciprocal_quad_bezout {R : Type*} [CommRing R] (a b c s : R) :
    (b * c * (a - c) * s - (a - c) * (a * c - b ^ 2 + c ^ 2)) * (a * s ^ 2 + b * s + c) +
      (-a * b * (a - c) * s + (a - c) * (a ^ 2 + a * c - b ^ 2)) * (c * s ^ 2 + b * s + a) =
      sylvesterQuadRes a b c c b a := by
  rw [sylvesterQuadRes_reciprocal]
  ring

/-- Universal polynomial Bézout identity in `R[X]`:
    `U(X) * (a X² + b X + c) + V(X) * (c X² + b X + a) = C (Res(q, q^∨))`. -/
theorem reciprocal_quad_bezout_poly {R : Type*} [CommRing R] (a b c : R) :
    (C (b * c * (a - c)) * X - C ((a - c) * (a * c - b ^ 2 + c ^ 2))) *
        (C a * X ^ 2 + C b * X + C c) +
      (C (-a * b * (a - c)) * X + C ((a - c) * (a ^ 2 + a * c - b ^ 2))) *
        (C c * X ^ 2 + C b * X + C a) =
      C (sylvesterQuadRes a b c c b a) := by
  rw [sylvesterQuadRes_reciprocal]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow]
  ring

/-- Valuation elimination via the universal reciprocal Bézout identity: if `s ∈ 𝒪_v` (`v s ≤ 1`)
    and the integer reciprocal resultant `Res_s(a s² + b s + c, c s² + b s + a)` is a unit
    (`v(Res) = 1`), then `a s² + b s + c` and `c s² + b s + a` cannot both lie in `𝔪_v`. -/
theorem val_reciprocal_quad_not_both_lt_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (a b c : ℤ) {s : K} (hs : v s ≤ 1)
    (hres : v ((sylvesterQuadRes a b c c b a : ℤ) : K) = 1) :
    ¬ (v ((a : K) * s ^ 2 + (b : K) * s + (c : K)) < 1 ∧
       v ((c : K) * s ^ 2 + (b : K) * s + (a : K)) < 1) := by
  rintro ⟨hP, hQ⟩
  have hbez := reciprocal_quad_bezout (a : K) (b : K) (c : K) s
  have hcast : sylvesterQuadRes (a : K) (b : K) (c : K) (c : K) (b : K) (a : K) =
      ((sylvesterQuadRes a b c c b a : ℤ) : K) := by
    rw [sylvesterQuadRes_reciprocal, sylvesterQuadRes_reciprocal]
    push_cast
    ring
  rw [hcast] at hbez
  set U : K := ((b * c * (a - c) : ℤ) : K) * s - (((a - c) * (a * c - b ^ 2 + c ^ 2) : ℤ) : K)
  set V : K := ((-a * b * (a - c) : ℤ) : K) * s + (((a - c) * (a ^ 2 + a * c - b ^ 2) : ℤ) : K)
  have hU : v U ≤ 1 :=
    v.map_sub_le (val_intCast_mul_le_one v _ hs) (val_intCast_le_one v _)
  have hV : v V ≤ 1 :=
    v.map_add_le (val_intCast_mul_le_one v _ hs) (val_intCast_le_one v _)
  have hbez' : U * ((a : K) * s ^ 2 + (b : K) * s + (c : K)) +
      V * ((c : K) * s ^ 2 + (b : K) * s + (a : K)) =
      ((sylvesterQuadRes a b c c b a : ℤ) : K) := by
    rw [← hbez]
    dsimp only [U, V]
    push_cast
    ring
  have hlt : v ((sylvesterQuadRes a b c c b a : ℤ) : K) < 1 := by
    rw [← hbez']
    exact v.map_add_lt (val_mul_lt_one_of_le_of_lt v hU hP) (val_mul_lt_one_of_le_of_lt v hV hQ)
  exact lt_irrefl (1 : Γ₀) (hres ▸ hlt)

/-! ## Part 1: Base Saddle Correction Formula `hSharp` (eq. `eq:correction`) and Lemma 3.2(L1) -/

/-- The scaled first relative saddle correction `h♯` of Paper 4, Eq. `(eq:correction)`:
    `h♯ = -(A''/A)/(2 Φ₂♯) + ((A'/A) Φ₃♯ / 2 + Φ₄♯ / 8) / (Φ₂♯)² - 5 (Φ₃♯)² / (24 (Φ₂♯)³)`.
    Here `a1 = A'/A`, `a2 = A''/A`, and `p2, p3, p4 = Φ₂♯, Φ₃♯, Φ₄♯`. -/
def hSharp {K : Type*} [Field K] (a1 a2 p2 p3 p4 : K) : K :=
  -a2 / (2 * p2) + (a1 * p3 / 2 + p4 / 8) / p2 ^ 2 - 5 * p3 ^ 2 / (24 * p2 ^ 3)

/-- Cleared-denominator polynomial form of Eq. `(eq:correction)`. -/
theorem hSharp_cleared {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {p2 : K} (hp2 : p2 ≠ 0) (a1 a2 p3 p4 : K) :
    24 * p2 ^ 3 * hSharp a1 a2 p2 p3 p4 =
      -12 * a2 * p2 ^ 2 + 12 * a1 * p3 * p2 + 3 * p4 * p2 - 5 * p3 ^ 2 := by
  unfold hSharp
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have h24 : (24 : K) ≠ 0 := by
    have : (24 : K) = 8 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h8 h3
  field_simp [h2, h3, h8, h24, hp2]
  ring

/-- **Lemma 3.2(L1) (Simple regular zero — integrality):**
    At a simple regular zero (`Φ₂♯ ∈ 𝒪_vˣ`) with integral Taylor data `A'/A, A''/A, Φ₃♯, Φ₄♯ ∈ 𝒪_v`
    and `2, 3 ∈ 𝒪_vˣ` (so `2, 8, 24 ∈ 𝒪_vˣ`), the saddle correction `h♯` is integral (`v h♯ ≤ 1`). -/
theorem lemma_3_2_L1_integral {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1)
    {a1 a2 p2 p3 p4 : K} (hp2 : v p2 = 1)
    (ha1 : v a1 ≤ 1) (ha2 : v a2 ≤ 1) (hp3 : v p3 ≤ 1) (hp4 : v p4 ≤ 1) :
    v (hSharp a1 a2 p2 p3 p4) ≤ 1 := by
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have hp2ne : p2 ≠ 0 := ne_zero_of_val_eq_one v hp2
  have ⟨_, _, _, _, _, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hden : v (24 * p2 ^ 3) = 1 := val_mul_unit v h24 (val_eq_one_of_pow v hp2 3)
  have hden_ne : (24 : K) * p2 ^ 3 ≠ 0 := ne_zero_of_val_eq_one v hden
  have heq : hSharp a1 a2 p2 p3 p4 =
      (-12 * a2 * p2 ^ 2 + 12 * a1 * p3 * p2 + 3 * p4 * p2 - 5 * p3 ^ 2) / (24 * p2 ^ 3) := by
    rw [eq_div_iff hden_ne, mul_comm]
    exact hSharp_cleared h2ne h3ne hp2ne a1 a2 p3 p4
  rw [heq]
  refine val_div_le_one v ?_ hden
  have hp2le : v p2 ≤ 1 := hp2.le
  have ht1 : v (-12 * a2 * p2 ^ 2) ≤ 1 := by
    have : -12 * a2 * p2 ^ 2 = ((-12 : ℤ) : K) * (a2 * p2 ^ 2) := by push_cast; ring
    rw [this]
    exact val_intCast_mul_le_one v (-12) (val_mul_le_one v ha2 (val_pow_le_one v hp2le 2))
  have ht2 : v (12 * a1 * p3 * p2) ≤ 1 := by
    have : 12 * a1 * p3 * p2 = ((12 : ℤ) : K) * (a1 * (p3 * p2)) := by push_cast; ring
    rw [this]
    exact val_intCast_mul_le_one v 12 (val_mul_le_one v ha1 (val_mul_le_one v hp3 hp2le))
  have ht3 : v (3 * p4 * p2) ≤ 1 := by
    have : 3 * p4 * p2 = ((3 : ℤ) : K) * (p4 * p2) := by push_cast; ring
    rw [this]
    exact val_intCast_mul_le_one v 3 (val_mul_le_one v hp4 hp2le)
  have ht4 : v (5 * p3 ^ 2) ≤ 1 := by
    have : 5 * p3 ^ 2 = ((5 : ℤ) : K) * (p3 ^ 2) := by push_cast; ring
    rw [this]
    exact val_intCast_mul_le_one v 5 (val_pow_le_one v hp3 2)
  exact v.map_sub_le (v.map_add_le (v.map_add_le ht1 ht2) ht3) ht4

/-- **Lemma 3.2(L1) (Residue formula stability mod `𝔪_v`):**
    If two integral tuples `(a1, a2, p2, p3, p4)` and `(a1', a2', p2', p3', p4')` with unit
    `p2, p2'` agree modulo `𝔪_v`, then `hSharp` agrees modulo `𝔪_v`, justifying direct evaluation
    in the residue field `𝒪_v / 𝔪_v`. -/
theorem lemma_3_2_L1_congruence {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1)
    {a1 a2 p2 p3 p4 a1' a2' p2' p3' p4' : K}
    (hp2 : v p2 = 1) (hp2' : v p2' = 1)
    (_ha1 : v a1 ≤ 1) (_ha2 : v a2 ≤ 1) (hp3 : v p3 ≤ 1) (_hp4 : v p4 ≤ 1)
    (ha1' : v a1' ≤ 1) (ha2' : v a2' ≤ 1) (hp3' : v p3' ≤ 1) (hp4' : v p4' ≤ 1)
    (da1 : v (a1 - a1') < 1) (da2 : v (a2 - a2') < 1) (dp2 : v (p2 - p2') < 1)
    (dp3 : v (p3 - p3') < 1) (dp4 : v (p4 - p4') < 1) :
    v (hSharp a1 a2 p2 p3 p4 - hSharp a1' a2' p2' p3' p4') < 1 := by
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have hp2ne : p2 ≠ 0 := ne_zero_of_val_eq_one v hp2
  have hp2'ne : p2' ≠ 0 := ne_zero_of_val_eq_one v hp2'
  have ⟨_, _, _, _, _, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hden : v (24 * p2 ^ 3 * p2' ^ 3) = 1 :=
    val_mul_unit v (val_mul_unit v h24 (val_eq_one_of_pow v hp2 3)) (val_eq_one_of_pow v hp2' 3)
  have hden_ne : (24 : K) * p2 ^ 3 * p2' ^ 3 ≠ 0 := ne_zero_of_val_eq_one v hden
  have h1 := hSharp_cleared h2ne h3ne hp2ne a1 a2 p3 p4
  have h1' := hSharp_cleared h2ne h3ne hp2'ne a1' a2' p3' p4'
  have hdiff : hSharp a1 a2 p2 p3 p4 - hSharp a1' a2' p2' p3' p4' =
      (((-12 * a2 * p2 ^ 2 + 12 * a1 * p3 * p2 + 3 * p4 * p2 - 5 * p3 ^ 2) * p2' ^ 3) -
       ((-12 * a2' * p2' ^ 2 + 12 * a1' * p3' * p2' + 3 * p4' * p2' - 5 * p3' ^ 2) * p2 ^ 3)) /
        (24 * p2 ^ 3 * p2' ^ 3) := by
    rw [eq_div_iff hden_ne]
    linear_combination p2' ^ 3 * h1 - p2 ^ 3 * h1'
  rw [hdiff]
  refine val_div_lt_one v ?_ hden
  have hpoly :
      ((-12 * a2 * p2 ^ 2 + 12 * a1 * p3 * p2 + 3 * p4 * p2 - 5 * p3 ^ 2) * p2' ^ 3) -
       ((-12 * a2' * p2' ^ 2 + 12 * a1' * p3' * p2' + 3 * p4' * p2' - 5 * p3' ^ 2) * p2 ^ 3) =
      (-12 * p2 ^ 2 * p2' ^ 3) * (a2 - a2') +
      (12 * p3 * p2 * p2' ^ 3) * (a1 - a1') +
      (3 * p2 * p2' ^ 3) * (p4 - p4') +
      ((12 * a1' * p2 * p2' ^ 3 - 5 * (p3 + p3') * p2' ^ 3)) * (p3 - p3') +
      (12 * a2' * p2 ^ 2 * p2' ^ 2 - 12 * a1' * p3' * p2 * p2' * (p2 + p2') -
        3 * p4' * p2 * p2' * (p2 + p2') + 5 * p3' ^ 2 * (p2 ^ 2 + p2 * p2' + p2' ^ 2)) *
        (p2 - p2') := by ring
  rw [hpoly]
  have hp2l : v p2 ≤ 1 := hp2.le
  have hp2'l : v p2' ≤ 1 := hp2'.le
  let mul1 := @val_mul_le_one _ _ _ _ v
  let pow1 := @val_pow_le_one _ _ _ _ v
  have hc1 : v (-12 * p2 ^ 2 * p2' ^ 3) ≤ 1 := by
    have : -12 * p2 ^ 2 * p2' ^ 3 = ((-12 : ℤ) : K) * (p2 ^ 2 * p2' ^ 3) := by push_cast; ring
    rw [this]; exact val_intCast_mul_le_one v _ (mul1 (pow1 hp2l 2) (pow1 hp2'l 3))
  have hc2 : v (12 * p3 * p2 * p2' ^ 3) ≤ 1 := by
    have : 12 * p3 * p2 * p2' ^ 3 = ((12 : ℤ) : K) * (p3 * (p2 * p2' ^ 3)) := by push_cast; ring
    rw [this]; exact val_intCast_mul_le_one v _ (mul1 hp3 (mul1 hp2l (pow1 hp2'l 3)))
  have hc3 : v (3 * p2 * p2' ^ 3) ≤ 1 := by
    have : 3 * p2 * p2' ^ 3 = ((3 : ℤ) : K) * (p2 * p2' ^ 3) := by push_cast; ring
    rw [this]; exact val_intCast_mul_le_one v _ (mul1 hp2l (pow1 hp2'l 3))
  have hc4 : v (12 * a1' * p2 * p2' ^ 3 - 5 * (p3 + p3') * p2' ^ 3) ≤ 1 := by
    refine v.map_sub_le ?_ ?_
    · have : 12 * a1' * p2 * p2' ^ 3 = ((12 : ℤ) : K) * (a1' * (p2 * p2' ^ 3)) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 ha1' (mul1 hp2l (pow1 hp2'l 3)))
    · have : 5 * (p3 + p3') * p2' ^ 3 = ((5 : ℤ) : K) * ((p3 + p3') * p2' ^ 3) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 (v.map_add_le hp3 hp3') (pow1 hp2'l 3))
  have hc5 : v (12 * a2' * p2 ^ 2 * p2' ^ 2 - 12 * a1' * p3' * p2 * p2' * (p2 + p2') -
      3 * p4' * p2 * p2' * (p2 + p2') + 5 * p3' ^ 2 * (p2 ^ 2 + p2 * p2' + p2' ^ 2)) ≤ 1 := by
    refine v.map_add_le (v.map_sub_le (v.map_sub_le ?_ ?_) ?_) ?_
    · have : 12 * a2' * p2 ^ 2 * p2' ^ 2 = ((12 : ℤ) : K) * (a2' * (p2 ^ 2 * p2' ^ 2)) := by
        push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 ha2' (mul1 (pow1 hp2l 2) (pow1 hp2'l 2)))
    · have : 12 * a1' * p3' * p2 * p2' * (p2 + p2') =
          ((12 : ℤ) : K) * (a1' * (p3' * (p2 * (p2' * (p2 + p2'))))) := by push_cast; ring
      rw [this]
      exact val_intCast_mul_le_one v _
        (mul1 ha1' (mul1 hp3' (mul1 hp2l (mul1 hp2'l (v.map_add_le hp2l hp2'l)))))
    · have : 3 * p4' * p2 * p2' * (p2 + p2') =
          ((3 : ℤ) : K) * (p4' * (p2 * (p2' * (p2 + p2')))) := by push_cast; ring
      rw [this]
      exact val_intCast_mul_le_one v _
        (mul1 hp4' (mul1 hp2l (mul1 hp2'l (v.map_add_le hp2l hp2'l))))
    · have : 5 * p3' ^ 2 * (p2 ^ 2 + p2 * p2' + p2' ^ 2) =
          ((5 : ℤ) : K) * (p3' ^ 2 * (p2 ^ 2 + p2 * p2' + p2' ^ 2)) := by push_cast; ring
      rw [this]
      exact val_intCast_mul_le_one v _
        (mul1 (pow1 hp3' 2)
          (v.map_add_le (v.map_add_le (pow1 hp2l 2) (mul1 hp2l hp2'l)) (pow1 hp2'l 2)))
  exact v.map_add_lt
    (v.map_add_lt
      (v.map_add_lt
        (v.map_add_lt (val_mul_lt_one_of_le_of_lt v hc1 da2)
          (val_mul_lt_one_of_le_of_lt v hc2 da1))
        (val_mul_lt_one_of_le_of_lt v hc3 dp4))
      (val_mul_lt_one_of_le_of_lt v hc4 dp3))
    (val_mul_lt_one_of_le_of_lt v hc5 dp2)

/-! ## Part 2: Lemma 3.2(L2) — Regular Double Collision -/

/-- Exact rational expansion at `z₁` for a regular double collision
    `Φ♯'(z) = (z - z₁)(z - z₂) B(z)` with `x = z₁ - z₂`, `Φ₂♯ = x B`, `Φ₃♯ = 2 B + 2 x B'`,
    `Φ₄♯ = 6 B' + x R₄`. -/
theorem lemma_3_2_L2_h1_expansion {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {x B : K} (hx : x ≠ 0) (hB : B ≠ 0) (Bp R4 a1 a2 : K) :
    x ^ 3 * hSharp a1 a2 (x * B) (2 * B + 2 * x * Bp) (6 * Bp + x * R4) =
      -5 / (6 * B) + x * (a1 / B - 11 * Bp / (12 * B ^ 2)) +
        x ^ 2 * (-a2 / (2 * B) + Bp * a1 / B ^ 2 + R4 / (8 * B ^ 2) - 5 * Bp ^ 2 / (6 * B ^ 3)) := by
  unfold hSharp
  have ⟨_, h6, h8, h12, h24⟩ := ne_zero_of_2_3 h2 h3
  field_simp [h2, h3, h6, h8, h12, h24, hx, hB]
  ring

/-- Exact rational expansion at `z₂ = z₁ - x` in terms of `B₂ = B(z₂)` and `B'₂ = B'(z₂)`,
    where `Φ₂♯(z₂) = -x B₂`, `Φ₃♯(z₂) = 2 B₂ - 2 x B'₂`, `Φ₄♯(z₂) = 6 B'₂ - 3 x rB₂`,
    `a₁(z₂) = a₁ + x ra₁`, `a₂(z₂) = a₂ + x ra₂`. -/
theorem lemma_3_2_L2_h2_local_expansion {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {x B2 : K} (hx : x ≠ 0) (hB2 : B2 ≠ 0) (Bp2 rB2 a1_2 a2_2 : K) :
    x ^ 3 * hSharp a1_2 a2_2 (-x * B2) (2 * B2 - 2 * x * Bp2) (6 * Bp2 - 3 * x * rB2) =
      5 / (6 * B2) + x * (a1_2 / B2 - 11 * Bp2 / (12 * B2 ^ 2)) +
        x ^ 2 * (a2_2 / (2 * B2) - Bp2 * a1_2 / B2 ^ 2 - 3 * rB2 / (8 * B2 ^ 2) +
          5 * Bp2 ^ 2 / (6 * B2 ^ 3)) := by
  unfold hSharp
  have ⟨_, h6, h8, h12, h24⟩ := ne_zero_of_2_3 h2 h3
  field_simp [h2, h3, h6, h8, h12, h24, hx, hB2]
  ring

/-- Exact algebraic expansion of `x³ h♯(z₂)` around `z₁` after substituting
    `B₂ = B - x B' + x² rB`, `B'₂ = B' + x rB'`, `a₁(z₂) = a₁ + x ra₁`, `a₂(z₂) = a₂ + x ra₂`:
    explains the exact `5/6 - 11/12 = -1/12` shift to `5/(6B) + x(a₁/B - B'/(12 B²)) + O(x²)`. -/
theorem lemma_3_2_L2_h2_taylor_shift {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {x B Bp rB : K} (hx : x ≠ 0) (hB : B ≠ 0) (hB2 : B - x * Bp + x ^ 2 * rB ≠ 0)
    (rBp rB2 a1 a2 ra1 ra2 : K) :
    let B2 := B - x * Bp + x ^ 2 * rB
    let Bp2 := Bp + x * rBp
    let h2v := hSharp (a1 + x * ra1) (a2 + x * ra2) (-x * B2) (2 * B2 - 2 * x * Bp2)
      (6 * Bp2 - 3 * x * rB2)
    x ^ 3 * h2v - (5 / (6 * B) + x * (a1 / B - Bp / (12 * B ^ 2))) =
      x ^ 2 * (
        (5 * Bp ^ 2 - 5 * B * rB - 5 * x * Bp * rB) / (6 * B ^ 2 * B2) +
        (B * ra1 + Bp * a1 - x * a1 * rB) / (B * B2) -
        11 * (B ^ 2 * rBp + 2 * B * Bp ^ 2 - 2 * x * B * Bp * rB - x * Bp ^ 3 +
          2 * x ^ 2 * Bp ^ 2 * rB - x ^ 3 * Bp * rB ^ 2) / (12 * B ^ 2 * B2 ^ 2) +
        ((a2 + x * ra2) / (2 * B2) - Bp2 * (a1 + x * ra1) / B2 ^ 2 -
          3 * rB2 / (8 * B2 ^ 2) + 5 * Bp2 ^ 2 / (6 * B2 ^ 3))) := by
  intro B2 Bp2 h2v
  have hloc := lemma_3_2_L2_h2_local_expansion h2 h3 hx hB2 Bp2 rB2 (a1 + x * ra1) (a2 + x * ra2)
  change x ^ 3 * h2v = _ at hloc
  rw [hloc]
  have ⟨_, h6, _, h12, _⟩ := ne_zero_of_2_3 h2 h3
  have hB2' : B2 ≠ 0 := hB2
  have h5_6 : 5 / (6 * B2) - 5 / (6 * B) - 5 * x * Bp / (6 * B ^ 2) =
      x ^ 2 * ((5 * Bp ^ 2 - 5 * B * rB - 5 * x * Bp * rB) / (6 * B ^ 2 * B2)) := by
    field_simp [h6, hB, hB2']
    dsimp only [B2]
    ring
  have ha1_d : (a1 + x * ra1) / B2 - a1 / B =
      x * ((B * ra1 + Bp * a1 - x * a1 * rB) / (B * B2)) := by
    field_simp [hB, hB2']
    dsimp only [B2]
    ring
  have hBp_d : Bp2 / B2 ^ 2 - Bp / B ^ 2 =
      x * ((B ^ 2 * rBp + 2 * B * Bp ^ 2 - 2 * x * B * Bp * rB - x * Bp ^ 3 +
        2 * x ^ 2 * Bp ^ 2 * rB - x ^ 3 * Bp * rB ^ 2) / (B ^ 2 * B2 ^ 2)) := by
    field_simp [hB, hB2']
    dsimp only [B2, Bp2]
    ring
  have h11_12 : 11 * (B ^ 2 * rBp + 2 * B * Bp ^ 2 - 2 * x * B * Bp * rB - x * Bp ^ 3 +
        2 * x ^ 2 * Bp ^ 2 * rB - x ^ 3 * Bp * rB ^ 2) / (12 * B ^ 2 * B2 ^ 2) =
      (11 / 12 : K) * ((B ^ 2 * rBp + 2 * B * Bp ^ 2 - 2 * x * B * Bp * rB - x * Bp ^ 3 +
        2 * x ^ 2 * Bp ^ 2 * rB - x ^ 3 * Bp * rB ^ 2) / (B ^ 2 * B2 ^ 2)) := by
    field_simp [h12, hB, hB2']
  have hcombine :
      5 / (6 * B2) + x * ((a1 + x * ra1) / B2 - 11 * Bp2 / (12 * B2 ^ 2)) -
        (5 / (6 * B) + x * (a1 / B - Bp / (12 * B ^ 2))) =
      (5 / (6 * B2) - 5 / (6 * B) - 5 * x * Bp / (6 * B ^ 2)) +
        x * ((a1 + x * ra1) / B2 - a1 / B) -
        (11 / 12 : K) * x * (Bp2 / B2 ^ 2 - Bp / B ^ 2) := by
    field_simp [h2, h3, h6, h12, hB, hB2']
    ring
  rw [h11_12]
  linear_combination hcombine + h5_6 + x * ha1_d - (11 / 12 : K) * x * hBp_d

/-- **Lemma 3.2(L2) (Regular double collision congruences, non-integrality, and separation):**
    Assuming `v 2 = v 3 = v 5 = 1`, `x = z₁ - z₂ ∈ 𝔪_v \ {0}`, `B(z₁) ∈ 𝒪_vˣ`, and integral
    regular Taylor coefficients at `z₁` and `z₂`, with `χ = (A'/A)/B - B'/(2 B²)`:
    1. `x³ (h♯(z₁) - h♯(z₂)) ≡ -5 / (3 B) (mod 𝔪_v)`,
    2. `x² (h♯(z₁) + h♯(z₂)) ≡ 2 χ (mod 𝔪_v)`,
    3. Neither `h♯(z₁)` nor `h♯(z₂)` is integral (`1 < v h₁` and `1 < v h₂`),
    4. `h♯(z₁) ≠ h♯(z₂)`. -/
theorem lemma_3_2_L2_congruences_and_separation {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) (h5 : v (5 : K) = 1)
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
  intro B2 Bp2 h1 h2v chi
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have hBne : B ≠ 0 := ne_zero_of_val_eq_one v hB
  have ⟨h4, h6, h8, _, h12, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hxl : v x ≤ 1 := hxm.le
  have hBl : v B ≤ 1 := hB.le
  let mul1 := @val_mul_le_one _ _ _ _ v
  let pow1 := @val_pow_le_one _ _ _ _ v
  -- `B2 = B - x*Bp + x^2*rB` is a unit
  have hB2 : v B2 = 1 := by
    have hsub : v (x * Bp - x ^ 2 * rB) < 1 :=
      v.map_sub_lt (val_mul_lt_one_of_lt_of_le v hxm hBp)
        (val_mul_lt_one_of_lt_of_le v (val_sq_lt_one v hxm) hrB)
    have heq : B2 = B - (x * Bp - x ^ 2 * rB) := by dsimp only [B2]; ring
    rw [heq]
    exact val_sub_unit_lt v hB hsub
  have hB2ne : B2 ≠ 0 := ne_zero_of_val_eq_one v hB2
  have hB2l : v B2 ≤ 1 := hB2.le
  have hBp2 : v Bp2 ≤ 1 := v.map_add_le hBp (mul1 hxl hrBp)
  -- Define integral remainders `E1` and `E2` such that:
  -- `x^3 h1 = -5/(6B) + x(a1/B - 11 Bp/(12 B^2)) + x^2 E1`
  -- `x^3 h2v = 5/(6B) + x(a1/B - Bp/(12 B^2)) + x^2 E2`
  set E1 : K := -a2 / (2 * B) + Bp * a1 / B ^ 2 + R4 / (8 * B ^ 2) - 5 * Bp ^ 2 / (6 * B ^ 3)
  set E2 : K :=
    (5 * Bp ^ 2 - 5 * B * rB - 5 * x * Bp * rB) / (6 * B ^ 2 * B2) +
    (B * ra1 + Bp * a1 - x * a1 * rB) / (B * B2) -
    11 * (B ^ 2 * rBp + 2 * B * Bp ^ 2 - 2 * x * B * Bp * rB - x * Bp ^ 3 +
      2 * x ^ 2 * Bp ^ 2 * rB - x ^ 3 * Bp * rB ^ 2) / (12 * B ^ 2 * B2 ^ 2) +
    ((a2 + x * ra2) / (2 * B2) - Bp2 * (a1 + x * ra1) / B2 ^ 2 -
      3 * rB2 / (8 * B2 ^ 2) + 5 * Bp2 ^ 2 / (6 * B2 ^ 3))
  have hh1 : x ^ 3 * h1 = -5 / (6 * B) + x * (a1 / B - 11 * Bp / (12 * B ^ 2)) + x ^ 2 * E1 :=
    lemma_3_2_L2_h1_expansion h2ne h3ne hx0 hBne Bp R4 a1 a2
  have hh2_diff : x ^ 3 * h2v - (5 / (6 * B) + x * (a1 / B - Bp / (12 * B ^ 2))) = x ^ 2 * E2 :=
    lemma_3_2_L2_h2_taylor_shift h2ne h3ne hx0 hBne hB2ne rBp rB2 a1 a2 ra1 ra2
  have hh2 : x ^ 3 * h2v = 5 / (6 * B) + x * (a1 / B - Bp / (12 * B ^ 2)) + x ^ 2 * E2 := by
    linear_combination hh2_diff
  -- Show `v E1 ≤ 1` and `v E2 ≤ 1`
  have hE1 : v E1 ≤ 1 := by
    refine v.map_sub_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_
    · exact val_div_le_one v (by rw [v.map_neg]; exact ha2) (val_mul_unit v h2 hB)
    · exact val_div_le_one v (mul1 hBp ha1) (val_eq_one_of_pow v hB 2)
    · exact val_div_le_one v hR4 (val_mul_unit v h8 (val_eq_one_of_pow v hB 2))
    · exact val_div_le_one v (by simpa using val_intCast_mul_le_one v 5 (pow1 hBp 2))
        (val_mul_unit v h6 (val_eq_one_of_pow v hB 3))
  have hE2 : v E2 ≤ 1 := by
    have hT1 : v ((5 * Bp ^ 2 - 5 * B * rB - 5 * x * Bp * rB) / (6 * B ^ 2 * B2)) ≤ 1 := by
      refine val_div_le_one v (v.map_sub_le (v.map_sub_le ?_ ?_) ?_)
        (val_mul_unit v (val_mul_unit v h6 (val_eq_one_of_pow v hB 2)) hB2)
      · simpa using val_intCast_mul_le_one v 5 (pow1 hBp 2)
      · have : 5 * B * rB = ((5 : ℤ) : K) * (B * rB) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 5 (mul1 hBl hrB)
      · have : 5 * x * Bp * rB = ((5 : ℤ) : K) * (x * (Bp * rB)) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 5 (mul1 hxl (mul1 hBp hrB))
    have hT2 : v ((B * ra1 + Bp * a1 - x * a1 * rB) / (B * B2)) ≤ 1 := by
      refine val_div_le_one v (v.map_sub_le (v.map_add_le (mul1 hBl hra1) (mul1 hBp ha1)) ?_)
        (val_mul_unit v hB hB2)
      exact mul1 (mul1 hxl ha1) hrB
    have hT3 : v (11 * (B ^ 2 * rBp + 2 * B * Bp ^ 2 - 2 * x * B * Bp * rB - x * Bp ^ 3 +
        2 * x ^ 2 * Bp ^ 2 * rB - x ^ 3 * Bp * rB ^ 2) / (12 * B ^ 2 * B2 ^ 2)) ≤ 1 := by
      refine val_div_le_one v ?_
        (val_mul_unit v (val_mul_unit v h12 (val_eq_one_of_pow v hB 2)) (val_eq_one_of_pow v hB2 2))
      have hpoly11 : v (B ^ 2 * rBp + 2 * B * Bp ^ 2 - 2 * x * B * Bp * rB - x * Bp ^ 3 +
          2 * x ^ 2 * Bp ^ 2 * rB - x ^ 3 * Bp * rB ^ 2) ≤ 1 := by
        refine v.map_sub_le (v.map_add_le (v.map_sub_le (v.map_sub_le (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_
        · exact mul1 (pow1 hBl 2) hrBp
        · have : 2 * B * Bp ^ 2 = ((2 : ℤ) : K) * (B * Bp ^ 2) := by push_cast; ring
          rw [this]; exact val_intCast_mul_le_one v 2 (mul1 hBl (pow1 hBp 2))
        · have : 2 * x * B * Bp * rB = ((2 : ℤ) : K) * (x * (B * (Bp * rB))) := by push_cast; ring
          rw [this]; exact val_intCast_mul_le_one v 2 (mul1 hxl (mul1 hBl (mul1 hBp hrB)))
        · exact mul1 hxl (pow1 hBp 3)
        · have : 2 * x ^ 2 * Bp ^ 2 * rB = ((2 : ℤ) : K) * (x ^ 2 * (Bp ^ 2 * rB)) := by
            push_cast; ring
          rw [this]; exact val_intCast_mul_le_one v 2 (mul1 (pow1 hxl 2) (mul1 (pow1 hBp 2) hrB))
        · exact mul1 (mul1 (pow1 hxl 3) hBp) (pow1 hrB 2)
      simpa using val_intCast_mul_le_one v 11 hpoly11
    have hT4 : v ((a2 + x * ra2) / (2 * B2) - Bp2 * (a1 + x * ra1) / B2 ^ 2 -
        3 * rB2 / (8 * B2 ^ 2) + 5 * Bp2 ^ 2 / (6 * B2 ^ 3)) ≤ 1 := by
      refine v.map_add_le (v.map_sub_le (v.map_sub_le ?_ ?_) ?_) ?_
      · exact val_div_le_one v (v.map_add_le ha2 (mul1 hxl hra2)) (val_mul_unit v h2 hB2)
      · exact val_div_le_one v (mul1 hBp2 (v.map_add_le ha1 (mul1 hxl hra1)))
          (val_eq_one_of_pow v hB2 2)
      · exact val_div_le_one v (by simpa using val_intCast_mul_le_one v 3 hrB2)
          (val_mul_unit v h8 (val_eq_one_of_pow v hB2 2))
      · exact val_div_le_one v (by simpa using val_intCast_mul_le_one v 5 (pow1 hBp2 2))
          (val_mul_unit v h6 (val_eq_one_of_pow v hB2 3))
    exact v.map_add_le (v.map_sub_le (v.map_add_le hT1 hT2) hT3) hT4
  -- (1) Difference congruence: `x^3 (h1 - h2v) - (-5/(3B)) = x * (-5 Bp / (6 B^2) + x (E1 - E2))`
  have hdiff_eq : x ^ 3 * (h1 - h2v) - (-5 / (3 * B)) =
      x * (-5 * Bp / (6 * B ^ 2) + x * (E1 - E2)) := by
    have hsub : x ^ 3 * (h1 - h2v) =
        (-5 / (6 * B) + x * (a1 / B - 11 * Bp / (12 * B ^ 2)) + x ^ 2 * E1) -
        (5 / (6 * B) + x * (a1 / B - Bp / (12 * B ^ 2)) + x ^ 2 * E2) := by
      linear_combination hh1 - hh2
    have ⟨_, h6ne, _, h12ne, _⟩ := ne_zero_of_2_3 h2ne h3ne
    rw [hsub]
    field_simp [h2ne, h3ne, h6ne, h12ne, hBne]
    ring
  have hpart1 : v (x ^ 3 * (h1 - h2v) - (-5 / (3 * B))) < 1 := by
    rw [hdiff_eq]
    refine val_mul_lt_one_of_lt_of_le v hxm (v.map_add_le ?_ (mul1 hxl (v.map_sub_le hE1 hE2)))
    have : -5 * Bp = ((-5 : ℤ) : K) * Bp := by push_cast; ring
    rw [this]
    exact val_div_le_one v (val_intCast_mul_le_one v (-5) hBp)
      (val_mul_unit v h6 (val_eq_one_of_pow v hB 2))
  -- (2) Sum congruence: `x^2 (h1 + h2v) - 2 chi = x * (E1 + E2)`
  have hsum_eq : x ^ 2 * (h1 + h2v) - 2 * chi = x * (E1 + E2) := by
    have hmulx : x * (x ^ 2 * (h1 + h2v) - 2 * chi) = x * (x * (E1 + E2)) := by
      have hadd : x ^ 3 * (h1 + h2v) =
          (-5 / (6 * B) + x * (a1 / B - 11 * Bp / (12 * B ^ 2)) + x ^ 2 * E1) +
          (5 / (6 * B) + x * (a1 / B - Bp / (12 * B ^ 2)) + x ^ 2 * E2) := by
        linear_combination hh1 + hh2
      have hchi_eq : 2 * x * chi =
          (-5 / (6 * B) + x * (a1 / B - 11 * Bp / (12 * B ^ 2))) +
          (5 / (6 * B) + x * (a1 / B - Bp / (12 * B ^ 2))) := by
        have ⟨_, h6ne, _, h12ne, _⟩ := ne_zero_of_2_3 h2ne h3ne
        dsimp only [chi]
        field_simp [h2ne, h3ne, h6ne, h12ne, hBne]
        ring
      linear_combination hadd - hchi_eq
    exact mul_left_cancel₀ hx0 hmulx
  have hpart2 : v (x ^ 2 * (h1 + h2v) - 2 * chi) < 1 := by
    rw [hsum_eq]
    exact val_mul_lt_one_of_lt_of_le v hxm (v.map_add_le hE1 hE2)
  -- (3) Neither `h1` nor `h2v` is integral: `v (x^3 h1) = 1` and `v (x^3 h2v) = 1`,
  --     while `0 < v (x^3) < 1`, hence `1 < v h1` and `1 < v h2v`!
  have hx3_pos : 0 < v (x ^ 3) := v.pos_iff.mpr (pow_ne_zero 3 hx0)
  have hx3_lt1 : v (x ^ 3) < 1 := by
    rw [v.map_pow]
    simpa only [pow_zero] using val_pow_lt_of_lt_one (v.pos_iff.mpr hx0) hxm (by omega : 0 < 3)
  have h_lead_unit : v (5 / (6 * B)) = 1 := by
    rw [v.map_div, h5, val_mul_unit v h6 hB, div_one]
  have h1_rem_lt : v (x * (a1 / B - 11 * Bp / (12 * B ^ 2)) + x ^ 2 * E1) < 1 := by
    refine v.map_add_lt (val_mul_lt_one_of_lt_of_le v hxm ?_)
      (val_mul_lt_one_of_lt_of_le v (val_sq_lt_one v hxm) hE1)
    refine v.map_sub_le (val_div_le_one v ha1 hB) ?_
    exact val_div_le_one v (by simpa using val_intCast_mul_le_one v 11 hBp)
      (val_mul_unit v h12 (val_eq_one_of_pow v hB 2))
  have hv_x3h1 : v (x ^ 3 * h1) = 1 := by
    rw [hh1, add_assoc]
    have hneg_u : v (-5 / (6 * B)) = 1 := by
      have : (-5 : K) / (6 * B) = -(5 / (6 * B)) := by ring
      rw [this, v.map_neg, h_lead_unit]
    exact val_add_unit_lt v hneg_u h1_rem_lt
  have hpart3a : 1 < v h1 := by
    by_contra hle
    push Not at hle
    have : v (x ^ 3 * h1) < 1 := val_mul_lt_one_of_lt_of_le v hx3_lt1 hle
    exact lt_irrefl (1 : Γ₀) (hv_x3h1 ▸ this)
  have h2_rem_lt : v (x * (a1 / B - Bp / (12 * B ^ 2)) + x ^ 2 * E2) < 1 := by
    refine v.map_add_lt (val_mul_lt_one_of_lt_of_le v hxm ?_)
      (val_mul_lt_one_of_lt_of_le v (val_sq_lt_one v hxm) hE2)
    exact v.map_sub_le (val_div_le_one v ha1 hB)
      (val_div_le_one v hBp (val_mul_unit v h12 (val_eq_one_of_pow v hB 2)))
  have hv_x3h2 : v (x ^ 3 * h2v) = 1 := by
    rw [hh2, add_assoc]
    exact val_add_unit_lt v h_lead_unit h2_rem_lt
  have hpart3b : 1 < v h2v := by
    by_contra hle
    push Not at hle
    have : v (x ^ 3 * h2v) < 1 := val_mul_lt_one_of_lt_of_le v hx3_lt1 hle
    exact lt_irrefl (1 : Γ₀) (hv_x3h2 ▸ this)
  -- (4) `h1 ≠ h2v`: if `h1 = h2v`, part (1) gives `v (5/(3B)) < 1`, contradicting `v (5/(3B)) = 1`!
  have hpart4 : h1 ≠ h2v := by
    intro heq
    rw [heq, sub_self, mul_zero, zero_sub, v.map_neg] at hpart1
    have h53 : v (-5 / (3 * B)) = 1 := by
      have : (-5 : K) / (3 * B) = -(5 / (3 * B)) := by ring
      rw [this, v.map_neg, v.map_div, h5, val_mul_unit v h3 hB, div_one]
    exact lt_irrefl (1 : Γ₀) (h53 ▸ hpart1)
  exact ⟨hpart1, hpart2, hpart3a, hpart3b, hpart4⟩

/-! ## Part 3: Lemma 3.2(L3) — Simple Pole Expansion and Exact `γ = 0` Finite Correction -/

/-- Exact rational remainder numerator for Lemma 3.2(L3) at a simple pole `z₀` with adjacent root
    `z₁ = z₀ + w` satisfying `ρ + w ψ(z₁) = 0` (so `ρ = -w ψ₀`), derivatives `ψ₀, ψ₁, ψ₂, ψ₃`
    at `z₁`, and amplitude logarithmic derivative `A'/A = γ/w + α₀`,
    `A''/A = γ(γ - 1)/w² + 2 γ α₀/w + (α₀² + α₁)`. -/
def l3RemNum {R : Type*} [CommRing R] (γ w ψ0 ψ1 ψ2 ψ3 α0 α1 : R) : R :=
  -12 * ψ0 ^ 2 * (γ + 1) * (2 * α0 * ψ0 - γ * ψ1 - 2 * ψ1) +
  w * (-12 * α0 ^ 2 * ψ0 ^ 3 - 24 * α0 ^ 2 * ψ0 ^ 2 * ψ1 * w - 12 * α0 ^ 2 * ψ0 * ψ1 ^ 2 * w ^ 2 -
    48 * α0 * γ * ψ0 ^ 2 * ψ1 - 24 * α0 * γ * ψ0 * ψ1 ^ 2 * w - 24 * α0 * ψ0 ^ 2 * ψ1 +
    12 * α0 * ψ0 ^ 2 * ψ2 * w + 12 * α0 * ψ0 * ψ1 * ψ2 * w ^ 2 - 12 * α1 * ψ0 ^ 3 -
    24 * α1 * ψ0 ^ 2 * ψ1 * w - 12 * α1 * ψ0 * ψ1 ^ 2 * w ^ 2 + 24 * γ ^ 2 * ψ0 * ψ1 ^ 2 +
    12 * γ ^ 2 * ψ1 ^ 3 * w + 12 * γ * ψ0 ^ 2 * ψ2 + 48 * γ * ψ0 * ψ1 ^ 2 +
    12 * γ * ψ0 * ψ1 * ψ2 * w + 12 * γ * ψ1 ^ 3 * w + 20 * ψ0 ^ 2 * ψ2 + 3 * ψ0 ^ 2 * ψ3 * w +
    6 * ψ0 * ψ1 ^ 2 + 3 * ψ0 * ψ1 * ψ3 * w ^ 2 - 5 * ψ0 * ψ2 ^ 2 * w ^ 2 + 2 * ψ1 ^ 3 * w)

/-- **Lemma 3.2(L3) (Exact simple-pole expansion):**
    Substituting `ρ = -w ψ₀` (the exact root equation `ρ/w + ψ(z₁) = 0`),
    `Φ₂♯ = -ρ/w² + ψ₁`, `Φ₃♯ = 2ρ/w³ + ψ₂`, `Φ₄♯ = -6ρ/w⁴ + ψ₃`,
    `A'/A = γ/w + α₀`, `A''/A = γ(γ - 1)/w² + 2 γ α₀/w + (α₀² + α₁)` into `hSharp` yields the
    exact algebraic identity `h♯(z₁) = (6γ² + 6γ + 1)/(12 ρ) + ε`, where
    `ε = l3RemNum γ w ψ0 ψ1 ψ2 ψ3 α0 α1 / (24 ψ₀ (ψ₀ + w ψ₁)³)` has ZERO pole in `w`. -/
theorem lemma_3_2_L3_exact_expansion {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {w ψ0 ψ1 : K} (hw : w ≠ 0) (hψ0 : ψ0 ≠ 0) (hq : ψ0 + w * ψ1 ≠ 0)
    (γ ψ2 ψ3 α0 α1 : K) :
    let ρ := -w * ψ0
    let p2 := -ρ / w ^ 2 + ψ1
    let p3 := 2 * ρ / w ^ 3 + ψ2
    let p4 := -6 * ρ / w ^ 4 + ψ3
    let a1 := γ / w + α0
    let a2 := γ * (γ - 1) / w ^ 2 + 2 * γ * α0 / w + (α0 ^ 2 + α1)
    hSharp a1 a2 p2 p3 p4 =
      (6 * γ ^ 2 + 6 * γ + 1) / (12 * ρ) +
        l3RemNum γ w ψ0 ψ1 ψ2 ψ3 α0 α1 / (24 * ψ0 * (ψ0 + w * ψ1) ^ 3) := by
  intro ρ p2 p3 p4 a1 a2
  have hp2_eq : p2 = (ψ0 + w * ψ1) / w := by
    dsimp only [p2, ρ]
    field_simp [hw]
  have ⟨_, _, h8, h12, h24⟩ := ne_zero_of_2_3 h2 h3
  unfold hSharp l3RemNum
  rw [hp2_eq]
  dsimp only [p3, p4, a1, a2, ρ]
  field_simp [h2, h3, h8, h12, h24, hw, hψ0, hq]
  ring

/-- **Lemma 3.2(L3) (`γ = 0` exact finite correction and residue):**
    At `γ = 0` (the poles `P(z) Q(z) = 0`), with `v 2 = v 3 = 1`, `v ψ₀ = 1`, `w ∈ 𝔪_v \ {0}`,
    and integral `ψ₁, ψ₂, ψ₃, α₀, α₁ ∈ 𝒪_v`, the finite correction
    `ε = h♯(z₁) - 1/(12 ρ)` is integral (`v ε ≤ 1`) and satisfies
    `ε ≡ ψ₁ / ψ₀² - α₀ / ψ₀ (mod 𝔪_v)`.
    Moreover, expanding `ψ₀ = c + w d + w² rψ`, `ψ₁ = d + w rψ₁`, `α₀ = a₀ + w ra₀` at the base
    pole `z₀` with `c = ψ(z₀) ∈ 𝒪_vˣ`, `ε ≡ d / c² - a₀ / c = ψ'(z₀)/ψ(z₀)² - (A'/A)(z₀)/ψ(z₀) (mod 𝔪_v)`. -/
theorem lemma_3_2_L3_gamma_zero_residue {K Γ₀ : Type*} [Field K]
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
    let ε := hSharp α0 (α0 ^ 2 + α1) p2 p3 p4 - 1 / (12 * ρ)
    v ε ≤ 1 ∧ v (ε - (ψ1 / ψ0 ^ 2 - α0 / ψ0)) < 1 := by
  intro ρ p2 p3 p4 ε
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have hψ0ne : ψ0 ≠ 0 := ne_zero_of_val_eq_one v hψ0
  have ⟨_, _, _, _, _, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hwl : v w ≤ 1 := hwm.le
  have hψ0l : v ψ0 ≤ 1 := hψ0.le
  have hq : v (ψ0 + w * ψ1) = 1 :=
    val_add_unit_lt v hψ0 (val_mul_lt_one_of_lt_of_le v hwm hψ1)
  have hqne : ψ0 + w * ψ1 ≠ 0 := ne_zero_of_val_eq_one v hq
  have hexp := lemma_3_2_L3_exact_expansion h2ne h3ne hw0 hψ0ne hqne 0 ψ2 ψ3 α0 α1
  have hε_eq : ε = l3RemNum 0 w ψ0 ψ1 ψ2 ψ3 α0 α1 / (24 * ψ0 * (ψ0 + w * ψ1) ^ 3) := by
    dsimp only at hexp
    have ha1_0 : (0 : K) / w + α0 = α0 := by simp
    have ha2_0 : (0 : K) * (0 - 1) / w ^ 2 + 2 * 0 * α0 / w + (α0 ^ 2 + α1) = α0 ^ 2 + α1 := by
      simp
    have hlead0 : (6 * (0 : K) ^ 2 + 6 * 0 + 1) / (12 * (-w * ψ0)) = 1 / (12 * (-w * ψ0)) := by
      norm_num
    rw [ha1_0, ha2_0, hlead0] at hexp
    dsimp only [ε, p2, p3, p4, ρ]
    linear_combination hexp
  have hden2 : v (24 * ψ0 ^ 2 * (ψ0 + w * ψ1) ^ 3) = 1 :=
    val_mul_unit v (val_mul_unit v h24 (val_eq_one_of_pow v hψ0 2)) (val_eq_one_of_pow v hq 3)
  have hden2_ne : (24 : K) * ψ0 ^ 2 * (ψ0 + w * ψ1) ^ 3 ≠ 0 := ne_zero_of_val_eq_one v hden2
  set N0 : K :=
    -12 * α0 ^ 2 * ψ0 ^ 4 - 24 * α0 ^ 2 * ψ0 ^ 3 * ψ1 * w - 12 * α0 ^ 2 * ψ0 ^ 2 * ψ1 ^ 2 * w ^ 2 +
    48 * α0 * ψ0 ^ 3 * ψ1 + 12 * α0 * ψ0 ^ 3 * ψ2 * w + 72 * α0 * ψ0 ^ 2 * ψ1 ^ 2 * w +
    12 * α0 * ψ0 ^ 2 * ψ1 * ψ2 * w ^ 2 + 24 * α0 * ψ0 * ψ1 ^ 3 * w ^ 2 - 12 * α1 * ψ0 ^ 4 -
    24 * α1 * ψ0 ^ 3 * ψ1 * w - 12 * α1 * ψ0 ^ 2 * ψ1 ^ 2 * w ^ 2 + 20 * ψ0 ^ 3 * ψ2 +
    3 * ψ0 ^ 3 * ψ3 * w - 66 * ψ0 ^ 2 * ψ1 ^ 2 + 3 * ψ0 ^ 2 * ψ1 * ψ3 * w ^ 2 -
    5 * ψ0 ^ 2 * ψ2 ^ 2 * w ^ 2 - 70 * ψ0 * ψ1 ^ 3 * w - 24 * ψ1 ^ 4 * w ^ 2
  have hdiff_id : ε - (ψ1 / ψ0 ^ 2 - α0 / ψ0) = w * N0 / (24 * ψ0 ^ 2 * (ψ0 + w * ψ1) ^ 3) := by
    rw [hε_eq]
    unfold l3RemNum
    dsimp only [N0]
    have h24ne : (24 : K) ≠ 0 := ne_zero_of_val_eq_one v h24
    set q := ψ0 + w * ψ1
    have hqne' : q ≠ 0 := hqne
    field_simp [h24ne, hψ0ne, hqne']
    dsimp only [q]
    ring
  let mul1 := @val_mul_le_one _ _ _ _ v
  let pow1 := @val_pow_le_one _ _ _ _ v
  -- Bound `v N0 ≤ 1` (compactly grouped into 4 blocks!)
  have hN0_eq : N0 =
      -12 * (α0 ^ 2 + α1) * ψ0 ^ 2 * (ψ0 + w * ψ1) ^ 2 +
      12 * α0 * ψ0 * (4 * ψ0 ^ 2 * ψ1 + ψ0 ^ 2 * ψ2 * w + 6 * ψ0 * ψ1 ^ 2 * w +
        ψ0 * ψ1 * ψ2 * w ^ 2 + 2 * ψ1 ^ 3 * w ^ 2) +
      ψ0 ^ 2 * (20 * ψ0 * ψ2 + 3 * ψ0 * ψ3 * w + 3 * ψ1 * ψ3 * w ^ 2 - 5 * ψ2 ^ 2 * w ^ 2) -
      ψ1 ^ 2 * (66 * ψ0 ^ 2 + 70 * ψ0 * ψ1 * w + 24 * ψ1 ^ 2 * w ^ 2) := by
    dsimp only [N0]
    ring
  have hN0 : v N0 ≤ 1 := by
    rw [hN0_eq]
    have hb1 : v (-12 * (α0 ^ 2 + α1) * ψ0 ^ 2 * (ψ0 + w * ψ1) ^ 2) ≤ 1 := by
      have : -12 * (α0 ^ 2 + α1) * ψ0 ^ 2 * (ψ0 + w * ψ1) ^ 2 =
          ((-12 : ℤ) : K) * ((α0 ^ 2 + α1) * (ψ0 ^ 2 * (ψ0 + w * ψ1) ^ 2)) := by push_cast; ring
      rw [this]
      exact val_intCast_mul_le_one v _
        (mul1 (v.map_add_le (pow1 hα0 2) hα1) (mul1 (pow1 hψ0l 2) (pow1 hq.le 2)))
    have hb2 : v (12 * α0 * ψ0 * (4 * ψ0 ^ 2 * ψ1 + ψ0 ^ 2 * ψ2 * w + 6 * ψ0 * ψ1 ^ 2 * w +
        ψ0 * ψ1 * ψ2 * w ^ 2 + 2 * ψ1 ^ 3 * w ^ 2)) ≤ 1 := by
      have : 12 * α0 * ψ0 * (4 * ψ0 ^ 2 * ψ1 + ψ0 ^ 2 * ψ2 * w + 6 * ψ0 * ψ1 ^ 2 * w +
          ψ0 * ψ1 * ψ2 * w ^ 2 + 2 * ψ1 ^ 3 * w ^ 2) =
          ((12 : ℤ) : K) * (α0 * (ψ0 * (4 * ψ0 ^ 2 * ψ1 + ψ0 ^ 2 * ψ2 * w +
            6 * ψ0 * ψ1 ^ 2 * w + ψ0 * ψ1 * ψ2 * w ^ 2 + 2 * ψ1 ^ 3 * w ^ 2))) := by
        push_cast; ring
      rw [this]
      refine val_intCast_mul_le_one v _ (mul1 hα0 (mul1 hψ0l ?_))
      refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_
      · have : 4 * ψ0 ^ 2 * ψ1 = ((4 : ℤ) : K) * (ψ0 ^ 2 * ψ1) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 4 (mul1 (pow1 hψ0l 2) hψ1)
      · exact mul1 (mul1 (pow1 hψ0l 2) hψ2) hwl
      · have : 6 * ψ0 * ψ1 ^ 2 * w = ((6 : ℤ) : K) * (ψ0 * (ψ1 ^ 2 * w)) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 6 (mul1 hψ0l (mul1 (pow1 hψ1 2) hwl))
      · exact mul1 (mul1 (mul1 hψ0l hψ1) hψ2) (pow1 hwl 2)
      · have : 2 * ψ1 ^ 3 * w ^ 2 = ((2 : ℤ) : K) * (ψ1 ^ 3 * w ^ 2) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 2 (mul1 (pow1 hψ1 3) (pow1 hwl 2))
    have hb3 : v (ψ0 ^ 2 * (20 * ψ0 * ψ2 + 3 * ψ0 * ψ3 * w + 3 * ψ1 * ψ3 * w ^ 2 -
        5 * ψ2 ^ 2 * w ^ 2)) ≤ 1 := by
      refine mul1 (pow1 hψ0l 2) (v.map_sub_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_)
      · have : 20 * ψ0 * ψ2 = ((20 : ℤ) : K) * (ψ0 * ψ2) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 20 (mul1 hψ0l hψ2)
      · have : 3 * ψ0 * ψ3 * w = ((3 : ℤ) : K) * (ψ0 * (ψ3 * w)) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 3 (mul1 hψ0l (mul1 hψ3 hwl))
      · have : 3 * ψ1 * ψ3 * w ^ 2 = ((3 : ℤ) : K) * (ψ1 * (ψ3 * w ^ 2)) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 3 (mul1 hψ1 (mul1 hψ3 (pow1 hwl 2)))
      · have : 5 * ψ2 ^ 2 * w ^ 2 = ((5 : ℤ) : K) * (ψ2 ^ 2 * w ^ 2) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 5 (mul1 (pow1 hψ2 2) (pow1 hwl 2))
    have hb4 : v (ψ1 ^ 2 * (66 * ψ0 ^ 2 + 70 * ψ0 * ψ1 * w + 24 * ψ1 ^ 2 * w ^ 2)) ≤ 1 := by
      refine mul1 (pow1 hψ1 2) (v.map_add_le (v.map_add_le ?_ ?_) ?_)
      · simpa using val_intCast_mul_le_one v 66 (pow1 hψ0l 2)
      · have : 70 * ψ0 * ψ1 * w = ((70 : ℤ) : K) * (ψ0 * (ψ1 * w)) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 70 (mul1 hψ0l (mul1 hψ1 hwl))
      · have : 24 * ψ1 ^ 2 * w ^ 2 = ((24 : ℤ) : K) * (ψ1 ^ 2 * w ^ 2) := by push_cast; ring
        rw [this]; exact val_intCast_mul_le_one v 24 (mul1 (pow1 hψ1 2) (pow1 hwl 2))
    exact v.map_sub_le (v.map_add_le (v.map_add_le hb1 hb2) hb3) hb4
  have hdiff_lt : v (ε - (ψ1 / ψ0 ^ 2 - α0 / ψ0)) < 1 := by
    rw [hdiff_id]
    exact val_div_lt_one v (val_mul_lt_one_of_lt_of_le v hwm hN0) hden2
  have hmain_le : v (ψ1 / ψ0 ^ 2 - α0 / ψ0) ≤ 1 :=
    v.map_sub_le (val_div_le_one v hψ1 (val_eq_one_of_pow v hψ0 2)) (val_div_le_one v hα0 hψ0)
  have hε_le : v ε ≤ 1 := by
    have : ε = (ε - (ψ1 / ψ0 ^ 2 - α0 / ψ0)) + (ψ1 / ψ0 ^ 2 - α0 / ψ0) := by ring
    rw [this]
    exact v.map_add_le hdiff_lt.le hmain_le
  exact ⟨hε_le, hdiff_lt⟩

/-- Companion base-point specialization for Lemma 3.2(L3) at `γ = 0`:
    replacing `(ψ₀, ψ₁, α₀)` evaluated at `z₁ = z₀ + w` by their base-point values
    `(c, d, a₀) = (ψ(z₀), ψ'(z₀), (A'/A)(z₀))` preserves the residue `d / c² - a₀ / c (mod 𝔪_v)`. -/
theorem lemma_3_2_L3_gamma_zero_basepoint {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {w c d a0 rψ rψ1 ra0 : K} (hwm : v w < 1) (hc : v c = 1)
    (hd : v d ≤ 1) (ha0 : v a0 ≤ 1) (hrψ : v rψ ≤ 1) (hrψ1 : v rψ1 ≤ 1) (hra0 : v ra0 ≤ 1) :
    let ψ0 := c + w * d + w ^ 2 * rψ
    let ψ1 := d + w * rψ1
    let α0 := a0 + w * ra0
    v ((ψ1 / ψ0 ^ 2 - α0 / ψ0) - (d / c ^ 2 - a0 / c)) < 1 := by
  intro ψ0 ψ1 α0
  have hwl : v w ≤ 1 := hwm.le
  have hcl : v c ≤ 1 := hc.le
  have hcne : c ≠ 0 := ne_zero_of_val_eq_one v hc
  let mul1 := @val_mul_le_one _ _ _ _ v
  let pow1 := @val_pow_le_one _ _ _ _ v
  have hψ0 : v ψ0 = 1 := by
    have : ψ0 = c + w * (d + w * rψ) := by dsimp only [ψ0]; ring
    rw [this]
    exact val_add_unit_lt v hc (val_mul_lt_one_of_lt_of_le v hwm (v.map_add_le hd (mul1 hwl hrψ)))
  have hψ0ne : ψ0 ≠ 0 := ne_zero_of_val_eq_one v hψ0
  have hden : v (c ^ 2 * ψ0 ^ 2) = 1 :=
    val_mul_unit v (val_eq_one_of_pow v hc 2) (val_eq_one_of_pow v hψ0 2)
  have hdiff : (ψ1 / ψ0 ^ 2 - α0 / ψ0) - (d / c ^ 2 - a0 / c) =
      w * (c ^ 2 * rψ1 - d * (d + w * rψ) * (c + ψ0) -
        c * ψ0 * (c * ra0 - a0 * (d + w * rψ))) / (c ^ 2 * ψ0 ^ 2) := by
    have hsub : ψ0 - c = w * (d + w * rψ) := by dsimp only [ψ0]; ring
    field_simp [hcne, hψ0ne]
    dsimp only [ψ0, ψ1, α0]
    ring
  rw [hdiff]
  refine val_div_lt_one v (val_mul_lt_one_of_lt_of_le v hwm ?_) hden
  have hdw : v (d + w * rψ) ≤ 1 := v.map_add_le hd (mul1 hwl hrψ)
  refine v.map_sub_le (v.map_sub_le (mul1 (pow1 hcl 2) hrψ1) ?_) ?_
  · exact mul1 (mul1 hd hdw) (v.map_add_le hcl hψ0.le)
  · exact mul1 (mul1 hcl hψ0.le) (v.map_sub_le (mul1 hcl hra0) (mul1 ha0 hdw))

/-! ## Part 4: Lemma 3.2(L4) — Double Pole Cluster, Resultants `19360` and `-500`, and Non-Integrality -/

/-- Homogeneous quadratic leading form `q_γ(X, Y)` of Paper 4, Lemma 3.2(L4):
    `q_γ(X, Y) = -6 γ (γ - 1) (X - Y)² - (9 - 12 γ) Y (X - Y) - 10 Y²`. -/
def qDoublePole {R : Type*} [CommRing R] (γ X Y : R) : R :=
  -6 * γ * (γ - 1) * (X - Y) ^ 2 - (9 - 12 * γ) * Y * (X - Y) - 10 * Y ^ 2

/-- Explicit formula `q_{-1}(X, Y) = -12 X² + 3 X Y - Y²`. -/
theorem qDoublePole_neg_one {R : Type*} [CommRing R] (X Y : R) :
    qDoublePole (-1 : R) X Y = -12 * X ^ 2 + 3 * X * Y - Y ^ 2 := by
  unfold qDoublePole
  ring

/-- Explicit formula `q_{-1/2}(X, Y) = -(9/2) X² - 6 X Y + (1/2) Y²` over any field with `2 ≠ 0`. -/
theorem qDoublePole_neg_half {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (X Y : K) :
    qDoublePole (-(1 / 2 : K)) X Y = -(9 / 2 : K) * X ^ 2 - 6 * X * Y + (1 / 2 : K) * Y ^ 2 := by
  unfold qDoublePole
  field_simp [h2]
  ring

/-- Exact 3-block remainder `R₄` in the double-pole identity
    `24 B₀³ ξ₁ (ξ₁ - ξ₂)³ h♯(ξ₁) = 2 B₀² q_γ(ξ₁, ξ₂) + l4Rem`. -/
def l4Rem {R : Type*} [CommRing R] (γ ξ1 ξ2 B0 B1 B2 α0 α1 : R) : R :=
  ξ1 ^ 2 * (ξ1 - ξ2) ^ 2 * (-12 * B0 ^ 2 * (α0 ^ 2 + α1) + 24 * B0 * B1 * α0 + 9 * B0 * B2 - 20 * B1 ^ 2) +
  ξ1 * (ξ1 - ξ2) ^ 2 * (-24 * γ * B0 ^ 2 * α0 + 24 * γ * B0 * B1) +
  ξ1 * (ξ1 - ξ2) * ξ2 * (24 * B0 ^ 2 * α0 - 22 * B0 * B1)

/-- **Lemma 3.2(L4) (Exact cleared double-pole cluster identity):**
    For `f(w) = w Φ♯'(w) = (w - ξ₁)(w - ξ₂) B(w)` evaluated at `w = ξ₁` with
    `f' = (ξ₁ - ξ₂) B₀`, `f'' = 2 B₀ + 2(ξ₁ - ξ₂) B₁`, `f''' = 6 B₁ + 3(ξ₁ - ξ₂) B₂`,
    `P₂ = f'`, `P₃ = ξ₁ f'' - 2 f'`, `P₄ = ξ₁² f''' - 3 ξ₁ f'' + 6 f'`, `Φ_j♯ = P_j / ξ₁^{j-1}`,
    `A'/A = γ/ξ₁ + α₀`, `A''/A = γ(γ - 1)/ξ₁² + 2 γ α₀/ξ₁ + (α₀² + α₁)`:
    `24 B₀³ ξ₁ (ξ₁ - ξ₂)³ h♯(ξ₁) = 2 B₀² q_γ(ξ₁, ξ₂) + l4Rem`,
    equivalently `12 B₀ ξ₁ (ξ₁ - ξ₂)³ h♯(ξ₁) = q_γ(ξ₁, ξ₂) + l4Rem / (2 B₀²)`. -/
theorem lemma_3_2_L4_exact_identity {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {ξ1 ξ2 B0 : K} (hξ1 : ξ1 ≠ 0) (hdiff : ξ1 - ξ2 ≠ 0) (hB0 : B0 ≠ 0)
    (γ B1 B2 α0 α1 : K) :
    let f1 := (ξ1 - ξ2) * B0
    let f2 := 2 * B0 + 2 * (ξ1 - ξ2) * B1
    let f3 := 6 * B1 + 3 * (ξ1 - ξ2) * B2
    let P2 := f1
    let P3 := ξ1 * f2 - 2 * f1
    let P4 := ξ1 ^ 2 * f3 - 3 * ξ1 * f2 + 6 * f1
    let a1 := γ / ξ1 + α0
    let a2 := γ * (γ - 1) / ξ1 ^ 2 + 2 * γ * α0 / ξ1 + (α0 ^ 2 + α1)
    let h := hSharp a1 a2 (P2 / ξ1) (P3 / ξ1 ^ 2) (P4 / ξ1 ^ 3)
    24 * B0 ^ 3 * ξ1 * (ξ1 - ξ2) ^ 3 * h = 2 * B0 ^ 2 * qDoublePole γ ξ1 ξ2 + l4Rem γ ξ1 ξ2 B0 B1 B2 α0 α1 ∧
    12 * B0 * ξ1 * (ξ1 - ξ2) ^ 3 * h = qDoublePole γ ξ1 ξ2 + l4Rem γ ξ1 ξ2 B0 B1 B2 α0 α1 / (2 * B0 ^ 2) := by
  intro f1 f2 f3 P2 P3 P4 a1 a2 h
  have hp2 : P2 / ξ1 ≠ 0 := div_ne_zero (mul_ne_zero hdiff hB0) hξ1
  have hcl := hSharp_cleared h2 h3 hp2 a1 a2 (P3 / ξ1 ^ 2) (P4 / ξ1 ^ 3)
  have hfirst : 24 * B0 ^ 3 * ξ1 * (ξ1 - ξ2) ^ 3 * h =
      2 * B0 ^ 2 * qDoublePole γ ξ1 ξ2 + l4Rem γ ξ1 ξ2 B0 B1 B2 α0 α1 := by
    have hmul : 24 * B0 ^ 3 * ξ1 * (ξ1 - ξ2) ^ 3 * h =
        ξ1 ^ 4 * (24 * (P2 / ξ1) ^ 3 * h) := by
      dsimp only [P2, f1]
      field_simp [hξ1]
    rw [hmul, hcl]
    unfold qDoublePole l4Rem
    dsimp only [P2, P3, P4, f1, f2, f3, a1, a2]
    field_simp [hξ1]
    ring
  refine ⟨hfirst, ?_⟩
  have h2B0 : 2 * B0 ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hB0)
  have hdiv : 12 * B0 * ξ1 * (ξ1 - ξ2) ^ 3 * h =
      (24 * B0 ^ 3 * ξ1 * (ξ1 - ξ2) ^ 3 * h) / (2 * B0 ^ 2) := by
    field_simp [h2, hB0]
    ring
  rw [hdiv, hfirst, add_div]
  congr 1
  field_simp [h2, hB0]

/-- Exact Sylvester resultant `Res_s(q_{-1}(s, 1), q_{-1}(1, s)) = 19,360` over `ℤ`, explicit
    Bézout polynomial identity, and unit certificate in `ZMod 1000003`. -/
theorem l4_resultant_neg_one :
    sylvesterQuadRes (-12 : ℤ) 3 (-1) (-1) 3 (-12) = 19360 ∧
    (∀ s : ℤ, (33 * s + 44) * qDoublePole (-1 : ℤ) s 1 +
      (-396 * s - 1617) * qDoublePole (-1 : ℤ) 1 s = 19360) ∧
    IsUnit (19360 : ZMod pMod) ∧ (19360 : ZMod pMod) ≠ 0 := by
  refine ⟨?_, ?_, isUnit_intCast_zmod_of_bezout (r := 19360) (u := 77118) (v := -1493) (by norm_num)⟩
  · rw [sylvesterQuadRes_reciprocal]; norm_num
  · intro s; rw [qDoublePole_neg_one, qDoublePole_neg_one]; ring

/-- Exact Sylvester resultant `Res_s(q_{-1/2}(s, 1), q_{-1/2}(1, s)) = -500` over `ℚ`, explicit
    Bézout polynomial identity, integer-cleared resultant `-8000` for `2 q_{-1/2}`, and unit
    certificate in `ZMod 1000003`. -/
theorem l4_resultant_neg_half :
    sylvesterQuadRes (-(9 / 2) : ℚ) (-6) (1 / 2) (1 / 2) (-6) (-(9 / 2)) = -500 ∧
    (∀ s : ℚ, (15 * s - 190) * qDoublePole (-(1 / 2) : ℚ) s 1 +
      (135 * s + 90) * qDoublePole (-(1 / 2) : ℚ) 1 s = -500) ∧
    sylvesterQuadRes (-9 : ℤ) (-12) 1 1 (-12) (-9) = -8000 ∧
    IsUnit (-500 : ZMod pMod) ∧ (-500 : ZMod pMod) ≠ 0 := by
  refine ⟨?_, ?_, ?_, (by simpa using isUnit_intCast_zmod_of_bezout (r := -500) (u := 334001) (v := 167) (by norm_num))⟩
  · rw [sylvesterQuadRes_reciprocal]; norm_num
  · intro s
    rw [qDoublePole_neg_half (by norm_num), qDoublePole_neg_half (by norm_num)]
    ring
  · rw [sylvesterQuadRes_reciprocal]; norm_num

/-- Valuation bound on `l4Rem` in terms of `M = max (v ξ₁) (v ξ₂)`. -/
lemma val_l4Rem_le {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {γ ξ1 ξ2 B0 B1 B2 α0 α1 : K}
    (hγ : v γ ≤ 1) (hB0 : v B0 ≤ 1) (hB1 : v B1 ≤ 1) (hB2 : v B2 ≤ 1)
    (hα0 : v α0 ≤ 1) (hα1 : v α1 ≤ 1) (hξ1 : v ξ1 < 1) (hξ2 : v ξ2 < 1) :
    let M := max (v ξ1) (v ξ2)
    v (l4Rem γ ξ1 ξ2 B0 B1 B2 α0 α1) ≤ M ^ 3 := by
  intro M
  have h1M : v ξ1 ≤ M := le_max_left _ _
  have h2M : v ξ2 ≤ M := le_max_right _ _
  have hM1 : M ≤ 1 := max_le hξ1.le hξ2.le
  have hdM : v (ξ1 - ξ2) ≤ M := (v.map_sub ξ1 ξ2).trans (max_le h1M h2M)
  let mul1 := @val_mul_le_one _ _ _ _ v
  let pow1 := @val_pow_le_one _ _ _ _ v
  -- Bound the three O_v-integral coefficient blocks
  have hcA : v (-12 * B0 ^ 2 * (α0 ^ 2 + α1) + 24 * B0 * B1 * α0 + 9 * B0 * B2 - 20 * B1 ^ 2) ≤ 1 := by
    refine v.map_sub_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_
    · have : -12 * B0 ^ 2 * (α0 ^ 2 + α1) = ((-12 : ℤ) : K) * (B0 ^ 2 * (α0 ^ 2 + α1)) := by
        push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 (pow1 hB0 2) (v.map_add_le (pow1 hα0 2) hα1))
    · have : 24 * B0 * B1 * α0 = ((24 : ℤ) : K) * (B0 * (B1 * α0)) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hB0 (mul1 hB1 hα0))
    · have : 9 * B0 * B2 = ((9 : ℤ) : K) * (B0 * B2) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hB0 hB2)
    · simpa using val_intCast_mul_le_one v 20 (pow1 hB1 2)
  have hcB : v (-24 * γ * B0 ^ 2 * α0 + 24 * γ * B0 * B1) ≤ 1 := by
    refine v.map_add_le ?_ ?_
    · have : -24 * γ * B0 ^ 2 * α0 = ((-24 : ℤ) : K) * (γ * (B0 ^ 2 * α0)) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hγ (mul1 (pow1 hB0 2) hα0))
    · have : 24 * γ * B0 * B1 = ((24 : ℤ) : K) * (γ * (B0 * B1)) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hγ (mul1 hB0 hB1))
  have hcC : v (24 * B0 ^ 2 * α0 - 22 * B0 * B1) ≤ 1 := by
    refine v.map_sub_le ?_ ?_
    · have : 24 * B0 ^ 2 * α0 = ((24 : ℤ) : K) * (B0 ^ 2 * α0) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 (pow1 hB0 2) hα0)
    · have : 22 * B0 * B1 = ((22 : ℤ) : K) * (B0 * B1) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hB0 hB1)
  have hblk1 : v (ξ1 ^ 2 * (ξ1 - ξ2) ^ 2 *
      (-12 * B0 ^ 2 * (α0 ^ 2 + α1) + 24 * B0 * B1 * α0 + 9 * B0 * B2 - 20 * B1 ^ 2)) ≤ M ^ 3 := by
    rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow]
    calc v ξ1 ^ 2 * v (ξ1 - ξ2) ^ 2 * _ ≤ (M ^ 2 * M ^ 2) * 1 :=
          mul_le_mul' (mul_le_mul' (val_pow_le_of_le h1M 2) (val_pow_le_of_le hdM 2)) hcA
      _ = M ^ 3 * M := by cmul
      _ ≤ M ^ 3 * 1 := mul_le_mul_left' hM1 (M ^ 3)
      _ = M ^ 3 := mul_one _
  have hblk2 : v (ξ1 * (ξ1 - ξ2) ^ 2 * (-24 * γ * B0 ^ 2 * α0 + 24 * γ * B0 * B1)) ≤ M ^ 3 := by
    rw [v.map_mul, v.map_mul, v.map_pow]
    calc v ξ1 * v (ξ1 - ξ2) ^ 2 * _ ≤ (M * M ^ 2) * 1 :=
          mul_le_mul' (mul_le_mul' h1M (val_pow_le_of_le hdM 2)) hcB
      _ = M ^ 3 := by cmul
  have hblk3 : v (ξ1 * (ξ1 - ξ2) * ξ2 * (24 * B0 ^ 2 * α0 - 22 * B0 * B1)) ≤ M ^ 3 := by
    rw [v.map_mul, v.map_mul, v.map_mul]
    calc v ξ1 * v (ξ1 - ξ2) * v ξ2 * _ ≤ (M * M * M) * 1 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' h1M hdM) h2M) hcC
      _ = M ^ 3 := by cmul
  unfold l4Rem
  exact v.map_add_le (v.map_add_le hblk1 hblk2) hblk3

/-- Unified helper for Lemma 3.2(L4): given integer-scaled quadratic `2 q_γ(X, Y) = a X² + b X Y + c Y²`
    with unit `a`, unit reciprocal resultant `Res(a s² + b s + c, c s² + b s + a)`, and unit `2, 3`,
    `h♯(ξ₁)` and `h♯(ξ₂)` cannot both be integral! -/
theorem lemma_3_2_L4_not_both_integral_general {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1)
    {γ : K} (hγ : v γ ≤ 1) (a b c : ℤ)
    (hq_eq : ∀ X Y : K, 2 * qDoublePole γ X Y = (a : K) * X ^ 2 + (b : K) * X * Y + (c : K) * Y ^ 2)
    (ha_unit : v (a : K) = 1)
    (hres_unit : v ((sylvesterQuadRes a b c c b a : ℤ) : K) = 1)
    {ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 B0_2 B1_2 B2_2 α0_2 α1_2 : K}
    (hξ1_ne : ξ1 ≠ 0) (hξ2_ne : ξ2 ≠ 0) (hdiff_ne : ξ1 ≠ ξ2)
    (hξ1_lt : v ξ1 < 1) (hξ2_lt : v ξ2 < 1)
    (hB0_1 : v B0_1 = 1) (hB1_1 : v B1_1 ≤ 1) (hB2_1 : v B2_1 ≤ 1)
    (hα0_1 : v α0_1 ≤ 1) (hα1_1 : v α1_1 ≤ 1)
    (hB0_2 : v B0_2 = 1) (hB1_2 : v B1_2 ≤ 1) (hB2_2 : v B2_2 ≤ 1)
    (hα0_2 : v α0_2 ≤ 1) (hα1_2 : v α1_2 ≤ 1) :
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
  intro h1 h2v
  rintro ⟨hh1, hh2⟩
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have ⟨_, _, _, _, _, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hB0_1ne : B0_1 ≠ 0 := ne_zero_of_val_eq_one v hB0_1
  have hB0_2ne : B0_2 ≠ 0 := ne_zero_of_val_eq_one v hB0_2
  have hid1 := (lemma_3_2_L4_exact_identity h2ne h3ne hξ1_ne (sub_ne_zero.mpr hdiff_ne) hB0_1ne
    γ B1_1 B2_1 α0_1 α1_1).1
  have hid2 := (lemma_3_2_L4_exact_identity h2ne h3ne hξ2_ne (sub_ne_zero.mpr hdiff_ne.symm) hB0_2ne
    γ B1_2 B2_2 α0_2 α1_2).1
  change 24 * B0_1 ^ 3 * ξ1 * (ξ1 - ξ2) ^ 3 * h1 =
      2 * B0_1 ^ 2 * qDoublePole γ ξ1 ξ2 + l4Rem γ ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 at hid1
  change 24 * B0_2 ^ 3 * ξ2 * (ξ2 - ξ1) ^ 3 * h2v =
      2 * B0_2 ^ 2 * qDoublePole γ ξ2 ξ1 + l4Rem γ ξ2 ξ1 B0_2 B1_2 B2_2 α0_2 α1_2 at hid2
  -- Helper ruling out strict valuation dominance `v y < v x`
  have hno_strict :
      ∀ (x y B0 B1 B2 α0 α1 h : K),
        x ≠ 0 → y ≠ 0 → v y < v x → v x < 1 → v B0 = 1 →
        v B1 ≤ 1 → v B2 ≤ 1 → v α0 ≤ 1 → v α1 ≤ 1 → v h ≤ 1 →
        24 * B0 ^ 3 * x * (x - y) ^ 3 * h =
          2 * B0 ^ 2 * qDoublePole γ x y + l4Rem γ x y B0 B1 B2 α0 α1 →
        False := by
    intro x y B0 B1 B2 α0 α1 h hx0 hy0 hyx hx1 hB0 hB1 hB2 hα0 hα1 hh hid
    have hy1 : v y < 1 := hyx.trans hx1
    have hpos_x : 0 < v x := v.pos_iff.mpr hx0
    have hdx : v (x - y) = v x := v.map_sub_eq_of_lt_left hyx
    -- LHS valuation `≤ (v x)^4`
    have hlhs : v (24 * B0 ^ 3 * x * (x - y) ^ 3 * h) ≤ v x ^ 4 := by
      have hu : v (24 * B0 ^ 3) = 1 := val_mul_unit v h24 (val_eq_one_of_pow v hB0 3)
      rw [v.map_mul, v.map_mul, v.map_mul, hu, one_mul, v.map_pow, hdx]
      have h1 : v x * v x ^ 3 = v x ^ 4 := by cmul
      rw [h1]
      exact mul_le_of_le_one_right zero_le hh
    -- Main term `2 B0^2 q_γ(x, y)` has valuation EXACTLY `(v x)^2`
    have hq_val : v (2 * B0 ^ 2 * qDoublePole γ x y) = v x ^ 2 := by
      have hrew : 2 * B0 ^ 2 * qDoublePole γ x y =
          B0 ^ 2 * ((a : K) * x ^ 2 + ((b : K) * x * y + (c : K) * y ^ 2)) := by
        have := hq_eq x y; linear_combination B0 ^ 2 * this
      rw [hrew, v.map_mul, val_eq_one_of_pow v hB0 2, one_mul]
      have hlead : v ((a : K) * x ^ 2) = v x ^ 2 := by
        rw [v.map_mul, ha_unit, one_mul, v.map_pow]
      have htail : v ((b : K) * x * y + (c : K) * y ^ 2) < v ((a : K) * x ^ 2) := by
        rw [hlead]
        refine v.map_add_lt ?_ ?_
        · have : (b : K) * x * y = (b : K) * (x * y) := by ring
          rw [this]
          refine val_intCast_mul_lt v b ?_
          rw [v.map_mul, sq]
          exact mul_lt_mul_of_pos_left hyx hpos_x
        · refine val_intCast_mul_lt v c ?_
          rw [v.map_pow, sq, sq]
          exact (mul_lt_mul_of_pos_left hyx (v.pos_iff.mpr hy0)).trans
            (mul_lt_mul_of_pos_right hyx hpos_x)
      rw [v.map_add_eq_of_lt_left htail, hlead]
    -- Remainder `l4Rem` has valuation `≤ (v x)^3 < (v x)^2`
    have hrem : v (l4Rem γ x y B0 B1 B2 α0 α1) < v x ^ 2 := by
      have hle := val_l4Rem_le v hγ hB0.le hB1 hB2 hα0 hα1 hx1 hy1
      rw [max_eq_left hyx.le] at hle
      exact hle.trans_lt (val_pow_lt_of_lt_one hpos_x hx1 (by omega : 2 < 3))
    -- Therefore `v(RHS) = (v x)^2`, contradicting `(v x)^2 ≤ (v x)^4`
    have hrhs : v (2 * B0 ^ 2 * qDoublePole γ x y + l4Rem γ x y B0 B1 B2 α0 α1) = v x ^ 2 := by
      rw [v.map_add_eq_of_lt_left (hrem.trans_eq hq_val.symm), hq_val]
    rw [hid, hrhs] at hlhs
    exact not_lt_of_ge hlhs (val_pow_lt_of_lt_one hpos_x hx1 (by omega : 2 < 4))
  -- Split on comparison of `v ξ1` and `v ξ2`
  rcases lt_trichotomy (v ξ1) (v ξ2) with hlt | heq | hgt
  · exact hno_strict ξ2 ξ1 B0_2 B1_2 B2_2 α0_2 α1_2 h2v hξ2_ne hξ1_ne hlt hξ2_lt
      hB0_2 hB1_2 hB2_2 hα0_2 hα1_2 hh2 hid2
  · -- Equal valuations: `v ξ1 = v ξ2 = e`, put `s = ξ1 / ξ2` (`v s = 1`)
    set s : K := ξ1 / ξ2
    have hs_eq1 : v s = 1 := by
      rw [v.map_div, heq, div_self (v.ne_zero_iff.mpr hξ2_ne)]
    set e : Γ₀ := v ξ2
    have he_pos : 0 < e := v.pos_iff.mpr hξ2_ne
    have he_lt1 : e < 1 := hξ2_lt
    have he2_pos : 0 < e ^ 2 := pow_pos he_pos 2
    have hdiff_le : v (ξ1 - ξ2) ≤ e := (v.map_sub ξ1 ξ2).trans (max_le heq.le le_rfl)
    -- From `hid1`: `v ((a:K) s^2 + b s + c) < 1`
    have hPs : v ((a : K) * s ^ 2 + (b : K) * s + (c : K)) < 1 := by
      have hq1_eq : B0_1 ^ 2 * ξ2 ^ 2 * ((a : K) * s ^ 2 + (b : K) * s + (c : K)) =
          24 * B0_1 ^ 3 * ξ1 * (ξ1 - ξ2) ^ 3 * h1 - l4Rem γ ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 := by
        have hq := hq_eq ξ1 ξ2
        have hsx : ξ2 ^ 2 * ((a : K) * s ^ 2 + (b : K) * s + (c : K)) =
            (a : K) * ξ1 ^ 2 + (b : K) * ξ1 * ξ2 + (c : K) * ξ2 ^ 2 := by
          dsimp only [s]; field_simp [hξ2_ne]
        linear_combination B0_1 ^ 2 * hsx - B0_1 ^ 2 * hq - hid1
      have hlt_e2 : v (B0_1 ^ 2 * ξ2 ^ 2 * ((a : K) * s ^ 2 + (b : K) * s + (c : K))) < e ^ 2 := by
        rw [hq1_eq]
        refine v.map_sub_lt ?_ ?_
        · have hu : v (24 * B0_1 ^ 3) = 1 := val_mul_unit v h24 (val_eq_one_of_pow v hB0_1 3)
          rw [v.map_mul, v.map_mul, v.map_mul, hu, one_mul, heq, v.map_pow]
          have h1 : e * v (ξ1 - ξ2) ^ 3 * v h1 ≤ e ^ 4 := by
            calc e * v (ξ1 - ξ2) ^ 3 * v h1 ≤ e * e ^ 3 * 1 :=
                  mul_le_mul' (mul_le_mul_left' (val_pow_le_of_le hdiff_le 3) e) hh1
              _ = e ^ 4 := by cmul
          exact h1.trans_lt (val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 2 < 4))
        · have hle := val_l4Rem_le v hγ hB0_1.le hB1_1 hB2_1 hα0_1 hα1_1 hξ1_lt hξ2_lt
          rw [heq, max_self] at hle
          exact hle.trans_lt (val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 2 < 3))
      rw [v.map_mul, v.map_mul, val_eq_one_of_pow v hB0_1 2, one_mul, v.map_pow] at hlt_e2
      by_contra hge
      push Not at hge
      have : e ^ 2 ≤ e ^ 2 * v ((a : K) * s ^ 2 + (b : K) * s + (c : K)) := by
        simpa only [mul_one] using mul_le_mul_left' hge (e ^ 2)
      exact not_lt_of_ge this hlt_e2
    -- From `hid2`: `v ((c:K) s^2 + b s + a) < 1`
    have hQs : v ((c : K) * s ^ 2 + (b : K) * s + (a : K)) < 1 := by
      have hq2_eq : B0_2 ^ 2 * ξ2 ^ 2 * ((c : K) * s ^ 2 + (b : K) * s + (a : K)) =
          24 * B0_2 ^ 3 * ξ2 * (ξ2 - ξ1) ^ 3 * h2v - l4Rem γ ξ2 ξ1 B0_2 B1_2 B2_2 α0_2 α1_2 := by
        have hq := hq_eq ξ2 ξ1
        have hsx : ξ2 ^ 2 * ((c : K) * s ^ 2 + (b : K) * s + (a : K)) =
            (a : K) * ξ2 ^ 2 + (b : K) * ξ2 * ξ1 + (c : K) * ξ1 ^ 2 := by
          dsimp only [s]; field_simp [hξ2_ne]; ring
        linear_combination B0_2 ^ 2 * hsx - B0_2 ^ 2 * hq - hid2
      have hlt_e2 : v (B0_2 ^ 2 * ξ2 ^ 2 * ((c : K) * s ^ 2 + (b : K) * s + (a : K))) < e ^ 2 := by
        rw [hq2_eq]
        refine v.map_sub_lt ?_ ?_
        · have hu : v (24 * B0_2 ^ 3) = 1 := val_mul_unit v h24 (val_eq_one_of_pow v hB0_2 3)
          rw [v.map_mul, v.map_mul, v.map_mul, hu, one_mul, v.map_pow, v.map_sub_swap]
          have h1 : e * v (ξ1 - ξ2) ^ 3 * v h2v ≤ e ^ 4 := by
            calc e * v (ξ1 - ξ2) ^ 3 * v h2v ≤ e * e ^ 3 * 1 :=
                  mul_le_mul' (mul_le_mul_left' (val_pow_le_of_le hdiff_le 3) e) hh2
              _ = e ^ 4 := by cmul
          exact h1.trans_lt (val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 2 < 4))
        · have hle := val_l4Rem_le v hγ hB0_2.le hB1_2 hB2_2 hα0_2 hα1_2 hξ2_lt hξ1_lt
          rw [heq, max_self] at hle
          exact hle.trans_lt (val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 2 < 3))
      rw [v.map_mul, v.map_mul, val_eq_one_of_pow v hB0_2 2, one_mul, v.map_pow] at hlt_e2
      by_contra hge
      push Not at hge
      have : e ^ 2 ≤ e ^ 2 * v ((c : K) * s ^ 2 + (b : K) * s + (a : K)) := by
        simpa only [mul_one] using mul_le_mul_left' hge (e ^ 2)
      exact not_lt_of_ge this hlt_e2
    exact val_reciprocal_quad_not_both_lt_one v a b c hs_eq1.le hres_unit ⟨hPs, hQs⟩
  · exact hno_strict ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 h1 hξ1_ne hξ2_ne hgt hξ1_lt
      hB0_1 hB1_1 hB2_1 hα0_1 hα1_1 hh1 hid1

/-- **Lemma 3.2(L4) at `γ = -1`:** at a double pole cluster with `γ = -1` and `2, 3, 5, 11 ∈ 𝒪_vˣ`,
    `h♯(ξ₁)` and `h♯(ξ₂)` cannot both be integral. -/
theorem lemma_3_2_L4_not_both_integral_neg_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) (h5 : v (5 : K) = 1) (h11 : v (11 : K) = 1)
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
  have ⟨_, _, _, _, _, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have ha_u : v ((-24 : ℤ) : K) = 1 := by simp [h24]
  have hres_u : v ((sylvesterQuadRes (-24 : ℤ) 6 (-2) (-2) 6 (-24) : ℤ) : K) = 1 := by
    have hval : sylvesterQuadRes (-24 : ℤ) 6 (-2) (-2) 6 (-24) = 309760 := by
      rw [sylvesterQuadRes_reciprocal]; norm_num
    rw [hval]
    have hfac : ((309760 : ℤ) : K) = (2 : K) ^ 9 * 5 * 11 ^ 2 := by norm_num
    rw [hfac]
    exact val_mul_unit v (val_mul_unit v (val_eq_one_of_pow v h2 9) h5)
      (val_eq_one_of_pow v h11 2)
  exact lemma_3_2_L4_not_both_integral_general v h2 h3 (by simp) (-24) 6 (-2)
    (fun X Y => by rw [qDoublePole_neg_one]; push_cast; ring)
    ha_u hres_u hξ1_ne hξ2_ne hdiff_ne hξ1_lt hξ2_lt
    hB0_1 hB1_1 hB2_1 hα0_1 hα1_1 hB0_2 hB1_2 hB2_2 hα0_2 hα1_2

/-- **Lemma 3.2(L4) at `γ = -1/2`:** at a double pole cluster with `γ = -1/2` and `2, 3, 5 ∈ 𝒪_vˣ`,
    `h♯(ξ₁)` and `h♯(ξ₂)` cannot both be integral. -/
theorem lemma_3_2_L4_not_both_integral_neg_half {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) (h5 : v (5 : K) = 1)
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
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have ⟨_, _, _, h9, _, _, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hγ : v (-(1 / 2 : K)) ≤ 1 := by
    rw [v.map_neg, v.map_div, v.map_one, h2, div_one]
  have ha_u : v ((-9 : ℤ) : K) = 1 := by simp [h9]
  have hres_u : v ((sylvesterQuadRes (-9 : ℤ) (-12) 1 1 (-12) (-9) : ℤ) : K) = 1 := by
    have hval : sylvesterQuadRes (-9 : ℤ) (-12) 1 1 (-12) (-9) = -8000 := by
      rw [sylvesterQuadRes_reciprocal]; norm_num
    rw [hval]
    have hfac : ((-8000 : ℤ) : K) = -((2 : K) ^ 6 * 5 ^ 3) := by norm_num
    rw [hfac, v.map_neg]
    exact val_mul_unit v (val_eq_one_of_pow v h2 6) (val_eq_one_of_pow v h5 3)
  exact lemma_3_2_L4_not_both_integral_general v h2 h3 hγ (-9) (-12) 1
    (fun X Y => by
      rw [qDoublePole_neg_half h2ne]
      push_cast
      field_simp [h2ne]
      ring)
    ha_u hres_u hξ1_ne hξ2_ne hdiff_ne hξ1_lt hξ2_lt
    hB0_1 hB1_1 hB2_1 hα0_1 hα1_1 hB0_2 hB1_2 hB2_2 hα0_2 hα1_2

/-! ## Part 5: Lemma 3.3 Pairing Invariant `ϑ` (eq. `eq:theta`) -/

/-- Polynomial Vieta expansion of the stationary quartic
    `F_*(X) = ζ (X - z₁)(X - z₂)(X - z₃)(X - z₄) = ζ X⁴ + f₃ X³ + f₂ X² + f₁ X + f₀`. -/
theorem quartic_vieta_poly {R : Type*} [CommRing R] (ζ z1 z2 z3 z4 : R) :
    let f3 := -ζ * (z1 + z2 + z3 + z4)
    let f2 := ζ * (z1 * z2 + z1 * z3 + z1 * z4 + z2 * z3 + z2 * z4 + z3 * z4)
    let f1 := -ζ * (z1 * z2 * z3 + z1 * z2 * z4 + z1 * z3 * z4 + z2 * z3 * z4)
    let f0 := ζ * (z1 * z2 * z3 * z4)
    C ζ * (X - C z1) * (X - C z2) * (X - C z3) * (X - C z4) =
      C ζ * X ^ 4 + C f3 * X ^ 3 + C f2 * X ^ 2 + C f1 * X + C f0 := by
  intro f3 f2 f1 f0
  dsimp only [f3, f2, f1, f0]
  simp only [map_add, map_mul, map_neg]
  ring

/-- **Lemma 3.3, Eq. `(eq:theta)` (Pairing invariant `ϑ`):**
    From the Vieta coefficients of `F_*(z) = ζ (z - z₁)(z - z₂)(z - z₃)(z - z₄)` and the Ferrari
    pairing sum `τ_σ = ζ (z₁ z₂ + z₃ z₄)`,
    `(z₁ + z₂)² / (z₁ z₂) + (z₃ + z₄)² / (z₃ z₄) = (τ_σ² - f₂ τ_σ + f₃ f₁) / (ζ f₀)`. -/
theorem lemma_3_3_theta_identity {K : Type*} [Field K] {ζ z1 z2 z3 z4 : K}
    (hζ : ζ ≠ 0) (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) (hz3 : z3 ≠ 0) (hz4 : z4 ≠ 0) :
    let f3 := -ζ * (z1 + z2 + z3 + z4)
    let f2 := ζ * (z1 * z2 + z1 * z3 + z1 * z4 + z2 * z3 + z2 * z4 + z3 * z4)
    let f1 := -ζ * (z1 * z2 * z3 + z1 * z2 * z4 + z1 * z3 * z4 + z2 * z3 * z4)
    let f0 := ζ * (z1 * z2 * z3 * z4)
    let τσ := ζ * (z1 * z2 + z3 * z4)
    (z1 + z2) ^ 2 / (z1 * z2) + (z3 + z4) ^ 2 / (z3 * z4) =
      (τσ ^ 2 - f2 * τσ + f3 * f1) / (ζ * f0) := by
  intro f3 f2 f1 f0 τσ
  have hf0 : f0 ≠ 0 := mul_ne_zero hζ (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hz2) hz3) hz4)
  dsimp only [f3, f2, f1, f0, τσ]
  field_simp [hζ, hz1, hz2, hz3, hz4]
  ring

/-! ## Part 6: Lemma 3.3(a) — Double-Pole Cross-Matching Factorizations & Equal-Depth Consequence -/

/-- **Lemma 3.3(a) (`γ = -1/2` cross-matching factorization):**
    `q_{-1/2}(s, 1) + s q_{-1/2}(1, s) = (1/2) (s + 1) (s² - 22 s + 1)`. -/
theorem lemma_3_3_a_cross_match_neg_half {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s : K) :
    qDoublePole (-(1 / 2 : K)) s 1 + s * qDoublePole (-(1 / 2 : K)) 1 s =
      (1 / 2 : K) * (s + 1) * (s ^ 2 - 22 * s + 1) := by
  rw [qDoublePole_neg_half h2, qDoublePole_neg_half h2]
  field_simp [h2]
  ring

/-- **Lemma 3.3(a) (`γ = -1` cross-matching factorization):**
    `q_{-1}(s, 1) + s q_{-1}(1, s) = -(s + 1) (s² + 8 s + 1)`. -/
theorem lemma_3_3_a_cross_match_neg_one {R : Type*} [CommRing R] (s : R) :
    qDoublePole (-1 : R) s 1 + s * qDoublePole (-1 : R) 1 s =
      -(s + 1) * (s ^ 2 + 8 * s + 1) := by
  rw [qDoublePole_neg_one, qDoublePole_neg_one]
  ring

/-- **Lemma 3.3(a) (Equal-depth consequence of double-pole jet matching):**
    If two pole roots `ξ₁, ξ₂ ∈ 𝔪_v` at a double pole cluster with `2 q_γ(X, Y) = a X² + b X Y + c Y²`
    and unit `a, c` (satisfied for both `γ = -1`, where `(a, c) = (-24, -2)`, and `γ = -1/2`,
    where `(a, c) = (-9, 1)`) have matching jets `h♯(ξ₁) = h♯(ξ₂)`, then `v ξ₁ = v ξ₂`. -/
theorem lemma_3_3_a_double_pole_equal_depth {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1)
    {γ : K} (hγ : v γ ≤ 1) (a b c : ℤ)
    (hq_eq : ∀ X Y : K, 2 * qDoublePole γ X Y = (a : K) * X ^ 2 + (b : K) * X * Y + (c : K) * Y ^ 2)
    (ha_unit : v (a : K) = 1) (hc_unit : v (c : K) = 1)
    {ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 B0_2 B1_2 B2_2 α0_2 α1_2 : K}
    (hξ1_ne : ξ1 ≠ 0) (hξ2_ne : ξ2 ≠ 0) (hdiff_ne : ξ1 ≠ ξ2)
    (hξ1_lt : v ξ1 < 1) (hξ2_lt : v ξ2 < 1)
    (hB0_1 : v B0_1 = 1) (hB1_1 : v B1_1 ≤ 1) (hB2_1 : v B2_1 ≤ 1)
    (hα0_1 : v α0_1 ≤ 1) (hα1_1 : v α1_1 ≤ 1)
    (hB0_2 : v B0_2 = 1) (hB1_2 : v B1_2 ≤ 1) (hB2_2 : v B2_2 ≤ 1)
    (hα0_2 : v α0_2 ≤ 1) (hα1_2 : v α1_2 ≤ 1)
    (heq_h :
      hSharp (γ / ξ1 + α0_1) (γ * (γ - 1) / ξ1 ^ 2 + 2 * γ * α0_1 / ξ1 + (α0_1 ^ 2 + α1_1))
        (((ξ1 - ξ2) * B0_1) / ξ1)
        ((ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) - 2 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 2)
        ((ξ1 ^ 2 * (6 * B1_1 + 3 * (ξ1 - ξ2) * B2_1) - 3 * ξ1 * (2 * B0_1 + 2 * (ξ1 - ξ2) * B1_1) +
          6 * ((ξ1 - ξ2) * B0_1)) / ξ1 ^ 3) =
      hSharp (γ / ξ2 + α0_2) (γ * (γ - 1) / ξ2 ^ 2 + 2 * γ * α0_2 / ξ2 + (α0_2 ^ 2 + α1_2))
        (((ξ2 - ξ1) * B0_2) / ξ2)
        ((ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) - 2 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 2)
        ((ξ2 ^ 2 * (6 * B1_2 + 3 * (ξ2 - ξ1) * B2_2) - 3 * ξ2 * (2 * B0_2 + 2 * (ξ2 - ξ1) * B1_2) +
          6 * ((ξ2 - ξ1) * B0_2)) / ξ2 ^ 3)) :
    v ξ1 = v ξ2 := by
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have ⟨_, _, _, _, _, h24, _⟩ := val_ofNat_units_2_3 v h2 h3
  have hB0_1ne : B0_1 ≠ 0 := ne_zero_of_val_eq_one v hB0_1
  have hB0_2ne : B0_2 ≠ 0 := ne_zero_of_val_eq_one v hB0_2
  have hid1 := (lemma_3_2_L4_exact_identity h2ne h3ne hξ1_ne (sub_ne_zero.mpr hdiff_ne) hB0_1ne
    γ B1_1 B2_1 α0_1 α1_1).1
  have hid2 := (lemma_3_2_L4_exact_identity h2ne h3ne hξ2_ne (sub_ne_zero.mpr hdiff_ne.symm) hB0_2ne
    γ B1_2 B2_2 α0_2 α1_2).1
  -- Ruling out `v y < v x` when `h_x = h_y`:
  -- At `x`: `v(x * (x - y)^3 * h) = (v x)^2`, so `v(h) = (v x)^(-2)`.
  -- At `y`: `v(y * (y - x)^3 * h) = (v x)^2`, so `v(y) * (v x)^3 * v(h) = (v x)^2`,
  -- giving `v(y) * (v x)^3 = v(x) * (v x)^3`, hence `v y = v x`, contradiction!
  have hno_lt :
      ∀ (x y B0x B1x B2x α0x α1x B0y B1y B2y α0y α1y hx hy : K),
        x ≠ 0 → y ≠ 0 → v y < v x → v x < 1 →
        v B0x = 1 → v B1x ≤ 1 → v B2x ≤ 1 → v α0x ≤ 1 → v α1x ≤ 1 →
        v B0y = 1 → v B1y ≤ 1 → v B2y ≤ 1 → v α0y ≤ 1 → v α1y ≤ 1 →
        hx = hy →
        24 * B0x ^ 3 * x * (x - y) ^ 3 * hx =
          2 * B0x ^ 2 * qDoublePole γ x y + l4Rem γ x y B0x B1x B2x α0x α1x →
        24 * B0y ^ 3 * y * (y - x) ^ 3 * hy =
          2 * B0y ^ 2 * qDoublePole γ y x + l4Rem γ y x B0y B1y B2y α0y α1y →
        False := by
    intro x y B0x B1x B2x α0x α1x B0y B1y B2y α0y α1y hx hy
      hx0 hy0 hyx hx1 hB0x hB1x hB2x hα0x hα1x hB0y hB1y hB2y hα0y hα1y hxy hidx hidy
    have hy1 : v y < 1 := hyx.trans hx1
    have hpos_x : 0 < v x := v.pos_iff.mpr hx0
    have hpos_y : 0 < v y := v.pos_iff.mpr hy0
    have hdx : v (x - y) = v x := v.map_sub_eq_of_lt_left hyx
    have hdy : v (y - x) = v x := by rw [v.map_sub_swap]; exact hdx
    -- At `x`: `v(RHS_x) = (v x)^2`
    have hrhs_x : v (2 * B0x ^ 2 * qDoublePole γ x y + l4Rem γ x y B0x B1x B2x α0x α1x) = v x ^ 2 := by
      have hqx : v (2 * B0x ^ 2 * qDoublePole γ x y) = v x ^ 2 := by
        have hrew : 2 * B0x ^ 2 * qDoublePole γ x y =
            B0x ^ 2 * ((a : K) * x ^ 2 + ((b : K) * x * y + (c : K) * y ^ 2)) := by
          have := hq_eq x y; linear_combination B0x ^ 2 * this
        rw [hrew, v.map_mul, val_eq_one_of_pow v hB0x 2, one_mul]
        have hlead : v ((a : K) * x ^ 2) = v x ^ 2 := by rw [v.map_mul, ha_unit, one_mul, v.map_pow]
        have htail : v ((b : K) * x * y + (c : K) * y ^ 2) < v ((a : K) * x ^ 2) := by
          rw [hlead]
          refine v.map_add_lt ?_ ?_
          · rw [mul_assoc]; refine val_intCast_mul_lt v b ?_
            rw [v.map_mul, sq]; exact mul_lt_mul_of_pos_left hyx hpos_x
          · refine val_intCast_mul_lt v c ?_
            rw [v.map_pow, sq, sq]
            exact (mul_lt_mul_of_pos_left hyx hpos_y).trans (mul_lt_mul_of_pos_right hyx hpos_x)
        rw [v.map_add_eq_of_lt_left htail, hlead]
      have hrem : v (l4Rem γ x y B0x B1x B2x α0x α1x) < v x ^ 2 := by
        have hle := val_l4Rem_le v hγ hB0x.le hB1x hB2x hα0x hα1x hx1 hy1
        rw [max_eq_left hyx.le] at hle
        exact hle.trans_lt (val_pow_lt_of_lt_one hpos_x hx1 (by omega : 2 < 3))
      rw [v.map_add_eq_of_lt_left (hrem.trans_eq hqx.symm), hqx]
    -- At `y`: `2 q_γ(y, x) = a y² + b y x + c x²`, dominated by `c x²` with valuation `(v x)^2`!
    have hrhs_y : v (2 * B0y ^ 2 * qDoublePole γ y x + l4Rem γ y x B0y B1y B2y α0y α1y) = v x ^ 2 := by
      have hqy : v (2 * B0y ^ 2 * qDoublePole γ y x) = v x ^ 2 := by
        have hrew : 2 * B0y ^ 2 * qDoublePole γ y x =
            B0y ^ 2 * ((c : K) * x ^ 2 + ((a : K) * y ^ 2 + (b : K) * y * x)) := by
          have := hq_eq y x; linear_combination B0y ^ 2 * this
        rw [hrew, v.map_mul, val_eq_one_of_pow v hB0y 2, one_mul]
        have hlead : v ((c : K) * x ^ 2) = v x ^ 2 := by rw [v.map_mul, hc_unit, one_mul, v.map_pow]
        have htail : v ((a : K) * y ^ 2 + (b : K) * y * x) < v ((c : K) * x ^ 2) := by
          rw [hlead]
          refine v.map_add_lt ?_ ?_
          · refine val_intCast_mul_lt v a ?_
            rw [v.map_pow, sq, sq]
            exact (mul_lt_mul_of_pos_left hyx hpos_y).trans (mul_lt_mul_of_pos_right hyx hpos_x)
          · rw [mul_assoc]; refine val_intCast_mul_lt v b ?_
            rw [v.map_mul, sq]; exact mul_lt_mul_of_pos_right hyx hpos_x
        rw [v.map_add_eq_of_lt_left htail, hlead]
      have hrem : v (l4Rem γ y x B0y B1y B2y α0y α1y) < v x ^ 2 := by
        have hle := val_l4Rem_le v hγ hB0y.le hB1y hB2y hα0y hα1y hy1 hx1
        rw [max_eq_right hyx.le] at hle
        exact hle.trans_lt (val_pow_lt_of_lt_one hpos_x hx1 (by omega : 2 < 3))
      rw [v.map_add_eq_of_lt_left (hrem.trans_eq hqy.symm), hqy]
    have hlhs_x : v x * v x ^ 3 * v hx = v x ^ 2 := by
      have h1 := congrArg v hidx
      rw [hrhs_x] at h1
      have hu : v (24 * B0x ^ 3) = 1 := val_mul_unit v h24 (val_eq_one_of_pow v hB0x 3)
      rw [v.map_mul, v.map_mul, v.map_mul, hu, one_mul, v.map_pow, hdx] at h1
      exact h1
    have hlhs_y : v y * v x ^ 3 * v hx = v x ^ 2 := by
      have h1 := congrArg v hidy
      rw [hrhs_y, ← hxy] at h1
      have hu : v (24 * B0y ^ 3) = 1 := val_mul_unit v h24 (val_eq_one_of_pow v hB0y 3)
      rw [v.map_mul, v.map_mul, v.map_mul, hu, one_mul, v.map_pow, hdy] at h1
      exact h1
    have hv_hx_pos : 0 < v hx := by
      by_contra h0
      have hze : v hx = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hze, mul_zero] at hlhs_x
      exact (pow_pos hpos_x 2).ne hlhs_x
    have hlt_prod : v y * v x ^ 3 * v hx < v x * v x ^ 3 * v hx :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hyx (pow_pos hpos_x 3)) hv_hx_pos
    rw [hlhs_y, hlhs_x] at hlt_prod
    exact lt_irrefl _ hlt_prod
  rcases lt_trichotomy (v ξ1) (v ξ2) with hlt | heq | hgt
  · exact (hno_lt ξ2 ξ1 B0_2 B1_2 B2_2 α0_2 α1_2 B0_1 B1_1 B2_1 α0_1 α1_1 _ _
      hξ2_ne hξ1_ne hlt hξ2_lt hB0_2 hB1_2 hB2_2 hα0_2 hα1_2 hB0_1 hB1_1 hB2_1 hα0_1 hα1_1
      heq_h.symm hid2 hid1).elim
  · exact heq
  · exact (hno_lt ξ1 ξ2 B0_1 B1_1 B2_1 α0_1 α1_1 B0_2 B1_2 B2_2 α0_2 α1_2 _ _
      hξ1_ne hξ2_ne hgt hξ1_lt hB0_1 hB1_1 hB2_1 hα0_1 hα1_1 hB0_2 hB1_2 hB2_2 hα0_2 hα1_2
      heq_h hid1 hid2).elim

/-! ## Part 7: Lemma 3.3(b) — Triple-Pole Identity Over `ℤ`, Appendix A Resultants, `ZMod 1000003` Units, and Valuation Depth Theorem -/

/-- **Lemma 3.3(b), Eq. `(eq:triple)`:**
    For `Φ_j♯ = P_j / y^{j-1}` (`j = 2, 3, 4`),
    `96 y P₂³ h♯(y) = 12 P₄ P₂ - 20 P₃² + 48 (y a₀) P₃ P₂ - 48 y² (A''/A) P₂²`. -/
theorem lemma_3_3_b_eq_triple {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {y P2 : K} (hy : y ≠ 0) (hP2 : P2 ≠ 0) (P3 P4 a0 app : K) :
    96 * y * P2 ^ 3 * hSharp a0 app (P2 / y) (P3 / y ^ 2) (P4 / y ^ 3) =
      12 * P4 * P2 - 20 * P3 ^ 2 + 48 * (y * a0) * P3 * P2 - 48 * y ^ 2 * app * P2 ^ 2 := by
  have hp2 : P2 / y ≠ 0 := div_ne_zero hP2 hy
  have hcl := hSharp_cleared h2 h3 hp2 a0 app (P3 / y ^ 2) (P4 / y ^ 3)
  have hmul : 96 * y * P2 ^ 3 * hSharp a0 app (P2 / y) (P3 / y ^ 2) (P4 / y ^ 3) =
      4 * y ^ 4 * (24 * (P2 / y) ^ 3 * hSharp a0 app (P2 / y) (P3 / y ^ 2) (P4 / y ^ 3)) := by
    field_simp [hy]
    ring
  rw [hmul, hcl]
  field_simp [hy]
  ring

/-- Explicit homogeneous quartic `Q_{-1}(x, y, z)` over any commutative ring `R`
    (physical differentiation of Eq. `eq:triple` at `γ = -1`). -/
def Q_triple_m1 {R : Type*} [CommRing R] (x y z : R) : R :=
  -96 * x ^ 2 * y ^ 2 + 24 * x ^ 2 * y * z - 8 * x ^ 2 * z ^ 2 +
  288 * x * y ^ 3 - 152 * x * y ^ 2 * z + 24 * x * y * z ^ 2 -
  272 * y ^ 4 + 288 * y ^ 3 * z - 96 * y ^ 2 * z ^ 2

/-- Explicit homogeneous quartic `Q_{-1/2}(x, y, z)` over any commutative ring `R`
    (physical differentiation of Eq. `eq:triple` at `γ = -1/2`). -/
def Q_triple_mh {R : Type*} [CommRing R] (x y z : R) : R :=
  -36 * x ^ 2 * y ^ 2 - 48 * x ^ 2 * y * z + 4 * x ^ 2 * z ^ 2 +
  120 * x * y ^ 3 + 88 * x * y ^ 2 * z - 48 * x * y * z ^ 2 -
  164 * y ^ 4 + 120 * y ^ 3 * z - 36 * y ^ 2 * z ^ 2

/-- Exact 3-block remainder `Θ(x, y, z)` over any commutative ring `R` parametrized by `g_num = 2 γ`
    (so `g_num = -2` for `γ = -1`, `g_num = -1` for `γ = -1/2`), with `c = (y - x)(y - z)` and
    `u = y² - x z`. Notice every monomial `x^i y^j z^k` automatically has `i, k ≤ 2`, `j ≥ 1`,
    and `i + j + k ≥ 5` because it is an `R`-linear combination of `y² c²`, `y c²`, and `y c u`! -/
def tripleTheta {R : Type*} [CommRing R] (g_num : ℤ) (x y z b0 b1 b2 α0 α1 : R) : R :=
  let c := (y - x) * (y - z)
  let u := y ^ 2 - x * z
  y ^ 2 * c ^ 2 * (-48 * b0 ^ 2 * (α0 ^ 2 + α1) + 96 * b0 * b1 * α0 + 72 * b0 * b2 - 80 * b1 ^ 2) +
  y * c ^ 2 * (-48 * (g_num : R) * b0 ^ 2 * α0 + 48 * (g_num : R) * b0 * b1) +
  y * c * u * (96 * b0 ^ 2 * α0 - 88 * b0 * b1)

/-- Exact polynomial identity over `ℤ` (and any commutative ring `R`) decomposing the right-hand
    side of Eq. `(eq:triple)` at `γ = -1` (`g_num = -2`) as `b₀² Q_{-1}(x, y, z) + Θ_{-1}`. -/
theorem triple_pole_decomp_m1 {R : Type*} [CommRing R] (x y z b0 b1 b2 α0 α1 : R) :
    let c := (y - x) * (y - z)
    let s1 := 2 * y - x - z
    let f1 := b0 * c
    let f2 := 2 * (b0 * s1 + b1 * c)
    let f3 := 6 * (b0 + b1 * s1 + b2 * c)
    let P2 := f1
    let P3 := y * f2 - 2 * f1
    let P4 := y ^ 2 * f3 - 3 * y * f2 + 6 * f1
    let two_ya := -2 + 2 * y * α0
    let four_y2_app := 4 + two_ya ^ 2 + 4 * y ^ 2 * α1
    12 * P4 * P2 - 20 * P3 ^ 2 + 24 * two_ya * P3 * P2 - 12 * four_y2_app * P2 ^ 2 =
      b0 ^ 2 * Q_triple_m1 x y z + tripleTheta (-2) x y z b0 b1 b2 α0 α1 := by
  dsimp only [Q_triple_m1, tripleTheta]
  push_cast
  ring

/-- Exact polynomial identity over `ℤ` (and any commutative ring `R`) decomposing the right-hand
    side of Eq. `(eq:triple)` at `γ = -1/2` (`g_num = -1`) as `b₀² Q_{-1/2}(x, y, z) + Θ_{-1/2}`. -/
theorem triple_pole_decomp_mh {R : Type*} [CommRing R] (x y z b0 b1 b2 α0 α1 : R) :
    let c := (y - x) * (y - z)
    let s1 := 2 * y - x - z
    let f1 := b0 * c
    let f2 := 2 * (b0 * s1 + b1 * c)
    let f3 := 6 * (b0 + b1 * s1 + b2 * c)
    let P2 := f1
    let P3 := y * f2 - 2 * f1
    let P4 := y ^ 2 * f3 - 3 * y * f2 + 6 * f1
    let two_ya := -1 + 2 * y * α0
    let four_y2_app := 2 + two_ya ^ 2 + 4 * y ^ 2 * α1
    12 * P4 * P2 - 20 * P3 ^ 2 + 24 * two_ya * P3 * P2 - 12 * four_y2_app * P2 ^ 2 =
      b0 ^ 2 * Q_triple_mh x y z + tripleTheta (-1) x y z b0 b1 b2 α0 α1 := by
  dsimp only [Q_triple_mh, tripleTheta]
  push_cast
  ring

/-- Exact leading `(y⁴, x² z²)` coefficients and `(s, 3s, 4s)` spot checks for `Q_{-1}` and
    `Q_{-1/2}` (Paper 4, Lemma 3.3(b) & `verify_paper4_new_checks.py`). -/
theorem triple_pole_coeffs_and_spots {R : Type*} [CommRing R] (s : R) :
    Q_triple_m1 (0 : R) 1 0 = -272 ∧
    Q_triple_m1 (1 : R) 0 1 = -8 ∧
    Q_triple_m1 s (3 * s) (4 * s) = -2000 * s ^ 4 ∧
    Q_triple_mh (0 : R) 1 0 = -164 ∧
    Q_triple_mh (1 : R) 0 1 = 4 ∧
    Q_triple_mh s (3 * s) (4 * s) = -2240 * s ^ 4 := by
  unfold Q_triple_m1 Q_triple_mh
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **Appendix A Boundary Polynomials:**
    Exact extraction of all four boundary quadratics `q_C(s) = Q_γ(0, s, 1)/s²` and
    `q_B(s) = [x²] Q_γ(x, s, 1)` directly from `Q_{-1}` and `Q_{-1/2}`. -/
theorem appendixA_boundary_polynomials {R : Type*} [CommRing R] (x s : R) :
    Q_triple_m1 0 s 1 = s ^ 2 * (-16 * (17 * s ^ 2 - 18 * s + 6)) ∧
    Q_triple_m1 x s 1 = x ^ 2 * (-8 * (12 * s ^ 2 - 3 * s + 1)) +
      x * (288 * s ^ 3 - 152 * s ^ 2 + 24 * s) + s ^ 2 * (-272 * s ^ 2 + 288 * s - 96) ∧
    Q_triple_mh 0 s 1 = s ^ 2 * (-4 * (41 * s ^ 2 - 30 * s + 9)) ∧
    Q_triple_mh x s 1 = x ^ 2 * (-4 * (9 * s ^ 2 + 12 * s - 1)) +
      x * (120 * s ^ 3 + 88 * s ^ 2 - 48 * s) + s ^ 2 * (-164 * s ^ 2 + 120 * s - 36) := by
  unfold Q_triple_m1 Q_triple_mh
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Appendix A Signed Resultant (Face C, `γ = -1`):**
    `Res_s(-16(17 s² - 18 s + 6), q^∨) = 1,625,620,480`, with explicit Bézout witness and
    unit proof in `ZMod 1000003`. -/
theorem appendixA_res_C_m1 :
    sylvesterQuadRes (-272 : ℤ) 288 (-96) (-96) 288 (-272) = 1625620480 ∧
    (∀ s : ℤ, (4866048 * s - 8380416) * (-272 * s ^ 2 + 288 * s - 96) +
      (-13787136 * s - 3018752) * (-96 * s ^ 2 + 288 * s - 272) = 1625620480) ∧
    IsUnit (1625620480 : ZMod pMod) ∧ (1625620480 : ZMod pMod) ≠ 0 := by
  refine ⟨?_, ?_, isUnit_intCast_zmod_of_bezout (r := 1625620480) (u := 448435) (v := -728982933) (by norm_num)⟩
  · rw [sylvesterQuadRes_reciprocal]; norm_num
  · intro s; ring

/-- **Appendix A Signed Resultant (Face B, `γ = -1`):**
    `Res_s(-8(12 s² - 3 s + 1), q^∨) = 79,298,560`, with explicit Bézout witness and
    unit proof in `ZMod 1000003`. -/
theorem appendixA_res_B_m1 :
    sylvesterQuadRes (-96 : ℤ) 24 (-8) (-8) 24 (-96) = 79298560 ∧
    (∀ s : ℤ, (16896 * s + 22528) * (-96 * s ^ 2 + 24 * s - 8) +
      (-202752 * s - 827904) * (-8 * s ^ 2 + 24 * s - 96) = 79298560) ∧
    IsUnit (79298560 : ZMod pMod) ∧ (79298560 : ZMod pMod) ≠ 0 := by
  refine ⟨?_, ?_, isUnit_intCast_zmod_of_bezout (r := 79298560) (u := 692892) (v := -54945173) (by norm_num)⟩
  · rw [sylvesterQuadRes_reciprocal]; norm_num
  · intro s; ring

/-- **Appendix A Signed Resultant (Face C, `γ = -1/2`):**
    `Res_s(-4(41 s² - 30 s + 9), q^∨) = 419,430,400`, with explicit Bézout witness and
    unit proof in `ZMod 1000003`. -/
theorem appendixA_res_C_mh :
    sylvesterQuadRes (-164 : ℤ) 120 (-36) (-36) 120 (-164) = 419430400 ∧
    (∀ s : ℤ, (552960 * s - 921600) * (-164 * s ^ 2 + 120 * s - 36) +
      (-2519040 * s - 2355200) * (-36 * s ^ 2 + 120 * s - 164) = 419430400) ∧
    IsUnit (419430400 : ZMod pMod) ∧ (419430400 : ZMod pMod) ≠ 0 := by
  refine ⟨?_, ?_, isUnit_intCast_zmod_of_bezout (r := 419430400) (u := 499751) (v := -209610133) (by norm_num)⟩
  · rw [sylvesterQuadRes_reciprocal]; norm_num
  · intro s; ring

/-- **Appendix A Signed Resultant (Face B, `γ = -1/2`):**
    `Res_s(-4(9 s² + 12 s - 1), q^∨) = -2,048,000`, with explicit Bézout witness and
    unit proof in `ZMod 1000003`. -/
theorem appendixA_res_B_mh :
    sylvesterQuadRes (-36 : ℤ) (-48) 4 4 (-48) (-36) = -2048000 ∧
    (∀ s : ℤ, (7680 * s - 97280) * (-36 * s ^ 2 - 48 * s + 4) +
      (69120 * s + 46080) * (4 * s ^ 2 - 48 * s - 36) = -2048000) ∧
    IsUnit (-2048000 : ZMod pMod) ∧ (-2048000 : ZMod pMod) ≠ 0 := by
  refine ⟨?_, ?_, (by simpa using isUnit_intCast_zmod_of_bezout (r := -2048000) (u := 251303) (v := 514667) (by norm_num))⟩
  · rw [sylvesterQuadRes_reciprocal]; norm_num
  · intro s; ring

/-- **Appendix B Exact `ℚ(√41)` Norm Identity and `ZMod 1000003` Unit Certificate:**
    At a root `r` of `R² ± 8 R - 25 = 0` with Galois conjugate `r' = ∓ 8 - r`, the perturbation
    factor `δ(r) = r' P'(r') P(r) - r P'(r) P(r')` satisfies `δ(r) δ(r') = -26,240,000 = -2¹⁰ 5⁴ 41`,
    which is a unit in `ZMod 1000003` (`-26240000 ≡ 760081 (mod 1000003)`). -/
theorem sqrt41_norm_and_unit_mod_p {R : Type*} [CommRing R] :
    (∀ r : R, r ^ 2 + 8 * r - 25 = 0 →
      let P : R → R := fun u => u ^ 2 + 6 * u + 25
      let Pp : R → R := fun u => 2 * u + 6
      let rp := -8 - r
      (rp * Pp rp * P r - r * Pp r * P rp) * (r * Pp r * P rp - rp * Pp rp * P r) = -26240000) ∧
    (∀ r : R, r ^ 2 - 8 * r - 25 = 0 →
      let P : R → R := fun u => u ^ 2 + 6 * u + 25
      let Pp : R → R := fun u => 2 * u + 6
      let rp := 8 - r
      (rp * Pp rp * P r - r * Pp r * P rp) * (r * Pp r * P rp - rp * Pp rp * P r) = -26240000) ∧
    IsUnit (-26240000 : ZMod pMod) ∧ (-26240000 : ZMod pMod) ≠ 0 := by
  refine ⟨?_, ?_, (by simpa using isUnit_intCast_zmod_of_bezout (r := -26240000) (u := 258639) (v := 6786667) (by norm_num))⟩
  · intro r hr
    dsimp only
    have hlin : (-8 - r) * (2 * (-8 - r) + 6) * (r ^ 2 + 6 * r + 25) -
        r * (2 * r + 6) * ((-8 - r) ^ 2 + 6 * (-8 - r) + 25) = 800 * r + 3200 := by
      linear_combination (12 * r + 48) * hr
    have hneg : r * (2 * r + 6) * ((-8 - r) ^ 2 + 6 * (-8 - r) + 25) -
        (-8 - r) * (2 * (-8 - r) + 6) * (r ^ 2 + 6 * r + 25) = -(800 * r + 3200) := by
      linear_combination -hlin
    rw [hlin, hneg]
    linear_combination -640000 * hr
  · intro r hr
    dsimp only
    have hlin : (8 - r) * (2 * (8 - r) + 6) * (r ^ 2 + 6 * r + 25) -
        r * (2 * r + 6) * ((8 - r) ^ 2 + 6 * (8 - r) + 25) = 3200 - 800 * r := by
      linear_combination (12 * r - 48) * hr
    have hneg : r * (2 * r + 6) * ((8 - r) ^ 2 + 6 * (8 - r) + 25) -
        (8 - r) * (2 * (8 - r) + 6) * (r ^ 2 + 6 * r + 25) = -(3200 - 800 * r) := by
      linear_combination -hlin
    rw [hlin, hneg]
    linear_combination -640000 * hr

/-- Combined `ZMod 1000003` unit certificate for ALL SEVEN Paper 4 exact resultants and norms:
    `(1625620480, 79298560, 419430400, -2048000, 19360, -500, -26240000)`. -/
theorem all_seven_paper4_constants_units_mod_p :
    IsUnit (1625620480 : ZMod pMod) ∧
    IsUnit (79298560 : ZMod pMod) ∧
    IsUnit (419430400 : ZMod pMod) ∧
    IsUnit (-2048000 : ZMod pMod) ∧
    IsUnit (19360 : ZMod pMod) ∧
    IsUnit (-500 : ZMod pMod) ∧
    IsUnit (-26240000 : ZMod pMod) :=
  ⟨appendixA_res_C_m1.2.2.1,
   appendixA_res_B_m1.2.2.1,
   appendixA_res_C_mh.2.2.1,
   appendixA_res_B_mh.2.2.1,
   l4_resultant_neg_one.2.2.1,
   l4_resultant_neg_half.2.2.2.1,
   (sqrt41_norm_and_unit_mod_p (R := ℤ)).2.2.1⟩

/-! ### Triple-Pole Valuation Depth Theorem (Lemma 3.3(b)) -/

section TriplePoleDepth

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- Universal valuation bound on `tripleTheta g_num x y z b0 b1 b2 α0 α1`:
    for any integral `b0, b1, b2, α0, α1 ∈ 𝒪_v`,
    `v (tripleTheta) ≤ max (v y ^ 2 * v c ^ 2) (max (v y * v c ^ 2) (v y * v c * v u))`,
    where `c = (y - x)(y - z)` and `u = y² - x z`. -/
lemma val_tripleTheta_le (v : Valuation K Γ₀) (g_num : ℤ) {x y z b0 b1 b2 α0 α1 : K}
    (hb0 : v b0 ≤ 1) (hb1 : v b1 ≤ 1) (hb2 : v b2 ≤ 1) (hα0 : v α0 ≤ 1) (hα1 : v α1 ≤ 1)
    {G : Γ₀}
    (h1 : v y ^ 2 * v ((y - x) * (y - z)) ^ 2 < G)
    (h2 : v y * v ((y - x) * (y - z)) ^ 2 < G)
    (h3 : v y * v ((y - x) * (y - z)) * v (y ^ 2 - x * z) < G) :
    v (tripleTheta g_num x y z b0 b1 b2 α0 α1) < G := by
  let mul1 := @val_mul_le_one _ _ _ _ v
  let pow1 := @val_pow_le_one _ _ _ _ v
  have hc1 : v (-48 * b0 ^ 2 * (α0 ^ 2 + α1) + 96 * b0 * b1 * α0 + 72 * b0 * b2 - 80 * b1 ^ 2) ≤ 1 := by
    refine v.map_sub_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_
    · have : -48 * b0 ^ 2 * (α0 ^ 2 + α1) = ((-48 : ℤ) : K) * (b0 ^ 2 * (α0 ^ 2 + α1)) := by
        push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 (pow1 hb0 2) (v.map_add_le (pow1 hα0 2) hα1))
    · have : 96 * b0 * b1 * α0 = ((96 : ℤ) : K) * (b0 * (b1 * α0)) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hb0 (mul1 hb1 hα0))
    · have : 72 * b0 * b2 = ((72 : ℤ) : K) * (b0 * b2) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hb0 hb2)
    · simpa using val_intCast_mul_le_one v 80 (pow1 hb1 2)
  have hc2 : v (-48 * (g_num : K) * b0 ^ 2 * α0 + 48 * (g_num : K) * b0 * b1) ≤ 1 := by
    refine v.map_add_le ?_ ?_
    · have : -48 * (g_num : K) * b0 ^ 2 * α0 = ((-48 * g_num : ℤ) : K) * (b0 ^ 2 * α0) := by
        push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 (pow1 hb0 2) hα0)
    · have : 48 * (g_num : K) * b0 * b1 = ((48 * g_num : ℤ) : K) * (b0 * b1) := by
        push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hb0 hb1)
  have hc3 : v (96 * b0 ^ 2 * α0 - 88 * b0 * b1) ≤ 1 := by
    refine v.map_sub_le ?_ ?_
    · have : 96 * b0 ^ 2 * α0 = ((96 : ℤ) : K) * (b0 ^ 2 * α0) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 (pow1 hb0 2) hα0)
    · have : 88 * b0 * b1 = ((88 : ℤ) : K) * (b0 * b1) := by push_cast; ring
      rw [this]; exact val_intCast_mul_le_one v _ (mul1 hb0 hb1)
  unfold tripleTheta
  refine v.map_add_lt (v.map_add_lt ?_ ?_) ?_
  · rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow]
    exact (mul_le_of_le_one_right zero_le hc1).trans_lt h1
  · rw [v.map_mul, v.map_mul, v.map_pow]
    exact (mul_le_of_le_one_right zero_le hc2).trans_lt h2
  · rw [v.map_mul, v.map_mul, v.map_mul]
    exact (mul_le_of_le_one_right zero_le hc3).trans_lt h3

/-- Helper bounding the 8 non-`y⁴` monomials of a homogeneous quartic `Q(x, y, z)` strictly below
    `(v y)⁴` whenever `v x < v y` and `v z < v y`. -/
lemma val_quartic_tail_y4_lt (v : Valuation K Γ₀) (c1 c2 c3 c4 c5 c6 c7 c8 : ℤ)
    {x y z : K} (hy0 : y ≠ 0) (hxy : v x < v y) (hzy : v z < v y) :
    v ((c1 : K) * x ^ 2 * y ^ 2 + (c2 : K) * x ^ 2 * y * z + (c3 : K) * x ^ 2 * z ^ 2 +
       (c4 : K) * x * y ^ 3 + (c5 : K) * x * y ^ 2 * z + (c6 : K) * x * y * z ^ 2 +
       (c7 : K) * y ^ 3 * z + (c8 : K) * y ^ 2 * z ^ 2) < v y ^ 4 := by
  have hy : 0 < v y := v.pos_iff.mpr hy0
  have hxle : v x ≤ v y := hxy.le
  have hzle : v z ≤ v y := hzy.le
  have hlt1 : v (x ^ 2 * y ^ 2) < v y ^ 4 := by
    rw [v.map_mul, v.map_pow, v.map_pow]
    have : v y ^ 4 = v y ^ 2 * v y ^ 2 := by cmul
    rw [this]
    have hx2 : v x ^ 2 < v y ^ 2 := by
      rw [sq, sq]
      calc v x * v x ≤ v x * v y := mul_le_mul_left' hxle _
        _ < v y * v y := mul_lt_mul_of_pos_right hxy hy
    exact mul_lt_mul_of_pos_right hx2 (pow_pos hy 2)
  have hlt2 : v (x ^ 2 * y * z) < v y ^ 4 := by
    rw [v.map_mul, v.map_mul, v.map_pow]
    have : v y ^ 4 = v y ^ 2 * v y * v y := by cmul
    rw [this]
    exact (mul_le_mul_right' (mul_le_mul_right' (val_pow_le_of_le hxle 2) (v y)) (v z)).trans_lt
      (mul_lt_mul_of_pos_left hzy (mul_pos (pow_pos hy 2) hy))
  have hlt3 : v (x ^ 2 * z ^ 2) < v y ^ 4 := by
    rw [v.map_mul, v.map_pow, v.map_pow]
    have : v y ^ 4 = v y ^ 2 * v y ^ 2 := by cmul
    rw [this]
    have hz2 : v z ^ 2 < v y ^ 2 := by
      rw [sq, sq]
      calc v z * v z ≤ v z * v y := mul_le_mul_left' hzle _
        _ < v y * v y := mul_lt_mul_of_pos_right hzy hy
    exact (mul_le_mul_right' (val_pow_le_of_le hxle 2) (v z ^ 2)).trans_lt
      (mul_lt_mul_of_pos_left hz2 (pow_pos hy 2))
  have hlt4 : v (x * y ^ 3) < v y ^ 4 := by
    rw [v.map_mul, v.map_pow]
    have : v y ^ 4 = v y * v y ^ 3 := by cmul
    rw [this]; exact mul_lt_mul_of_pos_right hxy (pow_pos hy 3)
  have hlt5 : v (x * y ^ 2 * z) < v y ^ 4 := by
    rw [v.map_mul, v.map_mul, v.map_pow]
    have : v y ^ 4 = v y * v y ^ 2 * v y := by cmul
    rw [this]
    exact (mul_le_mul_right' (mul_le_mul_right' hxle (v y ^ 2)) (v z)).trans_lt
      (mul_lt_mul_of_pos_left hzy (mul_pos hy (pow_pos hy 2)))
  have hlt6 : v (x * y * z ^ 2) < v y ^ 4 := by
    rw [v.map_mul, v.map_mul, v.map_pow]
    have : v y ^ 4 = v y * v y * v y ^ 2 := by cmul
    rw [this]
    have hz2 : v z ^ 2 < v y ^ 2 := by
      rw [sq, sq]
      calc v z * v z ≤ v z * v y := mul_le_mul_left' hzle _
        _ < v y * v y := mul_lt_mul_of_pos_right hzy hy
    exact (mul_le_mul_right' (mul_le_mul_right' hxle (v y)) (v z ^ 2)).trans_lt
      (mul_lt_mul_of_pos_left hz2 (mul_pos hy hy))
  have hlt7 : v (y ^ 3 * z) < v y ^ 4 := by
    rw [v.map_mul, v.map_pow]
    have : v y ^ 4 = v y ^ 3 * v y := by cmul
    rw [this]; exact mul_lt_mul_of_pos_left hzy (pow_pos hy 3)
  have hlt8 : v (y ^ 2 * z ^ 2) < v y ^ 4 := by
    rw [v.map_mul, v.map_pow, v.map_pow]
    have : v y ^ 4 = v y ^ 2 * v y ^ 2 := by cmul
    rw [this]
    have hz2 : v z ^ 2 < v y ^ 2 := by
      rw [sq, sq]
      calc v z * v z ≤ v z * v y := mul_le_mul_left' hzle _
        _ < v y * v y := mul_lt_mul_of_pos_right hzy hy
    exact mul_lt_mul_of_pos_left hz2 (pow_pos hy 2)
  refine v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [mul_assoc]; exact val_intCast_mul_lt v c1 hlt1
  · have : (c2 : K) * x ^ 2 * y * z = (c2 : K) * (x ^ 2 * y * z) := by ring
    rw [this]; exact val_intCast_mul_lt v c2 hlt2
  · rw [mul_assoc]; exact val_intCast_mul_lt v c3 hlt3
  · rw [mul_assoc]; exact val_intCast_mul_lt v c4 hlt4
  · have : (c5 : K) * x * y ^ 2 * z = (c5 : K) * (x * y ^ 2 * z) := by ring
    rw [this]; exact val_intCast_mul_lt v c5 hlt5
  · have : (c6 : K) * x * y * z ^ 2 = (c6 : K) * (x * y * z ^ 2) := by ring
    rw [this]; exact val_intCast_mul_lt v c6 hlt6
  · rw [mul_assoc]; exact val_intCast_mul_lt v c7 hlt7
  · rw [mul_assoc]; exact val_intCast_mul_lt v c8 hlt8

/-- Helper bounding the 8 non-`x² y²` monomials of `Q(x, z, y)` strictly below `(v x)² (v y)²`
    whenever `v z < v y ≤ v x` (with `x, y ≠ 0`). -/
lemma val_quartic_tail_x2y2_lt (v : Valuation K Γ₀) (c1 c2 c3 c4 c5 c6 c7 c8 : ℤ)
    {x y z : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hzy : v z < v y) (hyx : v y ≤ v x) :
    v ((c1 : K) * x ^ 2 * z ^ 2 + (c2 : K) * x ^ 2 * z * y +
       (c3 : K) * x * z ^ 3 + (c4 : K) * x * z ^ 2 * y + (c5 : K) * x * z * y ^ 2 +
       (c6 : K) * z ^ 4 + (c7 : K) * z ^ 3 * y + (c8 : K) * z ^ 2 * y ^ 2) < v x ^ 2 * v y ^ 2 := by
  have hx : 0 < v x := v.pos_iff.mpr hx0
  have hy : 0 < v y := v.pos_iff.mpr hy0
  have hzx : v z ≤ v x := hzy.le.trans hyx
  have hstep : v x ^ 2 * v y * v z < v x ^ 2 * v y ^ 2 := by
    have : v x ^ 2 * v y ^ 2 = v x ^ 2 * v y * v y := by cmul
    rw [this]; exact mul_lt_mul_of_pos_left hzy (mul_pos (pow_pos hx 2) hy)
  have h1 : v (x ^ 2 * z ^ 2) < v x ^ 2 * v y ^ 2 := by
    rw [v.map_mul, v.map_pow, v.map_pow]
    calc v x ^ 2 * v z ^ 2 = v x ^ 2 * v z * v z := by cmul
      _ ≤ v x ^ 2 * v y * v z := mul_le_mul_right' (mul_le_mul_left' hzy.le _) _
      _ < v x ^ 2 * v y ^ 2 := hstep
  have h2 : v (x ^ 2 * z * y) < v x ^ 2 * v y ^ 2 := by
    rw [v.map_mul, v.map_mul, v.map_pow]
    have : v x ^ 2 * v z * v y = v x ^ 2 * v y * v z := by cmul
    rw [this]; exact hstep
  have h3 : v (x * z ^ 3) < v x ^ 2 * v y ^ 2 := by
    rw [v.map_mul, v.map_pow]
    calc v x * v z ^ 3 = v x * v z * v z * v z := by cmul
      _ ≤ v x * v x * v y * v z :=
          mul_le_mul_right' (mul_le_mul' (mul_le_mul_left' hzx _) hzy.le) _
      _ = v x ^ 2 * v y * v z := by cmul
      _ < v x ^ 2 * v y ^ 2 := hstep
  have h4 : v (x * z ^ 2 * y) < v x ^ 2 * v y ^ 2 := by
    rw [v.map_mul, v.map_mul, v.map_pow]
    calc v x * v z ^ 2 * v y = v x * v z * v y * v z := by cmul
      _ ≤ v x * v x * v y * v z :=
          mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' hzx _) _) _
      _ = v x ^ 2 * v y * v z := by cmul
      _ < v x ^ 2 * v y ^ 2 := hstep
  have h5 : v (x * z * y ^ 2) < v x ^ 2 * v y ^ 2 := by
    rw [v.map_mul, v.map_mul, v.map_pow]
    calc v x * v z * v y ^ 2 = v x * v y * v y * v z := by cmul
      _ ≤ v x * v x * v y * v z :=
          mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' hyx _) _) _
      _ = v x ^ 2 * v y * v z := by cmul
      _ < v x ^ 2 * v y ^ 2 := hstep
  have h6 : v (z ^ 4) < v x ^ 2 * v y ^ 2 := by
    rw [v.map_pow]
    calc v z ^ 4 = v z * v z * v z * v z := by cmul
      _ ≤ v x * v x * v y * v z :=
          mul_le_mul_right' (mul_le_mul' (mul_le_mul' hzx hzx) hzy.le) _
      _ = v x ^ 2 * v y * v z := by cmul
      _ < v x ^ 2 * v y ^ 2 := hstep
  have h7 : v (z ^ 3 * y) < v x ^ 2 * v y ^ 2 := by
    rw [v.map_mul, v.map_pow]
    calc v z ^ 3 * v y = v z * v z * v y * v z := by cmul
      _ ≤ v x * v x * v y * v z :=
          mul_le_mul_right' (mul_le_mul_right' (mul_le_mul' hzx hzx) _) _
      _ = v x ^ 2 * v y * v z := by cmul
      _ < v x ^ 2 * v y ^ 2 := hstep
  have h8 : v (z ^ 2 * y ^ 2) < v x ^ 2 * v y ^ 2 := by
    rw [v.map_mul, v.map_pow, v.map_pow]
    calc v z ^ 2 * v y ^ 2 = v z * v y * v y * v z := by cmul
      _ ≤ v x * v x * v y * v z :=
          mul_le_mul_right' (mul_le_mul_right' (mul_le_mul' hzx hyx) _) _
      _ = v x ^ 2 * v y * v z := by cmul
      _ < v x ^ 2 * v y ^ 2 := hstep
  refine v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [mul_assoc]; exact val_intCast_mul_lt v c1 h1
  · have : (c2 : K) * x ^ 2 * z * y = (c2 : K) * (x ^ 2 * z * y) := by ring
    rw [this]; exact val_intCast_mul_lt v c2 h2
  · rw [mul_assoc]; exact val_intCast_mul_lt v c3 h3
  · have : (c4 : K) * x * z ^ 2 * y = (c4 : K) * (x * z ^ 2 * y) := by ring
    rw [this]; exact val_intCast_mul_lt v c4 h4
  · have : (c5 : K) * x * z * y ^ 2 = (c5 : K) * (x * z * y ^ 2) := by ring
    rw [this]; exact val_intCast_mul_lt v c5 h5
  · exact val_intCast_mul_lt v c6 h6
  · rw [mul_assoc]; exact val_intCast_mul_lt v c7 h7
  · rw [mul_assoc]; exact val_intCast_mul_lt v c8 h8

/-- Unified Triple-Pole Valuation Depth Theorem engine covering BOTH `γ = -1` and `γ = -1/2`!
    Given a triple pole cluster `{x, y, z}` with `v x, v y, v z < 1`, pairwise distinct nonzero
    roots, unit regular factors `b0_y, b0_z`, integral Taylor data `b1, b2, α0, α1` at `y` and `z`,
    and integer quartic `Q(x, y, z)` whose leading `(y⁴, x² z²)` coefficients and Face-C / Face-B
    resultants are units in `𝒪_v`: if `h♯(y)` and `h♯(z)` are BOTH integral (`v h_y ≤ 1`,
    `v h_z ≤ 1`), then **`v x = v y ∧ v y = v z`**! -/
theorem triple_pole_depth_general (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1)
    (g_num : ℤ)
    (c22 c21 c20 c13 c12 c11 c04 c03 c02 : ℤ)
    (hc04_unit : v (c04 : K) = 1) (hc20_unit : v (c20 : K) = 1)
    (hresC_unit : v ((sylvesterQuadRes c04 c03 c02 c02 c03 c04 : ℤ) : K) = 1)
    (hresB_unit : v ((sylvesterQuadRes c22 c21 c20 c20 c21 c22 : ℤ) : K) = 1)
    {x y z b0_y b1_y b2_y α0_y α1_y b0_z b1_z b2_z α0_z α1_z h_y h_z : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hvx : v x < 1) (hvy : v y < 1) (hvz : v z < 1)
    (hb0_y : v b0_y = 1) (hb1_y : v b1_y ≤ 1) (hb2_y : v b2_y ≤ 1)
    (hα0_y : v α0_y ≤ 1) (hα1_y : v α1_y ≤ 1)
    (hb0_z : v b0_z = 1) (hb1_z : v b1_z ≤ 1) (hb2_z : v b2_z ≤ 1)
    (hα0_z : v α0_z ≤ 1) (hα1_z : v α1_z ≤ 1)
    (hhy : v h_y ≤ 1) (hhz : v h_z ≤ 1)
    (hid_y :
      96 * y * (b0_y * ((y - x) * (y - z))) ^ 3 * h_y =
        b0_y ^ 2 * ((c22 : K) * x ^ 2 * y ^ 2 + (c21 : K) * x ^ 2 * y * z + (c20 : K) * x ^ 2 * z ^ 2 +
          (c13 : K) * x * y ^ 3 + (c12 : K) * x * y ^ 2 * z + (c11 : K) * x * y * z ^ 2 +
          (c04 : K) * y ^ 4 + (c03 : K) * y ^ 3 * z + (c02 : K) * y ^ 2 * z ^ 2) +
        tripleTheta g_num x y z b0_y b1_y b2_y α0_y α1_y)
    (hid_z :
      96 * z * (b0_z * ((z - x) * (z - y))) ^ 3 * h_z =
        b0_z ^ 2 * ((c22 : K) * x ^ 2 * z ^ 2 + (c21 : K) * x ^ 2 * z * y + (c20 : K) * x ^ 2 * y ^ 2 +
          (c13 : K) * x * z ^ 3 + (c12 : K) * x * z ^ 2 * y + (c11 : K) * x * z * y ^ 2 +
          (c04 : K) * z ^ 4 + (c03 : K) * z ^ 3 * y + (c02 : K) * z ^ 2 * y ^ 2) +
        tripleTheta g_num x z y b0_z b1_z b2_z α0_z α1_z) :
    v x = v y ∧ v y = v z := by
  have ⟨_, _, _, _, _, _, h96⟩ := val_ofNat_units_2_3 v h2 h3
  -- Step 1: Rule out `v z < v y` (and by symmetry `v y < v z`), proving `v y = v z`!
  have hno_z_lt_y :
      ∀ (y' z' b0y b1y b2y α0y α1y b0z b1z b2z α0z α1z hy' hz' : K),
        y' ≠ 0 → z' ≠ 0 → v z' < v y' → v y' < 1 →
        v b0y = 1 → v b1y ≤ 1 → v b2y ≤ 1 → v α0y ≤ 1 → v α1y ≤ 1 →
        v b0z = 1 → v b1z ≤ 1 → v b2z ≤ 1 → v α0z ≤ 1 → v α1z ≤ 1 →
        v hy' ≤ 1 → v hz' ≤ 1 →
        96 * y' * (b0y * ((y' - x) * (y' - z'))) ^ 3 * hy' =
          b0y ^ 2 * ((c22 : K) * x ^ 2 * y' ^ 2 + (c21 : K) * x ^ 2 * y' * z' + (c20 : K) * x ^ 2 * z' ^ 2 +
            (c13 : K) * x * y' ^ 3 + (c12 : K) * x * y' ^ 2 * z' + (c11 : K) * x * y' * z' ^ 2 +
            (c04 : K) * y' ^ 4 + (c03 : K) * y' ^ 3 * z' + (c02 : K) * y' ^ 2 * z' ^ 2) +
          tripleTheta g_num x y' z' b0y b1y b2y α0y α1y →
        96 * z' * (b0z * ((z' - x) * (z' - y'))) ^ 3 * hz' =
          b0z ^ 2 * ((c22 : K) * x ^ 2 * z' ^ 2 + (c21 : K) * x ^ 2 * z' * y' + (c20 : K) * x ^ 2 * y' ^ 2 +
            (c13 : K) * x * z' ^ 3 + (c12 : K) * x * z' ^ 2 * y' + (c11 : K) * x * z' * y' ^ 2 +
            (c04 : K) * z' ^ 4 + (c03 : K) * z' ^ 3 * y' + (c02 : K) * z' ^ 2 * y' ^ 2) +
          tripleTheta g_num x z' y' b0z b1z b2z α0z α1z →
        False := by
    intro y' z' b0y b1y b2y α0y α1y b0z b1z b2z α0z α1z hy' hz'
      hy'0 hz'0 hzy' hvy' hb0y hb1y hb2y hα0y hα1y hb0z hb1z hb2z hα0z hα1z hhy' hhz' hidy hidz
    have hvz' : v z' < 1 := hzy'.trans hvy'
    have hpy' : 0 < v y' := v.pos_iff.mpr hy'0
    have hpz' : 0 < v z' := v.pos_iff.mpr hz'0
    have hpx : 0 < v x := v.pos_iff.mpr hx0
    rcases lt_or_ge (v x) (v y') with hxy' | hy'x
    · -- Subcase 1a: `v x < v y'` and `v z' < v y'` (so `y'` is strictly shallowest): evaluate at `y'`!
      have hd1 : v (y' - x) = v y' := v.map_sub_eq_of_lt_left hxy'
      have hd2 : v (y' - z') = v y' := v.map_sub_eq_of_lt_left hzy'
      have hc_val : v ((y' - x) * (y' - z')) = v y' ^ 2 := by rw [v.map_mul, hd1, hd2, sq]
      have hu_le : v (y' ^ 2 - x * z') ≤ v y' ^ 2 := by
        refine v.map_sub_le (by rw [v.map_pow]) ?_
        rw [v.map_mul, sq]
        exact mul_le_mul' hxy'.le hzy'.le
      -- LHS has valuation `≤ (v y')^7`
      have hlhs : v (96 * y' * (b0y * ((y' - x) * (y' - z'))) ^ 3 * hy') ≤ v y' ^ 7 := by
        rw [v.map_mul, v.map_mul, v.map_mul, h96, one_mul, v.map_pow, v.map_mul, hb0y, one_mul, hc_val]
        have h1 : v y' * (v y' ^ 2) ^ 3 = v y' ^ 7 := by cmul
        rw [h1]; exact mul_le_of_le_one_right zero_le hhy'
      -- `Q` has valuation `(v y')^4` (dominated by `c04 * y'^4`)
      have hQ_val : v (b0y ^ 2 * ((c22 : K) * x ^ 2 * y' ^ 2 + (c21 : K) * x ^ 2 * y' * z' +
          (c20 : K) * x ^ 2 * z' ^ 2 + (c13 : K) * x * y' ^ 3 + (c12 : K) * x * y' ^ 2 * z' +
          (c11 : K) * x * y' * z' ^ 2 + (c04 : K) * y' ^ 4 + (c03 : K) * y' ^ 3 * z' +
          (c02 : K) * y' ^ 2 * z' ^ 2)) = v y' ^ 4 := by
        rw [v.map_mul, val_eq_one_of_pow v hb0y 2, one_mul]
        have hrew : (c22 : K) * x ^ 2 * y' ^ 2 + (c21 : K) * x ^ 2 * y' * z' +
            (c20 : K) * x ^ 2 * z' ^ 2 + (c13 : K) * x * y' ^ 3 + (c12 : K) * x * y' ^ 2 * z' +
            (c11 : K) * x * y' * z' ^ 2 + (c04 : K) * y' ^ 4 + (c03 : K) * y' ^ 3 * z' +
            (c02 : K) * y' ^ 2 * z' ^ 2 =
            (c04 : K) * y' ^ 4 +
            ((c22 : K) * x ^ 2 * y' ^ 2 + (c21 : K) * x ^ 2 * y' * z' + (c20 : K) * x ^ 2 * z' ^ 2 +
             (c13 : K) * x * y' ^ 3 + (c12 : K) * x * y' ^ 2 * z' + (c11 : K) * x * y' * z' ^ 2 +
             (c03 : K) * y' ^ 3 * z' + (c02 : K) * y' ^ 2 * z' ^ 2) := by ring
        rw [hrew]
        have hlead : v ((c04 : K) * y' ^ 4) = v y' ^ 4 := by
          rw [v.map_mul, hc04_unit, one_mul, v.map_pow]
        have htail := val_quartic_tail_y4_lt v c22 c21 c20 c13 c12 c11 c03 c02 hy'0 hxy' hzy'
        rw [v.map_add_eq_of_lt_left (htail.trans_eq hlead.symm), hlead]
      -- `Θ` has valuation `< (v y')^4`
      have hTh : v (tripleTheta g_num x y' z' b0y b1y b2y α0y α1y) < v y' ^ 4 := by
        refine val_tripleTheta_le v g_num hb0y.le hb1y hb2y hα0y hα1y ?_ ?_ ?_
        · rw [hc_val]; have : v y' ^ 2 * (v y' ^ 2) ^ 2 = v y' ^ 6 := by cmul
          rw [this]; exact val_pow_lt_of_lt_one hpy' hvy' (by omega : 4 < 6)
        · rw [hc_val]; have : v y' * (v y' ^ 2) ^ 2 = v y' ^ 5 := by cmul
          rw [this]; exact val_pow_lt_of_lt_one hpy' hvy' (by omega : 4 < 5)
        · rw [hc_val]
          calc v y' * v y' ^ 2 * v (y' ^ 2 - x * z') ≤ v y' * v y' ^ 2 * v y' ^ 2 :=
                mul_le_mul_left' hu_le _
            _ = v y' ^ 5 := by cmul
            _ < v y' ^ 4 := val_pow_lt_of_lt_one hpy' hvy' (by omega : 4 < 5)
      have hrhs : v (b0y ^ 2 * ((c22 : K) * x ^ 2 * y' ^ 2 + (c21 : K) * x ^ 2 * y' * z' +
          (c20 : K) * x ^ 2 * z' ^ 2 + (c13 : K) * x * y' ^ 3 + (c12 : K) * x * y' ^ 2 * z' +
          (c11 : K) * x * y' * z' ^ 2 + (c04 : K) * y' ^ 4 + (c03 : K) * y' ^ 3 * z' +
          (c02 : K) * y' ^ 2 * z' ^ 2) + tripleTheta g_num x y' z' b0y b1y b2y α0y α1y) = v y' ^ 4 := by
        rw [v.map_add_eq_of_lt_left (hTh.trans_eq hQ_val.symm), hQ_val]
      rw [hidy, hrhs] at hlhs
      exact not_lt_of_ge hlhs (val_pow_lt_of_lt_one hpy' hvy' (by omega : 4 < 7))
    · -- Subcase 1b: `v z' < v y' ≤ v x < 1` (so `z'` is strictly deepest): evaluate at `z'`!
      have hzx : v z' < v x := hzy'.trans_le hy'x
      have hd1 : v (z' - x) = v x := v.map_sub_eq_of_lt_right hzx
      have hd2 : v (z' - y') = v y' := v.map_sub_eq_of_lt_right hzy'
      have hc_val : v ((z' - x) * (z' - y')) = v x * v y' := by rw [v.map_mul, hd1, hd2]
      have hu_le : v (z' ^ 2 - x * y') ≤ v x * v y' := by
        refine v.map_sub_le ?_ (by rw [v.map_mul])
        rw [v.map_pow, sq]
        exact mul_le_mul' hzx.le hzy'.le
      have hGpos : 0 < v x ^ 2 * v y' ^ 2 := mul_pos (pow_pos hpx 2) (pow_pos hpy' 2)
      -- LHS at `z'` has valuation `< v x ^ 2 * v y' ^ 2`
      have hlhs : v (96 * z' * (b0z * ((z' - x) * (z' - y'))) ^ 3 * hz') < v x ^ 2 * v y' ^ 2 := by
        rw [v.map_mul, v.map_mul, v.map_mul, h96, one_mul, v.map_pow, v.map_mul, hb0z, one_mul, hc_val]
        calc v z' * (v x * v y') ^ 3 * v hz'
            ≤ v z' * (v x * v y') ^ 3 * 1 := mul_le_mul_left' hhz' _
          _ = (v z' * v x * v y') * (v x ^ 2 * v y' ^ 2) := by cmul
          _ < 1 * (v x ^ 2 * v y' ^ 2) := by
              have hlt1 : v z' * v x * v y' < 1 := by
                calc v z' * v x * v y' ≤ 1 * 1 * v y' :=
                      mul_le_mul_right' (mul_le_mul' hvz'.le hvx.le) _
                  _ = v y' := by simp
                  _ < 1 := hvy'
              exact mul_lt_mul_of_pos_right hlt1 hGpos
          _ = v x ^ 2 * v y' ^ 2 := one_mul _
      -- `Q` at `z'` has valuation `v x ^ 2 * v y' ^ 2` (dominated by `c20 * x^2 * y'^2`)
      have hQ_val : v (b0z ^ 2 * ((c22 : K) * x ^ 2 * z' ^ 2 + (c21 : K) * x ^ 2 * z' * y' +
          (c20 : K) * x ^ 2 * y' ^ 2 + (c13 : K) * x * z' ^ 3 + (c12 : K) * x * z' ^ 2 * y' +
          (c11 : K) * x * z' * y' ^ 2 + (c04 : K) * z' ^ 4 + (c03 : K) * z' ^ 3 * y' +
          (c02 : K) * z' ^ 2 * y' ^ 2)) = v x ^ 2 * v y' ^ 2 := by
        rw [v.map_mul, val_eq_one_of_pow v hb0z 2, one_mul]
        have hrew : (c22 : K) * x ^ 2 * z' ^ 2 + (c21 : K) * x ^ 2 * z' * y' +
            (c20 : K) * x ^ 2 * y' ^ 2 + (c13 : K) * x * z' ^ 3 + (c12 : K) * x * z' ^ 2 * y' +
            (c11 : K) * x * z' * y' ^ 2 + (c04 : K) * z' ^ 4 + (c03 : K) * z' ^ 3 * y' +
            (c02 : K) * z' ^ 2 * y' ^ 2 =
            (c20 : K) * x ^ 2 * y' ^ 2 +
            ((c22 : K) * x ^ 2 * z' ^ 2 + (c21 : K) * x ^ 2 * z' * y' +
             (c13 : K) * x * z' ^ 3 + (c12 : K) * x * z' ^ 2 * y' + (c11 : K) * x * z' * y' ^ 2 +
             (c04 : K) * z' ^ 4 + (c03 : K) * z' ^ 3 * y' + (c02 : K) * z' ^ 2 * y' ^ 2) := by ring
        rw [hrew]
        have hlead : v ((c20 : K) * x ^ 2 * y' ^ 2) = v x ^ 2 * v y' ^ 2 := by
          rw [v.map_mul, v.map_mul, hc20_unit, one_mul, v.map_pow, v.map_pow]
        have htail := val_quartic_tail_x2y2_lt v c22 c21 c13 c12 c11 c04 c03 c02 hx0 hy'0 hzy' hy'x
        rw [v.map_add_eq_of_lt_left (htail.trans_eq hlead.symm), hlead]
      -- `Θ` at `z'` has valuation `< v x ^ 2 * v y' ^ 2`
      have hTh : v (tripleTheta g_num x z' y' b0z b1z b2z α0z α1z) < v x ^ 2 * v y' ^ 2 := by
        refine val_tripleTheta_le v g_num hb0z.le hb1z hb2z hα0z hα1z ?_ ?_ ?_
        · rw [hc_val]
          have h1 : v z' ^ 2 * (v x * v y') ^ 2 = v z' ^ 2 * (v x ^ 2 * v y' ^ 2) := by cmul
          rw [h1]
          have hz2_lt : v z' ^ 2 < 1 := by
            simpa only [pow_zero] using val_pow_lt_of_lt_one hpz' hvz' (by omega : 0 < 2)
          exact mul_lt_of_lt_one_left hz2_lt hGpos
        · rw [hc_val]
          have h1 : v z' * (v x * v y') ^ 2 = v z' * (v x ^ 2 * v y' ^ 2) := by cmul
          rw [h1]; exact mul_lt_of_lt_one_left hvz' hGpos
        · rw [hc_val]
          calc v z' * (v x * v y') * v (z' ^ 2 - x * y')
              ≤ v z' * (v x * v y') * (v x * v y') := mul_le_mul_left' hu_le _
            _ = v z' * (v x ^ 2 * v y' ^ 2) := by cmul
            _ < v x ^ 2 * v y' ^ 2 := mul_lt_of_lt_one_left hvz' hGpos
      have hrhs : v (b0z ^ 2 * ((c22 : K) * x ^ 2 * z' ^ 2 + (c21 : K) * x ^ 2 * z' * y' +
          (c20 : K) * x ^ 2 * y' ^ 2 + (c13 : K) * x * z' ^ 3 + (c12 : K) * x * z' ^ 2 * y' +
          (c11 : K) * x * z' * y' ^ 2 + (c04 : K) * z' ^ 4 + (c03 : K) * z' ^ 3 * y' +
          (c02 : K) * z' ^ 2 * y' ^ 2) + tripleTheta g_num x z' y' b0z b1z b2z α0z α1z) =
          v x ^ 2 * v y' ^ 2 := by
        rw [v.map_add_eq_of_lt_left (hTh.trans_eq hQ_val.symm), hQ_val]
      rw [hidz, hrhs] at hlhs
      exact lt_irrefl _ hlhs
  have hyz : v y = v z := by
    rcases lt_trichotomy (v y) (v z) with hlt | heq | hgt
    · exact (hno_z_lt_y z y b0_z b1_z b2_z α0_z α1_z b0_y b1_y b2_y α0_y α1_y h_z h_y
        hz0 hy0 hlt hvz hb0_z hb1_z hb2_z hα0_z hα1_z hb0_y hb1_y hb2_y hα0_y hα1_y hhz hhy
        hid_z hid_y).elim
    · exact heq
    · exact (hno_z_lt_y y z b0_y b1_y b2_y α0_y α1_y b0_z b1_z b2_z α0_z α1_z h_y h_z
        hy0 hz0 hgt hvy hb0_y hb1_y hb2_y hα0_y hα1_y hb0_z hb1_z hb2_z hα0_z hα1_z hhy hhz
        hid_y hid_z).elim
  -- Step 2: Set `e = v z = v y` and `s = y / z` (`v s = 1`); rule out `v x < e` (Face C) and
  --         `e < v x` (Face B) using `val_reciprocal_quad_not_both_lt_one`!
  set e : Γ₀ := v z
  set s : K := y / z
  have hs_eq1 : v s = 1 := by rw [v.map_div, hyz, div_self (v.ne_zero_iff.mpr hz0)]
  have he_pos : 0 < e := v.pos_iff.mpr hz0
  have he_lt1 : e < 1 := hvz
  have hpx : 0 < v x := v.pos_iff.mpr hx0
  have hxy_eq : v x = v y := by
    rw [hyz]
    rcases lt_trichotomy (v x) e with hlt | heq | hgt
    · -- Face C (`v x < e`): both `q_C(s)` and `q_C^∨(s)` lie in `𝔪_v`, contradicting `hresC_unit`!
      have he4_pos : 0 < e ^ 4 := pow_pos he_pos 4
      have hfaceC :
          ∀ (a0 a1 b0 b1 b2 α0 α1 h : K),
            v a0 = e → v a1 = e → v b0 = 1 → v b1 ≤ 1 → v b2 ≤ 1 → v α0 ≤ 1 → v α1 ≤ 1 → v h ≤ 1 →
            96 * a0 * (b0 * ((a0 - x) * (a0 - a1))) ^ 3 * h =
              b0 ^ 2 * ((c22 : K) * x ^ 2 * a0 ^ 2 + (c21 : K) * x ^ 2 * a0 * a1 + (c20 : K) * x ^ 2 * a1 ^ 2 +
                (c13 : K) * x * a0 ^ 3 + (c12 : K) * x * a0 ^ 2 * a1 + (c11 : K) * x * a0 * a1 ^ 2 +
                (c04 : K) * a0 ^ 4 + (c03 : K) * a0 ^ 3 * a1 + (c02 : K) * a0 ^ 2 * a1 ^ 2) +
              tripleTheta g_num x a0 a1 b0 b1 b2 α0 α1 →
            v ((c04 : K) * a0 ^ 4 + (c03 : K) * a0 ^ 3 * a1 + (c02 : K) * a0 ^ 2 * a1 ^ 2) < e ^ 4 := by
        intro a0 a1 b0 b1 b2 α0 α1 h ha0 ha1 hb0 hb1 hb2 hα0 hα1 hh hid
        have hda0x : v (a0 - x) ≤ e := (v.map_sub a0 x).trans (max_le ha0.le hlt.le)
        have hda01 : v (a0 - a1) ≤ e := (v.map_sub a0 a1).trans (max_le ha0.le ha1.le)
        have hc_le : v ((a0 - x) * (a0 - a1)) ≤ e ^ 2 := by
          rw [v.map_mul, sq]; exact mul_le_mul' hda0x hda01
        have hu_le : v (a0 ^ 2 - x * a1) ≤ e ^ 2 := by
          refine v.map_sub_le (by rw [v.map_pow, ha0]) ?_
          rw [v.map_mul, ha1, sq]; exact mul_le_mul_right' hlt.le e
        have hlhs : v (96 * a0 * (b0 * ((a0 - x) * (a0 - a1))) ^ 3 * h) < e ^ 4 := by
          rw [v.map_mul, v.map_mul, v.map_mul, h96, one_mul, ha0, v.map_pow, v.map_mul, hb0, one_mul]
          calc e * v ((a0 - x) * (a0 - a1)) ^ 3 * v h
              ≤ e * (e ^ 2) ^ 3 * 1 := mul_le_mul' (mul_le_mul_left' (val_pow_le_of_le hc_le 3) e) hh
            _ = e ^ 7 := by cmul
            _ < e ^ 4 := val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 4 < 7)
        have hTh : v (tripleTheta g_num x a0 a1 b0 b1 b2 α0 α1) < e ^ 4 := by
          refine val_tripleTheta_le v g_num hb0.le hb1 hb2 hα0 hα1 ?_ ?_ ?_
          · calc v a0 ^ 2 * v ((a0 - x) * (a0 - a1)) ^ 2 ≤ e ^ 2 * (e ^ 2) ^ 2 :=
                  mul_le_mul' (by rw [ha0]) (val_pow_le_of_le hc_le 2)
              _ = e ^ 6 := by cmul
              _ < e ^ 4 := val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 4 < 6)
          · calc v a0 * v ((a0 - x) * (a0 - a1)) ^ 2 ≤ e * (e ^ 2) ^ 2 :=
                  mul_le_mul' ha0.le (val_pow_le_of_le hc_le 2)
              _ = e ^ 5 := by cmul
              _ < e ^ 4 := val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 4 < 5)
          · calc v a0 * v ((a0 - x) * (a0 - a1)) * v (a0 ^ 2 - x * a1)
                ≤ e * e ^ 2 * e ^ 2 := mul_le_mul' (mul_le_mul' ha0.le hc_le) hu_le
              _ = e ^ 5 := by cmul
              _ < e ^ 4 := val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 4 < 5)
        have hxterms : v ((c22 : K) * x ^ 2 * a0 ^ 2 + (c21 : K) * x ^ 2 * a0 * a1 +
            (c20 : K) * x ^ 2 * a1 ^ 2 + (c13 : K) * x * a0 ^ 3 +
            (c12 : K) * x * a0 ^ 2 * a1 + (c11 : K) * x * a0 * a1 ^ 2) < e ^ 4 := by
          have hx_e3 : v x * e ^ 3 < e ^ 4 := by
            have : e ^ 4 = e * e ^ 3 := by cmul
            rw [this]; exact mul_lt_mul_of_pos_right hlt (pow_pos he_pos 3)
          have hx2_e2 : v x ^ 2 * e ^ 2 < e ^ 4 := by
            calc v x ^ 2 * e ^ 2 = v x * v x * e ^ 2 := by cmul
              _ ≤ v x * e * e ^ 2 := mul_le_mul_right' (mul_le_mul_left' hlt.le _) _
              _ = v x * e ^ 3 := by cmul
              _ < e ^ 4 := hx_e3
          refine v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) ?_) ?_) ?_
          · rw [mul_assoc]; refine val_intCast_mul_lt v c22 ?_
            rw [v.map_mul, v.map_pow, v.map_pow, ha0]; exact hx2_e2
          · have : (c21 : K) * x ^ 2 * a0 * a1 = (c21 : K) * (x ^ 2 * a0 * a1) := by ring
            rw [this]; refine val_intCast_mul_lt v c21 ?_
            rw [v.map_mul, v.map_mul, v.map_pow, ha0, ha1, mul_assoc, ← sq]; exact hx2_e2
          · rw [mul_assoc]; refine val_intCast_mul_lt v c20 ?_
            rw [v.map_mul, v.map_pow, v.map_pow, ha1]; exact hx2_e2
          · rw [mul_assoc]; refine val_intCast_mul_lt v c13 ?_
            rw [v.map_mul, v.map_pow, ha0]; exact hx_e3
          · have : (c12 : K) * x * a0 ^ 2 * a1 = (c12 : K) * (x * a0 ^ 2 * a1) := by ring
            rw [this]; refine val_intCast_mul_lt v c12 ?_
            rw [v.map_mul, v.map_mul, v.map_pow, ha0, ha1]
            have : v x * e ^ 2 * e = v x * e ^ 3 := by cmul
            rw [this]; exact hx_e3
          · have : (c11 : K) * x * a0 * a1 ^ 2 = (c11 : K) * (x * a0 * a1 ^ 2) := by ring
            rw [this]; refine val_intCast_mul_lt v c11 ?_
            rw [v.map_mul, v.map_mul, v.map_pow, ha0, ha1]
            have : v x * e * e ^ 2 = v x * e ^ 3 := by cmul
            rw [this]; exact hx_e3
        have hsolve : b0 ^ 2 * ((c04 : K) * a0 ^ 4 + (c03 : K) * a0 ^ 3 * a1 + (c02 : K) * a0 ^ 2 * a1 ^ 2) =
            96 * a0 * (b0 * ((a0 - x) * (a0 - a1))) ^ 3 * h -
            tripleTheta g_num x a0 a1 b0 b1 b2 α0 α1 -
            b0 ^ 2 * ((c22 : K) * x ^ 2 * a0 ^ 2 + (c21 : K) * x ^ 2 * a0 * a1 +
              (c20 : K) * x ^ 2 * a1 ^ 2 + (c13 : K) * x * a0 ^ 3 +
              (c12 : K) * x * a0 ^ 2 * a1 + (c11 : K) * x * a0 * a1 ^ 2) := by
          linear_combination -hid
        have hlt_b0 : v (b0 ^ 2 * ((c04 : K) * a0 ^ 4 + (c03 : K) * a0 ^ 3 * a1 + (c02 : K) * a0 ^ 2 * a1 ^ 2)) < e ^ 4 := by
          rw [hsolve]
          refine v.map_sub_lt (v.map_sub_lt hlhs hTh) ?_
          rw [v.map_mul, val_eq_one_of_pow v hb0 2, one_mul]; exact hxterms
        rw [v.map_mul, val_eq_one_of_pow v hb0 2, one_mul] at hlt_b0
        exact hlt_b0
      have hCy := hfaceC y z b0_y b1_y b2_y α0_y α1_y h_y hyz rfl hb0_y hb1_y hb2_y hα0_y hα1_y hhy hid_y
      have hCz := hfaceC z y b0_z b1_z b2_z α0_z α1_z h_z rfl hyz hb0_z hb1_z hb2_z hα0_z hα1_z hhz hid_z
      have hP : v ((c04 : K) * s ^ 2 + (c03 : K) * s + (c02 : K)) < 1 := by
        have hrew : (c04 : K) * y ^ 4 + (c03 : K) * y ^ 3 * z + (c02 : K) * y ^ 2 * z ^ 2 =
            y ^ 2 * z ^ 2 * ((c04 : K) * s ^ 2 + (c03 : K) * s + (c02 : K)) := by
          dsimp only [s]; field_simp [hz0]
        rw [hrew, v.map_mul, v.map_mul, v.map_pow, v.map_pow, hyz] at hCy
        have : e ^ 2 * e ^ 2 = e ^ 4 := by cmul
        rw [this] at hCy
        by_contra hge; push Not at hge
        exact not_lt_of_ge (by simpa only [mul_one] using mul_le_mul_left' hge (e ^ 4)) hCy
      have hQ : v ((c02 : K) * s ^ 2 + (c03 : K) * s + (c04 : K)) < 1 := by
        have hrew : (c04 : K) * z ^ 4 + (c03 : K) * z ^ 3 * y + (c02 : K) * z ^ 2 * y ^ 2 =
            z ^ 4 * ((c02 : K) * s ^ 2 + (c03 : K) * s + (c04 : K)) := by
          dsimp only [s]; field_simp [hz0]; ring
        rw [hrew, v.map_mul, v.map_pow] at hCz
        by_contra hge; push Not at hge
        exact not_lt_of_ge (by simpa only [mul_one] using mul_le_mul_left' hge (e ^ 4)) hCz
      exact (val_reciprocal_quad_not_both_lt_one v c04 c03 c02 hs_eq1.le hresC_unit ⟨hP, hQ⟩).elim
    · exact heq
    · -- Face B (`e < v x`): both `q_B(s)` and `q_B^∨(s)` lie in `𝔪_v`, contradicting `hresB_unit`!
      have hGpos : 0 < v x ^ 2 * e ^ 2 := mul_pos (pow_pos hpx 2) (pow_pos he_pos 2)
      have hfaceB :
          ∀ (a0 a1 b0 b1 b2 α0 α1 h : K),
            v a0 = e → v a1 = e → v b0 = 1 → v b1 ≤ 1 → v b2 ≤ 1 → v α0 ≤ 1 → v α1 ≤ 1 → v h ≤ 1 →
            96 * a0 * (b0 * ((a0 - x) * (a0 - a1))) ^ 3 * h =
              b0 ^ 2 * ((c22 : K) * x ^ 2 * a0 ^ 2 + (c21 : K) * x ^ 2 * a0 * a1 + (c20 : K) * x ^ 2 * a1 ^ 2 +
                (c13 : K) * x * a0 ^ 3 + (c12 : K) * x * a0 ^ 2 * a1 + (c11 : K) * x * a0 * a1 ^ 2 +
                (c04 : K) * a0 ^ 4 + (c03 : K) * a0 ^ 3 * a1 + (c02 : K) * a0 ^ 2 * a1 ^ 2) +
              tripleTheta g_num x a0 a1 b0 b1 b2 α0 α1 →
            v ((c22 : K) * x ^ 2 * a0 ^ 2 + (c21 : K) * x ^ 2 * a0 * a1 + (c20 : K) * x ^ 2 * a1 ^ 2) <
              v x ^ 2 * e ^ 2 := by
        intro a0 a1 b0 b1 b2 α0 α1 h ha0 ha1 hb0 hb1 hb2 hα0 hα1 hh hid
        have hda0x : v (a0 - x) = v x := v.map_sub_eq_of_lt_right (ha0.symm ▸ hgt)
        have hda01 : v (a0 - a1) ≤ e := (v.map_sub a0 a1).trans (max_le ha0.le ha1.le)
        have hc_le : v ((a0 - x) * (a0 - a1)) ≤ v x * e := by
          rw [v.map_mul, hda0x]; exact mul_le_mul_left' hda01 _
        have hu_le : v (a0 ^ 2 - x * a1) ≤ v x * e := by
          refine v.map_sub_le ?_ (by rw [v.map_mul, ha1])
          rw [v.map_pow, ha0, sq]; exact mul_le_mul_right' hgt.le e
        have hlhs : v (96 * a0 * (b0 * ((a0 - x) * (a0 - a1))) ^ 3 * h) < v x ^ 2 * e ^ 2 := by
          rw [v.map_mul, v.map_mul, v.map_mul, h96, one_mul, ha0, v.map_pow, v.map_mul, hb0, one_mul]
          calc e * v ((a0 - x) * (a0 - a1)) ^ 3 * v h
              ≤ e * (v x * e) ^ 3 * 1 := mul_le_mul' (mul_le_mul_left' (val_pow_le_of_le hc_le 3) e) hh
            _ = (v x * e ^ 2) * (v x ^ 2 * e ^ 2) := by cmul
            _ < 1 * (v x ^ 2 * e ^ 2) := by
                have hlt1 : v x * e ^ 2 < 1 := by
                  calc v x * e ^ 2 ≤ 1 * e ^ 2 := mul_le_mul_right' hvx.le _
                    _ = e ^ 2 := one_mul _
                    _ < 1 := by
                        simpa only [pow_zero] using val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 0 < 2)
                exact mul_lt_mul_of_pos_right hlt1 hGpos
            _ = v x ^ 2 * e ^ 2 := one_mul _
        have hTh : v (tripleTheta g_num x a0 a1 b0 b1 b2 α0 α1) < v x ^ 2 * e ^ 2 := by
          refine val_tripleTheta_le v g_num hb0.le hb1 hb2 hα0 hα1 ?_ ?_ ?_
          · calc v a0 ^ 2 * v ((a0 - x) * (a0 - a1)) ^ 2
                ≤ e ^ 2 * (v x * e) ^ 2 := mul_le_mul' (by rw [ha0]) (val_pow_le_of_le hc_le 2)
              _ = e ^ 2 * (v x ^ 2 * e ^ 2) := by cmul
              _ < v x ^ 2 * e ^ 2 := by
                  have he2_lt : e ^ 2 < 1 := by
                    simpa only [pow_zero] using val_pow_lt_of_lt_one he_pos he_lt1 (by omega : 0 < 2)
                  exact mul_lt_of_lt_one_left he2_lt hGpos
          · calc v a0 * v ((a0 - x) * (a0 - a1)) ^ 2
                ≤ e * (v x * e) ^ 2 := mul_le_mul' ha0.le (val_pow_le_of_le hc_le 2)
              _ = e * (v x ^ 2 * e ^ 2) := by cmul
              _ < v x ^ 2 * e ^ 2 := mul_lt_of_lt_one_left he_lt1 hGpos
          · calc v a0 * v ((a0 - x) * (a0 - a1)) * v (a0 ^ 2 - x * a1)
                ≤ e * (v x * e) * (v x * e) := mul_le_mul' (mul_le_mul' ha0.le hc_le) hu_le
              _ = e * (v x ^ 2 * e ^ 2) := by cmul
              _ < v x ^ 2 * e ^ 2 := mul_lt_of_lt_one_left he_lt1 hGpos
        have hlowterms : v ((c13 : K) * x * a0 ^ 3 + (c12 : K) * x * a0 ^ 2 * a1 +
            (c11 : K) * x * a0 * a1 ^ 2 + (c04 : K) * a0 ^ 4 +
            (c03 : K) * a0 ^ 3 * a1 + (c02 : K) * a0 ^ 2 * a1 ^ 2) < v x ^ 2 * e ^ 2 := by
          have hxe3 : v x * e ^ 3 < v x ^ 2 * e ^ 2 := by
            have h1 : v x * e ^ 3 = (v x * e ^ 2) * e := by cmul
            have h2' : v x ^ 2 * e ^ 2 = (v x * e ^ 2) * v x := by cmul
            rw [h1, h2']; exact mul_lt_mul_of_pos_left hgt (mul_pos hpx (pow_pos he_pos 2))
          have he4 : e ^ 4 < v x ^ 2 * e ^ 2 := by
            calc e ^ 4 = e * e ^ 3 := by cmul
              _ ≤ v x * e ^ 3 := mul_le_mul_right' hgt.le _
              _ < v x ^ 2 * e ^ 2 := hxe3
          refine v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) ?_) ?_) ?_
          · rw [mul_assoc]; refine val_intCast_mul_lt v c13 ?_
            rw [v.map_mul, v.map_pow, ha0]; exact hxe3
          · have : (c12 : K) * x * a0 ^ 2 * a1 = (c12 : K) * (x * a0 ^ 2 * a1) := by ring
            rw [this]; refine val_intCast_mul_lt v c12 ?_
            rw [v.map_mul, v.map_mul, v.map_pow, ha0, ha1]
            have : v x * e ^ 2 * e = v x * e ^ 3 := by cmul
            rw [this]; exact hxe3
          · have : (c11 : K) * x * a0 * a1 ^ 2 = (c11 : K) * (x * a0 * a1 ^ 2) := by ring
            rw [this]; refine val_intCast_mul_lt v c11 ?_
            rw [v.map_mul, v.map_mul, v.map_pow, ha0, ha1]
            have : v x * e * e ^ 2 = v x * e ^ 3 := by cmul
            rw [this]; exact hxe3
          · refine val_intCast_mul_lt v c04 ?_
            rw [v.map_pow, ha0]; exact he4
          · rw [mul_assoc]; refine val_intCast_mul_lt v c03 ?_
            rw [v.map_mul, v.map_pow, ha0, ha1]
            have : e ^ 3 * e = e ^ 4 := by cmul
            rw [this]; exact he4
          · rw [mul_assoc]; refine val_intCast_mul_lt v c02 ?_
            rw [v.map_mul, v.map_pow, v.map_pow, ha0, ha1]
            have : e ^ 2 * e ^ 2 = e ^ 4 := by cmul
            rw [this]; exact he4
        have hsolve : b0 ^ 2 * ((c22 : K) * x ^ 2 * a0 ^ 2 + (c21 : K) * x ^ 2 * a0 * a1 +
            (c20 : K) * x ^ 2 * a1 ^ 2) =
            96 * a0 * (b0 * ((a0 - x) * (a0 - a1))) ^ 3 * h -
            tripleTheta g_num x a0 a1 b0 b1 b2 α0 α1 -
            b0 ^ 2 * ((c13 : K) * x * a0 ^ 3 + (c12 : K) * x * a0 ^ 2 * a1 +
              (c11 : K) * x * a0 * a1 ^ 2 + (c04 : K) * a0 ^ 4 +
              (c03 : K) * a0 ^ 3 * a1 + (c02 : K) * a0 ^ 2 * a1 ^ 2) := by
          linear_combination -hid
        have hlt_b0 : v (b0 ^ 2 * ((c22 : K) * x ^ 2 * a0 ^ 2 + (c21 : K) * x ^ 2 * a0 * a1 +
            (c20 : K) * x ^ 2 * a1 ^ 2)) < v x ^ 2 * e ^ 2 := by
          rw [hsolve]
          refine v.map_sub_lt (v.map_sub_lt hlhs hTh) ?_
          rw [v.map_mul, val_eq_one_of_pow v hb0 2, one_mul]; exact hlowterms
        rw [v.map_mul, val_eq_one_of_pow v hb0 2, one_mul] at hlt_b0
        exact hlt_b0
      have hBy := hfaceB y z b0_y b1_y b2_y α0_y α1_y h_y hyz rfl hb0_y hb1_y hb2_y hα0_y hα1_y hhy hid_y
      have hBz := hfaceB z y b0_z b1_z b2_z α0_z α1_z h_z rfl hyz hb0_z hb1_z hb2_z hα0_z hα1_z hhz hid_z
      have hP : v ((c22 : K) * s ^ 2 + (c21 : K) * s + (c20 : K)) < 1 := by
        have hrew : (c22 : K) * x ^ 2 * y ^ 2 + (c21 : K) * x ^ 2 * y * z + (c20 : K) * x ^ 2 * z ^ 2 =
            x ^ 2 * z ^ 2 * ((c22 : K) * s ^ 2 + (c21 : K) * s + (c20 : K)) := by
          dsimp only [s]; field_simp [hz0]
        rw [hrew, v.map_mul, v.map_mul, v.map_pow, v.map_pow] at hBy
        by_contra hge; push Not at hge
        exact not_lt_of_ge (by simpa only [mul_one] using mul_le_mul_left' hge (v x ^ 2 * e ^ 2)) hBy
      have hQ : v ((c20 : K) * s ^ 2 + (c21 : K) * s + (c22 : K)) < 1 := by
        have hrew : (c22 : K) * x ^ 2 * z ^ 2 + (c21 : K) * x ^ 2 * z * y + (c20 : K) * x ^ 2 * y ^ 2 =
            x ^ 2 * z ^ 2 * ((c20 : K) * s ^ 2 + (c21 : K) * s + (c22 : K)) := by
          dsimp only [s]; field_simp [hz0]; ring
        rw [hrew, v.map_mul, v.map_mul, v.map_pow, v.map_pow] at hBz
        by_contra hge; push Not at hge
        exact not_lt_of_ge (by simpa only [mul_one] using mul_le_mul_left' hge (v x ^ 2 * e ^ 2)) hBz
      exact (val_reciprocal_quad_not_both_lt_one v c22 c21 c20 hs_eq1.le hresB_unit ⟨hP, hQ⟩).elim
  exact ⟨hxy_eq, hyz⟩

/-- **Lemma 3.3(b) Triple-Pole Valuation Depth Theorem (`γ = -1`):**
    At a triple pole cluster `{x, y, z}` with `γ = -1` (the `z = 25` pole of Paper 4), unit primes
    `{2, 3, 5, 11, 17, 41}` in `𝒪_vˣ`, unit regular factors `b0_y, b0_z`, and integral Taylor data
    at `y` and `z`: if `h♯(y)` and `h♯(z)` are BOTH integral (`v h_y ≤ 1` and `v h_z ≤ 1`),
    then **`v x = v y ∧ v y = v z`**! -/
theorem lemma_3_3_b_triple_pole_depth_m1 (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) (h5 : v (5 : K) = 1)
    (h11 : v (11 : K) = 1) (h17 : v (17 : K) = 1) (h41 : v (41 : K) = 1)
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
  intro cy sy P2y P3y P4y h_y cz sz P2z P3z P4z h_z hhy hhz
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have hb0_yne : b0_y ≠ 0 := ne_zero_of_val_eq_one v hb0_y
  have hb0_zne : b0_z ≠ 0 := ne_zero_of_val_eq_one v hb0_z
  have hP2y : P2y ≠ 0 := mul_ne_zero hb0_yne (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hyz))
  have hP2z : P2z ≠ 0 := mul_ne_zero hb0_zne (mul_ne_zero (sub_ne_zero.mpr hzx) (sub_ne_zero.mpr hyz.symm))
  have hid_y : 96 * y * (b0_y * ((y - x) * (y - z))) ^ 3 * h_y =
      b0_y ^ 2 * ((-96 : ℤ) * x ^ 2 * y ^ 2 + (24 : ℤ) * x ^ 2 * y * z + (-8 : ℤ) * x ^ 2 * z ^ 2 +
        (288 : ℤ) * x * y ^ 3 + (-152 : ℤ) * x * y ^ 2 * z + (24 : ℤ) * x * y * z ^ 2 +
        (-272 : ℤ) * y ^ 4 + (288 : ℤ) * y ^ 3 * z + (-96 : ℤ) * y ^ 2 * z ^ 2) +
      tripleTheta (-2) x y z b0_y b1_y b2_y α0_y α1_y := by
    have ht := lemma_3_3_b_eq_triple h2ne h3ne hy0 hP2y P3y P4y (-1 / y + α0_y)
      (2 / y ^ 2 - 2 * α0_y / y + (α0_y ^ 2 + α1_y))
    have hd := triple_pole_decomp_m1 x y z b0_y b1_y b2_y α0_y α1_y
    change 96 * y * P2y ^ 3 * h_y = _ at ht
    rw [show b0_y * ((y - x) * (y - z)) = P2y from rfl, ht]
    have hlink :
        12 * P4y * P2y - 20 * P3y ^ 2 + 48 * (y * (-1 / y + α0_y)) * P3y * P2y -
          48 * y ^ 2 * (2 / y ^ 2 - 2 * α0_y / y + (α0_y ^ 2 + α1_y)) * P2y ^ 2 =
        12 * P4y * P2y - 20 * P3y ^ 2 + 24 * (-2 + 2 * y * α0_y) * P3y * P2y -
          12 * (4 + (-2 + 2 * y * α0_y) ^ 2 + 4 * y ^ 2 * α1_y) * P2y ^ 2 := by
      field_simp [hy0]; ring
    rw [hlink, hd]
    unfold Q_triple_m1
    push_cast
    ring
  have hid_z : 96 * z * (b0_z * ((z - x) * (z - y))) ^ 3 * h_z =
      b0_z ^ 2 * ((-96 : ℤ) * x ^ 2 * z ^ 2 + (24 : ℤ) * x ^ 2 * z * y + (-8 : ℤ) * x ^ 2 * y ^ 2 +
        (288 : ℤ) * x * z ^ 3 + (-152 : ℤ) * x * z ^ 2 * y + (24 : ℤ) * x * z * y ^ 2 +
        (-272 : ℤ) * z ^ 4 + (288 : ℤ) * z ^ 3 * y + (-96 : ℤ) * z ^ 2 * y ^ 2) +
      tripleTheta (-2) x z y b0_z b1_z b2_z α0_z α1_z := by
    have ht := lemma_3_3_b_eq_triple h2ne h3ne hz0 hP2z P3z P4z (-1 / z + α0_z)
      (2 / z ^ 2 - 2 * α0_z / z + (α0_z ^ 2 + α1_z))
    have hd := triple_pole_decomp_m1 x z y b0_z b1_z b2_z α0_z α1_z
    change 96 * z * P2z ^ 3 * h_z = _ at ht
    rw [show b0_z * ((z - x) * (z - y)) = P2z from rfl, ht]
    have hlink :
        12 * P4z * P2z - 20 * P3z ^ 2 + 48 * (z * (-1 / z + α0_z)) * P3z * P2z -
          48 * z ^ 2 * (2 / z ^ 2 - 2 * α0_z / z + (α0_z ^ 2 + α1_z)) * P2z ^ 2 =
        12 * P4z * P2z - 20 * P3z ^ 2 + 24 * (-2 + 2 * z * α0_z) * P3z * P2z -
          12 * (4 + (-2 + 2 * z * α0_z) ^ 2 + 4 * z ^ 2 * α1_z) * P2z ^ 2 := by
      field_simp [hz0]; ring
    rw [hlink, hd]
    unfold Q_triple_m1
    push_cast
    ring
  -- Certify valuation units for `-272 = -2^4 * 17`, `-8 = -2^3`, `resC = 2^16 * 5 * 11^2 * 41`, `resB = 2^17 * 5 * 11^2`
  have hc04 : v ((-272 : ℤ) : K) = 1 := by
    have : ((-272 : ℤ) : K) = -((2 : K) ^ 4 * 17) := by norm_num
    rw [this, v.map_neg]
    exact val_mul_unit v (val_eq_one_of_pow v h2 4) h17
  have hc20 : v ((-8 : ℤ) : K) = 1 := by
    have : ((-8 : ℤ) : K) = -((2 : K) ^ 3) := by norm_num
    rw [this, v.map_neg]
    exact val_eq_one_of_pow v h2 3
  have hresC : v ((sylvesterQuadRes (-272 : ℤ) 288 (-96) (-96) 288 (-272) : ℤ) : K) = 1 := by
    rw [appendixA_res_C_m1.1]
    have : ((1625620480 : ℤ) : K) = (2 : K) ^ 16 * 5 * 11 ^ 2 * 41 := by norm_num
    rw [this]
    exact val_mul_unit v (val_mul_unit v (val_mul_unit v (val_eq_one_of_pow v h2 16) h5)
      (val_eq_one_of_pow v h11 2)) h41
  have hresB : v ((sylvesterQuadRes (-96 : ℤ) 24 (-8) (-8) 24 (-96) : ℤ) : K) = 1 := by
    rw [appendixA_res_B_m1.1]
    have : ((79298560 : ℤ) : K) = (2 : K) ^ 17 * 5 * 11 ^ 2 := by norm_num
    rw [this]
    exact val_mul_unit v (val_mul_unit v (val_eq_one_of_pow v h2 17) h5)
      (val_eq_one_of_pow v h11 2)
  exact triple_pole_depth_general v h2 h3 (-2) (-96) 24 (-8) 288 (-152) 24 (-272) 288 (-96)
    hc04 hc20 hresC hresB hx0 hy0 hz0 hvx hvy hvz
    hb0_y hb1_y hb2_y hα0_y hα1_y hb0_z hb1_z hb2_z hα0_z hα1_z hhy hhz hid_y hid_z

/-- **Lemma 3.3(b) Triple-Pole Valuation Depth Theorem (`γ = -1/2`):**
    At a triple pole cluster `{x, y, z}` with `γ = -1/2` (the `z = 0` or `z = ∞` pole of Paper 4),
    unit primes `{2, 3, 5, 41}` in `𝒪_vˣ`, unit regular factors `b0_y, b0_z`, and integral Taylor
    data at `y` and `z`: if `h♯(y)` and `h♯(z)` are BOTH integral (`v h_y ≤ 1` and `v h_z ≤ 1`),
    then **`v x = v y ∧ v y = v z`**! -/
theorem lemma_3_3_b_triple_pole_depth_mh (v : Valuation K Γ₀)
    (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) (h5 : v (5 : K) = 1) (h41 : v (41 : K) = 1)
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
  intro cy sy P2y P3y P4y h_y cz sz P2z P3z P4z h_z hhy hhz
  have h2ne : (2 : K) ≠ 0 := ne_zero_of_val_eq_one v h2
  have h3ne : (3 : K) ≠ 0 := ne_zero_of_val_eq_one v h3
  have hb0_yne : b0_y ≠ 0 := ne_zero_of_val_eq_one v hb0_y
  have hb0_zne : b0_z ≠ 0 := ne_zero_of_val_eq_one v hb0_z
  have hP2y : P2y ≠ 0 := mul_ne_zero hb0_yne (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hyz))
  have hP2z : P2z ≠ 0 := mul_ne_zero hb0_zne (mul_ne_zero (sub_ne_zero.mpr hzx) (sub_ne_zero.mpr hyz.symm))
  have hid_y : 96 * y * (b0_y * ((y - x) * (y - z))) ^ 3 * h_y =
      b0_y ^ 2 * ((-36 : ℤ) * x ^ 2 * y ^ 2 + (-48 : ℤ) * x ^ 2 * y * z + (4 : ℤ) * x ^ 2 * z ^ 2 +
        (120 : ℤ) * x * y ^ 3 + (88 : ℤ) * x * y ^ 2 * z + (-48 : ℤ) * x * y * z ^ 2 +
        (-164 : ℤ) * y ^ 4 + (120 : ℤ) * y ^ 3 * z + (-36 : ℤ) * y ^ 2 * z ^ 2) +
      tripleTheta (-1) x y z b0_y b1_y b2_y α0_y α1_y := by
    have ht := lemma_3_3_b_eq_triple h2ne h3ne hy0 hP2y P3y P4y (-(1 / 2) / y + α0_y)
      ((3 / 4) / y ^ 2 - α0_y / y + (α0_y ^ 2 + α1_y))
    have hd := triple_pole_decomp_mh x y z b0_y b1_y b2_y α0_y α1_y
    change 96 * y * P2y ^ 3 * h_y = _ at ht
    rw [show b0_y * ((y - x) * (y - z)) = P2y from rfl, ht]
    have h4ne : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2ne h2ne
    have hlink :
        12 * P4y * P2y - 20 * P3y ^ 2 + 48 * (y * (-(1 / 2) / y + α0_y)) * P3y * P2y -
          48 * y ^ 2 * ((3 / 4) / y ^ 2 - α0_y / y + (α0_y ^ 2 + α1_y)) * P2y ^ 2 =
        12 * P4y * P2y - 20 * P3y ^ 2 + 24 * (-1 + 2 * y * α0_y) * P3y * P2y -
          12 * (2 + (-1 + 2 * y * α0_y) ^ 2 + 4 * y ^ 2 * α1_y) * P2y ^ 2 := by
      field_simp [h2ne, h4ne, hy0]; ring
    rw [hlink, hd]
    unfold Q_triple_mh
    push_cast
    ring
  have hid_z : 96 * z * (b0_z * ((z - x) * (z - y))) ^ 3 * h_z =
      b0_z ^ 2 * ((-36 : ℤ) * x ^ 2 * z ^ 2 + (-48 : ℤ) * x ^ 2 * z * y + (4 : ℤ) * x ^ 2 * y ^ 2 +
        (120 : ℤ) * x * z ^ 3 + (88 : ℤ) * x * z ^ 2 * y + (-48 : ℤ) * x * z * y ^ 2 +
        (-164 : ℤ) * z ^ 4 + (120 : ℤ) * z ^ 3 * y + (-36 : ℤ) * z ^ 2 * y ^ 2) +
      tripleTheta (-1) x z y b0_z b1_z b2_z α0_z α1_z := by
    have ht := lemma_3_3_b_eq_triple h2ne h3ne hz0 hP2z P3z P4z (-(1 / 2) / z + α0_z)
      ((3 / 4) / z ^ 2 - α0_z / z + (α0_z ^ 2 + α1_z))
    have hd := triple_pole_decomp_mh x z y b0_z b1_z b2_z α0_z α1_z
    change 96 * z * P2z ^ 3 * h_z = _ at ht
    rw [show b0_z * ((z - x) * (z - y)) = P2z from rfl, ht]
    have h4ne : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2ne h2ne
    have hlink :
        12 * P4z * P2z - 20 * P3z ^ 2 + 48 * (z * (-(1 / 2) / z + α0_z)) * P3z * P2z -
          48 * z ^ 2 * ((3 / 4) / z ^ 2 - α0_z / z + (α0_z ^ 2 + α1_z)) * P2z ^ 2 =
        12 * P4z * P2z - 20 * P3z ^ 2 + 24 * (-1 + 2 * z * α0_z) * P3z * P2z -
          12 * (2 + (-1 + 2 * z * α0_z) ^ 2 + 4 * z ^ 2 * α1_z) * P2z ^ 2 := by
      field_simp [h2ne, h4ne, hz0]; ring
    rw [hlink, hd]
    unfold Q_triple_mh
    push_cast
    ring
  -- Certify valuation units for `-164 = -2^2 * 41`, `4 = 2^2`, `resC = 2^24 * 5^2`, `resB = -2^14 * 5^3`
  have hc04 : v ((-164 : ℤ) : K) = 1 := by
    have : ((-164 : ℤ) : K) = -((2 : K) ^ 2 * 41) := by norm_num
    rw [this, v.map_neg]
    exact val_mul_unit v (val_eq_one_of_pow v h2 2) h41
  have hc20 : v ((4 : ℤ) : K) = 1 := by
    have : ((4 : ℤ) : K) = (2 : K) ^ 2 := by norm_num
    rw [this]
    exact val_eq_one_of_pow v h2 2
  have hresC : v ((sylvesterQuadRes (-164 : ℤ) 120 (-36) (-36) 120 (-164) : ℤ) : K) = 1 := by
    rw [appendixA_res_C_mh.1]
    have : ((419430400 : ℤ) : K) = (2 : K) ^ 24 * 5 ^ 2 := by norm_num
    rw [this]
    exact val_mul_unit v (val_eq_one_of_pow v h2 24) (val_eq_one_of_pow v h5 2)
  have hresB : v ((sylvesterQuadRes (-36 : ℤ) (-48) 4 4 (-48) (-36) : ℤ) : K) = 1 := by
    rw [appendixA_res_B_mh.1]
    have : ((-2048000 : ℤ) : K) = -((2 : K) ^ 14 * 5 ^ 3) := by norm_num
    rw [this, v.map_neg]
    exact val_mul_unit v (val_eq_one_of_pow v h2 14) (val_eq_one_of_pow v h5 3)
  exact triple_pole_depth_general v h2 h3 (-1) (-36) (-48) 4 120 88 (-48) (-164) 120 (-36)
    hc04 hc20 hresC hresB hx0 hy0 hz0 hvx hvy hvz
    hb0_y hb1_y hb2_y hα0_y hα1_y hb0_z hb1_z hb2_z hα0_z hα1_z hhy hhz hid_y hid_z

end TriplePoleDepth

end LocalClusterLemmas

#print axioms LocalClusterLemmas.sylvesterQuadRes_eq
#print axioms LocalClusterLemmas.sylvesterQuadRes_reciprocal
#print axioms LocalClusterLemmas.reciprocal_quad_bezout
#print axioms LocalClusterLemmas.reciprocal_quad_bezout_poly
#print axioms LocalClusterLemmas.val_reciprocal_quad_not_both_lt_one
#print axioms LocalClusterLemmas.hSharp_cleared
#print axioms LocalClusterLemmas.lemma_3_2_L1_integral
#print axioms LocalClusterLemmas.lemma_3_2_L1_congruence
#print axioms LocalClusterLemmas.lemma_3_2_L2_h1_expansion
#print axioms LocalClusterLemmas.lemma_3_2_L2_h2_local_expansion
#print axioms LocalClusterLemmas.lemma_3_2_L2_h2_taylor_shift
#print axioms LocalClusterLemmas.lemma_3_2_L2_congruences_and_separation
#print axioms LocalClusterLemmas.lemma_3_2_L3_exact_expansion
#print axioms LocalClusterLemmas.lemma_3_2_L3_gamma_zero_residue
#print axioms LocalClusterLemmas.lemma_3_2_L3_gamma_zero_basepoint
#print axioms LocalClusterLemmas.qDoublePole_neg_one
#print axioms LocalClusterLemmas.qDoublePole_neg_half
#print axioms LocalClusterLemmas.lemma_3_2_L4_exact_identity
#print axioms LocalClusterLemmas.l4_resultant_neg_one
#print axioms LocalClusterLemmas.l4_resultant_neg_half
#print axioms LocalClusterLemmas.lemma_3_2_L4_not_both_integral_neg_one
#print axioms LocalClusterLemmas.lemma_3_2_L4_not_both_integral_neg_half
#print axioms LocalClusterLemmas.quartic_vieta_poly
#print axioms LocalClusterLemmas.lemma_3_3_theta_identity
#print axioms LocalClusterLemmas.lemma_3_3_a_cross_match_neg_half
#print axioms LocalClusterLemmas.lemma_3_3_a_cross_match_neg_one
#print axioms LocalClusterLemmas.lemma_3_3_a_double_pole_equal_depth
#print axioms LocalClusterLemmas.lemma_3_3_b_eq_triple
#print axioms LocalClusterLemmas.triple_pole_decomp_m1
#print axioms LocalClusterLemmas.triple_pole_decomp_mh
#print axioms LocalClusterLemmas.triple_pole_coeffs_and_spots
#print axioms LocalClusterLemmas.appendixA_boundary_polynomials
#print axioms LocalClusterLemmas.appendixA_res_C_m1
#print axioms LocalClusterLemmas.appendixA_res_B_m1
#print axioms LocalClusterLemmas.appendixA_res_C_mh
#print axioms LocalClusterLemmas.appendixA_res_B_mh
#print axioms LocalClusterLemmas.sqrt41_norm_and_unit_mod_p
#print axioms LocalClusterLemmas.all_seven_paper4_constants_units_mod_p
#print axioms LocalClusterLemmas.lemma_3_3_b_triple_pole_depth_m1
#print axioms LocalClusterLemmas.lemma_3_3_b_triple_pole_depth_mh
