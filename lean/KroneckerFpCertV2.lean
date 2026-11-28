import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# `KroneckerFpCertV2`: Kronecker-Substitution Kernel-Verified Polynomial Certificates over `𝔽_p`

Pure-kernel (`decide +kernel` / `rfl`, zero `native_decide`, zero warnings) polynomial
arithmetic, exact binary powering, factorization chains, formal derivatives, Horner evaluation,
Bézout coprimality / separability / squarefreeness, Brent–Kung Frobenius modular composition,
and **general composite-degree Rabin irreducibility certification** over `(ZMod p)[X]`.

Key upgrades in v2 over v1:
1. All cosmetic linter warnings eliminated (clean `lean -j 1` build with zero warnings).
2. Arbitrary positive composite-degree Rabin irreducibility theorem `rabin_irreducible_general`
   and kernel verifier `checkGeneralRabinCert` / `irreducible_of_generalRabinCert` for any
   `d = ∏ q_i^{e_i} ≥ 1` (with prime-power `rabin_irreducible_prime_pow` as a corollary).
3. Core library integration of `derivList` / `toPoly_derivList`, `toPoly_map_mod`,
   `evalListMod` / `eval_toPoly_eq_evalListMod`, `checkBezoutOne` / `checkBezoutOne_sound`,
   `separable_of_checkBezoutOne`, and `checkExactPow` / `checkExactPow_sound`.
4. Concrete end-to-end `decide +kernel` composite-degree irreducibility certificates with
   explicit algebraic bridges (`X^6 + X + 4` and `X^12 + X + 2` over `ZMod 1000003`).
-/

open Polynomial

namespace KroneckerFpCertV2

/-! ## Part 1: Base-`B` Packing, Unpacking, and Polynomial Semantics -/

/-- Pack a little-endian list of natural-number coefficients into a single `ℕ` in base `B`. -/
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => a + B * pack B rest

/-- Unpack `n` base-`B` digits (little-endian) from a natural number `x`. -/
def unpack (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => (x % B) :: unpack B k (x / B)

/-- Convert a little-endian `List ℕ` to a polynomial in `ℕ[X]`. -/
noncomputable def listToNatPoly : List ℕ → Polynomial ℕ
  | [] => 0
  | a :: rest => Polynomial.C a + Polynomial.X * listToNatPoly rest

/-- Convert a little-endian `List ℕ` to a polynomial in `(ZMod p)[X]`. -/
noncomputable def toPoly (p : ℕ) (l : List ℕ) : Polynomial (ZMod p) :=
  (listToNatPoly l).map (Nat.castRingHom (ZMod p))

/-- Decode `n` base-`B` digits of `x` as a polynomial in `ℕ[X]`. -/
noncomputable def decodeNatPoly (B n x : ℕ) : Polynomial ℕ :=
  listToNatPoly (unpack B n x)

/-- Decode `n` base-`B` digits of `x` as a polynomial in `(ZMod p)[X]`. -/
noncomputable def decodePoly (p B n x : ℕ) : Polynomial (ZMod p) :=
  toPoly p (unpack B n x)

lemma toPoly_nil (p : ℕ) : toPoly p [] = 0 := by
  simp [toPoly, listToNatPoly]

lemma toPoly_cons (p a : ℕ) (rest : List ℕ) :
    toPoly p (a :: rest) = Polynomial.C (a : ZMod p) + Polynomial.X * toPoly p rest := by
  simp [toPoly, listToNatPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]

lemma pack_eq_eval (B : ℕ) (l : List ℕ) : pack B l = (listToNatPoly l).eval B := by
  induction l with
  | nil => simp [pack, listToNatPoly]
  | cons a rest ih =>
    simp [pack, listToNatPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, ih]

lemma coeff_listToNatPoly (l : List ℕ) :
    ∀ k : ℕ, (listToNatPoly l).coeff k = l.getD k 0 := by
  induction l with
  | nil => intro k; simp [listToNatPoly]
  | cons a rest ih =>
    intro k
    cases k with
    | zero => simp [listToNatPoly]
    | succ k =>
      simp [listToNatPoly, Polynomial.coeff_X_mul, ih]

lemma coeff_listToNatPoly_eq_zero_of_ge (l : List ℕ) :
    ∀ k ≥ l.length, (listToNatPoly l).coeff k = 0 := by
  intro k hk
  rw [coeff_listToNatPoly, List.getD_eq_default l 0 hk]

lemma coeff_listToNatPoly_lt {l : List ℕ} {bound : ℕ} (hpos : 0 < bound)
    (hl : ∀ c ∈ l, c < bound) (k : ℕ) :
    (listToNatPoly l).coeff k < bound := by
  rw [coeff_listToNatPoly]
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem l 0 hk]
    exact hl _ (List.getElem_mem hk)
  · rw [List.getD_eq_default l 0 (Nat.le_of_not_lt hk)]
    exact hpos

lemma eval_eq_coeff_zero_add_mul_divX {B : ℕ} (f : Polynomial ℕ) :
    f.eval B = f.coeff 0 + B * f.divX.eval B := by
  have h := Polynomial.X_mul_divX_add f
  have he := congr_arg (Polynomial.eval B) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at he
  omega

lemma eval_div_pow_mod_eq_coeff {B : ℕ} (hB : 0 < B) :
    ∀ (k : ℕ) (f : Polynomial ℕ), (∀ i, f.coeff i < B) →
      (f.eval B / B ^ k) % B = f.coeff k := by
  intro k
  induction k with
  | zero =>
    intro f hf
    rw [pow_zero, Nat.div_one, eval_eq_coeff_zero_add_mul_divX]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
  | succ k ih =>
    intro f hf
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : f.eval B / B = f.divX.eval B := by
      rw [eval_eq_coeff_zero_add_mul_divX, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hf 0), zero_add]
    rw [hdiv]
    have hdivX : ∀ i, f.divX.coeff i < B := fun i => by
      rw [Polynomial.coeff_divX]
      exact hf (i + 1)
    rw [ih f.divX hdivX, Polynomial.coeff_divX]

/-- **Injectivity of base-`B` evaluation (`Kronecker Uniqueness`):**
    Two polynomials in `ℕ[X]` with all coefficients strictly `< B` that evaluate to the same
    natural number at `B` are identically equal. -/
theorem natPoly_eq_of_eval_eq {B : ℕ} (hB : 0 < B) {f g : Polynomial ℕ}
    (hf : ∀ i, f.coeff i < B) (hg : ∀ i, g.coeff i < B) (heq : f.eval B = g.eval B) :
    f = g := by
  ext k
  rw [← eval_div_pow_mod_eq_coeff hB k f hf, ← eval_div_pow_mod_eq_coeff hB k g hg, heq]

lemma unpack_length (B n x : ℕ) : (unpack B n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [unpack, ih]

lemma coeff_decodeNatPoly (B : ℕ) :
    ∀ (n x k : ℕ), (decodeNatPoly B n x).coeff k =
      if k < n then (x / B ^ k) % B else 0 := by
  intro n
  induction n with
  | zero =>
    intro x k
    simp [decodeNatPoly, unpack, listToNatPoly]
  | succ n ih =>
    intro x k
    cases k with
    | zero =>
      simp [decodeNatPoly, unpack, listToNatPoly]
    | succ k =>
      simp only [decodeNatPoly, unpack, listToNatPoly, Polynomial.coeff_add,
        Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
      change (decodeNatPoly B n (x / B)).coeff k = _
      rw [ih (x / B) k, Nat.div_div_eq_div_mul, ← pow_succ']
      simp

lemma coeff_decodeNatPoly_lt {B : ℕ} (hB : 0 < B) (n x k : ℕ) :
    (decodeNatPoly B n x).coeff k < B := by
  rw [coeff_decodeNatPoly]
  split_ifs
  · exact Nat.mod_lt _ hB
  · exact hB

lemma eval_decodeNatPoly_eq_mod {B : ℕ} :
    ∀ (n x : ℕ), (decodeNatPoly B n x).eval B = x % B ^ n := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [decodeNatPoly, unpack, listToNatPoly, Nat.mod_one]
  | succ n ih =>
    intro x
    simp only [decodeNatPoly, unpack, listToNatPoly, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    change x % B + B * (decodeNatPoly B n (x / B)).eval B = x % B ^ (n + 1)
    rw [ih (x / B), pow_succ', ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod x B (B ^ n)]
    exact Nat.mod_add_div (x % (B * B ^ n)) B

lemma eval_decodeNatPoly {B n x : ℕ} (hx : x < B ^ n) :
    (decodeNatPoly B n x).eval B = x := by
  rw [eval_decodeNatPoly_eq_mod, Nat.mod_eq_of_lt hx]

lemma pack_lt_pow {B : ℕ} (l : List ℕ) (hl : ∀ c ∈ l, c < B) :
    pack B l < B ^ l.length := by
  induction l with
  | nil => simp [pack]
  | cons a rest ih =>
    simp only [pack, List.length_cons, pow_succ']
    have ha : a < B := hl a (by simp)
    have hrest : pack B rest < B ^ rest.length := ih (fun c hc => hl c (by simp [hc]))
    have h1 : B * pack B rest + B ≤ B * B ^ rest.length := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left B hrest
    omega

lemma decodeNatPoly_pack_eq {B n : ℕ} (hB : 0 < B) (l : List ℕ)
    (hl : ∀ c ∈ l, c < B) (hlen : l.length ≤ n) :
    decodeNatPoly B n (pack B l) = listToNatPoly l := by
  apply natPoly_eq_of_eval_eq hB (coeff_decodeNatPoly_lt hB _ _)
    (coeff_listToNatPoly_lt hB hl)
  have hlt : pack B l < B ^ n :=
    lt_of_lt_of_le (pack_lt_pow l hl) (Nat.pow_le_pow_right hB hlen)
  rw [eval_decodeNatPoly hlt, pack_eq_eval]

/-- Bridge between packed-`Nat` semantics `decodePoly` and explicit list semantics `toPoly`. -/
theorem decodePoly_pack_eq_toPoly {p B n : ℕ} (hB : 0 < B) (l : List ℕ)
    (hl : ∀ c ∈ l, c < B) (hlen : l.length ≤ n) :
    decodePoly p B n (pack B l) = toPoly p l := by
  change (decodeNatPoly B n (pack B l)).map (Nat.castRingHom (ZMod p)) =
    (listToNatPoly l).map (Nat.castRingHom (ZMod p))
  rw [decodeNatPoly_pack_eq hB l hl hlen]

lemma mul_coeff_bound {f g : Polynomial ℕ} {df M : ℕ}
    (hf_deg : ∀ k ≥ df, f.coeff k = 0)
    (hf_bnd : ∀ k, f.coeff k ≤ M) (hg_bnd : ∀ k, g.coeff k ≤ M) (k : ℕ) :
    (f * g).coeff k ≤ df * M ^ 2 := by
  rw [Polynomial.coeff_mul]
  calc ∑ x ∈ Finset.antidiagonal k, f.coeff x.1 * g.coeff x.2
      = ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 < df), f.coeff x.1 * g.coeff x.2 := by
        symm
        apply Finset.sum_filter_of_ne
        intro x _ hne
        by_contra hge
        have h1 : f.coeff x.1 = 0 := hf_deg x.1 (Nat.le_of_not_lt hge)
        exact hne (by simp [h1])
    _ ≤ ∑ _x ∈ (Finset.antidiagonal k).filter (fun x => x.1 < df), M ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [sq]
        exact Nat.mul_le_mul (hf_bnd x.1) (hg_bnd x.2)
    _ = ((Finset.antidiagonal k).filter (fun x => x.1 < df)).card * M ^ 2 := by
        simp
    _ ≤ df * M ^ 2 := by
        apply Nat.mul_le_mul_right
        have hinj : Set.InjOn Prod.fst ((Finset.antidiagonal k).filter (fun x => x.1 < df) : Set (ℕ × ℕ)) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
          ext
          · exact hxy
          · omega
        have hsub : ((Finset.antidiagonal k).filter (fun x => x.1 < df)).image Prod.fst ⊆ Finset.range df := by
          intro a ha
          simp only [Finset.mem_image, Finset.mem_filter] at ha
          rcases ha with ⟨x, ⟨_, hx⟩, rfl⟩
          exact Finset.mem_range.mpr hx
        calc ((Finset.antidiagonal k).filter (fun x => x.1 < df)).card
            = (((Finset.antidiagonal k).filter (fun x => x.1 < df)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range df).card := Finset.card_le_card hsub
          _ = df := Finset.card_range df

lemma mul_coeff_eq_zero_of_ge {f g : Polynomial ℕ} {df dg : ℕ}
    (hf : ∀ k ≥ df, f.coeff k = 0) (hg : ∀ k ≥ dg, g.coeff k = 0)
    {k : ℕ} (hk : df + dg ≤ k) :
    (f * g).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : df ≤ x.1
  · simp [hf x.1 h1]
  · have h2 : dg ≤ x.2 := by omega
    simp [hg x.2 h2]

lemma eval_lt_pow_of_coeff_lt {B n : ℕ} {f : Polynomial ℕ}
    (hdeg : ∀ k ≥ n, f.coeff k = 0) (hbnd : ∀ k, f.coeff k < B) :
    f.eval B < B ^ n := by
  induction n generalizing f with
  | zero =>
    have hf0 : f = 0 := by
      ext k; exact hdeg k (Nat.zero_le k)
    simp [hf0]
  | succ n ih =>
    rw [eval_eq_coeff_zero_add_mul_divX, pow_succ']
    have h0 : f.coeff 0 < B := hbnd 0
    have hdiv_deg : ∀ k ≥ n, f.divX.coeff k = 0 := fun k hk => by
      rw [Polynomial.coeff_divX]; exact hdeg (k + 1) (Nat.succ_le_succ hk)
    have hdiv_bnd : ∀ k, f.divX.coeff k < B := fun k => by
      rw [Polynomial.coeff_divX]; exact hbnd (k + 1)
    have hdiv_lt : f.divX.eval B < B ^ n := ih hdiv_deg hdiv_bnd
    have hmul : B * f.divX.eval B + B ≤ B * B ^ n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left B hdiv_lt
    omega

/-- **Kronecker List Multiplication Soundness over `ℕ[X]`:**
    If all coefficients of `f, g : List ℕ` are `< p` and `f.length * (p - 1)^2 < B`,
    then unpacking `pack B f * pack B g` in base `B` recovers the exact polynomial product! -/
theorem kronecker_mul_nat_sound {B p : ℕ} (f g : List ℕ)
    (hf : ∀ c ∈ f, c < p) (hg : ∀ c ∈ g, c < p)
    (hB : f.length * (p - 1) ^ 2 < B) :
    listToNatPoly (unpack B (f.length + g.length) (pack B f * pack B g)) =
      listToNatPoly f * listToNatPoly g := by
  have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hB
  have hprod_bnd : ∀ k, (listToNatPoly f * listToNatPoly g).coeff k < B := by
    intro k
    have hf_le : ∀ i, (listToNatPoly f).coeff i ≤ p - 1 := by
      intro i
      rw [coeff_listToNatPoly]
      by_cases hi : i < f.length
      · rw [List.getD_eq_getElem f 0 hi]
        have := hf _ (List.getElem_mem hi)
        omega
      · rw [List.getD_eq_default f 0 (Nat.le_of_not_lt hi)]
        exact Nat.zero_le _
    have hg_le : ∀ i, (listToNatPoly g).coeff i ≤ p - 1 := by
      intro i
      rw [coeff_listToNatPoly]
      by_cases hi : i < g.length
      · rw [List.getD_eq_getElem g 0 hi]
        have := hg _ (List.getElem_mem hi)
        omega
      · rw [List.getD_eq_default g 0 (Nat.le_of_not_lt hi)]
        exact Nat.zero_le _
    have hle := mul_coeff_bound (coeff_listToNatPoly_eq_zero_of_ge f) hf_le hg_le k
    omega
  have hprod_deg : ∀ k ≥ f.length + g.length, (listToNatPoly f * listToNatPoly g).coeff k = 0 :=
    fun k hk => mul_coeff_eq_zero_of_ge (coeff_listToNatPoly_eq_zero_of_ge f)
      (coeff_listToNatPoly_eq_zero_of_ge g) hk
  have hlt : pack B f * pack B g < B ^ (f.length + g.length) := by
    rw [pack_eq_eval, pack_eq_eval, ← Polynomial.eval_mul]
    exact eval_lt_pow_of_coeff_lt hprod_deg hprod_bnd
  apply natPoly_eq_of_eval_eq hBpos (coeff_decodeNatPoly_lt hBpos _ _) hprod_bnd
  rw [eval_decodeNatPoly hlt, pack_eq_eval, pack_eq_eval, Polynomial.eval_mul]

/-- **Kronecker List Multiplication Soundness over `(ZMod p)[X]`:** -/
theorem kronecker_mul_zmod_sound {B p : ℕ} (f g : List ℕ)
    (hf : ∀ c ∈ f, c < p) (hg : ∀ c ∈ g, c < p)
    (hB : f.length * (p - 1) ^ 2 < B) :
    toPoly p (unpack B (f.length + g.length) (pack B f * pack B g)) =
      toPoly p f * toPoly p g := by
  simp only [toPoly]
  rw [kronecker_mul_nat_sound f g hf hg hB, Polynomial.map_mul]

/-- Auxiliary helper computing coefficients `k * a_0, (k + 1) * a_1, ...` for formal derivative. -/
def derivListAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, a :: rest => (k * a) :: derivListAux (k + 1) rest

/-- Exact little-endian coefficient list of the formal derivative of a polynomial list. -/
def derivList : List ℕ → List ℕ
  | [] => []
  | _ :: rest => derivListAux 1 rest

lemma listToNatPoly_derivAux {p : ℕ} : ∀ (l : List ℕ) (k : ℕ),
    (listToNatPoly (derivListAux k l)).map (Nat.castRingHom (ZMod p)) =
      (toPoly p l).derivative * Polynomial.X + Polynomial.C (k : ZMod p) * toPoly p l := by
  intro l
  induction l with
  | nil => intro k; simp [derivListAux, toPoly, listToNatPoly]
  | cons a rest ih =>
    intro k
    simp only [derivListAux, listToNatPoly, toPoly_cons, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.derivative_add, Polynomial.derivative_C,
      zero_add, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    have h1 := ih (k + 1)
    rw [h1]
    push_cast
    simp only [map_mul, map_add, map_one]
    ring

/-- Soundness of `derivList`: `toPoly p (derivList l) = (toPoly p l).derivative`. -/
theorem toPoly_derivList (p : ℕ) (l : List ℕ) :
    toPoly p (derivList l) = (toPoly p l).derivative := by
  cases l with
  | nil => simp [derivList, toPoly, listToNatPoly]
  | cons a rest =>
    simp only [derivList, toPoly_cons, Polynomial.derivative_add, Polynomial.derivative_C,
      zero_add, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    have h1 := listToNatPoly_derivAux (p := p) rest 1
    change (listToNatPoly (derivListAux 1 rest)).map (Nat.castRingHom (ZMod p)) = _
    rw [h1]
    simp [mul_comm, add_comm]

/-- Soundness of reducing list coefficients modulo `p`. -/
theorem toPoly_map_mod (p : ℕ) (l : List ℕ) :
    toPoly p (l.map (· % p)) = toPoly p l := by
  induction l with
  | nil => simp [toPoly]
  | cons a rest ih =>
    simp only [List.map_cons, toPoly_cons, ih, ZMod.natCast_mod]

/-- Horner evaluation of a little-endian coefficient list modulo `p`. -/
def evalListMod (p x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => (a + x * evalListMod p x rest) % p

/-- Soundness of `evalListMod`: `(toPoly p l).eval (x : ZMod p) = (evalListMod p x l : ZMod p)`. -/
theorem eval_toPoly_eq_evalListMod (p x : ℕ) (l : List ℕ) :
    (toPoly p l).eval (x : ZMod p) = (evalListMod p x l : ZMod p) := by
  induction l with
  | nil => simp [evalListMod, toPoly_nil]
  | cons a rest ih =>
    simp only [evalListMod, toPoly_cons, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ih, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

/-! ## Part 2: `O(1)`-Op Bitmask Digit-Bound Soundness (`Nat.land`) -/

lemma testBit_natLand (m n k : ℕ) : (Nat.land m n).testBit k = (m.testBit k && n.testBit k) :=
  Nat.testBit_land m n k

lemma zero_natLand (n : ℕ) : Nat.land 0 n = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro k
  simp

/-- Bitmask with bits `[low, w)` set to `1` and bits `[0, low)` set to `0`. -/
def blockMask (w low : ℕ) : ℕ := 2 ^ w - 2 ^ low

/-- Repeating `n` copies of `blockMask w low` in base `2^w`. -/
def repeatMask (w low : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockMask w low + 2 ^ w * repeatMask w low n

/-- Geometric sum `1 + B + B^2 + ... + B^(n-1)`. -/
def geomSum (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + B * geomSum B n

/-- Constant polynomial `M * (1 + X + ... + X^(n-1))` in `ℕ[X]`. -/
noncomputable def padPoly (M : ℕ) : ℕ → Polynomial ℕ
  | 0 => 0
  | n + 1 => Polynomial.C M + Polynomial.X * padPoly M n

lemma eval_padPoly (B M n : ℕ) : (padPoly M n).eval B = M * geomSum B n := by
  induction n with
  | zero => simp [padPoly, geomSum]
  | succ n ih =>
    simp only [padPoly, geomSum, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih]
    ring

lemma coeff_padPoly (M : ℕ) : ∀ (n k : ℕ), (padPoly M n).coeff k = if k < n then M else 0 := by
  intro n
  induction n with
  | zero => intro k; simp [padPoly]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [padPoly]
    | succ k =>
      simp only [padPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, Nat.succ_lt_succ_iff]

lemma coeff_padPoly_le (M n k : ℕ) : (padPoly M n).coeff k ≤ M := by
  rw [coeff_padPoly]; split_ifs <;> omega

lemma testBit_add_mul_two_pow {w a b k : ℕ} (ha : a < 2 ^ w) :
    (a + 2 ^ w * b).testBit k = if k < w then a.testBit k else b.testBit (k - w) := by
  have hdiv : (a + 2 ^ w * b) / 2 ^ k =
      if k < w then a / 2 ^ k + 2 ^ (w - k) * b else b / 2 ^ (k - w) := by
    split_ifs with hk
    · have hpow : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    · have hle : w ≤ k := Nat.le_of_not_lt hk
      have hpow : 2 ^ k = 2 ^ w * 2 ^ (k - w) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt ha, zero_add]
  simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  split_ifs with hk
  · have hpos : 1 ≤ w - k := Nat.sub_pos_of_lt hk
    have h2dvd : 2 ∣ 2 ^ (w - k) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨t, ht⟩
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  · rfl

lemma testBit_blockMask {w low j : ℕ} (hlow : low ≤ w) (hj1 : low ≤ j) (hj2 : j < w) :
    (blockMask w low).testBit j = true := by
  have hsub : blockMask w low = 2 ^ low * (2 ^ (w - low) - 1) := by
    unfold blockMask
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' hlow]
  rw [hsub]
  have h0 : 0 < 2 ^ low := Nat.two_pow_pos low
  have htb := testBit_add_mul_two_pow (w := low) (a := 0) (b := 2 ^ (w - low) - 1) (k := j) h0
  rw [zero_add] at htb
  rw [htb, if_neg (Nat.not_lt.mpr hj1)]
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

lemma lt_two_pow_of_testBit_false {low x : ℕ} (hx : ∀ j ≥ low, x.testBit j = false) :
    x < 2 ^ low := by
  by_contra hge
  have hle : 2 ^ low ≤ x := Nat.le_of_not_lt hge
  have hdiv_pos : 0 < x / 2 ^ low := Nat.div_pos hle (Nat.two_pow_pos low)
  have hne : x / 2 ^ low ≠ 0 := Nat.ne_of_gt hdiv_pos
  have hex : ∃ m, (x / 2 ^ low).testBit m = true := by
    by_contra hall
    have hall' : ∀ m, (x / 2 ^ low).testBit m = false := fun m => by
      cases h : (x / 2 ^ low).testBit m
      · rfl
      · exact False.elim (hall ⟨m, h⟩)
    exact hne (Nat.zero_of_testBit_eq_false hall')
  rcases hex with ⟨m, hm⟩
  have h1 : x.testBit (low + m) = (x / 2 ^ low).testBit m := by
    simp only [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
  have h2 := hx (low + m) (Nat.le_add_right low m)
  rw [h1, hm] at h2
  exact Bool.noConfusion h2

lemma land_block_zero {w low x : ℕ} (hlow : low ≤ w) (hx : x < 2 ^ w)
    (hland : Nat.land x (blockMask w low) = 0) : x < 2 ^ low := by
  apply lt_two_pow_of_testBit_false
  intro j hj
  by_cases hjw : j < w
  · have h0 : (Nat.land x (blockMask w low)).testBit j = false := by
      rw [hland]; simp
    rw [testBit_natLand, testBit_blockMask hlow hj hjw, Bool.and_true] at h0
    exact h0
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hjw)))

lemma land_split_two_pow {w a b m n : ℕ} (ha : a < 2 ^ w) (hm : m < 2 ^ w)
    (hland : Nat.land (a + 2 ^ w * b) (m + 2 ^ w * n) = 0) :
    Nat.land a m = 0 ∧ Nat.land b n = 0 := by
  constructor
  · apply Nat.zero_of_testBit_eq_false
    intro k
    rw [testBit_natLand]
    by_cases hk : k < w
    · have h0 : (Nat.land (a + 2 ^ w * b) (m + 2 ^ w * n)).testBit k = false := by
        rw [hland]; simp
      rw [testBit_natLand, testBit_add_mul_two_pow ha, testBit_add_mul_two_pow hm,
        if_pos hk, if_pos hk] at h0
      exact h0
    · have hfa : a.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
      simp [hfa]
  · apply Nat.zero_of_testBit_eq_false
    intro k
    rw [testBit_natLand]
    have h0 : (Nat.land (a + 2 ^ w * b) (m + 2 ^ w * n)).testBit (w + k) = false := by
      rw [hland]; simp
    rw [testBit_natLand, testBit_add_mul_two_pow ha, testBit_add_mul_two_pow hm,
      if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at h0
    exact h0

lemma blockMask_lt (w low : ℕ) : blockMask w low < 2 ^ w := by
  unfold blockMask
  have hpos : 0 < 2 ^ low := Nat.two_pow_pos low
  have hposw : 0 < 2 ^ w := Nat.two_pow_pos w
  omega

/-- **Master `O(1)` Bitmask Digit-Bound Theorem:**
    If `x < (2^w)^n` and `Nat.land x (repeatMask w low n) = 0`, then every base-`2^w`
    digit of `x` is strictly `< 2^low` (and all digits at indices `≥ n` vanish). -/
theorem coeff_decodeNatPoly_lt_of_land {w low : ℕ} (hlow : low ≤ w) :
    ∀ (n x : ℕ), x < (2 ^ w) ^ n → Nat.land x (repeatMask w low n) = 0 →
      ∀ k, (decodeNatPoly (2 ^ w) n x).coeff k < 2 ^ low := by
  intro n
  induction n with
  | zero =>
    intro x _ _ k
    simp [decodeNatPoly, unpack, listToNatPoly]
  | succ n ih =>
    intro x hx hland k
    have hBpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hx_eq : x % 2 ^ w + 2 ^ w * (x / 2 ^ w) = x := Nat.mod_add_div x (2 ^ w)
    have hx0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt x hBpos
    have hx' : x / 2 ^ w < (2 ^ w) ^ n := by
      rw [pow_succ'] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [← hx_eq, repeatMask] at hland
    have ⟨h0, h1⟩ := land_split_two_pow hx0 (blockMask_lt w low) hland
    have hdig0 : x % 2 ^ w < 2 ^ low := land_block_zero hlow hx0 h0
    cases k with
    | zero =>
      rw [coeff_decodeNatPoly, if_pos (Nat.succ_pos n), pow_zero, Nat.div_one]
      exact hdig0
    | succ k =>
      have heq : (decodeNatPoly (2 ^ w) (n + 1) x).coeff (k + 1) =
          (decodeNatPoly (2 ^ w) n (x / 2 ^ w)).coeff k := by
        simp [decodeNatPoly, unpack, listToNatPoly, Polynomial.coeff_X_mul]
      rw [heq]
      exact ih (x / 2 ^ w) hx' h1 k

/-! ## Part 3: Quotient Frobenius Lemmas -/

section QuotientFrobenius

variable {p : ℕ} [hp : Fact p.Prime]

lemma aeval_pow_p_eq_pow_p {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (y : R) (u : Polynomial (ZMod p)) :
    Polynomial.aeval (y ^ p) u = (Polynomial.aeval y u) ^ p := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hchar : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
    induction u using Polynomial.induction_on' with
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, add_pow_char]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, mul_pow, ← map_pow, ZMod.pow_card]
      rw [← pow_mul, ← pow_mul, mul_comm p n]

lemma aeval_pow_p_pow_eq {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (y : R) (u : Polynomial (ZMod p)) :
    ∀ k : ℕ, Polynomial.aeval (y ^ (p ^ k)) u = (Polynomial.aeval y u) ^ (p ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, aeval_pow_p_eq_pow_p, ih, ← pow_mul]

lemma mk_aeval_eq_mk_comp (f : Polynomial (ZMod p)) (h g : Polynomial (ZMod p)) :
    Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {f}) g) h =
      Ideal.Quotient.mk (Ideal.span {f}) (h.comp g) := by
  induction h using Polynomial.induction_on' with
  | add h₁ h₂ ih₁ ih₂ =>
    simp only [map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp, map_mul, map_pow]
    rfl

lemma mk_eq_iff_dvd (f a b : Polynomial (ZMod p)) :
    Ideal.Quotient.mk (Ideal.span {f}) a = Ideal.Quotient.mk (Ideal.span {f}) b ↔
      f ∣ (a - b) := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end QuotientFrobenius

lemma decodePoly_split {p B m k h : ℕ} :
    decodePoly p B (m + k) h =
      decodePoly p B m h + Polynomial.X ^ m * decodePoly p B k (h / B ^ m) := by
  induction m generalizing h with
  | zero =>
    simp [decodePoly, unpack, toPoly, listToNatPoly]
  | succ m ih =>
    have hsucc : m + 1 + k = (m + k) + 1 := by omega
    rw [hsucc]
    have h1 := ih (h := h / B)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
    have hstep : ∀ n x, decodePoly p B (n + 1) x =
        Polynomial.C ((x % B : ℕ) : ZMod p) + Polynomial.X * decodePoly p B n (x / B) := by
      intro n x; simp [decodePoly, unpack, toPoly_cons]
    rw [hstep (m + k) h, hstep m h, h1, pow_succ']
    ring

lemma decodePoly_eq_of_div_zero {p B : ℕ} (hB : 0 < B) :
    ∀ (n₁ n₂ h : ℕ), h / B ^ n₁ = 0 → h / B ^ n₂ = 0 →
      decodePoly p B n₁ h = decodePoly p B n₂ h := by
  intro n₁ n₂ h h1 h2
  have hlt1 : h < B ^ n₁ := by
    by_contra hge
    have := Nat.div_pos (Nat.le_of_not_lt hge) (Nat.pow_pos hB)
    omega
  have hlt2 : h < B ^ n₂ := by
    by_contra hge
    have := Nat.div_pos (Nat.le_of_not_lt hge) (Nat.pow_pos hB)
    omega
  have hnat : decodeNatPoly B n₁ h = decodeNatPoly B n₂ h := by
    apply natPoly_eq_of_eval_eq hB (coeff_decodeNatPoly_lt hB _ _) (coeff_decodeNatPoly_lt hB _ _)
    rw [eval_decodeNatPoly hlt1, eval_decodeNatPoly hlt2]
  change (decodeNatPoly B n₁ h).map (Nat.castRingHom (ZMod p)) =
    (decodeNatPoly B n₂ h).map (Nat.castRingHom (ZMod p))
  rw [hnat]

/-- Decoding a packed polynomial with more limbs leaves it unchanged. -/
theorem decodePoly_eq_of_le {p B n₁ n₂ x : ℕ} (hB : 0 < B) (hn : n₁ ≤ n₂) (hx : x < B ^ n₁) :
    decodePoly p B n₁ x = decodePoly p B n₂ x :=
  decodePoly_eq_of_div_zero hB n₁ n₂ x (Nat.div_eq_of_lt hx)
    (Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right hB hn)))

/-! ## Part 4: Precomputed `KroneckerCfg` and `O(1)`-Op Polynomial Verification -/

/-- Configuration holding precomputed bitmask and padding constants for degree-`≤ d`
    polynomial certificates over `(ZMod p)[X]` in base `B = 2^w` (default `w = 64`). -/
structure KroneckerCfg where
  p : ℕ
  d : ℕ
  w : ℕ
  polyBits : ℕ
  carryBits : ℕ
  padM : ℕ
  maxPoly : ℕ
  maskPoly : ℕ
  maxCarry : ℕ
  maskCarry : ℕ
  maxLinCarry : ℕ
  maskLinCarry : ℕ
  padVal : ℕ

namespace KroneckerCfg

def polyOk (cfg : KroneckerCfg) (x : ℕ) : Bool :=
  Nat.ble x cfg.maxPoly && (Nat.land x cfg.maskPoly == 0)

def carryOk (cfg : KroneckerCfg) (x : ℕ) : Bool :=
  Nat.ble x cfg.maxCarry && (Nat.land x cfg.maskCarry == 0)

def linCarryOk (cfg : KroneckerCfg) (x : ℕ) : Bool :=
  Nat.ble x cfg.maxLinCarry && (Nat.land x cfg.maskLinCarry == 0)

/-- Decidable check that all precomputed constants and no-carry inequalities in `cfg` hold. -/
def isValid (cfg : KroneckerCfg) : Bool :=
  Nat.ble 1 cfg.d &&
  Nat.ble 1 cfg.polyBits &&
  Nat.ble cfg.polyBits cfg.w &&
  Nat.ble cfg.carryBits cfg.w &&
  (cfg.maxPoly + 1 == (2 ^ cfg.w) ^ (cfg.d + 1)) &&
  (cfg.maskPoly == repeatMask cfg.w cfg.polyBits (cfg.d + 1)) &&
  (cfg.maxCarry + 1 == (2 ^ cfg.w) ^ (2 * cfg.d + 1)) &&
  (cfg.maskCarry == repeatMask cfg.w cfg.carryBits (2 * cfg.d + 1)) &&
  (cfg.maxLinCarry + 1 == (2 ^ cfg.w) ^ (cfg.d + 1)) &&
  (cfg.maskLinCarry == repeatMask cfg.w cfg.carryBits (cfg.d + 1)) &&
  (cfg.padVal == cfg.p * cfg.padM * geomSum (2 ^ cfg.w) (2 * cfg.d + 1)) &&
  Nat.ble (2 * (cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2 + 2 ^ cfg.polyBits + cfg.p * cfg.padM + 1)
    (2 ^ cfg.w) &&
  Nat.ble ((cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2 + 2 ^ cfg.polyBits + 1 + cfg.p * 2 ^ cfg.carryBits + 1)
    (2 ^ cfg.w)

/-- Canonical `ℕ[X]` polynomial associated to a degree-`≤ d` packed integer `x`. -/
noncomputable def natP (cfg : KroneckerCfg) (x : ℕ) : Polynomial ℕ :=
  decodeNatPoly (2 ^ cfg.w) (cfg.d + 1) x

/-- Canonical `(ZMod p)[X]` polynomial associated to a degree-`≤ d` packed integer `x`. -/
noncomputable def zmodP (cfg : KroneckerCfg) (x : ℕ) : Polynomial (ZMod cfg.p) :=
  decodePoly cfg.p (2 ^ cfg.w) (cfg.d + 1) x

/-- Canonical `ℕ[X]` polynomial associated to a degree-`≤ 2d` carry integer `c`. -/
noncomputable def carryNatP (cfg : KroneckerCfg) (c : ℕ) : Polynomial ℕ :=
  decodeNatPoly (2 ^ cfg.w) (2 * cfg.d + 1) c

structure ValidProps (cfg : KroneckerCfg) : Prop where
  hd : 1 ≤ cfg.d
  hpb_pos : 1 ≤ cfg.polyBits
  hpb_le : cfg.polyBits ≤ cfg.w
  hcb_le : cfg.carryBits ≤ cfg.w
  hmaxP : cfg.maxPoly + 1 = (2 ^ cfg.w) ^ (cfg.d + 1)
  hmaskP : cfg.maskPoly = repeatMask cfg.w cfg.polyBits (cfg.d + 1)
  hmaxC : cfg.maxCarry + 1 = (2 ^ cfg.w) ^ (2 * cfg.d + 1)
  hmaskC : cfg.maskCarry = repeatMask cfg.w cfg.carryBits (2 * cfg.d + 1)
  hmaxLC : cfg.maxLinCarry + 1 = (2 ^ cfg.w) ^ (cfg.d + 1)
  hmaskLC : cfg.maskLinCarry = repeatMask cfg.w cfg.carryBits (cfg.d + 1)
  hpad : cfg.padVal = cfg.p * cfg.padM * geomSum (2 ^ cfg.w) (2 * cfg.d + 1)
  hlhs_bnd : 2 * (cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2 + 2 ^ cfg.polyBits + cfg.p * cfg.padM < 2 ^ cfg.w
  hrhs_bnd : (cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2 + 2 ^ cfg.polyBits + 1 + cfg.p * 2 ^ cfg.carryBits < 2 ^ cfg.w

lemma validProps_of_isValid {cfg : KroneckerCfg} (h : cfg.isValid = true) :
    ValidProps cfg := by
  unfold isValid at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by omega, by omega⟩

lemma polyOk_props {cfg : KroneckerCfg} (hv : ValidProps cfg) {x : ℕ}
    (hx : cfg.polyOk x = true) :
    x < (2 ^ cfg.w) ^ (cfg.d + 1) ∧
    (∀ k, (cfg.natP x).coeff k < 2 ^ cfg.polyBits) ∧
    (∀ k ≥ cfg.d + 1, (cfg.natP x).coeff k = 0) ∧
    (cfg.natP x).eval (2 ^ cfg.w) = x := by
  unfold polyOk at hx
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hx
  have hlt : x < (2 ^ cfg.w) ^ (cfg.d + 1) := by have := hv.hmaxP; omega
  have hland : Nat.land x (repeatMask cfg.w cfg.polyBits (cfg.d + 1)) = 0 := by
    rw [← hv.hmaskP]; exact hx.2
  refine ⟨hlt, coeff_decodeNatPoly_lt_of_land hv.hpb_le (cfg.d + 1) x hlt hland, ?_, ?_⟩
  · intro k hk
    rw [natP, coeff_decodeNatPoly, if_neg (Nat.not_lt.mpr hk)]
  · exact eval_decodeNatPoly hlt

lemma carryOk_props {cfg : KroneckerCfg} (hv : ValidProps cfg) {c : ℕ}
    (hc : cfg.carryOk c = true) :
    c < (2 ^ cfg.w) ^ (2 * cfg.d + 1) ∧
    (∀ k, (cfg.carryNatP c).coeff k < 2 ^ cfg.carryBits) ∧
    (cfg.carryNatP c).eval (2 ^ cfg.w) = c := by
  unfold carryOk at hc
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
  have hlt : c < (2 ^ cfg.w) ^ (2 * cfg.d + 1) := by have := hv.hmaxC; omega
  have hland : Nat.land c (repeatMask cfg.w cfg.carryBits (2 * cfg.d + 1)) = 0 := by
    rw [← hv.hmaskC]; exact hc.2
  exact ⟨hlt, coeff_decodeNatPoly_lt_of_land hv.hcb_le (2 * cfg.d + 1) c hlt hland,
    eval_decodeNatPoly hlt⟩

lemma linCarryOk_props {cfg : KroneckerCfg} (hv : ValidProps cfg) {c : ℕ}
    (hc : cfg.linCarryOk c = true) :
    c < (2 ^ cfg.w) ^ (cfg.d + 1) ∧
    (∀ k, (cfg.natP c).coeff k < 2 ^ cfg.carryBits) ∧
    (cfg.natP c).eval (2 ^ cfg.w) = c := by
  unfold linCarryOk at hc
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
  have hlt : c < (2 ^ cfg.w) ^ (cfg.d + 1) := by have := hv.hmaxLC; omega
  have hland : Nat.land c (repeatMask cfg.w cfg.carryBits (cfg.d + 1)) = 0 := by
    rw [← hv.hmaskLC]; exact hc.2
  exact ⟨hlt, coeff_decodeNatPoly_lt_of_land hv.hcb_le (cfg.d + 1) c hlt hland,
    eval_decodeNatPoly hlt⟩

lemma zmodP_eq_map_natP (cfg : KroneckerCfg) (x : ℕ) :
    cfg.zmodP x = (cfg.natP x).map (Nat.castRingHom (ZMod cfg.p)) := rfl

lemma map_C_p_eq_zero (p : ℕ) :
    (Polynomial.C p).map (Nat.castRingHom (ZMod p)) = 0 := by
  rw [Polynomial.map_C]
  simp

lemma zmodP_one {cfg : KroneckerCfg} (hv : ValidProps cfg) :
    cfg.zmodP 1 = 1 := by
  have hnat : cfg.natP 1 = 1 := by
    apply natPoly_eq_of_eval_eq (Nat.two_pow_pos cfg.w)
      (coeff_decodeNatPoly_lt (Nat.two_pow_pos cfg.w) _ _)
    · intro k
      rw [Polynomial.coeff_one]
      split_ifs
      · have h1 := hv.hpb_pos; have h2 := hv.hpb_le
        exact Nat.one_lt_two_pow (by omega)
      · exact Nat.two_pow_pos cfg.w
    · have hlt : 1 < (2 ^ cfg.w) ^ (cfg.d + 1) := by
        have h1 := hv.hpb_pos; have h2 := hv.hpb_le
        have hB : 1 < 2 ^ cfg.w := Nat.one_lt_two_pow (by omega)
        exact one_lt_pow₀ hB (Nat.succ_ne_zero _)
      change (decodeNatPoly (2 ^ cfg.w) (cfg.d + 1) 1).eval (2 ^ cfg.w) = _
      rw [eval_decodeNatPoly hlt, Polynomial.eval_one]
  rw [zmodP_eq_map_natP, hnat, Polynomial.map_one]

lemma polyOk_one {cfg : KroneckerCfg} (hv : ValidProps cfg) :
    cfg.polyOk 1 = true := by
  unfold polyOk
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
  have h1 := hv.hpb_pos; have h2 := hv.hpb_le
  have hB : 1 < 2 ^ cfg.w := Nat.one_lt_two_pow (by omega)
  have hlt : 1 < (2 ^ cfg.w) ^ (cfg.d + 1) := one_lt_pow₀ hB (Nat.succ_ne_zero _)
  constructor
  · have := hv.hmaxP; omega
  · rw [hv.hmaskP]
    apply Nat.zero_of_testBit_eq_false
    intro k
    rw [testBit_natLand]
    cases k with
    | zero =>
      simp only [repeatMask]
      have hbm : blockMask cfg.w cfg.polyBits % 2 = 0 := by
        have hsub : blockMask cfg.w cfg.polyBits = 2 ^ cfg.polyBits * (2 ^ (cfg.w - cfg.polyBits) - 1) := by
          unfold blockMask
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' h2]
        rw [hsub]
        have hdvd : 2 ∣ 2 ^ cfg.polyBits := dvd_pow_self 2 (by omega)
        rcases hdvd with ⟨t, ht⟩
        rw [ht, mul_assoc]; simp
      have h2dvd : 2 ∣ 2 ^ cfg.w := dvd_pow_self 2 (by omega)
      rcases h2dvd with ⟨t, ht⟩
      have hmod0 : (blockMask cfg.w cfg.polyBits + 2 ^ cfg.w * repeatMask cfg.w cfg.polyBits cfg.d) % 2 = 0 := by
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, hbm]
      simp [Nat.testBit_zero, hmod0]
    | succ k =>
      have h1bit : (1 : ℕ).testBit (k + 1) = false := by
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))]
      simp [h1bit]

lemma natP_base {cfg : KroneckerCfg} (hv : ValidProps cfg) :
    cfg.natP (2 ^ cfg.w) = Polynomial.X := by
  have hBpos : 0 < 2 ^ cfg.w := Nat.two_pow_pos cfg.w
  have h1 := hv.hpb_pos; have h2 := hv.hpb_le
  have hB : 1 < 2 ^ cfg.w := Nat.one_lt_two_pow (by omega)
  have hd : 1 ≤ cfg.d := hv.hd
  apply natPoly_eq_of_eval_eq hBpos (coeff_decodeNatPoly_lt hBpos _ _)
  · intro k
    rw [Polynomial.coeff_X]
    split_ifs <;> omega
  · have hlt : 2 ^ cfg.w < (2 ^ cfg.w) ^ (cfg.d + 1) := by
      calc 2 ^ cfg.w = (2 ^ cfg.w) ^ 1 := (pow_one _).symm
        _ < (2 ^ cfg.w) ^ (cfg.d + 1) := Nat.pow_lt_pow_right hB (by omega)
    change (decodeNatPoly (2 ^ cfg.w) (cfg.d + 1) (2 ^ cfg.w)).eval (2 ^ cfg.w) = _
    rw [eval_decodeNatPoly hlt, Polynomial.eval_X]

lemma zmodP_base {cfg : KroneckerCfg} (hv : ValidProps cfg) :
    cfg.zmodP (2 ^ cfg.w) = Polynomial.X := by
  rw [zmodP_eq_map_natP, natP_base hv, Polynomial.map_X]

lemma polyOk_base {cfg : KroneckerCfg} (hv : ValidProps cfg) :
    cfg.polyOk (2 ^ cfg.w) = true := by
  unfold polyOk
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
  have h1 := hv.hpb_pos; have h2 := hv.hpb_le; have hd := hv.hd
  have hB : 1 < 2 ^ cfg.w := Nat.one_lt_two_pow (by omega)
  have hlt : 2 ^ cfg.w < (2 ^ cfg.w) ^ (cfg.d + 1) := by
    calc 2 ^ cfg.w = (2 ^ cfg.w) ^ 1 := (pow_one _).symm
      _ < (2 ^ cfg.w) ^ (cfg.d + 1) := Nat.pow_lt_pow_right hB (by omega)
  constructor
  · have := hv.hmaxP; omega
  · rw [hv.hmaskP]
    apply Nat.zero_of_testBit_eq_false
    intro k
    rw [testBit_natLand]
    by_cases hk : k = cfg.w
    · subst hk
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cfg.d ≠ 0)
      rw [hd']
      simp only [repeatMask]
      rw [testBit_add_mul_two_pow (blockMask_lt cfg.w cfg.polyBits), if_neg (lt_irrefl _),
        Nat.sub_self, Nat.testBit_zero]
      have hbm : blockMask cfg.w cfg.polyBits % 2 = 0 := by
        have hsub : blockMask cfg.w cfg.polyBits = 2 ^ cfg.polyBits * (2 ^ (cfg.w - cfg.polyBits) - 1) := by
          unfold blockMask
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' h2]
        rw [hsub]
        have hdvd : 2 ∣ 2 ^ cfg.polyBits := dvd_pow_self 2 (by omega)
        rcases hdvd with ⟨t, ht⟩
        rw [ht, mul_assoc]; simp
      have h2dvd : 2 ∣ 2 ^ cfg.w := dvd_pow_self 2 (by omega)
      rcases h2dvd with ⟨t, ht⟩
      have hmod0 : (blockMask cfg.w cfg.polyBits + 2 ^ cfg.w * repeatMask cfg.w cfg.polyBits d') % 2 = 0 := by
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, hbm]
      simp [hmod0]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm hk), Bool.false_and]

/-- **Core Horner/MulMod Verification Step (`O(1)` GMP ops):**
    Checks `a * b + addend ≡ r (mod f)` in `(ZMod p)[X]` via
    `a * b + addend + padVal == q * f + r + p * c`. -/
def checkMulAddMod (cfg : KroneckerCfg) (f a b addend q r c : ℕ) : Bool :=
  cfg.polyOk q && cfg.polyOk r && cfg.carryOk c &&
  (a * b + addend + cfg.padVal == q * f + r + cfg.p * c)

theorem checkMulAddMod_sound {cfg : KroneckerCfg} (hv : ValidProps cfg)
    {f a b addend q r c : ℕ}
    (hf : cfg.polyOk f = true) (ha : cfg.polyOk a = true)
    (hb : cfg.polyOk b = true) (hadd : cfg.polyOk addend = true)
    (hchk : cfg.checkMulAddMod f a b addend q r c = true) :
    cfg.polyOk r = true ∧
      cfg.zmodP a * cfg.zmodP b + cfg.zmodP addend =
        cfg.zmodP q * cfg.zmodP f + cfg.zmodP r := by
  unfold checkMulAddMod at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hq, hr⟩, hc⟩, heq⟩
  refine ⟨hr, ?_⟩
  have ⟨_, hf_bnd, _, hf_ev⟩ := polyOk_props hv hf
  have ⟨_, ha_bnd, ha_deg, ha_ev⟩ := polyOk_props hv ha
  have ⟨_, hb_bnd, _, hb_ev⟩ := polyOk_props hv hb
  have ⟨_, hadd_bnd, _, hadd_ev⟩ := polyOk_props hv hadd
  have ⟨_, hq_bnd, hq_deg, hq_ev⟩ := polyOk_props hv hq
  have ⟨_, hr_bnd, _, hr_ev⟩ := polyOk_props hv hr
  have ⟨_, hc_bnd, hc_ev⟩ := carryOk_props hv hc
  set L : Polynomial ℕ :=
    cfg.natP a * cfg.natP b + cfg.natP addend + Polynomial.C cfg.p * padPoly cfg.padM (2 * cfg.d + 1)
  set R : Polynomial ℕ :=
    cfg.natP q * cfg.natP f + cfg.natP r + Polynomial.C cfg.p * cfg.carryNatP c
  have hL_bnd : ∀ k, L.coeff k < 2 ^ cfg.w := by
    intro k
    simp only [L, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 := mul_coeff_bound ha_deg (fun i => Nat.le_of_lt (ha_bnd i))
      (fun i => Nat.le_of_lt (hb_bnd i)) k
    have h2 := hadd_bnd k
    have h3 : cfg.p * (padPoly cfg.padM (2 * cfg.d + 1)).coeff k ≤ cfg.p * cfg.padM :=
      Nat.mul_le_mul_left cfg.p (coeff_padPoly_le _ _ _)
    have h4 := hv.hlhs_bnd
    linarith
  have hR_bnd : ∀ k, R.coeff k < 2 ^ cfg.w := by
    intro k
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 := mul_coeff_bound hq_deg (fun i => Nat.le_of_lt (hq_bnd i))
      (fun i => Nat.le_of_lt (hf_bnd i)) k
    have h2 := hr_bnd k
    have h3 : cfg.p * (cfg.carryNatP c).coeff k ≤ cfg.p * 2 ^ cfg.carryBits :=
      Nat.mul_le_mul_left cfg.p (Nat.le_of_lt (hc_bnd k))
    have h4 := hv.hrhs_bnd
    linarith
  have hev : L.eval (2 ^ cfg.w) = R.eval (2 ^ cfg.w) := by
    simp only [L, R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      ha_ev, hb_ev, hadd_ev, hq_ev, hf_ev, hr_ev, hc_ev, eval_padPoly]
    rw [← mul_assoc, ← hv.hpad]
    exact heq
  have hpoly : L = R := natPoly_eq_of_eval_eq (Nat.two_pow_pos cfg.w) hL_bnd hR_bnd hev
  have hmap := congr_arg (Polynomial.map (Nat.castRingHom (ZMod cfg.p))) hpoly
  simp only [L, R, Polynomial.map_add, Polynomial.map_mul, map_C_p_eq_zero, zero_mul, add_zero] at hmap
  exact hmap

/-- Modular multiplication check `a * b ≡ r (mod f)` (special case `addend = 0`). -/
def checkMulMod (cfg : KroneckerCfg) (f a b q r c : ℕ) : Bool :=
  cfg.polyOk q && cfg.polyOk r && cfg.carryOk c &&
  (a * b + cfg.padVal == q * f + r + cfg.p * c)

lemma polyOk_zero {cfg : KroneckerCfg} : cfg.polyOk 0 = true := by
  unfold polyOk
  simp [Nat.ble_eq]

lemma zmodP_zero (cfg : KroneckerCfg) : cfg.zmodP 0 = 0 := by
  have hnat : cfg.natP 0 = 0 := by
    ext k; simp [natP, coeff_decodeNatPoly]
  rw [zmodP_eq_map_natP, hnat, Polynomial.map_zero]

theorem checkMulMod_sound {cfg : KroneckerCfg} (hv : ValidProps cfg)
    {f a b q r c : ℕ}
    (hf : cfg.polyOk f = true) (ha : cfg.polyOk a = true) (hb : cfg.polyOk b = true)
    (hchk : cfg.checkMulMod f a b q r c = true) :
    cfg.polyOk r = true ∧ cfg.zmodP a * cfg.zmodP b = cfg.zmodP q * cfg.zmodP f + cfg.zmodP r := by
  have hchk' : cfg.checkMulAddMod f a b 0 q r c = true := by
    simpa [checkMulAddMod, checkMulMod] using hchk
  have ⟨hr, heq⟩ := checkMulAddMod_sound hv hf ha hb polyOk_zero hchk'
  rw [zmodP_zero, add_zero] at heq
  exact ⟨hr, heq⟩

/-- Exact polynomial product check `a * b = r` in `(ZMod p)[X]` (no `padVal` needed!). -/
def checkMulEq (cfg : KroneckerCfg) (a b r c : ℕ) : Bool :=
  cfg.polyOk a && cfg.polyOk b && cfg.polyOk r && cfg.carryOk c &&
  (a * b == r + cfg.p * c)

theorem checkMulEq_sound {cfg : KroneckerCfg} (hv : ValidProps cfg)
    {a b r c : ℕ} (hchk : cfg.checkMulEq a b r c = true) :
    cfg.polyOk r = true ∧ cfg.zmodP a * cfg.zmodP b = cfg.zmodP r := by
  unfold checkMulEq at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨ha, hb⟩, hr⟩, hc⟩, heq⟩
  refine ⟨hr, ?_⟩
  have ⟨_, ha_bnd, ha_deg, ha_ev⟩ := polyOk_props hv ha
  have ⟨_, hb_bnd, _, hb_ev⟩ := polyOk_props hv hb
  have ⟨_, hr_bnd, _, hr_ev⟩ := polyOk_props hv hr
  have ⟨_, hc_bnd, hc_ev⟩ := carryOk_props hv hc
  set L : Polynomial ℕ := cfg.natP a * cfg.natP b
  set R : Polynomial ℕ := cfg.natP r + Polynomial.C cfg.p * cfg.carryNatP c
  have hL_bnd : ∀ k, L.coeff k < 2 ^ cfg.w := by
    intro k
    dsimp only [L]
    have h1 := mul_coeff_bound ha_deg (fun i => Nat.le_of_lt (ha_bnd i))
      (fun i => Nat.le_of_lt (hb_bnd i)) k
    have h4 := hv.hlhs_bnd
    have h0a := Nat.zero_le ((cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2)
    have h0b := Nat.zero_le (2 ^ cfg.polyBits)
    have h0c := Nat.zero_le (cfg.p * cfg.padM)
    linarith
  have hR_bnd : ∀ k, R.coeff k < 2 ^ cfg.w := by
    intro k
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h2 := hr_bnd k
    have h3 : cfg.p * (cfg.carryNatP c).coeff k ≤ cfg.p * 2 ^ cfg.carryBits :=
      Nat.mul_le_mul_left cfg.p (Nat.le_of_lt (hc_bnd k))
    have h4 := hv.hrhs_bnd
    have h0a := Nat.zero_le ((cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2)
    linarith
  have hev : L.eval (2 ^ cfg.w) = R.eval (2 ^ cfg.w) := by
    simp only [L, R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      ha_ev, hb_ev, hr_ev, hc_ev]
    exact heq
  have hpoly : L = R := natPoly_eq_of_eval_eq (Nat.two_pow_pos cfg.w) hL_bnd hR_bnd hev
  have hmap := congr_arg (Polynomial.map (Nat.castRingHom (ZMod cfg.p))) hpoly
  simp only [L, R, Polynomial.map_add, Polynomial.map_mul, map_C_p_eq_zero, zero_mul, add_zero] at hmap
  exact hmap

/-- Bézout coprimality certificate: verifies `u * (g - X) + v * f = 1` in `(ZMod p)[X]`. -/
def checkBezoutSubX (cfg : KroneckerCfg) (f g u v c : ℕ) : Bool :=
  cfg.polyOk u && cfg.polyOk v && cfg.carryOk c &&
  (u * g + v * f + cfg.padVal == u * (2 ^ cfg.w) + 1 + cfg.p * c)

theorem checkBezoutSubX_sound {cfg : KroneckerCfg} (hv : ValidProps cfg)
    {f g u v c : ℕ}
    (hf : cfg.polyOk f = true) (hg : cfg.polyOk g = true)
    (hchk : cfg.checkBezoutSubX f g u v c = true) :
    cfg.zmodP u * (cfg.zmodP g - Polynomial.X) + cfg.zmodP v * cfg.zmodP f = 1 := by
  unfold checkBezoutSubX at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hu, hv_ok⟩, hc⟩, heq⟩
  have ⟨_, hf_bnd, _, hf_ev⟩ := polyOk_props hv hf
  have ⟨_, hg_bnd, _, hg_ev⟩ := polyOk_props hv hg
  have ⟨_, hu_bnd, hu_deg, hu_ev⟩ := polyOk_props hv hu
  have ⟨_, hv_bnd, hv_deg, hv_ev⟩ := polyOk_props hv hv_ok
  have ⟨_, hc_bnd, hc_ev⟩ := carryOk_props hv hc
  set L : Polynomial ℕ :=
    cfg.natP u * cfg.natP g + cfg.natP v * cfg.natP f +
      Polynomial.C cfg.p * padPoly cfg.padM (2 * cfg.d + 1)
  set R : Polynomial ℕ :=
    cfg.natP u * Polynomial.X + 1 + Polynomial.C cfg.p * cfg.carryNatP c
  have hL_bnd : ∀ k, L.coeff k < 2 ^ cfg.w := by
    intro k
    simp only [L, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 := mul_coeff_bound hu_deg (fun i => Nat.le_of_lt (hu_bnd i))
      (fun i => Nat.le_of_lt (hg_bnd i)) k
    have h2 := mul_coeff_bound hv_deg (fun i => Nat.le_of_lt (hv_bnd i))
      (fun i => Nat.le_of_lt (hf_bnd i)) k
    have h3 : cfg.p * (padPoly cfg.padM (2 * cfg.d + 1)).coeff k ≤ cfg.p * cfg.padM :=
      Nat.mul_le_mul_left cfg.p (coeff_padPoly_le _ _ _)
    have h4 := hv.hlhs_bnd
    have h0b := Nat.zero_le (2 ^ cfg.polyBits)
    linarith
  have hR_bnd : ∀ k, R.coeff k < 2 ^ cfg.w := by
    intro k
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 : (cfg.natP u * Polynomial.X).coeff k < 2 ^ cfg.polyBits := by
      cases k with
      | zero => simp
      | succ k => rw [Polynomial.coeff_mul_X]; exact hu_bnd k
    have h2 : (1 : Polynomial ℕ).coeff k ≤ 1 := by
      rw [Polynomial.coeff_one]; split_ifs <;> omega
    have h3 : cfg.p * (cfg.carryNatP c).coeff k ≤ cfg.p * 2 ^ cfg.carryBits :=
      Nat.mul_le_mul_left cfg.p (Nat.le_of_lt (hc_bnd k))
    have h4 := hv.hrhs_bnd
    have h0a := Nat.zero_le ((cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2)
    linarith
  have hev : L.eval (2 ^ cfg.w) = R.eval (2 ^ cfg.w) := by
    simp only [L, R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, hu_ev, hg_ev, hv_ev, hf_ev, hc_ev, eval_padPoly]
    rw [← mul_assoc, ← hv.hpad]
    exact heq
  have hpoly : L = R := natPoly_eq_of_eval_eq (Nat.two_pow_pos cfg.w) hL_bnd hR_bnd hev
  have hmap := congr_arg (Polynomial.map (Nat.castRingHom (ZMod cfg.p))) hpoly
  simp only [L, R, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one,
    map_C_p_eq_zero, zero_mul, add_zero] at hmap
  change cfg.zmodP u * cfg.zmodP g + cfg.zmodP v * cfg.zmodP f = cfg.zmodP u * Polynomial.X + 1 at hmap
  linear_combination hmap

/-- General `O(1)`-op Kronecker Bézout identity verifier: certifies `u * f + v * g = 1`
    in `(ZMod p)[X]`, implying `IsCoprime (cfg.zmodP f) (cfg.zmodP g)`. -/
def checkBezoutOne (cfg : KroneckerCfg) (f g u v c : ℕ) : Bool :=
  cfg.polyOk f && cfg.polyOk g && cfg.polyOk u && cfg.polyOk v && cfg.carryOk c &&
  (u * f + v * g + cfg.padVal == 1 + cfg.p * c)

theorem checkBezoutOne_sound {cfg : KroneckerCfg} (hv : ValidProps cfg)
    {f g u v c : ℕ} (hchk : cfg.checkBezoutOne f g u v c = true) :
    cfg.zmodP u * cfg.zmodP f + cfg.zmodP v * cfg.zmodP g = 1 := by
  unfold checkBezoutOne at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hf, hg⟩, hu⟩, hv_ok⟩, hc⟩, heq⟩
  have ⟨_, hf_bnd, _, hf_ev⟩ := polyOk_props hv hf
  have ⟨_, hg_bnd, _, hg_ev⟩ := polyOk_props hv hg
  have ⟨_, hu_bnd, hu_deg, hu_ev⟩ := polyOk_props hv hu
  have ⟨_, hv_bnd, hv_deg, hv_ev⟩ := polyOk_props hv hv_ok
  have ⟨_, hc_bnd, hc_ev⟩ := carryOk_props hv hc
  set L : Polynomial ℕ :=
    cfg.natP u * cfg.natP f + cfg.natP v * cfg.natP g +
      Polynomial.C cfg.p * padPoly cfg.padM (2 * cfg.d + 1)
  set R : Polynomial ℕ := 1 + Polynomial.C cfg.p * cfg.carryNatP c
  have hL_bnd : ∀ k, L.coeff k < 2 ^ cfg.w := by
    intro k
    simp only [L, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 := mul_coeff_bound hu_deg (fun i => Nat.le_of_lt (hu_bnd i))
      (fun i => Nat.le_of_lt (hf_bnd i)) k
    have h2 := mul_coeff_bound hv_deg (fun i => Nat.le_of_lt (hv_bnd i))
      (fun i => Nat.le_of_lt (hg_bnd i)) k
    have h3 : cfg.p * (padPoly cfg.padM (2 * cfg.d + 1)).coeff k ≤ cfg.p * cfg.padM :=
      Nat.mul_le_mul_left cfg.p (coeff_padPoly_le _ _ _)
    have h4 := hv.hlhs_bnd
    have h0b := Nat.zero_le (2 ^ cfg.polyBits)
    linarith
  have hR_bnd : ∀ k, R.coeff k < 2 ^ cfg.w := by
    intro k
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 : (1 : Polynomial ℕ).coeff k ≤ 1 := by
      rw [Polynomial.coeff_one]; split_ifs <;> omega
    have h2 : cfg.p * (cfg.carryNatP c).coeff k ≤ cfg.p * 2 ^ cfg.carryBits :=
      Nat.mul_le_mul_left cfg.p (Nat.le_of_lt (hc_bnd k))
    have h3 := hv.hrhs_bnd
    have h0a := Nat.zero_le ((cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2)
    have h0b := Nat.zero_le (2 ^ cfg.polyBits)
    linarith
  have hev : L.eval (2 ^ cfg.w) = R.eval (2 ^ cfg.w) := by
    simp only [L, R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, hu_ev, hf_ev, hv_ev, hg_ev, hc_ev, eval_padPoly]
    rw [← mul_assoc, ← hv.hpad]
    exact heq
  have hpoly : L = R := natPoly_eq_of_eval_eq (Nat.two_pow_pos cfg.w) hL_bnd hR_bnd hev
  have hmap := congr_arg (Polynomial.map (Nat.castRingHom (ZMod cfg.p))) hpoly
  simp only [L, R, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    map_C_p_eq_zero, zero_mul, add_zero] at hmap
  exact hmap

/-- Immediate `IsCoprime` consequence of `checkBezoutOne`. -/
theorem isCoprime_of_checkBezoutOne {cfg : KroneckerCfg} (hv : ValidProps cfg)
    {f g u v c : ℕ} (hchk : cfg.checkBezoutOne f g u v c = true) :
    IsCoprime (cfg.zmodP f) (cfg.zmodP g) :=
  ⟨cfg.zmodP u, cfg.zmodP v, checkBezoutOne_sound hv hchk⟩

/-- Exact binary-powering steps in `(ZMod p)[X]` via `checkMulEq` (no modulus). -/
inductive ExactPowStep
  | sq (next c : ℕ) : ExactPowStep
  | mul (next c : ℕ) : ExactPowStep

/-- Exact binary-powering verifier in `(ZMod p)[X]`. -/
def checkExactPow (cfg : KroneckerCfg) (base : ℕ) :
    ℕ → ℕ → List ExactPowStep → Option (ℕ × ℕ)
  | cur, e, [] => some (cur, e)
  | cur, e, ExactPowStep.sq next c :: rest =>
    if cfg.checkMulEq cur cur next c then
      cfg.checkExactPow base next (2 * e) rest
    else none
  | cur, e, ExactPowStep.mul next c :: rest =>
    if cfg.checkMulEq cur base next c then
      cfg.checkExactPow base next (e + 1) rest
    else none

theorem checkExactPow_sound {cfg : KroneckerCfg} (hv : ValidProps cfg) (base : ℕ) :
    ∀ (steps : List ExactPowStep) (cur e res eFin : ℕ),
      cfg.zmodP cur = (cfg.zmodP base) ^ e →
      cfg.checkExactPow base cur e steps = some (res, eFin) →
      cfg.zmodP res = (cfg.zmodP base) ^ eFin := by
  intro steps
  induction steps with
  | nil =>
    intro cur e res eFin hcur hchk
    simp only [checkExactPow, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact hcur
  | cons st rest ih =>
    intro cur e res eFin hcur hchk
    cases st with
    | sq next c =>
      simp only [checkExactPow] at hchk
      split at hchk
      · rename_i hmul
        have heq := (checkMulEq_sound hv hmul).2
        have hnxt : cfg.zmodP next = (cfg.zmodP base) ^ (2 * e) := by
          rw [← heq, hcur, ← pow_add, two_mul]
        exact ih next (2 * e) res eFin hnxt hchk
      · simp at hchk
    | mul next c =>
      simp only [checkExactPow] at hchk
      split at hchk
      · rename_i hmul
        have heq := (checkMulEq_sound hv hmul).2
        have hnxt : cfg.zmodP next = (cfg.zmodP base) ^ (e + 1) := by
          rw [← heq, hcur, pow_succ]
        exact ih next (e + 1) res eFin hnxt hchk
      · simp at hchk

/-- Check that `f` is monic of exact degree `cfg.d` over `ZMod cfg.p`. -/
def checkMonicDeg (cfg : KroneckerCfg) (f : ℕ) : Bool :=
  cfg.polyOk f && (f / (2 ^ cfg.w) ^ cfg.d == 1)

theorem checkMonicDeg_sound {cfg : KroneckerCfg} (hv : ValidProps cfg)
    [hp : Fact cfg.p.Prime] {f : ℕ} (hchk : cfg.checkMonicDeg f = true) :
    cfg.polyOk f = true ∧ (cfg.zmodP f).Monic ∧ (cfg.zmodP f).natDegree = cfg.d := by
  unfold checkMonicDeg at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hf, hdiv⟩
  refine ⟨hf, ?_⟩
  have ⟨_, _, hdeg0, _⟩ := polyOk_props hv hf
  have hcoeff_d : (cfg.zmodP f).coeff cfg.d = 1 := by
    rw [zmodP_eq_map_natP, Polynomial.coeff_map, natP, coeff_decodeNatPoly,
      if_pos (Nat.lt_succ_self cfg.d), hdiv]
    have hB : 1 < 2 ^ cfg.w := Nat.one_lt_two_pow (by have := hv.hpb_pos; have := hv.hpb_le; omega)
    rw [Nat.mod_eq_of_lt hB]
    simp
  have hcoeff_gt : ∀ k > cfg.d, (cfg.zmodP f).coeff k = 0 := by
    intro k hk
    rw [zmodP_eq_map_natP, Polynomial.coeff_map, hdeg0 k hk]
    simp
  have hnatDeg : (cfg.zmodP f).natDegree = cfg.d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => hcoeff_gt k hk)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff_d]
      exact one_ne_zero
  refine ⟨?_, hnatDeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnatDeg, hcoeff_d]

/-- Chain exact multiplications to certify `c * ∏ f_i = target` in `(ZMod p)[X]`. -/
def checkFactorChain (cfg : KroneckerCfg) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | acc, [], target => acc == target
  | acc, (fac, next, carry) :: rest, target =>
    cfg.checkMulEq acc fac next carry && cfg.checkFactorChain next rest target

theorem checkFactorChain_sound {cfg : KroneckerCfg} (hv : ValidProps cfg) :
    ∀ (acc : ℕ) (steps : List (ℕ × ℕ × ℕ)) (target : ℕ),
      cfg.checkFactorChain acc steps target = true →
      cfg.zmodP acc * (steps.map (fun s => cfg.zmodP s.1)).prod = cfg.zmodP target := by
  intro acc steps
  induction steps generalizing acc with
  | nil =>
    intro target h
    simp only [checkFactorChain, beq_iff_eq] at h
    subst h
    simp
  | cons s rest ih =>
    rcases s with ⟨fac, next, carry⟩
    intro target h
    simp only [checkFactorChain, Bool.and_eq_true] at h
    have ⟨_, hmul⟩ := checkMulEq_sound hv h.1
    have hrest := ih next target h.2
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, hmul, hrest]

/-- Constant scalar decoding: `cfg.zmodP c = Polynomial.C (c : ZMod cfg.p)` when `c < 2^cfg.w`. -/
lemma zmodP_const {cfg : KroneckerCfg} {c : ℕ} (hc : c < 2 ^ cfg.w) :
    cfg.zmodP c = Polynomial.C (c : ZMod cfg.p) := by
  have hnat : cfg.natP c = Polynomial.C c := by
    apply natPoly_eq_of_eval_eq (Nat.two_pow_pos cfg.w)
      (coeff_decodeNatPoly_lt (Nat.two_pow_pos cfg.w) _ _)
    · intro k
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hc
      · exact Nat.two_pow_pos cfg.w
    · have hlt : c < (2 ^ cfg.w) ^ (cfg.d + 1) := by
        calc c < 2 ^ cfg.w := hc
          _ = (2 ^ cfg.w) ^ 1 := (pow_one _).symm
          _ ≤ (2 ^ cfg.w) ^ (cfg.d + 1) := Nat.pow_le_pow_right (Nat.two_pow_pos cfg.w) (by omega)
      change (decodeNatPoly (2 ^ cfg.w) (cfg.d + 1) c).eval (2 ^ cfg.w) = _
      rw [eval_decodeNatPoly hlt, Polynomial.eval_C]
  rw [zmodP_eq_map_natP, hnat, Polynomial.map_C]
  rfl

/-- Transfer `zmodP` across two configs with identical `p` and `w` and `cfg₁.d ≤ cfg₂.d`. -/
theorem zmodP_eq_of_le_deg {cfg₁ cfg₂ : KroneckerCfg}
    (hp : cfg₁.p = cfg₂.p) (hw : cfg₁.w = cfg₂.w) (hd : cfg₁.d ≤ cfg₂.d)
    (hv₁ : cfg₁.isValid = true) {x : ℕ} (hx : cfg₁.polyOk x = true) :
    cfg₁.zmodP x = hp ▸ cfg₂.zmodP x := by
  cases cfg₁; cases cfg₂
  simp only at hp hw hd
  subst hp; subst hw
  have hv := validProps_of_isValid hv₁
  have ⟨hlt, _, _, _⟩ := polyOk_props hv hx
  exact decodePoly_eq_of_le (Nat.two_pow_pos _) (Nat.succ_le_succ hd) hlt

/-! ## Part 5: Frobenius Binary Powering and Brent-Kung Modular Composition -/

inductive PowStep
  | sq (q r c : ℕ) : PowStep
  | mulX (q r c : ℕ) : PowStep

def checkPowSteps (cfg : KroneckerCfg) (f : ℕ) : ℕ → ℕ → List PowStep → Option (ℕ × ℕ)
  | cur, e, [] => some (cur, e)
  | cur, e, PowStep.sq q r c :: rest =>
    if cfg.checkMulMod f cur cur q r c then
      cfg.checkPowSteps f r (2 * e) rest
    else none
  | cur, e, PowStep.mulX q r c :: rest =>
    if cfg.checkMulMod f cur (2 ^ cfg.w) q r c then
      cfg.checkPowSteps f r (e + 1) rest
    else none

theorem checkPowSteps_sound {cfg : KroneckerCfg} (hv : ValidProps cfg)
    {f : ℕ} (hf : cfg.polyOk f = true) :
    ∀ (steps : List PowStep) (cur e res eFinal : ℕ),
      cfg.polyOk cur = true →
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP cur) =
        (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ e →
      cfg.checkPowSteps f cur e steps = some (res, eFinal) →
      cfg.polyOk res = true ∧
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP res) =
          (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ eFinal := by
  intro steps
  induction steps with
  | nil =>
    intro cur e res eFinal hcur hcong hchk
    simp only [checkPowSteps, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact ⟨hcur, hcong⟩
  | cons st rest ih =>
    intro cur e res eFinal hcur hcong hchk
    cases st with
    | sq q r c =>
      simp only [checkPowSteps] at hchk
      split at hchk
      · rename_i hmul
        have ⟨hr, heq⟩ := checkMulMod_sound hv hf hcur hcur hmul
        have hr_cong : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP r) =
            (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ (2 * e) := by
          have hmk := congr_arg (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})) heq
          have hf0 : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP f) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          simp only [map_mul, map_add, hf0, mul_zero, zero_add] at hmk
          rw [← hmk, hcong, ← pow_add, two_mul]
        exact ih r (2 * e) res eFinal hr hr_cong hchk
      · simp at hchk
    | mulX q r c =>
      simp only [checkPowSteps] at hchk
      split at hchk
      · rename_i hmul
        have ⟨hr, heq⟩ := checkMulMod_sound hv hf hcur (polyOk_base hv) hmul
        have hr_cong : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP r) =
            (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ (e + 1) := by
          have hmk := congr_arg (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})) heq
          have hf0 : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP f) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          simp only [map_mul, map_add, hf0, mul_zero, zero_add, zmodP_base hv] at hmk
          rw [← hmk, hcong, pow_succ]
        exact ih r (e + 1) res eFinal hr hr_cong hchk
      · simp at hchk

def buildBabyAux (cfg : KroneckerCfg) (f g : ℕ) :
    ℕ → List ℕ → List (ℕ × ℕ × ℕ) → Option (List ℕ × ℕ)
  | cur, revAcc, [] => some (revAcc.reverse, cur)
  | cur, revAcc, (q, r, c) :: rest =>
    if cfg.checkMulMod f cur g q r c then
      cfg.buildBabyAux f g r (cur :: revAcc) rest
    else none

def buildBaby (cfg : KroneckerCfg) (f g : ℕ) (steps : List (ℕ × ℕ × ℕ)) :
    Option (List ℕ × ℕ) :=
  if Nat.ble (steps.length + 1) (cfg.d + 1) then
    cfg.buildBabyAux f g g [1] steps
  else none

lemma buildBabyAux_sound {cfg : KroneckerCfg} (hv : ValidProps cfg)
    {f g : ℕ} (hf : cfg.polyOk f = true) (hg : cfg.polyOk g = true) :
    ∀ (steps : List (ℕ × ℕ × ℕ)) (cur : ℕ) (revAcc : List ℕ) (Gs : List ℕ) (Gm : ℕ),
      cfg.polyOk cur = true →
      (∀ (j : ℕ) (hj : j < revAcc.length),
        cfg.polyOk (revAcc.reverse[j]'(by simp [hj])) = true ∧
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})
            (cfg.zmodP (revAcc.reverse[j]'(by simp [hj]))) =
          (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ j) →
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP cur) =
        (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ revAcc.length →
      cfg.buildBabyAux f g cur revAcc steps = some (Gs, Gm) →
      Gs.length = revAcc.length + steps.length ∧
      cfg.polyOk Gm = true ∧
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm) =
        (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ Gs.length ∧
      (∀ (j : ℕ) (hj : j < Gs.length),
        cfg.polyOk (Gs[j]'hj) = true ∧
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP (Gs[j]'hj)) =
          (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ j) := by
  intro steps
  induction steps with
  | nil =>
    intro cur revAcc Gs Gm hcur hrev hcur_pow hchk
    simp only [buildBabyAux, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    refine ⟨by simp, hcur, by simpa using hcur_pow, fun j hj => hrev j (by simpa using hj)⟩
  | cons st rest ih =>
    rcases st with ⟨q, r, c⟩
    intro cur revAcc Gs Gm hcur hrev hcur_pow hchk
    simp only [buildBabyAux] at hchk
    split at hchk
    · rename_i hmul
      have ⟨hr, heq⟩ := checkMulMod_sound hv hf hcur hg hmul
      have hr_pow : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP r) =
          (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ (cur :: revAcc).length := by
        have hmk := congr_arg (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})) heq
        have hf0 : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP f) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        simp only [map_mul, map_add, hf0, mul_zero, zero_add] at hmk
        rw [← hmk, hcur_pow, List.length_cons, pow_succ]
      have hrev' : ∀ (j : ℕ) (hj : j < (cur :: revAcc).length),
          cfg.polyOk ((cur :: revAcc).reverse[j]'(by simp only [List.length_reverse]; exact hj)) = true ∧
          Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})
              (cfg.zmodP ((cur :: revAcc).reverse[j]'(by simp only [List.length_reverse]; exact hj))) =
            (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ j := by
        intro j hj
        have hj' : j < revAcc.length + 1 := by simpa [List.length_cons] using hj
        by_cases hlt : j < revAcc.length
        · have hidx : (cur :: revAcc).reverse[j]'(by simp only [List.length_reverse]; exact hj) =
              revAcc.reverse[j]'(by simp only [List.length_reverse]; exact hlt) := by
            simp only [List.reverse_cons]
            exact List.getElem_append_left (by simp [hlt])
          rw [hidx]
          exact hrev j hlt
        · have hj_eq : j = revAcc.length := by omega
          subst hj_eq
          have hidx : (cur :: revAcc).reverse[revAcc.length]'(by simp) = cur := by
            simp only [List.reverse_cons]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hidx]
          exact ⟨hcur, hcur_pow⟩
      have hres := ih r (cur :: revAcc) Gs Gm hr hrev' hr_pow hchk
      refine ⟨by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
        hres.2⟩
    · simp at hchk

/-- Compute packed linear combination `∑_{j} h_j * G_j` while scanning `h` base `B`,
    returning `(sumNat, h_remaining)`. -/
def linCombChunk (B : ℕ) : List ℕ → ℕ → ℕ → (ℕ × ℕ)
  | [], h, acc => (acc, h)
  | g :: gs, h, acc => linCombChunk B gs (h / B) (acc + (h % B) * g)

/-- Corresponding `ℕ[X]` polynomial linear combination `∑_{j} h_j * natP G_j`. -/
noncomputable def linCombPoly (cfg : KroneckerCfg) : List ℕ → ℕ → Polynomial ℕ
  | [], _ => 0
  | g :: gs, h =>
    Polynomial.C (h % 2 ^ cfg.w) * cfg.natP g + linCombPoly cfg gs (h / 2 ^ cfg.w)

lemma linCombChunk_eq_eval {cfg : KroneckerCfg} (hv : ValidProps cfg) :
    ∀ (gs : List ℕ) (h acc : ℕ),
      (∀ g ∈ gs, cfg.polyOk g = true) →
      (linCombChunk (2 ^ cfg.w) gs h acc).1 =
        acc + (linCombPoly cfg gs h).eval (2 ^ cfg.w) ∧
      (linCombChunk (2 ^ cfg.w) gs h acc).2 = h / (2 ^ cfg.w) ^ gs.length := by
  intro gs
  induction gs with
  | nil =>
    intro h acc _
    simp [linCombChunk, linCombPoly]
  | cons g gs ih =>
    intro h acc hgs
    have hg : cfg.polyOk g = true := hgs g (by simp)
    have hgs' : ∀ x ∈ gs, cfg.polyOk x = true := fun x hx => hgs x (by simp [hx])
    have ⟨_, _, _, hg_ev⟩ := polyOk_props hv hg
    have ⟨h1, h2⟩ := ih (h / 2 ^ cfg.w) (acc + (h % 2 ^ cfg.w) * g) hgs'
    constructor
    · simp only [linCombChunk, linCombPoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, hg_ev]
      rw [h1]
      ring
    · simp only [linCombChunk, List.length_cons]
      rw [h2, Nat.div_div_eq_div_mul, ← pow_succ']

lemma coeff_linCombPoly_lt {cfg : KroneckerCfg} (hv : ValidProps cfg) :
    ∀ (gs : List ℕ) (h : ℕ),
      (∀ g ∈ gs, cfg.polyOk g = true) →
      (∀ j < gs.length, (h / (2 ^ cfg.w) ^ j) % 2 ^ cfg.w < 2 ^ cfg.polyBits) →
      ∀ k, (linCombPoly cfg gs h).coeff k ≤ gs.length * (2 ^ cfg.polyBits) ^ 2 := by
  intro gs
  induction gs with
  | nil =>
    intro h _ _ k
    simp [linCombPoly]
  | cons g gs ih =>
    intro h hgs hh k
    have hg : cfg.polyOk g = true := hgs g (by simp)
    have hgs' : ∀ x ∈ gs, cfg.polyOk x = true := fun x hx => hgs x (by simp [hx])
    have ⟨_, hg_bnd, _, _⟩ := polyOk_props hv hg
    have hh0 : h % 2 ^ cfg.w < 2 ^ cfg.polyBits := by
      have := hh 0 (by simp); simpa using this
    have hh' : ∀ j < gs.length, ((h / 2 ^ cfg.w) / (2 ^ cfg.w) ^ j) % 2 ^ cfg.w < 2 ^ cfg.polyBits := by
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hh (j + 1) (Nat.succ_lt_succ hj)
    have hrest := ih (h / 2 ^ cfg.w) hgs' hh' k
    simp only [linCombPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, List.length_cons]
    have hmul : (h % 2 ^ cfg.w) * (cfg.natP g).coeff k ≤ (2 ^ cfg.polyBits) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (Nat.le_of_lt hh0) (Nat.le_of_lt (hg_bnd k))
    have hadd : (gs.length + 1) * (2 ^ cfg.polyBits) ^ 2 =
        (2 ^ cfg.polyBits) ^ 2 + gs.length * (2 ^ cfg.polyBits) ^ 2 := by ring
    omega

def verifyChunks (cfg : KroneckerCfg) (Gs : List ℕ) :
    ℕ → List (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | h, [], revPs => if h == 0 then some revPs else none
  | h, (P_i, c_i) :: rest, revPs =>
    let (lc, hNext) := linCombChunk (2 ^ cfg.w) Gs h 0
    if cfg.polyOk P_i && cfg.linCarryOk c_i && (lc == P_i + cfg.p * c_i) then
      cfg.verifyChunks Gs hNext rest (P_i :: revPs)
    else none

def verifyHorner (cfg : KroneckerCfg) (f Gm : ℕ) :
    ℕ → List ℕ → List (ℕ × ℕ × ℕ) → Option ℕ
  | acc, [], [] => some acc
  | acc, P_i :: restP, (q, next, c) :: restH =>
    if cfg.checkMulAddMod f acc Gm P_i q next c then
      cfg.verifyHorner f Gm next restP restH
    else none
  | _, _, _ => none

def verifyComp (cfg : KroneckerCfg) (f h : ℕ) (Gs : List ℕ) (Gm : ℕ)
    (chunks : List (ℕ × ℕ)) (horner : List (ℕ × ℕ × ℕ)) : Option ℕ :=
  match cfg.verifyChunks Gs h chunks [] with
  | some (P_top :: P_rest) => cfg.verifyHorner f Gm P_top P_rest horner
  | _ => none

lemma aeval_linCombPoly {cfg : KroneckerCfg} [hp : Fact cfg.p.Prime] {f : ℕ}
    (y : (Polynomial (ZMod cfg.p)) ⧸ Ideal.span {cfg.zmodP f}) :
    ∀ (gs : List ℕ) (h offset : ℕ),
      (∀ (j : ℕ) (hj : j < gs.length),
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP (gs[j]'hj)) = y ^ (offset + j)) →
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})
          ((linCombPoly cfg gs h).map (Nat.castRingHom (ZMod cfg.p))) =
        y ^ offset *
          Polynomial.aeval y (decodePoly cfg.p (2 ^ cfg.w) gs.length h) := by
  intro gs
  induction gs with
  | nil =>
    intro h offset _
    simp [linCombPoly, decodePoly, unpack, toPoly, listToNatPoly]
  | cons g₀ gs ih =>
    intro h offset hpow
    have h0 : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g₀) = y ^ offset := by
      have := hpow 0 (Nat.succ_pos gs.length)
      simpa using this
    have hrest : ∀ (j : ℕ) (hj : j < gs.length),
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP (gs[j]'hj)) =
          y ^ ((offset + 1) + j) := by
      intro j hj
      have h1 := hpow (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
    have ih_eq := ih (h / 2 ^ cfg.w) (offset + 1) hrest
    simp only [linCombPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      map_add, map_mul]
    change Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (Polynomial.C ((h % 2 ^ cfg.w : ℕ) : ZMod cfg.p)) *
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g₀) +
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})
          ((linCombPoly cfg gs (h / 2 ^ cfg.w)).map (Nat.castRingHom (ZMod cfg.p))) = _
    rw [h0, ih_eq]
    simp only [decodePoly, List.length_cons, unpack, toPoly_cons, map_add, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X]
    have hC : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})
        (Polynomial.C ((h % 2 ^ cfg.w : ℕ) : ZMod cfg.p)) =
        algebraMap (ZMod cfg.p) ((Polynomial (ZMod cfg.p)) ⧸ Ideal.span {cfg.zmodP f})
          ((h % 2 ^ cfg.w : ℕ) : ZMod cfg.p) := rfl
    rw [hC, pow_succ]
    ring

lemma verifyChunks_sound {cfg : KroneckerCfg} (hv : ValidProps cfg) [hp : Fact cfg.p.Prime]
    {f g : ℕ} {Gs : List ℕ}
    (hGs_len : Gs.length ≤ cfg.d + 1)
    (hGs_ok : ∀ (j : ℕ) (hj : j < Gs.length),
      cfg.polyOk (Gs[j]'hj) = true ∧
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP (Gs[j]'hj)) =
        (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ j) :
    ∀ (chunks : List (ℕ × ℕ)) (h : ℕ) (revPs outPs : List ℕ),
      (∀ k, (h / (2 ^ cfg.w) ^ k) % 2 ^ cfg.w < 2 ^ cfg.polyBits) →
      cfg.verifyChunks Gs h chunks revPs = some outPs →
      h / (2 ^ cfg.w) ^ (Gs.length * chunks.length) = 0 ∧
      outPs.length = revPs.length + chunks.length ∧
      (∀ P ∈ outPs.take chunks.length, cfg.polyOk P = true) ∧
      outPs.drop chunks.length = revPs ∧
      (∀ (idx : ℕ), idx < chunks.length →
        let P := (outPs.take chunks.length).reverse.getD idx 0
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP P) =
          Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g))
            (decodePoly cfg.p (2 ^ cfg.w) Gs.length (h / (2 ^ cfg.w) ^ (Gs.length * idx)))) := by
  intro chunks
  induction chunks with
  | nil =>
    intro h revPs outPs _ hchk
    simp only [verifyChunks] at hchk
    split at hchk
    · rename_i hh0
      simp only [beq_iff_eq] at hh0
      simp only [Option.some.injEq] at hchk
      subst hh0; subst hchk
      refine ⟨by simp, by simp, by simp, by simp, fun idx hidx => by simp at hidx⟩
    · simp at hchk
  | cons ch rest ih =>
    rcases ch with ⟨P_i, c_i⟩
    intro h revPs outPs hh_bnd hchk
    simp only [verifyChunks] at hchk
    have hGs_mem : ∀ x ∈ Gs, cfg.polyOk x = true := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      exact (hGs_ok j hj).1
    have hlc_spec := linCombChunk_eq_eval hv Gs h 0 hGs_mem
    set lc := (linCombChunk (2 ^ cfg.w) Gs h 0).1
    set hNext := (linCombChunk (2 ^ cfg.w) Gs h 0).2
    have hlc_eq : lc = (linCombPoly cfg Gs h).eval (2 ^ cfg.w) := by
      simpa [lc] using hlc_spec.1
    have hhNext_eq : hNext = h / (2 ^ cfg.w) ^ Gs.length := hlc_spec.2
    split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hP_ok, hc_ok⟩, heq_lc⟩
      have hP_zmod : cfg.zmodP P_i = (linCombPoly cfg Gs h).map (Nat.castRingHom (ZMod cfg.p)) := by
        have ⟨_, hP_bnd, _, hP_ev⟩ := polyOk_props hv hP_ok
        have ⟨_, hc_bnd, hc_ev⟩ := linCarryOk_props hv hc_ok
        set L : Polynomial ℕ := linCombPoly cfg Gs h
        set R : Polynomial ℕ := cfg.natP P_i + Polynomial.C cfg.p * cfg.natP c_i
        have hL_bnd : ∀ k, L.coeff k < 2 ^ cfg.w := by
          intro k
          dsimp only [L]
          have h1 := coeff_linCombPoly_lt hv Gs h hGs_mem (fun j _ => hh_bnd j) k
          have h2 : Gs.length * (2 ^ cfg.polyBits) ^ 2 ≤ (cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2 :=
            Nat.mul_le_mul_right _ hGs_len
          have h3 := hv.hlhs_bnd
          have h0a := Nat.zero_le ((cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2)
          have h0b := Nat.zero_le (2 ^ cfg.polyBits)
          have h0c := Nat.zero_le (cfg.p * cfg.padM)
          linarith
        have hR_bnd : ∀ k, R.coeff k < 2 ^ cfg.w := by
          intro k
          simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul]
          have h1 := hP_bnd k
          have h2 : cfg.p * (cfg.natP c_i).coeff k ≤ cfg.p * 2 ^ cfg.carryBits :=
            Nat.mul_le_mul_left cfg.p (Nat.le_of_lt (hc_bnd k))
          have h3 := hv.hrhs_bnd
          have h0a := Nat.zero_le ((cfg.d + 1) * (2 ^ cfg.polyBits) ^ 2)
          linarith
        have hev : L.eval (2 ^ cfg.w) = R.eval (2 ^ cfg.w) := by
          simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hP_ev, hc_ev]
          rw [← hlc_eq]; exact heq_lc
        have hpoly := natPoly_eq_of_eval_eq (Nat.two_pow_pos cfg.w) hL_bnd hR_bnd hev
        have hmap := congr_arg (Polynomial.map (Nat.castRingHom (ZMod cfg.p))) hpoly
        simp only [R, Polynomial.map_add, Polynomial.map_mul, map_C_p_eq_zero, zero_mul, add_zero] at hmap
        exact hmap.symm
      have hP_aeval : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP P_i) =
          Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g))
            (decodePoly cfg.p (2 ^ cfg.w) Gs.length h) := by
        rw [hP_zmod]
        have h1 := aeval_linCombPoly (cfg := cfg) (f := f)
          (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) Gs h 0
          (fun j hj => by simpa using (hGs_ok j hj).2)
        simpa using h1
      have hhNext_bnd : ∀ k, (hNext / (2 ^ cfg.w) ^ k) % 2 ^ cfg.w < 2 ^ cfg.polyBits := by
        intro k
        rw [hhNext_eq, Nat.div_div_eq_div_mul, ← pow_add]
        exact hh_bnd (Gs.length + k)
      have hrec := ih hNext (P_i :: revPs) outPs hhNext_bnd hchk
      rcases hrec with ⟨hzero, hlen, htake_ok, hdrop, hidx_spec⟩
      have hzero' : h / (2 ^ cfg.w) ^ (Gs.length * (rest.length + 1)) = 0 := by
        rw [hhNext_eq, Nat.div_div_eq_div_mul, ← pow_add] at hzero
        rwa [Nat.mul_succ, Nat.add_comm]
      have hlen' : outPs.length = revPs.length + (rest.length + 1) := by
        simp only [List.length_cons] at hlen; omega
      have htake_split : outPs.take (rest.length + 1) = outPs.take rest.length ++ [P_i] := by
        have hlen_ge : rest.length < outPs.length := by omega
        have hget : outPs[rest.length]'hlen_ge = P_i := by
          have := congr_arg List.head? hdrop
          rw [List.head?_drop, List.getElem?_eq_getElem hlen_ge] at this
          simpa using this
        rw [List.take_add_one, List.getElem?_eq_getElem hlen_ge, Option.toList_some, hget]
      refine ⟨hzero', hlen', ?_, ?_, ?_⟩
      · intro P hP
        simp only [List.length_cons] at hP
        rw [htake_split, List.mem_append, List.mem_singleton] at hP
        rcases hP with hP | rfl
        · exact htake_ok P hP
        · exact hP_ok
      · simp only [List.length_cons]
        rw [List.drop_add_one_eq_tail_drop, hdrop]; rfl
      · intro idx hidx
        simp only [List.length_cons] at hidx ⊢
        have hrev_split : (outPs.take (rest.length + 1)).reverse =
            P_i :: (outPs.take rest.length).reverse := by
          rw [htake_split, List.reverse_append]; simp
        cases idx with
        | zero =>
          simp only [hrev_split, List.getD_cons_zero, Nat.mul_zero, pow_zero, Nat.div_one]
          exact hP_aeval
        | succ idx =>
          have hidx' : idx < rest.length := Nat.lt_of_succ_lt_succ hidx
          have h1 := hidx_spec idx hidx'
          simp only [hrev_split, List.getD_cons_succ]
          rw [hhNext_eq, Nat.div_div_eq_div_mul, ← pow_add] at h1
          have hexp : Gs.length + Gs.length * idx = Gs.length * (idx + 1) := by ring
          rw [hexp] at h1
          exact h1
    · simp at hchk

lemma verifyHorner_sound {cfg : KroneckerCfg} (hv : ValidProps cfg) [hp : Fact cfg.p.Prime]
    {f Gm : ℕ} (hf : cfg.polyOk f = true) (hGm : cfg.polyOk Gm = true) :
    ∀ (restP : List ℕ) (horner : List (ℕ × ℕ × ℕ)) (acc res : ℕ),
      cfg.polyOk acc = true →
      (∀ P ∈ restP, cfg.polyOk P = true) →
      cfg.verifyHorner f Gm acc restP horner = some res →
      cfg.polyOk res = true ∧
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP res) =
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP acc) *
          (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm)) ^ restP.length +
        ∑ i : Fin restP.length,
          Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP (restP[i.1]'i.2)) *
            (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm)) ^ (restP.length - 1 - i.1) := by
  intro restP
  induction restP with
  | nil =>
    intro horner acc res hacc _ hchk
    cases horner with
    | nil =>
      simp only [verifyHorner, Option.some.injEq] at hchk
      subst hchk
      simp [hacc]
    | cons _ _ => simp [verifyHorner] at hchk
  | cons P_i restP ih =>
    intro horner acc res hacc hrest_ok hchk
    cases horner with
    | nil => simp [verifyHorner] at hchk
    | cons hst restH =>
      rcases hst with ⟨q, next, c⟩
      simp only [verifyHorner] at hchk
      split at hchk
      · rename_i hstep
        have hP_ok : cfg.polyOk P_i = true := hrest_ok P_i (by simp)
        have hrest_ok' : ∀ P ∈ restP, cfg.polyOk P = true := fun P hP => hrest_ok P (by simp [hP])
        have ⟨hnext_ok, heq⟩ := checkMulAddMod_sound hv hf hacc hGm hP_ok hstep
        have hmk_next : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP next) =
            Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP acc) *
              Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm) +
            Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP P_i) := by
          have hmk := congr_arg (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})) heq
          have hf0 : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP f) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          simp only [map_mul, map_add, hf0, mul_zero, zero_add] at hmk
          exact hmk.symm
        have ⟨hres_ok, hres_eq⟩ := ih restH next res hnext_ok hrest_ok' hchk
        refine ⟨hres_ok, ?_⟩
        rw [hres_eq, hmk_next]
        have hsum_split :
            ∑ i : Fin (restP.length + 1),
              Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP ((P_i :: restP)[i.1]'i.2)) *
                (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm)) ^ (restP.length + 1 - 1 - i.1) =
            Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP P_i) *
              (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm)) ^ restP.length +
            ∑ i : Fin restP.length,
              Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP (restP[i.1]'i.2)) *
                (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm)) ^ (restP.length - 1 - i.1) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
            List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          congr 2
          omega
        change _ = Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP acc) *
            (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm)) ^ (restP.length + 1) +
            ∑ i : Fin (restP.length + 1),
              Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP ((P_i :: restP)[i.1]'i.2)) *
                (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm)) ^ (restP.length + 1 - 1 - i.1)
        rw [hsum_split, pow_succ']
        ring
      · simp at hchk

/-- **Brent-Kung Composition Soundness:**
    If `π h = x^(p^a)` and `(Gs, Gm)` is a verified baby table for `g` with `π g = x^(p^b)`,
    then `verifyComp` certifies `π res = x^(p^(a + b))`! -/
theorem verifyComp_sound {cfg : KroneckerCfg} (hv : ValidProps cfg) [hp : Fact cfg.p.Prime]
    {f h g : ℕ} {Gs : List ℕ} {Gm a b res : ℕ}
    {chunks : List (ℕ × ℕ)} {horner : List (ℕ × ℕ × ℕ)}
    (hf : cfg.polyOk f = true) (hh : cfg.polyOk h = true)
    (hGs_len : Gs.length ≤ cfg.d + 1)
    (hGm_ok : cfg.polyOk Gm = true)
    (hGm_pow : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP Gm) =
      (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ Gs.length)
    (hGs_ok : ∀ (j : ℕ) (hj : j < Gs.length),
      cfg.polyOk (Gs[j]'hj) = true ∧
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP (Gs[j]'hj)) =
        (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ j)
    (hh_frob : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP h) =
      (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ (cfg.p ^ a))
    (hg_frob : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g) =
      (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ (cfg.p ^ b))
    (hchk : cfg.verifyComp f h Gs Gm chunks horner = some res) :
    cfg.polyOk res = true ∧
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP res) =
        (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ (cfg.p ^ (a + b)) := by
  unfold verifyComp at hchk
  cases hvc : cfg.verifyChunks Gs h chunks [] with
  | none => rw [hvc] at hchk; simp at hchk
  | some outPs =>
    rw [hvc] at hchk
    cases outPs with
    | nil => simp at hchk
    | cons P_top P_rest =>
      dsimp only at hchk
      have ⟨hh_lt, hh_coeff, _, _⟩ := polyOk_props hv hh
      have hh_dig : ∀ k, (h / (2 ^ cfg.w) ^ k) % 2 ^ cfg.w < 2 ^ cfg.polyBits := by
        intro k
        by_cases hk : k < cfg.d + 1
        · have hc := hh_coeff k
          rw [natP, coeff_decodeNatPoly, if_pos hk] at hc
          exact hc
        · have hge : cfg.d + 1 ≤ k := Nat.le_of_not_lt hk
          have hpow_le : (2 ^ cfg.w) ^ (cfg.d + 1) ≤ (2 ^ cfg.w) ^ k :=
            Nat.pow_le_pow_right (Nat.two_pow_pos cfg.w) hge
          rw [Nat.div_eq_of_lt (lt_of_lt_of_le hh_lt hpow_le), Nat.zero_mod]
          exact Nat.two_pow_pos _
      have ⟨hzero, hlen, htake_ok, _, hidx_spec⟩ :=
        verifyChunks_sound hv hGs_len hGs_ok chunks h [] (P_top :: P_rest) hh_dig hvc
      simp only [List.length_nil, zero_add] at hlen
      have htake_eq : (P_top :: P_rest).take chunks.length = P_top :: P_rest := by
        rw [← hlen, List.take_length]
      have hP_top_ok : cfg.polyOk P_top = true := htake_ok P_top (by rw [htake_eq]; simp)
      have hP_rest_ok : ∀ P ∈ P_rest, cfg.polyOk P = true := fun P hP =>
        htake_ok P (by rw [htake_eq]; simp [hP])
      have ⟨hres_ok, hres_eq⟩ := verifyHorner_sound hv hf hGm_ok P_rest horner P_top res
        hP_top_ok hP_rest_ok hchk
      refine ⟨hres_ok, ?_⟩
      set y := Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)
      set m := Gs.length
      set L := chunks.length
      have hL_eq : L = P_rest.length + 1 := by simpa [List.length_cons] using hlen.symm
      have hsum_all : Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP res) =
          ∑ idx : Fin L,
            Polynomial.aeval y (decodePoly cfg.p (2 ^ cfg.w) m (h / (2 ^ cfg.w) ^ (m * idx.1))) *
              y ^ (m * idx.1) := by
        rw [hres_eq, hGm_pow]
        have hrev_idx : ∀ (idx : Fin L),
            Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})
              (cfg.zmodP ((P_top :: P_rest).reverse.getD idx.1 0)) =
            Polynomial.aeval y (decodePoly cfg.p (2 ^ cfg.w) m (h / (2 ^ cfg.w) ^ (m * idx.1))) := by
          intro idx
          have h1 := hidx_spec idx.1 idx.2
          simpa [htake_eq] using h1
        have hfin : ∑ idx : Fin L,
              Polynomial.aeval y (decodePoly cfg.p (2 ^ cfg.w) m (h / (2 ^ cfg.w) ^ (m * idx.1))) *
                y ^ (m * idx.1) =
            ∑ idx : Fin (P_rest.length + 1),
              Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})
                (cfg.zmodP ((P_top :: P_rest).reverse.getD idx.1 0)) *
                y ^ (m * idx.1) := by
          refine Fintype.sum_equiv (finCongr hL_eq) _ _ fun idx => ?_
          rw [← hrev_idx idx]
          rfl
        rw [hfin, Fin.sum_univ_castSucc]
        have htop_get : (P_top :: P_rest).reverse.getD P_rest.length 0 = P_top := by
          rw [List.getD_eq_getElem _ 0 (by simp)]
          simp [List.reverse_cons]
        simp only [Fin.val_last, Fin.val_castSucc, htop_get, ← pow_mul]
        rw [add_comm]
        congr 1
        refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
        have hval_rev : (Fin.revPerm i).1 = P_rest.length - 1 - i.1 := by
          change (Fin.rev i).1 = _; simp [Fin.rev]; omega
        have hget_rev : (P_top :: P_rest).reverse.getD (Fin.revPerm i).1 0 = P_rest[i.1]'i.2 := by
          rw [hval_rev, List.getD_eq_getElem _ 0 (by simp; omega)]
          simp only [List.reverse_cons]
          rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
          congr 1; omega
        rw [hget_rev, hval_rev]
      have hcombine : ∀ (k : ℕ) (h0 : ℕ),
          Polynomial.aeval y (decodePoly cfg.p (2 ^ cfg.w) (m * k) h0) =
            ∑ idx : Fin k,
              Polynomial.aeval y (decodePoly cfg.p (2 ^ cfg.w) m (h0 / (2 ^ cfg.w) ^ (m * idx.1))) *
                y ^ (m * idx.1) := by
        intro k
        induction k with
        | zero => intro h0; simp [decodePoly, unpack, toPoly, listToNatPoly]
        | succ k ihk =>
          intro h0
          rw [Nat.mul_succ, Nat.add_comm, decodePoly_split, map_add, map_mul, map_pow,
            Polynomial.aeval_X, ihk (h0 / (2 ^ cfg.w) ^ m), Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.mul_zero, pow_zero, Nat.div_one, mul_one,
            Fin.val_succ, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro idx _
          rw [Nat.div_div_eq_div_mul, ← pow_add]
          have hexp : m + m * idx.1 = m * (idx.1 + 1) := by ring
          rw [hexp, ← hexp, pow_add]
          ring
      rw [hsum_all, ← hcombine L h]
      have hdiv_d : h / (2 ^ cfg.w) ^ (cfg.d + 1) = 0 := Nat.div_eq_of_lt hh_lt
      have hdec_eq : decodePoly cfg.p (2 ^ cfg.w) (m * L) h = cfg.zmodP h :=
        decodePoly_eq_of_div_zero (Nat.two_pow_pos cfg.w) (m * L) (cfg.d + 1) h hzero hdiv_d
      rw [hdec_eq]
      have hxy : y = (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ (cfg.p ^ b) := hg_frob
      rw [hxy, aeval_pow_p_pow_eq]
      have haev_X : Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X)
          (cfg.zmodP h) = Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP h) := by
        rw [mk_aeval_eq_mk_comp, Polynomial.comp_X]
      rw [haev_X, hh_frob, ← pow_mul, ← pow_add]

/-! ## Part 6: Frobenius DAG Program & Rabin Prime-Power Irreducibility Certificate -/

inductive FrobCmd
  | mkBaby (polyIdx : ℕ) (steps : List (ℕ × ℕ × ℕ)) : FrobCmd
  | compose (polyIdx : ℕ) (tableIdx : ℕ)
      (chunks : List (ℕ × ℕ)) (horner : List (ℕ × ℕ × ℕ)) : FrobCmd

structure FrobState where
  polys : List (ℕ × ℕ)
  tables : List (ℕ × List ℕ × ℕ)

def runFrobCmds (cfg : KroneckerCfg) (f : ℕ) : List FrobCmd → FrobState → Option FrobState
  | [], st => some st
  | FrobCmd.mkBaby pIdx steps :: rest, st =>
    match st.polys[pIdx]? with
    | some (eb, g) =>
      match cfg.buildBaby f g steps with
      | some (Gs, Gm) => cfg.runFrobCmds f rest { st with tables := (eb, Gs, Gm) :: st.tables }
      | none => none
    | none => none
  | FrobCmd.compose pIdx tIdx chunks horner :: rest, st =>
    match st.polys[pIdx]?, st.tables[tIdx]? with
    | some (ea, h), some (eb, Gs, Gm) =>
      match cfg.verifyComp f h Gs Gm chunks horner with
      | some res => cfg.runFrobCmds f rest { st with polys := (ea + eb, res) :: st.polys }
      | none => none
    | _, _ => none

def FrobStateOk (cfg : KroneckerCfg) (f : ℕ) (st : FrobState) : Prop :=
  (∀ ep ∈ st.polys,
    cfg.polyOk ep.2 = true ∧
    Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP ep.2) =
      (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ (cfg.p ^ ep.1)) ∧
  (∀ tb ∈ st.tables,
    tb.2.1.length ≤ cfg.d + 1 ∧
    cfg.polyOk tb.2.2 = true ∧
    ∃ g : ℕ,
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g) =
        (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) Polynomial.X) ^ (cfg.p ^ tb.1) ∧
      Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP tb.2.2) =
        (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ tb.2.1.length ∧
      (∀ (j : ℕ) (hj : j < tb.2.1.length),
        cfg.polyOk (tb.2.1[j]'hj) = true ∧
        Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP (tb.2.1[j]'hj)) =
          (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ j))

lemma runFrobCmds_sound {cfg : KroneckerCfg} (hv : ValidProps cfg) [hp : Fact cfg.p.Prime]
    {f : ℕ} (hf : cfg.polyOk f = true) :
    ∀ (cmds : List FrobCmd) (st st' : FrobState),
      FrobStateOk cfg f st →
      cfg.runFrobCmds f cmds st = some st' →
      FrobStateOk cfg f st' := by
  intro cmds
  induction cmds with
  | nil =>
    intro st st' hst hrun
    simp only [runFrobCmds, Option.some.injEq] at hrun
    subst hrun; exact hst
  | cons cmd rest ih =>
    intro st st' hst hrun
    cases cmd with
    | mkBaby pIdx steps =>
      simp only [runFrobCmds] at hrun
      cases hpidx : st.polys[pIdx]? with
      | none => rw [hpidx] at hrun; simp at hrun
      | some eg =>
        rcases eg with ⟨eb, g⟩
        rw [hpidx] at hrun
        dsimp only at hrun
        cases hbb : cfg.buildBaby f g steps with
        | none => rw [hbb] at hrun; simp at hrun
        | some tab =>
          rcases tab with ⟨Gs, Gm⟩
          rw [hbb] at hrun
          dsimp only at hrun
          have hmem : (eb, g) ∈ st.polys := List.mem_of_getElem? hpidx
          have ⟨hg_ok, hg_frob⟩ := hst.1 (eb, g) hmem
          unfold buildBaby at hbb
          split at hbb
          · rename_i hlen_le
            simp only [Nat.ble_eq] at hlen_le
            have hrev1 : ∀ (j : ℕ) (hj : j < ([1] : List ℕ).length),
                cfg.polyOk (([1] : List ℕ).reverse[j]'(by simp only [List.length_reverse]; exact hj)) = true ∧
                Ideal.Quotient.mk (Ideal.span {cfg.zmodP f})
                    (cfg.zmodP (([1] : List ℕ).reverse[j]'(by simp only [List.length_reverse]; exact hj))) =
                  (Ideal.Quotient.mk (Ideal.span {cfg.zmodP f}) (cfg.zmodP g)) ^ j := by
              intro j hj
              have hj0 : j = 0 := by simp at hj; omega
              subst hj0
              simp [polyOk_one hv, zmodP_one hv]
            have ⟨hGs_len, hGm_ok, hGm_pow, hGs_spec⟩ :=
              buildBabyAux_sound hv hf hg_ok steps g [1] Gs Gm hg_ok hrev1 (by simp) hbb
            have hlen_bound : Gs.length ≤ cfg.d + 1 := by
              simp only [List.length_singleton] at hGs_len
              omega
            have hst1 : FrobStateOk cfg f { st with tables := (eb, Gs, Gm) :: st.tables } := by
              refine ⟨hst.1, ?_⟩
              intro tb htb
              simp only [List.mem_cons] at htb
              rcases htb with rfl | htb
              · exact ⟨hlen_bound, hGm_ok, g, hg_frob, hGm_pow, hGs_spec⟩
              · exact hst.2 tb htb
            exact ih _ st' hst1 hrun
          · simp at hbb
    | compose pIdx tIdx chunks horner =>
      simp only [runFrobCmds] at hrun
      cases hpidx : st.polys[pIdx]? with
      | none => rw [hpidx] at hrun; simp at hrun
      | some eh =>
        rcases eh with ⟨ea, h⟩
        rw [hpidx] at hrun
        cases htidx : st.tables[tIdx]? with
        | none => rw [htidx] at hrun; simp at hrun
        | some tab =>
          rcases tab with ⟨eb, Gs, Gm⟩
          rw [htidx] at hrun
          dsimp only at hrun
          cases hvc : cfg.verifyComp f h Gs Gm chunks horner with
          | none => rw [hvc] at hrun; simp at hrun
          | some res =>
            rw [hvc] at hrun
            dsimp only at hrun
            have ⟨hh_ok, hh_frob⟩ := hst.1 (ea, h) (List.mem_of_getElem? hpidx)
            have ⟨hGs_len, hGm_ok, g, hg_frob, hGm_pow, hGs_spec⟩ :=
              hst.2 (eb, Gs, Gm) (List.mem_of_getElem? htidx)
            have ⟨hres_ok, hres_frob⟩ :=
              verifyComp_sound hv hf hh_ok hGs_len hGm_ok hGm_pow hGs_spec hh_frob hg_frob hvc
            have hst1 : FrobStateOk cfg f { st with polys := (ea + eb, res) :: st.polys } := by
              refine ⟨?_, hst.2⟩
              intro ep hep
              simp only [List.mem_cons] at hep
              rcases hep with rfl | hep
              · exact ⟨hres_ok, hres_frob⟩
              · exact hst.1 ep hep
            exact ih _ st' hst1 hrun

/-- Bézout coprimality witness for one prime divisor `q ∣ d`, pointing to `X^(p^(d/q)) mod f`
    stored at `st.polys[subIdx]`. -/
structure BezoutSubWitness where
  subIdx : ℕ
  bezU : ℕ
  bezV : ℕ
  bezC : ℕ

/-- Complete general Rabin irreducibility certificate for a monic polynomial `f ∈ (ZMod p)[X]`
    of arbitrary positive composite degree `d = ∏ q_i^{e_i}`. -/
structure GeneralRabinCert where
  powSteps : List PowStep
  frobCmds : List FrobCmd
  finalIdx : ℕ
  bezWitnesses : List BezoutSubWitness

/-- Verify aligned Bézout coprimality witnesses `gcd(X^(p^(d/q)) - X, f) = 1` for every
    prime-power factor `(q, e)` in `factors`. -/
def checkBezoutSubList (cfg : KroneckerCfg) (f : ℕ) (st : FrobState) :
    List (ℕ × ℕ) → List BezoutSubWitness → Bool
  | [], [] => true
  | (q, _) :: qrest, w :: wrest =>
    match st.polys[w.subIdx]? with
    | some (eSub, gSub) =>
      (eSub == cfg.d / q) &&
      cfg.checkBezoutSubX f gSub w.bezU w.bezV w.bezC &&
      cfg.checkBezoutSubList f st qrest wrest
    | none => false
  | _, _ => false

lemma checkBezoutSubList_sound {cfg : KroneckerCfg} (hv : ValidProps cfg) [hp : Fact cfg.p.Prime]
    {f : ℕ} (hf : cfg.polyOk f = true) {st : FrobState} (hst : FrobStateOk cfg f st) :
    ∀ (factors : List (ℕ × ℕ)) (ws : List BezoutSubWitness),
      cfg.checkBezoutSubList f st factors ws = true →
      ∀ qe ∈ factors,
        ∃ U V : Polynomial (ZMod cfg.p),
          U * (Polynomial.X ^ (cfg.p ^ (cfg.d / qe.1)) - Polynomial.X) + V * cfg.zmodP f = 1 := by
  intro factors
  induction factors with
  | nil =>
    intro ws _ qe hqe
    simp at hqe
  | cons qef qrest ih =>
    rcases qef with ⟨q, e⟩
    intro ws hchk qe hqe
    cases ws with
    | nil => simp [checkBezoutSubList] at hchk
    | cons w wrest =>
      simp only [checkBezoutSubList] at hchk
      cases hsub : st.polys[w.subIdx]? with
      | none => rw [hsub] at hchk; simp at hchk
      | some esg =>
        rcases esg with ⟨eSub, gSub⟩
        rw [hsub] at hchk
        dsimp only at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨heSub, hbez_chk⟩, hrest_chk⟩
        simp only [List.mem_cons] at hqe
        rcases hqe with rfl | hmem
        · have ⟨hgSub_ok, hsub_frob⟩ := hst.1 (eSub, gSub) (List.mem_of_getElem? hsub)
          have hbez_gSub := checkBezoutSubX_sound hv hf hgSub_ok hbez_chk
          have hsub_dvd : cfg.zmodP f ∣ (Polynomial.X ^ (cfg.p ^ (cfg.d / q)) - cfg.zmodP gSub) := by
            rw [← mk_eq_iff_dvd, map_pow]
            rw [heSub] at hsub_frob
            exact hsub_frob.symm
          rcases hsub_dvd with ⟨t, ht⟩
          refine ⟨cfg.zmodP w.bezU, cfg.zmodP w.bezV - cfg.zmodP w.bezU * t, ?_⟩
          linear_combination hbez_gSub + cfg.zmodP w.bezU * ht
        · exact ih wrest hrest_chk qe hmem

/-- Decidable kernel verifier for a `GeneralRabinCert` (arbitrary composite degree `d`,
    zero `native_decide`). -/
def checkGeneralRabinCert (cfg : KroneckerCfg) (f : ℕ) (factors : List (ℕ × ℕ))
    (cert : GeneralRabinCert) : Bool :=
  cfg.isValid &&
  cfg.checkMonicDeg f &&
  match cfg.checkPowSteps f 1 0 cert.powSteps with
  | some (g1, e1) =>
    (e1 == cfg.p) &&
    match cfg.runFrobCmds f cert.frobCmds ⟨[(1, g1)], []⟩ with
    | some st =>
      match st.polys[cert.finalIdx]? with
      | some (eFin, gFin) =>
        (eFin == cfg.d) &&
        (gFin == 2 ^ cfg.w) &&
        cfg.checkBezoutSubList f st factors cert.bezWitnesses
      | none => false
    | none => false
  | none => false

/-- Specialized prime-power Rabin irreducibility certificate for `d = q ^ k` (`q` prime, `k ≥ 1`). -/
structure RabinCert where
  powSteps : List PowStep
  frobCmds : List FrobCmd
  finalIdx : ℕ
  subIdx : ℕ
  bezU : ℕ
  bezV : ℕ
  bezC : ℕ

/-- Decidable kernel verifier for a prime-power `RabinCert`. -/
def checkRabinCert (cfg : KroneckerCfg) (f q k : ℕ) (cert : RabinCert) : Bool :=
  cfg.isValid &&
  cfg.checkMonicDeg f &&
  match cfg.checkPowSteps f 1 0 cert.powSteps with
  | some (g1, e1) =>
    (e1 == cfg.p) &&
    match cfg.runFrobCmds f cert.frobCmds ⟨[(1, g1)], []⟩ with
    | some st =>
      match st.polys[cert.finalIdx]?, st.polys[cert.subIdx]? with
      | some (eFin, gFin), some (eSub, gSub) =>
        (eFin == cfg.d) &&
        (gFin == 2 ^ cfg.w) &&
        (eSub == q ^ (k - 1)) &&
        cfg.checkBezoutSubX f gSub cert.bezU cert.bezV cert.bezC
      | _, _ => false
    | none => false
  | none => false

end KroneckerCfg

/-! ## Part 7: Pure-Algebra General Composite-Degree Rabin Irreducibility Theorem over `ZMod p` -/

lemma pow_sub_one_dvd_iff_dvd {p : ℕ} (hp : 2 ≤ p) {e d : ℕ} (he : 1 ≤ e)
    (hdvd : p ^ e - 1 ∣ p ^ d - 1) : e ∣ d := by
  have hmod : d % e = 0 := by
    by_contra hne
    have hr_pos : 0 < d % e := Nat.pos_of_ne_zero hne
    have hr_lt : d % e < e := Nat.mod_lt d (by omega)
    set r := d % e
    set m := d / e
    have hd_eq : d = e * m + r := (Nat.div_add_mod d e).symm
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
    have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
    have hpm_pos : 1 ≤ (p ^ e) ^ m := Nat.one_le_pow m (p ^ e) (by omega)
    have hdvd_m : p ^ e - 1 ∣ (p ^ e) ^ m - 1 := by
      have h1 := Nat.sub_dvd_pow_sub_pow (p ^ e) 1 m
      simpa using h1
    have hsplit : p ^ d - 1 = p ^ r * ((p ^ e) ^ m - 1) + (p ^ r - 1) := by
      have hpd : p ^ d = p ^ r * (p ^ e) ^ m := by
        rw [hd_eq, pow_add, pow_mul, mul_comm]
      have hmul : p ^ r * ((p ^ e) ^ m - 1) + p ^ r = p ^ r * (p ^ e) ^ m := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hpm_pos)]
      omega
    have hdvd_r : p ^ e - 1 ∣ p ^ r - 1 := by
      rw [hsplit] at hdvd
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd_m _)).mp hdvd
    have hpr_sub_pos : 0 < p ^ r - 1 := by
      have : 1 < p ^ r := one_lt_pow₀ (by omega) (by omega)
      omega
    have hle := Nat.le_of_dvd hpr_sub_pos hdvd_r
    have hlt : p ^ r < p ^ e := Nat.pow_lt_pow_right (by omega) hr_lt
    omega
  exact Nat.dvd_of_mod_eq_zero hmod

/-- Any prime divisor `q` of `d = ∏ q_i^{e_i}` appears as a first component of `factors`. -/
lemma dvd_prime_mem_of_eq_prod_pow {d : ℕ} {factors : List (ℕ × ℕ)}
    (hprimes : ∀ qe ∈ factors, qe.1.Prime)
    (hprod : d = (factors.map (fun qe => qe.1 ^ qe.2)).prod)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ d) :
    ∃ e, (q, e) ∈ factors := by
  induction factors generalizing d with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hprod
    subst hprod
    exact False.elim (hq.not_dvd_one hdvd)
  | cons re rest ih =>
    rcases re with ⟨r, e⟩
    simp only [List.map_cons, List.prod_cons] at hprod
    rw [hprod] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqr | hqrest
    · have hr : r.Prime := hprimes (r, e) (by simp)
      have hqr' : q ∣ r := hq.dvd_of_dvd_pow hqr
      have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr'
      exact ⟨e, by simp [hqeq]⟩
    · have hprimes' : ∀ qe ∈ rest, qe.1.Prime := fun qe hqe => hprimes qe (by simp [hqe])
      obtain ⟨e', he'⟩ := ih hprimes' rfl hqrest
      exact ⟨e', by simp [he']⟩

/-- **General Composite-Degree Rabin Irreducibility Theorem over `ZMod p`:**
    For **any** positive integer `d ≥ 1`, if `f ∈ (ZMod p)[X]` is monic of degree `d`,
    `f ∣ (X^(p^d) - X)`, and for every prime divisor `q ∣ d` there is a Bézout witness
    `U * (X^(p^(d/q)) - X) + V * f = 1`, then `Irreducible f`! -/
theorem rabin_irreducible_general {p : ℕ} [hp : Fact p.Prime]
    {f : Polynomial (ZMod p)} {d : ℕ}
    (hd : 1 ≤ d)
    (hmonic : f.Monic) (hdeg : f.natDegree = d)
    (hfrob : f ∣ (Polynomial.X ^ (p ^ d) - Polynomial.X))
    (hbez : ∀ q : ℕ, q.Prime → q ∣ d →
      ∃ U V : Polynomial (ZMod p),
        U * (Polynomial.X ^ (p ^ (d / q)) - Polynomial.X) + V * f = 1) :
    Irreducible f := by
  have hf_ne0 : f ≠ 0 := hmonic.ne_zero
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hnot_irred
  have ⟨g, hg_irred, hg_dvd, hg_deg_lt⟩ :
      ∃ g : Polynomial (ZMod p), Irreducible g ∧ g ∣ f ∧ g.natDegree < f.natDegree := by
    rw [irreducible_iff] at hnot_irred
    have hfact : ∃ a b, f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra hno
      apply hnot_irred
      refine ⟨hf_not_unit, fun a b hab => ?_⟩
      by_contra hboth
      have ha : ¬ IsUnit a := fun h => hboth (Or.inl h)
      have hb : ¬ IsUnit b := fun h => hboth (Or.inr h)
      exact hno ⟨a, b, hab, ha, hb⟩
    obtain ⟨a, b, hab, ha_nu, hb_nu⟩ := hfact
    have ha_ne0 : a ≠ 0 := fun h0 => hf_ne0 (by rw [hab, h0, zero_mul])
    have hb_ne0 : b ≠ 0 := fun h0 => hf_ne0 (by rw [hab, h0, mul_zero])
    have hb_deg_pos : 0 < b.natDegree := by
      by_contra h0
      have hdeg0 : b.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hlc : b.coeff 0 ≠ 0 := fun hc => hb_ne0 (by rw [hC, hc, map_zero])
      exact hb_nu (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc))
    have ha_deg_lt : a.natDegree < f.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha_ne0 hb_ne0]; omega
    obtain ⟨g, hg_irred, hg_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor ha_nu ha_ne0
    have hg_dvd_f : g ∣ f := dvd_trans hg_dvd_a (by rw [hab]; exact dvd_mul_right a b)
    have hg_le_a : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_a ha_ne0
    exact ⟨g, hg_irred, hg_dvd_f, lt_of_le_of_lt hg_le_a ha_deg_lt⟩
  have : Fact (Irreducible g) := ⟨hg_irred⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hfinrank : Module.finrank (ZMod p) K = g.natDegree :=
    finrank_quotient_span_eq_natDegree
  have hg_ne0 : g ≠ 0 := hg_irred.ne_zero
  have hg_deg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hlc : g.coeff 0 ≠ 0 := fun hc => hg_ne0 (by rw [hC, hc, map_zero])
    exact hg_irred.not_isUnit (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc))
  have : FiniteDimensional (ZMod p) K :=
    Module.finite_of_finrank_pos (by rw [hfinrank]; exact hg_deg_pos)
  let : Fintype K := Module.fintypeOfFintype (PowerBasis.basis (AdjoinRoot.powerBasis hg_ne0))
  have hcardK : Fintype.card K = p ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card, hfinrank]
  have hα_f : Polynomial.aeval α f = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hg_dvd
  have hα_frob : α ^ (p ^ d) = α := by
    rcases hfrob with ⟨w, hw⟩
    have hev := congr_arg (Polynomial.aeval α) hw
    simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X, hα_f, zero_mul] at hev
    exact sub_eq_zero.mp hev
  have hall_frob : ∀ x : K, x ^ (p ^ d) = x := by
    intro x
    obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq, ← aeval_pow_p_pow_eq (p := p) α u d, hα_frob]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hordζ : orderOf ζ = p ^ g.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardK]
  have hζ_pow : ζ ^ (p ^ d - 1) = 1 := by
    apply Units.ext
    have h1 : (ζ : K) ^ (p ^ d) = (ζ : K) := hall_frob (ζ : K)
    have hpos : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp.out.pos
    have h2 : (ζ : K) ^ (p ^ d - 1) * (ζ : K) = 1 * (ζ : K) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul]; exact h1
    exact mul_right_cancel₀ ζ.ne_zero (by simpa using h2)
  have hdvd_pow : p ^ g.natDegree - 1 ∣ p ^ d - 1 := by
    rw [← hordζ]
    exact orderOf_dvd_of_pow_eq_one hζ_pow
  have he_dvd_d : g.natDegree ∣ d :=
    pow_sub_one_dvd_iff_dvd hp.out.two_le hg_deg_pos hdvd_pow
  obtain ⟨m, hm_eq⟩ := he_dvd_d
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hle1 : m ≤ 1 := Nat.le_of_not_lt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · simp at hm_eq; omega
    · simp at hm_eq; omega
  obtain ⟨q, hq_prime, hq_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨r, hr_eq⟩ := hq_dvd_m
  have hd_fact : d = q * (g.natDegree * r) := by
    rw [hm_eq, hr_eq]; ring
  have hq_dvd_d : q ∣ d := ⟨g.natDegree * r, hd_fact⟩
  have hdiv_eq : d / q = g.natDegree * r := by
    rw [hd_fact, Nat.mul_div_right _ hq_prime.pos]
  have hα_sub : α ^ (p ^ (d / q)) = α := by
    rw [hdiv_eq, pow_mul]
    have h1 := FiniteField.pow_card_pow r α
    rwa [hcardK] at h1
  obtain ⟨U, V, hUV⟩ := hbez q hq_prime hq_dvd_d
  have hcontra := congr_arg (Polynomial.aeval α) hUV
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X,
    hα_sub, sub_self, mul_zero, hα_f, add_zero] at hcontra
  exact zero_ne_one hcontra

/-- **Rabin Irreducibility Criterion for Prime-Power Degree `d = q^k` over `ZMod p`**
    (clean corollary of `rabin_irreducible_general`). -/
theorem rabin_irreducible_prime_pow {p : ℕ} [hp : Fact p.Prime]
    {f : Polynomial (ZMod p)} {q k : ℕ}
    (hq : q.Prime) (hk : 1 ≤ k)
    (hmonic : f.Monic) (hdeg : f.natDegree = q ^ k)
    (hfrob : f ∣ (Polynomial.X ^ (p ^ (q ^ k)) - Polynomial.X))
    (hbez : ∃ U V : Polynomial (ZMod p),
      U * (Polynomial.X ^ (p ^ (q ^ (k - 1))) - Polynomial.X) + V * f = 1) :
    Irreducible f := by
  apply rabin_irreducible_general (Nat.one_le_pow k q hq.pos) hmonic hdeg hfrob
  intro r hr hr_dvd
  have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hr_dvd)
  rw [hrq]
  have hdiv : q ^ k / q = q ^ (k - 1) := by
    have hsplit : q ^ k = q * q ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      rw [pow_succ']
    rw [hsplit, Nat.mul_div_right _ hq.pos]
  rwa [hdiv]

/-- **MASTER GENERAL SOUNDNESS THEOREM (`irreducible_of_generalRabinCert`):**
    For **any** positive composite degree `d = ∏ q_i^{e_i}`, if
    `checkGeneralRabinCert cfg f factors cert = true` (discharged purely in the kernel
    via `decide +kernel`), then `cfg.zmodP f` is **IRREDUCIBLE** in `(ZMod cfg.p)[X]`! -/
theorem irreducible_of_generalRabinCert
    (cfg : KroneckerCfg) (f : ℕ) (factors : List (ℕ × ℕ))
    (cert : KroneckerCfg.GeneralRabinCert)
    [hp : Fact cfg.p.Prime]
    (hprimes : ∀ qe ∈ factors, qe.1.Prime)
    (hd : cfg.d = (factors.map (fun qe => qe.1 ^ qe.2)).prod)
    (hok : cfg.checkGeneralRabinCert f factors cert = true) :
    Irreducible (cfg.zmodP f) := by
  unfold KroneckerCfg.checkGeneralRabinCert at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hval, hmonic_chk⟩, hrest⟩
  have hv := KroneckerCfg.validProps_of_isValid hval
  have ⟨hf_ok, hf_monic, hf_deg⟩ := KroneckerCfg.checkMonicDeg_sound hv hmonic_chk
  cases hpow : cfg.checkPowSteps f 1 0 cert.powSteps with
  | none => rw [hpow] at hrest; simp at hrest
  | some ge1 =>
    rcases ge1 with ⟨g1, e1⟩
    rw [hpow] at hrest
    dsimp only at hrest
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨rfl, hrun_chk⟩
    have ⟨hg1_ok, hg1_frob⟩ :=
      KroneckerCfg.checkPowSteps_sound hv hf_ok cert.powSteps 1 0 g1 cfg.p
        (KroneckerCfg.polyOk_one hv) (by simp [KroneckerCfg.zmodP_one hv]) hpow
    have hst0 : KroneckerCfg.FrobStateOk cfg f ⟨[(1, g1)], []⟩ := by
      refine ⟨?_, by simp⟩
      intro ep hep
      simp only [List.mem_singleton] at hep
      subst hep
      exact ⟨hg1_ok, by simpa using hg1_frob⟩
    cases hrun : cfg.runFrobCmds f cert.frobCmds ⟨[(1, g1)], []⟩ with
    | none => rw [hrun] at hrun_chk; simp at hrun_chk
    | some st =>
      rw [hrun] at hrun_chk
      dsimp only at hrun_chk
      have hst_ok := KroneckerCfg.runFrobCmds_sound hv hf_ok cert.frobCmds _ st hst0 hrun
      cases hfin : st.polys[cert.finalIdx]? with
      | none => rw [hfin] at hrun_chk; simp at hrun_chk
      | some efg =>
        rcases efg with ⟨eFin, gFin⟩
        rw [hfin] at hrun_chk
        dsimp only at hrun_chk
        simp only [Bool.and_eq_true, beq_iff_eq] at hrun_chk
        rcases hrun_chk with ⟨⟨heFin, hgFin⟩, hbez_list⟩
        have ⟨_, hfin_frob⟩ := hst_ok.1 (eFin, gFin) (List.mem_of_getElem? hfin)
        have hfrob_dvd : cfg.zmodP f ∣ (Polynomial.X ^ (cfg.p ^ cfg.d) - Polynomial.X) := by
          rw [← mk_eq_iff_dvd, map_pow]
          rw [hgFin, KroneckerCfg.zmodP_base hv, heFin] at hfin_frob
          exact hfin_frob.symm
        have hbez_all := KroneckerCfg.checkBezoutSubList_sound hv hf_ok hst_ok factors cert.bezWitnesses hbez_list
        apply rabin_irreducible_general hv.hd hf_monic hf_deg hfrob_dvd
        intro q hq hq_dvd
        obtain ⟨e, he_mem⟩ := dvd_prime_mem_of_eq_prod_pow hprimes hd hq hq_dvd
        exact hbez_all (q, e) he_mem

/-- **Prime-Power Master Soundness Theorem (`irreducible_of_rabinCert`):**
    If `checkRabinCert cfg f q k cert = true`, then `cfg.zmodP f` is **IRREDUCIBLE**
    in `(ZMod cfg.p)[X]`. -/
theorem irreducible_of_rabinCert
    (cfg : KroneckerCfg) (f q k : ℕ) (cert : KroneckerCfg.RabinCert)
    [hp : Fact cfg.p.Prime]
    (hq : q.Prime) (hk : 1 ≤ k) (hd : cfg.d = q ^ k)
    (hok : cfg.checkRabinCert f q k cert = true) :
    Irreducible (cfg.zmodP f) := by
  unfold KroneckerCfg.checkRabinCert at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hval, hmonic_chk⟩, hrest⟩
  have hv := KroneckerCfg.validProps_of_isValid hval
  have ⟨hf_ok, hf_monic, hf_deg⟩ := KroneckerCfg.checkMonicDeg_sound hv hmonic_chk
  cases hpow : cfg.checkPowSteps f 1 0 cert.powSteps with
  | none => rw [hpow] at hrest; simp at hrest
  | some ge1 =>
    rcases ge1 with ⟨g1, e1⟩
    rw [hpow] at hrest
    dsimp only at hrest
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨rfl, hrun_chk⟩
    have ⟨hg1_ok, hg1_frob⟩ :=
      KroneckerCfg.checkPowSteps_sound hv hf_ok cert.powSteps 1 0 g1 cfg.p
        (KroneckerCfg.polyOk_one hv) (by simp [KroneckerCfg.zmodP_one hv]) hpow
    have hst0 : KroneckerCfg.FrobStateOk cfg f ⟨[(1, g1)], []⟩ := by
      refine ⟨?_, by simp⟩
      intro ep hep
      simp only [List.mem_singleton] at hep
      subst hep
      exact ⟨hg1_ok, by simpa using hg1_frob⟩
    cases hrun : cfg.runFrobCmds f cert.frobCmds ⟨[(1, g1)], []⟩ with
    | none => rw [hrun] at hrun_chk; simp at hrun_chk
    | some st =>
      rw [hrun] at hrun_chk
      dsimp only at hrun_chk
      have hst_ok := KroneckerCfg.runFrobCmds_sound hv hf_ok cert.frobCmds _ st hst0 hrun
      cases hfin : st.polys[cert.finalIdx]? with
      | none => rw [hfin] at hrun_chk; simp at hrun_chk
      | some efg =>
        rcases efg with ⟨eFin, gFin⟩
        rw [hfin] at hrun_chk
        cases hsub : st.polys[cert.subIdx]? with
        | none => rw [hsub] at hrun_chk; simp at hrun_chk
        | some esg =>
          rcases esg with ⟨eSub, gSub⟩
          rw [hsub] at hrun_chk
          dsimp only at hrun_chk
          simp only [Bool.and_eq_true, beq_iff_eq] at hrun_chk
          rcases hrun_chk with ⟨⟨⟨heFin, hgFin⟩, heSub⟩, hbez_chk⟩
          have ⟨_, hfin_frob⟩ := hst_ok.1 (eFin, gFin) (List.mem_of_getElem? hfin)
          have ⟨hgSub_ok, hsub_frob⟩ := hst_ok.1 (eSub, gSub) (List.mem_of_getElem? hsub)
          have hfrob_dvd : cfg.zmodP f ∣ (Polynomial.X ^ (cfg.p ^ (q ^ k)) - Polynomial.X) := by
            rw [← mk_eq_iff_dvd, map_pow]
            rw [hgFin, KroneckerCfg.zmodP_base hv, heFin, hd] at hfin_frob
            exact hfin_frob.symm
          have hbez_gSub := KroneckerCfg.checkBezoutSubX_sound hv hf_ok hgSub_ok hbez_chk
          have hsub_dvd : cfg.zmodP f ∣ (Polynomial.X ^ (cfg.p ^ (q ^ (k - 1))) - cfg.zmodP gSub) := by
            rw [← mk_eq_iff_dvd, map_pow]
            rw [heSub] at hsub_frob
            exact hsub_frob.symm
          rcases hsub_dvd with ⟨w, hw⟩
          have hbez_exists : ∃ U V : Polynomial (ZMod cfg.p),
              U * (Polynomial.X ^ (cfg.p ^ (q ^ (k - 1))) - Polynomial.X) + V * cfg.zmodP f = 1 := by
            refine ⟨cfg.zmodP cert.bezU, cfg.zmodP cert.bezV - cfg.zmodP cert.bezU * w, ?_⟩
            linear_combination hbez_gSub + cfg.zmodP cert.bezU * hw
          exact rabin_irreducible_prime_pow hq hk hf_monic (by rw [hf_deg, hd]) hfrob_dvd hbez_exists

/-! ## Part 8: Concrete End-to-End Composite-Degree `decide +kernel` Certificates (Closing `K1`) -/

section ConcreteExamples

theorem example_prime_1000003 : Nat.Prime 1000003 := by norm_num

instance instFactExamplePrime1000003 : Fact (Nat.Prime 1000003) := ⟨example_prime_1000003⟩

/-! ### Example 1: Composite Degree `6 = 2 * 3` — `X^6 + X + 4` over `ZMod 1000003` -/

def cfg_deg6 : KroneckerCfg where
  p := 1000003
  d := 6
  w := 64
  polyBits := 20
  carryBits := 40
  padM := 8000024
  maxPoly := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  maskPoly := 0xfffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000
  maxCarry := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  maskCarry := 0xffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000
  maxLinCarry := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  maskLinCarry := 0xffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000
  padVal := 0x746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec4800000746a804ec48

def f_deg6_coeffs : List ℕ := [
  4, 1, 0, 0, 0, 0, 1
]

def f_deg6_nat : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000004

def cert_deg6 : KroneckerCfg.GeneralRabinCert where
  powSteps := [
    KroneckerCfg.PowStep.mulX 0x0 0x10000000000000000 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a1218,
    KroneckerCfg.PowStep.sq 0x0 0x100000000000000000000000000000000 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a1218,
    KroneckerCfg.PowStep.mulX 0x0 0x1000000000000000000000000000000000000000000000000 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a1218,
    KroneckerCfg.PowStep.sq 0x1 0xf424200000000000f423f 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121700000000007a1217,
    KroneckerCfg.PowStep.mulX 0x0 0xf424200000000000f423f0000000000000000 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a1218,
    KroneckerCfg.PowStep.sq 0x0 0x10000000000000008000000000000001000000000000000000000000000000000 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000008954590000000000989694000000000089545300000000007a121800000000007a1218,
    KroneckerCfg.PowStep.mulX 0x0 0x100000000000000080000000000000010000000000000000000000000000000000000000000000000 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a1218,
    KroneckerCfg.PowStep.sq 0x10000000000000010000000000000006000000000000001000000000000000100 0xf424200000000000f422f00000000000f41a300000000000f3fc300000000000f3d4300000000000f3e43 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121700000000007a121700000000007a121700000000007a121700000000007a121700000000007a1217,
    KroneckerCfg.PowStep.sq 0x1000000000000002800000000000002d00000000000001e00000000000000d200 0x3efff00000000000d1fd400000000000eba4d00000000000e523a000000000008317a00000000000cb800 0x7a121800000000007a1218000000000089545900000000009896740000000000a7d7770000000000b714ba0000000000c64cfd0000000000d587400000000000c644ff0000000000b702e50000000000a7c1e300000000009884a00000000000894c5b,
    KroneckerCfg.PowStep.mulX 0x3efff 0xd1fd400000000000eba4d00000000000e523a000000000008317a000000000008c80100000000000ec48a 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a1216,
    KroneckerCfg.PowStep.sq 0x4cad100000000000bf8f900000000000395c9000000000003ecd4000000000003ffce 0xf1c6500000000000dedbf0000000000073a8d00000000000bcc6e0000000000090d1200000000000c8ddb 0x7a121800000000007a12180000000000855bed00000000009367dd0000000000a0ebe80000000000a3cf780000000000a66f0e0000000000b3ce2c0000000000ab75f800000000009f38ae00000000008efbb900000000008b11640000000000885cf3,
    KroneckerCfg.PowStep.sq 0xeda2d0000000000014ea2000000000001189a00000000000021a300000000000de146 0x9d5520000000000079ed80000000000023b2a00000000000c4c7300000000000c439b00000000000e9943 0x7a121800000000007a121800000000008908fc000000000095a8740000000000951a3b00000000009ea2dd0000000000a4f6410000000000aea3750000000000a2b054000000000093f666000000000092da96000000000088f6cd0000000000846642,
    KroneckerCfg.PowStep.sq 0xe424d000000000005a58300000000000b1e5e000000000002188b000000000002c899 0xe3c600000000000e8f6c0000000000013e7e00000000000bc6ab0000000000085efc00000000000095ef 0x7a121800000000007a12180000000000806855000000000083e477000000000080c08600000000008c26830000000000967ce500000000009cbb8f00000000009626be0000000000921c0a00000000009b75f700000000009189a300000000008809aa,
    KroneckerCfg.PowStep.sq 0xb34c00000000000c3f000000000000084a7d00000000000131a80000000000073955 0x262300000000000e2b060000000000076c030000000000088ed100000000000362d000000000000570d0 0x7a121800000000007a121800000000007a1f6000000000007bc4c80000000000881c0100000000007dd17c0000000000919f4500000000008c08eb000000000085a441000000000087163c00000000007f912700000000007ab69900000000007a17d7,
    KroneckerCfg.PowStep.sq 0x4d1ec000000000002deae000000000008a46e00000000000437d200000000000addf2 0xecb7d00000000000d479300000000000d576f0000000000020da400000000000d8c2300000000000c42a7 0x7a121800000000007a121800000000007a127700000000007a58ea0000000000875ef0000000000088054000000000008da399000000000088ca3700000000008c44880000000000832951000000000080ecbe00000000007c7c3900000000007c02b3,
    KroneckerCfg.PowStep.mulX 0xecb7d 0xd479300000000000d576f0000000000020da400000000000d8c2300000000000cb96d000000000001db18 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121700000000007a1214,
    KroneckerCfg.PowStep.sq 0x25395000000000000b6410000000000055c6300000000000837b0000000000004a2d8 0x6762f000000000001881b00000000000a52e400000000000391d500000000000a6f8d00000000000219cb 0x7a121800000000007a1218000000000085a0b40000000000914aeb0000000000894f4a0000000000953dd60000000000a82f5800000000009732a600000000008cc4b30000000000912a19000000000087fa1000000000007d2a7100000000007a4bdf,
    KroneckerCfg.PowStep.sq 0x2496400000000000e48280000000000033ee3000000000004a43000000000000c431c 0x471b2000000000004da2f0000000000044af600000000000594ca00000000000ea8b70000000000020cb4 0x7a121800000000007a121800000000007cce9700000000007b5e2e000000000082f7d200000000007f2aa200000000008a9c50000000000082c67600000000008972dc000000000081cbc300000000008230d300000000007cf1b100000000007a5c1f,
    KroneckerCfg.PowStep.sq 0x4b33600000000000d2669000000000009858400000000000ad6e30000000000007a90 0xde1ef000000000006db30000000000003842c00000000000f23190000000000022f8d00000000000b8e62 0x7a121800000000007a121800000000007b5d7200000000007ce5a900000000007e1d3f0000000000800d4b0000000000875dec000000000087ba5f000000000085a9ed000000000085f290000000000089a71f00000000007e023d00000000007a5892,
    KroneckerCfg.PowStep.mulX 0xde1ef 0x6db30000000000003842c00000000000f23190000000000022f8d00000000000ceeb60000000000058150 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121700000000007a1214,
    KroneckerCfg.PowStep.sq 0xb34b000000000003ff6d00000000000c8a06000000000009c08200000000000bc169 0xcdc4300000000000c3787000000000000df4b000000000000e5540000000000005f290000000000097fc9 0x7a121800000000007a121800000000007d26bf00000000007d3b090000000000887be600000000008302ea000000000095b758000000000089509c000000000096945f000000000088b2b50000000000869bca00000000008366fa00000000007c0e89,
    KroneckerCfg.PowStep.sq 0xb39fa00000000000ea2160000000000081bec000000000009a93800000000000c0a1e 0xee6a2000000000008cc6300000000000e7229000000000004508f00000000000cbe3f00000000000f3908 0x7a121800000000007a1218000000000084e8dd00000000008ea9f4000000000085528500000000007cfa3600000000007c2e7b00000000008ac7c8000000000089606900000000007b334300000000007b31ee00000000007a888f00000000007ffbf3,
    KroneckerCfg.PowStep.sq 0x37f4f00000000000e897e00000000000830f700000000000b5b3300000000000cfefe 0x98d5c000000000004cc71000000000003bc1200000000000201c10000000000051d39000000000002b31b 0x7a121800000000007a12180000000000889f3f00000000008b413200000000009b5baa000000000093282d0000000000a59c7b0000000000aeaad70000000000a4f97400000000009e19d300000000008d52630000000000937f2700000000008941e7,
    KroneckerCfg.PowStep.sq 0xcf25d000000000008d32000000000000ebb4f000000000006fd2f0000000000027434 0x96ea200000000000b90f900000000000cd37100000000000442c6000000000000771300000000000029fa 0x7a121800000000007a12180000000000800ce90000000000801420000000000080416e00000000007eeea7000000000082a666000000000081a64d00000000007e893200000000007cbcc200000000007c7eaa00000000007be15900000000007a8c5d,
    KroneckerCfg.PowStep.sq 0x50cff000000000009f00d000000000009ce50000000000006e9aa0000000000003c10 0x304880000000000035c090000000000001eea0000000000086c4a000000000004bf7d00000000000653cb 0x7a121800000000007a121800000000007fe6af0000000000885eb5000000000092b1cf000000000092c85800000000008be2db000000000082243900000000007c4a7c00000000007a9b2600000000007a2d2700000000007a14a500000000007a128b,
    KroneckerCfg.PowStep.mulX 0x30488 0x35c090000000000001eea0000000000086c4a000000000004bf7d0000000000034f430000000000033023 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a1217,
    KroneckerCfg.PowStep.sq 0x3b5c300000000000c94a000000000000d72e4000000000008678400000000000c740d 0x26e57000000000009b189000000000007572b0000000000091fab00000000000886a300000000000bb515 0x7a121800000000007a121800000000007acf7200000000007a1fb400000000007dc7d400000000007c4b7200000000008040b3000000000080c4cc00000000007f409c00000000007fa66100000000007cc5c000000000007b741e00000000007abc98,
    KroneckerCfg.PowStep.mulX 0x26e57 0x9b189000000000007572b0000000000091fab00000000000886a300000000000946be00000000000588e7 0x7a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a121800000000007a1217
  ]
  frobCmds := [
    KroneckerCfg.FrobCmd.mkBaby 0 [
      (0x8c17b00000000000e0599000000000004f74c00000000000c809d00000000000bccd4, 0x71d1800000000000e08c6000000000006664e0000000000055fab00000000000bdfe2000000000005ed94, 0x7a121800000000007a12180000000000803a8a00000000008365a700000000008931a900000000008dae7100000000009383d9000000000094394300000000008f40bc00000000008b0e48000000000085e52a000000000080ccd600000000007c1407),
      (0x5dc6f0000000000055ce50000000000024b3f0000000000005f3100000000000192d9, 0xb105400000000000ce49a00000000000d49350000000000076c67000000000005d2fb0000000000093846, 0x7a121800000000007a121800000000007e96fb000000000086688b000000000089241b00000000008cedea0000000000943132000000000095733a000000000090019a000000000089d69a0000000000868d13000000000081fb5200000000007c388e)
    ],
    KroneckerCfg.FrobCmd.compose 0 0
      [
        (0xaa2470000000000074a1900000000000f1d5500000000000d1ef4000000000000f8bc000000000006c456, 0x9de2500000000000c4de10000000000091f550000000000082f8d00000000000c463a000000000006ad55),
        (0x53e1a0000000000056346000000000007e75700000000000cd7e900000000000681b200000000000d7e16, 0x92eab00000000000c7263000000000008746000000000000783e900000000000c018e0000000000066db2)
      ]
      [
        (0x6536b00000000000e851d00000000000ebeda00000000000681d00000000000087d4e, 0xd980b00000000000990ff000000000003771900000000000e0a56000000000004a427000000000008c8fe, 0x7a121800000000007a121800000000007ddf37000000000082682d000000000088eb280000000000914d9200000000009524fd00000000009d9a8b000000000097a835000000000092a97500000000008ae0ec00000000008326ef0000000000823924)
      ],
    KroneckerCfg.FrobCmd.mkBaby 0 [
      (0x5fe7d0000000000061f3a0000000000074f3300000000000a6dd80000000000047c91, 0x34bc3000000000008ff0e0000000000084ea9000000000007cb220000000000056b5600000000000a6044, 0x7a121800000000007a12180000000000862e6c00000000008b1da80000000000863e140000000000976eb6000000000094bb72000000000095eb9e0000000000941d060000000000869a1c00000000008ba64900000000007f6a3700000000007f20ec),
      (0x869cb00000000000d7e9700000000000895ec00000000000a180a00000000000b775c, 0x3582f000000000000eb2b00000000000622cd000000000008834d000000000007f8e500000000000a6a9e, 0x7a121800000000007a121800000000007d01ca00000000008426d8000000000087dc3400000000008b4c3900000000008ef3a2000000000094c288000000000090af19000000000088911d000000000089c0e500000000008058c50000000000800b66)
    ],
    KroneckerCfg.FrobCmd.compose 0 0
      [
        (0x60340000000000000c0260000000000059917000000000004b58100000000000e567f000000000008b59d, 0x72ae500000000000b300d000000000008b2aa00000000000b711700000000000665f200000000000c3839),
        (0xb7968000000000001092f000000000004f558000000000009e18000000000000df9f7000000000002dac3, 0xb757a00000000000e032400000000000992c600000000000fbee0000000000007bcdc00000000000ec06c)
      ]
      [
        (0xd23df00000000000ac9b70000000000029caf00000000000d5073000000000007c03a, 0x8e711000000000001912900000000000823c900000000000250b300000000000b39fc000000000009f644, 0x7a121800000000007a121800000000007c95eb00000000007afd0e00000000007fd57a0000000000835a580000000000864bae00000000008aa6c7000000000088ac4800000000008b902f000000000089b5eb0000000000851a6200000000007c04f1)
      ],
    KroneckerCfg.FrobCmd.compose 1 1
      [
        (0x23a4400000000000a8a720000000000093f46000000000007906e00000000000a8582000000000000780a, 0x97e7900000000000f2575000000000008a9e900000000000789b300000000000dbf74000000000007235f),
        (0xdca8100000000000364ee000000000006b752000000000007e81d0000000000006ba900000000000c6a24, 0xc6a2a0000000000111ae300000000000b6bdf00000000000a21f30000000000106505000000000008c04e)
      ]
      [
        (0x3cab4000000000007cb4600000000000a7baf000000000004bd1e00000000000bda68, 0x11a9800000000000f0a09000000000008442f000000000007fb1c000000000002fed00000000000060195, 0x7a121800000000007a121800000000008411f80000000000882f3c00000000008dd0f600000000008f24a500000000008dd1bf000000000097353300000000008d633700000000008c29220000000000850c5f00000000007f10340000000000819267)
      ],
    KroneckerCfg.FrobCmd.compose 1 0
      [
        (0x692e9000000000003ec4500000000000b677c000000000001b84c0000000000073bc5000000000002b979, 0xa806c0000000000086743000000000003cf5900000000000b83360000000000043cab00000000000809b5),
        (0x2d9b2000000000003d7af0000000000005e57000000000004730a000000000000f11f0000000000056dc7, 0x351ac0000000000063b3200000000000533e1000000000005fd2a000000000003a372000000000006f4bc)
      ]
      [
        (0xaae21000000000002792c000000000006f62f00000000000e68a600000000000bf878, 0x10000000000000000, 0x7a121800000000007a121800000000007ab20700000000007b15a100000000007b876b00000000007e341600000000007e537d00000000008143f600000000008012fc00000000007f5afd000000000080a0fc00000000007d8ccb00000000007dc6d1)
      ]
  ]
  finalIdx := 0
  bezWitnesses := [
    ⟨1, 0xf1d500000000000dc6b9000000000004108900000000000e925900000000000e659b0000000000035492, 0x419c5000000000002c76200000000000108890000000000045c880000000000013de3, 0x7a121800000000007a121800000000007a239700000000007bff9500000000008874570000000000871694000000000093112600000000009598f1000000000092fe97000000000087dd850000000000845fda000000000080643000000000007b61af⟩,
    ⟨3, 0xc2d1800000000000beb2e00000000000367ca00000000000893ba000000000004e6a30000000000044b86, 0x791ec000000000005c95b00000000000e820a000000000000e42800000000000a9a5d, 0x7a121800000000007a1218000000000084eb1400000000008c5297000000000087578e000000000091c1e6000000000093420e000000000090afbf00000000008daa9c000000000084200a000000000084739e00000000007e32e100000000007c8b25⟩
  ]

theorem f_deg6_pack_eq : pack (2 ^ 64) f_deg6_coeffs = f_deg6_nat := by decide +kernel

theorem f_deg6_coeffs_lt : ∀ c ∈ f_deg6_coeffs, c < 2 ^ 64 := by decide +kernel

theorem f_deg6_zmodP_eq_toPoly :
    cfg_deg6.zmodP f_deg6_nat = toPoly 1000003 f_deg6_coeffs := by
  rw [← f_deg6_pack_eq]
  exact decodePoly_pack_eq_toPoly (by norm_num) f_deg6_coeffs f_deg6_coeffs_lt (by decide +kernel)

theorem f_deg6_toPoly_eq :
    toPoly 1000003 f_deg6_coeffs =
      (Polynomial.X ^ 6 + Polynomial.X + Polynomial.C 4 : Polynomial (ZMod 1000003)) := by
  simp only [f_deg6_coeffs, toPoly_cons, toPoly_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    map_zero, map_one, mul_zero, add_zero, zero_add]
  ring

theorem cert_deg6_ok :
    cfg_deg6.checkGeneralRabinCert f_deg6_nat [(2, 1), (3, 1)] cert_deg6 = true := by
  decide +kernel

/-- Concrete end-to-end composite-degree (`d = 6 = 2 * 3`) irreducibility certificate:
    `X^6 + X + 4` is irreducible in `(ZMod 1000003)[X]`. -/
theorem example_deg6_irreducible :
    Irreducible (Polynomial.X ^ 6 + Polynomial.X + Polynomial.C 4 : Polynomial (ZMod 1000003)) := by
  rw [← f_deg6_toPoly_eq, ← f_deg6_zmodP_eq_toPoly]
  refine @irreducible_of_generalRabinCert cfg_deg6 f_deg6_nat [(2, 1), (3, 1)] cert_deg6
    instFactExamplePrime1000003 ?_ (by decide) cert_deg6_ok
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl <;> norm_num

/-! ### Example 2: Composite Degree `12 = 2^2 * 3` — `X^12 + X + 2` over `ZMod 1000003` -/

def cfg_deg12 : KroneckerCfg where
  p := 1000003
  d := 12
  w := 64
  polyBits := 20
  carryBits := 40
  padM := 14000042
  maxPoly := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  maskPoly := 0xfffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000fffffffffff00000
  maxCarry := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  maskCarry := 0xffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000
  maxLinCarry := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  maskLinCarry := 0xffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000
  padVal := 0xcbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e00000cbba6089d7e

def f_deg12_coeffs : List ℕ := [
  2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1
]

def f_deg12_nat : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002

def cert_deg12 : KroneckerCfg.GeneralRabinCert where
  powSteps := [
    KroneckerCfg.PowStep.mulX 0x0 0x10000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.sq 0x0 0x100000000000000000000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.mulX 0x0 0x1000000000000000000000000000000000000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.sq 0x0 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.mulX 0x0 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.sq 0x100000000000000000000000000000000 0xf424200000000000f424100000000000000000000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59fa90000000000d59fa90000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.mulX 0x0 0xf424200000000000f4241000000000000000000000000000000000000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.sq 0x0 0x100000000000000040000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000e4e1eb0000000000f4242a0000000000e4e1e90000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.sq 0x10000000000000008000000000000001800000000000000200000000000000010 0xf424200000000000f423900000000000f421b00000000000f41f300000000000f41f300000000000f4223 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59fa90000000000d59fa90000000000d59fa90000000000d59fa90000000000d59fa90000000000d59fa9,
    KroneckerCfg.PowStep.mulX 0x0 0xf424200000000000f423900000000000f421b00000000000f41f300000000000f41f300000000000f42230000000000000000 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa,
    KroneckerCfg.PowStep.sq 0x1 0x1400000000000000b400000000000003c00000000000000d200000000000001f8000000000000034800000000000003c000000000000002d000000000000001400000000000000040000000000000f424200000000000f4241 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000e4e1eb0000000000f4241a000000000103660d000000000112a7b0000000000121e9530000000001312b56000000000121e915000000000112a6e600000000010364f30000000000f423500000000000e4e1ad0000000000d59fa90000000000d59fa9,
    KroneckerCfg.PowStep.sq 0x1900000000000001c2000000000000114900000000000075300000000000006ec7a00000000000d9ba50000000000036fa000000000000f07c1000000000002dc8900000000000ef83b00000000000ed30f 0xa0870000000000007a3f00000000000e4f3f00000000000d45ac00000000000e7a0d00000000000e171a000000000005fcfe0000000000087f4200000000000c82be000000000009c33a0000000000010348000000000000de6c 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59fac0000000000d59fb30000000000d59fca0000000000d59fff0000000000d5a0670000000000d5a1010000000000d5a1d50000000000d5a3b50000000000d5ab0d0000000000d5c3650000000000d5fa260000000000d6483d0000000000d680d90000000000d671b20000000000d621a90000000000d5cfa70000000000e4e9e90000000000f424270000000000e4e1e7,
    KroneckerCfg.PowStep.sq 0xc1d69000000000001f54e000000000002d33b0000000000021e8f000000000009b74e0000000000055c2b0000000000082fc5000000000002cb97000000000009590b0000000000017fb20000000000076da0 0xac3800000000000ed9200000000000072851000000000009daf800000000000cc08500000000000cb5ba00000000000eae7a000000000001f62a00000000000e0d7a00000000000d45f8000000000002f1aa000000000002c015 0xd59faa0000000000d59faa0000000000d5a6420000000000d5a9b60000000000d6d0920000000000d79c330000000000e510450000000000f094af0000000000fdb1b500000000010a4ed9000000000108a95000000000010c4ca4000000000114f02a00000000011903df00000000011257aa00000000010950660000000000f9a3570000000000eebd270000000000ed27530000000000e7713b0000000000de7f8d0000000000d858290000000000d6cd7a0000000000d5bd300000000000d5ac53,
    KroneckerCfg.PowStep.sq 0xb61bb00000000000b720200000000000425ca00000000000c83de00000000000281ac00000000000b4ef90000000000030bce0000000000088bc20000000000036b22000000000000316e0000000000030623 0x63222000000000007fa51000000000003889e000000000007386400000000000a988600000000000ee3d700000000000c8209000000000003ec05000000000002ac63000000000009276000000000000c041800000000000bb0fe 0xd59faa0000000000d59faa0000000000d5a7410000000000d6eed40000000000e4b40c0000000000e46c200000000000ed49210000000000f8cec7000000000101fb7e00000000010ec400000000000103876300000000011c31180000000001228efd000000000115efef000000000117c41300000000010d609400000000010f80d80000000000fc47c60000000000f039a20000000000f41f0b0000000000e74cad0000000000dfcfb30000000000dafa000000000000d6af590000000000d61e91,
    KroneckerCfg.PowStep.sq 0x1a560000000000006301700000000000abd55000000000007ebcf0000000000092d8a000000000008225f00000000000bc6360000000000010596000000000003b10000000000000b9c5b00000000000ef2b7 0x6c86000000000000dca58000000000009f62d00000000000907cf00000000000821d000000000000556070000000000030fa70000000000024cc600000000000ec42300000000000ee3d700000000000a608000000000000df225 0xd59faa0000000000d59faa0000000000d823b60000000000dc1a390000000000dcaa160000000000df2ea90000000000e698c80000000000f023bd0000000000f7ace60000000000f6cfd60000000000f723640000000001022f9b00000000010dce000000000001104f88000000000105b2820000000000fec53e000000000108a1c700000000010db174000000000105508b0000000000f22ce50000000000e555e60000000000e823210000000000ed1d040000000000e8097b0000000000de94e5,
    KroneckerCfg.PowStep.mulX 0x6c860 0xdca58000000000009f62d00000000000907cf00000000000821d000000000000556070000000000030fa70000000000024cc600000000000ec42300000000000ee3d700000000000a608000000000000729c5000000000001b183 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59fa9,
    KroneckerCfg.PowStep.sq 0x23ff2000000000004932100000000000763e40000000000099fb900000000000cd88e0000000000037c4d00000000000cc88100000000000cc274000000000005aaad000000000006dc8f00000000000948b1 0xdc00e000000000006cb54000000000004ea2000000000000f1e9600000000000d1b22000000000005a82e00000000000b518a00000000000c4a8b000000000002b35300000000000e7305000000000003dc060000000000014a96 0xd59faa0000000000d59faa0000000000e216440000000000e7a12f0000000000ec73310000000000f01d190000000000ef3b2b0000000000ebbfdd0000000000e86d770000000000fca0b800000000010bab3c000000000111e46b000000000113b4dc00000000010970fa0000000000fc0f330000000000f0f2480000000000f3614e0000000000f9a0f20000000000fb138a0000000000f840090000000000edf0270000000000e2abe00000000000db4a230000000000d736ad0000000000d5cfc5,
    KroneckerCfg.PowStep.sq 0xc2ac00000000000d20c500000000000b2f8300000000000de34600000000000859de000000000007237800000000000188ec00000000000d705a00000000000e90a8000000000009e77d00000000000ca4d6 0xd65fe00000000000d935f00000000000311d800000000000eae15000000000000305d00000000000641f000000000000bfc42000000000006b93c000000000006660200000000000eba3f000000000005654d0000000000088450 0xd59faa0000000000d59faa0000000000e203b20000000000e1de630000000000e181990000000000f53fe00000000000fc4a980000000000f53aca0000000001067bea00000000011378c000000000010331da00000000011a22a700000000011915b80000000001078dbc00000000010c0ae600000000010b29770000000000f76eea0000000000f47d7f0000000000f4101b0000000000e2df1e0000000000e6c0bb0000000000dd63e00000000000d90ba60000000000d646e30000000000d5bba2,
    KroneckerCfg.PowStep.sq 0xa16260000000000080332000000000003052b00000000000a2d03000000000005e3d7000000000002b31c00000000000b9d7500000000000b7f7200000000000e36f4000000000000c295000000000004cc6f 0xb4e300000000000a90eb00000000000126be00000000000d4ad1000000000007d87a0000000000051e2f00000000000cc701000000000009d9d700000000000154c100000000000afc2100000000000a28e20000000000005603 0xd59faa0000000000d59faa0000000000e163740000000000ed76f00000000000e717bc0000000000f4ddbd0000000000f0b1c30000000000e6db08000000000104016e0000000000f9a39e0000000000fdb071000000000114cb5f00000000010bae0300000000010a6a5d0000000001125fd10000000000f39b830000000000ff3d0a0000000000f708f10000000000f4bf570000000000f41c0c0000000000efde800000000000e72e990000000000e7f8e30000000000dba5a10000000000da609f,
    KroneckerCfg.PowStep.mulX 0xb4e3 0xa90eb00000000000126be00000000000d4ad1000000000007d87a0000000000051e2f00000000000cc701000000000009d9d700000000000154c100000000000afc2100000000000a28e200000000000ee36300000000000dd87d 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59fa90000000000d59fa9,
    KroneckerCfg.PowStep.sq 0x6e1b0000000000046a0100000000000c8e3200000000000d823f000000000006e4be0000000000050ac200000000000ca51e0000000000023a3300000000000184ef00000000000d4b1e000000000008d158 0x8789400000000000449ac0000000000061c2800000000000ebf9c0000000000068cb700000000000b35f900000000000ef049000000000002ca86000000000005c64d000000000008f30b000000000007623c0000000000029df4 0xd59faa0000000000d59faa0000000000dcf0b40000000000d737db0000000000e81e820000000000e27ebd0000000000e979810000000000f5c2ae0000000000f225280000000000f47a510000000001050e6c0000000000fa5f3c00000000011197230000000001196ed700000000010c0ea2000000000117fcac00000000010d29d0000000000106e147000000000109b7300000000000f8b9f10000000000f43d6f0000000000fd62760000000000f6967c0000000000f0a4740000000000e22fe1,
    KroneckerCfg.PowStep.sq 0x3f6a1000000000002b45d000000000003cf21000000000004eaa8000000000003e97d00000000000579230000000000041b2a0000000000066ac5000000000001b522000000000003cc78000000000008453d 0xa2959000000000002d9f20000000000092f7d000000000007d2bf000000000003161e0000000000065b2f00000000000eae55000000000000d6ee000000000001d27f00000000000aee2e00000000000dcd5600000000000c8a27 0xd59faa0000000000d59faa0000000000da538f0000000000da626b0000000000dd9ccf0000000000e96ed20000000000e7a1930000000000f1903900000000010002dc0000000000f6c1f30000000001020cef00000000010b8b04000000000101eec80000000001075b36000000000105fdd80000000000fba0520000000000f9fd3b0000000000f65b170000000000ed62d50000000000e439050000000000e16b280000000000e044010000000000dc44340000000000d828090000000000d6128f,
    KroneckerCfg.PowStep.sq 0x64ba600000000000334a800000000000d36be00000000000cca62000000000008939e00000000000b0db800000000000a5c2300000000000c2143000000000002d39d00000000000b80890000000000055238 0xe351900000000000e83030000000000001c0b00000000000defba00000000000615190000000000041caf000000000003acef00000000000283cb0000000000010d8d00000000000bd72c00000000000e9a1900000000000d51bf 0xd59faa0000000000d59faa0000000000dc64030000000000d96bde0000000000e263fa0000000000e379ea0000000000e2300b0000000000e8a9660000000000f3478a0000000000e70bc70000000000f12e850000000000f77fb10000000000f7bbab000000000107150b000000000105b26c0000000000fa6dd70000000000f4b96a0000000000fb6db90000000000fc0cc60000000000f1e1fa0000000000e221420000000000ec64780000000000f412bd0000000000ec4f050000000000dfedc0,
    KroneckerCfg.PowStep.sq 0x5840000000000003e52f00000000000b102700000000000741bc00000000000acdbc00000000000bdb86000000000001d63500000000000839d50000000000090688000000000007709c0000000000092387 0xe301a00000000000c860d00000000000e564800000000000c3df30000000000003566000000000007397e00000000000acad00000000000091038000000000008178200000000000a799d000000000005fad700000000000302f1 0xd59faa0000000000d59faa0000000000e2da250000000000f0a5b70000000000e3a1020000000000efc8c80000000000fb75930000000000e90ce80000000000f11b090000000000ec77ad0000000000e65b430000000000f7b43c00000000010ffbee00000000011047b4000000000107e06d0000000000fbb4dd000000000100e5f20000000000ee29e20000000000e7d0010000000000e27ccf0000000000e537990000000000ee1f980000000000f8449a0000000000ef1d920000000000e14000,
    KroneckerCfg.PowStep.sq 0xe079a00000000000c563100000000000bb321000000000007cffe00000000000b6584000000000004c8520000000000065b5700000000000337bc00000000000eae0300000000000b0ba90000000000065465 0x3090b000000000009d56e000000000003185e00000000000d0fd200000000000c57c000000000000d72d300000000000a547500000000000285970000000000028e1100000000000a0f87000000000003d69a0000000000066025 0xd59faa0000000000d59faa0000000000e2d0d80000000000ece9bb0000000000fa9062000000000103ec640000000000f793e00000000000fa67f00000000000ffc4140000000001061ac20000000001136cb9000000000118eea700000000011367390000000001102cf50000000001070c890000000000f9a5b90000000000f55e460000000000f3cc7a0000000000f1ab4b0000000000ec18e60000000000e6bc060000000000e107240000000000dc1a110000000000d7fbe90000000000d637d0,
    KroneckerCfg.PowStep.mulX 0x3090b 0x9d56e000000000003185e00000000000d0fd200000000000c57c000000000000d72d300000000000a547500000000000285970000000000028e1100000000000a0f87000000000003d69a000000000003571a000000000009302d 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59fa9,
    KroneckerCfg.PowStep.sq 0x5b9e00000000000479e400000000000337cd00000000000e899000000000000bfa4c0000000000031c96000000000007b6690000000000017969000000000000b7bb00000000000b1338000000000008062b 0x4b68600000000000d4c89000000000003180000000000000f044b00000000000730ce0000000000030a0f000000000004866e00000000000e4d73000000000004352a00000000000517fc00000000000c162500000000000deef9 0xd59faa0000000000d59faa0000000000dbf60c0000000000d99cf60000000000e7164f0000000000ead4e20000000000f7256e0000000000fd86780000000000fe12bb00000000010161c300000000010482780000000000f950ac0000000000fc483600000000010196460000000000fae3ba0000000000fffd6f0000000000f353840000000000eefaf00000000000eb163c0000000000ded73b0000000000de121e0000000000e36b970000000000dafa340000000000d9a5760000000000db2808,
    KroneckerCfg.PowStep.mulX 0x4b686 0xd4c89000000000003180000000000000f044b00000000000730ce0000000000030a0f000000000004866e00000000000e4d73000000000004352a00000000000517fc00000000000c16250000000000093873000000000005d537 0xd59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59faa0000000000d59fa9
  ]
  frobCmds := [
    KroneckerCfg.FrobCmd.mkBaby 0 [
      (0x48b91000000000006475c000000000006cd2300000000000de0eb000000000006fdc400000000000cc17c00000000000e74360000000000063b400000000000026bdc00000000000ec58000000000000d2516, 0x1be20000000000071a27000000000007dea200000000000071fc00000000000efcb80000000000008e8e000000000005b19700000000000381fa000000000001d46500000000000d896800000000000bacc300000000000cd0c7, 0xd59faa0000000000d59faa0000000000e136ea0000000000db04360000000000f06d4b0000000000e83f450000000000ec9dab0000000000ece5a60000000000f9c2a40000000000ee876e0000000001013af700000000010452640000000000ffa0d400000000010a478d00000000010775b00000000000f984bb0000000000f0ac0d0000000000f6e2200000000000f2bc120000000000edb67d0000000000e891f70000000000e820010000000000e46f8f0000000000dcac450000000000d7da74),
      (0x2cdcb000000000007404a00000000000841d50000000000032b9c000000000004a5e400000000000544b9000000000003e86f000000000008550c00000000000ad4c8000000000008182c00000000000c4c83, 0x8734900000000000f161200000000000b3b3d00000000000648c2000000000006210600000000000e915d0000000000085e1b00000000000467aa0000000000094a9a00000000000a457d00000000000ca6ca0000000000016367, 0xd59faa0000000000d59faa0000000000d5b7f70000000000dbd5f10000000000de079b0000000000dea5ed0000000000ede3b80000000000debdc80000000000ed6f1c0000000000ea8e350000000000ea48a80000000000f187260000000000fdc91d0000000001031a120000000000fdcfd80000000000ff2b410000000000f040da0000000000f493f20000000000ef24900000000000ef1e9f0000000000ea394b0000000000ec07560000000000ec01130000000000e1d4a10000000000da85c6),
      (0xdd08a00000000000f01c200000000000e4df500000000000e3b6000000000000befda0000000000055e040000000000077dec000000000003b2bc0000000000031ba300000000000230540000000000027c96, 0x2d86200000000000354980000000000067cc6000000000009dbba000000000006fcca00000000000914f2000000000005126000000000000b0955000000000006bbb500000000000298cd00000000000dda7700000000000010a4, 0xd59faa0000000000d59faa0000000000dcfd170000000000e47c4a0000000000eac99b0000000000f034fc0000000000f015d40000000000f48d1d0000000000f77ebf00000000010170110000000001024ebb0000000001022c9900000000011038fa000000000111ee1f000000000109ca800000000000f9ff7a0000000000fa34b50000000000f9160e0000000000f5f1340000000000eb10040000000000e9aa080000000000e9ddeb0000000000e24b710000000000db4c7c0000000000d62785)
    ],
    KroneckerCfg.FrobCmd.compose 0 0
      [
        (0x3a3910000000000007930000000000009f61c000000000006c72d0000000000047306000000000008aa2b000000000005bd61000000000007a2bb00000000000eaba800000000000d286f000000000006212f000000000007e5a1, 0xaf18000000000000c87f90000000000130e99000000000006cbab00000000000fc0fd00000000000809db00000000000ff225000000000006ca9f000000000007a0ff000000000015746c0000000000130aeb00000000000e23a6),
        (0xe357800000000000695e600000000000bb597000000000005b7e900000000000ca98a00000000000872da0000000000067968000000000007d44d000000000004b78d00000000000d992400000000000ba0e70000000000070f56, 0xe2e5200000000000802ce000000000012a5830000000000081fad000000000008839f0000000000074eed000000000010c2e8000000000005dc910000000000072af100000000001163aa00000000000e9ff60000000000098b5c),
        (0xb54a3000000000009bfe000000000000054b900000000000c5c2a000000000006c647000000000003930f00000000000c44900000000000089ea3000000000001546d000000000007613500000000000bb53c00000000000dc328, 0x14799b000000000011a21600000000001a29b700000000000ca4d600000000000b5f1c000000000011435000000000001685dc000000000008b0f700000000000d7b5b000000000017976d00000000001677c50000000000098c76)
      ]
      [
        (0x5244c000000000003f34b00000000000e98cf000000000004cfa200000000000e1b9c000000000001b6df0000000000055e730000000000085bcc00000000000aee17000000000005b6f300000000000ac123, 0xc22dd000000000005307100000000000da66800000000000202710000000000037f29000000000002e1f5000000000000b53600000000000429aa00000000000f0ec000000000000965b6000000000006856b000000000003e36d, 0xd59faa0000000000d59faa0000000000d7bc880000000000d9ea290000000000dca1710000000000e377520000000000e5367c0000000000e8722b0000000000ed47090000000000f1190f0000000000f5e5f80000000000f320ad0000000000fe94b30000000000fe7d2b0000000000f435cb000000000100e6b40000000000fb2b910000000000ef79740000000000f440330000000000ee06e60000000000e73e790000000000e4650d0000000000e2a0790000000000e22b130000000000d5aeab),
        (0x90e24000000000009a8840000000000094e860000000000001070000000000006342200000000000e85f30000000000028b77000000000007cadd0000000000026aaf00000000000666f100000000000c7538, 0x9a9700000000000d5023000000000003412400000000000eb2a600000000000b9ab700000000000491ab00000000000a3da4000000000007ee0d000000000005db9e0000000000075e110000000000097dc4000000000006e951, 0xd59faa0000000000d59faa0000000000d7e2fc0000000000d93d7c0000000000de761a0000000000e306580000000000e56d860000000000ea327d0000000000e68aff0000000000ed96180000000000ebf23d0000000000ef2fd90000000000f88ff90000000000f348850000000000f94f280000000000ee66910000000000ecb7930000000000ede3ae0000000000e8e9050000000000e61fdb0000000000ea99f50000000000e10b930000000000dc3ef90000000000d92e820000000000d5a3e6)
      ],
    KroneckerCfg.FrobCmd.mkBaby 0 [
      (0x2af3700000000000c8c0a00000000000a5e9600000000000421d80000000000012ed6000000000005ce1100000000000caa3200000000000e3e8b000000000004f2260000000000011bd20000000000039bbf, 0x42eb600000000000279a500000000000b9bcf000000000007b03b00000000000a5b1900000000000efcb30000000000082fe400000000000abcf7000000000007ce9b0000000000042a330000000000098ba00000000000014a71, 0xd59faa0000000000d59faa0000000000d5a5c80000000000d6ad6a0000000000e17f230000000000dc77460000000000f0e22a0000000000f0810b0000000000f183b60000000001006cef0000000000f9eb950000000000fe7d40000000000105f35e0000000001075ac7000000000108751700000000010436ed000000000101c5460000000000f5cc330000000000f068b60000000000ee6c260000000000e7a6e10000000000e418790000000000e233950000000000de38c10000000000d8c110),
      (0x8747d000000000002b77500000000000e89d000000000000b0a24000000000002a167000000000000a3ef00000000000ca5040000000000064363000000000001405500000000000dc0c100000000000d52b5, 0x8da5100000000000488fb00000000000c4892000000000002ed3a000000000007c4e1000000000007eb1400000000000dc7790000000000034fc700000000000c759f0000000000055fa000000000000b795f000000000001c1d9, 0xd59faa0000000000d59faa0000000000d5ca090000000000d95eea0000000000d9227a0000000000e49ce40000000000e4c8490000000000ef355e0000000000f903bf0000000000f7856a00000000010458320000000001036ffe0000000001038e7d00000000010c75c2000000000103435c000000000104daa60000000000fe7f280000000000f667790000000000f2a4c10000000000eb34e40000000000e5b0950000000000e0dad30000000000de121d0000000000dac0040000000000d63554),
      (0x6a6b70000000000022697000000000000a4d600000000000f20fc00000000000767db00000000000ac419000000000004c5ce00000000000be09b00000000000ce40500000000000476df000000000000d67a, 0x1610d00000000000d980f00000000000a86ba0000000000024ba80000000000065d96000000000006821d000000000008189000000000000d59e30000000000040318000000000001e7ff000000000003fca90000000000051432, 0xd59faa0000000000d59faa0000000000d5f95a0000000000dd86ed0000000000dbf4690000000000e9f3800000000000e634930000000000ef45700000000000f231d20000000000f87f4e0000000000f85b2f00000000010565b60000000001009c4500000000010abba4000000000104b33e0000000001006d3d0000000000fb016c0000000000f4d8880000000000f32ec60000000000ed25530000000000e6c94a0000000000e4d2fd0000000000e00b090000000000dbe9f00000000000d66b6b)
    ],
    KroneckerCfg.FrobCmd.compose 0 0
      [
        (0xdcb6f00000000000572b8000000000008c17b0000000000052ce600000000000805ae0000000000029ab600000000000a8148000000000004d63f00000000000e561300000000000ca1f7000000000006f8b20000000000007ba3, 0x5cb2b00000000000b379100000000000c585000000000000dfa6300000000000f336700000000000d1e3b00000000000f9cde00000000000b637a00000000000c3246000000000008a81000000000000eeae000000000000598cb),
        (0xc2a8900000000000bb3d9000000000000cad1000000000002088500000000000de32300000000000099d6000000000008937c00000000000317a2000000000001c39600000000000223e4000000000001513e0000000000028d42, 0x863e400000000000d1ffd00000000000f007600000000000e6466000000000010cc2100000000000d9371000000000013cdb500000000000b0e5000000000000fbe9c00000000000a473b000000000011f4490000000000065c83),
        (0xb552600000000000d10bb0000000000054887000000000003d6aa0000000000027dd6000000000000ae28000000000000577b00000000000c9fe700000000000ef8c200000000000cc8aa00000000000502c200000000000c5ed1, 0x420d50000000000052daf00000000000b4efc000000000009f56700000000000bd15800000000000e5d23000000000009df6000000000000b30f10000000000088dd00000000000056af100000000000ace7d000000000002ab79)
      ]
      [
        (0x36f0f00000000000ee3010000000000066d8300000000000a6c23000000000000c71e00000000000b410f00000000000943fd0000000000057ca700000000000bfda80000000000066729000000000002534b, 0x1d11900000000000040d500000000000cb5870000000000094ad7000000000004de510000000000014064000000000001856d00000000000f16f4000000000003735400000000000b4a6100000000000ad6030000000000033cc8, 0xd59faa0000000000d59faa0000000000d6a5df0000000000e0e6920000000000e98f0d0000000000e5653c0000000000e39b420000000000e5a1bf0000000000e658af0000000000ec9db00000000000f6741a0000000000f9bc180000000000f8c9ee0000000000f715eb0000000000f94b900000000000f4e1020000000000f41ef80000000000f52c610000000000ee92d40000000000e937290000000000eb79dc0000000000e1d36a0000000000dcbbbf0000000000da86130000000000d9bdbc),
        (0x2c4ea0000000000023226000000000004074500000000000ad74a00000000000c724800000000000832650000000000084a7700000000000c340200000000000a4872000000000002e42e00000000000a5a16, 0xb122d00000000000c86e700000000000497bb00000000000ac3b2000000000002291900000000000c0e5b000000000000a2aa00000000000389880000000000000535000000000000df8f000000000001cb3e000000000008e079, 0xd59faa0000000000d59faa0000000000d5c9b30000000000d743e00000000000d840530000000000e23be60000000000e7e7d00000000000e346df0000000000e201a30000000000e4f5b10000000000f20da20000000000f74c960000000000f50acb0000000000f872830000000000f14e270000000000f09a060000000000f366ec0000000000eab5f10000000000ea3d380000000000e8abe20000000000e2a3e00000000000dbed5c0000000000dc9e130000000000da138a0000000000d6b384)
      ],
    KroneckerCfg.FrobCmd.mkBaby 0 [
      (0xbc83000000000000f39ed000000000001c76400000000000e295a0000000000093efc0000000000002ca3000000000009cd060000000000094cfb00000000000ce66100000000000bd59400000000000715f7, 0x75cc2000000000004a0da000000000002826800000000000637c800000000000a1b8200000000000647c900000000000a5fef000000000006460b00000000000a6df000000000000a33d7000000000004e4070000000000094abd, 0xd59faa0000000000d59faa0000000000dda7fd0000000000e7cd2d0000000000e692830000000000ecc8e60000000000ebd0cb0000000000f125410000000000f33c400000000000e61b070000000000ed28d80000000000dd5d3c0000000000e85e800000000000e802ac0000000000ec21f10000000000de12860000000000e4db960000000000db0dea0000000000e4348b0000000000d7326f0000000000d9cb430000000000d5da470000000000d6d9c10000000000d7b5fc0000000000dac9ac),
      (0xd992c000000000000ed6c000000000004efe600000000000b240400000000000c981c00000000000a4d140000000000088090000000000001ce9300000000000e06bf00000000000cbdb200000000000664c3, 0x5738800000000000398ac000000000000fb32000000000003176e0000000000089935000000000008e63100000000000a89c800000000000b6f7f0000000000078d8a000000000005e7ab00000000000a26e200000000000a1553, 0xd59faa0000000000d59faa0000000000daf7240000000000df06a60000000000dd75c40000000000e2c8340000000000e71fe60000000000ec97a70000000000ee0df00000000000f079da0000000000f16ced0000000000f8f0570000000000f28a470000000000fb7a5b0000000000f1998d0000000000eaffe10000000000ebffec0000000000e4ddd70000000000e4c7c20000000000de87240000000000dd3e710000000000dd2ec90000000000dcaa6d0000000000d98fae0000000000db077e),
      (0xe961900000000000159f000000000000d60f6000000000006d44d00000000000c8ef3000000000009c06200000000000aad3f000000000006e92c000000000008412200000000000bdb400000000000043d78, 0x68c14000000000009dafc0000000000060ddf00000000000ebabc00000000000011f600000000000e71e900000000000570c400000000000ef7f000000000000f37e900000000000936210000000000008c1700000000000b167e, 0xd59faa0000000000d59faa0000000000d9942f0000000000dcb5560000000000daedca0000000000dd99b30000000000e2012c0000000000e9941a0000000000ec8d4d0000000000f1f16a0000000000f27bcc0000000000f3b6280000000000f69fb40000000000fc57d80000000000f420190000000000eafb390000000000e9235b0000000000e7bc680000000000e676720000000000e04fe40000000000dfda6a0000000000db4e640000000000dad4570000000000dcb7090000000000db7d59)
    ],
    KroneckerCfg.FrobCmd.compose 0 0
      [
        (0x97165000000000000f4670000000000062b0300000000000080f7000000000006c2c400000000000a4d440000000000093eed00000000000d700e00000000000072fe0000000000088250000000000002506300000000000b2ccf, 0x1baed000000000001be0f000000000000af53000000000001a021000000000000d80b000000000001c9e6000000000000aeb8000000000000ca460000000000009bfe000000000000b1c6000000000000811c00000000000196be),
        (0xe0f9100000000000ea20600000000000586c0000000000008c79600000000000bd4ec00000000000419ec0000000000089b7600000000000616e5000000000008062d00000000000225a800000000000b3f39000000000004fb70, 0x70cc5000000000004b00e0000000000025018000000000005cc7c0000000000094b1b000000000006b96a000000000009b739000000000006b9290000000000094f85000000000008eefa00000000000560560000000000092394),
        (0xd326c00000000000cd29c000000000007062900000000000e9184000000000003abf800000000000afec200000000000dcabf000000000008ee930000000000044332000000000004045e00000000000e16390000000000079a52, 0xd54e300000000000a2df1000000000004278600000000000a967000000000000f2fce00000000000f3dd10000000000105ac000000000000e831700000000000e0c5d00000000000cec4d00000000000bebb40000000000119db7)
      ]
      [
        (0x66da800000000000ed21f00000000000701da000000000007348e00000000000902d7000000000006e6c7000000000001a18b000000000001677f00000000000050bd00000000000ba39000000000000e07e7, 0x14bc00000000000d52d50000000000012fec000000000001972800000000000d1721000000000001f88c000000000006535f0000000000054ffa00000000000ea219000000000007b3320000000000021e15000000000008b2a0, 0xd59faa0000000000d59faa0000000000db49420000000000e3a6350000000000e627d40000000000f23cf00000000000efd5820000000000f5d3590000000001030a0b00000000010281520000000001175c5e00000000010f5309000000000111de2600000000011921c100000000011234af00000000010dd0ae00000000010a390d0000000000fce7810000000000f7e9630000000000f713390000000000f433190000000000e8f3a00000000000dda3350000000000e021ed0000000000db25f4),
        (0x810c100000000000c26080000000000083d00000000000008791b00000000000bef840000000000020fe60000000000050ccc000000000004ae2800000000000e9fa000000000000e1dce000000000005280c, 0x9377c00000000000dcc5d0000000000004be1000000000007e857000000000006e32400000000000a3a46000000000008f185000000000000120f0000000000070c2600000000000ae87900000000000098310000000000035cc6, 0xd59faa0000000000d59faa0000000000d5a88f0000000000db648e0000000000dec54a0000000000dc6ffa0000000000e999b20000000000e0d6d20000000000ecfcb60000000000ef5e360000000000f2e2c700000000010610180000000000f7cac40000000001024cda0000000001048a180000000000fbe4da0000000000f8df0b0000000000fb77dc0000000000f9a05a0000000000f01a3b0000000000e94d1d0000000000ea7c6d0000000000e08ba20000000000d7796a0000000000dbf1a5)
      ],
    KroneckerCfg.FrobCmd.compose 1 1
      [
        (0x1cf5600000000000c1de5000000000002ddeb000000000001772b00000000000315bb00000000000cc6ad00000000000cbb4a00000000000a697800000000000d8e3700000000000f0779000000000005003f000000000002e811, 0x5279000000000001b67d00000000000110380000000000022c00000000000001f7a100000000000167ca000000000001b0dd0000000000018d1e00000000000126ef0000000000011c96000000000001ad6c000000000000e386),
        (0xf22ba00000000000e5ccf0000000000025e0e0000000000067c3f000000000000d90000000000000bbf490000000000056a34000000000003d37d0000000000050282000000000000045d000000000002fe2200000000000ede52, 0x4954d00000000000326f300000000000b0bfb00000000000719e0000000000009c3f600000000000d271e000000000008d89b000000000009488b0000000000082d2e0000000000045bba0000000000098fcf0000000000018e74),
        (0x1eaed00000000000d478b00000000000cabde000000000007e1180000000000031ee90000000000079fb000000000000651d400000000000f3dda00000000000192a00000000000060eda00000000000bf58a0000000000062a1a, 0xa09dd00000000000954580000000000136c0b00000000000cdbf3000000000011a1a00000000000136c96000000000013cd1300000000000d9aeb000000000011365e000000000009891200000000001304a70000000000046a35)
      ]
      [
        (0xbe26f0000000000076ddb00000000000519f200000000000d4f3700000000000906f7000000000004845a00000000000998810000000000004e8e000000000008c736000000000007ec6b00000000000a4cf2, 0x3c02600000000000e063a000000000000848a000000000004501700000000000a017400000000000dbea500000000000bcdb300000000000823e9000000000003a99700000000000a3042000000000001612100000000000984b6, 0xd59faa0000000000d59faa0000000000d5cc080000000000d888470000000000e3ec230000000000eb12ed0000000000e876e20000000000e6cae20000000000ec4aea0000000000f3c6810000000001005c2f0000000000fa8c410000000000f368ca0000000000fcd7d30000000000fefe4e0000000000f5291b0000000000f258b80000000000e9b6db0000000000ea67bc0000000000eb3bce0000000000e4671e0000000000dad84d0000000000db88f20000000000db37070000000000d7acee),
        (0x623d9000000000004918c0000000000034bbf00000000000649060000000000008aea000000000004ab2900000000000bb5fc00000000000e2956000000000005038d000000000007cbb2000000000004a571, 0xbc18300000000000845ae00000000000849a20000000000058677000000000001da56000000000003484a00000000000845a400000000000604c200000000000d4714000000000006dde500000000000e819d000000000001e011, 0xd59faa0000000000d59faa0000000000d5f6710000000000da3b8a0000000000e4c0810000000000e0b6af0000000000de66e30000000000ea48860000000000f2aca60000000000f89ace0000000000faf66e0000000000f218f90000000000f9503e0000000000fde1aa0000000000ffd9800000000000f705190000000000ede9ba0000000000ed546f0000000000ecf8140000000000e512b30000000000e341050000000000dc2e0d0000000000da907f0000000000d891e10000000000d8cab8)
      ],
    KroneckerCfg.FrobCmd.compose 1 0
      [
        (0x40509000000000007c3bf00000000000e2e72000000000000307e0000000000014e8c0000000000010b42000000000006323d000000000001d75e00000000000893a8000000000009bf540000000000079ff900000000000adc9f, 0x83652000000000005752e0000000000026d0f0000000000064ad000000000000b47ef00000000000911d000000000000c4efc000000000009e77d00000000000af1e300000000000a0e04000000000008414000000000000ba53d),
        (0x284ff0000000000046c840000000000049e20000000000003d3f500000000000d7ecd000000000000702600000000000d65e1000000000009817b00000000000c3cb400000000000b54a70000000000049a6d000000000008bcea, 0xde25a00000000000c1159000000000004d11500000000000bdf4f00000000000bec1000000000000f4ae900000000000c153900000000000b709900000000000a695f00000000000a03fe000000000008e96900000000000ffb74),
        (0x1dbdf000000000001590100000000000c5f2a0000000000036fe80000000000005f9e000000000005d872000000000006592800000000000b5a7b00000000000ea7f7000000000002758f000000000006cf4f000000000000b5e7, 0xa2a5800000000000699d8000000000002f37b000000000007b2fe00000000000e602b00000000000b49ee00000000000fc26700000000000ca63000000000000dfe6200000000000ccf4500000000000a96e600000000000eaa62)
      ]
      [
        (0x2931f00000000000920af000000000005650000000000000115e300000000000d990700000000000e105d00000000000c052400000000000c671e00000000000bd0c6000000000003dbaa0000000000047e92, 0xaab24000000000000d39500000000000d64f50000000000043bc800000000000befb10000000000052847000000000000095b00000000000e9708000000000005378200000000000dd49200000000000c0c4600000000000eefb1, 0xd59faa0000000000d59faa0000000000d66bd90000000000d7670d0000000000dc8a410000000000e16b120000000000de38d90000000000e771fa0000000000e195a70000000000ef4e900000000000f63fd10000000000fafc79000000000101320d0000000000fe42240000000000f1d780000000000103cf1b0000000000f567370000000000faf6dd0000000000f515490000000000ece0af0000000000e75f640000000000e52e6d0000000000d815750000000000da98f60000000000d623d7),
        (0x61f900000000000766ff000000000001a3bf00000000000add5d00000000000195eb000000000001fff7000000000007eb2600000000000a04d1000000000004219300000000000ecf7000000000000d5183, 0x10000000000000000, 0xd59faa0000000000d59faa0000000000da33870000000000dcde710000000000e023390000000000eab7b80000000000e3a4120000000000f842370000000000e670d6000000000100ef7d0000000000fa9156000000000105fd0a00000000010f694400000000011013bd000000000113d9cc000000000107a7720000000001080434000000000102940900000000010762bf0000000000f842bb0000000001036e070000000000f0148e0000000000e91f510000000000dee9fa0000000000e07a27)
      ]
  ]
  finalIdx := 0
  bezWitnesses := [
    ⟨1, 0x7459600000000000654320000000000043985000000000005ba04000000000009b86900000000000e7e790000000000072075000000000006c0ab000000000004f527000000000009ebff0000000000005bda0000000000041f69, 0xee1af000000000008fe9b00000000000c7ad6000000000000b28100000000000c49ae00000000000879fa00000000000ad3a900000000000b466f00000000000ba0350000000000066075000000000008f455, 0xd59faa0000000000d59faa0000000000db39e50000000000de71210000000000e042590000000000e265850000000000e5afb90000000000ed086c0000000000f024440000000000f1fc310000000000f3bfe30000000000f79ae90000000000f95da80000000000fc048c0000000000f71c620000000000f7af8a0000000000f550750000000000f597b40000000000ea87240000000000ea29090000000000e191f10000000000e36a160000000000d90a1b0000000000d996510000000000d62160⟩,
    ⟨3, 0x744a800000000000bfdc2000000000007c1d9000000000003e6460000000000007ee00000000000061d0800000000000d4153000000000001be0100000000000f2531000000000009fe340000000000053a9400000000000eb15b, 0xb2e3500000000000ca42c0000000000006c6400000000000789e1000000000001c8f20000000000097b46000000000009bb0b000000000002f20000000000000b3e030000000000013e3000000000000c8c04, 0xd59faa0000000000d59faa0000000000dae5a90000000000e44a740000000000e748af0000000000e78ed60000000000e502030000000000e88d7e0000000000f209090000000000ecd3270000000000f09bce0000000000f6d5380000000000f0977700000000010371ef0000000000f7e9480000000000f344e10000000000ec5a840000000000e187c90000000000e900640000000000e03e6a0000000000dc67160000000000dfed9b0000000000dce48b0000000000da64970000000000de2bd8⟩
  ]

theorem f_deg12_pack_eq : pack (2 ^ 64) f_deg12_coeffs = f_deg12_nat := by decide +kernel

theorem f_deg12_coeffs_lt : ∀ c ∈ f_deg12_coeffs, c < 2 ^ 64 := by decide +kernel

theorem f_deg12_zmodP_eq_toPoly :
    cfg_deg12.zmodP f_deg12_nat = toPoly 1000003 f_deg12_coeffs := by
  rw [← f_deg12_pack_eq]
  exact decodePoly_pack_eq_toPoly (by norm_num) f_deg12_coeffs f_deg12_coeffs_lt (by decide +kernel)

theorem f_deg12_toPoly_eq :
    toPoly 1000003 f_deg12_coeffs =
      (Polynomial.X ^ 12 + Polynomial.X + Polynomial.C 2 : Polynomial (ZMod 1000003)) := by
  simp only [f_deg12_coeffs, toPoly_cons, toPoly_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    map_zero, map_one, mul_zero, add_zero, zero_add]
  ring

theorem cert_deg12_ok :
    cfg_deg12.checkGeneralRabinCert f_deg12_nat [(2, 2), (3, 1)] cert_deg12 = true := by
  decide +kernel

/-- Concrete end-to-end composite-degree (`d = 12 = 2^2 * 3`) irreducibility certificate:
    `X^12 + X + 2` is irreducible in `(ZMod 1000003)[X]`. -/
theorem example_deg12_irreducible :
    Irreducible (Polynomial.X ^ 12 + Polynomial.X + Polynomial.C 2 : Polynomial (ZMod 1000003)) := by
  rw [← f_deg12_toPoly_eq, ← f_deg12_zmodP_eq_toPoly]
  refine @irreducible_of_generalRabinCert cfg_deg12 f_deg12_nat [(2, 2), (3, 1)] cert_deg12
    instFactExamplePrime1000003 ?_ (by decide) cert_deg12_ok
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl <;> norm_num

end ConcreteExamples

end KroneckerFpCertV2

#print axioms KroneckerFpCertV2.natPoly_eq_of_eval_eq
#print axioms KroneckerFpCertV2.kronecker_mul_nat_sound
#print axioms KroneckerFpCertV2.kronecker_mul_zmod_sound
#print axioms KroneckerFpCertV2.toPoly_derivList
#print axioms KroneckerFpCertV2.eval_toPoly_eq_evalListMod
#print axioms KroneckerFpCertV2.coeff_decodeNatPoly_lt_of_land
#print axioms KroneckerFpCertV2.KroneckerCfg.checkMulMod_sound
#print axioms KroneckerFpCertV2.KroneckerCfg.checkFactorChain_sound
#print axioms KroneckerFpCertV2.KroneckerCfg.checkBezoutSubX_sound
#print axioms KroneckerFpCertV2.KroneckerCfg.checkBezoutOne_sound
#print axioms KroneckerFpCertV2.KroneckerCfg.checkExactPow_sound
#print axioms KroneckerFpCertV2.rabin_irreducible_general
#print axioms KroneckerFpCertV2.rabin_irreducible_prime_pow
#print axioms KroneckerFpCertV2.irreducible_of_generalRabinCert
#print axioms KroneckerFpCertV2.irreducible_of_rabinCert
#print axioms KroneckerFpCertV2.example_deg6_irreducible
#print axioms KroneckerFpCertV2.example_deg12_irreducible
