# T5 — Paper 4, exact genus 6 631: report

Track T5, campaign `math_science_campaign_20261127`. Author: Claude Opus 5.5. The independent
DVR replay (OpenAI Codex) is still to come. Everything lives in
`T5_paper4_genus_6631/`. The read-only inputs
(`baseline_scripts/`, `companion_tables/`, `p4_06_125places/`) were not modified. Their
P4-06 artefacts were used through the hashed copies in `lib\` (`logs\copied_from_p4_06.sha256`).

## 1. Executive summary

| | proved δ-units | open δ-units | genus bounds |
|---|---:|---:|---|
| P4-06 baseline | 296 631 / 302 909 | 6 278 | 6 631 ≤ g(C) ≤ 12 909 |
| **T5 new (disjoint)** | **+3 872** | | |
| after T5 | 300 503 / 302 909 | 2 406 | **6 631 ≤ g(C) ≤ 9 037** |

How the new units split by stratum (all are disjoint from P4-06's credited units and from each other):

| stratum | P4-06 open | T5 proved | lemma(s) | still open |
|---|---:|---:|---|---:|
| L± (R² ± 8R − 25 = 0, b = ∞; the "D14" entries) | 4 | **4** | Lemma L± | 0 |
| other_122: R³ reg² | 168 | **168** | Lemma C3 | 0 |
| other_122: R⁴ reg¹ | 280 | **280** | Lemma C4 | 0 |
| other_122: R² reg³ | 228 | **228** | Lemma C2 (new) | 0 |
| other_122: all other configurations | 742 | 0 | — | 742 |
| P(R)Q(R) = 0 | 4 856 | **3 192** | Lemma PQ-base | 1 664 |
| **total** | **6 278** | **3 872** | | **2 406** |

The open other_122 units break down as R reg⁴ 136, configurations containing a P/Q-pole cluster 282,
and pure 0ᵏ/25ᵏ/∞ᵏ pole clusters 324, for 742 in total. See §7.

**What counts as "proved".** A unit is credited only when two things hold. (i) Every generator
used at a centre is shown integral at *every* rank-one valuation centred at that closed point. The
proof is by centred-valuation lemmas (Prop. 2.1 of Paper 4 together with the lemmas below), and the
symbolic facts are machine-checked in SymPy over Q, resp. mod p = 1 000 003. (ii) The T5-hardened
exact engine (`lib\p4_alg.py`) computes dim_L(A_c[gens]/A_c) as a certified lower bound: every
counted vector is the principal part of an explicitly built element. Branch orders on the special
branches are only a necessary sanity check (every generator was verified pole-free on all of them).
They are never used as the proof.

## 2. Engine hardening (Codex P4-06 §6)

`lib\p4_alg.py` now has all five §6 fixes. Items 1/2 (the `from_rows` bound `0 < n ≤ prec`; `mu = 1`
in `y_el`/`ypow`) and item 5 (unresolved branch numerators are reported as certified lower bounds
`("ge", avail − ps·q)`, and `orders_nonneg` accepts only certified values) were already in the T5
copy. This session also synced the **valuation-aware precision cap in `Centre.mul`** (a reduction of
y^k with k ≥ mu through `ypow`, which is exact only mod u^prec, caps precision at
ord(p_k) + prec) and the matching **`Centre.div` fixes** (`ypow[j]` used at `min(n, prec)`, truncation
at the product's own precision, `pole_bound ≥ 0`), all taken from
`T1_audit_closure\p4_alg_hardened.py`. The fixes can only *lower* claimed precision, so they never
invent principal parts. Items 3/4 (retry/checkpoint identity, read-only certification) are handled
in the T5 drivers: centres are keyed by (h, kind, centre, mu, δ); on precision exhaustion everything
is rebuilt from the exact rows; the verifier writes nothing.

All engine results credited here were **recomputed from scratch with the synced engine**. They agree
exactly with the pre-sync partial results, which are archived in `logs\pre_mul_sync\`.

## 3. Notation and common tools

Everything is as in Paper 4 / P4-06. Φ′ is the stationary phase, with numerator
F = k_R·Ω·Φ′ = (z − R)·F_*(z) ∈ Z[z, R, b, t]. F_* = ζ∏(z − z_i) is the stationary quartic,
ζ = f₄. τ = ζ(z₁z₂ + z₃z₄) is the D4 pairing coordinate of Γ. h(y) is the cubic jet invariant at a
stationary root y. (G3): the two members of each pair have equal h. Writing Φ′ = ∏_j(z − y_j)·B(z),
the D4-invariant atoms are

* F_fer′ = ζ²(z₁−z₃)(z₁−z₄)(z₂−z₃)(z₂−z₄) (cross product)
* Pr = D₁₂D₃₄ = ζ⁴(z₁−z₂)²(z₃−z₄)²
* S = D₁₂ + D₃₄
* τ̄ = 3τ − f₂ = ζ[(z₁−z₃)(z₂−z₄) + (z₁−z₄)(z₂−z₃)]

These identities are checked by `t5_check_D4_identities.py`. At the singleton R,
g_k = coefficients of F_*(z + R), with g₀ = ζ∏(R − z_i) and g₁/g₀ = −Σ1/(z_i − R).

**Cluster identity (M)** (`t5_T2_cluster_lemmas.py`, `t5_T2_lemma_C2.py`). For a regular cluster of
m stationary roots (B a unit), at y_i with x_j = y_i − y_j and e_k the elementary symmetric functions
of the x_j:

  24 B³ e_{m−1}³ h(y_i) = B² q_m(x) + Θ,  q_m = 18 e_{m−3}e_{m−1} − 20 e_{m−2}².

Θ has integral coefficients; every monomial has total degree ≥ deg q_m + 1 and degree ≤ 2 in each
x_j. This is verified for m = 2 (q₂ = −20), m = 3 (q₃ = −2(10x₁² + 11x₁x₂ + 10x₂²)) and m = 4. So
whenever the initial form of q_m does not vanish, v(h(y_i)) = v(init q_m) − 3Σ_j v(x_j) exactly.

## 4. Target 1 — Lemma L± (4 units)

**Lemma L±.** Let v be any rank-one valuation centred above (L±(R) = 0, b = ∞), L± = R² ± 8R − 25,
e = v(R − r) > 0. Then v(t/b) ≥ −2e. Hence g = L±(R)²·t/b and L±²τ_σ/b are integral.

*Proof.* Suppose v(t/b) < −2e. Then v(t) < v(b) < 0. Put β = b/t and ε = 1/t, so v(β) > 2e and
E = v(ε) > v(β). F_*/t = G₁ + βG_b + εG₀ reduces to

  G₁(r, z) = 12r(r−25)(r²−25)(z−25)(z−r)(z−r′)², with r′ = −25/r.

Its roots are z₂₅ ~ 25, z_q ~ r (simple), and z_a, z_b ~ r′ (a double root). The jets are:

* h(z₂₅) = 1/(12ρ) + O(1) by (L3), γ = −1, with ψ(25) a unit;
* h(z_q) by (L2) for the collision {z_q, R};
* h(z_a), h(z_b) by (L2), with h(z_a) ≠ h(z_b).

The partition {z_a, z_b}|{z₂₅, z_q} is impossible. So z_a ~ z₂₅ and z_b ~ z_q, which gives
3v(x′) = E and v(x′) = v(x). From G₁(R, R) = 12(R−25)²(R²+25)L₊L₋ we get v(x) = e, hence E = 3e and
2e < v(β) < 3e, i.e. B̃ = β/u² has 0 < v(B̃) < e. Second-order expansion with the exact constants
gives the identity (r²/25)⁶ = (B′(r′)/B_q(r))² in Q(√41) (exact). Equating h(z_b) = h(z_q) then
yields either −2 = O(u) or −(3a₂/2c²)B̃ + O(B̃²) = O(u). The second is impossible because
v(B̃) < e and a₂ is a unit. All unit claims are norms in Q(√41), and 41 is a non-square mod p.
Certificate: `certs\T1_Lpm_cert.json` (`t5_T1_Lpm.py`, keys `G1_factor`, `G1RR`, `quad`, `units`,
`exact_identity`).

*Engine.* At both places, t/b has order −2 on both branches, while u²t/b and u²τ/b have order 0.
dim A_c[u²t/b]/A_c = 1 = δ at each of 2 + 2 geometric points, giving **4 units**.

## 5. Target 2 — cluster lemmas on other_122

A rule is applied at a centre only if the reduced configuration equals the lemma's on **every**
special branch through the centre. The reduced configuration is determined by the closed point
(t, resp. t/b, is integral there), so it is the same for every valuation centred at it. In addition:
the base gain is re-derived and must equal P4-06's `proved_per_point`; every generator is checked
pole-free on every special branch; and the certified rank is computed with the hardened engine.
Drivers: `t5_T2_apply.py` (C3, C4, giving `certs\T2_rules.json`) and `t5_T2_apply_C2.py` (C2, giving
`certs\T2_rule_C2.json`; it uses the same `run` routine, and that routine's SHA is pinned in the cert).

### Lemma C3 (R³ reg²; 168 units)

Configuration: R, ξ₁, ξ₂ → r₀ (a regular triple), η₁, η₂ → c ≠ r₀ (an L2 pair).
Let a = ξ₁ − R, b = ξ₂ − R. **Claim:** v(a) = v(b) = v(a + b) = e′, and either
(tight) v(a − b) = C > e′ with 3v(η₁ − η₂) = e′ + 3C, or (equal depth) v(a − b) = e′ with
3v(η₁ − η₂) = 4e′.

*Proof.* (L2) gives h(η₁) = −h(η₂)·(1 + o(1)), so {η₁, η₂} cannot be a pair and the pairing is
{ξ₁, η_α}|{ξ₂, η_β}. Hence h(ξ₁) = −h(ξ₂) at leading order.

* Unequal depths v(a) ≠ v(b): the orders −4A and −A − 3D differ. Excluded.
* Equal depth, with σ = residue of a/b: cancellation needs q₃(σ, σ−1) − σ³q₃(1, 1−σ) = 0, i.e.
  2(σ−1)(10σ⁴ − 21σ³ + 10σ² − 21σ + 10) = 0. The quartic at σ = −1 equals 72 ≢ 0, so v(a + b) = e′.
  The joint vanishing of both initial forms is excluded by the resultant 317 520 ≢ 0 (mod p).
* Tight case: h(ξ_i) = ∓5/(6Ba(a−b)³)(1 + o(1)), giving the stated depth relation.

Under either alternative the following are integral: g₁²/(g₀g₂)@R, g₀/g₁@R, (g₀/g₁)ϑ_R,
Y = F_fer′/(ζg₀) and Z = Y³g₁/g₀. *Engine:* 18 → 32 = δ at all 12 points, giving +14 × 12 = **168**.

### Lemma C4 (R⁴ reg¹; 280 units)

Configuration: R, y₁, y₂, y₃ → r₀ (a regular 4-cluster), r a simple regular root.
Let a_i = y_i − R. **Claim:** v(a_i) = e′ for all i, v(e₁(a)) = e′ and v(e₂(a)) = 2e′.

*Proof.* (M) with m = 4 gives v(h) = −(d₁ + d₂ + 3d₃), and the initial form can vanish only when
d₂ = d₃. The cluster trees are excluded as follows:

* (b-2): a deeper pair seen from y₁ has ratio s, a root of 31s² + 22s + 10. Its resultants with
  3s − 2, s − 1, 3s − 1 (that is, e₁, e₂ and distinctness) are 346, 63, 187, all ≢ 0.
* (b-4), all four points at equal depth: the GF(p) Gröbner bases of
  (q₄⁽¹⁾, Δ₂₃, T·dist − 1, e₁(a)) and of the same ideal with e₂(a) both equal {1}.
* q₄(X, X, X) = −126X⁴ and q₄(A, B, B) = B²(−62A² − 44AB − 20B²) handle the remaining trees.

Integral: g₁²/(g₀g₂)@R, g₀/g₁@R, (g₀/g₁)ϑ_R. *Engine:* 75 → 110 = δ at all 8 points, giving
+35 × 8 = **280**. Certificate: `certs\T2_cluster_lemmas_cert.json`.

### Lemma C2 (R² reg³; 228 units) — new in this session

Configuration on every branch: R and one F_* root ξ → r₀ (a regular 2-cluster), η₁, η₂, η₃ → c ≠ r₀
(a regular 3-cluster), ζ a unit. Let d = v(ξ − R).

**Lemma C2.** All three differences η_a − η_b have the same valuation D > 0, and 3d = 4D.

*Proof.* By (M) with m = 2, v(h(ξ)) = −3d exactly (q₂ = −20). By (G3), ξ is paired with some η_i,
so h(η_j) = h(η_k) for the complementary pair.

* (U1) Unequal depths, with {η_j, η_k} the deep pair (D₂ > D₁). The initial form of q₃ is −20x₁², so
  h(η_j) = −5/(6Bx₁x₂³)(1 + o(1)). For η_k, x₁ ↦ x₁(1 + o(1)) and x₂ ↦ −x₂, so
  h(η_k) = +5/(6Bx₁x₂³)(1 + o(1)). Then h(η_j) − h(η_k) has valuation −D₁ − 3D₂, so it is nonzero
  (p ≠ 2, 3, 5). Excluded.
* (U2) Unequal depths, with deep pair {η_i, η_j}. q₃(X, X) = −62X², so v(h(η_k)) = −4D₁, whereas
  v(h(η_j)) = −D₁ − 3D₂ < −4D₁. Excluded.
* (E) Equal depth D. Scale η_i ↦ 0, η_j ↦ 1, η_k ↦ σ (σ ≠ 0, 1), and write q = 10X² + 11XY + 10Y².
  * The initial forms at η_j, η_k are q(1, 1−σ) and q(σ, σ−1). Both vanish only if the resultant
    317 520 vanishes; it does not (mod p). If exactly one vanishes, the two orders differ.
  * Otherwise the leading coefficients must agree: σ³q(1, 1−σ) + q(σ, σ−1) = 0. Exactly, this is
    **(σ + 1)(10σ⁴ − 41σ³ + 72σ² − 41σ + 10) = 0** (quartic(0) = quartic(1) = 10).
  * On this set the initial form at η_i, q(1, σ), does not vanish: q(1, −1) = 9, and
    Res(q(1, s), quartic) = 119 246 400 ≢ 0. So v(h(η_i)) = 2D − 6D = −4D exactly, and
    h(ξ) = h(η_i) forces 3d = 4D. ∎

*Consequences.* Take the pairing {ξ, η_i}|{η_j, η_k}. Then F_fer′ = ζ²(ξ−η_j)(ξ−η_k)(η_i−η_j)(η_i−η_k)
and Pr = ζ⁴(ξ−η_i)²(η_j−η_k)² both have valuation exactly 2D. τ̄ = ζ[(ξ−η_j)(η_i−η_k) + (ξ−η_k)(η_i−η_j)]
has valuation ≥ D. Also v(g₀) = d and v(g₁/g₀) = −d (the ξ-term dominates). By the ultrametric
inequality the following generators are integral:

| generator | valuation |
|---|---|
| w = g₀/g₁@R | = 4D/3 |
| Y = F_fer′/(ζg₀) | = 2D/3 |
| Z = Y³g₁/g₀ | ≥ 2D/3 |
| A1 = F_fer′²g₁/(ζ²g₀³) | = 0 |
| A2 = τ̄ζg₀/F_fer′ | ≥ D/3 |
| A3 = τ̄²/g₀ | ≥ 2D/3 |
| A4 = τ̄³/g₀² | ≥ D/3 |
| A5 = Pr/g₀ | = 2D/3 |
| A6 = Pr/F_fer′ | = 0 |

Certificate: `certs\T2_lemma_C2_cert.json`, produced by `t5_T2_lemma_C2.py`; it also re-verifies (M)
for m = 2, 3.

*Engine.* A first pass with only {w, Y, Z} gave 48 → 61 / 67 (archived in `logs\C2_first_pass\`).
With A1–A6 added, every centre reaches **48 → 67 = δ** (places of degree 1, 1, 3, 7; 12 points),
giving +19 × 12 = **228**. The observed special-branch orders match the predicted valuations:
A1 and A6 have order 0, and all others are positive.

## 6. Target 3 — P(R)Q(R) = 0

### Lemma PQ-base (`t5_T3_pq_lemma.py`, `certs\T3_pq_lemma_cert.json`)

Let v be centred above a root ρ of P (resp. σ of Q), with e = v(P(R)) > 0. **Claim:**
v(t) ≥ min(0, v(b)). So t and τ_σ are integral at finite b, and t/b and τ_σ/b are integral at b = ∞.

*Proof.* Put s = b − t. There is an exact identity

  F = c₀ + s·c_s + t·c_t,
  c₀ = P(R)Q(R)[RW + (R−25)zPQ],
  c_s = (R−25)Q(R)[P(R)zP′Q(25−z) − RP′(R)W],
  c_t = (R−25)P(R)[Q(R)zPQ′(25−z) − RQ′(R)W],
  W = P(z)Q(z)(25 − z).

Suppose v(t) < min(0, v(b)). Then v(s) = v(t) and t/s → −1, and F/s reduces to −κW with
κ = (ρ−25)Q(ρ)ρP′(ρ) a unit (its norm in Q(i) is a p-unit; p ≡ 3 mod 4). The four F_* roots are
adjacent to the poles ρ̄, σ, σ̄, 25, all at unit distance. The residues of Φ′^# there have values
e, e, e and e − v(t) > e. (L3) with γ = 0 and γ = −1 (6γ² + 6γ + 1 = 1) then gives v(h) = −e at the
three P/Q-adjacent roots and < −e at the 25-adjacent root, which has no partner. Contradiction. The
monic Ferrari cubic then gives τ_σ. ∎

### Base sweep (`t5_T3_pq_base_gain.py`, `certs\T3_pq_base_gain.json`)

With t, τ_σ (resp. t/b, τ_σ/b) integral, the certified gain dim A_c[t, τ_σ]/A_c is computed at all
**58 centres** (δ total **4 856**). Result: **3 192 units proved**, 1 664 still open.

| centre key | gain / δ (per pt) | geom pts | proved units |
|---|---:|---:|---:|
| `P=0|fin|x|mu28|d404` | 316 / 404 | 2 | **632** |
| `Q=0|fin|x|mu28|d404` | 316 / 404 | 2 | **632** |
| `P=0|binf|b=inf|mu26|d326` | 245 / 326 | 2 | **490** |
| `Q=0|binf|b=inf|mu26|d326` | 245 / 326 | 2 | **490** |
| `P=0|fin|x + 62500|mu28|d180` | 109 / 180 | 2 | **218** |
| `Q=0|fin|x + 900003|mu28|d180` | 109 / 180 | 2 | **218** |
| `P=0|fin|x + (420038*z + 833642)|mu21|d63` | 30 / 63 | 2 | **60** |
| `P=0|fin|x + (579965*z + 313420)|mu12|d66` | 30 / 66 | 2 | **60** |
| `Q=0|fin|x + (315295*z + 852944)|mu21|d63` | 30 / 63 | 2 | **60** |
| `Q=0|fin|x + (684708*z + 744708)|mu12|d66` | 30 / 66 | 2 | **60** |
| `P=0|fin|x + (451500*z + 850075)|mu9|d36` | 19 / 36 | 2 | **38** |
| `P=0|fin|x + (452383*z + 100800)|mu9|d36` | 19 / 36 | 2 | **38** |
| `Q=0|fin|x + (536813*z + 786945)|mu9|d36` | 19 / 36 | 2 | **38** |
| `Q=0|fin|x + (64140*z + 166209)|mu9|d36` | 19 / 36 | 2 | **38** |
| `P=0|fin|x + (68960*z + 684713)|mu10|d20` | 9 / 20 | 2 | **18** |
| `P=0|fin|x + (931043*z + 270953)|mu10|d20` | 9 / 20 | 2 | **18** |
| `P=0|fin|x + 898472|mu10|d20` | 9 / 20 | 2 | **18** |
| `Q=0|fin|x + (900652*z + 806914)|mu10|d20` | 9 / 20 | 2 | **18** |
| `Q=0|fin|x + (99351*z + 210808)|mu10|d20` | 9 / 20 | 2 | **18** |
| `Q=0|fin|x + 103377|mu10|d20` | 9 / 20 | 2 | **18** |
| `P=0|fin|x + (547620*z + 386511)|mu6|d6` | 1 / 6 | 2 | **2** |
| `P=0|fin|x + (548503*z + 141081)|mu6|d6` | 1 / 6 | 2 | **2** |
| `P=0|fin|x + 2|mu2|d1` | 1 / 1 | 2 | **2** |
| `Q=0|fin|x + (463190*z + 7811)|mu6|d6` | 1 / 6 | 2 | **2** |
| `Q=0|fin|x + (935863*z + 551049)|mu6|d6` | 1 / 6 | 2 | **2** |
| `Q=0|fin|x + 2|mu2|d1` | 1 / 1 | 2 | **2** |
| **total (26 gaining centres of 58)** | | | **3 192** |

### Regime classification over PQ = 0 (`t5_T3_regimes.py`, `certs\T3_regimes.json`, diagnostic only)

Write π = X(R) (X ∈ {P, Q}), and let ς be the *dominant variable*: ς = s at P = 0 and ς = t at
Q = 0 (the coefficient c_ς is the one ≢ 0 mod π). Let o be the other variable. Exactly,
F = π(A₀ + sA_s + tA_t) − κ·ς·W. For a valuation centred at a given centre:

* **(R0) v(ς) = 0** (forced whenever the residue ς̄ ≠ 0). F/ς → −κW. All four F_* roots are
  L3-adjacent to the four poles ≠ ρ, with leading jet coefficients 1/k_R (ρ̄), ς/(k_R·o) (×2) and
  −ς/k_R (25). Their orders all agree (−e), so valuations do **not** exclude this regime. Only the
  leading-coefficient constraints survive: s̄ = −1 for the partition {ρ̄, 25}{σ, σ̄}, or s̄ = t̄ = −1
  for the cross partitions. Integrality of anything beyond t, τ_σ needs the second-order L3 jets
  (the order-(−e) terms of h^#), which no current lemma controls.
* **(R1) 0 < v(ς) < e.** Excluded (the 25-jet order differs from ρ̄'s).
* **(R2) v(ς) = e.** F/π → A₀ + ō·A_o − λκW with λ = (ς/π)‾ ∈ L^×. This is a one-parameter family:
  as λ varies, the reduced quintic moves through configurations that include the pole-adjacent
  ones, so no uniform cluster type exists.
* **(R3) v(ς) > e.** F/π → A₀ + ō·A_o = **X(z)(z − ρ)·q₂(z; ō)**. This is an exact factorisation,
  certified symbolically for both places, with q₂ recorded in the cert. So R collides with one F_*
  root at ρ (a γ = 0 pole double cluster, (L4)), one root is ρ̄-adjacent, and two roots are the roots
  of q₂.

| regime class | centres | δ-units | base-certified | still open |
|---|---:|---:|---:|---:|
| `R0` | 2 | 4 | 4 | 0 |
| `R2/R3` | 54 | 3 548 | 2 208 | 1 340 |
| `b=inf, v(vs) > v(b)` | 2 | 1 304 | 980 | 324 |

**Exact diagnosis of what remains open over PQ = 0.** Every open unit sits at a centre where one of
the following happens:

* **ς̄ ≠ 0 (R0 only):** note that in fact all 2 R0 centres (`P=0` and `Q=0` at `b = -2`, δ = 1 × 2 each, 4 units total) are already **100% closed** (4/4) by base gain alone; 0 open units remain in R0.
* **ς̄ = 0:** valuations of both types (R2) and (R3) are centred at the same closed point. Any
  candidate generator must be integral for *every* λ in (R2) **and** for the (L4) pole cluster in
  (R3). The cluster lemmas of §5 do not apply, because every configuration in this family contains
  a pole-adjacent root (an L3/L4 jet, not (M)).

No additional centred-valuation lemma was proved over PQ = 0 in this session, so no unit beyond
Lemma PQ-base + base gain is credited. A sound next step is an (L3) second-order identity, an analogue
of (M) for a stationary root adjacent to a pole with a small residue, which would give exact jet
valuations in (R0).

## 7. What remains open after T5 (other_122)

| configuration | open units | obstruction |
|---|---:|---|
| R¹ reg⁴ | 136 | A 4-cluster away from R: g₀@R is a unit, so the generators must be built from the c-cluster (F_fer′, Pr, τ̄, S). This needs the full 4-point cluster-tree analysis of the pairing {η₁η₂}{η₃η₄} under (M) with m = 4 (all trees, with Gröbner certificates for the equal-depth ones). Not done. |
| containing a P/Q cluster: PQ¹PQ³R 76, PQ¹PQ²R² 72, PQ¹PQ¹R³ 40 + 20 (d2), PQ²PQ²R 32, and mixed 0/25/∞ + PQ 42 | 282 | Pole-adjacent clusters (L3/L4 jets); same obstruction as over PQ = 0. |
| pure 0ᵏ/25ᵏ/∞ᵏ with R, reg (16 configurations) | 324 | Clusters at the poles 0 and 25 and at z = ∞ (γ = −1/2, −1): identity (M) does not apply; an L4-type multi-root identity at a pole is needed. |
| **total** | **742** | |

## 8. Certificates, verifier, digests

* `certs\T5_master_certificate.json` (built by `t5_build_master.py`) aggregates T1 + T2 + T3. It
  checks:
  * per (h, kind, mu, δ) signature, that the credit is ≤ P4-06's open units and the base gain equals
    P4-06's `proved_per_point`;
  * that the strata are pairwise disjoint by place;
  * the open partition 4 + 1 418 + 4 856 = 6 278, and the totals and genus bound.
* `verify_t5_master.py` is **read-only**. It (1) checks all SHA-256 digests and that each sub-cert's
  `script_sha256` matches its current producer, (2) re-derives the master certificate from the
  sub-certificates and requires byte-for-byte JSON equality, and (3) replays symbolically
  Lemma L±; (M) for m = 2, 3, 4; Lemmas C3, C4 (including the GF(p) Gröbner bases) and C2; and
  Lemma PQ-base (decomposition, reductions, units, L3 coefficients) together with the (R3)
  factorisation.

### SHA-256 manifest (pinned in `certs\T5_master_certificate.json`)

| file | SHA-256 |
|---|---|
| `certs/T1_Lpm_cert.json` | `c133bed09f024df16a554d4f88d0cb510548df1403e87c6a947d11f7cf8b2d60` |
| `certs/T2_cluster_lemmas_cert.json` | `f81b3d8b2a57d87da942d908f61907595bfb1e1e43edb001b9c07a80b348129f` |
| `certs/T2_lemma_C2_cert.json` | `0a54fcd21d208c1cf25fd559bf74d866979cd8761c454396c9738679d09ffa25` |
| `certs/T2_rule_C2.json` | `8b1f9a3bf6dd87d4a15f46dba973ff6cd70c8dfdc8e654d443d76cb340f537cd` |
| `certs/T2_rules.json` | `8ff343aa8be3cec6fbc1c198b5bfa324b547aed9694d78d47b4aa96cf5ac22b3` |
| `certs/T3_pq_base_gain.json` | `d91163bcf014a743d23c60f540279711b7a952a936e6a3dc86ce257ab968532c` |
| `certs/T3_pq_lemma_cert.json` | `d3973829e1769c376b3aabfc6c4ddea233a990eee26d689dc1dfe9d72d4a7a94` |
| `certs/T3_regimes.json` | `254ed9c35bb69a179ac61387a0bbe45ada5a54243e98d87da1bc2f84274ba0d3` |
| `lib/base_sweep.json` | `357b45d6f6b91e4cd1761109e38aa84680b85c418a4567ea481eed1886824ed1` |
| `lib/p4_06_certificate.json` | `26d50ad3f692a4c35ea48c392c36d4140441d9739d0d36a363a8f49e9c3acfd1` |
| `lib/p4_alg.py` | `9d47b07ff1986a7aef1cb47cd5024710f2d3bc3559204618113976eac450eb12` |
| `lib/p4_branches.py` | `3ffbcf7c13a80a1d9f6541deef9e996610cc501a29cd1025b3807e7021467806` |
| `lib/p4_common.py` | `71b0b4e216658b7593ad1db7ed3e491366a5afc4f541afc1e64874e3bcf615e6` |
| `lib/p4_gens.py` | `bc619199128a2ac336e358473cc7deccfaf0100f3d796f6d8734e121c991d527` |
| `lib/p4_inspect.py` | `8e1f690170cb5292469c77dde414273de6b1b87ae4124dee93e8cee8b20a4f7e` |
| `lib/p4_lemmas.py` | `a71e8635c3a9451c474af8e9c1c4b079c86a1a322b3996fe1b5c4b417ed40708` |
| `lib/p4_places.py` | `f9dd76c36e005bba0da45e62f28ce2b886c2cbe4c93352736eb4b1335d840089` |
| `lib/p4_puiseux.py` | `83f72bacb4bfa8f01c0e1f7fdba384cfc6661368f86e9928ae5941b9d6a33f7a` |
| `lib/p4_stage2.py` | `f361c443050247de091a45fad6279f213c5a252c0e93ccff9ea352b828c1053f` |
| `lib/t5_gens.py` | `cb1798046c16959b3a9055d9630374848ecfd80a4b4d2bd6252b60b4cb82f7d4` |
| `t5_T1_Lpm.py` | `3a77f76813177f254fa50e920ec85cf75dcfbcbd4f9e430d2064ea54c55c9dab` |
| `t5_T2_apply.py` | `ef28b9b2b1ab007747dc19f242df1bdea3af7148211f8b7b7415c1e5e89a2a16` |
| `t5_T2_apply_C2.py` | `632fb5c9e7f90931b6e0b495b3993bd820f3abbfa0869d552b3c68f8c2d6805b` |
| `t5_T2_cluster_lemmas.py` | `9eefc6ac1259534abdaf3d6c05ff86233a8c4bd53090453b98cbce83068e1427` |
| `t5_T2_lemma_C2.py` | `0250b724f49e21861b414a92f3532df19eedc659cfb7b1aa32fca7a6ff81808f` |
| `t5_T3_pq_base_gain.py` | `44a8b8ad6e100eb16f34710f0f686674639c0a23ba163a4634278c02cdebd8f8` |
| `t5_T3_pq_lemma.py` | `c44850e8245c17052fa1f41f3f505945ad02e90129b2cfb11b76889f8a3e6af5` |
| `t5_T3_regimes.py` | `6d2aa16e6522c0b6e41c2ece301f2e0e7a4144ff0993592d55322ef1388c7c86` |
| `t5_build_master.py` | `98a3eaf18186131d2aa1f32ae388465ffcdd3ac1214ebe9d84987f3fcda00866` |
| `verify_t5_master.py` | `81c52816aeecf217bb1eb44222fca765fe68bf2d57bdddb1b390f9ca74a27653` |
| `certs/T5_master_certificate.json` | `3b0e922656808556614f5ff39a9bbe453b3199c2538d900eec04b5a9436764a9` |

## 9. Independent Codex DVR replay

Run from a **copy** of the directory, so the original stays read-only. Use Python 3.14 with
python-flint, sympy and numpy, one thread, and run the steps sequentially.

1. `python -B verify_t5_master.py`. This should print `ALL CHECKS PASSED` (symbolic replay takes a
   few minutes; `--quick` skips it).
2. Engine replay, which overwrites certificates **in the copy** only:
   * `python -B t5_T1_Lpm.py` (about 1 min)
   * `python -B t5_T2_cluster_lemmas.py`, then `python -B t5_T2_lemma_C2.py`
   * `del logs\T2_rules.partial.json`, then `python -B t5_T2_apply.py all 99` (about 50 min; the
     degree-5 R⁴reg place alone takes about 38 min)
   * `del logs\T2_rule_C2.partial.json`, then `python -B t5_T2_apply_C2.py` (about 11 min)
   * `python -B t5_T3_pq_lemma.py`
   * `del logs\pq_base_gain.partial.json`, then `python -B t5_T3_pq_base_gain.py`
     (about ~3.5 h (incl. ~15 min enumeration + ~2 h for the two d=404 centres with principal_prefix); includes a ~15 min centre-enumeration pre-pass)
   * `python -B t5_T3_regimes.py`
   * `python -B t5_build_master.py`
   * `python -B verify_t5_master.py`
3. Compare: the per-centre `gain_per_point` values in `certs\T2_rules.json`,
   `certs\T2_rule_C2.json` and `certs\T3_pq_base_gain.json` must match exactly. The scripts'
   SHA-256 values are listed in §8. Audit focus: (a) that the configuration check in
   `t5_T2_apply.run` covers every special branch; (b) the case analysis in Lemma C2 (U1/U2/E), in
   particular that (G3) forces ξ to pair with some η_i; (c) the hardened `Centre.mul`/`div`
   precision caps.

---

## 10. Wave 3C Independent Codex Cross-Model Audit Addendum (2026-11-28)

OpenAI Codex (`gpt-6.2-astra`) completed a cross-model adversarial DVR replay and proof audit in `AUDIT_CODEX_T5_DVR.md`:

- **Verdict:** **`PASS_WITH_CAVEATS` — all `+3,872` new arithmetic delta units are independently certified** under Paper 4's frozen hypotheses (G1)–(G3) and the certified P4-06 baseline, establishing **`6,631 <= g(C) <= 9,037`** (`300,503 / 302,909` proved; `2,406` open).
- **Extent of independent verification:** Fresh rank computations reproduced `1,192` units (`4` at $L_\pm$ + `676` across all 11 T2 closed centres via an independent branch-image algebra + `512` across all 20 positive-gain `PQ = 0` centres with $\delta \le 66$ via 3 rank methods); the remaining `2,680` large-centre `PQ = 0` units matched centre-by-centre against a separate archived branch-image DVR receipt (`jet_replay_pq_cert.json`, SHA-256 `24ebe3f2…b9`), with fresh checks of all 58 centre identities, all 203 branch orbits ($\sum e_i f_i = \mu$), all 116 coordinate poles at precision 128, and all 5 all-valuation proofs.
- **Refinements & caveats incorporated from Codex `F09`, `F16`–`F18`, `F22`–`F23`:**
  1. **Lemma C4 nested-triple completion (`F09`):** Codex supplied the explicit nested-triple tree exhaustion (`2+2`, `3+1`, `2+1+1`, `1+1+1+1`) completing the short summary in §5; all `280` units stand.
  2. **Refined `PQ = 0` finite regime split (`F16`, `F17`):** Because `(R1)` is excluded, **$V/\pi$ and $\tau_\sigma/\pi$ are arithmetically integral at every one of the 54 finite `R2/R3` centres** (`V = s` on `P = 0`, `V = t` on `Q = 0`). Evaluating $V/\pi$ splits those 54 centres sharply into **34 `R2`-only, 18 `R3`-only, and only 2 genuinely mixed centres** (at $b = 0, \delta = 404$) — withdrawing §6's broader claim that both `(R2)` and `(R3)` occur at every one of the 54 closed points, and noting that `R3`'s residual quadratic $q_2$ has degenerate/extra-$\rho$/pole exceptions on 14 of the 54 formal specializations. Importantly, integrality of $V/\pi$ and $\tau_\sigma/\pi$ opens a concrete next-round lever on the remaining `1,340` finite `PQ = 0` open units.
  3. **Presentation & diagnostic hygiene (`F18`, `F22`, `F23`):** On `Q = 0`, `(R0)`'s native variable is `t` (not `s`), and `distinct_tbar_count = 2` at `P=0, d=66` is an extension-field string-formatting artefact (`sbar = 0` on every branch). Generic `branch_orders`/`orders_nonneg` is strictly a necessary sanity check (not a stand-alone branch-coverage certifier; Codex verified branch coverage independently via direct Hensel residuals and degree exhaustion $\sum e_i f_i = \mu$), and `span_gain_lazy` + `principal_prefix` is proved rank-equivalent to `span_gain` whenever both terminate (`F20`–`F21`).
  4. **Immutability:** Zero `.py` or `.json` files in `T5_paper4_genus_6631\` were altered by this addendum; `certs\T5_master_certificate.json` retains SHA-256 `3b0e922656808556614f5ff39a9bbe453b3199c2538d900eec04b5a9436764a9` (`verify_t5_master.py` `ALL CHECKS PASSED`).
