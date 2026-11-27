# Errata, Epistemic Status, and Supersession Ledger (`v1.0.0`)

This ledger records the exact epistemic boundary between **verified results (assuming Global Inputs (G1)--(G3))** and **archived conditional or superseded records** shipped inside this release for full auditability.

---

## 1. Arithmetic Normalization & Genus of the Simultaneous-Reality Curve `E(R,b) = 0`

- **Main theorem (Paper Theorem 3.6, assuming Global Inputs (G1)--(G3) of Section 1):**
  $$6{,}631 \le g(C) \le 16{,}570.$$
  Of the $302{,}909$ special-fiber delta units at $p = 1{,}000{,}003$, **$292{,}970$ ($96.72\%$)** are resolved on the arithmetic normalization (with all local analytic lemmas, the exact $\mathbb{Q}$-factorization of $\ell(R)$, and the $1{,}398$-slice CRT conductor proof established self-contained in Section 3):
  - $M_2$ ($250{,}035$ affine nodes, including $58$ exceptional nodes across $6$ Frobenius orbits of degrees $1,2,26$ at $z=0$ and $2,2,25$ at $z=\infty$) and $M_6$ ($1{,}568$ ordinary triple points across $5$ closed places $\to 4{,}704$ units): `254,739` units (Proposition 3.4, verified portably by `genus_6631/scripts/verify_m2_m6.py` $\to$ `m2_m6_cert.json`);
  - $R = 25$ fiber: `38,231` units via the single integral degree-66 separator $S_{25} = t/b + (R-25)\vartheta_{25}$ over $A_{\mathrm{mid}} = A[y]_{(p,u,y)}$ (Proposition 3.5, verified both via Puiseux expansions and closed-form algebraic formulas in `verify_paper4_new_checks.py` $\to$ `paper4_new_checks_cert.json`).
- **Remaining conditional gap (`9,939` units across `125` special places):**
  - In `genus_6631/scripts/all_remaining_jet_v4.py`, Step B selects candidate rational quotients (for instance, both `t/(b-t)` and `(b-t)/t` at the 808-unit $P=0, \mu=28$ center) solely by nonnegative order along **special-fiber branches**, which does not imply arithmetic integrality over $\mathbb{Z}_{(p)}$ (counterexample: $(x+p)/x$ reduces to $1$ on the special fiber but has negative order at the centered Gauss valuation $v(x)=2v(p)$).
  - Accordingly, $g(C)=6{,}631$ and smoothness of $\widetilde{\mathcal{E}}/\mathbb{Z}_{(p)}$ remain **conditional** on arithmetic integrality lifts for those $9{,}939$ delta units (Theorem 3.6).
- **Annotated legacy JSON certificates (kept verbatim for numerical reproducibility, annotated with `paper4_epistemic_status` and `superseded_by`):**
  - `genus_6631/certs/sharp_genus_v4_master_cert.json`: preserves the original summary fields while marking exact genus `6631` and smoothness explicitly as **conditional** on the $9{,}939$ lifts.
  - `genus_6631/certs/all_remaining_jet_v4_cert.json`: records special-fiber jet-rank accounting only for the $125$ remaining places.

---

## 2. Refutation and Repair of the Legacy `R = 25` Unique-Residue Claim

- **Historical error:** The archived `genus_6631/certs/r25_jet_v4_cert.json` carried `"char0_proof": "Unique surviving residue bar(u_t) = 25/39 + ..."`. The hash-pinned legacy script `genus_6631/scripts/r25_jet_v4_exact.py` (SHA-256 prefix `215c5df0b396`, preserved byte-for-byte untouched) likewise states this superseded claim in its docstring (line 7) and emitted `char0_proof` literal (line 314).
- **Refutation:** On the two $\mathbb{F}_p$-rational simple tangents $\lambda = 982{,}798$ and $\lambda = 306{,}247$, $\overline{t/b} = 84{,}186 \neq 589{,}746 \equiv 25/39 \pmod{1{,}000{,}003}$.
- **Repair (Proposition 3.5 & `verify_paper4_new_checks.py`):** All 66 branches (8 triple-pole branches on $\lambda=0$ with $\eta = \overline{t/b} = 25/39$ and 58 regular-root branches with separable cubic $K_\eta$) are separated by $S_{25} = t/b + (R-25)\vartheta_{25}$ over $A_{\mathrm{mid}} = A[y]_{(p,u,y)}$ with a squarefree degree-66 residue polynomial (SHA-256 `f3f09b758d572706874d91f79d627d89f60c0a6529ff50257326201b0e9e7aeb`), reproduced both by Puiseux expansions and by the closed-form formulas of Proposition 3.5.
- **Certificate & legacy-script annotation:** `genus_6631/certs/r25_jet_v4_cert.json` is annotated with `"paper4_epistemic_status"` and `"superseded_by": "paper4_new_checks_cert.json"`. In `verify_paper4_new_checks.py` (line 10) and `paper4_new_checks_cert.json`, the JSON key `r25_unconditional_66_branches` and docstring shorthand "unconditional" denote resolution of all $38{,}231$ units at $R = 25$ *assuming Global Inputs (G1)--(G3) of Section 1* (Proposition 3.5).

---

## 3. Superseded Symbolic Expressions and Docstrings in Legacy v4 Cluster Scripts

- **Triple-pole identity (Eq. `(eq:triple)` vs. legacy scripts):**
  - Both `genus_6631/scripts/verify_all_char0_cluster_lemmas_v4.py` and `genus_6631/scripts/verify_r25_triple_pole_lemma.py` (which prints `"ALL REGIMES VERIFIED SYMBOLICALLY OVER Z"` using `Q_trp` with $w_1^4$-coefficient $-56 = -224/4$) used `-6 y f''` instead of `-3 y f''` in $P_4$ and an inverted sign on $y a_0 P_3 P_2$, giving staged boundary resultants `(176619520, 53739520, 484556800, 6553600)` and spot values `(-3488 s^4, -2768 s^4)` at `(s, 3s, 4s)`.
  - Both scripts are **superseded on the triple-pole identity** by Lemma 3.3 (Eq. `(eq:triple)`) and `verify_paper4_new_checks.py` (`paper4_new_checks_cert.json`), which certify the true physical differentiation of Eq. `(eq:correction)`: $y^4$-coefficients `(-272, -164)`, spot values `(-2000 s^4, -2240 s^4)` at `(s, 3s, 4s)`, and four physical signed boundary resultants `(1625620480, 79298560, 419430400, -2048000)`, all units modulo $p$.
  - Note also that the header docstring of `verify_all_char0_cluster_lemmas_v4.py` (line 2) still states `"used in the Unconditional Proof of g(C) = 6,631"`; this legacy header wording is superseded by Theorem 3.6 ($6{,}631 \le g(C) \le 16{,}570$ relative to the companion inputs; exact genus $6{,}631$ conditional on $9{,}939$ arithmetic lifts).
- **Quadratic-field norm over $\mathbb{Q}(\sqrt{41})$:**
  - The exact norm of $\pm 800\sqrt{41}$ is $-2^{10}\cdot 5^4 \cdot 41 = -26{,}240{,}000 \equiv 760{,}081 \pmod p$ (certified in `verify_r8_c_beta_unit.py` and `verify_paper4_new_checks.py`). The literal `-2^9 * 5^4 * 41` printed in `verify_all_char0_cluster_lemmas_v4.py` is half the actual norm.

---

## 4. Monodromy & Cover Rigidity (`monodromy_S269/`)

- Earlier drafts appealed to plane-model singularities ($R = 25, 0, \infty$) and assumed smoothness of $\widetilde{\mathcal{E}}/\mathbb{Z}_{(p)}$ for characteristic-zero cover rigidity.
- Both dependencies are eliminated in Lemma 4.1, Theorem 4.2, and `monodromy_S269/certify_monodromy_S269_smooth.py` (`monodromy_S269_smooth_cert.json`): special-fiber rigidity uses the smooth-cover ramification divisor plus model-independent odd valuation $v_R(\operatorname{Disc}_b E_p) = 141$ at $381{,}924$ and $348{,}525$, and characteristic-zero specialization uses the standalone contracted-genus bound (Lemma 4.1) and Temkin's stable modification theorem (`Theorem 1.5`) together with $y$-integrality at $R=25$ ($\delta \le 2{,}185 < 6{,}631$), local delta bounds from Global Input (G2) ($\le 5{,}014 < 6{,}631$, or $\le 1{,}214$ per geometric fiber), and $2g(C)+1 \le 619{,}081 < p$.

---

## 5. Preserved Docstring Caveats in Untouched `lean/DVRConductorNoGoingUp.lean`

To keep the exact SHA-256 digest `c8a4c67791a980646f16317c2537287c4bc1af869b37e179e88548243b3217cc` and all archived receipts intact, `lean/DVRConductorNoGoingUp.lean` is shipped **byte-for-byte untouched**. Its formal theorem statements and proofs are sound (zero `sorry`, standard axioms only), while four historical comments/docstrings inside the file carry the following errata:

1. The docstring of `cm_curve_exact_genus_6631` refers to *"Exact zero-remainder partition ... six certified clusters ... yielding exact genus g(C)=6631 (REM=0)!"*. The Lean theorem itself is a conditional implication taking two explicit hypotheses; in Paper #4, $6{,}631 \le g(C) \le 16{,}570$ holds relative to the global companion inputs, while $g(C) = 6{,}631$ remains conditional on the $9{,}939$ arithmetic lifts.
2. The module header labels the artifact *"Paper 3"* / *"Proud M4"*, and the Part 3 section header carries the internal working label *"(Paper 1)"* (all predating the final Paper #4 numbering).
3. The module header mentions `bidegree_arithmetic_genus` (the actual declaration name is `bidegreeArithmeticGenus`) and refers to a bivariate quadratic form `a x^2 + b x y + c y^2` (whereas the formalized declarations `conic_completing_square` and `conic_strictly_pos_of_neg_disc` are univariate).
4. The docstring of `dvd_of_cleared_monic_relation` states `d >= 1`, whereas the formal theorem holds for all `d : Nat` (including `d = 0`, where the hypothesis forces the zero ring).

**Archived Lean driver & receipt notes:**
- In `lean/verify_lean5.py` (archived as-run with local workstation paths), lines 6--8 describe `con-leche` as a `"Rust checker"`, `con-ron` as a `"second Rust checker"`, and `nanoda_bin` as a `"third Rust checker"`; in fact `con-leche` is implemented in Lean, `con-ron` is its Rust port (first Rust checker), and `nanoda_bin` is the second independent Rust checker (all recorded with full binary digests and Lean 4.33.1 Windows shared libraries in `receipts/CHECKER_BINARIES_SHA256.json`).
- `receipts/nanoda_DVRConductorNoGoingUp.json` is preserved verbatim as the as-run configuration input passed to `nanoda_bin.exe`, and therefore retains its original local workstation path in `"export_file_path"`.

---

## 6. Auxiliary Open-Source Plane-Curve Verifier Scope (`oss_genus_verifier/`)

- **Fixed bug (infinity chart):** An earlier version of `oss_genus_verifier/compute_exact_genus.py` gated `infinity_singular_points` on `len(polys) == 3`, causing it to miss infinity singularities whenever one or two restricted partial derivatives vanished identically on $Z=0$ (counterexample $f(x,y) = x^2 - y^5$, where $F_X(1,y,0) = F_Z(1,y,0) = 0$ and `genus_A` returned `4` instead of `0`, while CLI exited `0` even with `all_agree = False`). Both issues are fixed in the shipped `compute_exact_genus.py`: `infinity_singular_points` takes the univariate gcd of all nonzero restricted partials on $Z=0$ (raising `Unsupported` if all three vanish identically), `route_A` rejects non-reduced polynomials, CLI exits `1` whenever `all_agree` is false, and `test_new_curves.py` adds regression tests for `x^2 = y^5`, `(x-y)^2 = (2x+y)^5`, and a two-infinity-node quartic `x^2 y^2 - x^2 - y^2 - xy + 1 = 0`.
- Process provenance note: during initial staging before release v1.0.0, `test_new_curves.py` exited with code 1 after 8.23 s when seeking `DVRConductorNoGoingUp.lean` in the local directory; the shipped driver searches both the local directory and the sibling `../lean/` and `../receipts/` directories cleanly.

---

## 7. Archived Mod-$p^2$ / Mod-$p^3$ Diagnostic Logs (Remark 3.7)

- The archived historical reconstruction scripts (`compute_E_mod_p2_and_cQ.py`, `compute_E_mod_p3_and_c2.py`) and evaluator (`eval_c2_and_higher_mod_p3.py`) are preserved untouched as workstation provenance records (they are **not** used in Theorems 3.6 or 4.2, and retain local Windows paths and references to external characteristic-zero slice files `plane_65.json.gz`, `plane_68.json.gz` not bundled in this release).
- **Holdout count caveat:** Out of `2,320` sampled smooth slices, the reconstruction scripts used the first `2,313` slices for the bilinear Bezout leading-row step (checking the remaining `7` holdout slices) and `1,157` slices for each of the `269` lower rows, checking `range(1157, 2320, 45)` (**`26` strided holdout slices** per row, not all `1,163`). In `eval_c2_and_higher_mod_p3.py` (lines 291--292), the emitted summary flags `"holdout_1163_slices_verified": True` and `"char0_G65_G68_mod_p3_verified": True` were hardcoded static labels summarizing the upstream reconstruction step rather than dynamically verified inside the evaluator; Remark 3.7 of the manuscript reflects the exact verified counts (`7` bilinear holdouts and `26` strided holdouts per lower row).
