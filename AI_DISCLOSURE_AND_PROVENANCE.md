# Pure-AI Disclosure and Research Provenance (Hexagon / arXiv / Zenodo Supplementary Statement)

**Manuscript Title:** Genus Bounds, Symmetric Monodromy, Cover Rigidity, and Formal Algebraic Descent for the Curve of Simultaneous Reality  
**Author (Direction & Supervision):** Robert Kadlec, Masaryk University, Brno, Czech Republic (ORCID: `0009-0003-9245-8130`, `kadlecr@mail.muni.cz`)  
**Release Version:** `v1.0.0` (November 26, 2026)  
**Permanent Zenodo Archive DOI (v1.0.0):** `https://doi.org/10.5281/zenodo.24559397`  
**License:** CC BY 4.0 (manuscript and documentation); Apache License 2.0 (Lean 4 formalizations and Python verification code).

---

## 1. Nature and Scope of Pure-AI Execution

This work constitutes **pure AI-generated research** directed, scoped, and supervised by the human author (**Robert Kadlec**, Masaryk University, Brno, Czech Republic), and forms part of a broader research project investigating the respective competencies of humans and large language models. No mathematical derivation, symbolic computation, Lean 4 formalization, verification script, referee audit, or paragraph of manuscript prose was manually written by the human author. All technical execution was delegated to a **three-AI collaborative and adversarial workflow** running locally on a single Windows workstation.

### Roles of the Three AI Systems

| Agent / System | Primary Role | Concrete Contributions |
|---|---|---|
| **Antigravity / Gemini Coordinator** | Direction execution, source staging, portable verification engineering, static linting, PDF compilation, and release packaging | Staged companion tables (including frozen `cm_curve_E_mod_1000003.json.gz`) and Lean binary/checker receipts; engineered the full `1,398`-slice CRT conductor verifier (`verify_conductor_1398.py`) and integrated/packaged all five portable deterministic verifiers (`verify_m2_m6.py`, `verify_conductor_1398.py`, `verify_paper4_new_checks.py`, `certify_monodromy_S269_smooth.py`, `test_new_curves.py` — with `verify_m2_m6.py` and the closed-form $R=25$ regime/separator verification block in `verify_paper4_new_checks.py` adapted directly from Claude Fable's Round 1 first-principles scripts); enforced pure-ASCII engine-neutral LaTeX and strict passive-voice linting (`paper/lint_tex.py`); compiled the zero-warning PDF with Tectonic 0.17.0; assembled the GitHub/Zenodo and Hexagon release bundles with complete SHA-256 manifests. |
| **OpenAI Codex (`codex-cli 0.171`) & OpenAI ChatGPT (`6 Pro`)** | Deep mathematical auditing, gap discovery, proof repair, initial manuscript drafting, and independent adversarial refereeing | Codex discovered the arithmetic-lift gap in the historical `all_remaining_jet_v4.py` Step B branch-order filter (downgrading the genus theorem honestly to $6{,}631 \le g(C) \le 16{,}570$), refuted the legacy `r25_jet_v4_cert.json` unique-residue claim via simple tangents $\lambda = 982{,}798, 306{,}247$, constructed the degree-66 separator proof ($S_{25} = t/b + (R-25)\vartheta_{25}$ over $A_{\mathrm{mid}} = A[y]_{(p,u,y)}$), corrected the triple-pole physical numerator Eq. `(eq:triple)` and $\mathbb{Q}(\sqrt{41})$ norm factor, developed the semistable specialization proof of characteristic-zero cover rigidity and sharpened Castelnuovo--Severi bounds, and drafted the initial standalone manuscript. ChatGPT `6 Pro` served as an independent adversarial referee across multiple rounds, re-running all five portable verification scripts independently on Linux, deriving the characteristic-zero factorization of $\ell(R)$ over $\mathbb{Q}$ (`2^242 * 3^60 * 5^126`, $c_\ell = 953{,}287 \bmod p$), catching subtle normalization/sign/ring-of-lifts/hypothesis refinements (L1 scaling & simplicity, L3 moving sign, $W_3(\mathbb{F}_{p^d})^2$, $P \mid F_*$ in Appendix B, Galois closures $L_0, L_p$, $c_0$ scaling, $\det(M_z|\operatorname{im}P_\pm)$), uncovering the infinity-chart bug on `x^2 - y^5` in `compute_exact_genus.py` and the `26`-holdout discrepancy in the archived mod-$p^2$/$p^3$ evaluator, and prompting the full $1{,}398$-slice CRT conductor proof and shipment of `.olean` / `.export.gz`. |
| **Anthropic Claude Code (`sonnet` & `claude-fable-5-2`)** | Independent read-only adversarial refereeing across multiple rounds | Independently re-derived all main identities from first principles using custom read-only SymPy/FLINT scripts outside the workspace (reproducing $\bar\ell$'s degree-234 factorization on the 14 classes, all 250,035 $M_2$ nodes incl. 6 Frobenius orbits of the 58 exceptional nodes, all 1,568 $M_6$ triple points, the closed-form degree-66 separator SHA-256 `f3f09b75...` without Puiseux code, the three $R=25$ integrality regimes, odd valuation $v_R(D_p)=141$, and the trigonal discriminant of $C_3$); audited Lean receipts, citations (identifying Temkin 2010 Theorem 1.5 and Liu Lemma 4.1.18), notation, and release hygiene. |

---

## 2. Deterministic Verification Without Trusting Any LLM

No LLM output is treated as proof. Every mathematical conclusion rests on displayed proofs and deterministic, machine-checkable artifacts:

1. **Multi-Checker Formal Lean `4.33.1` Verification (Tier A):**
   - Module: `lean/DVRConductorNoGoingUp.lean` (`250` lines, SHA-256 `c8a4c67791a980646f16317c2537287c4bc1af869b37e179e88548243b3217cc`, preserved byte-for-byte untouched).
   - Pinned toolchain: `leanprover/lean4:v4.33.1` (`lean/lean-toolchain`), Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` (`lean/lake-manifest.json`, `lean/lakefile.toml`), `lean4export` 3.1.0 commit `15f6055e299a`.
   - Five checker invocations spanning three independent codebases across four execution runtimes: `lean` (`af49bacfabaa`) on source and `leanchecker` (`31b506f83737`) on `.olean` (official Lean 4.33.1 C++ kernel); `con-leche --verified` (`5dc6d10f2608`, Lean) and its Rust port `con-ron --verified` (`d9cfda21442d`, `13,287` top-level records); and independent Rust checker `nanoda_bin 0.4.17` (`a76bed8bc109`, `14,336` declarations, strict 3-axiom permit list with `unpermitted_axiom_hard_error = true`) on one `60,545,266`-byte NDJSON stream (`62b212ec2b98`, emitted by `lean4export.exe` binary `cd51ec533320`; the last three invoked from the workstation's Lean `v4.36.0` toolchain bin directory). Zero `sorry`, standard axioms $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.
2. **Portable Deterministic FLINT/SymPy Certificates (Tier B):**
   - `verify_m2_m6.py` $\to$ `m2_m6_cert.json`, `verify_conductor_1398.py` $\to$ `conductor_1398_cert.json` (`1,398` full fibers, `8,479` irreducible factor fields, `376,062` sheets), `verify_paper4_new_checks.py` $\to$ `paper4_new_checks_cert.json` (including $\ell(R)$ over $\mathbb{Q}$, L3 sign, full precision ledger, and closed-form separator), and `certify_monodromy_S269_smooth.py` $\to$ `monodromy_S269_smooth_cert.json` (zero wall-clock timestamps inside JSONs; byte-for-byte SHA-256 reproduction verified on the pinned environment in `receipts/ENVIRONMENT_VERSIONS.json`).
3. **Self-Contained Auxiliary Rational Plane-Curve Verifier (Tier C):**
   - `oss_genus_verifier/compute_exact_genus.py` + `test_new_curves.py` $\to$ `NEW_CURVES_CERT.json` confirming exact genera `0, 2, 8` and both cubic baselines without external curve data.

---

## 3. Explicit Epistemic Boundaries

- **Companion Dependency:** All Tier (B) results are proved as explicit logical implications **assuming Global Inputs (G1)--(G3)** of `[kadlec2026rw]` (bidegree/reduction $\bar E = c_0 E_p$, smooth-cover ramification divisor / $g(E_p)=6{,}631$ / singular-locus breakdown, and generic correction partition / elimination degrees of $\widehat\Sigma_1, \widehat\Sigma_2$). All local analytic lemmas used in the main chain, the $\mathbb{Q}$-factorization of $\ell(R)$, and the $1{,}398$-slice conductor proof are proved self-contained in Section 3.
- **Implication vs. Conditional:** Assuming Global Inputs (G1)--(G3), $6{,}631 \le g(C) \le 16{,}570$, full $S_{269}$ monodromy, trivial deck group, cover rigidity $\operatorname{Aut}_{\overline{\mathbb{Q}}}(C,\pi_R) = \{1\}$, and Castelnuovo--Severi bound $d \ge 26$ ($g_Y \le 7$) are proved. Exact equality $g(C) = 6{,}631$ and smoothness of $\widetilde{\mathcal{E}}/\mathbb{Z}_{(p)}$ remain **conditional** on arithmetic integrality lifts for $9{,}939$ delta units at $125$ special places.
- **Self-Contained Shipped Data:** The frozen companion curve `cm_curve_E_mod_1000003.json.gz` (`1,023,700` bytes, SHA-256 `57ca947c1bc34d1b9af49116587a519fd7df2b7038fa516afc5a17062a6c2779`) and all required tables (`disc.npy`, `m2_aff.npy`, `alpha_m2.npy`, `places.json`, `special_places.json`) are shipped directly under `companion_tables/` in this release.
- **Peer Review Status:** Independent human peer review has not yet been performed on this preprint.
