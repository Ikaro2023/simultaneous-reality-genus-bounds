# Genus Bounds, Symmetric Monodromy, Cover Rigidity, and Formal Algebraic Descent for the Curve of Simultaneous Reality (`v1.0.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24559397.svg)](https://doi.org/10.5281/zenodo.24559397)

**Author (Direction & Supervision):** Robert Kadlec, Masaryk University, Brno, Czech Republic (`kadlecr@mail.muni.cz`, ORCID: [`0009-0003-9245-8130`](https://orcid.org/0009-0003-9245-8130))  
**Permanent Zenodo Archive (v1.0.0):** [`https://doi.org/10.5281/zenodo.24559397`](https://doi.org/10.5281/zenodo.24559397)  
**Provenance:** Pure AI-generated research directed and supervised by the author (executed by Antigravity/Gemini, OpenAI Codex, and Anthropic Claude Code; see [`AI_DISCLOSURE_AND_PROVENANCE.md`](AI_DISCLOSURE_AND_PROVENANCE.md) and Section 6 of the manuscript).  
**Licenses:** Code (`lean/`, `genus_6631/`, `monodromy_S269/`, `oss_genus_verifier/`) under **Apache-2.0** ([`LICENSE`](LICENSE)); manuscript (`paper/`) and documentation under **CC BY 4.0** ([`LICENSE-CC-BY-4.0.txt`](LICENSE-CC-BY-4.0.txt)).

---

## 1. Honest Summary of Results and Epistemic Tiers

For the simultaneous-reality plane curve $E(R,b) = 0$ of exact bidegree $(1156, 269)$ and arithmetic genus $p_a = 309{,}540$, this release archives the standalone manuscript (`paper/main.tex`, `paper/main.pdf`) together with its machine-checked Lean `4.33.1` algebraic descent module, archived five-invocation checker receipts, portable deterministic FLINT/SymPy verification scripts and JSON certificates, shipped singular-locus and ramification tables, and an independent open-source rational plane-curve genus verifier.

**Companion dependency contract:** All Tier (B) results are proved as explicit logical implications **assuming Global Inputs (G1)--(G3)** of `[kadlec2026rw]` (in preparation; companion deposit whose frozen tables are shipped in `companion_tables/`): **(G1)** the bidegree-$(1156,269)$ reduction theorem $\bar E = c_0 E_p$, **(G2)** the smooth-cover ramification divisor, geometric genus $g(E_p)=6{,}631$, and singular-locus delta census (`special_places.json`, `table.txt`, `places.json`), and **(G3)** the generic correction partition and elimination degree bounds of $\widehat\Sigma_1, \widehat\Sigma_2$. Every local analytic lemma used in the main chain (L1--L4, the triple-pole depth lemma, and the three $R=25$ integrality regimes), the characteristic-zero factorization of $\ell(R)$ over $\mathbb{Q}$, and the full $1{,}398$-slice CRT conductor proof are proved self-contained in Section 3 of the manuscript.

| Tier | Object | Verified Claim |
|---|---|---|
| **A (Lean 4.33.1; 5 runs / 3 codebases / 4 runtimes)** | `lean/DVRConductorNoGoingUp.lean` | Eight named targets: algebraic integral closedness in $A[1/\pi]$ (`Liu Lemma 4.1.18`), localization transfer, a conditional bidegree genus-squeeze implication (with the remaining inequality supplied as a hypothesis), and two bundled univariate conic lemmas (unused in the main proofs); zero `sorry`, standard axioms $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$. |
| **B (Assuming Global Inputs (G1)--(G3))** | Arithmetic normalization of $E(R,b)=0$ | $6{,}631 \le g(C) \le 16{,}570$, resolving $292{,}970 / 302{,}909$ ($96.72\%$) of the special-fiber delta units at $p = 1{,}000{,}003$: exact $\mathbb{Q}$-factorization of $\ell(R)$ (degree $234$, $c_\ell = 953{,}287 \bmod p$) and full $1{,}398$-slice CRT conductor proof (`8,479` factor fields, `376,062` sheets) in Lemma 3.1; $M_2$ ($250{,}035$ nodes, incl. $58$ across $6$ Frobenius orbits) and $M_6$ ($1{,}568$ triple points $\to 4{,}704$ units) in Prop. 3.4; and $R = 25$ ($38{,}231$ units) via the closed-form degree-66 separator $S_{25} = t/b + (R-25)\vartheta_{25}$ over $A_{\mathrm{mid}} = A[y]_{(p,u,y)}$ in Prop. 3.5. |
| **B (Conditional)** | Exact genus $6{,}631$ & good reduction | Equality $g(C) = 6{,}631 \iff \widetilde{\mathcal{E}}/\mathbb{Z}_{(p)}$ smooth (Theorem 3.6) remains **conditional** on arithmetic integrality lifts for $9{,}939$ delta units across $125$ other special base places. See [`ERRATA_AND_STATUS.md`](ERRATA_AND_STATUS.md). |
| **B (Assuming Global Inputs (G1)--(G3))** | Degree-$269$ cover $\pi_R$ | Full arithmetic and geometric monodromy $S_{269}$, trivial deck group, smooth-cover and characteristic-zero cover rigidity $\operatorname{Aut}_{\overline{\mathbb{Q}}}(C, \pi_R) = \{1\}$ via the standalone contracted-genus bound (Lemma 4.1) and Temkin's stable modification theorem without assuming global good reduction (using (G3) via Step 1 of Prop. 3.5 and (G2)'s local delta distribution), and Castelnuovo--Severi quotient degree $d \ge 26$ for every target genus $g_Y \le 7$ (Theorem 4.2). |
| **C (Self-contained OSS)** | `oss_genus_verifier/` | Auxiliary dual-route exact rational plane-curve genus verifier for a restricted rational class confirming $g = 0, 2, 8$ on degree $5, 7, 7$ curves (including the trigonal non-hyperelliptic septic $C_3$) and both cubic baselines with zero companion data (Prop. 5.1). |

---

## 2. Repository Layout

- `paper/`: Standalone pure-ASCII LaTeX source (`main.tex`) and compiled PDF (`main.pdf`).
- `lean/`:
  - `DVRConductorNoGoingUp.lean` (SHA-256 `c8a4c67791a980646f16317c2537287c4bc1af869b37e179e88548243b3217cc`, preserved byte-for-byte untouched), compiled object `DVRConductorNoGoingUp.olean` (`1c739996bd1b`), and compressed NDJSON export `DVRConductorNoGoingUp.export.gz` (decompresses to the exact `60,545,266`-byte stream `62b212ec2b98`).
  - Pinned build metadata: `lean-toolchain` (`leanprover/lean4:v4.33.1`), `lakefile.toml`, `lake-manifest.json` (Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, preserved byte-identical from the actual build project retaining `"name": "AlpogeSimplified"`), portable reproduction script `reproduce_lean.sh`, and archived workstation driver `verify_lean5.py`.
- `receipts/`: Archived verification receipts (`DVRConductorNoGoingUp_VERIFICATION.json`, `DVRConductorNoGoingUp_ORIGINAL_VERIFICATION.json`, `nanoda_DVRConductorNoGoingUp.json`, portable `nanoda_DVRConductorNoGoingUp_portable.json`, `CHECKER_BINARIES_SHA256.json`, `ENVIRONMENT_VERSIONS.json`, `verify_run.log`) recording five historical checker invocations spanning three independent codebases across four runtimes (`lean` `v4.33.1` launcher `af49bacfabaa` plus Windows shared libraries `libleanshared.dll`, `libleanshared_1.dll`, `libleanshared_2.dll`, `libInit_shared.dll`, `leanchecker` `31b506f83737`, `lean4export` 3.1.0 binary `cd51ec533320` from commit `15f6055e299a` producing NDJSON stream `62b212ec2b98`, `con-leche --verified` `5dc6d10f2608`, `con-ron --verified` `d9cfda21442d`, and `nanoda_bin 0.4.17` `a76bed8bc109` with strict 3-axiom permit list and `unpermitted_axiom_hard_error = true`; prebuilt binaries and DLLs are not redistributed) and exact Python/wheel metadata (`Python 3.14.0`, `NumPy 2.2.6` `cp314` meson wheel, `SymPy 1.14.0`, `python-flint 0.9.0` `cp314` meson wheel, `Tectonic 0.17.0`, plus independent Linux reproduction on Python `3.12.14` / NumPy `2.3.5`).
- `companion_tables/`: Complete self-contained curve, discriminant, singular-locus, and $131$-place ramification data (`cm_curve_E_mod_1000003.json.gz`, `disc.npy`, `m2_aff.npy`, `alpha_m2.npy`, `places.json`, `special_places.json`, `table.txt`, `final_summary.json`).
- `genus_6631/`:
  - `scripts/`: Portable, asserting verification scripts (`verify_m2_m6.py`, `verify_conductor_1398.py`, `verify_paper4_new_checks.py`), shared helpers (`ref_common.py`, `ref_puiseux.py`, `resolve_all_remaining.py`, `inspect_zero_res_centers.py`, `jet_lib.py`), four portable symbolic scripts (`verify_all_char0_cluster_lemmas_v4.py`, `verify_r8_binf_el.py`, `verify_r8_c_beta_unit.py`, `verify_r25_triple_pole_lemma.py`), and archived as-run legacy v4 provenance scripts.
  - `certs/`: Deterministic JSON certificates (`m2_m6_cert.json`, `conductor_1398_cert.json`, `paper4_new_checks_cert.json`) without wall-clock timings, plus annotated legacy v4 provenance logs (`ERRATA_AND_STATUS.md`).
  - `data/`: Conductor arrays (`Nt_red.npy`, `Dt_red.npy`, `Ns_red.npy`, `Ds_red.npy`, `gt58.npy`) and finite-order arrays (`E_delta_mod_p.npy`, `E_delta2_mod_p.npy`).
- `monodromy_S269/`: Portable smooth-cover monodromy, odd-valuation, cover-rigidity, and Castelnuovo--Severi verifier (`certify_monodromy_S269_smooth.py`) and deterministic JSON certificate (`monodromy_S269_smooth_cert.json`).
- `oss_genus_verifier/`: Self-contained auxiliary dual-route rational plane-curve verifier (`compute_exact_genus.py`, `test_new_curves.py`, `make_curve3.py`, `NEW_CURVES_CERT.json`, `README.md`).
- `ERRATA_AND_STATUS.md`, `AI_DISCLOSURE_AND_PROVENANCE.md`, `CITATION.cff`, `.zenodo.json`, `SHA256SUMS.txt`.

---

## 3. Reproducing the Checks

All five portable verification scripts emit **deterministic JSON** (no wall-clock timestamps inside certificates). Byte-for-byte SHA-256 matching against `SHA256SUMS.txt` is verified on the pinned environment recorded in `receipts/ENVIRONMENT_VERSIONS.json`; mathematical equivalence of all assertions holds across versions.

### A. Self-Contained Auxiliary Plane-Curve Verifier (Tier C — No External Data)
Requires Python 3 and `sympy`:
```bash
python oss_genus_verifier/test_new_curves.py
```

### B. Self-Contained Tier (B) Verifications ($\ell$ over $\mathbb{Q}$, $1{,}398$-Slice Conductor Proof, $M_2$, $M_6$, $R=25$, Monodromy, $C_3$)
Requires only Python 3 with `numpy`, `sympy`, and `python-flint`. All required inputs---including the frozen companion curve `cm_curve_E_mod_1000003.json.gz` (`1,023,700` bytes, SHA-256 `57ca947c1bc34d1b9af49116587a519fd7df2b7038fa516afc5a17062a6c2779`, verified automatically by `ref_common.py`), `disc.npy` (file SHA-256 `25fd5300841669c34c6e257b7a06955e19842bcc9c16b949b7968347b98715f8`; uint32 coefficient-stream SHA-256 `5f3ccbc6f6a951941a80cdb023b2d281bf4d2ad315b8639dd5fd463da532848a`), `m2_aff.npy`, `alpha_m2.npy`, `places.json`, and `special_places.json`---are shipped directly under `companion_tables/`, so **no environment variables or external downloads are needed** (optional overrides `REF_SRC`, `PAPER4_CURVE_ZIP`, `PAPER4_DISC_NPY` are still supported):
```bash
python genus_6631/scripts/verify_m2_m6.py
python genus_6631/scripts/verify_conductor_1398.py
python genus_6631/scripts/verify_paper4_new_checks.py
python monodromy_S269/certify_monodromy_S269_smooth.py
```
The four symbolic scripts (`verify_all_char0_cluster_lemmas_v4.py`, `verify_r8_binf_el.py`, `verify_r8_c_beta_unit.py`, `verify_r25_triple_pole_lemma.py`) run with Python + `sympy` / `python-flint` and no external curve data (see `ERRATA_AND_STATUS.md` for superseded triple-pole expressions in the first and fourth). Archived legacy v4 scripts (`global_conductor_genus.py`, `certify_58_nodes.py`, `r25_jet_v4_exact.py`, `all_remaining_jet_v4.py`, and the mod-$p^2$/$p^3$ scripts) are preserved untouched as provenance records.

### C. Archived Lean `4.33.1` Formalization and Portable Reproduction
`lean/DVRConductorNoGoingUp.lean` is preserved byte-for-byte untouched together with `lean/DVRConductorNoGoingUp.olean` (`1c739996bd1b`), compressed export `lean/DVRConductorNoGoingUp.export.gz` (decompressing to the exact `60,545,266`-byte NDJSON stream `62b212ec2b98`), portable reproduction script `lean/reproduce_lean.sh`, and portable nanoda config `receipts/nanoda_DVRConductorNoGoingUp_portable.json`. The five archived workstation runs in `receipts/` are historical provenance receipts (prebuilt executables and DLLs are not redistributed; reproducing them locally requires `elan` + Lean `4.33.1` and building `con-leche`, `con-ron`, and `nanoda_bin` from their cited repositories). Minor historical comments/docstrings inside the Lean source are catalogued in [`ERRATA_AND_STATUS.md`](ERRATA_AND_STATUS.md) §5 so the verified SHA-256 remains intact.

### D. Integrity Verification
```bash
sha256sum -c SHA256SUMS.txt
```
