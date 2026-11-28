# Paper 4 v2.0.0 referee report

**Verdict: `REVISE_BEFORE_ACCEPT`**

**The frozen evidence supports \(g(C)=6{,}631\) under the original G1–G3.** All \(302{,}909\) delta units reconcile. I independently recovered the full local algebra at all eight final centers, and the deduction of smooth projective good reduction from that closure is valid.

Two changes matter for acceptance. Proposition 3.15 uses a nonintegral generator in its lying-over argument at \(b=\infty\). The preceding lemma supplies the correct generator. The same proposition also makes a false claim about replacing a fixed conjugate by a rational moving conjugate. I found **18 branch residues that change**, including two that change from zero to nonzero. The certified computation uses the fixed conjugate and survives both corrections.

Line numbers below refer to the submitted TeX. Page numbers refer to the compiled PDF. The new local arguments are in **§3.5**, and the verification narrative is in **§6**. §5 is the supplementary plane-curve verifier.

:codex-file-citation{path="C:\Users\OFFICE3\.gemini\antigravity\scratch\papers_v5_final_20261128\paper4_v2_0_0\paper\main.tex" purpose="source"} :codex-file-citation{path="C:\Users\OFFICE3\.gemini\antigravity\scratch\papers_v5_final_20261128\paper4_v2_0_0\paper\main.pdf" purpose="source"}

## Verification summary

| Check | Independent result |
|---|---|
| G1–G3, lines 91–93, pp. 2–3 | The three TeX items match v1.2.0 verbatim. SHA-256 of the three lines joined with LF begins `92187980afce8679` in both versions. G1 gives integral same-bidegree reduction, G2 gives the genus and census of the **special normalization**, and G3 gives the generic pairing and elimination data. |
| Exact-genus theorem, lines 706–714, pp. 26–27 | The transfer formula gives \(g(C)=6{,}631+\sum_Q\delta_Q(Y_0)\). Full local gains force each nonnegative defect to vanish. Thus \(T\to Y_0\) is an isomorphism. Flatness, finite presentation and smooth geometric fibers give smoothness over \(S\). Finite normalization of the projective model gives projectivity. [Stacks, smooth-fiber criterion](https://stacks.math.columbia.edu/tag/01V4) |
| Historical numerical evidence | All five baseline Python producers reproduced their frozen JSON in memory. This includes the \(1{,}398\)-fiber conductor calculation over \(8{,}479\) factor fields and \(376{,}062\) sheets, the \(M_2/M_6\) sweep, the 66-branch separator and its coefficient digest. The full T5 verifier and all three frozen Push verifiers passed. |
| Push-2 and Push-3 | The Push-2 symbolic producer and all four Push-3 symbolic and rank producers reproduced their frozen mathematical payloads. Elapsed-time fields were excluded from producer comparisons. The frozen files themselves were hashed byte-for-byte. |
| Independent final ranks | A separate primitive-element CRT calculation recovered **122, 122, 720, 720, 1,304, 1,304, 1,616, 1,616** on the eight centers, covering **107 branch orbits**. It reused the certified branch data and computed the final dimensions from residue minimal polynomials and nonzero linear coefficients. |
| Appendix C | The 22 net entries at lines 884–905 sum to **9,939**. All 25 Stage B rows matched their frozen center, chart, multiplicity, delta and rank increment. The four rule totals are \(316+29+16+12=373\). |
| Hashes, files and citations | The printed artifact digests and prefixes matched the corresponding frozen bytes or, for the three historical master prefixes, the contemporaneous audit records. This included the Lean sources and objects, six checker/export executables, the frozen \(E_p\) array and all four companion PDFs. All 25 bibliography keys and all 211 `ref`/`eqref` uses resolve. Reference **[13]** is the twin-factor paper and **[14]** is the rational-weights paper supplying G1–G3. |
| Lean scope | The receipts support \(6+40+14+15+12+26+14=127\) primary targets, plus 17 reusable targets. I checked the stored checker exits and the source/object hashes. The Lean genus declaration takes the arithmetic upper bound as a hypothesis. The local closure remains a Tier B result. |
| PDF | PyMuPDF rendered all **40 pages**. I found **zero `??`**, no page-edge clipping, no visibly broken table or display, and no footer collision. The minimum measured body-ink to footer-ink gap was **18.5 pt**. A literal zero-margin-overflow claim needs qualification below. |

## Findings

### BLOCKING

**B1. The finite algebra in Proposition 3.15 is wrong at infinity.** Lines 129, 448–455, 630 and 898, pp. 5, 18, 25 and 36. Line 630 applies lying over to \(A_c[t,\tau_\sigma,w,\widetilde\tau_\sigma]\) on all 56 nonexceptional centers. At \(P(R)=0,\ b=\infty\),
\[
\frac{b-t}{b}=\pi w\in\mathfrak m_v,\qquad
\frac tb=1-\pi w\in\mathcal O_v^\times,\qquad
v(t)=v(b)<0.
\]
Thus \(t\) cannot belong to a finite integral algebra over the arithmetic local ring there. There is also a ring-definition error. Line 129 defines \(A_c\) as the completed **special-fiber** ring, of characteristic \(p\).

**Replace the lying-over sentence with** “Let \(A\) be the arithmetic local ring at the center. On the chosen chart put \(A'=A[\ell t,\ell\tau_\sigma,w,\widetilde\tau_\sigma]\). Lemma 3.9 makes \(A'\) finite over \(A\). Apply residue transfer to this finite order and its special fiber.” Write \(\Phi^{\sharp\prime}=\ell\Phi'\) for the rescaled phase derivative. Use the chart-scaled generators in the Appendix C row as well. This repair supplies the premise needed for the argument and preserves the ranks. [Stacks, lying over](https://stacks.math.columbia.edu/tag/00GQ)

### MODERATE

**M1. The moving-conjugate assertion has explicit counterexamples.** Lines 652–657 and 674, pp. 25–26. I evaluated the printed \(X_1\) twice on the same capped branch series, changing only the point of translation from \(\bar\rho\) to \(\mp6-R\). Its residue changed on **9 of 15** branches of \(P=0\ \#25\) and **9 of 18** branches of \(Q=0\ \#23\). In the producer’s zero-based numbering and field coordinates:

| Center and branch | Fixed-conjugate residue of \(X_1\) | Moving-conjugate residue |
|---|---:|---:|
| \(P=0\ \#25\), branch 8 | \(0\) | \(367659z+992270\) |
| \(Q=0\ \#23\), branch 4 | \(0\) | \(205744z+997452\) |

With the 32 inherited Push-2 generators held fixed, replacing the conjugate in the **two new** PQ-11 generators still gave CRT dimension 720 at each center. Rank preservation therefore does not justify the printed residue assertion.

**Replace the parenthesis at line 674 with** “The certificate uses the fixed conjugate on the selected étale local factor. The conjugate factor follows by Galois symmetry, and faithful flatness descends equality of the orders.” The finite étale argument is valid at this odd inert prime. [Stacks, normalization and smooth base change](https://stacks.math.columbia.edu/tag/03GV)

**M2. Appendix C asserts disjointness of center keys that demonstrably recur.** Lines 602, 611–626, 644–671 and 877–905, pp. 24–26 and 36. Eight `P2reg2` centers recur in Push-2. Both `PQ22R1` centers recur in Push-3 at \(56\to61\). The six final \(PQ=0\) centers also recur. The accounting works because the credits are **successive rank differences at a fixed center**. The published caption instead claims the base-polynomial sets and center keys themselves are strictly disjoint.

**Replace the last sentence of line 881 with** “For each center revisited in a later stage, Net is the residue-degree-weighted increase over the preceding certified rank. Summing these increments counts each gained dimension once.” At line 877 replace the false displayed arithmetic \(292{,}970+9{,}939=302{,}909/302{,}909\) with \(292{,}970+9{,}939=302{,}909\), followed by “coverage \(302{,}909/302{,}909\).”

**M3. Table 3 combines two release increments and misrounds its first row.** Lines 694–702, p. 27. The caption mentions v1.2.0, but its row is missing. The frozen Push-1 master correctly reports \(+1{,}614\) **over T5**. Of that gain, \(1{,}040\) was already in the v1.2.0 manuscript. The gain over the published comparison baseline is \(574\). The \(1{,}040\) is the Lemma PQ increment. The frozen P4-07 report concerns open research questions.

**Replace the stage rows with the following figures.**

| Milestone | Increment | Proved | Open | Proved % | Genus upper bound |
|---|---:|---:|---:|---:|---:|
| v1.0.0 | — | 292,970 | 9,939 | **96.719%** | 16,570 |
| P4-06 | +3,661 | 296,631 | 6,278 | 97.927% | 12,909 |
| T5 | +3,872 | 300,503 | 2,406 | 99.206% | 9,037 |
| **v1.2.0 / Lemma PQ** | **+1,040** | **301,543** | **1,366** | **99.549%** | **7,997** |
| Push-1 over v1.2.0 | +574 | 302,117 | 792 | 99.739% | 7,423 |
| Push-2 | +746 | 302,863 | 46 | 99.985% | 6,677 |
| Push-3 / v2.0.0 | +46 | 302,909 | 0 | 100.000% | **6,631** |

The stratum totals independently give \(4{,}272+574+158+10=5{,}014\) and \(4{,}232+588+12+4+20=4{,}856\). The source-wide search found no surviving current \(7{,}997\) bound or `99.55%` claim. The occurrences of \(301{,}543\) at lines 98, 514 and 694 and of \(1{,}366\) at line 514 are historical.

**M4. The verification narrative overstates portability and the historical validator’s coverage.** Lines 799–805 and 823, pp. 32–34. The reviewed v2.0.0 project contains the TeX and PDF. Its runnable evidence is distributed among the supplied frozen trees and upstream archives. The Push verifiers contain absolute workstation paths. The Push subcertificates also contain producer timings. Finally, the explicit rejection of uncentered branches is present in the hardened **Push-3** validator. Frozen Push-2 still contains `oy if oy else n`. The eight numbered Push-3 F22 cases include an honest positive control and a positive companion inside case 6. The eight tamper mutations are a separate suite and all eight were rejected.

**Replace the relevant claims with** “The frozen Push verifiers run read-only on the documented workstation layout. Regeneration reproduces the mathematical payloads. The master digests identify the archived bytes, including timing fields. Push-3 passes eight numbered F22 scenarios with positive and negative controls, and rejects eight separate tamper mutations.” Attribute Nakayama verification to `verify_nakayama_layer` and quotient-precision checks to the producer routines. For a portable release claim, provide release-relative paths and test the assembled bundle from another root.

**M5. The archived Lean library has ten compiler warnings.** Lines 146, 799, 949 and 974–975, pp. 6, 32 and 37–39. The zero-warning claim holds for the seven primary modules and the 17-target V2 library. The exact archived nine-target source `3a17c7a88212` and object `0fefa02d6021` correspond to a receipt with **ten** Lean warnings and five successful checker exits. Some targets also use all three permitted axioms, making “strictly contained” inaccurate in its mathematical sense.

**Replace the sentence with** “The seven primary modules and the 17-target V2 library compiled without warnings. The archived nine-target V1 library passed all five checks with ten compiler warnings. Each target uses only axioms from the stated whitelist.” Use “five checker invocations” where implementation independence is discussed. `lean` and `leanchecker` share the official kernel.

### MINOR

**m1. State the resultants with their actual polynomial arguments.** Lines 520–527, p. 21. The frozen producer computes
\[
\operatorname{Res}(s^2-3s+12,s+9)=120,\quad
\operatorname{Res}(s^2+8s+1,9s+1)=10,\quad
\operatorname{Res}(s^2+10s+1,9s+1)=-8.
\]
The first quadratic against \(9s+1\) gives **1,000**. Replace “whose resultants with \(9s+1\)” with the three explicit identities. Label the displayed rational factorizations as the constant-cofactor **leading model**. The signed jet \(-1/150\) and its difference \(-9/100\) from \(1/12\) are correct.

**m2. The paired signs at infinity omit two conjugates.** Line 659, pp. 25–26. Replace \(r_1=\pm63/13\mp16i/13\) with “\(r_1=(63\pm16i)/13\) over \(P=0\), and \(r_1=(-63\pm16i)/13\) over \(Q=0\).” The frozen symbolic certificate contains all four roots.

**m3. Make the conditional scope consistent in standalone text.** Lines 19, 46, 68, 514 and 826, pp. 1–2, 21 and 34. The abstract, introductory summary, summary table and Theorem 3.16 state the hypotheses correctly. For the title and PDF metadata, use **“Exact Genus 6,631 under Companion Inputs (G1)–(G3), Symmetric Monodromy, Cover Rigidity, and Formal Algebraic Descent for the Curve of Simultaneous Reality.”** At line 514 use “Under (G1)–(G3), we close the remaining 1,366 units for every centered rank-one valuation.” At line 826 use “Under (G1)–(G3), all 302,909 plane delta units are accounted for and every residual arithmetic defect vanishes.”

**m4. Two floats interrupt the reading order.** Lines 692–715 and 960–997, pp. 26–27 and 38–40. Table 3 falls between the two halves of Theorem 3.16. Table 7 falls between bibliography entries [6] and [7]. Insert `\FloatBarrier` before Theorem 3.16 and before the bibliography, with `placeins` loaded. At 144 dpi I measured isolated right-side ink at \(x=525.5\) pt against the nominal \(524.4\) pt text edge. That is roughly 1.1 pt of glyph overhang. The tables remained readable.

## Local proof and provenance checks

Theorem 3.13’s localization at \((\mathfrak m_v,x_0,t)\) supports integral evaluation for nondiscrete rank-one valuations. The exact specialization gives \(A(0,t)=1/4-t^2/6\), \(D(0,t)=(3t^2-5)/24\), and \(D(0,0)=-5/24\) is a unit. The estimate \(v(s^2-t^2)\ge v(x_0)+2v(t)>v(x_0)\) justifies the division and reduction in the invariant argument. I independently differentiated the two reduced phases and recovered both signed obstructions:

| Center | Exact difference in \(\mathbb Q(i)\) | Reduction in the paper’s \(\rho\)-coordinate |
|---|---:|---:|
| \(P,\ R_0=25/11\) | \(24{,}356{,}988i/148{,}877\) | \(108782\rho+326346\) |
| \(Q,\ R_0=-25/7\) | \(3{,}322{,}863i/97{,}556\) | \(561070\rho+316796\) |

All nine new generator formulas at lines 622, 654–655, 659 and 663–665 match the producer expressions, including the two **plus** signs in the PQ-b0 denominators. The four groups contribute \(10,12,4,20\) units. The hardened master prefixes are `3b0e92265680` for T5, `0a3a8f0bd2c6` for Push-1, `a7301383bffc` for Push-2 and `94b7a30e3961` for Push-3. The historical audit prefixes `48cf4a3e`, `a970453c` and `7cc485c5` are correctly distinguished. :codex-file-citation{path="C:\Users\OFFICE3\.gemini\antigravity\scratch\p4_genus_push3_20261128\certs\P4_PUSH3_MASTER_CERT.json" purpose="source"}

**Read-only audit record.** All producer output was intercepted in memory. An initial conductor run stopped when the write guard also intercepted a multiprocessing pipe. The subsequent run completed all 1,398 fibers and reproduced the frozen digest. The independent CRT witness and the moving-conjugate counterexamples used the same certified branch inputs. The Lean results are receipt and hash checks. The original companion hypotheses remain external inputs, and I did not independently reprove every inherited mathematical assertion or confirm public access to the Zenodo record. No project or evidence files were modified.