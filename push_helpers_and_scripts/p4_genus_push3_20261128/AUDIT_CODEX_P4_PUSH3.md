# Independent referee report — Paper 4 Exact Genus Push-3

## Executive verdict

**`PASS_WITH_CAVEATS`. I independently certify all \(+46/46\) new \(\delta\)-units.** On the frozen Push-2 numerical baseline and the original Paper 4 hypotheses G1–G3, the certified total is **\(302{,}909/302{,}909\)**, the remaining defect is **zero**, and the characteristic-zero geometric genus is **\(g(C)=6{,}631\)**.

I reproduced both production certificates, checked the mathematical arguments for arbitrary rank-one valuations, and obtained full image dimension at all eight centres by a third method independent of both supplied rank algorithms. I found a false uniform expansion, an overstatement about a field-of-definition replacement, and a malformed branch list that passes both the stand-alone branch validator and its Nakayama test. The corrected expansion proves the required valuation bound. The replacement preserves the required rank. All 107 shipped branch records passed an explicit check for the defect in the validator.

| Centre | Branch orbits | Push-2 → Push-3 per geometric point | Residue degree | New units | Independently recovered full \(\mathbf F_p\)-image dimension |
|---|---:|---:|---:|---:|---:|
| `PQ22R1`, \(h=[818182,1]\) | 6 | \(56\to61\) | 1 | 5 | 122 |
| `PQ22R1`, \(h=[857149,1]\) | 6 | \(56\to61\) | 1 | 5 | 122 |
| `PQ-11`, `P=0 #25` | 15 | \(177\to180\) | 2 | 6 | 720 |
| `PQ-11`, `Q=0 #23` | 18 | \(177\to180\) | 2 | 6 | 720 |
| `PQ-inf`, `P=0 #28` | 10 | \(325\to326\) | 2 | 2 | 1,304 |
| `PQ-inf`, `Q=0 #28` | 14 | \(325\to326\) | 2 | 2 | 1,304 |
| `PQ-b0`, `P=0 #24` | 19 | \(399\to404\) | 2 | 10 | 1,616 |
| `PQ-b0`, `Q=0 #22` | 19 | \(399\to404\) | 2 | 10 | 1,616 |
| **Total** | **107** | | | **46** | |

I independently enumerated the positive-defect rows in the two Push-2 ledgers. The table exhausts those keys exactly once. The frozen arithmetic is \(302{,}863+10+12+4+20=302{,}909\). Paper 4’s transfer formula then gives \(g(C)=6{,}631+\sum_Q\delta_Q(Y_0)=6{,}631\). [Paper 4 transfer proposition](C:/Users/OFFICE3/.gemini/antigravity/scratch/paper4_exact_genus_6631_20261126/github_zenodo_release/paper/main.tex:113)

## 1. `PQ22-TightTight` and the two `PQ22R1` centres

**The residue has the positive sign.** Write \(x=x_0\), \(r_\pm=1\pm t\), and temporarily hold the coefficients of the true cofactor \(B\) fixed. Evaluating \(w\Phi'(\rho+w)\) at zero gives
\[
V=(-xr_+)(-xr_-)B(0)=+B_0x^2(1-t^2).
\]
In the variable \(u=w/x\), I differentiated \((u-r_+)(u-r_-)B(xu)/u\) and substituted its stationary derivatives directly into the formula for \(h\). My independent SymPy calculation gave
\[
\begin{aligned}
 A(0,t)&=(3-2t^2)/12,&D(0,t)&=(3t^2-5)/24,\\
 A_x(0,0)&=a_0/2-B_1/(2B_0),&
 D_x(0,0)&=5B_1/(24B_0),\\
 \mathcal I_x(0,0)&=6a_0-4B_1/B_0.
\end{aligned}
\]
Here \(a_0=A_{\rm amp}'/A_{\rm amp}\) at the pole. Terms involving the second derivative of the amplitude or the second and higher cofactor jets carry at least \(x^2\) in this calculation.

**Regularity holds for the full rational cofactor.** The correct evaluation ring is
\[
\mathscr R=\mathcal O_v[x,t]_{(\mathfrak m_v,x,t)}.
\]
At \(r_\pm\) the scaled first stationary derivative is \(\pm2tB(xr_\pm)/r_\pm\). Thus \(H(t)=t^3Vh_+\) is regular in \(\mathscr R\). The displayed common multiplier \(192(1-t^2)^2B(xr_+)^3B(xr_-)^3\) is a unit. The rational denominators internal to \(B\) and the logarithmic amplitude derivatives also have unit constant terms. Now \(A=(H(t)-H(-t))/t\) and \(D=H(t)+H(-t)\). Clearing the unit denominators makes divisibility of the first numerator by \(t\) exact. Both expressions are even, and \(D(0,0)=-5/24\) is a unit. This supplies the full-cofactor argument beyond the producer’s cubic Taylor model. [Proof, lines 30–58](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM1_PROOFS.md:30) · [Symbolic model, lines 55–108](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_sym.py:55)

Since \(A,A'\) are units, \(A/t^2=A'/s^2\) first gives \(v(t)=v(s)\). The common constant term \(-1/6\) in the divided expressions cancels exactly, leaving
\[
s^2-t^2=4t^2y_0R'_1-4s^2x_0R_1,\qquad
v(s^2-t^2)\ge v(x_0)+2v(t)>v(x_0).
\]
This uses only positivity of \(v(t)\). It covers both \(v(t)\ll v(x_0)\) and \(v(t)\gg v(x_0)\). In particular, one must retain the entire universal function
\(\mathcal I_0(u)=25(3-2u)^3/[27(5-3u)^2]\) before comparing the two poles. Its difference is divisible by \(s^2-t^2\) in the evaluation ring.

Small positive valuations of coefficient perturbations cause no loss. The specialization at \(x=0\) is universal for **every** unit \(B_0\). The first cofactor-dependent term already carries \(x\). Coefficientwise reduction of \(wB(w)=\Phi'_0(\rho+w)\) in the residue field gives \(B_0\equiv\Phi''_0(\rho)\) and \(B_1/B_0\equiv\Phi'''_0(\rho)/(2\Phi''_0(\rho))\). Only congruence modulo \(\mathfrak m_v\) is required after dividing the invariant difference by \(x_0\). Moreover, in the tight-tight case \(y_i-\bar\rho=y_0(1\pm s)\) has valuation exactly \(v(x_0)\).

My independent closed-point results, using the root with positive imaginary part, were as follows.

| Native quadratic | \((r_0,b_0,\alpha)\) | \((r_0,b_0)\bmod p\) | \(\kappa(\rho)^2/\Phi''_0(\rho)-\kappa(\bar\rho)^2/\Phi''_0(\bar\rho)\) | Reduction |
|---|---|---|---|---|
| \(P\) | \((25/11,3/16,-1/16)\) | \((181821,937503)\) | \(24356988i/148877\) | \(108782\rho+326346\) |
| \(Q\) | \((-25/7,-3/10,1/5)\) | \((142854,100000)\) | \(3322863i/97556\) | \(561070\rho+316796\) |

The base-place arrays are ascending polynomial coefficients. Thus \(181821+818182=p\) and \(142854+857149=p\) verify the two labels. Both differences are nonzero in \(\mathbf F_{p^2}\), with the signed reductions shown. This contradicts the squared identity forced by tight-tight cross-pairing.

**The three generators survive all remaining pairings.** For both quadratics, \(\rho^2+\bar\rho^2=36-50=-14\), whereas \(2\rho\bar\rho=50\). Hence the implemented signs are \(t_{\rm in}=\mathrm{se}+14f_4\) and \(t_{\rm cr}=\mathrm{se}-50f_4\). Within-pole pairing gives \(t_{\rm in}=f_4[(x_1x_2-\rho^2)+(y_1y_2-\bar\rho^2)]\), of valuation at least \(v(V)/2\). Cancellation can only improve this bound. The two within-cluster gaps give the discriminant order, and the Ferrari cross-product gives the derivative order. With \(v(V)=1\), the resulting lower bounds are:

| Regime | \(v(\mathrm{Dc})\) | \(v(F_d)\) | \(v(V^2/\mathrm{Dc})\) | \(v(a_1^4/\mathrm{Dc})\) | \(v(VF_dt_{\rm in}^2/\mathrm{Dc})\) |
|---|---:|---:|---:|---:|---:|
| Within-pole separated | 2 | 0 | 0 | \(\ge0\) | \(\ge0\) |
| Cross equal separated | 2 | 1 | 0 | \(\ge0\) | 0 |
| Cross unequal, \(1/4\le a<1/2\) | \(4a\) | \(2a\) | \(2-4a\) | \(\ge0\) | \(1-2a\) |

I also formed the three quotients directly from the branch series for \(T,\mathrm{se},f_0,\ldots,f_4\). They agreed with the Weierstrass evaluations through every conductor cutoff. Both centres reproduced **\(61=61\)**, with at least **500** coefficients of surplus for each new Weierstrass-evaluated generator. [Generator definitions](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_cert.py:145) · [Dual rank checks](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_cert.py:284)

## 2. `PQ-11-Close`

At the conjugate pole, the translated linear coefficient is \(-(x+y)U_0+xyU_1\), so its valuation is at least \(v(x)\) when \(v(x)\le v(y)\). At the native pole, \(g_{R,0}\) is a unit times the difference of the two offsets. The discriminant is a unit times \((x-y)^2\). Unequal depths give the minimum exactly. At equal depths a larger denominator order would produce a tight pair, excluded in the frozen profiles. In particular the regular root has bounded jet, while a tight pair has opposite initials of order strictly below \(-v(V)\). It cannot self-pair or supply the bounded partner. [Frozen profile derivation](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/P4_PUSH2_REPORT.md:114) · [Push-3 quotients](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_cert.py:407)

Here is my recomputation with all valuations divided by \(e=v(\pi)\). The final column is the separately recovered special-fibre branch census.

| Profile | \(v(w)/e\) | \(v(x)/e\) | \(v(g_{R,0})/e\) | \(v(\mathrm{Dc})/e\) | Lower bound for \(X_1/e\) in valuation | Lower bound for \(X_2/e\) in valuation | P, Q orbits |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1a | 1 | 1 | 1 | 2 | 0 | 1 | 3, 3 |
| 1b | \(1/3\) | \(2/3\) | \(1/3\) | \(4/3\) | \(1/3\) | 0 | 2, 3 |
| 2a | 1 | 1 | 1 | 2 | 0 | 1 | 6, 6 |
| 2b-i | 1 | \(1/2\) | 1 | 1 | \(1/2\) | \(1/2\) | 2, 4 |
| 2b-ii | 3 | 1 | 1 | 2 | 2 | 3 | 2, 2 |

The two bound columns denote \(v(X_1)/e\) and \(v(X_2)/e\). On both centres, adjoining the generators individually gave prime-field image dimensions **\(714\to718\to720\)**. Subtracting the plane dimension 360 and dividing by two gives **\(177\to179\to180\)**. Both supplied closure routines returned 720. The minimum precision surpluses were 99 and 101.

**The residue-field calculation is legitimate.** In characteristic zero the translated generator is defined after adjoining \(\rho\) in \(\mathbf Q(i)\). In characteristic \(p\) the coefficient field used by the code is \(k=\mathbf F_{p^2}\). Since \(p\equiv3\bmod4\) and \(p\nmid 2\), adjoining \(i\) to the arithmetic base at \(p\) is finite étale. After choosing the point with \(R\equiv\rho\), the valuation proof applies there, and conjugation gives the other choice. Normalization commutes with this base change. In the completed special local ring the simple root of \(X\) lifting the residue coordinate gives the coefficient-field embedding. The rank routine adjoins its **diagonal** image under the branch embeddings and does linear algebra over \(\mathbf F_p\). Thus a prime-field gain of 360 represents 180 per geometric point. There is no second factor of two to apply. I also recovered full dimension 720 on both centres after replacing \(\bar\rho\) by \(\mp6-R\) in the two new generators. [Prime-field rank implementation](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_common.py:406) · [Normalization under smooth base change](https://stacks.math.columbia.edu/tag/03GV)

## 3. `PQ-inf-Close`

When \(v(w)>0\), reduction fixes \(\ell=0,\ w=0,\ o^\sharp=1\). Writing \(K_\rho=(\rho-25)O(\rho)\), I obtained the reduced quartic directly from the phase as
\[
 K_\rho(z-\bar\rho)(25-z)
 \big[\alpha^\sharp_0 O(z)+zO'(z)\big],
 \qquad \alpha^\sharp_0=-\rho O'(\rho)/O(\rho).
\]
It has four distinct roots in every case. For \(\rho=-3\pm4i\), the fourth root is \(63/13\mp16i/13\). For \(\rho=3\pm4i\), it is \(-63/13\mp16i/13\). I checked the factorizations and leading coefficients directly over \(\mathbf F_{p^2}\), as well as replaying the exact Gaussian-rational calculation. [Quartic construction](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream2_sym.py:208)

The simple-pole initial is \((6\gamma^2+6\gamma+1)/(12\lambda_{\rm pole})\). At \(25\) it gives \(-1/(12\ell)\). At \(\bar\rho\) it gives \(+1/(12(V/b))\). Both have negative valuation. The regular fourth root has bounded jet, so its only possible partner is \(\xi_\rho\).

**The deeper-root valuation survives a correction to Lemma U1.** Put \(x=R-\rho,\ y=\xi_\rho-\rho,\ \lambda=y/x,\ S=B_0x^2\), with \(v(y)>v(x)>0\). In the scaled coordinate the exact phase derivative is
\[
 \frac{(u-1)(u-\lambda)}u\,\frac{B(xu)}{B_0}.
\]
The denominator of \(B\) has unit constant term. Consequently \(B(y)-B(0)\in y\mathcal O_v\), including for nondiscrete valuations. Substituting \(B(y)/B_0=1+x\lambda b_1\) in the exact jet formula, I obtained a denominator for \(Sh(y)-1/(12\lambda)\) of
\[
 24(\lambda-1)^3(1+x\lambda b_1)^3.
\]
It is a unit, and the remainder reduces to 1 modulo \((x,\lambda)\). Since \(S\lambda=V/b\), the deeper root has exactly \(v(h^\sharp(\xi_\rho))=-v(V/b)<0\). This contradicts its forced bounded partner. Hence \(v(w)\le e\) for every centred valuation and \(\pi/w\) is integral. [Lemma U1 as submitted](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM2_PROOFS.md:29)

On each centre the two special branches with \(v(w)>0\) gave \(v(w)/e=1,1/3\). Both production gains reproduced **\(325\to326\)**, with minimum precision surplus **202**.

## 4. `PQ-b0-Close`

**Step 0 is exhaustive.** I retained \(o\) as an independent variable, substituted only \(V=\pi w\), and cancelled the exact factors in the phase. For both native quadratics the rescaled quartic is polynomial in \(R,z,w,o\). Thus reduction at \(o=0\) needs only \(v(o)>0\). The result is
\[
 (z-\bar\rho)O(z)L_{\bar w}(z),\qquad
 L_{\bar w}(z)=K_\rho[\bar\alpha(25-z)+z],\qquad
 \bar\alpha=\rho/(\rho-25)-\bar w\,\rho X'(\rho).
\]
In particular \(L_{\bar w}(25)=25K_\rho\) is a unit. The linear factor can algebraically have a regular root, but then there is one bounded jet and three divergent simple-pole jets, which cannot be paired. The six remaining values of \(\bar w\) are distinct modulo \(p\). They give the five stated types, with two choices of doubled opposite root. [Regime classification](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM2_PROOFS.md:98)

**\(g_1=\pi\widetilde\vartheta_R\).** On `0`, `rhobar` and the two doubled-opposite cases, both denominator factors are units. At infinity, transforming the amplitude as a differential preserves \(h\) and gives \(\gamma_\infty=-1/2\). The exact sign is
\[
 \widetilde f_4=(R-25)O(R)(1-\alpha-2b).
\]
The infinity regime has \(\bar\alpha=1\) and \(\bar w\ne0\). Its three finite simple-pole jets have order \(-e\). Pairing gives \(v(\widetilde f_4)=e\), while \(\widetilde F_*(R)\) is a unit. In `R(rho)`, a shallower moving root or a tight equal-depth pair gives the wrong jet order. If \(v(b_{\rm root})>e\), then \(v((R-\rho)-b_{\rm root})=e\) directly. The proof allows that inequality and does not need to exclude it. On the shipped `R(rho)` branches I found \(v(w)=e\) four times at each centre. [Denominator proof](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM2_PROOFS.md:111)

**\(g_2=\mathrm{Dc}/(\pi+\mathrm{Dc}^2)\).** The binary discriminant is a unit on `0`, `R(rho)` and `inf`, including the simple root at infinity. On `rhobar`, the two opposite simple poles cannot self-pair. Direct calculation of the simple-pole correction \(\varepsilon=\psi'/\psi^2-(A'/A)/\psi\) gave norm \(640/81\) for their difference. Cross-pairing forces the double-root gap to have order \(e/2\).

For a doubled opposite pole, within-pairing equates the two exterior simple-jet orders and gives \(v(o)=v(V)\). For cross-pairing, match the double cluster first to the simple pole of the **same** residue \(o\). A shallower root has the wrong initial. At a deeper root, subtraction of \(1/(12o)\) leaves a correction of order \(-2v(x)\), by the corrected rescaling above, while the corresponding simple-pole correction is bounded. A tight root also has the wrong order. In the equal separated case, matching the \(1/12\) initial requires \(s^2-3s+12=0\) in the offset ratio, and the companion initial can vanish only at \(s=-9\). Their resultant is 120, a \(p\)-unit. The companion therefore has order \(-v(o)=-v(V)\). Since \(w\) is a unit, both equal \(-e\). This verifies the Push-2 input for Pairing B without assuming the desired equality at the start. In both pairings the single nonunit gap has order \(e/2\), giving \(v(\mathrm{Dc})=e\) and \(v(\pi+\mathrm{Dc}^2)=e\). [Two pairing cases](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM2_PROOFS.md:126)

**\(g_3=g_{\bar\rho,1}/(F_d+g_{\bar\rho,1}^2)\).** I rebuilt the reduced Ferrari cubic over \(\mathbf F_p[i]\) directly from the reduced quartic. In all 20 non-`rhobar` specializations I obtained
\[
 \gcd(F_{\rm fer},F'_{\rm fer}+g_{\bar\rho,1}^2)=1.
\]
The distinct-root counts per native root were \(3,3,3,2,2\). All **52** denominator values agreed with the exact certificate after reduction. The doubled quartic root makes the two cross partitions give the same Ferrari value. At that double cubic root \(F'_{\rm fer}=0\), and the denominator is exactly \(g_{\bar\rho,1}^2\). Its norm residues in the two opposite-root cases were \(\{225106,650506\}\) for \(P\) and \(\{642718,665698\}\) for \(Q\). All four are nonzero.

On `rhobar`, the nonzero \(\varepsilon\)-difference excludes within-pairing. Exactly one of the four Ferrari cross-differences then has order \(e/2\), giving \(v(F_d)=e/2\). The translated quartic gives \(v(g_{\bar\rho,1})\ge e/2\), so its square cannot cancel \(F_d\). The quotient is integral. Both centres reproduced **\(399\to404\)**. The minimum surpluses for \(g_1,g_2,g_3\) were respectively **60, 58, 59**. [Ferrari and translated-coefficient proof](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM2_PROOFS.md:138)

## 5. Software, precision and certificate integrity

- **Read-only replay.** `python -B verify_p4_push3.py` passed. A second run with a Python audit hook rejecting write opens and filesystem mutations also passed. I replayed both symbolic and both production scripts with the final JSON writes captured in memory, single-threaded FLINT and `OPENBLAS_NUM_THREADS=1`. All four parsed payloads matched their stored certificates after excluding elapsed-time fields. The master regenerated byte-for-byte with Windows line endings. Its SHA-256 was `7cc485c5ae0f0f86bcdabc3335d62a23d6716a2f674cce410bf379de6306318f`. I wrote no project, upstream, or temporary audit files.
- **Branches and precision.** I checked \(y_i(0)=0\), recomputed \(E(u_i,y_i)=0\bmod s^n\) with a second evaluator, and verified \(n>2H_i+1\) on all **107** records. The production rank inputs debit the Hensel loss before division and debit the denominator order afterward. The working \((n,\max H)\) were \((536,12),(192,29),(512,103),(256,65)\) for the four theorem families respectively. The plane conductor-layer checks passed at all eight centres. I independently checked the Ferrari residual on all 62 Stream 2 branches and the 33 `PQ-11` branches. [Quotient precision](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_common.py:76) · [Stream 1 cap](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_cert.py:484) · [Stream 2 cap](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream2_cert.py:165)
- **Independent rank witness.** For each centre I formed a linear combination \(L\) of the coefficient-field generator, plane coordinates and algebra generators, using prime-field coefficients from `random.Random(38)`. In every branch its residue had full residue degree. The residue minimal polynomials, computed by Frobenius products, were pairwise distinct. Whenever the conductor cutoff \(c_i>1\), the coefficient of \(s_i\) in \(L\) was nonzero. Thus the minimal polynomial on that truncated branch is \(m_i^{c_i}\), by separability. The Chinese remainder theorem gives dimension \(\sum_i c_i\deg m_i\) for \(\mathbf F_p[L]\) alone. This yielded the full dimensions in the executive table without calling either production rank routine.
- **Scope of independence.** The fresh rank witness and direct quotient checks use the frozen curve coefficients and branch extraction library. I verified the extracted records and re-proved full image dimension. The earlier 302,863 units and the companion data in G1–G3 remain the upstream inputs to this incremental audit.

## 6. Findings by severity

### BLOCKING for the stand-alone validator

**B1. An uncentred nonroot can pass both F22 and Nakayama.** In `branch_eval`, a unit \(y\) has `order(y) == 0`. The expression `oy if oy else n` treats it like the zero series and evaluates only the constant row. Take \(E=y(y-u)\), \(u=s\), \(n=64\), \(\mu=2\), and supply \(y_1=1+s,\ y_2=1+2s\). The true residuals have constant term 1. `validate_branches_strict` returned `[1, 1]`, and `verify_nakayama_layer` returned `(1, 2, 3)` with the correct target \(\delta=1\). **Fix:** require \(y(0)=0\) in shifted coordinates and distinguish a zero series from a unit in the evaluator. Add this two-record fixture. The separate centering and residual checks on all 107 production records close this finding for the submitted genus result. [Evaluator](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_common.py:46) · [Validator](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_common.py:269) · [Layer check](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_common.py:459)

### MODERATE

1. **Lemma U1 overstates the uniform subleading expansion.** The true scaled regular part at zero is \(-(1+\lambda)+\lambda x B'(0)/B_0\). The producer tests the model \(\lambda/u+(u-1)\). For \(B=1,\ \lambda=x^2,\ z_0=-3+4i\) and the paper’s own amplitude, I obtain
   \[
   Sh-\frac1{12\lambda}-1=\frac{19+17i}{200}\,x+O(x^2).
   \]
   This does not belong to \(\lambda\mathcal O_v\) when \(x\) has positive valuation and the displayed coefficient is a unit. Replace \(1+O(\lambda)\) by \(1+(x,\lambda)\mathcal O_v\) and use the full-cofactor unit denominator in §3 above. Both the leading valuation and the nonzero rescaled correction survive. [Proof line 39](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM2_PROOFS.md:39) · [Model calculation](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream2_sym.py:92)
2. **The literal localization in Stream 1 admits nonintegral constants.** Localizing at \((x,t)\) inverts every nonzero element of \(\mathcal O_v\), including \(p\). Membership alone cannot imply integral evaluation as asserted in line 46. Use \((\mathfrak m_v,x,t)\), or explicitly localize only at polynomials with unit constant coefficient. The actual rational derivatives meet the stronger condition. [Ring definition](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM1_PROOFS.md:32) · [Use in the valuation bound](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM1_PROOFS.md:46)
3. **The moving-conjugate replacement changes a measured branch order.** On `Q=0 #22`, zero-based branch 2, I obtained \(e=2,\ H=65,\ c=64,\ \operatorname{ord}F_d=1\). Replacing \(\bar\rho\) by \(6-R\) changed \(\operatorname{ord}g_{\bar\rho,1}\) from **3 to 2** and \(\operatorname{ord}g_3\) from **2 to 1**. Both residues are zero. Full image dimension remained 1,616 with either choice on both centres. Restrict the remark to preservation of the requisite inequalities and residues, and give the étale argument for the implemented generator. [Field remark](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/STREAM2_PROOFS.md:96) · [Stored branch orders](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/certs/push3_stream2_cert.json:385)
4. **The verifier’s claim to check every field and the full symbolic mathematics is too strong.** In separate in-memory controls, `verify_master_dict` accepted a false `genus_bounds` string, an empty Stream 2 precision-surplus map, inconsistent plane/ambient dimensions, and a symbolic `diff_Qi` changed to `"0"` with its Boolean flag retained. Ordinary subcertificate file edits are detected against an intact master hash. The semantic checker still accepts these inconsistent payloads, and the unchecked master prose needs no subcertificate change. Require exact generator/key sets, recompute dimension identities and signed residues, and check the serialized conclusion. Also authenticate the two consumed Push-2 ledgers against their upstream master. I checked those two hashes separately. [Advertised coverage](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/verify_p4_push3.py:12) · [Symbolic checks](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/verify_p4_push3.py:93) · [Precision checks](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/verify_p4_push3.py:223)
5. **The report misdescribes G1–G3.** G1 supplies the function field, bidegree and geometrically integral same-bidegree reduction. G2 supplies the degree-269 special cover, different and singularity census. G3 supplies the generic \(2,2,1\) correction partition and elimination inputs. Good reduction of the normalized curve is a consequence of closing the arithmetic defects. Calling it an input makes the headline appear circular. Replace the parenthesis in line 6 with the original three hypotheses and identify \(309{,}540\) as the arithmetic genus of the plane model. [Push-3 scope statement](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/P4_PUSH3_REPORT.md:6) · [Original G1–G3](C:/Users/OFFICE3/.gemini/antigravity/scratch/paper4_exact_genus_6631_20261126/github_zenodo_release/paper/main.tex:81)

### MINOR

- **Push-2 provenance.** The historical independent audit records master hash `a970453c…`. Push-3 pins the subsequent hardened Push-2 master `a7301383…`. The current Push-2 verifier passed, and the eight open rows and numerical baseline reconcile. Identify the hardened revision and the historical audit receipt separately. [Historical receipt](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/AUDIT_CODEX_P4_PUSH2.md:117) · [Hardened revision](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/P4_PUSH2_REPORT.md:4)
- **Rank labels and independence.** The report’s `652/652` and `808/808` are recovered defect dimensions. The ambient prime-field ranks are 1,304 and 1,616. The two `PQ-11` routines use different closure schedules but share the transposed FLINT RREF and pivot-selection technique. Label the dimensions and shared dependency explicitly. [Report rows](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/P4_PUSH3_REPORT.md:29) · [Second closure routine](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_cert.py:90)
- **Symbolic coverage and sign assertion.** The Stream 1 docstring advertises tests of all 34 `PQ-11` valuation expressions. Its loop evaluates the two new expressions. The closed-point cross-check also permits either sign after fixing the Gaussian embedding. Narrow the coverage description and require the signed equality. Both signed equalities passed independently. [Coverage description](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_sym.py:17) · [Sign test](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_sym.py:295) · [Actual valuation loop](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_sym.py:377)
- **Auxiliary classification precision.** The `PQ22R1` configuration helper re-extracts branches and requests raw precision \(n\). The downstream rank path correctly uses \(n-H\). Reuse the already validated branch records and capped quotient when computing configuration tags. The native residues and direct branch quotients agreed at capped precision on all 12 affected records. [Classification call](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_cert.py:227) · [Capped rank evaluation](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push3_20261128/p4_push3_stream1_cert.py:273)