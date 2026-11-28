**Verdict: `PASS_WITH_CAVEATS`. I independently certify all 746 new delta-units.** On the frozen Paper 4 inputs G1–G3 and the Push-1 baseline, the certified total is **302,863 of 302,909** (99.984814%). The remaining 46 units give the enclosure **\(6,631\le g(C)\le 6,677\)**.

The audit found a false branch-certification claim, a nonuniform Laurent estimate, and a sign error in PQ-1. Each has a concrete correction below. The corrected arguments and independent computations preserve every production gain. I wrote no files.

## Per-lemma certification

The generator column counts the production expressions checked against the valuation bounds. For `P2reg2_close` it includes the inherited Push-1 generators. The open column counts units after Push-2. [PQ generator definitions](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_pq_cert.py:176) · [Other-centre generator definitions](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_other122_cert.py:83)

| Lemma | Closed centres | Generators | New units | Open | Verdict and decisive check |
|---|---:|---:|---:|---:|---|
| PQ-1 | 2 | 11 | 112 | 0 | **CERTIFIED**. Corrected signed jet still excludes the unequal-depth case. All three saturated Gröbner tests returned \([1]\). |
| PQ-2 | 4 | 10 | 96 | 0 | **CERTIFIED**. Cross-pairing gives \(3D=2e\). The regular-centre displacement has order at least \(e>D\). |
| PQ-3 | 2 | 12 | 60 | 0 | **CERTIFIED**. The triple depths are \(e/3\). Both saturated elementary-symmetric-function tests returned \([1]\). |
| PQ-4 | 6 | 8 | 48 | 0 | **CERTIFIED**. The regular-triple collision gives \(D=e/4\) and \(v(F'_{\rm fer})=v(\Pr)=e/2\). |
| PQ-5 | 4 | 7 | 16 | 0 | **CERTIFIED**. Both separated and tight pairs give \(v(F'_{\rm fer})\ge5e/6\). Production uses the supported direction \((F'_{\rm fer})^6/\pi^5\). |
| PQ-6 | 6 | 3 | 32 | 0 | **CERTIFIED**. \(v(w)\ge e\), and \(v(g_{R,0})=e\) even when \(v(w)>e\). |
| PQ-7 | 6 | 1 | 32 | 0 | **CERTIFIED**. The two pole roots pair together at equal depth, making \(\vartheta_{\bar\rho}\) integral. |
| PQ-8 | 4 | 4 | 8 | 0 | **CERTIFIED**. Both pole charts give orders \(e,e/2,0\) for \(g_{p,0},g_{p,1},g_{p,2}\). |
| PQ-9 | 4 | 6 | 8 | 0 | **CERTIFIED**. All four constant-jet differences are nonzero. Both \(v(w)/e=1,1/3\) pass. |
| PQ-10 | 4 | 7 | 8 | 0 | **CERTIFIED**. All four constant-jet differences are nonzero. Both \(v(F'_{\rm fer})/e=1/2,1/4\) pass. |
| PQ-11 | 2 | 32 | 144 | 12 | **CERTIFIED**. All 32 expressions have nonnegative lower bound in each of the five profiles. |
| PQ-b0 | 2 | 5 | 16 | 20 | **CERTIFIED**. All five cubic types give \(v(o)=v(V)\ge e\). All sixteen conjugate/configuration norm evaluations passed. |
| PQ-inf | 2 | 3 | 8 | 4 | **CERTIFIED**. All six cubic types in the union give \(v(1/b)=v(V/b)\ge e\). |
| PQ12R2 | 4 | 14 | 72 | 0 | **CERTIFIED**. The rescaled L3 correction excludes the deceptive unequal-depth match. All four double-pole orientations checked. |
| P1PQ12R1 | 6 | 5 | 24 | 0 | **CERTIFIED**. Both pairings give \(v(V)=v(\mathrm{Dc})=v(g_{p,0})\) in the applicable chart. |
| PQ11P2 | 6 | 7 | 18 | 0 | **CERTIFIED**. Correct finite-chart sign, stationarity, nonzero phase norm and distinct pole corrections at all six centres. |
| P2reg2_close | 8 | 8 or 9 | 12 | 0 | **CERTIFIED**. The pinch holds at all five \(\gamma=-1/2\) centres. Both translated quotients pass at the three \(\gamma=-1\) centres. |
| Mix25R3 | 2 | 11 | 10 | 0 | **CERTIFIED**. All eleven quotients pass in both configurations. The two regular-regime \(g_{R,1}\) residues are \(1440\) and \(480\), both units. |
| PQ22R1 | 2 | 16 | 22 | 10 | **CERTIFIED**. Both conjugate constant differences are nonzero. The denominator estimates survive arbitrarily tight cross-pairing. |
| **Total** | **76 positive-gain centres** | | **746** | **46** | **588 on \(PQ=0\), 158 on `other_122`** |

Ten additional \(PQ=0\) centres were already closed. They were included in the branch and rank replay, bringing production coverage to **86 centres**.

## Findings by severity

**BLOCKING for the stand-alone F22 checker.** The production drivers really do call `certify_branches_strict` at every centre. Instrumentation counted **58 successful production calls covering 203 branch records** on \(PQ=0\), and **28 covering 84 records** on `other_122`. Its orbit signature accounts for Frobenius but omits uniformizer rescaling. I supplied the actual production function with
\[
E=(y^2-u)(y^2-4u),\qquad (u,y)=(s^2,s),\ (s^2,-s).
\]
It accepted both records at \(n=64,\ H=3\). They describe the same parabola and omit the other one. The downstream Nakayama test rejected this input with layer increment **2 against a required 4**. [Orbit signature](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_common.py:87) · [Production validator](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_common.py:193)

I independently checked all **287 production records** modulo uniformizer rescaling and Frobenius. Concretely, for \(u=cs^q,\ y=\sum y_i s^i\), a Bézout combination of \(q\) and supported exponents produces a coefficient of scaling weight one. Dividing \(c\) and the \(y_i\) by its corresponding powers gives a rescaling-invariant tuple. I compared tuples at a common Hensel-certified cutoff, including the base-field embedding, and checked the full residue-field orbit degree. **All 287 passed**, as did every production Nakayama layer. This closes F22 for these data. [Layer implementation](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_common.py:294) · [Nakayama’s lemma](https://stacks.math.columbia.edu/tag/00DV)

**BLOCKING for the unrestricted additive \(o(1)\) in L4.** The displayed formula for \(Vh(a)\) cannot carry an additive \(o(1)\) uniformly into a tight pair. Take \(B=1\), \(A(w)=1+w\), \(a=t\), \(b=t+t^3\). Direct differentiation gives the difference from the constant-amplitude formula as
\[
\frac{ab^2}{(1+a)(a-b)^2}
=\frac{(1+t^2)^2}{t^3(1+t)}.
\]
Its valuation is negative. The repair is to clear the denominator before taking initials. For \(v(a)=v(b)=E\) and \(v(a-b)=C>E\), the numerator has a nonzero leading term, the two jets have opposite initials, and each has valuation \(E-3C\). I used this estimate in the tight cases. Comparisons that need a subleading term use rescaled L3 or the symmetric pinch identity. [Submitted L4 statement](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/P4_PUSH2_REPORT.md:65)

**MODERATE — PQ-1 has a genuine sign error.** In the ordering \(X<Y=Z\), boundedness of \(h(y)\) forces \(z/y\equiv-9\). The triple-pole residue is \(V=-B(0)xyz\). Direct substitution into the stationary correction gives **\(Vh(z)\to-1/150\)**. The certificate records \(+1/150\). The corrected difference from the required \(1/12\) is **\(-9/100\)**, a \(p\)-unit, so the exclusion survives. I independently formed the saturated equations from the rational jets themselves. The three PQ-1 bases and two PQ-3 bases all returned \([1]\) over \(\mathbb F_{1,000,003}\). [Signed computation](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_symbolic_certs.py:148)

**MODERATE — the `other_122` branch evaluator receives excess precision.** Hensel certifies the root through \(n-H\), while the driver passes \(n\) to the Weierstrass-element evaluator. I reevaluated all **803** recorded generator orders with numerator precision capped at \(\min(n-H,e_i n_{\rm el})\), then debited the denominator pole. Every order matched. The smallest margin above an exact numerator order was **68**. The smallest quotient-precision surplus above a conductor cutoff was **58**. [Evaluation call site](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_other122_cert.py:320)

**MODERATE — verifier `PASS` has narrower coverage than the report implies.** An in-memory control changed the master’s PQ-1 gain from 112 to 0 and its `genus_lower` to 0. The verifier still printed `PASS`. Its PQ loop also counts rows without requiring a distinct complete index set on each place. On the actual files I checked centre identities against Push-1, independently summed the lemma rows, and rebuilt the master byte-for-byte. [Verifier](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/verify_p4_push2.py:99) · [Master](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/certs/P4_PUSH2_MASTER_CERT.json)

**MINOR — chart, denominator and reproduction wording.** At \(b=\infty\), the phase used for the reduced numerator is \(\Phi'/b\), with native residue \(V/b\). In PQ22R1, the implementation of \(\Pr=\zeta^2\mathrm{Dc}/(F'_{\rm fer})^2\) does contain a denominator other than \(V\). Its paired-root product identity proves integrality, including in the tight-tight case. Finally, the first four commands in the report’s reproduction block write certificates when run normally. I redirected their outputs to memory. [Phase setup](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/P4_PUSH2_REPORT.md:96) · [PQ22R1 generators](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_other122_cert.py:136) · [Reproduction block](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/P4_PUSH2_REPORT.md:153)

## All-valuation checks

**F04 and the reduced cubic.** Put \(X=P\) or \(Q\), let \(O\) be the other quadratic, and let \(\ell=1\) on the finite chart and \(\ell=1/b\) on the infinite chart. Write \(w=\ell V/\pi\) and \(o^\sharp=\ell o\). Push-1 supplies arithmetic integrality before the residue classification. Cancelling the exact factor \(\pi\) gives
\[
\overline{\ell F/\pi}
=X(z)(\rho-25)O(\rho)
\left[\bar\alpha^\sharp O(z)(25-z)+\bar\ell\,zO(z)
+\bar o^\sharp z(25-z)O'(z)\right],
\]
where
\[
\bar\alpha^\sharp
=\bar\ell\,\frac{\rho}{\rho-25}
-\bar w\,\rho X'(\rho)
-\bar o^\sharp\,\frac{\rho O'(\rho)}{O(\rho)}.
\]
The cofactor \((\rho-25)O(\rho)\) is a unit. For each centred arithmetic valuation, its centre on the finite intermediate order lifts to the normalization, and then to a point of the normalized special curve. This gives the **joint residue tuple** used in the formula. Higher valuation orders are established by the local jet arguments. I independently compared the displayed polynomial with the recovered scaled quartic times \(z-\rho\) on **all 199 nonexceptional branch records**. The four records at \(b=-2\) belong to the two already-closed exceptions. I also recovered all **84** `other_122` residue configurations with Hensel precision debited. [Push-1 theorem](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push_20261128/p4_pq_all_theorem.py:4) · [Paper 4 arithmetic normalization](C:/Users/OFFICE3/.gemini/antigravity/scratch/paper4_exact_genus_6631_20261126/github_zenodo_release/paper/main.tex:122) · [Lying-over](https://stacks.math.columbia.edu/tag/00GQ)

**PQ-1 and PQ-3 unequal depths.** An isolated shallow root of the triple has jet order \(-3\) times its depth. An isolated deepest root has normalized initial \(Vh=1/12\). In PQ-1 the bounded root can occupy neither extreme. When the exterior-matched root is deepest and the other two depths are strictly ordered, scaling at the intermediate root gives a nonzero L3 correction after subtracting \(1/(12V)\). The exterior simple pole has bounded correction, excluding the match. The two-equal-depth boundaries are decided by the nonzero \(-80\) initial, the isolated-deepest test, or the corrected \(-1/150\) calculation above. For PQ-3, a bounded middle root between two distinct depths leaves the shallow and deep jets with incompatible orders. At the boundary with two deeper roots, forcing the bounded initial to vanish leaves coefficient \(640x^2\) at its companion. For equal-depth triple collapse, recentering at the minimum separation gives the regular-triple C2 test. A nested tighter pair gives opposite deepest initials. These arguments use comparisons in the value group and apply to nondiscrete rank-one valuations.

**PQ-11.** I normalized \(v(\pi)=1\). Here \(x\) is the shallower depth at \(\bar\rho\), and \(F_d=F'_{\rm fer}\). The last columns are actual special-branch orbit counts, independently recovered from \(w,\mathrm{Dc},g_{R,0},F_d\).

| Profile | \(v(w)\) | \(v(V)\) | \(x\) | \(v(\mathrm{Dc})\) | \(v(g_{R,0})\) | \(v(F_d)\) | P orbits | Q orbits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1a | 1 | 2 | 1 | 2 | 1 | 0 | 3 | 3 |
| 1b | \(1/3\) | \(4/3\) | \(2/3\) | \(4/3\) | \(1/3\) | 0 | 2 | 3 |
| 2a | 1 | 2 | 1 | 2 | 1 | 1 | 6 | 6 |
| 2b-i | 1 | 2 | \(1/2\) | 1 | 1 | \(1/2\) | 2 | 4 |
| 2b-ii | 3 | 4 | 1 | 2 | 1 | 1 | 2 | 2 |

For arithmetic exhaustiveness, the root paired with the regular jet must have bounded correction. At a separated unequal double pole, its partner depth must be three times its own. A smaller ratio gives a divergent jet, and a larger ratio gives the excluded closed-point constant. If both matched deep jets have initial \(1/(12V)\), subtracting that common term and comparing the rescaled L3 corrections forces the two shallow depths to agree. This gives profile 2b-ii. Substitution into the **32 actual generator expressions** gave a minimum valuation lower bound of zero in each row. This includes the mixed denominators \((V\vartheta_{\bar\rho})^2/\mathrm{Dc}\), \(w^4/\mathrm{Dc}\), and \(\pi g_{R,0}/\mathrm{Dc}\). [PQ-11 production expressions](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_pq_cert.py:343)

**PQ-b0 and PQ-inf.** At \(b=0\), independent exact Gaussian-rational arithmetic gave the four norms \(640/81,16,16/625,640/81\) for every choice of native quadratic and conjugate. They exclude self-pairing of the two simple opposite poles. In the type with a double native conjugate, unequal depths give incompatible leading jets and a tight pair gives opposite initials. In the type with a double opposite pole, the within-pole pairing directly equates the other two orders. For cross-pairing, rescaled L3 excludes the unequal-depth match and resultant \(120\) makes the companion jet nonzero at the required order. Thus \(v(o)=v(V)\ge e\), and \(b=o+V\) gives \(v(b)\ge v(V)\).

At infinity the two distinct-regular-root types, including the degree-two orbit, force the two divergent simple-pole jets to match. A regular double forces cross-pairing by L2. In the native-double types the bounded regular partner and L4 determine the remaining pole order. For \(25^2\), one pole jet must be bounded, and the \(\gamma=-1\) resultant keeps its companion initial nonzero. In all six types \(v(1/b)=v(V/b)\ge e\), proving all three quotients. Five types occur on \(P\), and all six occur on \(Q\). [Cubic classifications and generators](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_pq_cert.py:134)

**P2reg2-Pinch.** With constant cofactor \(B_0\) and amplitude residue \(-1/2\), direct differentiation at \(x_0(1\pm t)\) gave
\[
x_0^2(h_++h_-)=-\frac1{24B_0(1-t^2)}.
\]
For the general cofactor, each scaled summand has at most a third-order pole in \(t\). Exchanging the roots sends \(t\) to \(-t\), so the symmetric sum has at most a second-order pole. After multiplying by \(t^2\), reduction modulo \(x_0\) gives the constant-cofactor calculation. This proves the required remainder \(x_0R(t)\) with integral coefficients uniformly in the relative depths.

I independently recovered the regular-pair coefficient \((2R_0b_0-R_1)/(4R_0^2)\). In certificate order its five numerator residues were
\[
566804z^2+454580z+494810,\quad371547z+116220,\quad105637,\quad71031,\quad707691.
\]
All are nonzero. The regular sum therefore has exact order \(-2d=-2C+2E/3\). The pole-side remainder has order at least \(E-2C>-2d\), so equality of the paired sums forces \(-2E=-2d\). Consequently **\(d=E,\ C=4E/3,\ v(F'_{\rm fer})=7E/3>2E\)**. At the three \(\gamma=-1\) centres, the translated regular roots have depth at least \(\min(d,E)\ge2E/3\). This gives \(v(g_{{\rm reg},0})\ge4E/3\), while \(v(g_{{\rm reg},1})=v(g_{p,1})=E\). [Pinch proof and closed-point calculation](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/p4_push2_symbolic_certs.py:203)

**Other pole pairings.** For PQ12R2 and P1PQ12R1, a deep root paired with the simple pole can share its \(1/(12V)\) initial. The rescaled L3 correction excludes that ordering. The reverse ordering has normalized initial zero, and a tight pair has excessive pole order. In the separated case resultant \(120\) fixes the companion order. For PQ11P2, independent partial-fraction differentiation with \(+1/(25-z)\) gave \(\psi(r_0)=0\) in all six cases and recovered the six nonzero linear coefficients of \(\varepsilon\): \(786495,935737,438718,5351,570000,600009\). For PQ22R1 the two independently recovered constant differences were \(405563\rho+216686\) and \(267344\rho+197971\). They exclude \(b>3a\) in the unequal-depth cross-pairing, giving \(a\ge v(V)/4\). In the tight-tight case \(v(\mathrm{Dc})=4C\) can grow without bound. The implemented generators require only its lower bound and the paired-root identity for \(\Pr\). [Closed-point certificates](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/certs/push2_symbolic_certs.json)

## Computational replay and disjointness

`python -B verify_p4_push2.py` **exited 0**. The five F22 fixtures comprise **one honest positive control and four rejection controls**. The T5 and Push-1 verifiers also exited 0. The exact master hashes were:

| Master | SHA-256 |
|---|---|
| T5, 300,503 | `3b0e922656808556614f5ff39a9bbe453b3199c2538d900eec04b5a9436764a9` |
| Push-1, 302,117 | `0a3a8f0bd2c62e1860a5e459a18a673ee92c2d8242f94999715c91ded4e4871b` |
| Push-2, 302,863 | `a970453c4da777b983e8d8c6aa35a7032aaa7b2cb586780e8c7ef4ffcb24c79f` |

One **MINOR provenance discrepancy** is worth recording. The historical Push-1 audit names an older master hash beginning `48cf4a3e`. The current Push-1 verifier passed, its six subcertificate hashes matched, and Push-2 pins the current `0a3a8f0b…` master exactly. [Historical Push-1 audit](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push_20261128/AUDIT_CODEX_P4_PUSH.md:5)

I reran all three producers with single-threaded FLINT and in-memory output. Their payloads matched the stored certificates after excluding elapsed-time fields. All **20/20 PQ Weierstrass comparisons**, **28/28 other-centre dual ranks**, **86/86 Nakayama layers**, and **1,950 PQ plus 803 other generator-order entries** reproduced. I also wrote an independent rank calculation in memory using successive closure under individual generators and incremental prime-field elimination. Selected dimensions are below. The middle column of dimensions uses the indicated prior algebra. [PQ records](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/certs/push2_pq_dvr_cert.json) · [Other-centre records](C:/Users/OFFICE3/.gemini/antigravity/scratch/p4_genus_push2_20261128/certs/push2_other122_cert.json)

| Sample | Plane | Prior algebra | Expanded |
|---|---:|---:|---:|
| \(P,\ d=66\) | 132 | 208 Push-1 | 264 |
| \(P,\ d=180\) | 360 | 642 Push-1 | 714 |
| \(P,\ d=36\) | 72 | 120 Push-1 | 144 |
| \(P,\ d=63\) | 126 | 222 Push-1 | 252 |
| \(P,\ d=404\) | 808 | 1,598 Push-1 | 1,606 |
| \(P,\ d=326\) | 652 | 1,298 Push-1 | 1,302 |
| PQ12R2, quadratic place | 60 | 102 base | 120 |
| P2reg2_close, cubic place | 18 | 24 base, 33 at Push-1 | 36 |
| PQ22R1, first centre | 61 | 106 base | 117 |
| Mix25R3, each centre | 55 | 105 base | 110 |

The disjointness calculation reconciles at the level of the actual centres:

- **\(PQ=0\).** Each place has 29 distinct indices matching Push-1 in kind, residue, multiplicity, geometric degree, plane delta and baseline gain. Each goes **1,596 → 2,116 → 2,410**, giving \(294+294=588\) new units.
- **`other_122`.** The 28 keys are distinct and occupy 27 base places. The shared base place has distinct finite and infinite centres. Twenty keys have no earlier incremental credit. The eight `P2reg2` keys represent twelve geometric points, with weighted local gains **32 → 60 → 72**. Push-1 earned \(60-32=28\), and Push-2 earns **\(72-60=12\)**.
- **Remaining units.** The eight open closed centres contribute **20** at \(d=404\), **12** at \(d=180\), **4** at \(d=326\), and **10** at PQ22R1.

**Project diary — `p4_genus_push2_20261128`.** The audit prompt, progress messages and this response are the read-only project record. The two failed proof routes were the stand-alone orbit signature and the unrestricted additive tight-pair estimate. The independent orbit comparison, corrected Laurent estimates, closed-point calculations and rank replays resolved both. The resulting accounting is **\(300,503+1,614+588+158=302,863\)**, with **46 open**.