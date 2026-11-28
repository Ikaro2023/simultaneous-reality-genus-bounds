# Wave 3C cross-model audit of Track T5 — Paper 4

28 November 2026 · Author of T5: Anthropic Claude Opus 5.5 · Referee: OpenAI Codex · \(p=1{,}000{,}003\)

**Verdict: PASS_WITH_CAVEATS. I certify an upper bound of \(9{,}037\) for the characteristic-zero genus, under the frozen Paper 4 hypotheses (G1)–(G3) and the certified P4-06 baseline.** The five local arithmetic lemmas support all **3,872** additional units. The resulting enclosure is **\(6{,}631\le g(C)\le9{,}037\)**. Exact genus remains open.

| Stratum | Open in P4-06 | Accepted new units | Still open | Basis for accepting the ranks |
|---|---:|---:|---:|---|
| \(L_+,L_-\), \(b=\infty\) | 4 | 4 | 0 | Fresh FLINT calculation at both nodes, independently checked by their tangent cones |
| Other 122 places | 1,418 | 676 | 742 | Fresh branch-image ranks at all 11 rewarded closed centres, plus representative eager/lazy Weierstrass replays |
| \(PQ=0\) | 4,856 | 3,192 | 1,664 | All 58 records matched independently enumerated centres and a separate branch-image receipt; fresh ranks at all 20 positive-gain centres with \(\delta\le66\) |
| **Total** | **6,278** | **3,872** | **2,406** | **300,503 of 302,909 units certified** |

**Extent of live reproduction.** The ranks regenerated during this audit alone support \(4+676+512=1{,}192\) additional units, hence an upper bound of **11,717** from P4-06 using fresh ranks alone. The other **2,680** units have two computational records from different algorithms, the T5 Weierstrass sweep and a separately stored DVR branch-image computation. I audited both methods, matched the individual records, and freshly checked the large centres' identity, plane delta, branch orders and residues. Those 2,680 units are included in the **9,037** verdict. Neither one-hour \(\delta=404\) rank sweep was repeated. A hash of a stored rank is only provenance; the independent arithmetic and numerical evidence is described below.

**Severity and verdicts.** BLOCKING means that a claimed inference cannot be used on its own. MODERATE identifies a substantive proof, diagnostic or reproduction issue. MINOR covers local wording, provenance granularity or a successful check with no numerical objection. PASS accepts the stated claim. PASS_WITH_CAVEATS identifies the repairs or evidence needed for acceptance. FAIL rejects the specified assertion. There is one blocking failure for use of a *stand-alone branch test as a general certifier*. It does not invalidate any of these 3,872 units.

## 1. Master, baseline and transfer

**F01 · MINOR · PASS.** Direct SHA-256 of the master bytes was `3b0e922656808556614f5ff39a9bbe453b3199c2538d900eec04b5a9436764a9`, equal to the independently supplied pin. The full `python -B verify_t5_master.py` exited 0 with `ALL CHECKS PASSED`. The 39 checks in stage 1 comprise 22 pinned code/data entries, 8 pinned subcertificates, 8 producer hashes and 1 shared-routine hash. Stage 2 passed five aggregate comparisons. Stage 3 passed 16 symbolic comparisons or predicates, including both C4 Gröbner checks inside the C4 routine. Fresh hashes of both original P4-06 inputs agree with the T5 copies, `26d50ad3f692a4c35ea48c392c36d4140441d9739d0d36a363a8f49e9c3acfd1` for the certificate and `357b45d6f6b91e4cd1761109e38aa84680b85c418a4567ea481eed1886824ed1` for the sweep. All seven release-input hashes in the baseline match the actual coefficient, place and conductor files.

**F02 · MINOR · PASS.** P4-06 already credited 296,631 units. Its PQ credit is zero. Its 1,422 other open units include exactly four uncredited \(L_\pm\) units. The T2 locations occupy 11 distinct base polynomials, disjoint from each other and from \(L_\pm,P,Q\). Each credited T2 record selects a unique finite centre of the specified multiplicity in its freshly factored fibre. Comparing to the open list matches its previous rank and entire residual capacity individually. The old bases are present among the new generators. Thus rank *differences* count disjoint additional dimensions. The three T2 contributions are \(12(32-18)=168,\ 8(110-75)=280,\ 12(67-48)=228\). All remaining P4-06 configurations are untouched. The residual 742 split as 136 at \(R^1\mathrm{reg}^4\), 282 in configurations containing a PQ pole, and 324 in the other listed pole configurations. The final identities are \(296631+3872=300503,\ 302909-300503=2406,\ 6631+2406=9037\).

**F03 · MODERATE · PASS_WITH_CAVEATS.** The verifier compares parsed and normalized JSON objects when it rebuilds the master. This structural equality permits a different serialization of the same data. The independent master hash does bind these exact bytes. The verifier partly reads “unit” Boolean fields from the PQ subcertificate, checks only some of its symbolic data afresh, and reads the stored centre ranks. Its assertions about uniqueness mostly use decoded dictionary keys, and `t5_build_master.py` groups T1/T2 by \((h,\mathrm{kind},\mu,\delta)\), omitting \(\psi\). For PQ the verifier does not compare the keys to an independently factored fibre or verify branch schemas or per-row precision. The checks below close these gaps on the submitted instance. The independent JSON reader rejects duplicate property names.

**F04 · MINOR · PASS.** (G1) supplies the common rational function field, bidegree and geometrically integral reduction. (G2) supplies the special-cover ramification, census and special genus. (G3) supplies an actual generic \(2+2\) matching on the four roots of \(F_*\), with \(R\) the fifth, singleton stationary root. Paired jets are equal as elements of the generic splitting field. One may therefore test their equality after extending **any** centred rank-one valuation. A common nonzero scaling of all jets preserves equality. Proposition 2.1 of the frozen release gives \(A_0\subseteq B_Q\subseteq N_Q\) and \(g(C)=6631+\sum_Q\dim(N_Q/B_Q)\). An integral arithmetic function with generically nonzero special denominator has its prescribed reduction. Additional independent classes in the special order thus lower the upper genus bound. The baseline and its global hypotheses are premises of this audit.

For T2 the base \(t\) is already arithmetically integral at all 11 finite, nonexceptional locations. A valuation above the plane point has a centre on the finite arithmetic normalization. Every such closed special centre has a preimage on its special normalization by lying over. Its residue of \(t\) is therefore represented on a special branch, up to the relevant field embedding. This also covers valuations with transcendental residue extension. Integrality alone does **not** give a unique residue at a plane point. What is needed is that *every possible residue* gives the required reduction. The fresh all-branch check below supplies this premise. Comparisons of depths are then made in the original arbitrary valuation. [Frozen release, Proposition 2.1 and G1–G3](C:/Users/OFFICE3/.gemini/antigravity/scratch/paper4_exact_genus_6631_20261126/github_zenodo_release/paper/main.tex:110) · [Finite integral extensions](https://stacks.math.columbia.edu/tag/00GH) · [Normalization of curves and preservation of the delta quotient under completion](https://stacks.math.columbia.edu/tag/0C44)

## 2. The two \(L_\pm\) nodes

**F05 · MINOR · PASS — arithmetic at every valuation.** Work over the henselian splitting extension at an exact root \(r\) of \(L_\pm\). Put \(u=R-r,\ e=v(u)>0,\ r'=-25/r\). Separability gives \(v(L_\pm)=e\). Suppose \(v(t/b)<-2e\). At this chart \(v(b)<0\), so \(\beta=b/t,\ \epsilon=1/t\) satisfy \(v(\epsilon)>v(\beta)>2e\). Dividing the quartic by \(t\) gives \(G_1+\beta G_b+\epsilon G_0\). Direct expansion of the phase gives
\[
 G_1=12(R-25)(z-25)(Rz+25)q,\qquad
 q=(R^2-25)(z^2-25)-64Rz .
\]
At \(r\) this quartic is \(C(z-25)(z-r)(z-r')^2\), where \(C=12r(r-25)(r^2-25)\) is a unit. All three distinct residues are finite. The reduced scaled phase equals \(K(z-r)^2(z-r')^2/(zP(z)Q(z))\) after cancellation, where \(K=-12r(r^2-25)/(P(r)Q(r))\). This verifies the regular double-root cofactors \(B_q,B'\), and gives an invertible regular part at 25. At 25 the scaled residue is \(-\epsilon\), hence the scaled jet has order \(-v(\epsilon)\). At the other two collisions (L2) gives leading jets proportional to the inverse cubes of \(x=z_q-R\) and \(x'=z_a-z_b\). The two \(r'\)-jets have opposite nonzero initials, so G3 forces a cross-pairing. Consequently \(3v(x')=v(\epsilon)\) and \(v(x')=v(x)\).

The exact diagonal identity \(G_1(R,R)=12(R-25)^2(R^2+25)L_+L_-\) has order \(e\). The other two evaluation terms have order \(>2e\). Factoring the scaled quartic at \(R\), its leading coefficient and its other three distances are units. Thus \(v(x)=e\), \(v(\epsilon)=3e\) and \(0<v(B_*)<e\) for \(B_*=\beta/u^2\).

At \(\beta=\epsilon=0\), let \(z_1,z_2\) be the two simple roots of \(q\) near \(r,r'\). Then \(z_1z_2=-25\), and \(x'_0=z_2+25/R=25(z_1-R)/(Rz_1)\). The identity \(\frac{d}{dR}q(R,R)=2q_z(R,R)\) and \(q_z(r,r)\) a unit give \(x_0=z_1-R=-2u+O(u^2)\). In particular \(x'_0=cu+O(u^2)\), \(c=-50/r^2\) a unit. Factor the two remote simple roots off the monic quartic by Hensel lifting. The discriminant of the remaining monic quadratic is \(x'^2\). Its value at \(\beta=\epsilon=0\) is \(x_0'^2\); its \(\beta\)-derivative at the origin is
\[
 a_2=-4G_b(r,r')/[C(r'-25)(r'-r)] .
\]
This follows by differentiating the quadratic's constant term in coordinates centred at \(r'\). Division by the simple-root cofactor is by a unit. All power-series coefficients are integral, and the remaining perturbation has order bounded below by that of \((u\beta,\beta^2,\epsilon)\). After division by \(u^2\) this error has value at least \(e\). The simple root shift is \(O(\beta,\epsilon)\). Both split roots lie at \(r'+O(u)\) by their sum and their separation. The actual L2 cofactors differ from their exact constants by \(O(u)\). Here \(O(u)\) means value at least \(e\), allowing arbitrary relative sizes of \(v(p)\) and \(e\).

In fact \(P(r')=25Q(r)/r^2,\ Q(r')=25P(r)/r^2\). The cofactor formula gives **\(B'/B_q=-(r^2/25)^3\) exactly**. Squaring proves the identity asked for in \(\mathbb Q(\sqrt{41})\). In the comparison of the two matched L2 jets the constant sign must be positive after taking residues. For this sign the first varying term is \(-3a_2B_*/(2c^2)\); the error has value at least \(\min(2v(B_*),e)>v(B_*)\). Its coefficient is a unit. Contradiction. For the opposite sign, reduction would require \(1=-1\). The author's “\(-2=O(u)\)” discards an \(O(B_*)\) term in that sign case; reduction alone gives the contradiction. Thus \(v(t/b)\ge-2e\). To cover \(\tau_\sigma\) in every regime, multiply every quartic coefficient by \(L_\pm^2/b\). These are integral because the coefficients are affine in \(b,t\). Homogeneity of the monic Ferrari cubic proves \(L_\pm^2\tau_\sigma/b\) integral as well.

**F06 · MINOR · PASS — unit and local gain checks.** The control reconstructed all 21 listed unit values at each sign, compared the exact rational norms, and reduced both numerator and denominator. The Legendre symbol of 41 is \(-1\). Grouping equal outputs gives the complete table of norm residues.

| Quantity | \(L_+\) | \(L_-\) |
|---|---:|---:|
| \(25-r,25-r',r-25,r'-25\) | 800 | 400 |
| \(B_q,B'\) | 183614 | 183614 |
| \(G_b(r,r')\) | 437157 | 359290 |
| \(L_\pm'(r),r-r'\) | 999839 | 999839 |
| \(L_{\rm other}(r)\) | 993603 | 993603 |
| \(P(r),P(r'),Q(r),Q(r')\) | 3200 | 3200 |
| \(a_2\) | 178212 | 178212 |
| \(q_z(r,r)\) | 262400 | 262400 |
| \(C\) | 986179 | 993091 |
| \(\psi(25)\) | 999235 | 999955 |
| \(r,r'\) | 999978 | 999978 |
| \(r^2+25\) | 4100 | 4100 |

Both engine rows reproduced the orders \((-2,-2)\) for \(t/b\) and \((0,0)\) for each scaled generator. Independently, the original arrays give two distinct tangent slopes \(X\) at each node. In their degree-two tangent algebra, the residues of \(u^2(t,\tau_\sigma)/b\) are \(((325320r+89171)X,(778420r+235186)X)\) at \(L_+\), and \(((674683r+89171)X,(221583r+235186)X)\) at \(L_-\), using the FLINT residue-field generator \(r\). Each first coordinate already separates the two tangent branches, giving one dimension per point. The local factor \(L_\pm^2/u^2\) is a unit of the completed base, so the computed gain is the arithmetic generator's gain. Two geometric points per sign give **4**.

## 3. Regular clusters and identity (M)

**F07 · MINOR · PASS.** Let \(x_j=y_i-y_j\), \(n=m-1\), \(e_k=e_k(x)\), with \(e_0=1\) and \(e_k=0\) outside \(0\le k\le n\). Write the scaled phase derivative at \(y_i+w\) as \(w\prod_j(w+x_j)B(w)\). On a regular cluster the omitted roots and all denominator factors are units there, so \(B\) is a unit with integral Taylor coefficients. \(A'/A,A''/A\) are integral there as well. Put \(D_2,D_3,D_4\) equal to the first three derivatives in \(w\) of this phase derivative at zero. Direct expansion of
\[
 24D_2^3 h^\sharp=-12(A''/A)D_2^2+12(A'/A)D_3D_2+3D_4D_2-5D_3^2
\]
gives \(D_2=B(0)e_n\), leading homogeneous part \(B(0)^2 q_m\) with \(q_m=18e_{m-3}e_{m-1}-20e_{m-2}^2\), and an integral remainder \(\Theta\). A separate SymPy implementation used coefficient extraction in \(w\), with independent amplitude symbols. For \(m=2,3,4\) it found \(\deg q_m=0,2,4\), minimum total degrees of \(\Theta\) exactly \(1,3,5\), and maximum exponent per \(x_j\) exactly 2 in each remainder. In particular \(q_2=-20,\ q_3=-2(10X^2+11XY+10Y^2)\). If the positive orders are \(d_1\le\cdots\le d_n\), any remainder monomial costs at least \(2\sum_{j<n}d_j+d_n\), since each cheaper variable can occur at most twice. The lowest candidate weight of \(q_m\) is \(2\sum_{j<n}d_j\). This strict error gap justifies the leading comparisons even for unequal depths. For \(m=4\), the resulting order is \(-(d_1+d_2+3d_3)\) **when the initial form survives**. If \(d_2<d_3\), its unique lowest monomial has coefficient \(-20\).

**F08 · MINOR · PASS — C3.** Write \(a=\xi_1-R,\ b'=\xi_2-R\). The two \(\eta\)'s outside this regular triple form a regular double collision with opposite leading jets by L2. G3 thus pairs them across to the two \(\xi\)'s. Those jets must have opposite initials and equal orders. If \(v(a)=A<v(b')=D\), the differences at \(\xi_1\) have the same initial term of order \(A\) and \(q_3(X,X)=-62X^2\). At \(\xi_2\) the smaller-order difference occurs alone in the leading square with coefficient \(-20\). The orders \(-4A\) and \(-A-3D\) differ. Interchanging roots covers the reverse inequality.

Now put \(v(a)=v(b')=d\). In the separated case \(v(a-b')=d\), set \(\sigma=\overline{a/b'}\ne0,1\) and \(q(X,Y)=10X^2+11XY+10Y^2\). The two leading numerators \(q(\sigma,\sigma-1)\) and \(q(1,1-\sigma)\) cannot both vanish, since their resultant in \(\sigma\) is 317520. A single vanishing is incompatible with equality of orders. The opposite-leading-coefficient relation yields \((\sigma-1)(10\sigma^4-21\sigma^3+10\sigma^2-21\sigma+10)=0\). At \(-1\) the quartic equals 72. Thus \(v(a+b')=d\), both jet orders are \(-4d\), and \(3v(\eta_1-\eta_2)=4d\). In the tight case \(C=v(a-b')>d\) the two near roots have the same first residue and 2 is a unit, so \(v(a+b')=d\). At each \(\xi\) the unique leading square in \(q_3\) has order \(2d\), giving order \(-d-3C\). Therefore \(H=v(\eta_1-\eta_2)=C+d/3\) in both cases, with \(C=d\) in the separated case.

In \(F_*(R+w)=\sum g_i w^i\) the two outer shifted roots are units. Vieta and \(v(a+b')=d\) give \((v(g_0),v(g_1),v(g_2))=(2d,d,0)\) since \(\zeta\) is a unit. Thus \(g_1^2/(g_0g_2)\) has value 0 and \(w_0=g_0/g_1\) has value \(d\). In the actual shifted matching, \(\vartheta_R\) is the sum of \((x+y)^2/(xy)\) over the two matched pairs; each has value at least \(-d\). Hence \(w_0\vartheta_R\) is integral. In the cross-pair product for \(F'_{\rm fer}\) two differences are units, one has order \(C\), and one has order \(H\). Consequently \(v(Y)=C+H-2d\ge d/3\) and \(v(Z)=3v(Y)-d\ge0\). This accounts for all five generators in every valuation.

**F09 · MODERATE · PASS_WITH_CAVEATS — C4 proof completed.** The report's two specializations of \(q_4\) and two Gröbner bases are correct. The two displayed identities by themselves do not supply the nested-triple argument. Here is an exhaustive treatment. Relabel the cluster \(R,y_1,y_2,y_3\) so that \(y_1\) pairs with the outside simple regular root. L1 gives \(h^\sharp(y_1)\) integral and G3 gives \(h^\sharp(y_2)=h^\sharp(y_3)\). Let \(D\) be the minimum pairwise depth among the four; separate their residues at this scale. Children are exactly the groups with mutual distances of order \(>D\). The possible unordered partitions are \(2+2,\ 3+1,\ 2+1+1,\ 1+1+1+1\). This enumerates the configurations behind (b-1) through (b-4), including a further split of any triple. The paper labels only (b-2) and (b-4) explicitly.

* **Two pairs.** A size-two child containing \(y_1\) gives differences of orders \(D,D,D'\) with \(D'>D\). The leading form survives, so \(v(h^\sharp(y_1))=-2D-3D'<0\). This excludes \(2+2\) and also any such child in the other partitions.
* **One triple.** If \(y_1\) is the singleton, \(q_4(X,X,X)=-126X^4\) excludes it. If \(R\) is the singleton, all three \(a_i=y_i-R\) have the same nonzero initial. Their symmetric sums start with \(3a\) and \(3a^2\), giving the conclusion whatever happens inside the triple. Otherwise, up to swapping \(y_2,y_3\), the triple is \(R,y_1,y_2\). At an inner root the leading numerator is the square of its exterior difference times \(q_3\) of the two inner differences. If the inner triple has unequal depths, the pair member sees a unique leading square and the isolated member sees \(q_3(X,X)\ne0\). In either position of \(y_1\) its jet has a pole. If the inner triple has a common depth \(D'>D\), integrality at \(y_1\) forces its \(q_3\) initial to vanish. Normalizing the three residues to \(0,1,\sigma\), the same resultant 317520 excludes vanishing at \(y_2\). Its order is then \(-D-4D'\), strictly below \(-5D\) at the exterior \(y_3\). This contradicts their equality.
* **One pair and two singletons (including b-2).** A deep pair involving \(y_1\) was excluded above. A pair \(R,y_2\) or \(R,y_3\) would give its nonmarked member order \(-2D-3D'<-5D\), whereas its outside mate has order at least \(-5D\). The possible pair is \(y_2,y_3\). Set \(s=\overline{(y_1-R)/(y_1-y_2)}\). Using \(q_4(A,B,B)=B^2(-62A^2-44AB-20B^2)\), integrality of \(h^\sharp(y_1)\) forces \(31s^2+22s+10=0\). At scale \(y_1-y_2\) the three \(a_i\) have residues \(s,s-1,s-1\). The initials of \(e_1(a),e_2(a)\) are proportional to \(3s-2,(s-1)(3s-1)\). Resultants with the three linear factors are exactly **346, 63, 187**, respectively, all units. All three \(a_i\) have order \(D\).
* **Four distinct residues (b-4).** Normalize \(R=0,\ y_1=1,\ y_2=x,\ y_3=y\) in the initial configuration. Put \(E_i=\prod_{j\ne i}(y_i-y_j)\), \(Q_i=q_4((y_i-y_j)_{j\ne i})\), with the marked root included. Necessarily \(Q_1=0\), and \(Q_2 E_3^3-Q_3 E_2^3=0\); the same equation covers simultaneous cancellation at \(y_2,y_3\). Saturate by introducing \(Txy(1-x)(1-y)(x-y)-1\). Adding either \(1+x+y\) or \(x+y+xy\) gives Gröbner basis **\(\{1\}\)** over \(\mathbb F_p\), independently recomputed in these coordinates. It excludes either zero in every residue field extension. This argument asserts necessary conditions only and requires no lifting of a modular solution.

In all surviving trees \(v(a_i)=D,\ v(e_1(a))=D,\ v(e_2(a))=2D\). The fourth shifted quartic root is a unit. Vieta yields \((v(g_0),v(g_1),v(g_2))=(3D,2D,D)\). Thus \(g_1^2/(g_0g_2),g_0/g_1\) have orders \(0,D\). One shifted matched pair contains a unit and an order-\(D\) root, the other two order-\(D\) roots. The theta sum has value at least \(-D\); its product with \(g_0/g_1\) is integral. The branch-tree clarification preserves all **280** units.

**F10 · MINOR · PASS — C2.** The quartic roots are exactly \(\xi,\eta_1,\eta_2,\eta_3\). Of the three perfect matchings each pairs \(\xi\) with some \(\eta_i\). Including \(R\) as a candidate would apply G3 to the wrong polynomial. Write \(d=v(\xi-R)\). The unit leading term \(q_2=-20\) gives \(v(h^\sharp(\xi))=-3d\). The complement must satisfy \(h^\sharp(\eta_j)=h^\sharp(\eta_k)\).

* **U1.** If \(j,k\) form the deep pair of depth \(D_2>D_1\), the exterior difference \(x_1\) has the same initial at both, and the deep difference \(x_2\) changes sign. Their leading jets are \(\mp5/(6 Bx_1 x_2^3)\), with the same residue of the regular cofactor. Their difference has order \(-D_1-3D_2\). Two is a unit.
* **U2.** If \(i\) and one complementary root form the deep pair, the other complementary root sees \(q_3(X,X)=-62X^2\) and has order \(-4D_1\). Its mate sees order \(-D_1-3D_2\). Equality is impossible.
* **E.** At equal depth \(D>0\), normalize \(i,j,k\) to \(0,1,\sigma\), with \(\sigma\ne0,1\). The resultant 317520 excludes simultaneous zeros of \(q(1,1-\sigma),q(\sigma,\sigma-1)\); one zero alone gives unequal orders. Leading equality forces
\[
 (\sigma+1)(10\sigma^4-41\sigma^3+72\sigma^2-41\sigma+10)=0 .
\]
The quartic has value 10 at 0 and at 1. At \(-1\), \(q(1,-1)=9\). The resultant of \(q(1,s)\) and the quartic is **119246400**, nonzero modulo \(p\). Thus the matched \(\eta_i\) has order \(-4D\), so **\(3d=4D\)**.

Let \(J=F'_{\rm fer}(\tau_\sigma)\), \(U=3\tau_\sigma-f_2\). The product formula for \(J\) contains two unit \(\xi-\eta\) differences and two depth-\(D\) differences. The within-pair product \(\mathrm{Pr}\) has one squared unit and one squared depth-\(D\) difference. Since \(\zeta\) is a unit, \(v(J)=v(\mathrm{Pr})=2D\) exactly. Each summand of \(U\) has order \(D\). Cancellations there only improve a lower bound. In \(g_0\) precisely one factor has order \(d\). In \(g_1/g_0\) precisely one reciprocal has order \(-d\). Therefore \(v(g_0)=d,\ v(g_1)=0\). These product and unique-minimum arguments resolve the denominator question directly.

| Generator | Order at every valuation | Representative special orders on the two branch orbits |
|---|---:|---|
| \(w=g_0/g_1\) | \(4D/3\) | 2, 4 |
| \(Y=J/(\zeta g_0)\) | \(2D/3\) | 1, 2 |
| \(Z=Y^3g_1/g_0\) | \(2D/3\) | 1, 2 |
| \(A_1=J^2g_1/(\zeta^2 g_0^3)\) | \(4D-3d=0\) | 0, 0 |
| \(A_2=U\zeta g_0/J\) | \(\ge D/3\) | 2, 1 |
| \(A_3=U^2/g_0\) | \(\ge2D/3\) | 4, 2 |
| \(A_4=U^3/g_0^2\) | \(\ge D/3\) | 5, 1 |
| \(A_5=\mathrm{Pr}/g_0\) | \(2D/3\) | 1, 2 |
| \(A_6=\mathrm{Pr}/J\) | \(0\) | 0, 0 |

The implementation of \(\mathrm{Pr}=\zeta^2\operatorname{Disc}(F_*)/J^2\) agrees with its product definition. We also executed the separate exact D4 identity script. The archived first C2 pass using only \(w,Y,Z\) stops at 61 from a base of 48. The nine-generator result reaches 67. Treating that first pass as full closure would lose 72 units across its twelve geometric points.

**F11 · MINOR · PASS — special ranks and admission at all 11 T2 centres.** `t5_T2_apply.py:32` iterates over the values returned by `branch_values`, computes the *entire quintic* configuration separately in each residue field, then requires every configuration to equal its rule before computing a gain. `t5_T2_apply_C2.py` registers the C2 configuration and nine-generator construction and delegates to that same routine. The integral generator and the transfer argument in F04 justify the use of these residues. The implementation has no explicit positive branch-count or degree-exhaustion assertion at this point. The additional checks here supply both.

The representative Weierstrass computations reproduced both ranks with both FIFO implementations at \(h=[22500,1]\) for C3, \([858355,1]\) for C4 and \([618079,1]\) for C2. A second reconstruction expanded the *original* local equation at every rewarded centre, checked the quartic factors directly on every branch, and computed three subalgebra dimensions in the product of truncated branch rings. This second route uses no `Centre`, `div`, principal-part basis, or submitted rank cap. At a candidate \(y(s)\), we checked \(E(u(s),y(s))=0\bmod s^n\), measured \(H=\operatorname{ord}_s(E_y)\) with \(n>2H+1\), then used the certified root accuracy \(n-H\) and subtracted the denominator order before retaining a quotient. Each cut was \(H-e_i+1\) for ramification index \(e_i\). The plane-image codimension equals the full input geometric delta. Degree exhaustion \(\sum_i e_i f_i=\mu\) and distinct Puiseux paths verify the branch coverage. All three image dimensions below are divided by the degree of the closed point.

| Rule | Closed orbits by residue degree over \(\mathbb F_p\) | Plane, base, final image dimensions | Ambient | Precision for image computation | New units |
|---|---|---|---:|---:|---:|
| C3 | 1, 1, 3, 7 | 32, 50, 64 | 64 | 192 | 168 |
| C4 | 1, 2, 5 | 110, 185, 220 | 220 | 96 | 280 |
| C2 | 1, 1, 3, 7 | 67, 115, 134 | 134 | 192 | 228 |

For C3 the two branch orbits have \((e_i,f_i,H)=(3,1,34)\). For C2 they have \((2,1,27),(4,2,57)\). For C4 all \(e_i=1,H=20\); the relative residue degrees are \(1,4,6\) over the degree-1 and degree-5 locations, and \(1,2,2,3,3\) over the degree-2 location. The fresh generator order checks at the representatives match the stored data up to permutation. [All-centre branch-image control](scripts_t5/t2_branch_images.py) · [Independent symbolic identities and representative engine replays](scripts_t5/cluster_check.py)

## 4. PQ-base and the complete 58-record audit

**F12 · MINOR · PASS — contradiction on both charts.** Write \(P=z^2+6z+25,\ Q=z^2-6z+25,\ W=PQ(25-z)\), with \(P_R=P(R),Q_R=Q(R),\ k_R=(R-25)P_RQ_R,\ \Omega=zW\). Here \(P'_R,Q'_R\) mean derivatives evaluated at \(R\). Starting with the simple-pole residues and imposing stationarity at \(R\) gives
\[
 \Phi'=\alpha/z+sP'/P+tQ'/Q+1/(25-z),\qquad
 \alpha=R/(R-25)-sRP'_R/P_R-tRQ'_R/Q_R,\quad s=b-t .
\]
Multiplication by \(k_R\Omega\) gives the exact polynomial identity \(F=c_0+s c_s+t c_t=(z-R)F_*\), where
\[
\begin{aligned}
c_0&=P_R Q_R[RW+(R-25)zPQ],\\
c_s&=(R-25)Q_R[P_R zP'Q(25-z)-R P'_R W],\\
c_t&=(R-25)P_R[Q_R zPQ'(25-z)-R Q'_R W].
\end{aligned}
\]
We checked the identity over \(\mathbb Z\), all four Gaussian specializations, the leading L3 coefficient, and the Ferrari identity as a product over all three pairings.

Let \(a=v(t)<\min(0,v(b))\). This implies both \(a<0\) and \(v(t)<v(b)\), for finite \(b\) and for \(b=\infty\). Thus \(v(s)=a,\ t/s=-1+b/s\equiv-1\). At a root \(\rho\) of \(P\), put \(\pi=P_R,\ e=v(\pi)=v(R-\rho)>0\). Then \(c_0,c_t\) vanish modulo \(\pi\); \(F/s\) reduces to \(-\kappa W\), \(\kappa=(\rho-25)Q(\rho)\rho P'(\rho)\). For \(Q\), use \(F/t\), interchange \(P,Q\) and \(s,t\); using \(F/s\) there reverses the sign. In both charts \(1/s\) and \(1/t\) have positive value. There is no assumption that \(b\) is a unit.

The five simple zeros of \(W\) are \(-3\pm4i,3\pm4i,25\). The leading coefficient stays a unit, so none escapes to infinity. The marked factor \(z-R\) consumes precisely the root reducing to the chosen \(\rho\). The four quartic roots reduce to its conjugate, the two opposite-quadratic poles and 25. Norms of the poles are 25 and 625; the complete list of distinct squared separations is \(36,64,100,500,800\). The four factors of \(\kappa\) have norms \(800,3600,25,64\) at \(P\), and \(500,3600,25,64\) at \(Q\). The products are \(4608000000,2880000000\), giving \(986179,991363\bmod p\). Since \(p\equiv3\bmod4\), every required factor is a unit at the chosen prime. In particular \(v(k_R)=e\) exactly.

At \(P\) set \(\Phi^{\sharp\prime}=k_R\Phi'/s\) and \(h^\sharp=(s/k_R)h\). Its reduced rational function is \(-\kappa/z\). In the local decomposition into a residue divided by \(z-z_0\) plus a regular part, the regular part at each of the four poles is a unit. Indeed the other poles are separated by units, the scaled residues are integral, and the residue at the pole being removed reduces to zero. The four residues are respectively \(k_R,k_Rt/s,k_Rt/s,-k_R/s\). Their orders are **\(e,e,e,e-a\)**. At \(Q\) the same orders hold with the native variable \(t\). By L3 the adjacent-root displacement has the *same order as its own pole residue*. Its correction has initial term \((6\gamma^2+6\gamma+1)/(12\,\mathrm{res})\), a unit multiple of the reciprocal at both \(\gamma=0,-1\). Thus \(v(h^\sharp)=(-e,-e,-e,a-e)\); the lone last entry is strictly smaller. For the **unscaled** \(h\) the four orders are \((-a,-a,-a,0)\). This distinction fixes the implicit scaling in the report. The distances at 25 and \(\bar\rho\) are \(e-a\) and \(e\), even if \(a<v(b)<0\). G3 would have to pair the exceptional valuation with a different one. The contradiction proves \(v(t)\ge\min(0,v(b))\).

At finite \(b\) the five quartic coefficients are integral since they are affine in \(b,t\). At infinity \(f_i/b=A_i(R)/b+B_i(R)+C_i(R)t/b\) is integral. The Ferrari polynomial
\[
 X^3-f_2X^2+(f_1f_3-4f_4f_0)X
     -(f_0f_3^2-4f_4f_0f_2+f_4f_1^2)
\]
is monic and its successive coefficients are homogeneous of degrees \(1,2,3\) in the \(f_i\). It proves the two asserted integrality statements for \(\tau_\sigma,\tau_\sigma/b\) without dividing by \(\zeta\), even when its residue vanishes. (G1) identifies the rational functions being lifted, (G2) supplies the global normalization/census input, and (G3) provides exactly the matching used in this contradiction. No additional characteristic-zero specialization of a *specific* special branch is assumed.

**F13 · MINOR · PASS — record identity, dimensions and symmetry.** Freshly factored both fibres and included the degree shortfall at \(b=\infty\). Joined each \((h,\mathrm{kind},\psi)\) to the actual \(\mu\), \(\delta\) and residue extension, to the independently stored branch-image record by the actual residue value \(\beta\), to the saved enumeration and checkpoint, and to the regime row. Every set of keys matched. Verified every required field and type, \(\mathrm{geo}=2d_{\rm res}\), \(0\le g\le\delta\), \(\sum e_i f_i=\mu\), branch-list lengths, both order arrays, exact integer nonnegativity and the 26 positive entries in the report table. There are **203 branch orbits** across the 58 records: 98 on \(P\) and 105 on \(Q\). Independent low-order jets gave the same paired \((\mathrm{ord}\,t,\mathrm{ord}\,\tau)\) multisets on every centre, with the appropriate \(1/b\) scaling. Attaching both orders to the stored branch indices and comparing the joint multiset of (ramification index, residue degree, first order, second order) also passed in all 58 rows. All 406 stored order entries are exact nonnegative integers encoded as strings. For each centre the measured derivative orders satisfy \(\sum_i f_i(H_i-e_i+1)=2\delta\). Thus the branch and plane-delta checks also cover the six costly ranks.

Every record used \(\mathrm{cp}=\max(200,6\delta+4\mu+60)\), \(\mathrm{kp}=2\delta+2\), and branch precision \(40+\mu\max(1,\mathrm{pole}_t,\mathrm{pole}_\tau)\). No doubled cp occurs in the submitted PQ records. The integral branch orders and the two coordinate poles describe different objects. A positive coordinate pole states that a denominator \(u^k\) is needed in the **plane power basis**, even if every normalization branch order is nonnegative.

| \(\delta\) | Gain per point | Closed centres per side | Geometric points per side | New units across both sides | \((\mathrm{pole}_t,\mathrm{pole}_\tau)\) | Stored cp / kp |
|---:|---:|---:|---:|---:|---|---|
| 1 | 0 | 12 | 44 | 0 | 0,0 | 200 / 4 |
| 1 | 1 | 1 | 2 | 4 | 0,1 | 200 / 4 |
| 2 | 0 | 4 | 8 | 0 | 0,0 | 200 / 6 |
| 6 | 1 | 2 | 4 | 8 | 1,1 | 200 / 14 |
| 20 | 9 | 3 | 6 | 108 | 3,3 | 220 / 42 |
| 36 | 19 | 2 | 4 | 152 | 6,7 | 312 / 74 |
| 63 | 30 | 1 | 2 | 120 | 5,5 | 522 / 128 |
| 66 | 30 | 1 | 2 | 120 | 8,9 | 504 / 134 |
| 180 | 109 | 1 | 2 | 436 | 15,16 | 1252 / 362 |
| 326 | 245 | 1 | 2 | 980 | 24,24 | 2120 / 654 |
| 404 | 316 | 1 | 2 | 1,264 | 31,33 | 2596 / 810 |
| **Total** | | **29** | **78** | **3,192** | | |

Each side independently yields \(\delta_{\rm total}=2428\), credited 1596, open 832. The equality of weighted spectra is exact. Row-by-row symmetry of the residue fields or of branch orders would be false. On \(P\) the centre degrees over the quadratic base are \(1^{\times27},6^{\times2}\); on \(Q\) they are \(1^{\times25},2^{\times2},5^{\times2}\). At \(\delta=326\) the two lists have 10 and 14 branch orbits, and the orders of \(t/b\) are all zero on \(P\) and positive on \(Q\). At \(\delta=63\) each side has one orbit with seven geometric branches of index three (see the per-centre branch record); the \(t\)-order differs on the two sides. The proof uses interchange of the native variables; it needs no geometric involution exchanging those records.

**F14 · MODERATE · PASS_WITH_CAVEATS — independent rank provenance.** For all 20 positive centres up to \(\delta=66\), fresh computations used \(\mathrm{cp}+7\), recovered the two generators from the frozen coefficient arrays, and compared original eager elimination, lazy prefix elimination and a sparse elimination written directly over the residue field. They all gave the ranks in the table. The sparse method shares the submitted local multiplication/division, while the branch-image method below uses different arithmetic. The two FLINT batches separately returned 360 and 152 units, covering all 512 in the first eight rows of the table.

The separate referee file `jet_replay_pq_cert.json` contains an all-58 computation. The source expands actual branch candidates, checks the original equation and a strict Hensel derivative bound, charges the loss from evaluating at a perturbed root and from dividing by \(D_0E_b\), and works in a product of finite DVR quotients. It starts at 1 and closes under \(u,y\), the residue-field generator and the prescribed integral functions. Pivot columns of the transposed matrix select actual independent candidate elements. Its **base** columns use exactly \(t,\tau_\sigma\) or their \(1/b\) scalings. For an image map \(A\subseteq S\to V\), \(\dim(\operatorname{im} S)-\dim(\operatorname{im} A)\le\dim(S/A)\); the lower bound needs no guessed conductor. Checking plane-image codimension against the plane delta additionally verifies the truncation. In the archived driver the total plane delta is tested globally; our join checked every local delta against independently measured derivatives. Factorizations and branch candidates share underlying release code, so the Hensel residual and actual multiplicity checks matter.

All 58 historical `base_pt` and `base_tot` fields match on their own centres. At \(\delta=180,326,404\) they give respectively \(109,245,316\) per point, at two geometric points per side for each of those three delta values. The last two original author timings are 3,611 and 3,571 seconds. The independent receipt predates the final T5 aggregate on this filesystem and contains scalar dimensions, not individually archived pivot words. We reviewed its code and recomputed its input and branch checks. The large image ranks themselves are stored evidence for this turn. Its additional `pq_pt` fields concern different generators and contribute zero credit to this audit.

| Separately read source or receipt | SHA-256 |
|---|---|
| `jet_replay_pq.py` | `320427713280b84a0827b6927fec0f2b76cc55a31df265c2b0fb8e463b43ee69` |
| `jet_replay_pq_cert.json` | `24ebe3f26cfbd9c4a04908bafc0ee32df1b13bc7e8981664152075bd27e853b9` |
| `jet_replay.py`, general finite-image checker used in the fresh T2 replay | `9fd235662d7105e82c62431c3cf7b49212b10a3b60d91a4193175d5291dfff6d` |

[Independent audit of the 58 keys, branch orders and regime records](scripts_t5/records.py) · [PQ symbolic and sampled rank calculations](scripts_t5/pq_replay.py) · [Historical independent branch-image program](D:/master_upgrade_20261127/work_codex_p406_referee/jet_replay_pq.py) · [Historical all-centre receipt](D:/master_upgrade_20261127/work_codex_p406_referee/jet_replay_pq_cert.json)

## 5. Where the regime diagnosis fails

**F15 · MINOR · PASS — stored partition.** The symbolic identity in R3 is exact in the quadratic residue algebra. The verified factorization is \(F/\pi\longrightarrow X(z)(z-\rho)q_2(z;\bar o)\), for \(X=P,Q\). At each branch the fresh reconstructions gave the reported coarse class, the reported set of R3 polynomial types and the sampled residue data. R0 has 2 centres, 4 units and 4 credited. The finite `R2/R3` bucket has 54 centres, 3,548 units and 2,208 credited. The \(b=\infty\) bucket has 2 centres, 1,304 units and 980 credited. The 324 residual infinity units belong to that separate last case.

**F16 · MODERATE · FAIL — interpreting the bucket as two actual regimes at every centre.** One can disprove this claim in the data. At finite \(b\), write \(V=s,o=t\) for \(P\), \(V=t,o=s\) for \(Q\). On every branch of each of the 54 centres \(\bar V=0\); these are residues of already integral functions. Suppose \(0<v(V)<e\). The scaled quintic reduces to a unit times \(W\). The three possible jet orders at the native conjugate, the two opposite poles, and 25 are respectively \(-e,\,-e-v(o)+v(V)\) (twice), and \(-e+v(V)\). All relevant phase residues are small. The first and last orders differ. Pairing those two with each other is impossible, and pairing each across would require the two distinct orders to equal the same middle order. Thus R1 is excluded. **It follows that \(V/\pi\) is integral at every one of these finite centres.** By F04, its residue at any arithmetic centre is one of its finitely many geometric branch residues. Hence \(\lambda\) is constrained at a specified closed point.

The direct branch check computed the first coefficient of \(V/\pi\) after verifying sufficient Hensel precision. In the finite chart its numerator is \(bD-N_t\) on \(P\), \(N_t\) on \(Q\), with \(D=D_0E_b\) and denominator \(D\pi\). By distinguishing zero and nonzero residues we obtain the following sharper count. Every point of the finite special normalization lies above a centre on the arithmetic normalization. A rank-one valuation dominating that local domain exists by the same centred-valuation argument as Proposition 2.1, so the realized residue types are meaningful on both sides of this argument.

| Possible finite types at the specified plane centre | \(P=0\) centres | \(Q=0\) centres |
|---|---:|---:|
| R2 only | 17 | 17 |
| R3 only | 9 | 9 |
| Both R2 and R3 | 1 | 1 |

The two mixed centres have \(b=0,\delta=404\). For instance, the \(P\) row `x + (420038*z + 833642)` at \(\delta=63\) is R2 only; `x + (579965*z + 313420)` at \(\delta=66\) is R3 only. The assertion that both regimes are centred at *each* such closed point fails at 52 of 54. Even in a mixed centre the possible residues are finite. The coarse JSON label used as a disjunction remains valid. This diagnostic refinement contributes no rank to the T5 total.

There is a further qualitative consequence on these same 54 finite centres. The decomposition gives integral coefficients for \(F/\pi\), because \(V/\pi\), the other weight and all the required polynomial coefficients are integral. Division by the monic factor \(z-R\) preserves coefficient integrality. The homogeneous Ferrari equation therefore also gives \(\tau_\sigma/\pi\) integral there. Our genus verdict uses the generators and ranks that T5 actually submitted. Extending the numerator divisibility or the numerical accounting to the infinity chart is a separate question.

**F17 · MODERATE · FAIL — universal R3 double cluster and forced pairing.** The fixed factor only guarantees the marked root and *at least* one further root at \(\rho\). The other two residual roots need not both be regular and simple. Among the 54 formal R3 specializations, 21 rows have two distinct listed regular linear roots and 19 list an irreducible quadratic. Four have a double regular root, two lose degree to infinity, two include zero, two have an additional \(\rho\), two include two further PQ poles and two include one further PQ pole. These exceptions preclude a universal application of L4 at a simple double cluster or the asserted outside L1 pairing. At both \(\delta=66\) centres the extra \(\rho\) occurs in the **actual** R3 regime by F16. In a degree-drop case the JSON notes the infinity root but omits the remaining finite linear root from its descriptive string.

**F18 · MODERATE · PASS_WITH_CAVEATS — R0 and precision of the prose.** In R0, \(v(V)=0\). The opposite two scaled orders are then \(-e-v(o)\), equal to \(-e\) when \(v(o)=0\). The native-conjugate/25 matching forces \(\bar V=-1\); a cross matching requires \(\bar V=\bar o=-1\). On \(Q\), the native variable is \(t\). T5's literal \(s=-1\) test is chart-specific. At the two actual R0 centres \(b=-2,\bar s=\bar t=-1\), so the numerical conclusion holds. The common leading scalar in the jet comparisons includes \(1/12\); L3's finite correction after the inverse-residue term is \(O(1)\). R0 is already closed. At the \(P,\delta=66\) centre the diagnostic `distinct_tbar_count=2` counts distinct *strings* in two polynomial field presentations. Every branch has \(\bar s=0\), hence \(\bar t\) is the image of the same \(\beta\). This field-presentation artefact does not split the geometric residue. Treat the headline “exact genus 6 631” as the research target. The actual result is the interval in §1.

## 6. Completed-order engine and P4-06 hardening

**F19 · MINOR · PASS — representation and arithmetic on the credited inputs.** In `lib/p4_alg.py:38`, the coefficient-by-coefficient Weierstrass lift solves
\(Q_0W_j+y^\mu Q_j=\mathrm{error}_j\), with \(\deg W_j<\mu,\ Q_0(0)\ne0\). The inverse of \(Q_0\bmod y^\mu\) determines \(W_j\), then exact polynomial division determines \(Q_j\). This proves the power table is correct modulo \(u^N\) for \(N=\mathrm{prec}\). Each tuple \((p,c,n)\) represents \(u^{-p}\sum c_i y^i\) with error in \(u^{n-p}A_c\). Clearing a common \(u\)-power in `norm` and alignment in `add` preserve that absolute error. Truncating all-zero data can leave a zero-precision numerator, which must be treated as unknown at subsequent precision-sensitive operations.

* `from_rows` (86) enforces \(0<n\le N\) and checks the table length. `y_el` (119) uses \(-w_0\) directly for \(\mu=1\). A default table of length one at \(\mu=1\) is enough for products in the degree-zero basis; an unreduced higher-degree input requires an explicitly large enough `max_ypow`. Both boundaries were exercised.
* `mul` (169) first forms the coefficient convolution modulo \(u^{\min(n_a,n_b)}\). For each \(k\ge\mu\), the approximation to \(y^k\) has error \(O(u^N)\). Its multiplier \(p_k\) moves that error into \(u^{N+v(p_k)}A_c\). Taking the minimum of these exponents and the input precision is conservative. A zero \(p_k\) to input precision introduces no lower coefficient. FLINT `mul_low` and native truncation compute exactly the retained products. Pole shifts are applied only after the numerator calculation.
* `div` (211) requires a nonzero-divisor in the total ring and an admissible cleared pole bound. The bound is checked for negativity. Multiplication by the cleared denominator gives a matrix modulo a **common** \(u^n\). Each power column uses precision at most \(N\), and later truncation brings the earlier columns down to the smallest certified product precision. A minimum-order pivot \(u^a U\) divides every remaining matrix entry over the DVR. Eliminating a lower entry uses the ratio modulo \(u^{n-a}\); its ambiguity times every pivot-row coefficient is zero modulo \(u^n\). The cleared system has integral solution under the pole-bound hypothesis, so the transformed RHS in a pivot row has the necessary divisibility too. A missing pivot triggers precision exhaustion. Back substitution through each unit-normalized pivot loses its pivot order while already-known later coordinates carry their own precision. The common solution precision is at least \(n-\max a_j\) before undoing shifts. The code undoes both permutations and the denominator shifts, and checks the product congruence at its valid precision. This congruence is a cross-check; the pivot argument explains uniqueness to the claimed precision.
* Positive powers `u_pow` can be stored beyond a nominal precision as exact monomials. Consuming operations truncate to the tuple's valid precision. Asking for more precision from an inexact input than was supplied to `Centre` would still be a caller error. T5's full `WID` inputs include every coefficient of the finite polynomials in shifted \(R\); padding beyond degree for \(\mathrm{cp}>\mathrm{WID}\) is exact. The archived Taylor transform's integer dot products have bound \(1173(p-1)^2<2^{53}\), so using binary64 at that step retains the integers. The controls include 48 exact division comparisons for \(\mu=1,2,3,4\) against unreduced polynomial products, the old false-principal-part example, a shifted-precision reduction, and a smooth \(\mu=1\) family.

A fresh `records.py --poles` run rebuilt both conductor quotients at **all 58 PQ centres** with common precision **128** and a cleared pole bound at most 48. Every normalized minimal coordinate pole in F13 matched, including both \((31,33)\) pairs at \(\delta=404\). In each positive-pole case at least one numerator coordinate had a nonzero constant term and the available precision exceeded the pole. This inexpensive check required no large-centre span sweep.

**F20 · MINOR · PASS — rank equivalence when both return.** Freeness of \(A_c\) in the \(1,y,\ldots,y^{\mu-1}\) basis identifies \(x\bmod A_c\) with its negative coefficient slots. In `principal_vectors` (296) the order is pole depth \(m=1,\ldots,K\), then \(y\)-index, then residue-field coordinate. All slots with \(m>p\) are zero. `principal_prefix` (365) produces exactly the first \(p\mu d_{\rm ext}\) entries with the same \(p\le K,\ n\ge p\) guards for positive poles. Extending a retained vector by zeros commutes with row subtraction, normalization and the choice of its first nonzero entry. When `Lcur` increases, the lazy code extends every stored pivot as well. Scalar multiplication by \(1,\xi,\ldots,\xi^{d_{\rm ext}-1}\) realizes the full residue field over \(\mathbb F_p\); each independent residue-field direction contributes \(d_{\rm ext}\) prime-field pivots. Integer products in the row arithmetic are bounded by approximately \(10^{12}\), well inside int64.

Inductively the two FIFO queues process the same candidate words up to the stopping rank. Eager evaluation stores a product at insertion, lazy evaluation records its immutable parent and multiplier and forms it at removal. Their decisions about accepting a pivot word and appending its children agree whenever the required products are defined. Every pivot represents a genuine product of admitted generators and ring coordinates, so the rank is a certified lower bound. For the closure argument, at an exhausted queue take \(M=A_c+\operatorname{span}_L\{\text{accepted words}\}\). Closure under \(u,y\) gives \(A_c\)-stability (finite principal parts suffice for completed coefficients). It contains each generator \(g\), hence \(gA_c\subset M\). Actual multiplication of the accepted representatives checks \(gM\subset M\). This justifies pruning dependent words even though multiplication by \(g\) alone need not define an endomorphism of the ambient fractions modulo \(A_c\). The delta cap can stop on established pivots only. Randomized deterministic-seed controls compared 108 full/prefix vectors in degrees 1, 2 and 3, and three cusp ranks matched their exact semigroup values.

**F21 · MINOR · FAIL — identical termination on arbitrary finite-precision inputs.** On \(y^2=u^5,\ N=12\), use \(y/u,y/u^2\) and the integral \(O(1)\) zero-precision tuple constructed in the control. With target two, the lazy routine certifies two before forming an unused multiple. The eager routine raises `PrecisionExhausted` when it materializes that multiple. Thus equality of successful ranks is the precise equivalence theorem. In this audit all compared production calls returned.

**F22 · BLOCKING · FAIL — using the generic branch checker by itself to certify coverage.** For the exact reduced node \(E=y(y-u)\) and \(x=(y-u)/u^2\), the two actual branch orders are \(-1,+\infty\). `extract_branches` omits the \(y=0\) branch; `branch_orders` returns only `[('ge',8)]` at precision 10 and `orders_nonneg` accepts it. On the very close roots \(u+u^{75},u+u^{75}+u^{150}\), a fixed recursive allowance also produced one ramified candidate at precision 128, and only one candidate at 256. In addition, `orders_nonneg([])` and `orders_nonneg([('typo',0)])` return true. A bare `None` raises a type error. `branch_values` does not explicitly guard every unresolved denominator either. The formula \(\min(s_{\rm prec},q\,n)-q\,p\) for the returned lower bound is valid given a complete list of genuine branch jets to the advertised precision. It cannot establish that prerequisite. On this dataset the distinct tangent slopes, direct Hensel residual checks, ramification-weighted completeness, and all-branch tests give independent coverage. The all-valuation lemmas establish arithmetic integrality separately. [Counterexamples and checks](scripts_t5/algebra_check.py)

**F23 · MODERATE · PASS_WITH_CAVEATS — the five historical defects.**

| P4-06 §6 item | Current assessment |
|---|---|
| 1. Excess `from_rows` precision | Guard fixed. The multiplication/table and division-column precision caps are sound under the stated representation. Assertions were enabled throughout. |
| 2. Degree-one order | `y_el` fixed. Smooth test passes. |
| 3. Retry and checkpoint identity | Hard exhaustion now raises in the T5 centre drivers; they rebuild from exact polynomial rows. Saved partial rows still skip recomputation by key alone. T2 indexes the fresh fibre by baseline list position and checks kind and multiplicity before `run`. Several extension-field baseline keys say simply `fin`. There is no per-row engine/input fingerprint or full identity validation on resume. Our independent keyed census and ranks address the submitted rows. |
| 4. Default verifier writes aggregate | The T5 verifier is read-only. The separate builder and producer mains write to hard-coded track paths. Only their pure or read-only components were invoked. |
| 5. Unresolved order | Numeric lower bounds replace an ambiguous zero numerator. The empty-list, malformed-tag, exact-factor and fixed-precision problems in F22 survive. |

`logs/engine_regression.json` binds the final engine to five representative cases. The producer hashes and aggregate manifest bind the delivered files; they do not prove when each checkpoint row was produced or that the final byte version of the engine regenerated all 58. The regression script itself describes comparison with records computed before native-truncation changes. Pre-sync archives and later outputs are consistent with the reported numerical gains. The claim “all five fixes” overstates resume validation and generic branch completeness. [Original P4-06 §6](D:/master_upgrade_20261127/reports/CROSS_AUDIT_CODEX_P4_06.md:113) · [T5 arithmetic engine](../T5_paper4_genus_6631/lib/p4_alg.py)

## 7. Reproduction and project diary

The five audit scripts read the frozen release and track. Run from `D:\math_science_campaign_20261127\audits` with Python 3.14, python-flint 0.9.0, SymPy 1.14.0 and assertions enabled. Each script sets `flint.ctx.threads = 1`. The historical helpers are imported for their read-only functions. The commands below use the read-only entry points.

```powershell
$env:PYTHONUTF8 = '1'
$env:OPENBLAS_NUM_THREADS = '1'
Get-FileHash ..\T5_paper4_genus_6631\certs\T5_master_certificate.json
python -B ..\T5_paper4_genus_6631\verify_t5_master.py
python -B scripts_t5\algebra_check.py
python -B -c "import runpy,flint; flint.ctx.threads=1; runpy.run_path('../T5_paper4_genus_6631/t5_check_D4_identities.py')"
python -B -c "import sys,flint; flint.ctx.threads=1; sys.path.insert(0,'../T5_paper4_genus_6631'); import t5_T1_Lpm as t; print(t.engine_checks())"
python -B scripts_t5\cluster_check.py symbolic C3 C4 C2 branches
python -B scripts_t5\t2_branch_images.py
python -B scripts_t5\pq_replay.py --identities
python -B scripts_t5\pq_replay.py
python -B scripts_t5\pq_replay.py --remaining-gains
python -B scripts_t5\records.py --jets
python -B scripts_t5\records.py --poles
```

### Wave 3C / T5 execution diary

| Work | Result and corrections |
|---|---|
| Inventory and provenance | Read the authored T5 sources, their logs and all subcertificates, the frozen Paper 4 transfer/jet statements, P4-06 referee §6, the seven input digests, and the external branch-image source and receipt. The shell had no `rg`; used PowerShell enumeration and `Select-String`. A short memory-index lookup returned an unrelated genus entry and supplied no audit evidence. |
| Master | Checked the user-supplied master pin before running its read-only verifier. All three stages passed. Traced what the checks actually read, including their use of stored ranks and stored unit flags. |
| L± and engine | Derived the exact reciprocal-root simplification and evaluated all 42 unit entries. Reconstructed both tangent algebras from the frozen arrays and reran both original node checks. Tried high precision, \(\mu=1\), shifted arithmetic, bad branch lists, near-coincident roots and delayed products. The counterexamples are in F21–F22. |
| T2 mathematical review | Independent derivation of (M), two signs for C3 versus C2, both resultants and the two saturated C4 ideals. Enumerated rooted clusters including the nested regular triple. Inspected the three paired-root identities and the reduced quartic on every audited branch. |
| T2 computations | Compared eager/lazy ranks at all three representatives. C2 branch Hensel test at 88 failed the strict criterion \(2H<n\) for \(H=57\); increasing to 320 certified it. The all-centre finite-image run initially used a dense transpose/RREF routine which stopped on a memory allocation. Switched to the existing streaming prime-field eliminator. In that run C3/C2 needed precision 192 after trying 96; all 11 centres passed. A parallel prototype agreed on all four C3 orbits and was stopped and removed in favour of the retained all-11 script. |
| PQ analytic review | Independently reconstructed \(\alpha,F,\kappa\), pole separations, normalized residues and the Ferrari cubic. Tested \(v(t)<v(b)<0\) explicitly and tracked the scale of \(h\). |
| PQ records and gains | Matched 58 independent centres with both rank datasets. Ran three fresh rank calculations for 12 selected centres and for the remaining 8 small positive centres. Inspected the 6 expensive rows via both stored methods. Regenerated original-equation branch orders at all 58, using \(n=64\) or 256 for the accepted jets. Independently recalculated all 116 coordinate pole slots at precision 128. No \(\delta=404\) span rerun. |
| Regime challenge | Read the exact R3 family, checked exceptional quadratic factors, traced the apparent second residue to an extension-field print representation, then tested the stronger claim about realised regimes by evaluating the integral \(V/\pi\). Result: 34 R2-only, 18 R3-only and two mixed finite centres. |
| Decision | Five all-valuation lemmas accepted. The general stand-alone branch and universal regime claims fail as specified. Accept +3,872 on the frozen baseline with the explicit distinction between fresh and historical rank evidence. |

The audit controls were fingerprinted after the final edits. All five parsed successfully. The end-of-audit master hash again matched the external pin, and all 30 file entries in its two hash groups matched their on-disk bytes. A first housekeeping check used the parent of an unresolved relative report path and looked for the master in the wrong directory. Resolving the report path before locating the track corrected the check. An independent read of the raw δ=63 branch signature confirmed index 3 and relative residue degree 7.

| Read-only control under `scripts_t5/` | SHA-256 |
|---|---|
| `algebra_check.py` | `a1cef1d61136d6eab0c9223012a1124bc670ef9f68771282abc13b49e198bdf2` |
| `cluster_check.py` | `0cf98203fdb9e9dd694088472ebec6fc18a5063bfbd5a3ea1fd1949b8ad0cbdd` |
| `t2_branch_images.py` | `bbda8b7e03a1a68593b26b38507aa4093a6149e22e0e4ebfe8e3b0519fea6a31` |
| `pq_replay.py` | `94b939ddf3cdf0b4491d63a4e745523dccf4138b432ac420a32f34a7c86b3905` |
| `records.py` | `fe492348b8c2fcdb7d81917839482368dae20baed3cc14915d1c939dfd1f49f5` |

### User-facing prompts and responses for this project

The project instruction was “veď deník všech promptů a odpovědí (pro každou úlohu/projekt pod svým názvem, ať se tento rozsáhlý dokument dá vytřídit dle projektů), musí tam být vše, slepé cesty, úspěchy, kombinace, atd.” The workspace given with it was `D:\math_science_campaign_20261127\audits`, PowerShell, Europe/Prague, 28 November 2026. The complete audit request follows.

```text
You are an adversarial, deeply rigorous computational algebraic geometer and referee (OpenAI Codex / gpt-6.2-astra) conducting **Wave 3C Cross-Model Audit** (`author != auditor`) of **Track T5** (authored by Anthropic Claude Opus 5.5):
`D:\math_science_campaign_20261127\T5_paper4_genus_6631\`

Track T5 claims **+3,872** disjoint newly proved arithmetic delta units over the Codex-certified `P4-06` baseline (`296,631 / 302,909`, `6,631 <= g(C) <= 12,909`), pushing Paper 4's characteristic-zero genus bound all the way to **`6,631 <= g(C) <= 9,037`** (`300,503 / 302,909` proved, `2,406` open):
- Target 1 (`L±`, b = inf): `+4 / 4` (Lemma L±)
- Target 2 (`other_122`): `+676 / 1,418` (Lemma C3 `R^3 reg^2`: +168; Lemma C4 `R^4 reg^1`: +280; NEW Lemma C2 `R^2 reg^3`: +228)
- Target 3 (`PQ = 0`): `+3,192 / 4,856` across all 58 centres (Lemma PQ-base)

STRICT RULES:
1. NEVER modify any file outside `D:\math_science_campaign_20261127\audits\`. Write your report strictly to `D:\math_science_campaign_20261127\audits\AUDIT_CODEX_T5_DVR.md` (and any small read-only Python check scripts under `D:\math_science_campaign_20261127\audits\scripts_t5\`).
2. Always use `python -B` and `flint.ctx.threads = 1`.
3. Do NOT waste hours re-running the two 1-hour `d = 404` centres from scratch; instead focus your independent DVR/FLINT replay on representative centres (all `L±`, representative `C3`, `C4`, `C2`, and `PQ = 0` centres up to `d <= 66`) PLUS a full mathematical soundness & code audit of `lib/p4_alg.py` (`Centre.mul`, `Centre.div`, `principal_prefix`, `span_gain_lazy`) and full schema/invariant/symmetry audit of all 58 records in `certs/T3_pq_base_gain.json`!
4. Be ruthlessly adversarial: distinguish clearly between `PASS`, `PASS_WITH_CAVEATS`, and `FAIL`, tag every finding as `BLOCKING`, `MODERATE`, or `MINOR`, and explicitly state the exact **independently certified Paper 4 genus upper bound**!

WHAT TO AUDIT IN DEPTH:
1. **Run `verify_t5_master.py` read-only** (verify SHA-256 of `certs/T5_master_certificate.json` = `3b0e922656808556614f5ff39a9bbe453b3199c2538d900eec04b5a9436764a9`, verify all 39 digest checks, disjointness against `P4-06`, and symbolic checks).
2. **Adversarial mathematical audit of ALL 5 centred-valuation lemmas (try to break EVERY step!):**
   - **Lemma L± (`+4`):** Verify every step of `v(t/b) >= -2e` over `(L± = 0, b = inf)`, exact identity `(r^2/25)^6 = (B'(r')/B_q(r))^2` in $\mathbb{Q}(\sqrt{41})$, all unit norms mod `1,000,003`, AND check that `L±^2 t/b` and `L±^2 tau_sigma/b` are genuinely integral at EVERY centred valuation (not just special branches!). Independently replay `L+` and `L-` in FLINT.
   - **Identity (M) ($m=2,3,4$) + Lemmas C3 (`+168`), C4 (`+280`), and NEW Lemma C2 (`+228`):**
     - Check (M) independently in SymPy for `m = 2, 3, 4` (including degree bounds on $\Theta$).
     - Try to break **Lemma C3** (`R^3 reg^2`): unequal depths, equal-depth resultant `317520`, tight case, integrality of ALL 5 generators (`g1^2/(g0 g2)@R`, `g0/g1@R`, `(g0/g1)*vartheta_R`, `Y`, `Z`) at EVERY centred valuation!
     - Try to break **Lemma C4** (`R^4 reg^1`): ALL possible 4-point ultrametric cluster trees (did Claude miss ANY tree topology or degenerate valuation configuration?! Check b-1, b-2, b-3, b-4!), resultants `346, 63, 187`, GF(p) Gröbner bases `{1}`, integrality of all 3 generators!
     - Try to break **Lemma C2** (`R^2 reg^3`): check EVERY case `(U1)`, `(U2)`, `(E)`, check whether `(G3)` genuinely forces $\xi$ to pair with some $\eta_i$ (could $\{\xi, \eta_i\}$ NOT be forced? Wait: $F_*$ has degree 4, roots $\{\xi, \eta_1, \eta_2, \eta_3\}$, so there are ONLY 3 pairings — every pairing MUST pair $\xi$ with ONE of $\eta_1, \eta_2, \eta_3$! Check that!). Check resultant `119246400`, check `3d = 4D`, AND check the valuation of **EVERY ONE of the 9 generators** `w, Y, Z, A1, A2, A3, A4, A5, A6` (especially `A1 = F_fer'^2 g1 / (zeta^2 g0^3)` and `A6 = Pr / F_fer'`, which have valuation `= 0` — verify NO accidental cancellation in denominators `g0` or `F_fer'`!!)!
     - Verify `t5_T2_apply.py` and `t5_T2_apply_C2.py` check the reduced configuration on EVERY special branch, and independently replay representative centres (`C3 d=32`, `C2 d=67`, `C4 d=110`).
   - **Lemma PQ-base (`+3,192` across all 58 `PQ = 0` centres — HIGHEST IMPACT!):**
     - **TRY TO BREAK IT!** Check exact identity `F = c0 + (b-t) c_s + t c_t`, check `v(t) < min(0, v(b))` (both finite $b$ where $v(b) \ge 0$ AND $b = \infty$ where $v(b) < 0$!!). Wait: when $v(t) < \min(0, v(b))$, does $v(s) = v(b - t) = v(t)$ ALWAYS hold, does $t/s \to -1$ ALWAYS hold, does $F/s \to -\kappa W$ ALWAYS hold, are ALL 4 $F_*$-roots genuinely L3-adjacent to $\{\bar{\rho}, \sigma, \bar{\sigma}, 25\}$ (NOT colliding with $\rho$ or $\infty$?!), are the $\Phi'^\#$ residues genuinely $e, e, e, e - v(t)$ (check the normalization of $k_R$ and $P(R)$ carefully!!), does `(L3)` genuinely give $v(h) = -e$ vs $< -e$ (check whether $v(25 - z)$ vs $v(z - \bar{\rho})$ has any subtlety when $v(t) < v(b) < 0$!!), AND does the monic Ferrari cubic genuinely prove $\tau_\sigma$ (at finite $b$) and $\tau_\sigma/b$ (at $b = \infty$) are integral at EVERY centred valuation?!
     - Check whether `PQ = 0` has ANY subtle edge case with `G1–G3` (same Paper 4 baseline hypotheses) or `p = 1,000,003` unit norms!
     - Independently replay at least 6–8 `PQ = 0` centres (e.g. `R0 d=1`, `R2/R3 d=6, 20, 36, 63, 66`) in FLINT with an independent check against `span_gain` vs `span_gain_lazy`, and inspect all 58 records in `certs/T3_pq_base_gain.json` for `pole_t`, `pole_tau`, `cp`, `kp`, `branch_orders_t/tau`, P↔Q symmetry, and exact totals!
3. **Code & Hardening Audit of `lib/p4_alg.py` (especially Claude's `principal_prefix` optimization and your own `CROSS_AUDIT_CODEX_P4_06.md` §6 Defects 1–5):**
   - Prove or refute mathematical equivalence of `span_gain_lazy` + `principal_prefix` with `span_gain` (and check whether `Centre.mul`, `Centre.div`, `from_rows`, `mu=1`, and `orders_nonneg` have ANY remaining precision bug or edge case!).
   - Check `t5_T3_regimes.py` (`certs/T3_regimes.json`) and `T5_REPORT.md` for accuracy, consistency, and honest scoping.

OUTPUT: Write your thorough, razor-sharp, structured audit report to `D:\math_science_campaign_20261127\audits\AUDIT_CODEX_T5_DVR.md`.
```

**Assistant progress responses, in order**

1. Nejprve ověřím otisk certifikátu a zjistím, co hlavní verifier skutečně kontroluje. Důkazy lemmat, aritmetiku DVR a úplnost záznamů prověřím samostatně. V reportu odliším vlastní přepočty od výsledků převzatých z certifikátů.
2. Otisk master certifikátu souhlasí a všech 39 kontrol vazeb na soubory a producenty prošlo. Našel jsem také starší výpočet všech 58 PQ center jinou metodou, přes zkrácené řady na větvích. Jeho výsledky porovnám po konkrétních centrech a použiji jen sloupce pro generátory posuzované v T5.
3. Všech 20 PQ center s kladným ziskem a \(\delta\le66\) dalo stejnou hodnost třemi způsoby, celkem 512 jednotek. Našel jsem také konkrétní případ, kdy pomocná rutina pro větve přehlédne pól. U hodnocených center proto ověřuji větve dosazením do původní rovnice a kontrolou jejich násobností.
4. Všech 58 PQ záznamů souhlasí s druhou metodou po konkrétních centrech. Zároveň jsem našel chybu v popisu zbývajících případů. Z 54 konečných center připouštějí oba režimy R2 a R3 jen dvě. U 34 vychází pouze R2 a u 18 pouze R3. Tato oprava nemění započtených 3 192 PQ jednotek.

**Assistant final response**

**PASS_WITH_CAVEATS.** Under Paper 4’s hypotheses G1–G3, I certify all **3,872** new arithmetic delta units. The independently audited characteristic-zero bound is **\(6,631\le g(C)\le9,037\)**, with **2,406 units open**.

Fresh rank computations reproduced 1,192 units. The remaining 2,680 matched a separate archived DVR computation centre by centre. I also verified branch orders and coordinate poles at all 58 PQ centres without repeating the two hour-long \(\delta=404\) rank sweeps.

Two findings qualify the verdict. The branch checker can miss a pole, so I verified branch coverage separately. The report also overstates the R2/R3 ambiguity: only two of the 54 finite centres labelled R2/R3 admit both regimes. Neither issue changes the certified gain.

[Full audit report](D:/math_science_campaign_20261127/audits/AUDIT_CODEX_T5_DVR.md)
