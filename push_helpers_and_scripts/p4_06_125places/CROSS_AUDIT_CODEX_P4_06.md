# Paper 4 P4-06 — independent arithmetic-integrality referee report

27 November 2026 · Prime $p=1{,}000{,}003$ · Frozen Paper 4 release and P4-06 submission

**I certify 3,661 newly resolved arithmetic delta units under the original Global Inputs (G1)–(G3). This gives $6{,}631\le g(C)\le12{,}909$, with 6,278 units open.** All seven arithmetic components pass. The dimension engine earns **PASS_WITH_CAVEATS**. A separate computation of the special-order dimensions recovered every credited rank. I also found a stronger negative result at two excluded places and a failure mode in the submitted Stage B retry loop. [Machine-readable audit result](../work_codex_p406_referee/audit_summary.json)

| Component | Verdict | Certified result |
|---|---|---|
| 1. A1, non-D14 base | **PASS** | 3,044 across 117 closed base places and 309 geometric singular points |
| 2. A2, Lemma T | **PASS** | 132 at finite $R=0,\pm5$, plus the 26-unit base at $R=\infty$ used by C1 |
| 3. C1, two triple-pole centres | **PASS** | 40 each, including their 26-unit bases. Increment above both bases is 28 |
| 4. C2, RC | **PASS** | 29 nodes at infinity and 29 at zero, each contributing one new unit |
| 5. B-RA | **PASS** | 316 across 79 geometric points |
| 6. B-RB | **PASS** | 29 across 29 geometric points |
| 7. B-RD/RE | **PASS** | 16 and 12 respectively, for 28 |
| 8. Completed-order dimension engine | **PASS_WITH_CAVEATS** | Valid lower bounds for the credited calls. An unchecked precision argument can produce a false principal part outside those calls |

The disjoint sum is $3{,}044+132+26+28+58+316+29+16+12=3{,}661$. The stand-alone 26 in this sum is the infinity base. The zero base is already in the 132. The previously resolved 292,970 units therefore increase to 296,631 of 302,909. The open 6,278 comprise 4,856 at $P(R)Q(R)=0$ and 1,422 elsewhere. The enclosure follows from Proposition 2.1. Exact characteristic-zero genus remains open.

## 1. A1 — both charts in $b$

Write $\widehat\Sigma_1=\sum_{i+j\le41}a_{ij}(R)b^it^j$, with $a_{0,41}=\ell(R)$. Total degree 41 in the **pair** of variables is essential. The coefficients are $p$-integral. One can also check this point directly from the release definitions. Clearing $\zeta^6\Lambda^5$ leaves an integer polynomial; at $(R,b,t)=(2,3,1)$, $\zeta=66893$ and $\operatorname{disc}(F_*)=348665\bmod p$. Thus this common denominator has nonzero reduction, since $\Lambda=t(b-t)\operatorname{disc}(F_*)$. The quotient is polynomial by (G3), so the $p$-adic Gauss valuation puts its coefficients in $\mathbb Z_{(p)}$. See release §3, especially lines 165–169 and 191–216 of the TeX source. [Independent coefficient and census checks](../work_codex_p406_referee/census.json)

At finite $R,b$ with $\ell(r_0)\ne0$, division by the unit $\ell(R)$ gives a monic integral equation for $t$. At $b=\infty$ put $v=1/b,\ T=t/b$. The actual equation in the arithmetic local chart is

$$
   v^{41}\widehat\Sigma_1(R,1/v,T/v)
       =\sum_{i+j\le41}a_{ij}(R)v^{41-i-j}T^j=0 .
$$

Every exponent of $v$ is nonnegative and the coefficient of $T^{41}$ is still $\ell(R)$. No unit assumption on a leading $b$-coefficient is needed. Each quartic coefficient has the form $A_i(R)+B_i(R)b+C_i(R)t$. Its scaled version $v f_i=A_i v+B_i+C_iT$ is integral. The three nonleading Ferrari coefficients are homogeneous of degrees 1, 2 and 3 in the quartic coefficients, respectively. Scaling all five coefficients by $v$ gives a monic equation for $v\tau_\sigma$. At finite $b$ the same argument uses unscaled coefficients. Transitivity gives the desired integrality over the plane ring. The statement in the submission that the *cubic coefficients* are affine should refer to the *quartic coefficients*.

The chart also matters for the numerical gain. With $\widetilde E(v)=v^{269}E(1/v)$ and $\widetilde N(v)=v^{268}N(1/v)$, differentiation **on the curve** gives $E_b(1/v)=-v^{-267}\widetilde E_v$. Thus the reduced function for either scaled generator is $-\widetilde N/(D_0\widetilde E_v)$. The signs and degrees in the submitted coefficient reversal agree. At $R=\infty$, the reversal degrees for $E,N_t,N_\sigma,D_0$ are $1156,1168,1172,12$, giving $t,s^4\tau_\sigma$ in the finite $b$ chart.

I reduced the original $E$ rows directly modulo every specified irreducible base polynomial and factored $\gcd(E,E_b)$ on each fibre. The projective degree shortfall supplies the infinity multiplicity. Direct evaluation of the release factorization of $\ell$ gives degree 234 and leading coefficient 953287 modulo $p$. Its support agrees with the D14 test throughout. The 117 places have 119 closed centre orbits. [Census script](../work_codex_p406_referee/census.py)

| Chart | Closed centres | Geometric points | Plane delta | Certified base gain |
|---|---:|---:|---:|---:|
| Finite $b$ | 76 | 228 | 4,317 | 2,680 |
| $b=\infty$ | 43 | 81 | 505 | 364 |
| Total | 119 | 309 | 4,822 | 3,044 |

## 2. A2 — Lemma T, including collisions of leading pole terms

Fix an arbitrary centred rank-one valuation $v$, extended to split the stationary polynomial. At finite $b$, exactly $v(t)<0$ obstructs integrality. At infinite $b$, $v(b)<0$ and exactly $v(t)<v(b)$ obstructs integrality of $t/b$. In particular, both $v(t)=v(b)<0$ and $v(b)<v(t)<0$ satisfy the desired bound. The unified adverse regime is $v(t)<\min(0,v(b))$. Then $1/t,b/t$ have positive value. This reasoning covers cancellation in $b-t$ when the two values are equal.

In that adverse regime divide the quartic and phase by $t$, scaling the quartic first by $s^4$ at $R=\infty$. Its reduction is the coefficient of $t$ because it is affine in $b,t$. Direct differentiation gives

$$
 G_1=12(R-25)(z-25)(Rz+25)((R^2-25)z^2-64Rz-25R^2+625),\qquad
 \phi=\frac{12(z^2-25)}{P(z)Q(z)}
       -\frac{12R(R^2-25)}{P(R)Q(R)z}.
$$

The second term of $\phi$ reduces to zero at all four places. At finite $R$ the clearing factor $k_R=(R-25)P(R)Q(R)$ is a unit. At infinity $s^5 k_R$ is a unit and the marked factor of the scaled quintic is $sz-1$. Each primitive binary quartic below has four simple projective roots. Specializing normalized linear factors in a valued algebraic closure gives their multiplicities, including any root at infinity. In the reciprocal chart use the differential $-\Phi'_z(1/w)\,dw/w^2$ and amplitude $A(1/w)\,dz/dw$. The correction formula is invariant under this simultaneous change; the transformed amplitude has log-residue $-1/2$. [Symbolic derivation and invariance check](../work_codex_p406_referee/lc_symbolic.py)

| $R$ | L3 poles of quartic roots | L1 roots and residues of $h^\sharp=t h$ |
|---|---|---|
| $\infty$ | $0,25$ | $-5\mapsto643521,\ +5\mapsto41666$ |
| $0$ | $25,\infty$ | $-5\mapsto643521,\ +5\mapsto41666$ |
| $5$ | $0,25,\infty$ | $-5\mapsto643521$ |
| $-5$ | $0,25,\infty$ | $+5\mapsto41666$ |

At $0,25,\infty$ the scaled phase residues are respectively $\rho_0=\alpha/t,\ \rho_{25}=-1/t,\ \rho_\infty=(1-\alpha-2b)/t$. Their L3 regular parts reduce to $-12/25,\ 9/500,\ -12$, all units. The coefficients of $1/\rho$ in the corrections are $-1/24,\ 1/12,\ -1/24$. The pole residues at the listed L3 roots are small. Integrality of the Taylor coefficients of the regular parts follows from disjointness of the other poles and integrality of the scaled phase coefficients in each chart. The generic pole divisors have nonzero phase residues in the function field. Each listed L3 correction has strictly negative value.

**Two different L3 poles can have matching initial terms.** For example, for $0,25$ the condition is $\alpha\equiv 1/2$ in the valuation residue field. For $25,\infty$ it is $1-\alpha-2b\equiv1/2$; for $0,\infty$ it is $\rho_0/\rho_\infty\equiv1$. These congruences include the required equality of orders and concern only leading terms. Grant compatibility to **every** L3/L3 pair. At infinity and zero, the partition joining the two L3 roots would also join the two unequal L1 residues. Each of the other two partitions pairs an integral and a nonintegral jet. At either sign of 5 the lone L1 root has three nonintegral potential partners. Thus all three partitions fail at each place. By (G3) the adverse regime is impossible for every centred valuation.

Applying the scaled Ferrari cubic now proves the corresponding pairing sum integral, including any required $1/b$ factor. The finite-$R$ gains are 50 at $+5$, 56 at $-5$ and 26 at zero. The separate base at infinity gives 26. The hand-coded infinity quartic in the regime test differs from the symbolic $+12z(z-25)(z^2-25)$ by a unit sign, with the same roots. [Exact quartics, local units and residues](../work_codex_p406_referee/lc_symbolic.json)

## 3. Why the branch-residue test covers arbitrary arithmetic valuations

Use the strict henselian geometric setting of release Proposition 2.1. Let $T=t$ or $t/b$ be the already integral base generator. A centred arithmetic valuation contains the integral closure of the plane local ring and has a centre on that finite normalization over the specified closed point. This centre is a closed point of $Y_0$. Proposition 2.1 establishes that $Y_0$ is reduced and integral and its normalization is the smooth special curve. Lying over gives a geometric branch above this point. The residue of $T$ there is the image of its residue at the arithmetic centre. This argument also applies when the valuation residue field has transcendence degree one. It transfers **residues of already integral functions**. All comparisons of depths of newly adjoined functions below take place in the original arbitrary arithmetic valuation. [Release, Proposition 2.1, lines 110–132](C:/Users/OFFICE3/.gemini/antigravity/scratch/paper4_exact_genus_6631_20261126/github_zenodo_release/paper/main.tex:110) · [Stacks Project, lying over](https://stacks.math.columbia.edu/tag/00GH)

Two independent checks protect this step. At all 25 rewarded Stage B centres we computed the reduction of the local characteristic polynomial
$\det(XM_D-M_N)/\det M_D$ of $T=N/D$. Its coefficients lie in $k[[u]]$ by integrality. Its monic equation captures every possible branch residue. All 25 reductions are powers of a single linear factor, and the reduced phase at that root gives the asserted configuration. The denominator determinant orders are 8 for RA, 2 for RB, 4 or 8 for RD, and 4 for RE, all below the retained 48 coefficients. At the two Stage C fibres an independent sequence of blowups from the original coefficients exhausts the fibre multiplicities and determines every residue. Consequently neither application depends on interpreting an unresolved or omitted Puiseux branch as a favourable one. [Stage B spectra](../work_codex_p406_referee/sb_checks.json) · [Stage C fibre receipts](../work_codex_p406_referee/lc_fibres.json)

## 4. C1 and C2 — every generator at $R=\infty,0$

**C1.** At infinity $(b_0,\bar t)=(-625/14,809506)$; at zero the pair is $(-1/14,238096)$, with residues in $\mathbb F_p$. Their common branch formula is $\bar t=b_0/2+25/12$ at infinity and $b_0/2+1/12$ at zero. In the pole coordinate $w$ the reduced $w\Phi'_w$ has exact order three. Its regular factor has constant $+16600$ at infinity and $8/3125$ at zero. The coefficient $-16600$ in the original $z$-phase expansion is correct before the reciprocal-coordinate Jacobian. The two outside roots are distinct and regular. Reducing their correction modulo their separable residual quadratic gives linear coefficient 113701 at infinity and 425431 at zero. These nonzero values certify different jets even across a nonsplit quadratic. The marked root $w_0=u$ is the singleton, where $u=s=1/R$ or $u=R$. Each of the two remaining pole roots must pair across to a regular root. Both pole jets are then integral. Lemma 3.3(b), with the verified unit factor and $\gamma=-1/2$, gives $v(w_1)=v(w_2)=v(u)=e>0$.

* At zero, $\zeta$ is a unit and two quartic roots have value $e$, the other two value zero. Vieta gives $v(f_0)=2e,\ v(f_1)\ge e$. Each cross-paired product has value $e$, so $v(\tau_\sigma)\ge e$. The summands $(x+y)^2/(xy)$ of $\vartheta$ each have value $-e$. This proves $f_0/R^2$ and its inverse are units and $f_1/R,\tau_\sigma/R,R\vartheta$ are integral.
* At infinity write $\widetilde f_i=s^4f_i$, with $f_4=\zeta$. The constant coefficient is a unit; two $z$-roots have value $-e$, the other two value zero. Thus $v(\widetilde f_4)=2e$ and $s^2\zeta$ and its inverse are units. From $\widetilde f_3=-\widetilde f_4\sum z_i$ one gets $v(\widetilde f_3)\ge e$. Each cross-paired product has value $-e$, giving $v(s^4\tau_\sigma)\ge e$. Each theta summand has value $-e$. This proves integrality of $s^3f_3,\ s^3\tau_\sigma,\ s\vartheta$.

The base and final ranks are 26 and 40 at each centre. There is a second certificate for all 40. The unramified branch degrees are $1,1,6$ at infinity and $2,3,3$ at zero. In the extra-generator order “unit, inverse, scaled coefficient, scaled $\tau$, scaled $\vartheta$”, the linear combination with weights $1,7,49,343,2401$ has eight distinct geometric residues at each centre. Interpolation gives the full product modulo $u$; Nakayama gives the full normalization. The derivative order is 10 on all eight sheets, yielding delta $8\cdot10/2=40$. [Independent blowups and separators](../work_codex_p406_referee/lc_fibre.py)

**C2.** At each node there are three simple regular quartic roots and one quartic root next to the pole containing the singleton $R$. Its jet is integral because its partner must be regular. In (L4) write $x=w_1,\ y=u,\ a=v(x)$. The two extreme quadratic coefficients at $\gamma=-1/2$ are $-9/2$ and $1/2$. If $a<e$, numerator and denominator have orders $2a,4a$, giving a negative jet order $-2a$. If $a>e$, their orders are $2e,a+3e$, giving $-a-e$. The higher-order remainder cannot change either leading term. Thus $a=e$, including the possibility of further cancellation in $x-y$ at equal depth. Vieta gives integrality of $-s\sum z_i=sf_3/\zeta$ or $-R\sum 1/z_i=Rf_1/f_0$. The two geometric node branches have different residues of this element at every centre. The orbit degrees are $2,2,25$ at infinity and $1,2,26$ at zero. Both the arithmetic argument and the independent dimension calculation give 29 units on each side. [Full C1/C2 referee worksheet](../work_codex_p406_referee/lemma_c.md)

## 5. Stage B — roots, pairings and all depth regimes

**RA.** Write $z_1=R+a,z_2=R+b'$ and $A=v(a),D=v(b'),C=v(a-b')$. At either cluster root write $\Phi^{\sharp\prime}=w(w+x)(w+y)B(w)$, where $B(0)$ is a unit and it and the logarithmic amplitude have integral Taylor coefficients. The nonzero primitive reduced quintic and disjoint other poles ensure these conditions, also after dividing the phase by $b$ in the infinite-$b$ chart. Substitution of the three phase derivatives in the correction gives the exact identity

$$
 24B(0)^3(xy)^3h^\sharp=B(0)^2(-20x^2-22xy-20y^2)+\Theta,\qquad
 \Theta\in(x,y)^3 .
$$

An independent SymPy derivation from $w(w+x)(w+y)B(w)$ verified both the homogeneous part and the minimum degree of the remainder. [Independent symbolic and finite-field script](../work_codex_p406_referee/sb_checks.py)

* For $A<D$, the shallower root sees two differences with the same initial term, giving quadratic coefficient $-62$. The deeper root sees unequal differences with extreme coefficient $-20$. Their jet orders are $-4A$ and $-A-3D$. Both are negative and unequal. Interchanging roots handles $D<A$.
* For $A=D=e<C$ both jet orders are $-e-3C<0$, since the pure quadratic term survives. This accounts for the pole of the ratio $a/(a-b')$.
* For $A=D=C=e$, cross-pairing with the two simple regular roots would require both jets to be integral. With $\rho=\overline{a/(a-b')}$, this requires $q(\rho)=q(1-\rho)=0$, where $q(X)=10X^2+11X+10$. The resultant is 317520, a unit modulo $p$. Here both $\rho$ and $1-\rho$ are finite nonzero. Values $0,1$ belong to the unequal-depth cases. The three bullets exhaust the nonarchimedean possibilities.

The quartic cluster roots must therefore pair together. Their exact equality of corrections excludes unequal depths. The other pair consists of translated units. Both translated theta summands are integral, giving $\vartheta_R$. Five closed centres, 79 geometric points, gain $79\cdot4=316$.

**RB.** The tagged configuration is that of the quintic $(z-R)F_*$. Removing its simple marked factor leaves two quartic roots at $c$ and **two** simple regular quartic roots. The latter have integral jets. (L4) excludes integrality of both pole jets, so the two pole roots must pair. Lemma 3.3(a) gives equal depths. The other two translated roots are units, hence $\vartheta_c$ is integral. At infinity the coordinate is $1/z$; reversing the quartic preserves the Ferrari pairing sum since $f_0=\zeta\prod z_i$. All four actually rewarded closed centres use $c=25$. They contribute 29 units.

**RD/RE.** Removing the singleton leaves two cluster roots $x,y$, one simple regular root and one simple pole root. The simple pole has a unit regular part and a nonzero L3 coefficient. Its jet cannot match the regular jet, so one cluster jet must be integral. For RD the RA cases force $v(x)=v(y)=v(x-y)=d$. A leading ratio $\sigma=\overline{x/y}=-1$ would require $q(1/2)=18=0\bmod p$. For RE, the pure $X^2,Y^2$ coefficients of the (L4) quadratic are $(-12,-1)$ or $(-9/2,1/2)$. In unequal depths a pure term survives and both jets have negative order. At equal depths an integral jet requires its leading quadratic to vanish. The values at $(-1,1)$ are $-16,2$, respectively, excluding $\sigma=-1$ for either choice of the integral root. The value at $(1,1)$ is $-10$, which also covers coincident initial roots. Thus $v(x+y)=d$.

In the translated or reciprocal chart write $G(w)=\lambda(w-x)(w-y)(w-r')(w-n')=\sum g_iw^i$ with $v(r')=0,\ v(n')=m\le0,\ V=v(\lambda)+m$. The constant coefficient gives $v(g_0)=V+2d$. In $-g_1/\lambda$ the term $(x+y)r'n'$ of order $d+m$ strictly precedes $xy(r'+n')$. In $g_2/\lambda$ the term $r'n'$ of order $m$ strictly precedes $(x+y)(r'+n')$ and $xy$. Hence $v(g_1)=V+d,\ v(g_2)=V$. The generator $g_1^2/(g_0g_2)$ has order zero and $g_0/g_1$ has order $d$. If $m=0$, multiplying the two cross-paired theta summands by $g_0/g_1$ gives integral terms. If $m<0$, the product has order exactly $m$, since the two theta summands then have distinct orders $m-d,-d$. The implementation omits this product for a finite translation with $n=\infty$ and for the reciprocal chart with $n=0$. The shorter generator table in the submission needs this qualification.

All 25 Stage B orbits reach their plane delta. RA goes from 0 to 4 per point, RB from 0 to 1, RD from 1 to 2 or 3 to 4, and RE from 1 to 2. The RD and RE orbit counts are respectively six and ten, yielding 16 and 12 additional units. [Detailed Stage B proof and records](../work_codex_p406_referee/stageb.md)

## 6. Dimension engine and independent replay

For $A=k[[u]][y]/W$, freeness in the power basis identifies a Laurent element modulo $A$ with its vector of strictly negative coefficients. After proving arithmetic integrality, independent such vectors in the algebra generated by the reductions give a lower bound on $\dim_k(B_Q/A)$ after completion. This computation needs no guessed conductor. Without the arithmetic hypothesis the same rank can measure elements with poles, as the excluded examples below demonstrate.

| Submitted code | Check and result |
|---|---|
| Lines 26–81, gcd, Weierstrass and powers | Each Hensel step solves $Q_0W_j+y^\mu Q_j=a_j$ with $Q_0(0)\ne0,\ \deg W_j<\mu$. Exact division determines $Q_j$. The companion recurrence reduces powers modulo this unique distinguished factor. |
| Lines 84–192, construction and arithmetic | The stored pair of exponents means a numerator modulo $u^{v_p}$ over $u^{p_s}$. Shifts, cancellation and common-denominator addition move absolute precision accordingly. Products use the minimum numerator precision. When shifts have raised precision above the original table bound, the corresponding numerators contain compensating powers of $u$ in the used operations. |
| Lines 195–279, division | Multiplication by the denominator gives a matrix over the DVR. A minimum-order pivot $u^a$ times a unit divides all remaining entries. The elimination multiplier known modulo $u^{n-a}$ clears the entry modulo $u^n$. Rowwise division leaves an upper triangular matrix with unit diagonal modulo $u$. Back substitution guarantees common numerator precision $n-\max a$; undo the permutations and denominator shifts. The remultiplication assertion supplies an additional congruence test. |
| Lines 282–348, principal parts and closure | The precision guard demands every negative coefficient. Scalar expansion in the finite-field power basis gives actual prime-field vectors. The queue seeds generators and closes independent representatives under $u,y$ and the generators. Each pivot witnesses an explicit word. The delta cap can stop computation but cannot supply a missing pivot. The geometric degree is applied once. |

The upstream floating-point Taylor dot products in the submitted data loader sum nonnegative integers bounded by $1173(p-1)^2<2^{53}$, so this use of binary64 is exact. The integer modular elimination products also fit in int64. The translation, inversion, Ferrari shift and scaled-generator formulae were checked in both independent rank computations. [Function-by-function review, line references and division proof](../work_codex_p406_referee/engine.md)

**Defects and repairs.**

1. `from_rows(...,n)` accepts $n$ greater than the precision of its power table. For $N=5,\ W=y^2-u^3-u^5$, asking for $n=6$ on $y^2-u^3-u^5$ and shifting by $u^{-6}$ yields a spurious $-1/u$ for zero. Enforce $0<n\le N$ or rebuild the table. The credited calls use $n=N$.
2. For $\mu=1$ with default table size, `y_el()` indexes a missing second power. Use $-w_0$ or allocate that power. The audited centre multiplicities are 2 through 11.
3. In `p4_stage2.py`, increasing the precision integer on retry does not rebuild the input rows. After three failed attempts, control can fall through with the previous centre's record. Matching base ranks alone cannot detect a substitution. Rebuild the rows and resolve the same identified centre on retry, raise on exhaustion, and validate saved partial results by centre identity and input digests on resumption. The separate determinant and jet calculations reproduced every credited Stage B row.
4. The default verifier reruns its symbolic stage and reads three saved stage outputs. Line 148 writes the aggregate certificate even without `--recompute`. It writes current digests into a new certificate. For a read-only certification command, compare against an independently pinned manifest and make output opt-in. The protected rerun below explicitly compared the regenerated certificate with the supplied one.
5. In the diagnostic path, `p4_inspect.branch_orders` returns `None` for an unresolved numerator order, and the callers accept it. This can prove a nonnegative special-branch order only if the available absolute branch precision already reaches the denominator order. A general-purpose check should carry that lower bound through the division and demand more precision whenever it is insufficient. The Puiseux extraction helper also uses a fixed 60-coefficient allowance in its recursive chart changes. The determinant spectra, independent Stage C blowups and final Hensel residual tests above and below remove dependence on that allowance or on a favourable interpretation of an unresolved order.

The remaining source interfaces were checked at their points of use. The place loader verifies the equality of the two stored denominators and the polynomial identity $D_0=L_+^3L_-^3$; the base sweep converts residue degrees to geometric counts. In the stationary generator library, translating by $c$ sends the Ferrari sum to $\tau+c f_3+2\zeta c^2$, by expanding the paired products. The reciprocal polynomial keeps $\tau$ and reverses the coefficient order. The classifier factors the *quintic*, while the actual pairing always uses the quartic. The triple and node drivers use the scaled coefficients on the infinity chart. The final aggregator substitutes the full zero-fibre result for its base and separately adds the infinity fibre. All of these choices are exercised by centre-level receipts.

**Direct dimension replay.** I recomputed the plane, base and final algebra images in products of truncated branch DVRs. This path never calls the submitted Weierstrass divider or span engine. It uses the submitted place transport and Puiseux functions for branch *candidates*. For each candidate it evaluates the original local equation at precision $n$, checks vanishing modulo $s^n$, and measures $H=\operatorname{ord}_s E_y$ with $n>2H$. Hensel's lemma certifies a genuine root within $s^{n-H}$. Computing $N/(D_0E_y)$ loses the denominator order; every further division deducts its own loss before retaining a jet. The verified precisions range from 32 to 256. For branch ramification $e$ I used truncation $H-e+1$ and separately required that the codimension of the plane image equal the input plane delta. The lower bound already follows from the rank difference of the two images on genuine branches. Generation starts at 1 and includes the residue-field generator, local coordinates and the prescribed functions. This avoids principal-part pivots and delta saturation in the submitted algorithm.

The replay produced 123 place receipts, covering 130 closed orbits with rank checks and two excluded orbits with pole checks. Additional controls inverted the denominator via power sums and Cayley–Hamilton at six actual centres, checking all twelve conductor quotients modulo at least $u^{100}$, and recovered the six semigroup gap counts $1,2,3,6,9,14$. The numerical base, increment and final ranks matched throughout the credited set. [Jet replay](../work_codex_p406_referee/jet_replay.py) · [Per-place receipts](../work_codex_p406_referee/jet_receipts) · [Independent engine controls](../work_codex_p406_referee/en_check.json)

## 7. A genuine obstruction outside the credited total

At each of $L_\pm=R^2\pm8R-25=0,\ b=\infty$, **both $t/b$ and $\tau_\sigma/b$ are arithmetically nonintegral**. Both have special-branch order $-2$ on both branches at each geometric node. For a check independent even of the submitted Puiseux code, set $u=R-r_0,\ v=1/b$. The homogeneous degree-two initial form of $\widetilde E$ has two simple tangent slopes. Both reversed numerators have vanishing terms through degree one, and each degree-two form is coprime to the tangent polynomial. Consequently each numerator has order 2 on both branches. The derivative $\widetilde E_v$ has order 1 and $D_0$ has order 3, giving $2-1-3=-2$. If the arithmetic functions were integral, their reductions would be in $B_Q\subset N_Q$, contrary to the poles. [Direct tangent-cone proof from release arrays](../work_codex_p406_referee/open_quadratics.py) · [Exact initial forms](../work_codex_p406_referee/open_quadratics.json)

The raw base sweep reports a capped value of one per geometric point here. The final certificate excludes all four units, correctly. The submission's description of these particular functions as “unproved” understates the obstruction. A proof of the remaining four gains requires different generators whose poles have been removed, followed by a centred-valuation proof. This observation changes none of the seven arithmetic verdicts.

## 8. Reproduction and preservation

I ran the requested original verifier under Python 3.14 with bytecode writes disabled and without the recompute flag. A process-local guard redirected the sole certificate write into the referee directory and denied writes to either input tree and the supplied report. Exit code was 0 and the regenerated SHA-256 was **26d50ad3f692a4c35ea48c392c36d4140441d9739d0d36a363a8f49e9c3acfd1**, identical to the original. The independent runs used Python 3.14.0, python-flint 0.9.0, SymPy 1.14.0 and NumPy 2.2.6. All 79 entries in the release manifest passed. At 19:02:40 UTC, SHA-256, size and write-time comparisons passed for all 115 release and submission working files, excluding Git metadata. The closing comparison found one concurrent revision to the supplied report. The remaining 114 files, including every submitted script and certificate, still matched in all three respects. [Verifier log](../work_codex_p406_referee/verifier.log) · [Write guard](../work_codex_p406_referee/verifier_guard/sitecustomize.py) · [Project diary](../work_codex_p406_referee/DIARY.md)

**Provenance of the prose under review.** The submitted report fingerprinted at the start had SHA-256 `8841adfe66f988943db30e84b42c4ea3a8879699b496c5ea4848af6de3ffc4b0`. At 19:07:03 UTC its working copy was revised to `19ef3dc8d0360db9e36fc83337e265d35b1d55cda60aba26a368928d3dca89ab`. The diff replaces the original referee-status paragraph in section 3 with a summary citing this audit. The underlying arithmetic inputs and claims credited here are the original ones. I verified an exact copy of the initially read text against the starting hash. The writer of the concurrent edit was not identified. [Audited text](../work_codex_p406_referee/audited_submission.md) · [Observed revision diff](../work_codex_p406_referee/submission_revision.diff) · [First preservation check](../work_codex_p406_referee/first_preservation_pass.json)

To reproduce the independent centre ranks from the project directory, run the following in PowerShell. The first command writes only under the referee directory. The second also verifies the protected working-file snapshot on this machine.

~~~powershell
& C:\Python314\python.exe -B work_codex_p406_referee/jet_replay.py
& C:\Python314\python.exe -B work_codex_p406_referee/audit_summary.py
~~~
