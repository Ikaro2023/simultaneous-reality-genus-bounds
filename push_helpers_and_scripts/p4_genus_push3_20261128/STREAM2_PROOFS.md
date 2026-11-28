# Paper 4 Exact Genus Push-3 (Stream 2) — All-Valuation Closure of `PQ-inf` and `PQ-b0`

**Working directory:** `push_helpers_and_scripts/p4_genus_push3_20261128/`  
**Scope:** Complete closure of all **24** open $\delta$-units across the **4** exceptional `PQ = 0` singular centres left open after Push-2 (`302,863 / 302,909`, `46` open):
- **`PQ-inf`** ($b = \infty$, $d = 326$, 2 closed centres: `P=0 #28` and `Q=0 #28`): `325/326` $\to$ **`326/326`** (**`+4 / 4`** units, `open = 0`) via **1** new all-valuation generator.
- **`PQ-b0`** ($b = 0$, $d = 404$, 2 closed centres: `P=0 #24` and `Q=0 #22`): `399/404` $\to$ **`404/404`** (**`+20 / 20`** units, `open = 0`) via **3** new all-valuation generators.

**Machine certificates (single-threaded FLINT `flint.ctx.threads = 1`, $p = 1{,}000{,}003$):**
- Symbolic & exact $\mathbb{Q}(i)$ norm certificates: [p4_push3_stream2_sym.py](p4_push3_stream2_sym.py) $\to$ [push3_stream2_sym.json](certs/push3_stream2_sym.json)
- Production DVR & strict F22/Nakayama certificates: [p4_push3_stream2_cert.py](p4_push3_stream2_cert.py) $\to$ [push3_stream2_cert.json](certs/push3_stream2_cert.json)

---

## 1. Setup, Conventions, and Universal Rank-One Double-Pole Estimates

Let $X \in \{P, Q\}$ denote the vanishing native quadratic at a `PQ = 0` base place ($P(z) = z^2 + 6z + 25$, $Q(z) = z^2 - 6z + 25$) and $O \in \{Q, P\}$ the opposite quadratic. Fix a closed centre $c$ above $X(R) = 0$ with $b = \infty$ (`PQ-inf`) or $b = 0$ (`PQ-b0`), and let $v$ be **any** rank-one valuation of $\overline{\mathbb{Q}(C)}$ (discrete or non-discrete, with value group in $\mathbb{R}$) centered at $c$ (so $v(p) > 0$, $v(R - \rho) > 0$ for a root $\rho$ of $X(z) = 0$, and $v(\ell) > 0$ at $b = \infty$ where $\ell = 1/b$, resp. $v(b) > 0$ at $b = 0$ where $\ell = 1$). Let $\bar\rho$ be the conjugate root of $X$ ($\bar\rho = -6 - \rho$ on $P=0$, $\bar\rho = 6 - \rho$ on $Q=0$) and $\{\sigma_1, \sigma_2\}$ the two roots of $O(z) = 0$.

Put $\pi := X(R)$, $e := v(\pi) = v(R - \rho) > 0$ (since $X'(\rho) = \rho - \bar\rho = \pm 8i \in \mathcal{O}_v^\times$), $V := b - t$ on $P = 0$ (resp. $V := t$ on $Q = 0$), $o := b - V$, $w := \ell V / \pi$, $\widetilde{\tau}_\sigma := \ell \tau_\sigma / \pi$, and $\widetilde{F}_*(z) := \ell F_*(z) / \pi = \sum_{k=0}^4 \widetilde{f}_k z^k$. By frozen **Theorem PQ-All** (Push-1),
$$w \in \mathcal{O}_v, \qquad \widetilde{\tau}_\sigma \in \mathcal{O}_v, \qquad \widetilde{F}_*(z) \in \mathcal{O}_v[z].$$
The chart phase derivative $\Phi^\sharp(z) := \ell \Phi'(z)$ satisfies
$$\Phi^\sharp(z) = \frac{\alpha^\sharp}{z} + \frac{\ell}{25 - z} + (\ell V)\frac{X'(z)}{X(z)} + (\ell o)\frac{O'(z)}{O(z)} = \frac{(z - R)\widetilde{F}_*(z)}{(R - 25) O(R)\, z P(z) Q(z) (25 - z)},$$
where $\alpha^\sharp = \ell\alpha$, the amplitude is $A(z) = z^{-1/2}(25 - z)^{-1}$ ($A'/A = -\frac{1}{2z} + \frac{1}{25 - z}$), and the stationary-phase second-order coefficient at any root $z_i$ of $\widetilde{F}_*(z)$ is
$$h^\sharp(z_i) = -\frac{(A''/A)(z_i)}{2 \Phi^\sharp_2(z_i)} + \frac{(A'/A)(z_i)\Phi^\sharp_3(z_i)/2 + \Phi^\sharp_4(z_i)/8}{\Phi^\sharp_2(z_i)^2} - \frac{5 \Phi^\sharp_3(z_i)^2}{24 \Phi^\sharp_2(z_i)^3},$$
with $\Phi^\sharp_k := \frac{d^{k-1}}{dz^{k-1}}\Phi^\sharp$. The curve equations impose a $2+2$ pairing $\{z_1, z_2\} \mid \{z_3, z_4\}$ of the four roots of $\widetilde{F}_*$ with $h^\sharp(z_1) = h^\sharp(z_2)$ and $h^\sharp(z_3) = h^\sharp(z_4)$, and $\widetilde{\tau}_\sigma = \widetilde{f}_4(z_1 z_2 + z_3 z_4)$ satisfies the monic Ferrari cubic
$$F_{\rm fer}(\widetilde{\tau}_\sigma) := \widetilde{\tau}_\sigma^3 - \widetilde{f}_2 \widetilde{\tau}_\sigma^2 + (\widetilde{f}_1 \widetilde{f}_3 - 4 \widetilde{f}_4 \widetilde{f}_0)\widetilde{\tau}_\sigma - (\widetilde{f}_1^2 \widetilde{f}_4 + \widetilde{f}_3^2 \widetilde{f}_0 - 4 \widetilde{f}_4 \widetilde{f}_2 \widetilde{f}_0) = 0,$$
whose derivative $\widetilde{F}_{\rm fer}' := F_{\rm fer}'(\widetilde{\tau}_\sigma) = 3\widetilde{\tau}_\sigma^2 - 2\widetilde{f}_2\widetilde{\tau}_\sigma + \widetilde{f}_1\widetilde{f}_3 - 4\widetilde{f}_4\widetilde{f}_0$ satisfies the exact cross-pair product identity (certified in `universal_local_identities`):
$$\widetilde{F}_{\rm fer}' = \widetilde{f}_4^2 (z_1 - z_3)(z_1 - z_4)(z_2 - z_3)(z_2 - z_4).$$

### Lemma U1 (Uniform Rank-One Double-Pole Estimates at $\gamma = 0$; No Additive $o(1)$ Traps)
Let $z_0 \in \{\rho, \bar\rho, \sigma_1, \sigma_2\}$ be a pole of $P(z)Q(z) = 0$ ($\gamma = 0$: $A'/A$ is regular at $z_0$), and suppose $\Phi^\sharp(z)$ has a double pole cluster $\{z_0 + x, z_0 + y\}$ ($x, y \in \mathfrak{m}_v$, $x \ne y$) with pole residue $V_{\rm pole} \in \mathfrak{m}_v$:
$$w \Phi^\sharp(z_0 + w) = (w - x)(w - y) B(w), \qquad V_{\rm pole} = B(0)\, x y,$$
where $B(w) = P_{\rm num}(w)/Q_{\rm den}(w)$ is a rational function with $P_{\rm num}, Q_{\rm den} \in \mathcal{O}_v[w]$ and $B_0 := B(0), Q_{\rm den}(0) \in \mathcal{O}_v^\times$ (hence $B(w), B'(w), B''(w)$ lie in $\mathcal{O}_v$ at every $w \in \mathfrak{m}_v$, for **every** rank-one valuation $v$, including non-discrete valuations). Write $\Phi^\sharp(z_0 + w) = (w - x) G(w)$ with $G(w) := (1 - y/w) B(w)$. Direct differentiation (certified in `universal_local_identities`) gives the **exact** identities:
$$\Phi^\sharp_2(x) = \left(1 - \frac{y}{x}\right) B(x), \qquad \Phi^\sharp_3(x) = 2\left[\frac{y}{x^2} B(x) + \left(1 - \frac{y}{x}\right) B'(x)\right],$$
$$\Phi^\sharp_4(x) = 3\left[-\frac{2y}{x^3} B(x) + \frac{2y}{x^2} B'(x) + \left(1 - \frac{y}{x}\right) B''(x)\right].$$
Consequently, for **every** rank-one valuation $v$:
1. **Strictly separated unequal depths ($0 < v(x) < v(y)$):**
   - At the **shallower** root $x$: $v(1 - y/x) = 0$ so $v(\Phi^\sharp_2(x)) = 0$, $v(\Phi^\sharp_3(x)) \ge \min(v(y) - 2v(x), 0)$, and $v(\Phi^\sharp_4(x)) \ge \min(v(y) - 3v(x), 0)$ (using $v(y/x^2) > v(y/x^3)$ since $v(x) > 0$). Since $(A'/A)(z_0 + x), (A''/A)(z_0 + x) \in \mathcal{O}_v$, the four terms of $h^\sharp(x)$ have valuations bounded below by $0$, $\min(v(y)-2v(x),0)$, $\min(v(y)-3v(x),0)$, and $\min(2v(y)-4v(x),0)$. Subtracting $-v(V_{\rm pole}) = -(v(x) + v(y))$ from each gives $v(x)+v(y) > 0$, $2v(y)-v(x) > 0$, $2(v(y)-v(x)) > 0$, and $3(v(y)-v(x)) > 0$. Therefore:
     $$v(h^\sharp(x)) > -v(V_{\rm pole}) \qquad \text{(strictly)}.$$
   - At the **deeper** root $y$: rescaling $u = w/x$ and $S = B_0 x^2$ ($v(S) = 2v(x) > 0$) transforms $\widetilde{\Phi}'(u) := \frac{x}{S}\Phi^\sharp(z_0 + xu) = \frac{(u - 1)(u - \lambda)}{u}\frac{B(xu)}{B_0}$ with $\lambda = y/x \in \mathfrak{m}_v$ ($v(\lambda) = v(y) - v(x) > 0$, $S\lambda = B_0 x y = V_{\rm pole}$), $B(xu)/B_0 = 1 + x b_1 u + \cdots$ (whose rational denominator has unit constant term, so $B(y)/B_0 - 1 \in y \mathcal{O}_v$ even for non-discrete valuations), and scaled amplitude $\widetilde{A}'/\widetilde{A} = x (A'/A)(z_0 + xu) \in x \mathcal{O}_v[u]_{(\mathfrak{m}_v, u)}$. By exact scaling covariance $h_{\widetilde{\Phi}, \widetilde{A}}(\lambda) = S \cdot h^\sharp(y)$ and exact full-cofactor differentiation at $u = \lambda$ (certified in `universal_local_identities`: $S \cdot h^\sharp(y) - \frac{1}{12\lambda}$ has unit denominator $24(\lambda - 1)^3(B(x\lambda)/B_0)^3 \in \mathcal{O}_v[x, \lambda]_{(\mathfrak{m}_v, x, \lambda)}^\times$ and reduces identically to $+1$ modulo $(x, \lambda)$):
     $$S \cdot h^\sharp(y) = \frac{1}{12\lambda} + 1 + (x, \lambda)\mathcal{O}_v, \qquad\text{hence}\qquad h^\sharp(y) = \frac{1}{12 V_{\rm pole}}(1 + o(1)), \qquad v(h^\sharp(y)) = -v(V_{\rm pole}).$$
2. **Tight equal-depth pair ($v(x) = v(y) = E > 0$ and $v(\delta) = C > E$ where $\delta := x - y$):**
   Then $v(\Phi^\sharp_2(x)) = C - E > 0$, $\Phi^\sharp_3(x) = \frac{2y}{x^2} B(x)\bigl(1 + \frac{x\delta}{y}\frac{B'(x)}{B(x)}\bigr)$ has exact valuation $-E$ (since $v(x\delta/y) = C > 0$), and $\Phi^\sharp_4(x) = -\frac{6y}{x^3} B(x)(1 + O(x))$ has exact valuation $-2E$. In $h^\sharp(x)$:
   - Term 1 ($-\frac{A''/A}{2\Phi_2}$) has valuation $\ge E - C$;
   - Term 2a ($\frac{(A'/A)\Phi_3}{2\Phi_2^2}$) has valuation $\ge E - 2C$;
   - Term 2b ($\frac{\Phi_4}{8\Phi_2^2}$) has exact valuation $-2C$;
   - Term 3 ($-\frac{5\Phi_3^2}{24\Phi_2^3}$) has exact valuation $E - 3C$.
   Since $C > E > 0$, Term 3 strictly dominates all other terms by at least $C - E > 0$. Swapping $x \leftrightarrow y$ negates $\delta^3$ while preserving $x \equiv y \pmod{\mathfrak{m}_v}$, so:
   $$h^\sharp(x) = -\frac{5 x}{6 B_0 (x - y)^3}(1 + o(1)), \qquad h^\sharp(y) = +\frac{5 x}{6 B_0 (x - y)^3}(1 + o(1)),$$
   with $v(h^\sharp(x)) = v(h^\sharp(y)) = E - 3C < -2E = -v(V_{\rm pole})$ and $h^\sharp(x)/h^\sharp(y) \equiv -1 \pmod{\mathfrak{m}_v}$ (so $h^\sharp(x) = h^\sharp(y)$ is impossible). $\square$

---

## 2. Theorem PQ-inf-Close (`P=0 #28` and `Q=0 #28`: `325 -> 326/326`, `+4/4`, `open = 0`)

**Theorem 2.1.** *At both `PQ-inf` centres (`P=0 #28` and `Q=0 #28`, $b = \infty$, $d = 326$), the single rational function*
$$\frac{\pi}{w} \in \mathbb{Q}(C)$$
*is integral for every rank-one valuation $v$ of $\overline{\mathbb{Q}(C)}$ centered at $c$, i.e., $v(\pi/w) \ge 0$ (equivalently $v(w) \le e$). Adjoining $\pi/w$ to the Push-2 integral subalgebra closes both centres completely from `325/326` to **`326/326`** (`+4/4` units, `open = 0`).*

**Proof (all rank-one valuations, self-contained from Push-1 Theorem PQ-All).**
By Push-1 Theorem PQ-All, $w = (V/b)/\pi \in \mathcal{O}_v$, so $v(w) \ge 0$, $v(V/b) = e + v(w) \ge e > 0$, and $o^\sharp = o/b = 1 - V/b = 1 - \pi w \equiv 1 \pmod{\mathfrak{m}_v}$.

- **Case 1 ($v(w) = 0$).** Then $v(\pi/w) = e - 0 = e > 0$. Done.
- **Case 2 ($v(w) > 0$, i.e., $\bar{w} = 0$).** Since $\bar{\ell} = 0$, $\bar{w} = 0$, and $\bar{o}^\sharp = 1$ are completely fixed with zero free parameters, the reduced rescaled quartic $\overline{\widetilde{F}_*(z)}$ and reduced chart phase
  $$\Phi^\sharp_0(z) = \frac{\bar{\alpha}^\sharp}{z} + \frac{O'(z)}{O(z)}, \qquad \bar{\alpha}^\sharp = -\frac{\rho O'(\rho)}{O(\rho)} = -1 \pm \frac{2}{3} i$$
  are uniquely determined at each of the four roots $\rho \in \{-3 \pm 4i, 3 \pm 4i\}$. Exact $\mathbb{Q}(i)$ factorization (`PQ_inf_exact_Qi_certs` in `push3_stream2_sym.json`) certifies for all 4 roots $\rho$ that:
  $$\overline{\widetilde{F}_*(z)} = C_\rho (z - 25)(z - \rho)(z - \bar\rho)(z - r_1),$$
  with exact simple regular root $r_1 = \frac{63}{13} \pm \frac{16}{13} i$ (on $P = 0$) and $r_1 = -\frac{63}{13} \pm \frac{16}{13} i$ (on $Q = 0$), and every required nonvanishing value has a certified $p$-unit $\mathbb{Q}(i)$-norm:
  - $N(C_\rho) \in \{4{,}160{,}000,\; 2{,}600{,}000\}$;
  - $N(\Phi^\sharp_0(25)) \in \{424/140625,\; 29/18000\}$;
  - $N(\Phi^\sharp_0(\bar\rho)) = 16/225$;
  - $N(B_\rho(0)) = N((\Phi^\sharp_0)'(\rho)) = 289/202500$;
  - $\Phi^\sharp_0(r_1) = 0$ with $N((\Phi^\sharp_0)'(r_1)) = 48841/3240000$, $N(r_1) = 25$, $N(r_1 - 25) \in \{5300/13,\; 11600/13\}$, and $\{N(P(r_1)), N(Q(r_1))\} = \{1040400/169,\; 57600/169\}$.

  Thus the four roots of $\widetilde{F}_*(z)$ in $\overline{\mathbb{Q}(C)}$ split cleanly into:
  1. Simple pole $\xi_{25}$ at $z = 25$ ($\gamma = -1$, $6\gamma^2 + 6\gamma + 1 = +1$, pole residue $\lambda_{25} = -1/b \in \mathfrak{m}_v$, $\Phi^\sharp_0(25) \in \mathcal{O}_v^\times$): by (L3), $h^\sharp(\xi_{25}) = \frac{-1}{12(1/b)}(1 + o(1))$ has exact valuation $-v(1/b) < 0$.
  2. Simple pole $\xi_{\bar\rho}$ at $z = \bar\rho$ ($\gamma = 0$, pole residue $+V/b \in \mathfrak{m}_v$, $\Phi^\sharp_0(\bar\rho) \in \mathcal{O}_v^\times$): by (L3), $h^\sharp(\xi_{\bar\rho}) = \frac{1}{12(V/b)}(1 + o(1))$ has exact valuation $-v(V/b) = -(e + v(w)) < 0$.
  3. Simple regular root $z_{r_1}$ approaching $r_1$: by (L1), $v(h^\sharp(z_{r_1})) \ge 0$.
  4. Root $\xi_\rho = \rho + b_{\rm root}$ approaching $\rho$, forming a double pole $\{a, b_{\rm root}\} = \{R - \rho, \xi_\rho - \rho\}$ at $z_0 = \rho$ ($\gamma = 0$) with pole residue $V/b = B_\rho(0)\, a b_{\rm root}$ ($B_\rho(0) \in \mathcal{O}_v^\times$, $v(a) = e$, hence $v(b_{\rm root}) = v(V/b) - e = v(w) > 0$).

  Because $z_{r_1}$ has bounded jet $v(h^\sharp(z_{r_1})) \ge 0$ while $\xi_{25}$ and $\xi_{\bar\rho}$ have strictly negative jet valuations, $z_{r_1}$ **must** pair with $\xi_\rho$, forcing $h^\sharp(\xi_\rho) = h^\sharp(z_{r_1}) \in \mathcal{O}_v$, i.e. $v(h^\sharp(\xi_\rho)) \ge 0$.

  Suppose for contradiction that $v(w) > e$, i.e., $v(b_{\rm root}) > v(a) > 0$. Then $b_{\rm root}$ is the strictly deeper root of the double pole $\{a, b_{\rm root}\}$ at $\gamma = 0$. By **Lemma U1(1)** (Rescaled L3),
  $$v(h^\sharp(\xi_\rho)) = -v(V/b) = -(e + v(w)) < 0,$$
  contradicting $v(h^\sharp(\xi_\rho)) \ge 0$. Therefore $v(w) \le e = v(\pi)$, hence $v(\pi/w) = e - v(w) \ge 0$. $\square$

*(Geometric explanation of the closure: in Push-2, the sole missing dimension per geometric point on both `P=0 #28` and `Q=0 #28` was the $s^0$ residue gluing between the two `25^1 R(rho)^1 reg^1` branches, which have $v(w) = e$ [`e=1`, $\overline{\pi/w} \ne 0$] and $v(w) = \frac{1}{3}e$ [`e=3`, $\overline{\pi/w} = 0$].)*

---

## 3. Theorem PQ-b0-Close (`P=0 #24` and `Q=0 #22`: `399 -> 404/404`, `+20/20`, `open = 0`)

**Theorem 3.1.** *At both `PQ-b0` centres (`P=0 #24` and `Q=0 #22`, $b = 0$, $d = 404$), the three functions*
$$g_1 := \pi \widetilde{\vartheta}_R, \qquad g_2 := \frac{\widetilde{\mathrm{Dc}}}{\pi + \widetilde{\mathrm{Dc}}^2}, \qquad g_3 := \frac{\widetilde{g}_{\bar\rho, 1}}{\widetilde{F}_{\rm fer}' + \widetilde{g}_{\bar\rho, 1}^2}$$
*are integral for every rank-one valuation $v$ of $\overline{\mathbb{Q}(C)}$ centered at $c$. Adjoining $\{g_1, g_2, g_3\}$ to the Push-2 integral subalgebra closes both centres completely from `399/404` to **`404/404`** (`+20/20` units, `open = 0`).*

*(Field-of-definition justification: $g_1, g_2 \in \mathbb{Q}(C)$ directly, while $g_3$ is defined over the étale quadratic base extension $\mathbb{Z}_{(p)}[i]$ via $\bar\rho = \mp 6 - \rho \in \mathbb{Q}(i)$, matching Push-2's `PQ-1..PQ-11` convention. Because $p = 1{,}000{,}003 \equiv 3 \pmod 4$ and $p \nmid 2$, adjoining $i$ to $\mathbb{Z}_{(p)}$ is finite étale, so arithmetic normalization commutes with this base change [Stacks Tag `03GV`], and in the completed special local ring the simple root of $X$ lifting $\rho$ gives the coefficient-field embedding $F_2 = \mathbb{F}_{p^2}$ with prime-field rank accounting exactly for both conjugate geometric points. Moreover, replacing $\bar\rho$ by the $\mathbb{Q}(C)$-rational moving conjugate $\mp 6 - R = \bar\rho - u$ shifts $\widetilde{g}_{\bar\rho, 1}$ by $O(\pi)$, preserving the required valuation lower bounds $v(\widetilde{g}_{\bar\rho, 1}) \ge \frac12 e$ and $v(g_3) \ge 0$, every residue modulo $\mathfrak{m}_v$, and the full ambient image dimension `1,616` on both centres — though individual higher vanishing orders may shift, e.g. on `Q=0 #22` branch 2 from `ord(g_3) = 2` to `1` while keeping residue `0`.)*

### Step 0: Exact Regime Classification and Push-2 Baseline ($v(o) = v(V) \ge e$)
At $b = 0$ ($\ell = 1$), Push-1 gives $w = V/\pi \in \mathcal{O}_v$, $\widetilde{\tau}_\sigma \in \mathcal{O}_v$, $\widetilde{F}_*(z) \in \mathcal{O}_v[z]$, whence $v(V) = e + v(w) \ge e > 0$ and $o = b - V \in \mathfrak{m}_v$ ($v(o) > 0$). In $\widetilde{F}_*(z) = F_*(z)/\pi$, the terms $c_0$ and $o c_t$ are both algebraically divisible by $\pi = X(R)$ in $\mathbb{Z}[R, z]$, so $o \in \mathfrak{m}_v$ drops out identically upon reduction modulo $\mathfrak{m}_v$ (`opi_drops_out_identically = true` in `PQ_b0_exact_Qi_certs`), yielding the exact factorization:
$$\overline{\widetilde{F}_*(z)} = (z - \bar\rho)\, O(z)\, L_{\bar{w}}(z),$$
where $L_{\bar{w}}(z)$ is linear in $z$ and affine in $\bar{w}$, and $L_{\bar{w}}(25)$ is a nonzero constant independent of $\bar{w}$ ($N(L_{\bar{w}}(25)) \in \{1{,}800{,}000{,}000,\; 1{,}125{,}000{,}000\}$, both $p$-units). Hence $z = 25$ is never a root of $\overline{\widetilde{F}_*(z)}$. Moreover, if $L_{\bar{w}}(z)$ had a simple regular root $r_1 \notin \{0, 25, \infty, \rho, \bar\rho, \sigma_1, \sigma_2\}$, then $\widetilde{F}_*$ would have one bounded root ($r_1$, by L1) and three unbounded simple poles ($\xi_{\bar\rho}, \xi_{\sigma_1}, \xi_{\sigma_2}$, by L3 at $\gamma = 0$), admitting no $2+2$ pairing! (Independently, F04 Lying-Over on $A_1 \subset \widetilde{A}_c$ restricts $\bar{w}$ to the same finite set.) Thus **every** rank-one valuation $v$ centered at $c$ falls into exactly one of the **5 reduced cubic regimes** (6 exact values of $\bar{w}$):
1. **`R(rho)^1 oppPQ^1 oppPQ^1`** ($\bar{w} = 0$, $v(w) > 0$),
2. **`0^1 oppPQ^1 oppPQ^1`** ($\bar{\alpha} = 0$, $v(w) = 0$),
3. **`inf^1 oppPQ^1 oppPQ^1`** ($\bar{\alpha} = 1$, $v(w) = 0$),
4. **`oppPQ^1 oppPQ^1 rhobar^1`** ($L_{\bar{w}}(\bar\rho) = 0$, $v(w) = 0$),
5. **`oppPQ^1 oppPQ^2`** ($L_{\bar{w}}(\sigma_1) = 0$ or $L_{\bar{w}}(\sigma_2) = 0$, $v(w) = 0$).

Across all 5 regimes, frozen Push-2 **Lemma PQ-b0** (all auxiliary $\mathbb{Q}(i)$-norms re-certified in `PQ_b0_exact_Qi_certs`: $N(\varepsilon(\sigma_1) - \varepsilon(\sigma_2)) \in \{640/81,\; 16,\; 16/625,\; 640/81\}$, $\operatorname{Res}(s^2-3s+12, s+9) = 120$, $\operatorname{Res}(s^2+8s+1, 9s+1) = 10$, plus nonvanishing of $\psi$ at every simple pole and $B_{z_0}(0)$ at every double pole) establishes:
$$v(o) = v(V) = e + v(w) \ge e, \qquad v(b) \ge v(V) \ge e.$$

### Step 1: Proof of $g_1 = \pi \widetilde{\vartheta}_R \in \mathcal{O}_v$ across all 5 regimes
Since $\widetilde{F}_*(z) \in \mathcal{O}_v[z]$, $\widetilde{\tau}_\sigma \in \mathcal{O}_v$, and $R \in \mathcal{O}_v$, the numerator $\widetilde{\tau}_R^2 - \widetilde{g}_{R,2}\widetilde{\tau}_R + \widetilde{g}_{R,3}\widetilde{g}_{R,1}$ of $\widetilde{\vartheta}_R$ lies in $\mathcal{O}_v$. It therefore suffices to prove $v(\widetilde{g}_{R,4}) + v(\widetilde{g}_{R,0}) \le e$ in all 5 regimes, where $\widetilde{g}_{R,4} = \widetilde{f}_4$ and $\widetilde{g}_{R,0} = \widetilde{F}_*(R)$.

- **Regimes `0^1`, `rhobar^1`, `opp1^2`, `opp2^2`:** `PQ_b0_exact_Qi_certs` certifies $p$-unit norms for both $\overline{\widetilde{f}_4}$ ($N \in \{2.88\times 10^6, 1.8\times 10^6, 2.25\times 10^6, 3.6\times 10^6, 1.40625\times 10^6\}$) and $\overline{\widetilde{F}_*(\rho)}$ (all $p$-units). Hence $v(\widetilde{g}_{R,4}) = v(\widetilde{g}_{R,0}) = 0$, so $v(g_1) \ge e > 0$.
- **Regime `inf^1 oppPQ^1 oppPQ^1`:** `PQ_b0_exact_Qi_certs` certifies $\overline{\widetilde{F}_*(\rho)}$ is a $p$-unit ($v(\widetilde{g}_{R,0}) = 0$) and $\overline{\widetilde{f}_3}$ is a $p$-unit ($N \in \{1.8\times 10^9, 1.125\times 10^9\}$), while $\overline{\widetilde{f}_4} = 0$, so $\widetilde{F}_*(z)$ has three finite roots approaching $\bar\rho, \sigma_1, \sigma_2$ and one large root $\xi_\infty$ with $v(1/\xi_\infty) = v(\widetilde{f}_4) =: E_\infty > 0$.
  Under the coordinate change $z = 1/u$ ($\widetilde{\Phi}'(u) = -\frac{1}{u^2}\Phi'(1/u)$, $\widetilde{A}(u) = -\frac{1}{u^2}A(1/u) = u^{-1/2}(1-25u)^{-1}$), `universal_local_identities` certifies:
  1. Exact Möbius invariance $h_{\widetilde{\Phi}, \widetilde{A}}(1/\xi_\infty) = h(\xi_\infty)$;
  2. Exact pole identity $\widetilde{\Phi}'(u) = \frac{\lambda_\infty}{u} + (25 \pm 6(V - o)) + O(u)$ with $\lambda_\infty = 1 - \alpha - 2b$ and $\widetilde{f}_4 = (R - 25) O(R) \lambda_\infty$ identically. Since $(R - 25) O(R) \in \mathcal{O}_v^\times$, $v(\lambda_\infty) = v(\widetilde{f}_4) = E_\infty > 0$, while $\psi_\infty(0) \equiv 25 \pmod{\mathfrak{m}_v} \in \mathcal{O}_v^\times$ and $\gamma_\infty = -1/2$ ($6\gamma_\infty^2 + 6\gamma_\infty + 1 = -1/2 \ne 0$).
  By Lemma (L3) at $u = 0$, $h(\xi_\infty) = \frac{-1}{24\lambda_\infty}(1 + o(1))$ has exact valuation $-E_\infty$. Meanwhile, since $v(w) = 0$, the three finite roots $\xi_{\bar\rho}, \xi_{\sigma_1}, \xi_{\sigma_2}$ are simple poles ($\gamma = 0$) with residues $V, o, o$ of exact valuation $e$ and nonzero reduced phase $\psi(z) = \frac{25}{z(25-z)}$, so all three satisfy $v(h(\xi)) = -e$ by (L3). Pairing $\xi_\infty$ with any of them forces $E_\infty = e$, hence $v(\widetilde{g}_{R,4}) + v(\widetilde{g}_{R,0}) = e + 0 = e$, giving $v(g_1) \ge 0$.
- **Regime `R(rho)^1 oppPQ^1 oppPQ^1` ($\bar{w} = 0$, $v(w) > 0$):** `PQ_b0_exact_Qi_certs` certifies $N(\overline{\widetilde{f}_4}) = 2{,}250{,}000$ ($p$-unit, so $v(\widetilde{g}_{R,4}) = 0$) and $N(B_\rho(0)) \in \{1/25600, 1/10000\}$ ($p$-unit). The root $\xi_\rho = \rho + b_{\rm root}$ forms a double pole $\{a, b_{\rm root}\} = \{R - \rho, \xi_\rho - \rho\}$ at $\rho$ ($\gamma = 0$) with $V = B_\rho(0)\, a b_{\rm root}$, $v(a) = e$, $v(b_{\rm root}) = v(w) > 0$, while $\widetilde{g}_{R,0} = \widetilde{F}_*(R) = \widetilde{f}_4(R - \xi_\rho)(R - \xi_{\bar\rho})(R - \xi_{\sigma_1})(R - \xi_{\sigma_2})$ satisfies $v(\widetilde{g}_{R,0}) = v(a - b_{\rm root})$.
  Because $N(\varepsilon(\sigma_1) - \varepsilon(\sigma_2)) = 640/81$ ($p$-unit), $\{\xi_{\sigma_1}, \xi_{\sigma_2}\}$ cannot self-pair, so $\xi_\rho$ pairs with one $\xi_{\sigma_j}$, forcing $v(h(\xi_\rho)) = -v(o) = -v(V)$.
  - If $v(b_{\rm root}) < e = v(a)$, **Lemma U1(1)** gives $v(h(\xi_\rho)) > -v(V)$, contradiction.
  - If $v(b_{\rm root}) = e$ and $v(a - b_{\rm root}) = C > e$ (tight pair), **Lemma U1(2)** gives $v(h(\xi_\rho)) = e - 3C < -2e = -v(V)$, contradiction.
  Thus $v(b_{\rm root}) \ge e$ and no tight pair occurs, forcing **$v(\widetilde{g}_{R,0}) = v(a - b_{\rm root}) = e$ exactly**, so $v(\widetilde{g}_{R,4}) + v(\widetilde{g}_{R,0}) = 0 + e = e$ and $v(g_1) \ge 0$. $\square$

### Step 2: Proof of $g_2 = \widetilde{\mathrm{Dc}} / (\pi + \widetilde{\mathrm{Dc}}^2) \in \mathcal{O}_v$ across all 5 regimes
- **Regimes `R(rho)^1`, `0^1`, `inf^1`:** `PQ_b0_exact_Qi_certs` certifies $N(\overline{\widetilde{\mathrm{Dc}}})$ is a nonzero $p$-unit in all three regimes (including `inf^1`, where the three finite roots $\bar\rho, \sigma_1, \sigma_2$ are distinct and $\overline{\widetilde{f}_3} \ne 0$). Thus $v(\widetilde{\mathrm{Dc}}) = 0$, $v(\widetilde{\mathrm{Dc}}^2) = 0 < e = v(\pi)$, so $v(\pi + \widetilde{\mathrm{Dc}}^2) = 0$ and $v(g_2) = 0 \ge 0$.
- **Regime `oppPQ^1 oppPQ^1 rhobar^1`:** Here $v(w) = 0$, $v(o) = v(V) = e$, and $v(\widetilde{f}_4) = 0$ ($N(\overline{\widetilde{f}_4}) = 2{,}250{,}000$). The four roots of $\widetilde{F}_*$ are a double pole $\{x, y\}$ at $\bar\rho$ ($\gamma = 0$, $V = B_{\bar\rho}(0)\, xy$ with $N(B_{\bar\rho}(0)) \in \{1/25600, 1/10000\}$ and $v(xy) = e$) and simple poles $\xi_{\sigma_1}, \xi_{\sigma_2}$ (residue $o$, $v(o) = e$). All cross-cluster differences are units (since $\operatorname{Res}(P, Q) = 3600$ and $\operatorname{Disc}(P) = \operatorname{Disc}(Q) = -64$ are $p$-units), so $v(\widetilde{\mathrm{Dc}}) = 2v(x - y)$.
  Since $N(\varepsilon(\sigma_1) - \varepsilon(\sigma_2)) = 640/81$ ($p$-unit), $\{\xi_{\sigma_1}, \xi_{\sigma_2}\}$ cannot self-pair, forcing cross-pairing $\{x, \xi_{\sigma_1}\} \mid \{y, \xi_{\sigma_2}\}$ (up to $\sigma_1 \leftrightarrow \sigma_2$), whence $v(h(x)) = v(h(y)) = -v(o) = -e = -v(V)$.
  - If $v(x) \ne v(y)$ (say $v(x) < v(y)$), **Lemma U1(1)** yields $v(h(x)) > -v(V) = -e$, contradiction.
  - If $v(x) = v(y) = \frac{1}{2}e$ and $v(x - y) = C > \frac{1}{2}e$ (tight pair), **Lemma U1(2)** yields $v(h(x)) = \frac{1}{2}e - 3C < -e$, contradiction.
  Therefore **$v(x) = v(y) = v(x - y) = \frac{1}{2}e$ exactly**, so $v(\widetilde{\mathrm{Dc}}) = 2v(x - y) = e$ exactly. Thus $v(\widetilde{\mathrm{Dc}}^2) = 2e > e = v(\pi)$, giving $v(\pi + \widetilde{\mathrm{Dc}}^2) = e$ and $v(g_2) = e - e = 0 \ge 0$.
- **Regime `oppPQ^1 oppPQ^2`:** Here $v(w) = 0$, $v(o) = v(V) = e$, and $v(\widetilde{f}_4) = 0$ ($N(\overline{\widetilde{f}_4}) \in \{3{,}600{,}000,\; 1{,}406{,}250\}$). The four roots of $\widetilde{F}_*$ are a double pole $\{x, y\}$ at $\sigma_i$ ($\gamma = 0$, $o = B_{\sigma_i}(0)\, xy$ with $N(B_{\sigma_i}(0)) \in \{1/10000, 1/25600\}$ and $v(xy) = e$) and simple poles $\xi_{\sigma_j}, \xi_{\bar\rho}$ (residues $o, V$, both of exact valuation $e$, so $v(h(\xi_{\sigma_j})) = v(h(\xi_{\bar\rho})) = -e$). All cross-cluster differences are units, so $v(\widetilde{\mathrm{Dc}}) = 2v(x - y)$.
  - *Pairing A (within-pole $\{x, y\} \mid \{\xi_{\sigma_j}, \xi_{\bar\rho}\}$):* $h(x) = h(y)$. If $v(x) < v(y)$, **Lemma U1(1)** gives $v(h(x)) > -e = v(h(y))$, contradiction; if $v(x) = v(y) = \frac{1}{2}e$ and $v(x - y) = C > \frac{1}{2}e$, **Lemma U1(2)** gives $h(x)/h(y) \equiv -1 \pmod{\mathfrak{m}_v}$, contradiction. Hence $v(x) = v(y) = v(x - y) = \frac{1}{2}e$.
  - *Pairing B (cross-pairing $\{x, \xi_{\sigma_j}\} \mid \{y, \xi_{\bar\rho}\}$ or swapped):* Both $h(x)$ and $h(y)$ have exact valuation $-e = -v(o)$. Exactly as in `oppPQ^1 oppPQ^1 rhobar^1`, **Lemma U1(1)–(2)** exclude both $v(x) \ne v(y)$ and tight pairs, forcing $v(x) = v(y) = v(x - y) = \frac{1}{2}e$.
  Thus in both pairings $v(\widetilde{\mathrm{Dc}}) = e$ exactly, $v(\widetilde{\mathrm{Dc}}^2) = 2e > e = v(\pi)$, so $v(\pi + \widetilde{\mathrm{Dc}}^2) = e$ and $v(g_2) = 0 \ge 0$. $\square$

### Step 3: Proof of $g_3 = \widetilde{g}_{\bar\rho, 1} / (\widetilde{F}_{\rm fer}' + \widetilde{g}_{\bar\rho, 1}^2) \in \mathcal{O}_v$ across all 5 regimes
- **Regimes `R(rho)^1`, `0^1`, `inf^1`, `opp1^2`, `opp2^2`:** Because $\widetilde{\tau}_\sigma \in \mathcal{O}_v$ satisfies the monic Ferrari cubic $F_{\rm fer}(\widetilde{\tau}_\sigma) = 0$, its residue $\overline{\widetilde{\tau}_\sigma}$ is a root of $\overline{F_{\rm fer}}(\tau) = 0$. For **every** root of $\overline{F_{\rm fer}}(\tau) = 0$ across all 5 non-`rhobar^1` cases (`3` roots each for `R(rho)^1`, `0^1`, `inf^1`, and `2` distinct roots each for `opp1^2`, `opp2^2` — 13 roots per $\rho$, 52 total across all 4 native roots $\rho$), `PQ_b0_exact_Qi_certs` certifies that $\overline{\widetilde{F}_{\rm fer}' + \widetilde{g}_{\bar\rho, 1}^2}$ has a nonzero **$p$-unit** $\mathbb{Q}(i)$-norm. Therefore $v(\widetilde{F}_{\rm fer}' + \widetilde{g}_{\bar\rho, 1}^2) = 0$, and since $\widetilde{g}_{\bar\rho, 1} \in \mathcal{O}_v$, we obtain $v(g_3) = v(\widetilde{g}_{\bar\rho, 1}) \ge 0$.
- **Regime `oppPQ^1 oppPQ^1 rhobar^1`:** By Step 2, the pairing is necessarily cross-pairing $\{z_1, z_2\} \mid \{z_3, z_4\} = \{\bar\rho + x, \xi_{\sigma_1}\} \mid \{\bar\rho + y, \xi_{\sigma_2}\}$ with $v(x) = v(y) = v(x - y) = \frac{1}{2}e$ and $v(\widetilde{f}_4) = 0$.
  1. By the Ferrari derivative cross-pair identity,
     $$\widetilde{F}_{\rm fer}' = \widetilde{f}_4^2 (x - y)(\bar\rho + x - \xi_{\sigma_2})(\xi_{\sigma_1} - \bar\rho - y)(\xi_{\sigma_1} - \xi_{\sigma_2}).$$
     The factor $(x - y)$ has exact valuation $\frac{1}{2}e$, while $\widetilde{f}_4$ and the other three cross-pair differences are units ($\operatorname{Res}(P, Q) = 3600$, $\operatorname{Disc}(O) = -64$ are $p$-units). Hence **$v(\widetilde{F}_{\rm fer}') = \frac{1}{2}e$ exactly**.
  2. Expanding $\widetilde{F}_*(\bar\rho + w_{\rm loc}) = \widetilde{f}_4 (w_{\rm loc} - x)(w_{\rm loc} - y)(w_{\rm loc} + \bar\rho - \xi_{\sigma_1})(w_{\rm loc} + \bar\rho - \xi_{\sigma_2})$ gives
     $$\widetilde{g}_{\bar\rho, 1} = \widetilde{f}_4\Big(-(x + y)(\bar\rho - \xi_{\sigma_1})(\bar\rho - \xi_{\sigma_2}) + xy\big((\bar\rho - \xi_{\sigma_1}) + (\bar\rho - \xi_{\sigma_2})\big)\Big).$$
     Since $v(x) = v(y) = \frac{1}{2}e$, we have $v(x + y) \ge \frac{1}{2}e$ and $v(xy) = e > \frac{1}{2}e$, so **$v(\widetilde{g}_{\bar\rho, 1}) \ge \frac{1}{2}e$**.
  3. Consequently $v(\widetilde{g}_{\bar\rho, 1}^2) \ge e > \frac{1}{2}e = v(\widetilde{F}_{\rm fer}')$. By the strict ultrametric triangle inequality, $v(\widetilde{F}_{\rm fer}' + \widetilde{g}_{\bar\rho, 1}^2) = \frac{1}{2}e$, and therefore
     $$v(g_3) = v(\widetilde{g}_{\bar\rho, 1}) - \frac{1}{2}e \ge 0. \qquad \square$$

*(Geometric explanation of the 5-dimensional closure per geometric point: in Push-2, the exact cokernel $\widetilde{\mathcal{O}}/A_2$ on both `P=0 #24` and `Q=0 #22` consisted purely of 5 glued $s^0$ branch pairs — two pairs in `R(rho)^1 oppPQ^1 oppPQ^1` [separated by $g_1 = \pi\widetilde{\vartheta}_R$], two `e=1` vs `e=2` pairs in `oppPQ^1 oppPQ^2` Pairing A [separated by $g_2 \equiv \widetilde{\mathrm{Dc}}/\pi \pmod{\mathfrak{m}_v}$], and one pair in `oppPQ^1 oppPQ^1 rhobar^1` at $\overline{o/V} = -10$ [separated by $g_3 \equiv \widetilde{g}_{\bar\rho,1}/\widetilde{F}_{\rm fer}' \pmod{\mathfrak{m}_v}$, which takes opposite nonzero residues on the two branches].)*

---

## 4. Certified Production Results & Reproducibility

Every target centre was certified single-threaded (`flint.ctx.threads = 1`, `OPENBLAS_NUM_THREADS=1`, `python -B`) with the active **7/7** adversarial F22 negative self-test, strict `validate_branches_strict` (62/62 branches), exact Nakayama layer checks (4/4), exact branch-wise Ferrari cubic checks $F_{\rm fer}(\widetilde{\tau}_\sigma) \equiv 0 \pmod{s^{k_{\min}}}$ (62/62 branches), and exact DVR `image_rank` reproduction of frozen T5, Push-1, and Push-2 ranks:

| Centre | Stratum | `geo` | $\mu$ | Branches | `n_used` | `max_H` | T5 base | Push-1 | Push-2 | **Push-3** | **New over Push-2** | **Open** | Min Prec. Surplus |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `P=0 #28` | `PQ-inf` | 2 | 26 | 10 | 512 | 103 | 245 | 323 | 325 | **326 / 326** | **+2** | **0** | `pi/w`: `+202` |
| `Q=0 #28` | `PQ-inf` | 2 | 26 | 14 | 512 | 103 | 245 | 323 | 325 | **326 / 326** | **+2** | **0** | `pi/w`: `+202` |
| `P=0 #24` | `PQ-b0` | 2 | 28 | 19 | 256 | 65 | 316 | 395 | 399 | **404 / 404** | **+10** | **0** | `pi*thR`: `+60`, `Dc/(pi+Dc^2)`: `+58`, `grb1/(Fd+grb1^2)`: `+59` |
| `Q=0 #22` | `PQ-b0` | 2 | 28 | 19 | 256 | 65 | 316 | 395 | 399 | **404 / 404** | **+10** | **0** | `pi*thR`: `+60`, `Dc/(pi+Dc^2)`: `+58`, `grb1/(Fd+grb1^2)`: `+59` |
| **Stream 2 Total** | **4 centres** | **8 geom pts** | | **62** | | | **1,122** | **1,436** | **1,448** | **1,460 / 1,460** | **+24 / 24** | **0** | **All $\ge +58$** |

*(Note: in the total row, T5/Push-1/Push-2/Push-3 counts are per-geometric-point sums; weighted by `geo = 2`, Stream 2 advances from `2,896 / 2,920` in Push-2 to **`2,920 / 2,920`** = **`+24` new $\delta$-units**, **`0` open**.)*

### Reproduction Commands
```powershell
$env:PYTHONUTF8='1'
$env:OPENBLAS_NUM_THREADS='1'
cd push_helpers_and_scripts/p4_genus_push3_20261128
python -B p4_push3_stream2_sym.py   # ~5s  -> certs/push3_stream2_sym.json
python -B p4_push3_stream2_cert.py  # ~583s -> certs/push3_stream2_cert.json
```

### Artifact SHA-256 Digests (Hardened Revision after Codex Push-3 Audit)
- `p4_push3_stream2_sym.py`: `653ce8f0b1295a68d82959c9cc11f8a50af1fc81f1b26120c70139436564c3e3`
- `p4_push3_stream2_cert.py`: `3a7ea663c20b2e17dc8e8b8d7488591fa014f133ce600376347dd0a85e19e8e3`
- `certs/push3_stream2_sym.json`: `be0006ec18f067b536655c1b33dc94f86e6d32abad48548680fec0b1c33b85e0`
- `certs/push3_stream2_cert.json`: `6663a1a4383e1dad3f12126ad955b29f146ded8669a6353f05a12e24ec9411be`
