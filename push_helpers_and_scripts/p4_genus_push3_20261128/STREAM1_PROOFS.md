# Paper 4 Exact Genus Push-3 — Stream 1 Mathematical Proofs & Certificates

**Scope (Stream 1 of Push-3):** The two double-double pole strata remaining open after Push-2 (`22` of the final `46` open $\delta$-units across `4` singular closed centres):
1. **`PQ22R1` (`other_122`, 2 centres: `h = [818182, 1]` $P$ and `h = [857149, 1]` $Q$, $d = 61$):** `56/61` → **`61/61`** (**`+10 / 10`**, **`open = 0`**) — completely closes the entire `other_122` stratum (`0` open units across all 122 centres!).
2. **`PQ-11` (`PQ = 0`, 2 centres: `P = 0 #25` and `Q = 0 #23`, $d = 180$):** `177/180` → **`180/180`** (**`+12 / 12`**, **`open = 0`**).

**Total Stream 1 Certified Gain over Push-2:** **`+22 / 22`** disjoint $\delta$-units (**`0` open** on all 4 Stream 1 centres).

**Frozen read-only upstream baselines:** `T5` (`300,503`), `Push-1` (`302,117`), `Push-2` (`302,863 / 302,909`; historical Codex audit receipt `AUDIT_CODEX_P4_PUSH2.md` recorded `a970453c…`, and Push-3 pins the subsequent hardened Push-2 master `P4_PUSH2_MASTER_CERT.json` SHA-256 `a7301383bffcd212c7daaf9a0fbae85d4e4708d5ff3316c60d6dd2ea5ac73260` verified by `verify_p4_push2.py`). All computations run single-threaded (`flint.ctx.threads = 1`) over $\mathbb{F}_p$ ($p = 1{,}000{,}003$) using the hardened rescaling-invariant and centering-checked `validate_branches_strict` (`8/8` active adversarial F22 self-tests, Nakayama layer check, Hensel-capped precision `n - H`).

---

## 1. Theorem `PQ22-TightTight` — Complete Closure of `PQ22R1` (`+10 / 10`, `61/61`, `open = 0`)

### 1.1 Setup & Exclusion of Non-Tight-Tight Tight Pairs
At each of the two `PQ22R1` closed points (`h = [818182, 1]` with vanishing quadratic $X = P$, rational coordinates $r_0 = 25/11$, $b_0 = 3/16$; and `h = [857149, 1]` with $X = Q$, $r_0 = -25/7$, $b_0 = -3/10$), let $v$ be **any** rank-one valuation (discrete or non-discrete) on $\overline{\mathbb{Q}(C)}$ centered at the closed point, with valuation ring $\mathcal{O}_v$ and maximal ideal $\mathfrak{m}_v$. The four roots of $F_*(z)$ consist of a double pole cluster $\{x_1, x_2\}$ at $\rho$ and a double pole cluster $\{y_1, y_2\}$ at $\bar\rho$ ($\gamma = 0$), sharing the exact native pole residue
$$V = \operatorname{Res}_{z=\rho} \Phi'(z) = \operatorname{Res}_{z=\bar\rho} \Phi'(z) \in \mathfrak{m}_v \setminus \{0\}.$$
By cleared-denominator (L4) at $\gamma = 0$:
- A tight pair $\{x_1, x_2\}$ ($v(x_1 - \rho) = v(x_2 - \rho) = E = \frac12 v(V)$, $v(x_1 - x_2) = C > E$) has **opposite** leading initials of exact valuation $E - 3C < -2E = -v(V)$.
- Hence **within-pole pairing** $h(x_1) = h(x_2)$ is impossible in a tight pair (opposite initials).
- **Tight-separated cross-pairing** ($C > E$ at $\rho$, separated equal or unequal depth at $\bar\rho$) is impossible because $v(h(x_1)) = E - 3C < -v(V)$, whereas at a non-tight pair $\{y_1, y_2\}$ both $v(h(y_1)), v(h(y_2)) \ge -v(V)$.

The sole remaining obstruction left open by Push-2 was **tight-tight cross-pairing**, where BOTH poles carry tight pairs simultaneously:
$$x_{1,2} = \rho + x_0(1 \pm t), \qquad y_{1,2} = \bar\rho + y_0(1 \pm s), \qquad v(x_0) = v(y_0) = \tfrac12 v(V) > 0,\quad v(t) > 0,\ v(s) > 0,$$
with $h(x_1) = h(y_1)$ and $h(x_2) = h(y_2)$ (up to swapping $y_1 \leftrightarrow y_2$).

### 1.2 Theorem `PQ22-TightTight` (Exact Rational-Function Exclusion)
**Theorem.** *Tight-tight cross-pairing is impossible for every rank-one valuation $v$ (discrete or non-discrete) centered at either `PQ22R1` closed point.*

**Proof.** Near $z = \rho$ ($w = z - \rho$), write the exact rational phase derivative as
$$\Phi'(\rho + w) = \frac{(w - x_0(1+t))(w - x_0(1-t))}{w} \, B_\rho^{\rm true}(w), \qquad B_\rho^{\rm true}(w) := \frac{\zeta}{k_R}\cdot \frac{(\rho + w - R)(\rho + w - y_1)(\rho + w - y_2)}{(\rho + w)(25 - \rho - w)(\rho + w - \bar\rho) O(\rho + w)}.$$
All poles of $B_\rho^{\rm true}(w)$ lie at units in $\mathcal{O}_v^\times$, so $B_\rho^{\rm true}(w)$ belongs to the local rational ring $\mathcal{O}_v[w]_{(\mathfrak{m}_v, w)}$ (polynomials over $\mathcal{O}_v$ localized at denominators with unit constant term in $\mathcal{O}_v^\times$) regardless of the relative valuations of $R - r_0$, $x_0$, $y_0$, $t$, and $s$. Modulo $\mathfrak{m}_v$, $R \equiv r_0$ and $y_1 \equiv y_2 \equiv \bar\rho$, so $\Phi'(\rho + w) \equiv w B_\rho^{\rm true}(w) \equiv \Phi'_0(\rho + w)$ where $\Phi'_0(z) = \frac{\alpha}{z} + \frac{1}{25-z} + b_0 \frac{O'(z)}{O(z)}$ is the exact closed-point reduced phase (which vanishes simply at $\rho, \bar\rho, r_0$). Hence:
$$B_0^{\rm true} := B_\rho^{\rm true}(0) \equiv \Phi''_0(\rho) \in \mathcal{O}_v^\times, \qquad \frac{B_1^{\rm true}}{B_0^{\rm true}} := \frac{(B_\rho^{\rm true})'(0)}{B_\rho^{\rm true}(0)} \equiv \frac{\Phi'''_0(\rho)}{2\Phi''_0(\rho)} \pmod{\mathfrak{m}_v},$$
and identically at $\bar\rho$ with $C_0^{\rm true} \equiv \Phi''_0(\bar\rho)$, $C_1^{\rm true}/C_0^{\rm true} \equiv \frac{\Phi'''_0(\bar\rho)}{2\Phi''_0(\bar\rho)} \pmod{\mathfrak{m}_v}$. Since $V = B_0^{\rm true} x_0^2(1-t^2) = C_0^{\rm true} y_0^2(1-s^2)$ exactly, we have
$$\left(\frac{y_0}{x_0}\right)^2 = \frac{B_0^{\rm true}(1-t^2)}{C_0^{\rm true}(1-s^2)} \equiv \frac{\Phi''_0(\rho)}{\Phi''_0(\bar\rho)} \pmod{\mathfrak{m}_v}.$$

1. **Cleared-denominator regularity in $\mathscr{R} := \mathcal{O}_v[x_0, t]_{(\mathfrak{m}_v, x_0, t)}$ (`certs/push3_stream1_sym.json`):**
   Setting $w = x_0 u$, exact differentiation gives $\Phi_2(x_0(1\pm t)) = \frac{\pm 2 t}{1 \pm t} B_\rho^{\rm true}(x_0(1\pm t))$. Clearing all powers of $(1\pm t)$ and $(B_\rho^{\rm true})^3$ yields a common denominator
   $$D_{\rm unit}(x_0, t) = 192(1 - t^2)^2\, B_\rho^{\rm true}(x_0(1+t))^3\, B_\rho^{\rm true}(x_0(1-t))^3 \in \mathscr{R}^\times, \qquad D_{\rm unit}(0, 0) = 192 (B_0^{\rm true})^6 \in \mathcal{O}_v^\times,$$
   (and all denominators internal to $B_\rho^{\rm true}$ and the logarithmic amplitude derivatives also have unit constant terms in $\mathcal{O}_v^\times$), such that $t^3 V (h(x_1) - h(x_2)) = D_{\rm num}(x_0, t) / D_{\rm unit}(x_0, t)$ and $t^3 V(h(x_1) + h(x_2)) = t A_{\rm num}(x_0, t) / D_{\rm unit}(x_0, t)$ (exact divisibility by $t$ certified in SymPy, cancelling the $t^{-3}$ pole identically!). Thus both
   $$A(x_0, t) := t^2 V\big(h(x_1) + h(x_2)\big) = \frac{A_{\rm num}(x_0, t)}{D_{\rm unit}(x_0, t)}, \qquad D(x_0, t) := t^3 V\big(h(x_1) - h(x_2)\big) = \frac{D_{\rm num}(x_0, t)}{D_{\rm unit}(x_0, t)}$$
   are **exact even-in-$t$ rational elements of $\mathscr{R} = \mathcal{O}_v[x_0, t]_{(\mathfrak{m}_v, x_0, t)}$** (hence evaluate into $\mathcal{O}_v$ for all $x_0, t \in \mathfrak{m}_v$ with no completeness or infinite-series assumption!), with exact $x_0 = 0$ specializations:
   $$A(0, t) = \frac{1}{4} - \frac{1}{6} t^2, \qquad D(0, t) = \frac{3t^2 - 5}{24}, \qquad D_{\rm num}(0, 0) = -40 (B_0^{\rm true})^6 \in \mathcal{O}_v^\times.$$

2. **Exact difference $s^2 - t^2$:**
   Write $A(x_0, t) = \frac14 - \frac16 t^2 + x_0 R_1(x_0, t)$ with $R_1 \in \mathscr{R} \subset \mathcal{O}_v$ (evaluated at $x_0, t \in \mathfrak{m}_v$), and similarly $A'(y_0, s) = \frac14 - \frac16 s^2 + y_0 R_1'(y_0, s)$ at $\bar\rho$. Equating $V(h(x_1)+h(x_2)) = V(h(y_1)+h(y_2))$ gives $\frac{A(x_0, t)}{t^2} = \frac{A'(y_0, s)}{s^2}$. The constant $-\frac16$ **cancels identically**, leaving
   $$\frac{1}{4 t^2} - \frac{1}{4 s^2} = \frac{y_0 R_1'(y_0, s)}{s^2} - \frac{x_0 R_1(x_0, t)}{t^2}.$$
   Comparing valuations immediately forces $v(s) = v(t)$; multiplying by $4 t^2 s^2$ yields
   $$s^2 - t^2 = 4 t^2 y_0 R_1'(y_0, s) - 4 s^2 x_0 R_1(x_0, t) \implies v(s^2 - t^2) \ge v(x_0) + 2 v(t) > v(x_0)$$
   uniformly for **every** $v(t) > 0$!

3. **Exact invariant $\mathcal{I}(x_0, t)$ and contradiction:**
   Because $D(x_0, t) \in \mathscr{R}^\times$, the rational invariant
   $$\mathcal{I}(x_0, t) := \frac{25}{9} \cdot \frac{\big[V(h(x_1) + h(x_2))\big]^3}{\big[V(h(x_1) - h(x_2))\big]^2} = \frac{25}{9} \cdot \frac{A(x_0, t)^3}{D(x_0, t)^2} \in \mathscr{R}$$
   is invariant under swapping $y_1 \leftrightarrow y_2$ and decomposes algebraically in $\mathscr{R} = \mathcal{O}_v[x_0, t]_{(\mathfrak{m}_v, x_0, t)}$ as
   $$\mathcal{I}(x_0, t) = \mathcal{I}_0(t^2) + x_0 I_1(t^2) + x_0^2 R_2(x_0, t), \qquad \mathcal{I}_0(u) = \frac{25(3 - 2u)^3}{27(5 - 3u)^2},$$
   with $I_1(u) \in \mathcal{O}_v[u]_{(\mathfrak{m}_v, u)}$, $R_2 \in \mathscr{R}$, and SymPy-certified constant term (independent of $B_2, B_3, a_1, a_2$!):
   $$I_1(0) = \kappa^{\rm true}(\rho) := 6 a_0(\rho) - 4 \frac{B_1^{\rm true}}{B_0^{\rm true}} \equiv 6 a_0(\rho) - 2 \frac{\Phi'''_0(\rho)}{\Phi''_0(\rho)} =: \kappa(\rho) \pmod{\mathfrak{m}_v},$$
   where $a_0(z) = -\frac{1}{2z} + \frac{1}{25 - z}$. Equating $\mathcal{I}(x_0, t) = \mathcal{I}'(y_0, s)$ gives
   $$\big(\mathcal{I}_0(t^2) - \mathcal{I}_0(s^2)\big) + x_0\big(\kappa^{\rm true}(\rho) + t^2 \widetilde{I}_1(t^2)\big) - y_0\big(\kappa^{\rm true}(\bar\rho) + s^2 \widetilde{I}_1'(s^2)\big) + x_0^2 R_2 - y_0^2 R_2' = 0.$$
   Since $\mathcal{I}_0(t^2) - \mathcal{I}_0(s^2) \in (t^2 - s^2)\mathcal{O}_v$ has valuation $\ge v(x_0) + 2v(t) > v(x_0)$, and all $x_0 t^2$, $y_0 s^2$, $x_0^2$, $y_0^2$ terms also have valuation strictly $> v(x_0)$, dividing by $x_0$ and reducing modulo $\mathfrak{m}_v$ forces
   $$\kappa(\rho) - \frac{y_0}{x_0} \kappa(\bar\rho) \equiv 0 \pmod{\mathfrak{m}_v} \implies \frac{\kappa(\rho)^2}{\Phi''_0(\rho)} - \frac{\kappa(\bar\rho)^2}{\Phi''_0(\bar\rho)} \equiv 0 \pmod{\mathfrak{m}_v}.$$
   Direct dual certification in **both** $\mathbb{Q}(i)$ (exact characteristic 0) and $\mathbb{F}_p[\rho]/(X(\rho))$ (`certs/push3_stream1_sym.json`) yields:
   - **`h = [818182, 1]` ($X = P$, $r_0 = 25/11$, $b_0 = 3/16$):**
     $$\frac{\kappa(\rho)^2}{\Phi''_0(\rho)} - \frac{\kappa(\bar\rho)^2}{\Phi''_0(\bar\rho)} = \frac{24{,}356{,}988\,i}{148{,}877} \equiv 108{,}782\,\rho + 326{,}346 \not\equiv 0 \pmod{p}$$
     (exact $\mathbb{Q}(i)$-norm $593{,}262{,}864{,}432{,}144 / 22{,}164{,}361{,}129$, a $p$-unit!).
   - **`h = [857149, 1]` ($X = Q$, $r_0 = -25/7$, $b_0 = -3/10$):**
     $$\frac{\kappa(\rho)^2}{\Phi''_0(\rho)} - \frac{\kappa(\bar\rho)^2}{\Phi''_0(\bar\rho)} = \frac{3{,}322{,}863\,i}{97{,}556} \equiv 561{,}070\,\rho + 316{,}796 \not\equiv 0 \pmod{p}$$
     (exact $\mathbb{Q}(i)$-norm $11{,}041{,}418{,}516{,}769 / 9{,}517{,}173{,}136$, a $p$-unit!).

   Contradiction! Thus tight-tight cross-pairing is impossible. $\square$

### 1.3 All-Valuation Integrality of the 3 New `Dc`-Denominated Generators on `PQ22R1`
With all tight pairs excluded, every rank-one valuation centered at either `PQ22R1` closed point lies in one of three separated regimes (normalizing $v(V) = 1$, and writing $a = \min(v(x_i - \rho)) = \min(v(y_i - \bar\rho))$ via Push-2's rescaled L3 + certified $h_{\rm const}(\rho) \ne h_{\rm const}(\bar\rho)$):
- **Within-pole separated:** $a = \frac12$, $v(\mathrm{Dc}) = 2$, $v(F'_{\rm fer}) = 0$, $v(a_1) \ge \frac12$, $v(t_{\rm in}) \ge \frac12$ (since $t_{\rm in} = \tau_\sigma + 14\zeta = \zeta((x_1 x_2 - \rho^2) + (y_1 y_2 - \bar\rho^2))$ has every term of valuation $\ge a = \frac12$).
- **Cross-pairing equal-depth separated:** $a = \frac12$, $v(\mathrm{Dc}) = 2$, $v(F'_{\rm fer}) = 1$, $v(a_1) \ge \frac12$, $v(t_{\rm in}) = 0$.
- **Cross-pairing unequal-depth ($a \in [\frac14, \frac12)$):** $v(\mathrm{Dc}) = 4a$, $v(F'_{\rm fer}) = 2a$, $v(a_1) \ge a$, $v(t_{\rm in}) = 0$.

Notice $v(\mathrm{Dc}) = 4a \in [1, 2]$ **exactly** with zero cancellation across all three regimes! Hence all **3** new Push-3 generators have unconditionally nonnegative valuation in every rank-one valuation:

| New Push-3 Generator | Within-pole ($a=\frac12$) | Cross equal-sep ($a=\frac12$) | Cross unequal ($a \in [\frac14, \frac12)$) | Min bound |
|---|---:|---:|---:|---:|
| `V^2 / Dc` | $2 - 2 = 0$ | $2 - 2 = 0$ | $2 - 4a \in (0, 1]$ | $\ge 0$ |
| `a1^4 / Dc` | $\ge 2 - 2 = 0$ | $\ge 2 - 2 = 0$ | $\ge 4a - 4a = 0$ | $\ge 0$ |
| `V * Fd * t_in^2 / Dc` | $\ge 1 + 0 + 1 - 2 = 0$ | $1 + 1 + 0 - 2 = 0$ | $1 + 2a + 0 - 4a = 1 - 2a \in (0, \frac12]$ | $\ge 0$ |

Adjoining these 3 generators to Push-2's 16 generators advances **both** `PQ22R1` centres from `56/61` to **`61/61`** (`+5` each = **`+10/10`**, `open = 0`), with **100% dual Weierstrass (`span_gain_lazy`) == DVR (`image_rank`) match (`61 == 61`)** and Hensel-capped precision `n_hensel - H`. $\square$

---

## 2. Theorem `PQ-11-Close` — Complete Closure of `PQ = 0`, $d = 180$ (`+12 / 12`, `180/180`, `open = 0`)

### 2.1 Exact Valuation Bounds Across All 5 Discrete Profiles
At both `PQ-11` centres (`P = 0 #25` and `Q = 0 #23`, $d = 180$, $\overline{F/\pi} = \rho^2 \bar\rho^2 \mathrm{reg}^1$), Push-2 (independently certified in `AUDIT_CODEX_P4_PUSH2.md`) already proved that every rank-one valuation $v$ (normalizing $v(\pi) = e > 0$) falls into **exactly 5 discrete valuation profiles** `(1a)`, `(1b)`, `(2a)`, `(2b-i)`, `(2b-ii)`, with no tight pairs at either $\rho$ or $\bar\rho$.

Recall the four roots of the rescaled quartic $\widetilde{F}_*(z) = F_*(z)/\pi$ are $\xi_1 = \rho + a$ (paired with $R = \rho + b$, $v(b) = e$, $v(a) = v(w)$, $v(V) = e + v(w)$), $\xi_2 = \bar\rho + x$, $\xi_3 = \bar\rho + y$ ($0 < v(x) \le v(y)$, $v(x) + v(y) = v(V)$), and $\xi_4 = r_1 + O(\mathfrak{m}_v)$ (distinct regular root):
1. **Numerator bound on $\widetilde{g}_{\bar\rho, 1}$:** Writing $\widetilde{F}_*(\bar\rho + u) = (u - x)(u - y)(U_0 + U_1 u + U_2 u^2)$ with $U_0 \in \mathcal{O}_v^\times$, we have $\widetilde{g}_{\bar\rho, 1} = -(x + y) U_0 + x y U_1$, whence **$v(\widetilde{g}_{\bar\rho, 1}) \ge v(x)$ unconditionally** (any cancellation between $x$ and $y$ only increases the numerator valuation!).
2. **Exact zero-cancellation denominators $\widetilde{g}_{R, 0}$, $\mathrm{Dc}$, $\pi$:**
   - $\widetilde{g}_{R, 0} = \widetilde{F}_*(R) = (b - a) \cdot (\text{unit})$, and non-tightness at $\rho$ forces $v(\widetilde{g}_{R, 0}) = \min(e, v(w))$ **exactly** in every profile.
   - $\mathrm{Dc} = \operatorname{Disc}(\widetilde{F}_*) = (x - y)^2 \cdot (\text{unit})$, and non-tightness at $\bar\rho$ forces $v(\mathrm{Dc}) = 2 v(x)$ **exactly** in every profile.
   - $v(\pi) = e$ **exactly** in every profile.

Therefore, the **2** elementary monomial ratios
$$X_1 := \frac{\widetilde{g}_{\bar\rho, 1} \cdot V}{\widetilde{g}_{R, 0} \cdot \mathrm{Dc}}, \qquad X_2 := \frac{\widetilde{g}_{\bar\rho, 1} \cdot w}{\pi}$$
satisfy the exact valuation lower bounds (normalized by $e = v(\pi)$):

| Profile | $v(w)/e$ | $v(V)/e$ | $v(x)/e \le v(\widetilde{g}_{\bar\rho,1})/e$ | $v(\widetilde{g}_{R,0})/e$ | $v(\mathrm{Dc})/e$ | $v(X_1)/e$ | $v(X_2)/e$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `(1a)` | $1$ | $2$ | $\ge 1$ | $= 1$ | $= 2$ | $\ge 0$ | $\ge 1$ |
| `(1b)` | $1/3$ | $4/3$ | $\ge 2/3$ | $= 1/3$ | $= 4/3$ | $\ge 1/3$ | $\ge 0$ |
| `(2a)` | $1$ | $2$ | $\ge 1$ | $= 1$ | $= 2$ | $\ge 0$ | $\ge 1$ |
| `(2b-i)` | $1$ | $2$ | $\ge 1/2$ | $= 1$ | $= 1$ | $\ge 1/2$ | $\ge 1/2$ |
| `(2b-ii)` | $3$ | $4$ | $\ge 1$ | $= 1$ | $= 2$ | $\ge 2$ | $\ge 3$ |

Every entry is $\ge 0$ across all 5 profiles and all rank-one valuations (discrete or non-discrete)! Geometrically, Push-2's `grb1^2 / Dc` fixed $\widetilde{g}_{\bar\rho, 1}$ only up to sign on the two conjugate roots of $s^2 + 8s + 1 = 0$ inside profiles `(1a)` and `(1b)`; adjoining $X_1$ (a unit of opposite sign on the two `(1a)` branches at $s^0$ and linear at $s^1$ on `(1b)`) advances `177 -> 179/180`, and adjoining $X_2$ (a unit of opposite sign on `(1b)` at $s^0$) completes **`179 -> 180/180`** (`720/720` full normalization on both `P = 0 #25` and `Q = 0 #23`, `+6` each = **`+12/12`**, `open = 0`), confirmed independently by both `image_rank` and sequential single-generator `independent_closure_rank`. $\square$

---

## 3. Summary Table, Reproduction & SHA-256 Digests

| Stratum / Centre | Push-2 | Push-3 | New over Push-2 | Open After | Independent Cross-Check |
|---|---:|---:|---:|---:|---|
| `PQ22R1` (`h=[818182, 1]`, $P$, $d=61$, `geo=1`) | 56 / 61 | **61 / 61** | **+5** | **0** | Dual Weierstrass == DVR (`61 == 61`) + Nakayama + F22 |
| `PQ22R1` (`h=[857149, 1]`, $Q$, $d=61$, `geo=1`) | 56 / 61 | **61 / 61** | **+5** | **0** | Dual Weierstrass == DVR (`61 == 61`) + Nakayama + F22 |
| `PQ-11` (`P = 0 #25`, $d=180$, `geo=2`) | 177 / 180 | **180 / 180** | **+6** | **0** | Primary DVR == Independent Closure (`720/720`) + Nakayama + F22 |
| `PQ-11` (`Q = 0 #23`, $d=180$, `geo=2`) | 177 / 180 | **180 / 180** | **+6** | **0** | Primary DVR == Independent Closure (`720/720`) + Nakayama + F22 |
| **Stream 1 Total (4 centres)** | **Open: 22** | **100% Closed** | **+22 / 22** | **0** | **All 4/4 centres 100% dual-verified** |

### Reproduction Commands (Single-Threaded FLINT)
```powershell
$env:PYTHONUTF8='1'
$env:OPENBLAS_NUM_THREADS='1'
python -B p4_push3_stream1_sym.py     # Writes certs/push3_stream1_sym.json
python -B p4_push3_stream1_cert.py    # Writes certs/push3_stream1_cert.json
```

### SHA-256 Digests (Hardened Revision after Codex Push-3 Audit)
- `p4_push3_stream1_sym.py`: `80412bbe1d37c226970bd0a56f82aabce2f5ffcab6ab76c900e3a76f04952047`
- `p4_push3_stream1_cert.py`: `233acaa5fee7c48bac6cda241a95b3b3a9f87f4a12a456ba5ab7c5bfbb9c88d4`
- `certs/push3_stream1_sym.json`: `1b69dcc629340b1bfb2c4d7d31683033efdcb24abc1776ad27d36e9c6964b57b`
- `certs/push3_stream1_cert.json`: `12e7d6eb28925ff52f6447949dee0d68dfbb0ef1b29e12fc69aaf64dcda5ec19`
