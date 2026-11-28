# Paper 4 Exact Genus Push-2 — Mathematical Proofs & Certified Results

**Working directory:** `push_helpers_and_scripts/p4_genus_push2_20261128/`  
**Independent Codex Audit Status:** `AUDIT_CODEX_P4_PUSH2.md` (`PASS_WITH_CAVEATS` — independently certified ALL `+746` new $\delta$-units, all 19/19 lemmas, all 287/287 production branch orbits modulo uniformizer rescaling & Frobenius, and all 20 PQ + 28 `other_122` Weierstrass/DVR ranks; all 5 code/prose caveats identified in that audit are remediated in this hardened revision).  
**Frozen read-only upstream baselines:**
- Paper 4 v1.0.0 (`paper4_exact_genus_6631_20261126`): `292,970 / 302,909` (`96.72%`, $6{,}631 \le g(C) \le 16{,}570$).
- `T5` Codex-audited (`T5_master_certificate.json`): `300,503 / 302,909` (`99.21%`, $6{,}631 \le g(C) \le 9{,}037$).
- `Push-1` Codex-audited (`P4_PUSH_MASTER_CERT.json`): `302,117 / 302,909` (`99.74%`, $6{,}631 \le g(C) \le 7{,}423$, `792` open).

**Epistemic & verification standard (`AUDIT_CODEX_P4_PUSH.md` & `AUDIT_CODEX_P4_PUSH2.md` rigor):**
1. Every credited new unit rests on an **all-valuation integrality proof** over $\overline{\mathbb{Q}(C)}$ (including non-discrete rank-one valuations) with every polynomial identity, resultant, $\mathbb{F}_p$-Gröbner basis ($p = 1{,}000{,}003$), and closed-point inequality machine-certified in `certs/push2_symbolic_certs.json` (zero special-branch `F04` shortcuts for integrality).
2. Every targeted closed point (`58` `PQ = 0` + `28` `other_122` = `86` closed centres, `287` branch records) passes **strict hardened F22 branch certification (`validate_branches_strict`)**: pure-monomial uniformizer $u(s) = c s^q$, exact residual $E(u(s), y(s)) \equiv 0 \pmod{s^n}$, strict Hensel margin $n > 2H + 1$, **primitive ramification** $\gcd(\{q_{\rm tot}\} \cup \{0 < i < n-H : y_i \ne 0\}) = 1$, **uniformizer-rescaling-invariant Bézout normalization**, canonical FLINT modulus + faithful $F_2$-embedding + **full residue-field orbit degree** $[F:F_2]$ (rejecting artificial field inflation), **pairwise distinct orbits modulo uniformizer rescaling and $F_2$-conjugation** at common cutoff $\min(n-H_a, n-H_b)$, exact degree exhaustion $\sum q_i \deg F_i = \mu \deg F_2$, **Nakayama layer verification** ($\dim(\mathrm{im}\,A_{\rm plus}) - \dim(\mathrm{im}\,A) = \mu \deg F_2$), plus active **7-case adversarial F22 negative self-tests** directly exercising `validate_branches_strict` (including Codex's uniformizer-rescaling counterexample $E = (y^2-u)(y^2-4u)$ with $(s^2, s)$ vs $(s^2, -s)$ and artificial residue-field inflation).
3. Every local algebra rank is independently cross-checked: **28/28** `other_122` centres match 100% between T5's hardened Weierstrass engine (`p4_alg.span_gain_lazy`) and independent truncated-branch DVR `image_rank` (with numerator precision strictly capped at the Hensel-certified $\min(n-H, e_i n_{\rm el})$), and **20/20** `PQ = 0` representatives (all 10 finite Push-2 lemmas `PQ-1`–`PQ-10` on both $P=0$ and $Q=0$) match 100% between DVR and Weierstrass.
4. All computations run single-threaded (`flint.ctx.threads = 1`) and verify strictly read-only via `verify_p4_push2.py` with full SHA-256 inventory pinning, complete distinct index-set matching, independent per-rule gain reconciliation, and complete master enclosure pinning.

---

## 1. Executive Summary

| Milestone | Proved $\delta$-units | Open $\delta$-units | Proved % | Certified Genus Enclosure |
|---|---:|---:|---:|---|
| Paper 4 v1.0.0 (`26 Nov`) | 292,970 / 302,909 | 9,939 | 96.720 % | $6{,}631 \le g(C) \le 16{,}570$ |
| `P4-06` baseline (`27 Nov`) | 296,631 / 302,909 | 6,278 | 97.927 % | $6{,}631 \le g(C) \le 12{,}909$ |
| `T5` Codex-audited (`28 Nov`) | 300,503 / 302,909 | 2,406 | 99.206 % | $6{,}631 \le g(C) \le 9{,}037$ |
| `Push-1` Codex-audited (`28 Nov`) | 302,117 / 302,909 | 792 | 99.739 % | $6{,}631 \le g(C) \le 7{,}423$ |
| **Push-2 (`28 Nov`, this work)** | **302,863 / 302,909** | **46** | **99.985 %** | **$6{,}631 \le g(C) \le 6{,}677$** |

Push-2 closes **`+746` of the `792` remaining open units** (`94.19%` of the remaining gap), slashing the upper genus bound by `746` from $7{,}423$ to **$6{,}677$** — leaving only **46** open units across the entire curve (distributed over just **8** singular closed centres: 2 each at `PQ=0 d=404`, `PQ=0 d=180`, `PQ=0 d=326`, and `other_122 PQ^2 PQ^2 R^1`).

### Exact Disjoint Breakdown of the `+746` New Units over Push-1 (`certs/P4_PUSH2_MASTER_CERT.json`)

| Stratum / Lemma | Reduced Configuration / Scope | Centres | Open after Push-1 | Push-2 Proved | Still Open |
|---|---|---:|---:|---:|---:|
| **`PQ = 0` (`certs/push2_pq_dvr_cert.json`)** | *(rescaled quartic $\widetilde{F}_* = F_*/\pi$, resp. $F_*/(b\pi)$)* | | | | |
| `PQ-1` ($d=66$) | $\rho^3 \bar\rho^1 \mathrm{reg}^1$ | 2 | 112 | **+112** | **0** |
| `PQ-2` ($d=36$) | $\rho^2 \bar\rho^1 \mathrm{reg}^2$ | 4 | 96 | **+96** | **0** |
| `PQ-3` ($d=63$) | $\rho^1 \bar\rho^3 \mathrm{reg}^1$ (`P3` at $\gamma=0$) | 2 | 60 | **+60** | **0** |
| `PQ-4` ($d=20$) | $\rho^1 \bar\rho^1 \mathrm{reg}^3$ (`P1R3` at $\gamma=0$) | 6 | 48 | **+48** | **0** |
| `PQ-5` ($d=6$) | $\rho^1 \bar\rho^2 \mathrm{reg}^2$ (`P2reg2` at $\gamma=0$) | 4 | 16 | **+16** | **0** |
| `PQ-6` ($d=1$) | $\rho^2 \bar\rho^1 \mathrm{reg}^1 \mathrm{reg}^1$ | 6 | 32 | **+32** | **0** |
| `PQ-7` ($d=1$) | $\rho^1 \bar\rho^2 \mathrm{reg}^1 \mathrm{reg}^1$ (`RB` at $\gamma=0$) | 6 | 32 | **+32** | **0** |
| `PQ-8` ($d=2$) | $\rho^1 \bar\rho^1 \{0,\infty\}^2 \mathrm{reg}^1$ (`RE`) | 4 | 8 | **+8** | **0** |
| `PQ-9` ($d=1$) | $\rho^2 \bar\rho^1 \{0,\infty\}^1 \mathrm{reg}^1$ (`L4-Const`) | 4 | 8 | **+8** | **0** |
| `PQ-10` ($d=2$) | $\rho^1 \bar\rho^2 \{0,\infty\}^1 \mathrm{reg}^1$ (`L4-Const`) | 4 | 8 | **+8** | **0** |
| `PQ-11` ($d=180$) | $\rho^2 \bar\rho^2 \mathrm{reg}^1$ (`L4-Const` + rescaled `L3`) | 2 | 156 | **+144** | **12** |
| `PQ-b0` ($d=404$) | $b = 0$: $v(o) = v(V) \ge e$ across all 5 cubic types | 2 | 36 | **+16** | **20** |
| `PQ-inf` ($d=326$) | $b = \infty$: $v(1/b) = v(V/b) \ge e$ across all 6 cubic types | 2 | 12 | **+8** | **4** |
| *(Already closed on `PQ = 0`)* | `R0` (2) + `PQ-All` closed $d=1$ (8) | 10 | 0 | 0 | 0 |
| **`PQ = 0` Subtotal** | | **58** | **624** | **+588** | **36** |
| **`other_122` (`certs/push2_other122_cert.json`)** | *(all 28 centres dual Weierstrass == DVR matched)* | | | | |
| `PQ12R2` | `PQ^1 PQ^2 R^2` | 4 | 72 | **+72** | **0** |
| `PQ22R1` | `PQ^2 PQ^2 R^1 \| PQ^2(d2) R^1` (tight-tight-safe) | 2 | 32 | **+22** | **10** |
| `P1PQ12R1` | `{0,25,inf}^1 PQ^1 PQ^2 R^1` | 6 | 24 | **+24** | **0** |
| `PQ11P2` | `{0,25,inf}^2 PQ^1(d2) R^1` / `25^2 PQ^1 PQ^1 R^1` | 6 | 18 | **+18** | **0** |
| `P2reg2_close` | `{0,25,inf}^2 R^1 reg^2` (incremental `5 -> 6/6`) | 8 | 12 | **+12** | **0** |
| `Mix25R3` | `25^1 R^1 reg^3 \| 25^1 R^3 reg^1` | 2 | 10 | **+10** | **0** |
| **`other_122` Subtotal** | | **28** | **168** | **+158** | **10** |
| **Grand Total Push-2** | **86 centres certified (76 positive new gain)** | **86** | **792** | **+746** | **46** |

---

## 2. Two Foundational Local Asymptotic Lemmas (`certs/push2_symbolic_certs.json`)

### 2.1 Lemma L4-$\gamma_0$ and Lemma L4-Const (Double Pole at $\gamma = 0$)
Near a pole $z_0 \in \{P(z)Q(z) = 0\}$ ($\gamma = 0$), let $w = z - z_0$, $w\Phi'(w) = (w - a)(w - b) B(w)$ with $B(w) = B_0 + B_1 w + \frac12 B_2 w^2 + \cdots \in \mathcal{O}_v[[w]]$, $B_0 \in \mathcal{O}_v^\times$, pole residue $V = B_0 a b$, and regular amplitude $(A'/A)(z_0 + w) = a_0 + a_1 w + \cdots \in \mathcal{O}_v[[w]]$. Direct SymPy expansion (`cert_L4_gamma0_and_const`) certifies:
1. **Exact (L4) at $\gamma = 0$ (cleared-denominator leading-term form):**
   $$24 a (a - b)^3 B_0 h(a) = -2 b (9a + b) + \text{higher},$$
   where "higher" has valuation strictly greater than $\min(v(a), v(b))^2$ (with $a, b \in \mathfrak{m}_v$). Equivalently, on the constant-cofactor model:
   $$V h(a) = \frac{-b^2(9a + b)}{12(a - b)^3}, \quad V h(a) - \frac{1}{12} = \frac{-a(a^2 - 3ab + 12b^2)}{12(a-b)^3}, \quad V h(a) + \frac{1}{12} = \frac{(a+b)(a^2 - 4ab - 2b^2)}{12(a-b)^3},$$
   $$V(h(a) - h(b)) = \frac{-(a+b)(a^2 + 8ab + b^2)}{12(a-b)^3}, \quad V(h(a) + h(b)) = \frac{a^2 + 10ab + b^2}{12(a-b)^2},$$
   with $p$-unit resultants $\operatorname{Res}(s^2-3s+12, s+9) = 120$, $\operatorname{Res}(s^2+10s+1, 9s+1) = -8$, $\operatorname{Res}(s^2+8s+1, 9s+1) = 10$, and $V h(b)|_{a = -b/9} = -1/150 \ne 1/12$ (difference $-9/100$).
   *Tight-pair precision note:* Do **not** attach an unrestricted additive $o(1)$ to $V h(a)$ when $v(a - b) > v(a)$; instead clear $(a - b)^3$ before taking initials. For a tight pair ($v(a) = v(b) = E$, $v(a - b) = C > E$), $-2b(9a+b) \equiv -20 a^2$ is nonzero of valuation $2E$, so $h(a)$ and $h(b)$ have **opposite initials of exact valuation $E - 3C$** (hence $V h(a)$ diverges of valuation $3(E - C) < 0$). Whenever a subleading comparison is required, we use rescaled (L3) (below) or the exact symmetric pinch identity (§2.2).
2. **Rescaled (L3) for $v(a) > v(b)$:** Setting $u = w/b$ and $S = B_0 b^2$ ($v(S) = 2v(b) > 0$) transforms $b\Phi'(bu)/S = \lambda/u + (u - 1) + O(\mathfrak{m}_v)$ with $\lambda = V/S$ ($v(\lambda) = v(a) - v(b) > 0$) and transformed regular amplitude $O(\mathfrak{m}_v)$, giving:
   $$S\left(h(a) - \frac{1}{12 V}\right) \equiv +1 \pmod{\mathfrak{m}_v}, \qquad\text{i.e. } h(a) - \frac{1}{12V} = \frac{1}{B_0 b^2}(1 + o(1)).$$
3. **Lemma L4-Const ($v(b) \ge 3 v(a) > 0$):** Writing $b = \varepsilon a^3$ with $v(\varepsilon) \ge 0$, direct calculation of $\Phi_2(a) = B_0 + O(a)$, $\Phi_3(a) = 2 B_1 + O(a)$, $\Phi_4(a) = -\frac{6\varepsilon}{1} B_0 + 3 B_2 + O(a)$ yields:
   $$h(a) = -\frac{3 b}{4 B_0 a^3} + h_{\rm const}(\Phi'_0, z_0) + O(\mathfrak{m}_v), \qquad h_{\rm const} = -\frac{a_1 + a_0^2}{2 B_0} + \frac{a_0 B_1 + \frac38 B_2}{B_0^2} - \frac{5 B_1^2}{6 B_0^3},$$
   which coincides identically with Paper 4 Lemma (L1) applied to the regularized reduced phase $\Phi'_0(w) = w B(w)$ at $w = 0$. Consequently, if $a$ is paired with a simple regular root $r_1$ (or opposite double-pole root $y_1$ in the same regime) and $h_{\rm const}(z_0) \ne h_{L1}(r_1)$ (resp. $h_{\rm const}(\rho) \ne h_{\rm const}(\bar\rho)$) at the closed point, then **$v(b) > 3 v(a)$ is impossible**, restricting $v(a) \le v(b)$ with $h(a) \in \mathcal{O}_v$ to ONLY the two discrete ratios **$v(a) = v(b)$ or $v(a) = \frac{1}{3} v(b)$**! $\square$

### 2.2 Lemma P2reg2-Pinch (Subleading Tight-Pair Pinch at $\gamma = -1/2$)
For a double pole cluster $\{\xi_1, \xi_2\}$ at $z_0 \in \{0, \infty\}$ ($\gamma = -1/2$) cross-paired with a regular 2-cluster $\{\eta_1, \eta_2\}$, Push-1 proved equal depth is impossible ($P_{-1/2}(s) = -\frac12(s-1)^2$), forcing a tight pole pair $\xi_1 = x_0(1+t), \xi_2 = x_0(1-t)$ with $v(x_0) = E > 0$, $v(t) = C - E > 0$, and $3d = 3C - E$ where $d = v(\eta_1 - \eta_2)$.
- Write $S(t) := x_0^2(h(\xi_1) + h(\xi_2))$. Since $x_0^2 h(x_0(1+t)) = N(t)/(192 t^3 U(t))$ with $N(t) \in \mathcal{O}_v[[t]]$, $U(t) \in \mathcal{O}_v[[t]]^\times$, and $S(-t) = S(t)$ is **even** in $t$, the $t^{-3}$ pole cancels identically and $t^2 S(t) \in \mathcal{O}_v[[t]]$.
- Reducing $t^2 S(t)$ modulo $x_0 \mathcal{O}_v[[t]]$ sets $\widetilde{B}(u) = B(x_0 u) \mapsto B_0$ and $x_0 (A'/A)(x_0 u) \mapsto -\frac{1}{2u}$; SymPy (`cert_P2reg2_subleading_pinch`) certifies the exact identity:
  $$t^2 S(t) = \frac{-t^2}{24 B_0 (1 - t^2)} + x_0 R(t), \qquad R(t) \in \mathcal{O}_v[[t]],$$
  and therefore for **every** rank-one valuation $v$ (including non-discrete valuations):
  $$h(\xi_1) + h(\xi_2) = \frac{-1}{24 B_0 x_0^2(1 - t^2)} + \frac{R(t)}{x_0 t^2}.$$
  The first term has exact valuation **$-2E$**; the remainder has valuation $\ge E - 2C$.
- Meanwhile, at the regular 2-cluster $\Phi'(c_{\rm reg} + w) = (w^2 - \delta_{\rm reg}^2)(R_0 + R_1 w + \cdots)$ with $(A'/A)(c_{\rm reg} + w) = b_0 + b_1 w + \cdots$, SymPy certifies:
  $$h(\eta_1) + h(\eta_2) = \frac{2 R_0 b_0 - R_1}{4 R_0^2 \delta_{\rm reg}^2} + O(1).$$
  At all **5** $\gamma = -1/2$ `P2reg2` closed points (`0^2 R^1 reg^2` and `R^1 inf^2 reg^2`), direct exact evaluation certifies $2 R_0 b_0 - R_1 \ne 0 \pmod{\mathfrak{m}_v}$ (`566804z^2+454580z+494810`, `371547z+116220`, `105637`, `71031`, `707691`). Hence $v(h(\eta_1) + h(\eta_2)) = -2d = -2C + \frac23 E$ exactly.
- Since $E - 2C > -2C + \frac23 E$ strictly for all $C > E$, the remainder $R(t)/(x_0 t^2)$ can **never** match $-2d$; equating $h(\xi_1) + h(\xi_2) = h(\eta_1) + h(\eta_2)$ forces $-2E = -2C + \frac23 E$, pinning:
  $$C = \frac{4}{3} E, \qquad d = E, \qquad v(F_{\rm fer}') = C + d = \frac{7}{3} E > 2E = v(g_{p,0}).$$
  Therefore **$F_{\rm fer}' / g_{p,0} \in \mathcal{O}_v$** at all 5 $\gamma = -1/2$ `P2reg2` centres! And on all 3 $\gamma = -1$ (`25^2 R^1 reg^2`) centres, putting $c_{\rm reg} = -g_{p,3}/(2 g_{p,4})$ gives $v(\eta_i - c_{\rm reg}) \ge \min(d, E) \ge \frac23 E$ in both equal-depth and tight-pair regimes, so $v(g_{{\rm reg},0}) \ge \frac43 E > E = v(g_{p,1})$ and $v(g_{{\rm reg},1}) = E$, making **$g_{{\rm reg},0} / g_{p,1}$ and $g_{{\rm reg},1} / g_{p,1}$** unconditionally integral! Together, all 8 `P2reg2` centres advance from `5/6` to **`6/6` (`+12/12`, `open = 0`)**. $\square$

---

## 3. Thirteen All-Valuation Second-Order Lemmas over $P(R)Q(R) = 0$ (`+588 / 624`)

At every non-exceptional centre above $P(R) = 0$ (resp. $Q(R) = 0$), let $\ell = 1$ on finite centres and $\ell = 1/b$ at $b = \infty$. **Theorem PQ-All** (Push-1) already proved all-valuation integrality of $w = \ell V/\pi$, $\widetilde{F}_*(z) = \ell F_*(z)/\pi$, and $\widetilde{\tau}_\sigma = \ell \tau_\sigma/\pi$. Because $A_1 = A_c[t, \tau_\sigma, w, \widetilde{\tau}_\sigma]$ is a finite $A_c$-subalgebra of the arithmetic normalization $\widetilde{A}_c$ with generically nonzero denominator $\pi$, **F04 Lying-Over** guarantees that for every rank-one valuation $v$ centered at $c$, the residue pair $(\bar{o}^\sharp, \bar{w})$ ($o^\sharp = \ell o$) equals that of at least one special branch at $c$. Moreover, cancelling $\pi$ from $k_R = (R-25)P(R)Q(R)$ shows that the chart phase derivative ($\Phi'(z)$ on finite centres, $\Phi'(z)/b$ at $b = \infty$)
$$\ell \Phi'(z) = \frac{(z - R)\widetilde{F}_*(z)}{(R - 25) O(R)\, z P(z) Q(z)(25 - z)}$$
has unit denominator cofactor $(R-25)O(R)$, identical native pole residue $\ell V = \pi w$ (i.e. $V$ on finite centres and $V/b$ at $b = \infty$) at both conjugate native poles $\{\rho, \bar\rho\}$, and reduced numerator $\overline{\ell F(z)/\pi} = X(z) \cdot \overline{\mathrm{cub}(z)}$ ($X \in \{P, Q\}$).

Every open `PQ = 0` centre falls into one of 13 certified lemmas (`certs/push2_pq_dvr_cert.json`, 58/58 Nakayama layers passed, 20/20 independent Weierstrass cross-checks matched):

1. **Lemma PQ-1 (`d=66`, 2 centres, `+112/112`, `open=0`):** $\overline{\mathrm{cub}} = R(\rho)^2 \mathrm{reg}^1 \implies \overline{F/\pi} = \rho^3 \bar\rho^1 \mathrm{reg}^1$, $v(w) > 0$. Triple pole $\{x,y,z\} = \{R-\rho, \xi_1-\rho, \xi_2-\rho\}$ ($v(x)=e$, $V = -B_\rho(0)xyz$), simple pole $\xi_3$ at $\bar\rho$ ($h(\xi_3) = +\frac{1}{12V}(1+o(1))$), simple regular $r_1$ ($h(r_1)\in\mathcal{O}_v$). Pairing forces $y \leftrightarrow r_1$ ($h(y)\in\mathcal{O}_v$) and $z \leftrightarrow \xi_3$ ($H_z := xy Q_{0,z} + 8(z-x)^3(z-y)^3 = 0$). All 12 unequal-depth orderings of $(X,Y,Z)$ are excluded (`cert_PQ1_and_PQ3_triple_gamma0`: $Y < \min$ via $-80y^4$; $Z < \min$ via $-80z^4$; $Z > \max$ via rescaled L3 / $-80y^4$; $X < Y = Z$ via $z \equiv -9y \implies Vh(z) \to -1/150 \ne 1/12$, diff $-9/100$; $X < Z < Y$ via $v(h(z)) \ge \min(-3X, Y-X-3Z) > -X-Y-Z$; $X = Z < Y$ via $[x^2z^2]Q_{0,y} = -8$; $Y = Z < X$ via $-80y^4$). Equal depth tight pairs are excluded (`-80(p_3-1)^2`, `-80p_2(p_2-1)^2`, `-80s^2(s-1)^2`), triple collapse around $c_0 \ne 0$ by Lemma C2 resultant `317520`, and $\mathbb{F}_p$-Gröbner bases prove $2 - p_2 - p_3 \ne 0$, $e_1 \ne 0$, $e_2 \ne 0$. Hence $v(w) = 2e$, $v(V) = 3e$, $v(\widetilde{g}_{R,0}) = 2e$, $v(\widetilde{g}_{R,1}) = e$, $v(\widetilde{F}_{\rm fer}') = e$, $v(\widetilde{g}_{\bar\rho,0}) = 3e$, $v(\widetilde{\vartheta}_R) \ge -e$, $v(\widetilde{\vartheta}_{\bar\rho}) \ge -3e$ **exactly**. $\square$
2. **Lemma PQ-2 (`d=36`, 4 centres, `+96/96`, `open=0`):** $\overline{\mathrm{cub}} = R(\rho)^1 \mathrm{reg}^2 \implies \rho^2 \bar\rho^1 \mathrm{reg}^2$. Regular 2-cluster forces cross-pairing, so $h(a) = -h(\xi_{\bar\rho}) = -\frac{1}{12V}(1+o(1))$. Clearing $(a-b)^3$ excludes tight pairs (opposite initials of order $E - 3C < -2E$), and separated pairs satisfy $V h(a) + \frac{1}{12} = \frac{(a+b)(a^2-4ab-2b^2)}{12(a-b)^3}(1+o(1))$, excluding unequal depths ($V h(a) \to \frac{1}{12}$ or $0$) and giving $v(w) = v(a) = e$, $v(V) = 2e$, $3D = 2e \implies D = \frac23 e$, $v(\widetilde{F}_{\rm fer}') = \frac23 e$, and $c_{\rm reg} = \frac12(-\widetilde{f}_3/\widetilde{f}_4 \pm 6) = \frac{\eta_1+\eta_2}{2} + O(e)$ has $v(\eta_i - c_{\rm reg}) = \frac23 e < e$ (zero cancellation), giving $v(\widetilde{g}_{{\rm reg},0}) = \frac43 e$, $v(\widetilde{g}_{{\rm reg},1}) \ge e$. $\square$
3. **Lemma PQ-3 (`d=63`, 2 centres, `+60/60`, `open=0`):** $\overline{\mathrm{cub}} = \mathrm{reg}^1 \bar\rho^2 \implies \rho^1 \bar\rho^3 \mathrm{reg}^1$ with $\bar{w} \ne 0$ ($v(V) = e$). Triple pole $\{x,y,z\}$ at $\bar\rho$ ($\gamma = 0$) with $h(x)\in\mathcal{O}_v$ and $h(y) = h(z)$. All 5 unequal-depth orderings ($X<\min$, $X>\max$, $Y<X<Z$ via $-3Y > -X-Y-Z$, $X=Y<Z$ via $-80x^4$, $Z<X=Y$ via $y\equiv -9x \implies [z^2]Q_{0,y} = 640 x^2 \implies -L-2E < -3L$), tight pairs, and triple collapse are excluded; $\mathbb{F}_p$-Gröbner bases certify $e_1, e_2 \ne 0$. Hence $v(x)=v(y)=v(z)=e/3$, $v(\widetilde{g}_{\bar\rho,k}) = (e, \frac23 e, \frac13 e)$, $v(\widetilde{F}_{\rm fer}') = v(\widetilde{\Pr}) = \frac23 e$, $v(\widetilde{\tau}_{\rm bary}) \ge \frac13 e$, $v(\widetilde{\vartheta}_{\bar\rho}) \ge -\frac13 e$. $\square$
4. **Lemma PQ-4 (`d=20`, 6 centres, `+48/48`, `open=0`):** $\overline{\mathrm{cub}} = \mathrm{reg}^3 \implies \rho^1 \bar\rho^1 \mathrm{reg}^3$ ($v(V)=e$). Identical to Push-1 `Lemma P1R3`: `C2` forces equal-depth regular triple of depth $D = e/4$, $v(\widetilde{F}_{\rm fer}') = v(\widetilde{\Pr}) = e/2$, $v(\widetilde{\tau}_{\rm bary}) \ge e/4$, $v(\widetilde{\vartheta}_{\bar\rho}) \ge -e$. $\square$
5. **Lemma PQ-5 (`d=6`, 4 centres, `+16/16`, `open=0`):** $\overline{\mathrm{cub}} = \mathrm{reg}^2 \bar\rho^1 \implies \rho^1 \bar\rho^2 \mathrm{reg}^2$ ($v(V)=e$). `P2reg2` at $\gamma = 0$: $V(h(x)+h(y)) = \frac{x^2+10xy+y^2}{12(x-y)^2}$ excludes unequal depths and forces $v(x)=v(y)=e/2$, $v(\widetilde{g}_{\bar\rho,1})=e/2$, $v(\widetilde{F}_{\rm fer}') \ge \frac56 e$, $v(\widetilde{\vartheta}_{\bar\rho}) \ge -e/2$, $v(\widetilde{g}_{{\rm reg},0}) \ge \frac23 e$, $v(\widetilde{g}_{{\rm reg},1}) = e/2$ in both equal-depth and tight-pair regimes (omitting $\pi^5/\widetilde{F}_{\rm fer}'^6$ so tight pairs are 100% covered). $\square$
6. **Lemma PQ-6 (`d=1`, 6 centres, `+32/32`, `open=0`):** $\overline{\mathrm{cub}} = R(\rho)^1 \mathrm{reg}^1 \mathrm{reg}^1 \implies \rho^2 \bar\rho^1 \mathrm{reg}^1 \mathrm{reg}^1$. Simple pole $\xi_2$ at $\bar\rho$ must pair with $\xi_1$ at $\rho$, giving $h(a) = +\frac{1}{12V}(1+o(1))$. Clearing $(a-b)^3$ excludes tight pairs ($E - 3C < -2E$), and separated pairs satisfy $V h(a) - \frac{1}{12} = \frac{-a(a^2-3ab+12b^2)}{12(a-b)^3}(1+o(1))$, excluding $v(a) < e$ and forcing $v(w) = v(a) \ge e$ and $v(\widetilde{g}_{R,0}) = v(a-b) = e$ exactly; hence $w/\pi$, $\widetilde{g}_{R,0}/\pi$, $\pi\widetilde{\vartheta}_R \in \mathcal{O}_v$. $\square$
7. **Lemma PQ-7 (`d=1`, 6 centres, `+32/32`, `open=0`):** $\overline{\mathrm{cub}} = \bar\rho^1 \mathrm{reg}^1 \mathrm{reg}^1 \implies \rho^1 \bar\rho^2 \mathrm{reg}^1 \mathrm{reg}^1$ ($v(V)=e$). Both $h(x), h(y) \in \mathcal{O}_v$ is impossible ($\det\binom{9\ 1}{1\ 9} = 80$ at equal depth; $v(h(y)) = -e$ at $v(x)<v(y)$), forcing within-pole pairing $\{x,y\}$ with $v(x) = v(y) = e/2$, hence $\widetilde{\vartheta}_{\bar\rho} \in \mathcal{O}_v$. $\square$
8. **Lemma PQ-8 (`d=2`, 4 centres, `+8/8`, `open=0`):** $\overline{\mathrm{cub}} = \{0,\infty\}^2 \mathrm{reg}^1 \implies \rho^1 \bar\rho^1 \{0,\infty\}^2 \mathrm{reg}^1$ ($v(V)=e$). Standard `RE` at $\gamma = -1/2$ forces equal depth $E = e/2$, $v(\widetilde{g}_{p,0}) = e$, $v(\widetilde{g}_{p,1}) = e/2$, $v(\widetilde{\vartheta}_p) \ge -e/2$. $\square$
9. **Lemma PQ-9 (`d=1`, 4 centres, `+8/8`, `open=0`):** $\overline{\mathrm{cub}} = R(\rho)^1 \{0,\infty\}^1 \mathrm{reg}^1 \implies \rho^2 \bar\rho^1 \{0,\infty\}^1 \mathrm{reg}^1$. Pairing forces $\xi_1 \leftrightarrow r_1$ and $\xi_{\bar\rho} \leftrightarrow \xi_p$ ($E_p = v(V)$). Closed-point checks certify $h_{\rm const}(\rho) \ne h_{L1}(r_1)$ on all 4 centres; by Lemma L4-Const, $v(w) \in \{e, e/3\}$ and $v(\widetilde{g}_{R,0}) = v(w)$ exactly. Hence $w^3/\pi$, $\pi/w$, $\widetilde{g}_{p,0}/V$, $V/\widetilde{g}_{p,0}$, $\widetilde{g}_{R,0}/w$, $w/\widetilde{g}_{R,0} \in \mathcal{O}_v$. $\square$
10. **Lemma PQ-10 (`d=2`, 4 centres, `+8/8`, `open=0`):** $\overline{\mathrm{cub}} = \{0,\infty\}^1 \mathrm{reg}^1 \bar\rho^1 \implies \rho^1 \bar\rho^2 \{0,\infty\}^1 \mathrm{reg}^1$ ($v(V)=e$). Pairing forces $x \leftrightarrow r_1$ and $y \leftrightarrow \xi_p$ ($v(h(y)) = -e \implies E_p = e$). Closed-point checks certify $h_{\rm const}(\bar\rho) \ne h_{L1}(r_1)$ on all 4 centres; by Lemma L4-Const, $v(x) \in \{e/2, e/4\}$ and $v(\widetilde{g}_{\bar\rho,1}) = v(\widetilde{F}_{\rm fer}') = v(x)$. Hence $\widetilde{g}_{p,0}/\pi$, $\pi/\widetilde{g}_{p,0}$, $\widetilde{g}_{\bar\rho,0}/\pi$, $\widetilde{g}_{\bar\rho,1}/\widetilde{F}_{\rm fer}'$, $\widetilde{F}_{\rm fer}'/\widetilde{g}_{\bar\rho,1}$, $\widetilde{F}_{\rm fer}'^4/\pi$, $\pi/\widetilde{F}_{\rm fer}'^2 \in \mathcal{O}_v$. $\square$
11. **Lemma PQ-11 (`d=180`, 2 centres, `+144/156`, `open=12`):** $\overline{\mathrm{cub}} = R(\rho)^1 \mathrm{reg}^1 \bar\rho^1 \implies \rho^2 \bar\rho^2 \mathrm{reg}^1$, $v(w) > 0$. Both $h_{\rm const}(\rho) \ne h_{L1}(r_1)$ and $h_{\rm const}(\bar\rho) \ne h_{L1}(r_1)$ are certified at both closed points (`P=0 #25`, `Q=0 #23`). Tight pairs at $\rho$ or $\bar\rho$ are impossible in both pairings. Combined with Lemma L4-Const and rescaled (L3) (when $v(w) > e$ and $v(y) = 3v(x)$, equating $h(a) - \frac{1}{12V} \sim (B_\rho b^2)^{-1}$ and $h(y) - \frac{1}{12V} \sim (B_{\bar\rho} x^2)^{-1}$ forces $v(x) = e \implies v(y) = 3e \implies v(w) = 3e$), every rank-one valuation falls into **exactly 5 discrete valuation profiles**:
    - `(1a)` $v(w)=e, v(V)=2e, v(x)=v(y)=e, v(\mathrm{Dc})=2e, v(g_{R,0})=e$;
    - `(1b)` $v(w)=\frac13 e, v(V)=\frac43 e, v(x)=v(y)=\frac23 e, v(\mathrm{Dc})=\frac43 e, v(g_{R,0})=\frac13 e$;
    - `(2a)` $v(w)=e, v(V)=2e, v(x)=v(y)=e, v(\mathrm{Dc})=2e, v(g_{R,0})=e, v(F_{\rm fer}')=e$;
    - `(2b-i)` $v(w)=e, v(V)=2e, v(x)=\frac12 e, v(y)=\frac32 e, v(\mathrm{Dc})=e, v(g_{R,0})=e, v(F_{\rm fer}')=\frac12 e$;
    - `(2b-ii)` $v(w)=3e, v(V)=4e, v(x)=e, v(y)=3e, v(\mathrm{Dc})=2e, v(g_{R,0})=e, v(F_{\rm fer}')=e$.
    All 32 zero-cancellation generators (`w^3/pi`, `pi^3/w`, `gR0^3/pi`, `w/gR0`, `pi/gR0`, `V/gR0^2`, `gR0^4/V`, `gR0*thR`, `w*thrho`, `grho0/w`, `w/grho0`, `V/grb0`, `grb0/V`, `V*thrb`, `Dc/pi`, `pi^2/Dc`, `Dc^2/V`, `V/Dc`, `Dc/gR0`, `grb1^2/Dc`, `grb1^2/pi`, `grb1^2/gR0`, `(V*thrb)^2/Dc`, `(V*thrb)^2/pi`, `Pr`, `V*grb1*thrb/Dc`, `Fd*V*thrb/Dc`, `Fd*V/Dc`, `grb1*V/Dc`, `w^4/Dc`, `V*pi*thrb/Dc`, `pi*gR0/Dc`) have valuation $\ge 0$ in all 5 profiles, advancing both centres from `141/180` to **`177/180`** (`+144/156`). $\square$
12. **Lemma PQ-b0 (`d=404`, 2 centres at $b=0$, `+16/36`, `open=20`):** On all 19 branches of both $b=0$ centres, $\overline{\mathrm{cub}}$ lies in the 5 types $\{R(\rho)^1 O^1 O^1,\, 0^1 O^1 O^1,\, \infty^1 O^1 O^1,\, \bar\rho^1 O^1 O^1,\, O^1 O^2\}$ ($O = \mathrm{oppPQ}$). On the first 4 types, exact $\mathbb{Q}(i)$-norms (`640/81`, `16`, `16/625`, `640/81`, all $p$-units) prove $\varepsilon(\sigma) \ne \varepsilon(\bar\sigma)$, excluding $\{z_\sigma, z_{\bar\sigma}\}$ self-pairing by (L3) and forcing cross-pairing with $v(o) = v(V) \ge e$ (using $\mathrm{Res}(s^2+8s+1,9s+1)=10$ on $\bar\rho^1 O^1 O^1$). On $O^1 O^2$, Pairing A directly gives $v(o)=v(V)$, and Pairing B uses rescaled (L3) + $\mathrm{Res}(s^2-3s+12, s+9)=120$ to force $v(o)=v(V)=e$. Hence **$v(o) = v(V) \ge e$ and $v(b) \ge v(V) \ge e$**, making `o/pi`, `b/pi`, `o/V`, `V/o`, `b/V` integral and advancing both centres from `395/404` to **`399/404`** (`+16/36`). $\square$
13. **Lemma PQ-inf (`d=326`, 2 centres at $b=\infty$, `+8/12`, `open=4`):** On all branches of both $b=\infty$ centres, $\overline{\mathrm{cub}}$ lies in $\{25^1 R(\rho)^1 \mathrm{reg}^1,\, 25^1 \mathrm{reg}^1 \mathrm{reg}^1,\, 25^1 \mathrm{reg}^1(d2),\, 25^1 \mathrm{reg}^1 \bar\rho^1,\, 25^1 \mathrm{reg}^2,\, 25^2 \mathrm{reg}^1\}$. On all 6 types (using L3 at $\gamma=-1$ for $25^1$, L4 at $\gamma=0$ for $\bar\rho^2$, L2 cross-pairing for $\mathrm{reg}^2$, and L4 at $\gamma=-1$ for $25^2$), equating $h^\sharp$-orders forces **$v(1/b) = v(V/b) \ge e$**, so `1/(b*pi)`, `V = (V/b)*b`, and `1/V` are all integral, advancing both centres from `323/326` to **`325/326`** (`+8/12`). $\square$

---

## 4. Six All-Valuation Lemmas on the Remaining `other_122` Centres (`+158 / 168`)

All 28 centres (20 untouched + 8 `P2reg2` incremental) are certified in `certs/push2_other122_cert.json` with **28/28 exact Weierstrass == DVR rank matches** and **28/28 Nakayama layer passes**:

1. **Lemma PQ12R2 (`PQ^1 PQ^2 R^2`, 4 centres, `+72/72`, `open=0`):** Simple pole $z_\rho$ (order $-v(V)$), double pole $\{x,y\}$ at $\bar\rho$ ($V = B_{\bar\rho}(0) xy$, $\gamma=0$), regular 2-cluster $\{R, \xi\}$ ($v(h(\xi)) = -3d$, $d = v(g_{R,0})$). In Pairing A ($\{x,y\}|\{z_\rho,\xi\}$), $v(V) = 3d$ and $h(x)=h(y)$ forces equal depth $v(x)=v(y)=v(x-y)=\frac32 d$. In Pairing B ($\{z_\rho,x\}|\{y,\xi\}$), rescaled (L3) excludes $v(x) > v(y)$, $Vh(x) \equiv \frac{1}{12}$ excludes $v(x) < v(y)$ and tight pairs, and $\mathrm{Res}(s^2-3s+12, s+9) = 120$ gives $v(h(y)) = -v(V) = -3d$ with equal depth $v(x)=v(y)=v(x-y)=\frac32 d$. Hence $v(V) = v(\mathrm{Dc}) = v(g_{\bar\rho,0}) = 3d$, $v(g_{\bar\rho,1}) \ge \frac32 d$, $v(\vartheta_R) \ge -d$, $v(\vartheta_{\bar\rho}) \ge 0$ (A) or $-\frac32 d$ (B), making all 14 generators integral and closing all 4 centres `21 -> 30/30`. $\square$
2. **Lemma P1PQ12R1 (`{0,25,inf}^1 PQ^1 PQ^2 R^1`, 6 centres, `+24/24`, `open=0`):** Identical to `PQ12R2`, replacing $\{R, \xi\}$ ($-3d$) by the simple pole $\xi_p$ ($-E_p = -v(g_{p,0})$ by L3 at $\gamma \in \{-1/2,-1\}$). Forces $v(V) = v(\mathrm{Dc}) = v(g_{p,0})$ and $v(\vartheta_p) \ge -v(g_{p,0})$, closing all 6 centres `7 -> 9/9`. $\square$
3. **Lemma PQ11P2 (`{0,25,inf}^2 PQ^1(d2) R^1` / `25^2 PQ^1 PQ^1 R^1`, 6 centres, `+18/18`, `open=0`):** Exact $K[z]/(X(z))$ evaluation (with verified stationarity $\psi(r_0) = 0$) certifies $N(\psi) \ne 0$ and $[z]\varepsilon \ne 0$ on all 6 centres (`786495`, `935737`, `438718`, `5351`, `570000`, `600009`), excluding $\{z_\rho, z_{\bar\rho}\}$ self-pairing by (L3). Cross-pairing with $\{x,y\}$ at $p \in \{0,25,\infty\}$ forces $h(x) = +h(y)(1+o(1))$ of order $-v(V)$; by (L4) at $\gamma \in \{-1/2,-1\}$, this forces equal depth $v(x)=v(y)=v(x-y)=E$ with $v(V) = v(g_{p,0}) = 2E$, $v(F_{\rm fer}') = E$, $v(g_{p,1}) \ge E$, $v(\vartheta_p) \ge -E$, closing all 6 centres `6 -> 9/9`. $\square$
4. **Lemma Mix25R3 (`25^1 R^1 reg^3 | 25^1 R^3 reg^1`, 2 centres, `+10/10`, `open=0`):** By F04 lying-over, every rank-one valuation inherits either `25^1 R^1 reg^3` (Push-1 `P1R3`: $v(g_{25,0}) = 4D, v(F_{\rm fer}') = v(\Pr) = 2D, v(g_{R,0}) = v(g_{R,1}) = 0, v(\tau_{\rm bary}) \ge D$) or `25^1 R^3 reg^1` (`RD`: $v(g_{25,0}) = 4d, v(F_{\rm fer}') = d, v(\Pr) = 0, v(g_{R,0}) = 2d, v(g_{R,1}) = d, v(\vartheta_R) \ge -d$). Every one of the 11 union-safe generators (`g25_0/Fd^2`, `Fd^4/g25_0`, `g25_0*th25`, `Fd/Pr`, `g25_0/Pr^2`, `tb^2/Pr`, `Fd*thR`, `gR1*thR`, `Fd^2/gR0`, `Fd/gR1`, `g25_0/gR0^2`) has valuation $\ge 0$ in **both** regimes, closing both centres `50 -> 55/55`. $\square$
5. **Lemma P2reg2_close (`{0,25,inf}^2 R^1 reg^2`, 8 centres, `+12/12` incremental, `open=0`):** Proved in §2.2 above, advancing all 8 centres from Push-1's `5/6` to `6/6` (zero double-counting against Push-1's `28` units). $\square$
6. **Lemma PQ22R1 (`PQ^2 PQ^2 R^1 | PQ^2(d2) R^1`, 2 centres, `+22/32`, `open=10`):** Double poles $\{x_1,x_2\}$ at $\rho$ and $\{y_1,y_2\}$ at $\bar\rho$ sharing residue $V = B_\rho x_1 x_2 = B_{\bar\rho} y_1 y_2$. Writing $F_*(z) = \zeta X(z)^2 + (a_1 z + a_0) X(z) + (b_1 z + b_0)$ and $t_{\rm in} = \tau_\sigma + 14\zeta$, $t_{\rm cr} = \tau_\sigma - 50\zeta$, $t_p = t_{\rm in} t_{\rm cr}$:
   - Within-pole pairing gives $v(x_i)=v(y_i)=\frac12 v(V)$, $v(\mathrm{Dc})=2v(V)$, $v(a_i)\ge\frac12 v(V)$, $v(t_{\rm in})\ge\frac12 v(V)$, $v(\Pr)=2v(V)$.
   - Cross-pairing unequal ($a < b$): rescaled (L3) equates $a=c, b=d$, and certified $h_{\rm const}(\rho) \ne h_{\rm const}(\bar\rho)$ (`405563*rho+216686`, `267344*rho+197971`) excludes $b > 3a$ via Lemma L4-Const, forcing $\frac14 v(V) \le a < \frac12 v(V)$, $v(\mathrm{Dc}) = 4a \ge v(V)$, $v(F_{\rm fer}') = 2a \ge \frac12 v(V)$, $v(a_i), v(t_p) \ge \frac14 v(V)$.
   - Cross-pairing equal/tight-tight ($a=b=c=d=\frac12 v(V), C \ge \frac12 v(V)$): $v(\mathrm{Dc}) = 4C \ge 2v(V)$, $v(F_{\rm fer}') = 2C \ge v(V)$, $v(a_i), v(t_p) \ge \frac12 v(V)$.
   Notice we strictly **avoid dividing by $\mathrm{Dc}$** because tight-tight cross-pairing admits arbitrarily large $v(\mathrm{Dc}) = 4C$. Using solely the 16 tight-tight-safe generators — 15 $V$-denominated ratios (`Dc/V`, `b1/V`, `b0/V`, `(Fd*t_in)^2/V`, and degree-4 monomials in `{a1, a0, t_p, Fd*t_in}` over $V$) together with $\Pr = \zeta^2 \mathrm{Dc}/(F_{\rm fer}')^2$ (whose integrality in all regimes, including arbitrarily tight cross-pairing where $v(\mathrm{Dc}) = 4C = 2v(F_{\rm fer}')$, follows from the paired-root product identity) — advances both centres `45 -> 56/61` (`+22/32`, leaving `10` honest open units). $\square$

---

## 5. Honest Accounting of the Final 46 Open Units (`0.015%` of `302,909`)

Only **46** delta-units remain uncertified across the entire curve (all concentrated at 8 high-multiplicity mixed-pairing singular centres):
- `PQ = 0, d = 404` ($b = 0$, 2 centres): `399 / 404` per geom point (**20** open units across 4 geom pts) — 5 distinct reduced cubic regimes coexist at the same closed point.
- `PQ = 0, d = 180` (2 centres): `177 / 180` per geom point (**12** open units across 4 geom pts) — 5 valuation profiles coexist (`Pairing 1a/1b` + `Pairing 2a/2b-i/2b-ii`).
- `other_122, PQ^2 PQ^2 R^1` (2 centres): `56 / 61` per geom point (**10** open units across 2 geom pts) — conservative exclusion of $\mathrm{Dc}$-denominated ratios because tight-tight cross-pairing is not yet ruled out at higher order.
- `PQ = 0, d = 326` ($b = \infty$, 2 centres): `325 / 326` per geom point (**4** open units across 4 geom pts) — 6 distinct reduced cubic regimes coexist at the same closed point.

---

## 6. Reproduction & Strictly Read-Only Verification

The first four commands regenerate the certificate files under `certs/`; the final command (`verify_p4_push2.py`) is **strictly read-only** (writes 0 files):

```powershell
$env:PYTHONUTF8='1'
$env:OPENBLAS_NUM_THREADS='1'
# Producers (write certs/*.json):
python -B p4_push2_symbolic_certs.py    # Symbolic, GF(p) Groebner, and 23 closed-point certs
python -B p4_push2_other122_cert.py     # All 28 other_122 centres (dual Weierstrass == DVR + Nakayama)
python -B p4_push2_pq_cert.py           # All 58 PQ=0 centres (DVR + Nakayama + 20 Weierstrass checks)
python -B build_p4_push2_master.py      # Assemble certs/P4_PUSH2_MASTER_CERT.json

# Strictly read-only verifier (writes 0 files, runs 7/7 F22 negative self-tests):
python -B verify_p4_push2.py
```

**Master certificate (`certs/P4_PUSH2_MASTER_CERT.json`) SHA-256:**
`a7301383bffcd212c7daaf9a0fbae85d4e4708d5ff3316c60d6dd2ea5ac73260`
