# Paper 4 Post-T5 Exact Genus Push — Mathematical Proofs & Certified Results

**Working directory:** `push_helpers_and_scripts/p4_genus_push_20261128/`  
**Frozen read-only inputs:** Paper 4 v1.0.0 (`paper4_exact_genus_6631_20261126`), `T5_paper4_genus_6631` (`T5_master_certificate.json`, Codex DVR audited: `300,503 / 302,909`, `6,631 <= g(C) <= 9,037`).  
**Verification standard:** Every credited unit requires (i) an all-valuation integrality theorem over $\overline{\mathbb{Q}(C)}$ with every polynomial/resultant/Gröbner identity machine-certified in SymPy over $\mathbb{Q}$ or $\mathbb{F}_p$ ($p = 1{,}000{,}003$), (ii) independent Hensel-certified branch completeness ($\sum q_i \deg F_i = \mu \deg F_2$, $E(u,y)\equiv 0\pmod{s^n}$, $n > 2H+1$, closing Codex `T5-F22`), and (iii) certified local algebra rank computation (truncated-branch DVR image rank cross-checked against T5's hardened Weierstrass engine `p4_alg.span_gain_lazy`).

---

## 1. Executive Summary

| Milestone | Proved $\delta$-units | Open $\delta$-units | Proved % | Certified Genus Enclosure |
|---|---:|---:|---:|---|
| Paper 4 v1.0.0 (`26 Nov`) | 292,970 / 302,909 | 9,939 | 96.72 % | $6{,}631 \le g(C) \le 16{,}570$ |
| `P4-06` baseline (`27 Nov`) | 296,631 / 302,909 | 6,278 | 97.93 % | $6{,}631 \le g(C) \le 12{,}909$ |
| `T5` Codex-audited (`28 Nov`) | 300,503 / 302,909 | 2,406 | 99.21 % | $6{,}631 \le g(C) \le 9{,}037$ |
| **Post-T5 Push (`28 Nov`, this work)** | **302,117 / 302,909** | **792** | **99.74 %** | **$6{,}631 \le g(C) \le 7{,}423$** |

**Disjoint breakdown of the `+1,614` new units over `T5` (`certs/P4_PUSH_MASTER_CERT.json`):**

| Stratum / Theorem | Centres | Open after T5 | New Proved | Still Open | Certificate |
|---|---:|---:|---:|---:|---|
| `Theorem PQ-All` ($P(R)Q(R)=0$, fin $\bar b\ne -2$) | 54 | 1,340 | **+728** | 612 | `certs/theorem_pq_all_cert.json`, `certs/pq_all_dvr_cert.json` |
| `Theorem PQ-All` ($P(R)Q(R)=0$, $b=\infty$) | 2 | 324 | **+312** | 12 | `certs/theorem_pq_all_cert.json`, `certs/pq_all_dvr_cert.json` |
| `Lemma C1` (`R^1 reg^4`) | 3 | 136 | **+136** | 0 | `certs/new_cluster_lemmas_cert.json`, `certs/other122_new_clusters_cert.json` |
| `Lemma P3` (`{0,25,inf}^3 R^1 reg^1`) | 5 | 90 | **+90** | 0 | `certs/new_cluster_lemmas_cert.json`, `certs/other122_new_clusters_cert.json` |
| `Lemma PQ13R1` (`PQ^1 PQ^3 R^1`) | 2 | 76 | **+76** | 0 | `certs/other122_pq13r1_cert.json` |
| `Lemma P1R3` (`{0,25,inf}^1 R^1 reg^3`) | 6 | 64 | **+64** | 0 | `certs/new_cluster_lemmas_cert.json`, `certs/other122_new_clusters_cert.json` |
| `Lemma P1R2` (`{0,25,inf}^1 R^2 reg^2`) | 9 | 60 | **+60** | 0 | `certs/new_cluster_lemmas_cert.json`, `certs/other122_new_clusters_cert.json` |
| `Lemma P2R2` (`{0,25,inf}^2 R^2 reg^1`) | 8 | 60 | **+60** | 0 | `certs/new_cluster_lemmas_cert.json`, `certs/other122_new_clusters_cert.json` |
| `Lemma PQ11R3` (`PQ^1 PQ^1 R^3` / `PQ^1(d2)`) | 4 | 60 | **+60** | 0 | `certs/other122_pqk_cert.json` |
| `Lemma P2reg2` (`{0,25,inf}^2 R^1 reg^2`) | 8 | 40 | **+28** | 12 | `certs/new_cluster_lemmas_cert.json`, `certs/other122_new_clusters_cert.json` |
| Remaining untouched `other_122` (`PQ^1 PQ^2 R^2` 72, `PQ^2 PQ^2` 32, etc.) | 20 | 156 | 0 | 156 | — |
| **Total post-T5 delta** | **101 targeted (85 positive gain)** | **2,406** | **+1,614** | **792** | **`6,631 <= g(C) <= 7,423`** |

*Provenance & Codex Audit Note (`AUDIT_CODEX_P4_PUSH.md`):* All 58 expanded $PQ=0$ DVR ranks reproduce the earlier referee receipt (`jet_replay_pq_cert.json`) and were freshly recomputed both here (with 12 Weierstrass cross-checks) and independently by OpenAI Codex (`gpt-6.2-astra`) in `AUDIT_CODEX_P4_PUSH.md` (which additionally verified row 14 $\delta=6: 1\to 4$, all 45 `other_122` ranks, all 203 PQ + 114 `other_122` branch coverages via Nakayama's lemma, and all 1,271 generator orders), certifying **`6,631 <= g(C) <= 7,423`**. Every mathematical and code finding from `AUDIT_CODEX_P4_PUSH.md` (the finite-chart `+1/(25-z)` sign in `PQ11R3`, the rescaled `(L3)` proof of `PQ13R1` Case 1, the stronger P3 triple-collapse remainder ideal, L2 opposite-leading-term & $b=\infty$ scaling wording, strict F22 primitive-ramification/distinct-orbit negative self-tests, and strict SHA-256 inventory checks in `verify_p4_push.py`) has been remediated below and re-verified.

---

## 2. Theorem PQ-All — Unified All-Valuation Integrality Over $P(R)Q(R) = 0$ (`+1,040` units over T5)

**Theorem PQ-All.** Let $v$ be any rank-one valuation of $\mathbb{Q}(C)$ centered at a closed point of the arithmetic plane model above $P(R) = R^2+6R+25 = 0$ (with $\pi = P(R)$, $V = s = b-t$, $o = t$) or symmetrically above $Q(R) = R^2-6R+25 = 0$ (with $\pi = Q(R)$, $V = t$, $o = s = b-t$), with residue characteristic $p = 1{,}000{,}003$ and $e = v(\pi) > 0$. Assume Global Inputs (G1)–(G3) and Paper 4 Lemma (L3). Then:
1. **(Finite centers, $\bar{b} \ne -2$):** If $v(b) \ge 0$ and $v(b+2) = 0$, then $v(V) \ge e$; hence $V/\pi$ and $\tau_\sigma/\pi$ lie in $\mathcal{O}_v$.
2. **(Infinite centers, $b = \infty$):** If $v(b) < 0$, then $v(V/b) \ge e$; hence $V/(b\pi)$ and $\tau_\sigma/(b\pi)$ lie in $\mathcal{O}_v$.

Moreover, among all finite centers with $v(V) = 0$, the unique residue configuration compatible with (G3) is $\bar{V} = \bar{o} = -1$, i.e. $\bar{b} = -2$ (the two `R0` centers, already completely resolved at base level).

### Complete Proof (purely algebraic; zero special-branch `F04` input)
We write out the $P(R) = 0$ case; $Q(R) = 0$ is identical under swapping $(P, s) \leftrightarrow (Q, t)$.
1. **Base integrality:** By Lemma `PQ-base` (T5 Target 3), $v(s), v(t) \ge \min(0, v(b))$. Put $\beta = \max(0, -v(b)) \ge 0$, $v_{\rm rel} = v(V) + \beta \ge 0$, and $o_{\rm rel} = v(o) + \beta \ge 0$. Note that when $\beta > 0$, $V/b + o/b = 1$ implies $\min(v_{\rm rel}, o_{\rm rel}) = 0$.
2. **Reduction of $F/V$ under contradiction hypothesis $v_{\rm rel} < e$:** Using the exact $\mathbb{Z}[z, R, b, t]$-identity $F = c_0 + V c_s + o c_t$ (`p4_pq_all_theorem.py`):
   - $c_0 = \pi Q(R)[R W + (R-25) z PQ]$, so $v(\pi/V) = (e - v_{\rm rel}) + \beta > 0$;
   - $c_t = \pi (R-25)[Q(R) z P Q'(25-z) - R Q'(R) W]$, so $v(\pi o/V) = e + o_{\rm rel} - v_{\rm rel} \ge e - v_{\rm rel} > 0$;
   - $c_s \equiv -\kappa(\rho) W(z) \pmod{\pi}$, where $W(z) = P(z)Q(z)(25-z)$ and $\kappa(\rho) = (\rho - 25)Q(\rho)\rho P'(\rho)$ has norm $4{,}608{,}000{,}000$ (a $p$-unit; at $Q=0$, norm $2{,}880{,}000{,}000$).
   Hence $F/V \equiv -\kappa(\rho) W(z) \pmod{\mathfrak{m}_v}$ is primitive over $\mathcal{O}_v$, $R$ is the unique root near $\rho$, and the four roots of $F_*$ are simple pole-adjacent roots near $\{\bar\rho, \sigma, \bar\sigma, 25\}$ for $\Phi'^\sharp = k_R \Phi'/V$.
3. **Exact pole decomposition at $\{\sigma, \bar\sigma\}$:** Dividing $F/V$ by $\Omega(z) = z W(z)$ yields the exact identity (`p4_pq_all_theorem.py`):
   $$\Phi'^\sharp(z) = \frac{\rho_{\rm opp}}{z - \sigma} + \frac{\rho_{\rm opp}}{z - \bar\sigma} + \frac{P(R)Q(R)}{V}\!\left(\frac{R}{z} + \frac{R-25}{25-z}\right) + (R-25)Q(R)\!\left(P(R)\frac{P'(z)}{P(z)} - \frac{R P'(R)}{z}\right) - \frac{o}{V}(R-25)P(R)\frac{R Q'(R)}{z},$$
   where the opposite-pole residue $\rho_{\rm opp} = k_R (o/V)$ is **identically equal** at both conjugate poles $\sigma, \bar\sigma$ and satisfies $v(\rho_{\rm opp}) = e + o_{\rm rel} - v_{\rm rel} > 0$. Since all pairwise pole differences are $p$-units and $v(P(R)), v(R-\rho), v(P(R)Q(R)/V), v(\rho_{\rm opp}) > 0$, the regular part $\psi_{z_0}(z) = \Phi'^\sharp(z) - \rho_{\rm opp}/(z - z_0)$ at $z_0 \in \{\sigma, \bar\sigma\}$ satisfies $\psi_{z_0}(z) \equiv -\kappa(\rho)/z \pmod{\mathfrak{m}_v}$ in $\mathcal{O}_v[[z - z_0]]$.
4. **Exclusion of $\{\sigma, \bar\sigma\}$ self-pairing via Paper 4 Lemma (L3):** With $A'/A = -\frac{1}{2z} + \frac{1}{25-z}$ ($\gamma = 0$ at $PQ=0$, verified directly against Paper 4's rational $h = k_R \mathcal{N}/\mathcal{D}$ in `p4_pq_all_theorem.py`), Paper 4 Lemma (L3) gives
   $$h^\sharp(z_{z_0}) = \frac{1}{12 \rho_{\rm opp}} + \varepsilon(z_0), \qquad \overline{\varepsilon(z_0)} = \overline{\frac{\psi'(z_0)}{\psi(z_0)^2} - \frac{(A'/A)(z_0)}{\psi(z_0)}} = \frac{25 + z_0}{2 \kappa(\rho)(25 - z_0)}.$$
   If $\{\sigma, \bar\sigma\}$ paired with each other in (G3), the identical pole $1/(12 \rho_{\rm opp})$ cancels identically in $h^\sharp(z_\sigma) - h^\sharp(z_{\bar\sigma}) = 0$, leaving
   $$0 \equiv \overline{\varepsilon(\sigma) - \varepsilon(\bar\sigma)} = \frac{25(\sigma - \bar\sigma)}{\kappa(\rho)(25 - \sigma)(25 - \bar\sigma)} \pmod{\mathfrak{m}_v}.$$
   Its $\mathbb{Q}(i)$-norm equals $1/28{,}800{,}000{,}000$ at $P=0$ and $1/46{,}080{,}000{,}000$ at $Q=0$ — both $p$-units! Contradiction.
5. **Cross-pairing forces $\beta = 0$ and $\bar{b} = -2$:** Thus $\{\sigma, \bar\sigma\}$ must cross-pair with $\{\bar\rho, 25\}$. Comparing the four (L3) leading valuations of $h^\sharp$:
   $$v(h^\sharp(z_{\bar\rho})) = -e, \qquad v(h^\sharp(z_{25})) = -e + v_{\rm rel} - \beta, \qquad v(h^\sharp(z_\sigma)) = v(h^\sharp(z_{\bar\sigma})) = -e + v_{\rm rel} - o_{\rm rel}.$$
   Cross-pairing requires all four valuations to coincide, so $v_{\rm rel} = \beta = o_{\rm rel}$.
   - If $\beta > 0$ ($b = \infty$), this contradicts $\min(v_{\rm rel}, o_{\rm rel}) = 0$.
   - If $\beta = 0$ (finite $b$), this forces $v(V) = v(o) = 0$, and matching leading coefficients of $k_R h^\sharp$ at $\bar\rho$ ($1/12$), $25$ ($-\bar{V}/12$), and $\sigma,\bar\sigma$ ($\bar{V}/(12\bar{o})$) forces $\bar{V} = \bar{o} = -1$, hence $\bar{b} = -2$, contradicting $v(b+2) = 0$.
6. **Integrality of $\tau_\sigma/\pi$ and $\tau_\sigma/(b\pi)$:** Hence $v_{\rm rel} \ge e$. Dividing $F = c_0 + V c_s + o c_t$ by $\pi$ (in case 1) or $b\pi$ (in case 2) yields a polynomial in $\mathcal{O}_v[z]$; dividing by the monic factor $z - R \in \mathcal{O}_v[z]$ preserves integrality of all coefficients of $F_*/\pi$ (resp. $F_*/(b\pi)$). Since the Ferrari resolvent cubic $F_{\rm fer}(X) = 0$ is monic and weighted-homogeneous of degree 3 in $(X, \zeta, f_3, f_2, f_1, f_0)$, $\tau_\sigma/\pi$ (resp. $\tau_\sigma/(b\pi)$) lies in $\mathcal{O}_v$. $\square$

**Certified certificate:** `certs/theorem_pq_all_cert.json` + `certs/pq_all_dvr_cert.json` (`4,232 / 4,856` on all 58 PQ=0 centers = **`+1,040`** disjoint units over T5: `+728` finite $\bar{b}\ne -2$, `+312` at $b=\infty$; 12/12 Weierstrass cross-checks matching 100%).

---

## 3. Six New All-Valuation Cluster Lemmas on `other_122` (`certs/new_cluster_lemmas_cert.json`)

Every rule is applied strictly to centers where **every** Hensel-certified special branch has the exact stated reduced configuration (hence by `F04` lying-over, every rank-one valuation centered at that closed point inherits the exact same reduced configuration).

### 3.1 Lemma C1 (`R^1 reg^4`, 136 open units)
- **Setup:** $R$ is simple; all four roots $\eta_1, \eta_2, \eta_3, \eta_4$ of $F_*$ collapse to a regular point $c \ne r_0$ away from the poles; $\zeta$ is a unit. Put $D = \min_{i < j} v(\eta_i - \eta_j) > 0$.
- **Claim:** In the (G3) pairing $\{\eta_1,\eta_2\}|\{\eta_3,\eta_4\}$, $v(\eta_1-\eta_2) = v(\eta_3-\eta_4) = D$, so $v(\Pr) = 4D$ **exactly**.
- **Proof:** Partition $\{\eta_i\}$ modulo distances $> D$ and apply cluster identity (M) ($m=4$):
  - `1+1+1+1` (equal depth): immediate.
  - `3+1` ($\{a,b,c\}$ at depth $> D$, singleton $d$): $q_4(X,X,X) = -126 X^4$ gives $v(h(d)) = -5D$. On $\{a,b,c\}$: if $\{b,c\}$ is a deeper sub-pair ($C_2 > C_1 > D$), $h(b) = -h(c)(1+o(1))$ of order $-D-C_1-3C_2$ is strictly deepest with opposite signs (impossible); if $\{a,b,c\}$ has equal mutual depth $C > D$, then $q_4(X,Y,Z) = -2X^2(10Y^2+11YZ+10Z^2) + O(XC^3)$. For one root $a$ to match $d$ ($v(h(a)) = -5D > -D-4C$), its initial form $q_3(a)$ must vanish while $h(b)=h(c)$ at leading order; this is excluded by the exact $\mathbb{F}_p$-nonzero resultants $\Res(q_3(1,1-s), q_3(s,s-1)) = 317{,}520$, $q_3(1,-1) = 9$, and $\Res(q_3(1,s), 10s^4-41s^3+72s^2-41s+10) = 119{,}246{,}400$.
  - `2+1+1` ($\{a,b\}$ at depth $C > D$): at $a,b$, $q_4(x_1,x_2,0) = -20 x_1^2 x_2^2$ and $e_3$ flips sign, giving $h(a) = -h(b)(1+o(1))$ of order $-2D-3C < -5D \le v(h(c)), v(h(d))$, impossible.
  - `2+2` ($\{a,b\}$ at $C_1 > D$, $\{c,d\}$ at $C_2 > D$): by the same opposite-sign leading term, $a,b$ cannot pair with each other nor $c,d$ with each other, forcing cross-pairing $\{a,c\}|\{b,d\}$, where both paired differences have exact valuation $D$.
- **Integral generators:** With centroid $c_4 = -f_3/(4\zeta)$ ($4,\zeta \in \mathcal{O}_v^\times$), every $g_k$ satisfies $v(g_2)\ge 2D, v(g_1)\ge 3D, v(g_0)\ge 4D$, and $v(F_{\rm fer}')\ge 4D, v(S), v(\tau_{\rm bary})\ge 2D, v(I)\ge 4D, v(J)\ge 6D$, making all 15 $\Pr$-normalized ratios integral. $\square$

### 3.2 Lemma P1R2 (`{0,25,inf}^1 R^2 reg^2`, 60 open units)
- **Setup:** Simple pole root $\xi$ at $z_0\in\{0,25,\infty\}$ ($\gamma\in\{-1/2,-1\}$, where (L3) on the primitive scaled phase $\Phi'^\sharp$ — equal to $\Phi'/b$ at $b=\infty$ centers, with $h^\sharp = b h$ — gives $v(h^\sharp(\xi)) = -E$, $E = v(\xi)$ since $6\gamma^2+6\gamma+1 \in \{-1/2, 1\}$ are $p$-units), regular 2-cluster $\{R,\eta_0\}$ ($v(h^\sharp(\eta_0)) = -3d$), and regular 2-cluster $\{\eta_1,\eta_2\}$ ($h^\sharp(\eta_1) = -h^\sharp(\eta_2)(1+o(1))$, opposite leading terms of order $-3D$ by (L2)).
- **Proof:** By (L2), $\{\eta_1,\eta_2\}$ cannot pair with each other, forcing cross-pairing $\{\xi,\eta_1\}|\{\eta_0,\eta_2\}$. Equating valuations gives **$d = D$ and $E = 3d$** exactly. Hence $v(g_{p,0}) = 3d$, $v(g_{R,0}) = d$, $v(F_{\rm fer}') = d$, $v(\vartheta_p)\ge -3d$, $v(\vartheta_R)\ge -d$ (finite pole) or $-3d$ (infinite pole). $\square$

### 3.3 Lemma P1R3 (`{0,25,inf}^1 R^1 reg^3`, 64 open units)
- **Setup:** Simple pole root $\xi$ ($v(h^\sharp(\xi)) = -E$ by (L3), using $h^\sharp = b h$ at $b=\infty$ centers), simple $R$, regular 3-cluster $\{\eta_1,\eta_2,\eta_3\}$.
- **Proof:** $\xi$ pairs with some $\eta_i$ and $\{\eta_j,\eta_k\}$ pair with each other. By Lemma `C2` (`t5_T2_lemma_C2.py`), $\{\eta_1,\eta_2,\eta_3\}$ must have equal mutual depth $D$ with $v(h^\sharp(\eta_i)) = -4D$ exactly; matching $h^\sharp(\xi)=h^\sharp(\eta_i)$ gives **$E = 4D$** exactly. Working in the pole-adapted quartic $g_p$ (inverted at $\infty$ so leading coefficient is a unit), $v(g_{p,0}) = 4D$, $v(F_{\rm fer}') = v(\Pr) = 2D$, $v(\tau_{\rm bary})\ge D$, $v(\vartheta_p)\ge -4D$. $\square$

### 3.4 Lemma P2R2 (`{0,25,inf}^2 R^2 reg^1`, 60 open units)
- **Setup:** Double pole cluster $\{\xi_1,\xi_2\}$ ($\gamma\in\{-1/2,-1\}$), regular 2-cluster $\{R,\eta_1\}$ ($v(h^\sharp(\eta_1)) = -3d$), simple regular root $r_1$ ($h^\sharp(r_1)\in\mathcal{O}_v$ by (L1)).
- **Proof:** Since $h^\sharp(r_1)$ is integral and $v(h^\sharp(\eta_1))=-3d<0$, $r_1$ pairs with one pole root (say $\xi_1$, making $h^\sharp(\xi_1)$ integral) and $\eta_1$ pairs with $\xi_2$. By (L4), $q_\gamma(1,0), q_\gamma(0,1)$ are $p$-units, so integrality of $h^\sharp(\xi_1)$ forces $v(\xi_1)=v(\xi_2)=:E$ and $q_\gamma(s,1)=0$ for $s=\overline{\xi_1/\xi_2}$. Since $\Res(q_\gamma(s,1),q_\gamma(1,s))\in\{-500,19360\}$, $q_\gamma(-1,1)\in\{2,-16\}$, and $q_\gamma(1,1)=-10$ are all $p$-units, $v(\xi_1+\xi_2)=v(\xi_1-\xi_2)=E$ and $v(h^\sharp(\xi_2))=-2E$ exactly. Matching $h^\sharp(\xi_2)=h^\sharp(\eta_1)$ yields **$2E = 3d$**, so $v(g_{p,0})=3d$, $v(g_{p,1})=v(F_{\rm fer}')=\frac32 d$, $v(g_{R,0})=d$, $v(\vartheta_p)\ge -\frac32 d$. $\square$

### 3.5 Lemma P2reg2 (`{0,25,inf}^2 R^1 reg^2`, 40 open units)
- **Setup:** Double pole cluster $\{\xi_1,\xi_2\}$ ($\gamma\in\{-1/2,-1\}$) and regular 2-cluster $\{\eta_1,\eta_2\}$ ($h^\sharp(\eta_1)=-h^\sharp(\eta_2)(1+o(1))$, opposite leading terms of order $-3d$ by (L2)).
- **Proof:** By (L2), cross-pairing $\{\xi_1,\eta_1\}|\{\xi_2,\eta_2\}$ is forced, so $h^\sharp(\xi_1)=-h^\sharp(\xi_2)(1+o(1))$ of common order $-3d$. Unequal depths $v(\xi_1)\ne v(\xi_2)$ give distinct (L4) orders $-2\min$ vs $-v(\xi_1)-v(\xi_2)$, so $v(\xi_1)=v(\xi_2)=:E$.
  - If $v(\xi_1-\xi_2) = E$ (equal depth): $h^\sharp(\xi_1)+h^\sharp(\xi_2)=o(h^\sharp(\xi_1))$ gives $q_\gamma(s,1)-sq_\gamma(1,s) = (s-1)P_\gamma(s) = 0$. At $\gamma=-1/2$, $P_{-1/2}(s) = -\frac12(s-1)^2$ has no root $s\ne 1$ (equal depth impossible!); at $\gamma=-1$, $P_{-1}(s)=s^2-14s+1$ satisfies $P_{-1}(-1)=16\ne 0$ and $\Res(P_{-1},q_{-1})=1936\ne 0\pmod p$, giving $3d=2E$, $v(\xi_1+\xi_2)=E$, $v(F_{\rm fer}')=E+d=\frac53 E$.
  - If $v(\xi_1-\xi_2)=C>E$ (tight pole pair): $s=1\ne -1$ gives $v(\xi_1+\xi_2)=E$, $v(h^\sharp(\xi_i))=E-3C=-3d\implies 3d=3C-E>2E$, and $v(F_{\rm fer}')=C+d=2d+E/3>\frac53 E$.
  In **both** alternatives, $v(g_{p,0})=2E$, $v(g_{p,1})=E$, $v(\vartheta_p)\ge -E$, and $v(F_{\rm fer}')\ge \frac53 E$, so $g_{p,1}^2/g_{p,0}$, $g_{p,0}/g_{p,1}^2$, $g_{p,1}\vartheta_p$, $F_{\rm fer}'\vartheta_p$, $F_{\rm fer}'/g_{p,1}$, $(F_{\rm fer}')^3/g_{p,0}^2$, and $(F_{\rm fer}')^6/g_{p,0}^5$ are all integral. $\square$

### 3.6 Lemma P3 (`{0,25,inf}^3 R^1 reg^1`, 90 open units)
- **Setup:** Triple pole cluster $\{x, y, z\}$ ($\gamma\in\{-1/2,-1\}$) and simple regular root $r_1$ ($h^\sharp(r_1)\in\mathcal{O}_v$).
- **Proof:** $r_1$ pairs with one pole root (say $x$, so $h^\sharp(x)\in\mathcal{O}_v$) and $\{y,z\}$ pair with each other ($h^\sharp(y)=h^\sharp(z)$). Using Paper 4 Eq. (eq:triple) $96 y (y-x)^3(y-z)^3 B^3 h^\sharp(y) = B^2 Q_\gamma(x,y,z) + \Theta$ (re-verified in `p4_new_cluster_lemmas.py` with $\Theta$ of degree $\ge 5$ and $i,k\le 2, j\ge 1$):
  - All 5 unequal-depth orderings are excluded by $p$-unit extreme coefficients ($[x^4]Q_x\in\{-164,-272\}$, $[y^2z^2]Q_x\in\{4,-8\}$, $[x^2y^2]Q_x\in\{-36,-96\}$, tight $-80$, and $\Res(q_B(1,s),q_B(s,1))\in\{-2048000,79298560\}$).
  - Hence $v(x)=v(y)=v(z)=:E$. Tight sub-pairs $\{x,y\}$ ($Q_x(1,1,p_3)=-80(p_3-1)^2$) and $\{y,z\}$ ($Q(1,s,s)=-80s^2(s-1)^2$, opposite signs) are excluded. For triple collapse around a nonzero $c_0$ ($t = y, a = y-x, b = y-z$ with $C=\min(v(a),v(b))>E=v(t)$), `p4_new_cluster_lemmas.py` verifies both $Q_\gamma = -8t^2(10a^2+11ab+10b^2) + (96\gamma+88)tab(a+b) - (48\gamma^2+48\gamma+8)a^2b^2$ and that every monomial of $\Theta$ lies in the ideal $(t^2a^2b^2,\ t^2a^2b,\ t^2ab^2,\ ta^2b^2)$, giving a strict error gap $> 2E+2C$ regardless of collapse depth; nested tighter pairs have opposite deepest initials, and an equidistant inner triple is excluded by Lemma C2's resultant.
  - At equal depth with distinct nonzero residues $(1, p_2, p_3)$, $\mathbb{F}_p$-Gröbner bases verify $1 \in (Q_x(1,p_2,p_3),\ p_3(p_3-1)^3 Q(1,p_2,p_3) + p_2(p_2-1)^3 Q(1,p_3,p_2),\ T\cdot\mathrm{dist}-1,\ e_j)$ for both $e_1=1+p_2+p_3$ and $e_2=p_2+p_3+p_2p_3$ at both $\gamma\in\{-1/2,-1\}$.
  - Therefore $v(g_{p,0})=3E$, $v(g_{p,1})=2E$, $v(g_{p,2})=E$, $v(F_{\rm fer}')=v(\Pr)=2E$, $v(\vartheta_p)\ge -E$ **exactly**. $\square$

---

## 4. Two New $PQ^k$ Cluster Lemmas on `other_122` (`PQ11R3` & `PQ13R1`)

### 4.1 Lemma PQ11R3 (`PQ^1 PQ^1 R^3` & `PQ^1 PQ^1 R^3 | PQ^1(d2) R^3`, 60 open units)
At each of the 4 finite closed points above $P(R)Q(R)\ne 0$ where every special branch has reduced configuration `PQ^1 PQ^1 R^3` (or `PQ^1(d2) R^3`), the vanishing pole residue $V\in\{s,t\}$ is identical at the two conjugate poles $\rho, \bar\rho$ of $X\in\{P,Q\}$, while the reduced regular part $\psi(z) = \alpha/z + 1/(25-z) + o\,O'(z)/O(z)$ (verified stationary $\psi(r_0) = 0$) is uniquely fixed modulo $\mathfrak{m}_v$ by the closed point (`F04`). Direct exact computation in $K[z]/(X(z))$ (`p4_pq11r3_cert.py`, corrected sign verified against `AUDIT_CODEX_P4_PUSH.md` §3) certifies $N(\psi)\ne 0$ and $[z]\varepsilon\ne 0$ (`460980r+129737`, `353811r+939800`, `814243`, `275856`) at all 4 closed points, excluding $\{z_\rho,z_{\bar\rho}\}$ self-pairing by Paper 4 Lemma (L3). Cross-pairing $\{z_\rho,\eta_1\}|\{z_{\bar\rho},\eta_2\}$ forces $h(\eta_1)=+h(\eta_2)(1+o(1))$ of order $-v(V)$; by (M) ($m=3$), this excludes unequal depth and tight pairs, forcing equal depth $v(a)=v(b)=v(a-b)=e'$, $v(V)=4e'$, $v(g_{R,0})=2e'$, $v(g_{R,1})\ge e'$, $v(F_{\rm fer}')=e'$, and $v(\vartheta_R)\ge -e'$. Certified `60/60` (`open=0`) in `certs/other122_pqk_cert.json`. $\square$

### 4.2 Lemma PQ13R1 (`PQ^1 PQ^3 R^1`, 76 open units)
At each of the 2 deg-2 closed points above $P(R)Q(R)\ne 0$ where every special branch has reduced configuration `PQ^1 PQ^3 R^1` (simple root $z_\rho$ at $\rho$ and triple pole cluster $\{x,y,z\}$ at $\bar\rho$ for the conjugate roots of $X\in\{P,Q\}$ with vanishing residue $V$), near $\bar\rho$ we have $w\Phi'(w) = V + O(w) = (w-x)(w-y)(w-z)B(w)$, hence $V = -B(0)xyz$ and $v(V)=v(x)+v(y)+v(z)$. Let $x$ pair with $z_\rho$ (so $h(x)=h(z_\rho)=+\frac{1}{12V}(1+o(1)) = \frac{-1}{12 B(0)xyz}(1+o(1))$ by (L3) at $\gamma=0$) and $\{y,z\}$ pair with each other ($h(y)=h(z)$). Using Paper 4 Eq. (eq:triple) at $\gamma=0$ ($Q_0(x,y,z) = -8(9x^2yz+x^2z^2-29xy^2z+9xyz^2+10y^4)$):
1. $v(x)>\max(v(y),v(z))$:
   - If $v(x) > v(y) = v(z)$, then $Q_0(0,y,z)=-80y^4$ gives $h(y)=\mp\frac{5}{6B(y-z)^3}(1+o(1))=-h(z)(1+o(1))$ (opposite leading terms) $\to$ excluded.
   - If $v(x) > v(y) > v(z)$ (symmetrically $v(x) > v(z) > v(y)$), rescale $u = w/y$ and $S = B(0)y^2 z$ ($v(S) > 0$). Dividing $y\Phi'(yu)$ by $S$ produces small pole residue $\lambda = V/S$ ($v(\lambda)=v(x)-v(y)>0$), regular part $\psi(u)\equiv 1-u\pmod{\mathfrak{m}_v}$, and transformed regular amplitude $y(A'/A)(\bar\rho+yu)\equiv 0\pmod{\mathfrak{m}_v}$. Applying Lemma (L3) ($\gamma=0$, certified in `p4_new_cluster_lemmas.py`) gives $S(h(x) - \frac{1}{12V})\equiv -1\pmod{\mathfrak{m}_v}$, whereas at the exterior simple pole $h(z_\rho)-\frac{1}{12V}\in\mathcal{O}_v$ implies $S(h(z_\rho)-\frac{1}{12V})\equiv 0\pmod{\mathfrak{m}_v}$, contradicting $h(x)=h(z_\rho)$ $\to$ excluded!
2. $v(x)<\min(v(y),v(z))$: $v(h(x))=-3v(x)>-v(V)$ $\to$ excluded.
3. $v(y)<v(x)<v(z)$ (symm.): $v(h(y))=-3v(y)>-v(z)-v(x)-v(y)=v(h(z))$ $\to$ excluded.
4. $v(x)=v(y)=E<v(z)$ (symm.): non-tight gives $Q_0(x,y,0)=-80y^4 \implies v(h(y))=-3E>-2E-v(z)=v(h(z))$; tight ($v(x-y)=C>E$) gives $h(z)=+\frac{1}{12V}(1+o(1))=h(x)(1+o(1))$ while $h(y)=-h(x)(1+o(1))$ (opposite sign to $h(z)$, $p\ne 2$) $\to$ excluded.
5. $v(z)=E_1<v(x)=v(y)=E_2$ (symm.): tight gives $v(h(x))=-E_1+E_2-3C<-E_1-2E_2=-v(V)$; non-tight requires $[z^2]Q_0(x,y,z)=-8x(9y+x)=0 \implies x\equiv -9y$, at which $h(x)-h(z_\rho) = \frac{-1}{100 B y^2 z}(1+o(1))\ne 0$ ($100\not\equiv 0\pmod p$) $\to$ excluded.
6. Therefore $v(x)=v(y)=v(z)=:E$. Matching $h(x)=\frac{-1}{12Bxyz}$ gives $H_x(x,y,z):=yz Q_0(y,x,z)+8(x-y)^3(x-z)^3 = 0$. Tight $\{x,y\}$ ($H_x(1,1,p_3)=-80p_3(p_3-1)^2$), tight $\{y,z\}$ ($Q_0(1,s,s)=-80s^2(s-1)^2$, opposite leading terms), and triple collapse around $c_0\ne 0$ (rescaling by minimum separation makes $h(z_\rho)$ reduce to $0$; L2 excludes a deeper subpair and Lemma C2's resultant excludes an equidistant inner triple) are all excluded; at equal depth, $\mathbb{F}_p$-Gröbner bases prove $e_1=1+p_2+p_3\ne 0$ and $e_2=p_2+p_3+p_2p_3\ne 0$ (`p4_pq13r1_cert.py`). Hence $v(V)=3E$, $v(F_{\rm fer}')=v(\Pr)=2E$, and $v(\tau_{\rm bary})\ge E$ **exactly**. Certified `76/76` (`open=0`) in `certs/other122_pq13r1_cert.json`. $\square$

---

## 5. Reproduction & Read-Only Verification

```powershell
python -B p4_pq_all_theorem.py          # SymPy cert for Theorem PQ-All
python -B p4_pq_dvr_replay.py           # 58 PQ=0 centers + 12 Weierstrass cross-checks
python -B p4_new_cluster_lemmas.py      # SymPy/Groebner certs for C1, P1R2, P1R3, P2R2, P2reg2, P3
python -B p4_apply_new_clusters.py      # 39 other_122 centers (Hensel + Weierstrass)
python -B p4_pq11r3_cert.py             # 4 PQ11R3 centers (exact L3 eps_diff + Hensel + Weierstrass)
python -B p4_pq13r1_cert.py             # 2 PQ13R1 centers (SymPy/Groebner + Hensel + Weierstrass)
python -B build_p4_push_master.py       # Assemble certs/P4_PUSH_MASTER_CERT.json
python -B verify_p4_push.py             # Strictly read-only verifier (writes 0 files)
```
