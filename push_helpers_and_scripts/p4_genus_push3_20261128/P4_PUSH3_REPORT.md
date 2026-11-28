# Paper 4 Exact Genus Push-3 — Complete 100% Local $\delta$-Closure (`g(C) = 6,631`)

**Working directory:** `push_helpers_and_scripts/p4_genus_push3_20261128/`  
**Cross-Model Codex High-Reasoning Audit Status:** [AUDIT_CODEX_P4_PUSH3.md](AUDIT_CODEX_P4_PUSH3.md) (**`PASS_WITH_CAVEATS` — independently certified ALL `+46 / 46` new $\delta$-units**, `302,909 / 302,909` (`open = 0`), and exact genus **`g(C) = 6,631`** assuming Paper 4 Global Inputs `G1–G3`, including an independent third-method CRT primitive-element witness recovering full $\mathbb{F}_p$-image dimensions `122, 720, 1304, 1616` on all 8 centres; ALL 10 audit findings — stand-alone validator `B1`, moderate `M1–M5`, and minor `m1–m4` — are remediated in this hardened revision).  
**Scope & Main Result:** Closes ALL **`46 / 46`** remaining open $\delta$-units left after frozen Push-2 (historical Codex audit receipt `AUDIT_CODEX_P4_PUSH2.md` recorded `a970453c…`; Push-3 pins the subsequent hardened Push-2 master `a7301383…` and both consumed Push-2 ledgers) across all **8** remaining singular closed centres (`2 PQ22R1` + `2 PQ-11` + `2 PQ-inf` + `2 PQ-b0`) using **9** elementary all-valuation integral functions valid for **every** rank-one valuation (discrete or non-discrete):
$$\mathbf{302{,}909 \; / \; 302{,}909 \;\; (100.000000\%,\;\; \mathrm{open} = 0)} \quad\Longrightarrow\quad \mathbf{g(C) = 6{,}631}$$
*(assuming Paper 4's original Global Inputs `G1–G3` from `paper/main.tex`: `(G1)` function field $\mathbb{Q}(\Gamma)=\mathbb{Q}(C)=\mathbb{Q}(R,b)$, bidegree $(1156, 269)$ with plane-model arithmetic genus $p_a = 1155 \cdot 268 = 309{,}540$, and geometrically integral same-bidegree reduction mod $p = 1{,}000{,}003$; `(G2)` degree-269 special cover, different of degree $13{,}798$ giving $g(E_p) = 6{,}631$, and singularity census with total special-fiber $\delta = 302{,}909$; `(G3)` generic $(2,2,1)$ correction partition and elimination polynomials $\widehat\Sigma_1, \widehat\Sigma_2$. Smoothness / good reduction of the arithmetic normalization over $\mathbb{Z}_{(p)}$ is then a **consequence** of closing all $302{,}909$ local arithmetic defects to zero, not an input!)*

---

## 1. Complete Historical Progression to `100.000%` (`open = 0`)

| Milestone | Proved $\delta$-units | Open $\delta$-units | Proved % | Certified Genus Enclosure |
|---|---:|---:|---:|---|
| Paper 4 v1.0.0 (`26 Nov`) | 292,970 / 302,909 | 9,939 | 96.720 % | $6{,}631 \le g(C) \le 16{,}570$ |
| `P4-06` baseline (`27 Nov`) | 296,631 / 302,909 | 6,278 | 97.927 % | $6{,}631 \le g(C) \le 12{,}909$ |
| `T5` Codex-audited (`28 Nov`) | 300,503 / 302,909 | 2,406 | 99.206 % | $6{,}631 \le g(C) \le 9{,}037$ |
| `Push-1` Codex-audited (`28 Nov`) | 302,117 / 302,909 | 792 | 99.739 % | $6{,}631 \le g(C) \le 7{,}423$ |
| `Push-2` Codex-audited (`28 Nov`) | 302,863 / 302,909 | 46 | 99.985 % | $6{,}631 \le g(C) \le 6{,}677$ |
| **Push-3 (`28 Nov`, this work)** | **302,909 / 302,909** | **0** | **100.000 %** | **$g(C) = 6{,}631$ (exact!)** |

---

## 2. Exact Breakdown of the Final `+46 / 46` Disjoint Units (`8 / 8` Centres Closed)

| Stratum / Theorem | Centres | Push-2 | Push-3 | New over Push-2 | Open After | New All-Valuation Generators (`9` total) | Independent Cross-Check |
|---|---|---:|---:|---:|---:|---|---|
| **`PQ22R1_close`** (`other_122`, $d=61$, `geo=1`) | 2 (`h=[818182,1]`, `[857149,1]`) | 56 / 61 | **61 / 61** | **+10** | **0** | `V^2/Dc`, `a1^4/Dc`, `V*Fd*t_in^2/Dc` | Dual Weierstrass == DVR (`61 == 61`; ambient $\mathbb{F}_p$-dim `122`) + Nakayama + `8/8` F22 |
| **`PQ-11_close`** (`PQ=0`, $d=180$, `geo=2`) | 2 (`P=0 #25`, `Q=0 #23`) | 177 / 180 | **180 / 180** | **+12** | **0** | `grb1*V/(gR0*Dc)`, `grb1*w/pi` | Two closure schedules (`image_rank` == sequential closure, ambient `720 == 720`, sharing FLINT RREF) + Codex CRT witness `720` + Nakayama + `8/8` F22 |
| **`PQ-inf_close`** (`PQ=0`, $b=\infty$, $d=326$, `geo=2`) | 2 (`P=0 #28`, `Q=0 #28`) | 325 / 326 | **326 / 326** | **+4** | **0** | `pi/w` | Defect `652/652` (ambient $\mathbb{F}_p$-dim `1,304`) + Codex CRT witness `1,304` + 24/24 Ferrari cubic + Nakayama + `8/8` F22 |
| **`PQ-b0_close`** (`PQ=0`, $b=0$, $d=404$, `geo=2`) | 2 (`P=0 #24`, `Q=0 #22`) | 399 / 404 | **404 / 404** | **+20** | **0** | `pi*thR`, `Dc/(pi+Dc^2)`, `grb1/(Fd+grb1^2)` | Defect `808/808` (ambient $\mathbb{F}_p$-dim `1,616`) + Codex CRT witness `1,616` + 38/38 Ferrari cubic + Nakayama + `8/8` F22 |
| **Grand Total Push-3** | **8 centres (`107` branches)** | **Open: 46** | **100 % Closed** | **+46 / 46** | **0** | **9 generators total** | **All 8/8 centres certified, `open = 0`** |

---

## 3. Summary of the Four All-Valuation Closure Theorems

Full line-by-line proofs (valid for all rank-one valuations including non-discrete valuations, with zero additive $o(1)$ traps on tight pairs) are recorded in:
- **Stream 1 (`PQ22R1` & `PQ-11`, `+22/22`):** [STREAM1_PROOFS.md](STREAM1_PROOFS.md) · [push3_stream1_sym.json](certs/push3_stream1_sym.json) · [push3_stream1_cert.json](certs/push3_stream1_cert.json)
- **Stream 2 (`PQ-inf` & `PQ-b0`, `+24/24`):** [STREAM2_PROOFS.md](STREAM2_PROOFS.md) · [push3_stream2_sym.json](certs/push3_stream2_sym.json) · [push3_stream2_cert.json](certs/push3_stream2_cert.json)

### 3.1 Theorem `PQ22-TightTight` (`PQ22R1`, `+10 / 10`)
At both `PQ22R1` closed points ($r_0 = 25/11, b_0 = 3/16$ for $X = P$; $r_0 = -25/7, b_0 = -3/10$ for $X = Q$), tight-tight cross-pairing $x_{1,2} = \rho + x_0(1 \pm t)$, $y_{1,2} = \bar\rho + y_0(1 \pm s)$ is ruled out purely algebraically in the local rational ring $\mathscr{R} = \mathcal{O}_v[x_0, t]_{(\mathfrak{m}_v, x_0, t)}$:
- Clearing the unit denominator $D_{\rm unit}(x_0, t) = 192(1-t^2)^2 B_\rho^{\rm true}(x_0(1+t))^3 B_\rho^{\rm true}(x_0(1-t))^3$ gives even-in-$t$ rational elements $A(x_0, t) = t^2 V(h_+ + h_-) = \frac14 - \frac16 t^2 + x_0 R_1$ and $D(x_0, t) = t^3 V(h_+ - h_-) = \frac{3t^2 - 5}{24} + x_0 R_D$.
- Equating $A/t^2 = A'/s^2$ cancels $-\frac16$ identically and yields $v(s^2 - t^2) \ge v(x_0) + 2v(t) > v(x_0)$ uniformly for all $v(t) > 0$.
- Equating the swap-invariant ratio $\mathcal{I}(x_0, t) = \frac{25}{9} A^3 / D^2$ (with universal $\mathcal{I}(0, t) = \frac{25(3-2t^2)^3}{27(5-3t^2)^2}$ and $\left.\partial_{x_0}\mathcal{I}\right|_{(0,0)} = \kappa^{\rm true} = 6a_0 - 4 B_1^{\rm true}/B_0^{\rm true}$, SymPy-certified independent of $B_2, B_3, a_1, a_2$) forces $\kappa(\rho)^2/\Phi''_0(\rho) \equiv \kappa(\bar\rho)^2/\Phi''_0(\bar\rho) \pmod{\mathfrak{m}_v}$.
- Both exact $\mathbb{Q}(i)$ and $\mathbb{F}_p[\rho]/(X(\rho))$ evaluations certify nonvanishing $p$-unit differences: $\frac{24{,}356{,}988\,i}{148{,}877}$ ($P$) and $\frac{3{,}322{,}863\,i}{97{,}556}$ ($Q$).
- With all tight pairs excluded, $v(\mathrm{Dc}) = 4a \in [v(V), 2v(V)]$ exactly across all remaining regimes, making `V^2/Dc`, `a1^4/Dc`, and `V*Fd*t_in^2/Dc` unconditionally all-valuation integral and advancing both centres from `56/61` to **`61/61`** (dual Weierstrass == DVR).

### 3.2 Theorem `PQ-11-Close` (`PQ = 0, d = 180`, `+12 / 12`)
Across all 5 Codex-certified Push-2 valuation profiles `(1a), (1b), (2a), (2b-i), (2b-ii)`, $v(\widetilde{g}_{\bar\rho, 1}) \ge v(x)$ unconditionally while $\widetilde{g}_{R,0}$, $\mathrm{Dc}$, and $\pi$ have exact zero-cancellation valuations. Hence `grb1*V/(gR0*Dc)` (min valuations $0, \frac13, 0, \frac12, 2$) and `grb1*w/pi` (min valuations $1, 0, 1, \frac12, 3$) are unconditionally all-valuation integral, advancing both `P=0 #25` and `Q=0 #23` from `177/180` to **`180/180`** (`720 == 720` primary DVR & independent closure).

### 3.3 Theorem `PQ-inf-Close` (`PQ = 0, b = \infty, d = 326`, `+4 / 4`)
For any valuation with $v(w) > 0$, $\bar\ell = \bar w = 0$ and $\bar o^\sharp = 1$ uniquely fix $\overline{\widetilde{F}_*(z)} = C_\rho(z-25)(z-\rho)(z-\bar\rho)(z-r_1)$ with certified $p$-unit $\mathbb{Q}(i)$-norms ($r_1 = \pm\frac{63}{13} \pm \frac{16}{13}i$). Bounded $r_1$ must pair with $\xi_\rho$, forcing $v(h^\sharp(\xi_\rho)) \ge 0$; if $v(w) > e$, Rescaled (L3) (`Lemma U1(1)`) gives $v(h^\sharp(\xi_\rho)) = -v(V/b) < 0$, contradiction. Hence $v(w) \le e$, so **`pi/w`** is all-valuation integral and closes both `P=0 #28` and `Q=0 #28` from `325/326` to **`326/326`**.

### 3.4 Theorem `PQ-b0-Close` (`PQ = 0, b = 0, d = 404`, `+20 / 20`)
Across all 5 reduced cubic regimes (`0^1, R(rho)^1, inf^1, rhobar^1, opp^2`), using `Lemma U1` (exact rational-function double-pole bounds, zero additive $o(1)$ traps), Möbius invariance at $\infty$, and exact $\mathbb{Q}(i)$ $p$-unit norm certificates (including all `52/52` reduced Ferrari cubic roots across the 4 native roots $\rho$):
1. **`pi*thR`**: $v(\widetilde{g}_{R,4}) + v(\widetilde{g}_{R,0}) \le e$ in every regime (`0+0` on `0^1, rhobar^1, opp^2`; `e+0` on `inf^1`; `0+e` on `R(rho)^1`).
2. **`Dc/(pi+Dc^2)`**: $v(\widetilde{\mathrm{Dc}}) = 0$ on `0^1, R(rho)^1, inf^1` (denominator unit), and $v(\widetilde{\mathrm{Dc}}) = e$ exactly on `rhobar^1, opp^2` (so $v(\widetilde{\mathrm{Dc}}^2) = 2e > e$ and denominator has valuation $e$).
3. **`grb1/(Fd+grb1^2)`**: $v(\widetilde{F}_{\rm fer}' + \widetilde{g}_{\bar\rho,1}^2) = 0$ on all 52 reduced Ferrari roots of the 5 non-`rhobar^1` cases; on `rhobar^1`, cross-pairing gives $v(\widetilde{F}_{\rm fer}') = \frac12 e$ exact and $v(\widetilde{g}_{\bar\rho,1}) \ge \frac12 e$, so $v(\widetilde{g}_{\bar\rho,1}^2) \ge e > \frac12 e$ and denominator has exact valuation $\frac12 e$.

Adjoining these 3 generators closes both `P=0 #24` and `Q=0 #22` from `399/404` to **`404/404`**.

---

## 4. Reproduction & Strictly Read-Only Verification

```powershell
$env:PYTHONUTF8='1'
$env:OPENBLAS_NUM_THREADS='1'
cd push_helpers_and_scripts/p4_genus_push3_20261128

# Producers (write certs/*.json):
python -B p4_push3_stream1_sym.py     # PQ22-TightTight & PQ-11 symbolic/Q(i)/F_p certs
python -B p4_push3_stream1_cert.py    # 2 PQ22R1 (dual W==DVR) + 2 PQ-11 (dual closure)
python -B p4_push3_stream2_sym.py     # PQ-inf & PQ-b0 symbolic & Q(i) p-unit certs
python -B p4_push3_stream2_cert.py    # 2 PQ-inf + 2 PQ-b0 (DVR + Ferrari + Nakayama)
python -B build_p4_push3_master.py    # Assemble certs/P4_PUSH3_MASTER_CERT.json

# Strictly read-only verifier (writes 0 files, runs 8/8 F22 + 8/8 tamper controls):
python -B verify_p4_push3.py
```

**Hardened master certificate (`certs/P4_PUSH3_MASTER_CERT.json`) SHA-256:** `94b7a30e396145868c36b347852f0327a99ce18c792408d963a572e6b321911d`  
*(Historical pre-remediation master audited in [AUDIT_CODEX_P4_PUSH3.md](AUDIT_CODEX_P4_PUSH3.md): `7cc485c5ae0f0f86bcdabc3335d62a23d6716a2f674cce410bf379de6306318f`; all 10 audit findings `B1, M1–M5, m1–m4` are remediated and both streams fully regenerated in the hardened revision above.)*
