# Open-Source Dual-Route Rational Plane-Curve Genus Verifier (`oss_genus_verifier/`)

This directory contains the self-contained rational plane-curve genus verifier described in Section 5 of the manuscript (Tier C). It is deliberately kept separate from the Lean 4.33.1 algebraic descent module (`../lean/DVRConductorNoGoingUp.lean`) and its archived verification receipts (`../receipts/`).

| File | Description | Verification Scope |
|---|---|---|
| `compute_exact_genus.py` | Exact rational geometric-genus verifier for plane curves over $\mathbb{Q}$ via **two independent routes** (Route A: Noether blow-up conductor sum; Route B: generic-projection Riemann–Hurwitz via Newton–Puiseux) | Exact Python `fractions` / SymPy arithmetic (not formalized in Lean) |
| `test_new_curves.py` | Self-contained test driver certifying $C_1, C_2, C_3$, smooth/nodal cubic baselines, and infinity regressions, while embedding the SHA-256 of `../lean/DVRConductorNoGoingUp.lean` and summary fields read from `../receipts/DVRConductorNoGoingUp_VERIFICATION.json` (whose own integrity is checked by `../SHA256SUMS.txt`) | Deterministic JSON output (`NEW_CURVES_CERT.json`) |
| `make_curve3.py` | Construction script that produced the seeded septic $C_3$ | Candidate generator (independently verified by `test_new_curves.py`) |
| `NEW_CURVES_CERT.json` | Machine-readable deterministic verification receipt (`all_pass: true`) | Checked against `../SHA256SUMS.txt` |

## Algorithm and Explicit Limitations

Input: a reduced polynomial $f(x,y) \in \mathbb{Q}[x,y]$ of degree $d$ together with a smooth $\mathbb{Q}$-point (used to certify absolute irreducibility).

- **Route A (Local conductors on $\mathbb{P}^2$):** $g_A = (d-1)(d-2)/2 - \sum_P \delta_P$, computing $\delta_P = \sum_Q m_Q(m_Q-1)/2$ across infinitely near points by tangent-cone factorization and strict-transform recursion in the affine chart and infinity charts (`Y=1`, `X=1`). On $Z=0$, `infinity_singular_points` checks `[0:1:0]` directly and computes the univariate gcd of all nonzero restricted partials among $(F_X(1,y,0), F_Y(1,y,0), F_Z(1,y,0))$ (which is exact by Euler's identity in characteristic $0$ whenever $Z^2 \nmid F$).
- **Route B (Riemann–Hurwitz):** applies a deterministic fixed-seed search (up to 20,000 integer matrices $M$ with entries in $[-2,2]$ and $0 < |\det M| \le 6$, raising `Unsupported` if this search budget is exhausted) for a generic projective change of coordinates so the projection $\pi: \widetilde{C} \to \mathbb{P}^1$ has degree $d$ and is unramified over $\infty$, computing $2g_B - 2 = -2d + \sum_P (e_P - 1)$ directly from Newton–Puiseux ramification indices without using $\delta$-invariants, and separately calling `local_delta` to cross-check projective invariance and the fiber discriminant identity $v_{x_0}(\operatorname{disc}_y f') = \sum_{P\mid x_0}(e_P-1) + 2\sum_{Q\mid x_0}\delta_Q$.

**Documented limits:**
1. All singular points, multiple tangent directions, and multiple Newton residual roots encountered must be $\mathbb{Q}$-rational, and irrational branch fibers in Route B must be simple ($v(\operatorname{disc})=1$); otherwise — including whenever a nonrational multiple tangent direction (an irreducible tangent-cone factor of degree $>1$ with multiplicity $>1$), a non-reduced input, or exhaustion of the 20,000-matrix coordinate search is encountered — `Unsupported` is raised. Failed irreducibility or smooth-witness checks (e.g., reducible reduced inputs or an off-curve/singular witness) return `all_agree = false`, and CLI invocations exit with code `1` in both cases.
2. Absolute irreducibility is certified only via $\mathbb{Q}$-irreducibility plus a smooth $\mathbb{Q}$-point.
3. The Lean 4.33.1 module in `../lean/DVRConductorNoGoingUp.lean` (checked by five archived checker invocations spanning three independent codebases across four runtimes; see `../README.md`) proves abstract local-ring descent and conditional bidegree arithmetic; it does **not** formalize this Python code.

## Certified Curves (`python oss_genus_verifier/test_new_curves.py`)

| Curve | Degree | Singularities on $\mathbb{P}^2$ | $\sum \delta$ | $p_a$ | Exact Genus ($g_A = g_B =$ independent) |
|---|---:|---|---:|---:|---:|
| **$C_1$** `(y - x^2)^2 = x^5` | 5 | `[0:0:1]` ($A_4$, $\delta=2$); `[0:1:0]` ($(3,5)$-type, $\delta=4$) | 6 | 6 | **0** (rational parametrization) |
| **$C_2$** `y^3 = x^4(x-1)^2(x+1)` | 7 | `[0:0:1]` ($E_6$, $\delta=3$); `[1:0:1]` ($A_2$, $\delta=1$); `[0:1:0]` ($\delta=9$) | 13 | 15 | **2** (cyclic 3-cover of $\mathbb{P}^1$) |
| **$C_3$** (seeded septic, Appendix A) | 7 | `[0:0:1]` ordinary quadruple point ($\delta=6$); `[1:0:1]` ordinary cusp ($\delta=1$) | 7 | 15 | **8** (gonality 3, non-hyperelliptic) |

Smooth and nodal cubic baselines (`y^2 = x^3 - x + 1` $\to 1$, `y^2 = x^2(x+1)` $\to 0$) together with infinity-chart regressions (`x^2 = y^5` $\to 0$, `(x-y)^2 = (2x+y)^5` $\to 0$, and the two-infinity-node quartic `x^2 y^2 - x^2 - y^2 - xy + 1 = 0` $\to 1$) are verified in the same run.

## Reproduce from the Release Root
```bash
python oss_genus_verifier/test_new_curves.py
```
Requires Python 3 and `sympy`; no external curve archives are needed.
