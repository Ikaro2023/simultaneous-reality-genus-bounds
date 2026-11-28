"""T5 Target 3, Lemma PQ-base (symbolic part) and the regime table over P(R)Q(R) = 0.

LEMMA PQ-base.  Let v be a rank-one valuation centred at a closed point of the arithmetic
plane model above a root rho of P (resp. sigma of Q), e = v(P(R)) > 0 (resp. v(Q(R))).
Then v(t) >= min(0, v(b)).  Consequently t, tau_sigma are integral at every finite-b centre
and t/b, tau_sigma/b at every b = inf centre over PQ = 0.

Proof.  With s = b - t one has the exact identity in Z[z, R, b, t]            [decomposition]
      F = c0(z) + s c_s(z) + t c_t(z),
      c0  = P(R)Q(R) [R W + (R-25) z P Q],
      c_s = (R-25) Q(R) [P(R) z P' Q (25-z) - R P'(R) W],
      c_t = (R-25) P(R) [Q(R) z P Q' (25-z) - R Q'(R) W],     W = P(z) Q(z) (25 - z).
 Suppose v(t) < min(0, v(b)).  Then v(s) = v(t) < 0 and t/s = -1 + b/s -> -1.
 At P(R) = 0:  c0 = O(pi), c_t = O(pi) (pi = P(R)), so F/s reduces to
      -kappa W(z),  kappa = (rho-25) Q(rho) rho P'(rho)  (a unit)               [units]
 (at Q(R) = 0 symmetrically F/t -> -(sigma-25) P(sigma) sigma Q'(sigma) W).  W has the five
 distinct simple roots rho, rhobar, sigma, sigmabar, 25 (all poles of Phi'), so the root of
 F near rho is the singleton R and the four F_* roots are adjacent to the remaining poles.
 Scale Phi'^# = k_R Phi'/s (numerator F/s primitive).  The reduced Phi'^# is -kappa/z ... more
 precisely (F/s)/Omega -> -kappa W/Omega = -kappa/z, regular and nonzero at every pole z0
 in {rhobar, sigma, sigmabar, 25}: psi(z0) = -kappa/z0 is a unit.
 Residues of Phi'^#:  rhobar: k_R (value e);  sigma, sigmabar: k_R t/s (value e);
                      25: -k_R/s (value e - v(t) > e)                            [residues]
 (k_R = (R-25)P(R)Q(R) has value exactly e).  (L3) with gamma = 0 (P/Q poles) and gamma = -1
 (z = 25), both with 6g^2+6g+1 = 1 a unit, gives v(h^#) = -e at the three P/Q-adjacent roots
 and v(h^#) = v(t) - e < -e at the 25-adjacent root, which therefore has no partner in the
 2+2 matching (G3).  Contradiction.  The Ferrari cubic (monic, integral coefficients in the
 f_i in Z[R,b,t], resp. f_i/b) then gives tau_sigma (resp. tau_sigma/b).          QED
"""
import sys, json, hashlib
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint
flint.ctx.threads = 1
import sympy as sp
from p4_lemmas import fstar_symbolic, z, R, b, t
from p4_common import P as PRIME

OUT = str(Path(__file__).resolve().parent / "certs" / "T3_pq_lemma_cert.json")


def unit_in_Qi(x):
    """x in Q(i); i is not in F_p (p = 3 mod 4): unit iff the norm is a p-unit."""
    x = sp.expand(sp.nsimplify(x))
    im = sp.Rational(sp.im(x)); re = sp.Rational(sp.re(x))
    N = re * re + im * im
    num, den = sp.fraction(sp.Rational(N))
    assert int(den) % PRIME
    return int(num) % PRIME != 0, str(N)


def main():
    assert PRIME % 4 == 3
    F, f, phi1, alpha = fstar_symbolic()
    Pz = z**2 + 6 * z + 25; Qz = z**2 - 6 * z + 25
    PR = Pz.subs(z, R); QR = Qz.subs(z, R)
    W = Pz * Qz * (25 - z)
    s = sp.Symbol("s")
    c0 = PR * QR * (R * W + (R - 25) * z * Pz * Qz)
    cs = (R - 25) * QR * (PR * z * sp.diff(Pz, z) * Qz * (25 - z) - R * sp.diff(PR, R) * W)
    ct = (R - 25) * PR * (QR * z * Pz * sp.diff(Qz, z) * (25 - z) - R * sp.diff(QR, R) * W)
    assert sp.expand(F - (c0 + (b - t) * cs + t * ct)) == 0
    cert = {"decomposition": "F = c0 + (b-t) c_s + t c_t  (exact in Z[z,R,b,t])"}
    # reductions at P(R) = 0 / Q(R) = 0
    places = {}
    for name, poly, other in (("P=0", PR, QR), ("Q=0", QR, PR)):
        rho = sp.solve(poly, R)[0]
        rec = {"root": str(rho)}
        c0r = sp.expand(c0.subs(R, rho)); csr = sp.expand(cs.subs(R, rho)); ctr = sp.expand(ct.subs(R, rho))
        assert c0r == 0
        if name == "P=0":
            assert ctr == 0
            dom, kap = csr, sp.simplify(-(rho - 25) * QR.subs(R, rho) * rho * sp.diff(PR, R).subs(R, rho))
        else:
            assert csr == 0
            dom, kap = ctr, sp.simplify(-(rho - 25) * PR.subs(R, rho) * rho * sp.diff(QR, R).subs(R, rho))
        assert sp.expand(dom - kap * W) == 0
        rec["dominant"] = "reduced F/s (P=0) resp. F/t (Q=0) = kappa W(z)"
        units = {"kappa": kap}
        poles = sp.solve(W, z)
        assert len(poles) == 5
        for i, a in enumerate(poles):
            units[f"pole {a} nonzero"] = a
            for bb_ in poles[i + 1:]:
                units[f"{a} - {bb_}"] = a - bb_
        rec["units"] = {}
        for k, x in units.items():
            ok, N = unit_in_Qi(x)
            assert ok, (name, k)
            rec["units"][k] = {"norm": N, "unit": ok}
        # residues of Phi' at the poles: z=25: -1, roots of P: (b-t), roots of Q: t, z = 0: alpha
        res = {}
        for a in poles:
            rr = sp.simplify(sp.residue(phi1, z, a)) if a != 25 else sp.simplify(sp.limit((z - 25) * phi1, z, 25))
            res[str(a)] = str(sp.simplify(rr))
        rec["Phi'_residues"] = res
        places[name] = rec
    # L3 coefficients
    g = sp.Symbol("g")
    l3 = 6 * g**2 + 6 * g + 1
    cert["L3_coeff"] = {"gamma=0": int(l3.subs(g, 0)), "gamma=-1": int(l3.subs(g, -1))}
    cert["places"] = places
    cert["regime_table_finite_b"] = REGIME_TABLE
    cert["script_sha256"] = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
    json.dump(cert, open(OUT, "w"), indent=1, sort_keys=True)
    print(json.dumps(cert["L3_coeff"]), json.dumps({k: v["Phi'_residues"] for k, v in places.items()}, indent=1))


# Regime table at P(R) = 0 (pi = P(R), e = v(pi)), after Lemma PQ-base (v(t) >= 0 at finite b),
# F = pi [A0 + s A1 + t A2] - kappa s W.  Jets are (L3) unless stated; NI = non-integral.
REGIME_TABLE = [
    {"regime": "v(t) < min(0, v(b))", "status": "EXCLUDED (Lemma PQ-base)"},
    {"regime": "finite b, 0 < v(s) < e",
     "dominant": "s W", "jets": "rhobar: -e; sigma, sigmabar: -(e + v(t) - v(s)); 25: -(e - v(s))",
     "status": "EXCLUDED: the 25-jet order differs from rhobar's; cross partitions force v(t) = v(s) = 0"},
    {"regime": "finite b, v(s) = 0 (bbar != tbar)",
     "dominant": "s W (all four F_* roots pole-adjacent)",
     "status": "ALLOWED only if  s = -1 mod m (partition {rhobar,25}{sigma,sigmabar})  or  t = s = -1 mod m",
     "note": "leading L3 coefficients 1/k_R, s/(k_R t), s/(k_R t), -s/k_R must match pairwise"},
    {"regime": "finite b, v(s) > e", "dominant": "pi (A0 + t A2)",
     "config": "R + one F_* root near rho (gamma = 0 double cluster, L4 with q_0), rhobar-adjacent L3 root, two regular roots",
     "status": "ALLOWED; forces {rhobar-root, near-rho root} | {r1, r2} with equal L1 jets"},
    {"regime": "finite b, v(s) = e", "dominant": "pi (A0 + t A2 - kappa (s/pi) W)", "status": "one-parameter family in lambda = s/pi; analysed per centre"},
]

if __name__ == "__main__":
    main()
