import sys; sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint; flint.ctx.threads=1
import sympy as sp
from p4_lemmas import fstar_symbolic, z, R, b, t
F, f, phi1, alpha = fstar_symbolic()
Fs = sum(f[i]*z**i for i in range(5))
G1 = sp.expand(sp.diff(Fs, t)); Gb = sp.expand(sp.diff(Fs, b)); G0 = sp.expand(Fs.subs({b:0,t:0}))
for sgn in (+1,-1):
    Lp = R**2 + sgn*8*R - 25
    r = sp.Symbol('r')
    rv = sp.solve(Lp, R)[0]  # one root (other conjugate)
    rp = -25/rv
    G1r = sp.factor(G1.subs(R, rv))
    print("sign",sgn,"r=",rv)
    # check G1(r,z) = 12 r (r-25)(r^2-25)(z-25)(z-r)(z-r')^2
    target = 12*rv*(rv-25)*(rv**2-25)*(z-25)*(z-rv)*(z-rp)**2
    print(" G1 factor check:", sp.simplify(sp.expand(G1.subs(R,rv) - target))==0)
    print(" G1(R,R) factor:", sp.factor(G1.subs(z,R)))
    Gbr = sp.nsimplify(sp.simplify(Gb.subs(R,rv).subs(z,rp)))
    print(" Gb(r,r') =", sp.simplify(Gbr), " Gb(r,r) =", sp.simplify(Gb.subs(R,rv).subs(z,rv)))
    print(" G0(r,r')=", sp.simplify(G0.subs(R,rv).subs(z,rp)))
    Pz=lambda x: x**2+6*x+25; Qz=lambda x: x**2-6*x+25
    mm = sp.simplify(sp.expand(rp**4*Pz(rv)**2*Qz(rv)**2 - rv**4*Pz(rp)**2*Qz(rp)**2))
    print(" mismatch quantity:", sp.nsimplify(mm), " P(r'),Q(r'):", sp.simplify(Pz(rp)), sp.simplify(Qz(rp)))
