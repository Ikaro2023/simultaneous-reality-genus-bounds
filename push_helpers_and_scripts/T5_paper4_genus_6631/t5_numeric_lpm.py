import sys; sys.dont_write_bytecode=True
import mpmath as mp
mp.mp.dps = 80
def P(z): return z*z+6*z+25
def Q(z): return z*z-6*z+25
def dP(z): return 2*z+6
def dQ(z): return 2*z-6
def stuff(R,b,t):
    al = R/(R-25) - (b-t)*R*dP(R)/P(R) - t*R*dQ(R)/Q(R)
    ph = lambda z: al/z + (b-t)*dP(z)/P(z) + t*dQ(z)/Q(z) + 1/(25-z)
    # numerator polynomial F = Omega*Phi' (degree 5); get roots
    Om = lambda z: z*P(z)*Q(z)*(25-z)
    # sample to build polynomial coefficients by interpolation
    pts = [mp.mpf(k)+mp.mpf(1)/7 for k in range(6)]
    vals = [Om(x)*ph(x) for x in pts]
    co = mp.matrix([[x**j for j in range(6)] for x in pts])**-1 * mp.matrix(vals)
    roots = mp.polyroots([co[5-j] for j in range(6)], maxsteps=400, extraprec=400)
    def h(z):
        d = lambda k: mp.diff(ph, z, k)
        F2, F3, F4 = d(1), d(2), d(3)
        a = -1/(2*z) + 1/(25-z); ap = 1/(2*z*z) + 1/(25-z)**2
        App = ap + a*a
        return -App/(2*F2) + (a*F3/2 + F4/8)/F2**2 - 5*F3**2/(24*F2**3)
    return roots, h
r = -4+mp.sqrt(41); rp = -25/r
for (bmode) in ("b=0","b=u^2.5t"):
  for k in (3,4,5):
    u = mp.mpf(10)**(-k)
    R = r+u
    t = 1/(u**3*mp.mpf('0.37'))
    b = 0 if bmode=="b=0" else u**mp.mpf(2.5)*t
    roots, h = stuff(R,b,t)
    hv = sorted([(abs(z-R)<abs(z-rp) and abs(z-R)<1e-30 and 'R' or ('q' if abs(z-R)<abs(z-rp) and abs(z-R) < 1 else ('25' if abs(z-25)<1 else 'ab')), z, h(z)) for z in roots], key=lambda x:x[0])
    print(bmode, "u=1e-%d"%k)
    for tag,z,hz in hv: print("   ",tag, mp.nstr(z,12), mp.nstr(hz*u**3,15))
