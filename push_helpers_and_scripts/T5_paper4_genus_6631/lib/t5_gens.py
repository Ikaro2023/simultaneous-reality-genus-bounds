"""T5 generator constructions (D4-invariant functions of the paired quartic roots)."""
import sys
sys.dont_write_bytecode = True
from p4_gens import f_elements, translate, vartheta


def fer_deriv(C, f, tau):
    """F_fer'(tau) = 3 tau^2 - 2 f2 tau + (f1 f3 - 4 zeta f0) = zeta^2 prod(cross-pair differences)."""
    t2 = C.mul(tau, tau)
    a = C.scal(t2, C.K(3))
    a = C.sub(a, C.scal(C.mul(f[2], tau), C.K(2)))
    a = C.add(a, C.sub(C.mul(f[1], f[3]), C.scal(C.mul(f[4], f[0]), C.K(4))))
    return a


def disc_fstar(C, f):
    """Disc_z F_* = (4 I^3 - J^2)/27 from the quartic invariants."""
    z4, f3, f2, f1, f0 = f[4], f[3], f[2], f[1], f[0]
    m = C.mul
    I = C.add(C.sub(C.scal(m(z4, f0), C.K(12)), C.scal(m(f3, f1), C.K(3))), m(f2, f2))
    J = C.scal(m(m(z4, f2), f0), C.K(72))
    J = C.add(J, C.scal(m(m(f3, f2), f1), C.K(9)))
    J = C.sub(J, C.scal(m(m(z4, f1), f1), C.K(27)))
    J = C.sub(J, C.scal(m(m(f3, f3), f0), C.K(27)))
    J = C.sub(J, C.scal(m(m(f2, f2), f2), C.K(2)))
    D = C.sub(C.scal(m(m(I, I), I), C.K(4)), m(J, J))
    return C.scal(D, C.K(1) / C.K(27))


def pair_invariants(C, f, tau, kp):
    """S = D12 + D34, Pr = D12*D34 = zeta^2 Disc / Ffer'^2, Ffer', tau_bary (D4-invariant)."""
    S = C.sub(C.sub(C.mul(f[3], f[3]), C.scal(C.mul(f[4], f[2]), C.K(2))), C.scal(C.mul(f[4], tau), C.K(2)))
    Fd = fer_deriv(C, f, tau)
    Dc = disc_fstar(C, f)
    Pr = C.div(C.mul(C.mul(f[4], f[4]), Dc), C.mul(Fd, Fd), kp + 8)
    tb = C.sub(C.scal(tau, C.K(3)), f[2])
    return {"S": S, "Pr": Pr, "Fd": Fd, "tb": tb}


def r_cluster_gens(C, f, tau, r0, kp, which):
    """Generators attached to the cluster at the singleton R (translated coordinate w = z - R)."""
    cel = C.add(C.const(r0), C.u_pow(1))
    g, tc = translate(C, f, tau, cel)
    out = {}
    w = C.div(g[0], g[1], kp + 8)
    if "GA" in which:
        out["g1^2/(g0 g2)@R"] = C.div(C.mul(g[1], g[1]), C.mul(g[0], g[2]), kp + 8)
    if "w" in which:
        out["g0/g1@R"] = w
    if "wth" in which:
        th = vartheta(C, g, tc, kp + 8)
        out["(g0/g1)*vartheta_R"] = C.mul(w, th)
    if "Y" in which or "Z" in which:
        Fd = fer_deriv(C, f, tau)
        Y = C.div(Fd, C.mul(f[4], g[0]), kp + 8)
        if "Y" in which:
            out["Y=Ffer'/(zeta g0)"] = Y
        if "Z" in which:
            out["Z=Y^3 g1/g0"] = C.div(C.mul(C.mul(C.mul(Y, Y), Y), g[1]), g[0], kp + 8)
    return out, g
