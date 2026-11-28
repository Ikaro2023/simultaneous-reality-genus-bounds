"""Centre enumeration, plane deltas and base-algebra gains at the special places of E_p."""
import json, sys, time
from fractions import Fraction
import numpy as np
from flint import nmod_poly
sys.dont_write_bytecode = True
from p4_common import P, N_B, CT, DATA, load_rows
from p4_puiseux import prime_field, extend, place_expansion, taylor_y, ordx, resolve, PrecisionError
from p4_alg import Centre, span_gain, PrecisionExhausted

E_np = np.array(load_rows(), dtype=np.int64)            # (270, 1157): b^j R^k
Nt_np = np.load(DATA / "Nt_red.npy")                    # (269, 1169)
Ns_np = np.load(DATA / "Ns_red.npy")                    # (269, 1173)
Dt_co = np.load(DATA / "Dt_red.npy").tolist()
Ds_co = np.load(DATA / "Ds_red.npy").tolist()
assert Dt_co == Ds_co
WID = max(E_np.shape[1], Nt_np.shape[1], Ns_np.shape[1])

def pad(a):
    out = np.zeros((a.shape[0], WID), dtype=np.int64)
    out[:, :a.shape[1]] = a
    return out

E_pad, Nt_pad, Ns_pad = pad(E_np), pad(Nt_np), pad(Ns_np)
D0_row = pad(np.array([Dt_co], dtype=np.int64))

# D0 = (R^2+8R-25)^3 (R^2-8R-25)^3
_D0 = (nmod_poly([P - 25, 8, 1], P) ** 3) * (nmod_poly([P - 25, P - 8, 1], P) ** 3)
assert [int(c) for c in _D0.coeffs()] == [int(c) % P for c in Dt_co], "Dt_red is not D0"

D14_POLYS = [[0, 1], [1, 1], [P - 5, 1], [5, 1], [P - 25, 1], [25, 0, 1], [25, 6, 1], [25, P - 6, 1],
             [P - 25, 8, 1], [P - 25, P - 8, 1], [P - 214011, 1], [P - 119326, 1], [245963, 0, 1], [434030, 0, 1]]
D14 = nmod_poly([1], P)
for _b in D14_POLYS:
    D14 = D14 * nmod_poly(_b, P)


def place_data(h, prec):
    """Return F, E_u, Nt_u, Ns_u, d0_u for the place h (None = R = infinity, u = 1/R).
    At R = inf the rows are s^1156 E, s^1168 N_t, s^1172 N_sigma and s^12 D0, so that
    N_t/(D0 E_b) = t  and  N_sigma/(D0 E_b) = s^4 tau_sigma."""
    if h is not None:
        F, E_u = place_expansion(E_pad, h, prec)
        _, Nt_u = place_expansion(Nt_pad, h, prec)
        _, Ns_u = place_expansion(Ns_pad, h, prec)
        _, d0 = place_expansion(D0_row, h, prec)
        return F, E_u, Nt_u, Ns_u, d0[0]
    F = prime_field()
    RX = F.RX
    def rev(arr, top):
        return [RX([int(arr[j, top - i]) if 0 <= top - i < arr.shape[1] else 0 for i in range(prec)]) for j in range(arr.shape[0])]
    E_u = rev(E_np, 1156)
    Nt_u = rev(Nt_np, 1168)
    Ns_u = rev(Ns_np, 1172)
    d0 = RX([int(Dt_co[12 - i]) if 0 <= 12 - i < 13 else 0 for i in range(prec)])
    return F, E_u, Nt_u, Ns_u, d0


def centre_delta(F, rows, mu, prec):
    br, D, node = resolve(rows, F, mu, prec)
    assert D.denominator == 1
    dP = sum((e - 1) * nb for e, nb in br)
    assert (int(D) - dP) % 2 == 0
    return (int(D) - dP) // 2, br, int(D)


def mult_at(f0, beta, F2):
    lin = F2.RX([-beta, F2.K(1)])
    mu, tmp = 0, f0
    while True:
        q, r = divmod(tmp, lin)
        if not r.is_zero():
            return mu
        mu += 1
        tmp = q


def enumerate_centres(h, prec):
    """All singular centres above the place: finite b0 (orbits of multiple roots of E(r0,b)) and b = inf."""
    F, E_u, Nt_u, Ns_u, d0 = place_data(h, prec)
    K, RX = F.K, F.RX
    f0 = RX([r[0] if not r.is_zero() else K(0) for r in E_u])
    m_inf = N_B - f0.degree()
    out = []
    if h is None:
        r0F = None
    elif len(h) == 2:
        r0F = K((-h[0] * pow(h[1], -1, P)) % P)
    else:
        r0F = K.gen()
        assert RX([K(c) for c in h])(r0F).is_zero()
    g = f0.gcd(f0.derivative())
    if g.degree() > 0:
        for psi, _ in g.factor()[1]:
            d = psi.degree()
            if d == 1:
                F2, emb, emb_p, beta = F, (lambda x: x), (lambda p: p), -psi[0] / psi[1]
            else:
                F2, emb, emb_p, beta = extend(F, psi)
            f0_2 = emb_p(f0)
            mu = mult_at(f0_2, beta, F2)
            assert mu >= 2
            out.append({"kind": "fin", "d_res": d, "mu": mu, "F2": F2, "emb_p": emb_p, "beta": beta, "r0": None if r0F is None else emb(r0F), "psi": [int(x) for x in psi.coeffs()] if F.deg == 1 else str(psi)})
    if m_inf >= 2:
        out.append({"kind": "binf", "d_res": 1, "mu": m_inf, "F2": F, "emb_p": (lambda p: p), "beta": None, "r0": r0F, "psi": "b=inf"})
    return F, (E_u, Nt_u, Ns_u, d0), out


def build_centre(F, data, c, prec):
    """Shifted rows at the centre and the Weierstrass order; returns (C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0)."""
    E_u, Nt_u, Ns_u, d0 = data
    F2, emb_p = c["F2"], c["emb_p"]
    tr = lambda r: F2.RX(emb_p(r).coeffs()[:prec])
    if c["kind"] == "fin":
        beta = c["beta"]
        E_sh = taylor_y([tr(r) for r in E_u], beta)
        Nt_sh = taylor_y([tr(r) for r in Nt_u], beta)
        Ns_sh = taylor_y([tr(r) for r in Ns_u], beta)
        Eb_sh = [E_sh[j] * j for j in range(1, len(E_sh))]
    else:
        # b = 1/v :  E~(v) = sum_k c_{269-k} v^k ;  t*v = -N~(v)/(D0 E~_v) with N~_k = N_{268-k}
        E_sh = [tr(r) for r in E_u[::-1]]
        Nt_sh = [-tr(Nt_u[268 - k]) for k in range(N_B)]
        Ns_sh = [-tr(Ns_u[268 - k]) for k in range(N_B)]
        Eb_sh = [E_sh[j] * j for j in range(1, len(E_sh))]
    C = Centre(F2, E_sh, c["mu"], prec, max_ypow=N_B + 1)
    return C, E_sh, Eb_sh, Nt_sh, Ns_sh, tr(d0)


def base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, pole_bound):
    """t-bar and tau-bar (finite b), resp. (t/b)-bar and (tau/b)-bar at b = inf,
    resp. t-bar and (s^4 tau)-bar at R = inf, as exact elements N/(D0 E_b)."""
    den = C.mul(C.from_rows(Eb_sh), C.series(d0))
    t_el = C.div(C.from_rows(Nt_sh), den, pole_bound)
    s_el = C.div(C.from_rows(Ns_sh), den, pole_bound)
    return t_el, s_el, den
