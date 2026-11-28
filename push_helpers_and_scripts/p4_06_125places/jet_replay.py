"""Recount in a product of truncated branch DVRs, independently of p4_alg.

The submitted place/field and Puiseux code supplies candidates only. A residual
and derivative test certifies a genuine formal root and its precision. Computing
image ranks never needs injectivity of the branch map to give a lower bound.
"""
import argparse
import json
import os
import sys
from collections import deque
from math import comb
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "work_p4" / "p4_06_125places"
sys.path.insert(0, str(SRC))
from p4_places import enumerate_centres
from p4_puiseux import taylor_y
from p4_branches import extract_branches

P = 1_000_003
z, r, b, t = sp.symbols("z r b t")


def stationary_coefficients():
    poly_p = z*z + 6*z + 25
    poly_q = z*z - 6*z + 25
    pr, qr = poly_p.subs(z, r), poly_q.subs(z, r)
    alpha = r/(r-25) - (b-t)*r*pr.diff(r)/pr - t*r*qr.diff(r)/qr
    phase = alpha/z + (b-t)*poly_p.diff(z)/poly_p + t*poly_q.diff(z)/poly_q + 1/(25-z)
    quartic = sp.Poly(sp.cancel((r-25)*pr*qr*z*(25-z)*poly_p*poly_q*phase/(z-r)), z)
    return [[[int(v) for v in reversed(sp.Poly(a, r).all_coeffs())]
             for a in [f.subs({b:0,t:0}), f.diff(b), f.diff(t)]]
            for f in [quartic.nth(j) for j in range(5)]]


FS = stationary_coefficients()


class NeedMore(Exception):
    pass


def order(f):
    return next((i for i, x in enumerate(f.coeffs()) if not x.is_zero()), None)


def branch_eval(rows, br, n):
    # Direct Horner with the original local coordinates.
    F = br["F"]
    rx = F.RX
    u, y = br["u_s"], br["y_s"]
    e = br["q_tot"]
    assert u == rx([u[e]]).left_shift(e)
    ec = u[e]
    cp = [F.K(1)]
    for _ in range((n-1)//e):
        cp.append(cp[-1]*ec)
    top = (n-1)//(order(y) or n)
    value = rx([])
    for row in reversed(rows[:top+1]):
        value = value.mul_low(y, n)
        cs = row.coeffs()[:len(cp)]
        vs = [F.K(0)]*(1+(len(cs)-1)*e) if cs else []
        for j,x in enumerate(cs):
            if not x.is_zero():
                vs[j*e] = br["emb"](x)*cp[j]
        value += rx(vs)
    return value.truncate(n)


def branch_gens(c, family, br, rows, n):
    F = br["F"]
    rx, K = F.RX, F.K
    u, y, e = br["u_s"], br["y_s"], br["q_tot"]
    E, NT, NS, D = rows
    dE = [j*E[j] for j in range(1,len(E))]
    Hpoly = branch_eval(dE, br, n)
    H = order(Hpoly)
    if H is None or n <= 2*H+1:
        raise NeedMore
    if branch_eval(E, br, n):
        raise AssertionError("candidate fails the original local equation")
    # Hensel: y_true-y_app has order >= n-H. Compute E_y, D, and
    # both numerators at that precision; the denominator loses its order.
    available = n-H
    den = Hpoly.mul_low(branch_eval([D], br, n), available)
    hd = order(den)
    if hd is None or available <= hd:
        raise NeedMore
    known = available-hd
    def exact_quot(a, d, k):
        v = order(d)
        if v is None or k <= v:
            raise NeedMore
        av = order(a)
        assert av is None or av >= v, ("pole on a checked branch", av,v)
        return a.right_shift(v).mul_low(d.right_shift(v).inverse_series_trunc(k-v),k-v), k-v
    def div(a,d):
        return exact_quot(a,d,known)
    if family=="open":
        orders=[order(branch_eval(rows_i,br,n).truncate(available)) for rows_i in (NT,NS)]
        if any(v is None for v in orders):
            raise NeedMore
        return H-e+1,[v-hd for v in orders],H,hd
    T = exact_quot(branch_eval(NT,br,n).truncate(available),den,available)[0]
    S = exact_quot(branch_eval(NS,br,n).truncate(available),den,available)[0]
    cutoff = H-e+1
    assert cutoff > 0
    if known < cutoff:
        raise NeedMore
    output = [u,y,T,S]
    if family:
        binf = c["kind"] == "binf"
        inf = c["r0"] is None
        rr = u if inf else u+br["emb"](c["r0"])
        bb = rx([1]) if binf else y+br["emb"](c["beta"])
        def evalr(cs):
            coeff = (cs+[0]*(5-len(cs)))[::-1] if inf else cs
            a = rx([])
            for v in reversed(coeff):
                a = a.mul_low(rr,known)+K(v%P)
            return a
        f = []
        for A,B,C in FS:
            term = evalr(A)
            if binf:
                term = term.mul_low(y,known)
            f.append((term + evalr(B).mul_low(bb,known) + evalr(C).mul_low(T,known)).truncate(known))
        extra = []
        if family == "C2":
            a,d = (f[3],f[4]) if inf else (f[1],f[0])
            extra.append(div(u*a,d))
        elif family == "C1":
            a,j = (f[4],3) if inf else (f[0],1)
            extra.extend([div(a,u*u),div(u*u,a),div(f[j],u),div(S,u),
                          div(u*(S*S-f[2]*S+f[3]*f[1]),f[4]*f[0])])
        else:
            rule, center, include_theta = family
            if center == "inf":
                g, st = f[::-1], S
            else:
                h = rr if center=="R" else rx([int(center)])
                g = [sum((comb(i,k)*f[i]*h**(i-k) for i in range(k,5)), rx([])).truncate(known)
                     for k in range(5)]
                st = (S+h*f[3]+2*h*h*f[4]).truncate(known)
            a,d = st*st-g[2]*st+g[3]*g[1], g[4]*g[0]
            if rule in ("RA","RB"):
                extra.append(div(a,d))
            else:
                extra.extend([div(g[1]*g[1],g[0]*g[2]), div(g[0],g[1])])
                if include_theta:
                    extra.append(div(g[0]*a,g[1]*d))
        if min(v for _,v in extra)<cutoff:
            raise NeedMore
        output.extend(a for a,_ in extra)
    return cutoff,[a.truncate(cutoff) for a in output],H,hd


def image_rank(branches, generators, basefield):
    cuts = [a[0] for a in branches]
    fields = [br["F"] for _,_,_,_,br in branches]
    one = [f.RX([1]) for f in fields]
    actions = [[data[i] for _,data,_,_,_ in branches] for i in generators]
    if basefield.deg>1:
        actions.append([f.RX([br["emb"](basefield.K.gen())]) for f,(_,_,_,_,br) in zip(fields,branches)])
    def vector(vs):
        result = np.zeros(sum(c*f.deg for c,f in zip(cuts,fields)),dtype=np.int64)
        offset=0
        for s,c,f in zip(vs,cuts,fields):
            for j,coeff in enumerate(s.coeffs()):
                if not coeff.is_zero():
                    cs=coeff.to_list()
                    result[offset+j*f.deg:offset+j*f.deg+len(cs)]=cs
            offset+=c*f.deg
        return result
    basis = {}
    queue = deque([one])
    while queue:
        vs=queue.popleft()
        row=vector(vs)
        nz=np.flatnonzero(row)
        while nz.size and (j:=int(nz[0])) in basis:
            row=(row-int(row[j])*basis[j])%P
            nz=np.flatnonzero(row)
        if not nz.size:
            continue
        j=int(nz[0]); basis[j]=row*pow(int(row[j]),-1,P)%P
        for action in actions:
            queue.append([x.mul_low(a,c) for x,a,c in zip(vs,action,cuts)])
    return len(basis)


def local_rows(data,c,n):
    E,NT,NS,D=data
    def convert(rs):
        return [c["emb_p"](v.truncate(n)) for v in rs]
    if c["kind"]=="binf":
        return (convert(E[::-1][:n+1]),convert([-v for v in NT[::-1][:n]]),
                convert([-v for v in NS[::-1][:n]]),c["emb_p"](D))
    return (*(taylor_y(convert(a),c["beta"],n+1) for a in (E,NT,NS)),c["emb_p"](D))


def run(idx,place,stages):
    h=place["h"]
    stage=iter(q for q in stages if q["h"]==h)
    specs = []
    for ref in place["centres"]:
        fam=None
        expected=ref["base_gain_per_point"]
        if h in ([P-25,8,1],[P-25,P-8,1]):
            fam="open"
        elif h is None or h==[0,1]:
            fam="C1" if ref["mu"]==8 else "C2"
            expected=ref["delta_per_point"]
        elif expected<ref["delta_per_point"]:
            q=next(stage)
            if q["rule"]:
                rule, gen=q["rule"].split(":")
                if rule in ("RA","RB"):
                    center=gen.split("_")[-1]
                else:
                    center=gen.split("@")[1].split(",")[0]
                fam=(rule,center,"vartheta" in gen)
                expected=q["gain"]
        specs.append((fam,expected))
    n=32
    while True:
        _, data, centers = enumerate_centres(h,n)
        bykey=lambda c:(c["kind"],c["mu"],c["d_res"])
        assert [bykey(c) for c in centers]==[bykey(c) for c in place["centres"]]
        result=[]
        try:
            for c,ref,(fam,expected) in zip(centers,place["centres"],specs):
                rows=local_rows(data,c,n)
                bs=[]
                for br in extract_branches(rows[0],c["F2"],c["mu"],n):
                    bs.append((*branch_gens(c,fam,br,rows,n),br))
                F=c["F2"]
                assert sum(br["q_tot"]*br["F"].deg for *_,br in bs)==c["mu"]*F.deg
                if fam=="open":
                    result.append(dict(mu=c["mu"],kind=c["kind"],geom=F.deg,rule=fam,n=n,
                                       orders=[x[1] for x in bs],H=[x[2] for x in bs],
                                       den_orders=[x[3] for x in bs],e=[x[-1]["q_tot"] for x in bs]))
                    continue
                dim=sum(x[0]*x[-1]["F"].deg for x in bs)
                a=image_rank(bs,range(2),F)
                base=image_rank(bs,range(4),F)
                full=image_rank(bs,range(len(bs[0][1])),F) if fam else base
                assert dim-a==F.deg*ref["delta_per_point"], ("plane delta",dim-a,F.deg,ref)
                assert base-a==F.deg*ref["base_gain_per_point"], ("base",base-a,ref)
                assert full-a==F.deg*expected, ("extra",full-a,expected)
                result.append(dict(mu=c["mu"],kind=c["kind"],geom=F.deg,rule=fam,
                                   degree_P=place["deg_P"],N=dim,A=a,base=base,full=full,n=n,
                                   H=[x[2] for x in bs],den_orders=[x[3] for x in bs],
                                   cuts=[x[0] for x in bs],e=[x[-1]["q_tot"] for x in bs]))
            return dict(index=idx,h=h,centres=result)
        except NeedMore:
            n*=2
            if n>512:
                raise


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("indices",nargs="*",type=int)
    ap.add_argument("--chunk",nargs=2,type=int)
    args=ap.parse_args()
    sweep=json.loads((SRC/"base_sweep.json").read_text())
    stages=json.loads((SRC/"stage2.json").read_text())
    selected=args.indices or list(range(len(sweep)))
    if args.chunk:
        part,total=args.chunk
        selected=selected[part::total]
    folder=HERE/"jet_receipts"
    folder.mkdir(exist_ok=True)
    for i in selected:
        record=run(i,sweep[i],stages)
        (folder/f"{i:03}.json").write_text(json.dumps(record,indent=1)+"\n",encoding="utf8")
        print(i,[(x["base"]-x["A"],x["full"]-x["A"],x["n"]) if "A" in x else x["orders"] for x in record["centres"]],flush=True)
