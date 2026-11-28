import sys; sys.dont_write_bytecode=True
import sympy as sp
z1,z2,z3,z4,zt=sp.symbols('z1 z2 z3 z4 zeta')
e1=z1+z2+z3+z4; e2=sum(a*b for a,b in [(z1,z2),(z1,z3),(z1,z4),(z2,z3),(z2,z4),(z3,z4)])
e3=z1*z2*z3+z1*z2*z4+z1*z3*z4+z2*z3*z4; e4=z1*z2*z3*z4
f4=zt; f3=-zt*e1; f2=zt*e2; f1=-zt*e3; f0=zt*e4
tau=zt*(z1*z2+z3*z4)
Fd=3*tau**2-2*f2*tau+(f1*f3-4*f4*f0)
cross=(z1-z3)*(z1-z4)*(z2-z3)*(z2-z4)
assert sp.expand(Fd-zt**2*cross)==0
D12=zt**2*(z1-z2)**2; D34=zt**2*(z3-z4)**2
S=f3**2-2*f4*f2-2*f4*tau
assert sp.expand(S-(D12+D34))==0
I=12*f4*f0-3*f3*f1+f2**2; J=72*f4*f2*f0+9*f3*f2*f1-27*f4*f1**2-27*f3**2*f0-2*f2**3
Disc=sp.expand((4*I**3-J**2)/27)
allp=sp.prod([(a-b)**2 for a,b in [(z1,z2),(z1,z3),(z1,z4),(z2,z3),(z2,z4),(z3,z4)]])
assert sp.expand(Disc-zt**6*allp)==0
assert sp.expand(D12*D34*Fd**2 - zt**2*Disc)==0
tb=3*tau-f2
assert sp.expand(tb-zt*((z1-z3)*(z2-z4)+(z1-z4)*(z2-z3)))==0
print("D4 identities OK: Ffer'=zeta^2*cross, S=D12+D34, D12*D34*Ffer'^2=zeta^2*Disc, tau_bary")
