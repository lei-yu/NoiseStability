"""Optional exact cross-check of the rational identities in Section 11."""
from sympy import symbols, cancel, Rational as R
from pathlib import Path
from fractions import Fraction as F
import sys
sys.path.insert(0,str(Path(__file__).parent/'split'))
assert len(sys.argv)==1
from table import get,kn

def zero(expr):
    assert cancel(expr)==0
a,b,z,k,p,s,x,K,Q,A,S,T,N,U,y=symbols('a b z k p s x K Q A S T N U y')
half=R(1,2)
g0=lambda y:y*(1-y)
g=lambda y:y**2*(1-y)/(1-k*y)
zero(g(y)-y**2/k-(1-k)/k**2*(y+1/k-1/(k*(1-k*y))))
P=a+b
H=(1-k*a)*(1-k*b)
H1=H+2*k*U*(-1+k*(P+U))
zero((1-k*(P+2*U)+k**2*(a*b+2*U*(P+U)))-H1)
zero(((g(a)-g(b))/(a-b))-(P-(1-k)*(P**2-a*b-k*a*b*P)/H))
zero((g0(a)+g0(a*z))/(2*a)-(1-a)*(1+z*z)/2-(1-z)*z/2)
zero((g(a)+g(a*z))/(2*a)-(1-a)*a*(1/(1-k*a)+z**3/(1-k*a*z))/2-(1-z)*a*z*z/(2*(1-k*a*z)))
zero((1-k)/k**2*(U-((2-k*(P+2*U))/H1-(2-k*P)/H)/(2*k))-U*(1-k)/k**2*(1+(H+(2-k*P)*(-1+k*(P+U)))/(H*H1)))
zero((1-p+p*z**2)*(p+(1-p)*z**2)-z*z-p*(1-p)*(1-z*z)**2)
wp=(1-K*x*x)*half+s*x*Q
wm=(1-K*x*x)*half-s*x*Q
f,h=symbols('f h')
zero((f+h)/2-wp*f-wm*h-x**2*K*(f+h)/2+s*x*Q*(f-h))
ell=s*(N+K*S-2*s*Q*T)
n=(1-K*x*x)*T/2+s*Q*S
zero(s*((S+x*x*N)*(f+h)/2-wp*(S+x*T)*f-wm*(S-x*T)*h)-ell*x**2*(f+h)/2+s*x*n*(f-h))
zero(wp*(S+x*T-A)+wm*(S-x*T-A)+x*x*(N+K*S-2*s*Q*T)-(S+x*x*N-A+K*x*x*A))
zero(-y**3*4*((g(y).diff(y)/(2*y)).diff(y)/(2*y))-(1-k)*y*y*(3-k*y)/(1-k*y)**3)
print("Exact split and curvature identities passed.")
tables=list((Path(__file__).parent/'split').glob('[kg][0-9]*.txt'))
assert len(tables)==42
for path in tables:
    c=get(path)
    assert len(c)==28
    assert all(abs(int(u))<10**12 for u in path.read_text().split())
    for i,row in enumerate(c):
        for j,poly in enumerate(row):
            assert all(abs(F(float(v))-v)<F(1,10**14)*(1+abs(v)) for v in poly)
            if not i:continue
            t=F(kn[i+3]-kn[i+2],200)
            w,b,d,e=c[i-1][j]
            assert poly[:3]==[w+t*(b+t*(d+t*e)),b+t*(2*d+3*t*e),d+3*t*e]
print("All 42 spline tables passed exact knot checks and binary conversion bounds.")
