from fractions import Fraction as Q
from math import factorial
from functools import lru_cache
import cert16,certA
def check(value):
 if not value:raise ArithmeticError("OR annulus certificate failed")
def verify(B,d=0):
 if min(B)>=0:return True
 if max(B)<0 or B[0]<0 or B[-1]<0 or d>=20:return False
 l,r=certA.split(B)
 return verify(l,d+1) and verify(r,d+1)
def beta(R,a):
 q=1-R*R
 if a>=q:return Q(0)
 def works(m):
    c=Q(m,10000)
    B=q-c*R
    D=(B-q*a)*R
    if D<0:return False
    E=q*a+R*c
    row=[B*B-c*c,2*(B*D-c*E),D*D+q*B*B-E*E,2*q*B*D,q*D*D]
    nums=[int(t*Q(10**80)) for t in row]
    check(all(Q(n,10**80)==t for n,t in zip(nums,row)))
    return verify([w*factorial(j)*factorial(4-j) for j,w in enumerate(nums)])
 l=0;h=10000
 while h-l>1:
    m=(h+l)//2
    if works(m):l=m
    else:h=m
 return Q(l,10000)
def knots(l,h):
 idx=[(a,b,co) for a,b,co in cert16.small if Q(a,5000)<=l and h<=Q(b,5000)]
 choices=[]
 if idx: choices.append((cert16.K,[Q(x,200000) for x in idx[0][2]]))
 for (a,c),(b,d) in zip(certA.coeff,certA.coeff[1:]):
    if Q(a,500)<=l and h<=Q(b,500):
        vals=[min(x+(y-x)*(500*u-a)/(b-a) for u in (l,h))/200000 for x,y in zip(c,d)]
        choices.append(([Q(z,20) for z in certA.K],vals))
 return choices
@lru_cache(None)
def bet(h):
    alphas=[Q(a,100) for a in [83,86,88,90,92,94,96,98,100]]
    return [(a,beta(Q(502,1000)*h,a)) for a in alphas]
def bound(l,h,T0,T1,lam,bonus,debug=False):
    tar=0; n=0;V1=(Q(1),Q(0));V2=(Q(0),Q(0));V3=(Q(0),Q(1,3))
    @lru_cache(None)
    def val1(v,T):
        delta,c=v;v1,v2=(1-c+delta)/2,(1-c-delta)/2
        A=[]
        for K,co in knots(l,h):
            def g(t):return t*cert16.R(t*T,co,K)
            Y=g(v1)+g(v2)
            B=-(Q('.354')-Q('.12')*l)*(1-c)+(1-Q('.51')*h*h)*g(c)-Q('.0023')*c
            for a,b in bet(h):
                H=B+(a-Q('.13')*h*h)*Y+Q('.498')*b*(1-3*c)
                A.extend([H+Q('.353')*l*Y,H+Q('.146')*delta])
        return tuple(z-lam-4*bonus/T for z in A)
    @lru_cache(None)
    def val(v):return tuple(map(min,zip(val1(v,T0),val1(v,T1))))
    def mid(x,y):return ((x[0]+y[0])/2,(x[1]+y[1])/2)
    def test(V,d=0):
        nonlocal n
        n+=1
        Z=[val(v) for v in V]
        m=max(map(min,zip(*Z)))
        if m>=tar:return m
        if d>=20 or min(map(max,Z))<tar:
            return min(map(max,Z)) if d<20 else m
        a,b,c=V
        for v in [(a,mid(a,b),mid(c,a)),(b,mid(b,c),mid(a,b)),(c,mid(c,a),mid(b,c)),(mid(a,b),mid(b,c),mid(a,c))]:
            z=test(v,d+1)
            if z<tar:return z
        return tar
    r=test((V1,V2,V3))
    if debug or r<tar:print(round(float(l),4),round(float(h),4),float(T1),n,round(float(tar),5),round(float(r),5),r>=tar,flush=True)
    return r,n
def run():
    grid=sorted(set([Q(h,5000) for l,h,z in cert16.small]+[Q(n,1000) for n in range(0,151,2)]+[Q(25,1000)]))
    count=0
    for l,h in zip(grid,grid[1:]):
        lam,bonus=(Q('.55'),Q('.0034')) if h<=Q('.010') else (Q('.55'),Q('.00315')) if h<=Q('.025') else (Q('.55'),Q('.00280')) if h<=Q('.05') else (Q('.538'),Q('.00229')) if h<=Q('.10') else (Q('.52'),Q('.00153'))
        T0,T1=Q('.044'),Q('.168')
        for t in T0,T1:
            m=(1-h*h)*t
            q=(Q('.575')-Q('1.31')*h)*m*(1-m)/(1+3*m)-(Q('.70711')-Q('.24')*l-lam)*t
            check(q>=4*bonus)
        r,n=bound(l,h,T0,T1,lam,bonus)
        check(r>=0)
        count+=n
    print('OR annulus passed',len(grid)-1,'strips and',count,'triangles')
if __name__=='__main__':run()
