"""Unshifted profile. Rational certificate, Python 3.9 or later."""
from fractions import Fraction as Q
from math import comb, factorial, prod, isqrt
def check(v):
    if not v:raise ArithmeticError("verification failed")
coeff= [(0, [8044, 29108, 54075, 81736, 64926]), (25, [9445, 31624, 53106, 74306, 52274]), (50, [11080, 33728, 51884, 66640, 42104]), (75, [12951, 35245, 50691, 58657, 34370]), (100, [14716, 37285, 47865, 52068, 27538]), (125, [16634, 38876, 44790, 45885, 22156]), (150, [18685, 39994, 41516, 40248, 17901]), (175, [20932, 40251, 38651, 34780, 14895]), (202, [23411, 40104, 35371, 29706, 12249])]
# Sparse bivariate integer polynomials.
class Poly(dict):
    def __add__(a,b):
        if isinstance(b,int):
            b=Poly({(0,0): b})
        p=Poly(a)
        for v,w in b.items():
            p[v]=p.get(v,0)+w
            if p[v]==0:del p[v]
        return p
    __radd__=__add__
    def __neg__(a):
        return Poly((v,-w) for v,w in a.items())
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):
        if isinstance(b,int):
            return Poly((v,b*w) for v,w in a.items() if b*w)
        p=Poly()
        for (i,j),u in a.items():
            for (k,l),v in b.items():
                r=(i+k,j+l)
                p[r]=p.get(r,0)+u*v
        return Poly((v,w) for v,w in p.items() if w)
    __rmul__=__mul__
    def sq(a):return a*a

def bern1(row):
    n=len(row)-1
    return [sum(row[i]*comb(j,i)*factorial(i)*factorial(n-i)
                for i in range(j+1)) for j in range(n+1)]

def transpose(A):return [list(z) for z in zip(*A)]
def bern(P):
    check(len(P)>0)
    n=max(i for i,j in P)
    m=max(j for i,j in P)
    A=[bern1([P.get((i,j),0) for j in range(m+1)]) for i in range(n+1)]
    return [bern1(row) for row in transpose(A)]
def split(row):
    left=[];right=[]
    while row:
        e=len(row)-1
        left.append(row[0]<<e)
        right.append(row[-1]<<e)
        row=[x+y for x,y in zip(row,row[1:])]
    return left,right[::-1]
def prove(A,depth=0):
    if min(map(min,A))>=0:return 1
    check(depth<30)
    if len(A)>1:
        A=transpose(A)
    L,R=zip(*(split(row) for row in A))
    return prove(L,depth+1)+prove(R,depth+1)
K=[-18,-11,0,40,300]
def B(M,ints):
    # M is 2m, and ints are 4 times the interpolated coefficients, times 10^5.
    ds=[40+k*M for k in K]
    a=M*(2-M)*sum(c*prod(ds[:i]+ds[i+1:]) for i,c in enumerate(ints))
    return a,40000*prod(ds)
def verify(l,h,lo,hi):
    count=0
    t=Poly({(1,0):1})
    X=Poly({(1,1):1})
    # 72 times inverse of [Bernstein(k,4,i/4)].
    rows=[[72,0,0,0,0],[-78,288,-216,96,-18],[52,-256,480,-256,52],[-18,96,-216,288,-78],[0,0,0,0,72]]
    for i,r in enumerate(rows):
        for j in range(5):
            check(sum(a*comb(4,j)*k**j*(4-k)**(4-j) for k,a in enumerate(r))==72*256*(i==j))
    for M in [t,2-t]:
        P=[]
        for i in range(5):
            ints=[(4-i)*a+i*b for a,b in zip(lo,hi)]
            s=(4-i)*l+i*h
            b,D=B(M,ints)
            if i in (0,4):
                count+=prove(bern(4*b-M*(2-M)*D))
            a,E=B(M+X,ints)
            z,F=B(M-X,ints)
            avg=(a*F+z*E)*D
            diff=(a*F-z*E)*D
            b2=2*b*E*F
            u=X*D*E*F
            v=4000*(avg.sq()-b2.sq())-s*(b2-avg).sq()
            p=4000*v+(4000*u-2*s*diff).sq()
            check(all(i>=2 and j>=2 for i,j in p))
            P.append(Poly(((i-2,j-2),x) for (i,j),x in p.items()))
        for r in rows:
            count+=prove(bern(sum(c*v for c,v in zip(r,P))))
    return count
def R(x,co):
    return sum(Q(c,100000)*(1-x)/(1+Q(k,20)*x) for c,k in zip(co,K))
def main():
    total=0
    check(coeff[0][0]==0 and coeff[-1][0]==202)
    for (l,lo),(h,hi) in zip(coeff,coeff[1:]):
        check(0<=l<h and len(lo)==len(hi)==5 and min(lo+hi)>=0)
        check(max(sum(lo),sum(hi))*2*h<100000000)
        check(max(R(Q(1,2),c)/2 for c in (lo,hi))<Q(45,100))
        total+=verify(l,h,lo,hi)
        r0,r1=[R(Q(1,6),co) for co in (lo,hi)]
        for i in range(h-l):
            C=Q(isqrt((1000+2*(l+i))*10**15),10**9)
            r=min(r0+(r1-r0)*Q(j,h-l) for j in (i,i+1))
            check(4/(C+1)-C*r<Q(541 if l+i<40 else 529,1000))
        print(h,total,flush=True)
    print("PASS",total)
if __name__=="__main__":main()
