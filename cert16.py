"""Uniform radius 1/16. Python >= 3.9, standard library only."""
from math import comb, factorial, prod
from fractions import Fraction as Q
def check(ok):
    if not ok:
        raise ArithmeticError("certificate failed")

# [10000*lower, 10000*upper, 100000*coefficients].
small = [[0, 4, [4773, 47264, 30263, 101672, 92747]], [4, 10, [4788, 47241, 30443, 101306, 92404]], [10, 16, [4810, 47243, 30589, 100946, 92061]], [16, 22, [4832, 47245, 30733, 100588, 91719]], [22, 32, [4855, 47205, 31029, 99985, 91155]], [32, 42, [4893, 47213, 31260, 99393, 90593]], [42, 52, [4930, 47220, 31489, 98803, 90034]], [52, 67, [4968, 47187, 31888, 97916, 89206]], [67, 82, [5025, 47211, 32203, 97048, 88383]], [82, 102, [5079, 47254, 32589, 95930, 87295]], [102, 122, [5145, 47546, 32576, 94971, 86196]], [122, 142, [5211, 47841, 32552, 94022, 85111]], [142, 172, [5285, 47902, 33110, 92383, 83541]], [172, 202, [5386, 48376, 32997, 91011, 81962]], [202, 282, [5503, 48147, 35035, 86520, 78066]], [282, 462, [5793, 48546, 37963, 77268, 70003]], [462, 500, [6443, 53141, 30956, 78326, 67915]]]
K = [Q(-19,20),Q(-1,2),0,2,40]
d = Q(1,16)
def R(t,co,ks=K):
    return sum(a*(1-t)/(1+k*t) for a,k in zip(co,ks))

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

def B(M,ints): # B(M/2) as numerator and positive denominator
    ds=[40+k*M for k in [-19,-10,0,40,800]]
    n=10*M*(2-M)*sum(a*prod(ds[:i]+ds[i+1:]) for i,a in enumerate(ints))
    return n,100000*prod(ds)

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
def profile(l,h,ints):
    total=0
    t=Poly({(1,0):1})
    X=Poly({(1,1):1})
    for M in (t,2-t):
        b,D=B(M,ints)
        total+=prove(bern(4*b-M*(2-M)*D))
        total+=prove(bern(42*D-100*b))
        a,E=B(M+X,ints)
        z,F=B(M-X,ints)
        avg=(a*F+z*E)*D
        diff=(a*F-z*E)*D
        b2=2*b*E*F
        u=X*D*E*F
        v=10000*(avg.sq()-b2.sq())-h*(b2-avg).sq()
        for s in (l,h):
            P=10000*v+(10000*u-2*s*diff).sq()
            check(all(i>=2 and j>=2 for i,j in P))
            P=Poly(((i-2,j-2),x) for (i,j),x in P.items())
            total+=prove(bern(P))
    return total

def tiny(l,h,co):
    # The bound decreases with the error probability t up to d.
    check(-sum(a*(1+k)/max(1,1+k*d)**2 for a,k in zip(co,K)) < -5)
    a,b=R(d,co),R(1-d,co)*15
    check(Q(18,10)<b<2)
    W=(1-Q('2.01')*h)*(2*d*(1-Q('3.335')*h)*b-Q('2.009')*d*(1-d)
          +Q(5,3)*l*(Q('1.38')*(1-4*d*d)+4*d*(1-d)))
    C=1+l-l*l/2
    return C*a+W>4/(1+C)

# Positive-parameter rows with the original simpler pair estimate.
K2=[0,8,18,40,110]
medium=[
 (500,600,[1215,310,514,0,0]),
 (600,750,[1215,247,508,0,0]),
 (750,1000,[1210,150,499,0,0]),
 (1000,1500,[1190,9,461,0,0]),
 (1500,2150,[1120,0,222,109,0]),
 (2150,2700,[1060,0,75,166,0]),
 (2700,3100,[1020,0,0,187,0]),
 (3100,3400,[980,0,0,135,28])]
def basic(co,s,l=Q(0),h=Q(1,2),depth=0):
    a=R(l,co,K2)
    b=sum(v*(1+k)*h/((1+k*l)*(1+2*k*l)) for k,v in zip(K2,co))
    c=sum(v*(1-2*l)/(1+2*k*l) for k,v in zip(K2,co))
    if 2*s*c<1 and 2*a*b<(1-2*s*c)**2:
        return 1
    check(depth<28)
    mid=(l+h)/2
    return basic(co,s,l,mid,depth+1)+basic(co,s,mid,h,depth+1)

# Positive rational bases at most one. Integer upper bound for -log
# via the series 2 arctanh, and exponential lower bound by squaring.
from math import isqrt
S=10**26
def ceil(n,d):
    return (n+d-1)//d
def logpart(n,d):
    x=ceil(S*(d-n),d+n)
    check(0<=3*x<=S+3)
    y=x
    a=0
    for k in range(21):
        a+=ceil(2*y,2*k+1)
        y=ceil(y*x*x,S*S)
    return a+ceil(3*y,43)
L2=logpart(1,2)
def power(x,a):
    check(0<x<=1 and 0<a<=1)
    n,v=x.numerator,x.denominator
    z=0
    while 2*n<v:
        n*=2
        z+=L2
    z+=logpart(n,v)
    v=S-ceil(z*a.numerator,(1<<34)*a.denominator)
    check(v>0)
    for i in range(34):
        v=v*v//S
    return Q(v,S)
def sqrt_up(x):
    return Q(isqrt((x.numerator*S*S)//x.denominator)+1,S)
def reverse(l,h,R0=None,depth=0):
    p=(1-sqrt_up(1-4*l*l))/2
    q=(1+sqrt_up(1-4*h*h)-Q(1,S))/2
    B=Q(1,2)+2*h*h
    e=1/(1+4*l*l)
    C=sqrt_up(1+2*h)
    if R0 is not None:
        L=sum(power(d+(1-d)*power(v,B),e) for v in (p,q))
        ok=L>C*(1+d-d*l*R0)
    else:
        L=sum(power(d+(1-2*d)*power(v,B),e) for v in (p,q))
        ok=L>C
    if ok:return 1
    if depth>26:
        raise ArithmeticError("reverse HC failed at "+str(float(l)))
    m=(l+h)/2
    return reverse(l,m,R0,depth+1)+reverse(m,h,R0,depth+1)

def run():
    n=0
    pc=rc=bc=0
    for lo,hi,ints in small:
        check(lo==n and lo<hi and len(ints)==5 and min(ints)>0 and sum(ints)<300000)
        n=hi
        l,h=Q(lo,10000),Q(hi,10000)
        co=[Q(j,100000) for j in ints]
        pc+=profile(lo,hi,ints)
        if hi<=210:
            check(tiny(l,h,co))
        else:
            rc+=reverse(l,h,R(d,co))
        print(lo,hi,pc,rc,flush=True)
    check(n==500)
    for lo,hi,ints in medium:
        check(lo==n and lo<hi and len(ints)==5 and min(ints)>=0)
        n=hi
        l,h=Q(lo,10000),Q(hi,10000)
        co=[Q(j,1000) for j in ints]
        bc+=basic(co,h)
        rc+=reverse(l,h,R(d,co,K2))
        print(lo,hi,bc,rc,flush=True)
    check(n==3400)
    rc+=reverse(Q(34,100),Q(434,1000))
    print("PASS. Bernstein patches",pc,"basic-profile cells",bc,"reverse HC cells",rc)

if __name__=='__main__':
    run()
