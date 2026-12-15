"""Exact lower bounds and split exclusions from the Hamming layers."""
from bisect import bisect_right
from math import comb, isqrt
from fractions import Fraction as F
from functools import lru_cache

def ck(test):
    if not test:
        raise ArithmeticError("radial verification failed")

D=10**10
S=F('0.07')
q=F('.99876')
def down(x):
    return x.numerator//x.denominator
def sqrtlo(x):
    return F(isqrt(down(D**2*x)),D)
def sqrthi(x):
    return sqrtlo(x)+F(1,D)
def coefs(n):
    # Z[l] lower bounds 2^n D times Y(h_l).
    # L[l], M[l] bound the Jensen corrections in the same units.
    Z=[0]*(n+2);L=[0]*(n+2);M=[0]*(n+2)
    for j in range(1,n+1):
        w=comb(n,j)
        b=sqrtlo(q**(n-2))
        e=b*(n-j)/sqrthi(2*(j+1))-sqrthi(j)/(1+sqrtlo(q**n))
        Z[j]=down(D*w*sqrtlo(j)/2*(b+min(0,S*e/(2*q))))
        ck(Z[j]>0)
        if j==1:continue
        r=sqrthi((j-1)*(1-q)/(2*q**(n-1)))
        c=q**(n-1)*(1-r)/(4*(1+r))
        ck(c>0)
        def h(i):
            t=F(i,j)
            u=(1-q**(n-1)*(1-t))/(4*q)
            return sqrtlo(j)*c*t/(sqrthi(u)+sqrthi(u-c*t*(1-t)))
        a=h(1)
        slope=min([j*(h(i)-a)/(i-1) for i in range(2,j)] or [F(0)])
        L[j]=down(D*w*(a-slope/j))
        if n>=18:slope=sqrtlo(j*q)*c; L[j]=0
        M[j]=down(D*w*slope*F(n,j*(n+1-j)))
        ck(min(L[j],M[j])>=0)
    return Z,L,M

def shadows(n):
    # H[j][a] lower shadow size of the initial colex segment.
    H=[None,[0]+[1]*n]
    for j in range(2,n+1):
        z=[0]
        for r in range(j-1,n):
            k=comb(r,j-1)
            z.extend(k+b for b in H[j-1][1:k+1])
        ck(len(z)==comb(n,j)+1 and all(a<=b for a,b in zip(z,z[1:])))
        H.append(z)
    return H

def verify(n,case):
    W=[comb(n,j) for j in range(n+1)]
    N=2**n
    Z,L,M=coefs(n)
    if case==0:
        left,right,cap=55,63,90
        lines=[(246,205,56)]
    else:
        left,right,cap=63,85,75
        lines=[(182,520,75),(219,310,67)]
    # Objective x-cY+b m. c,b in units of .001.
    pairs=[(0,0)]
    for a in [250,500,750,1000,1500,2000,3000,5000,10000,20000,50000]:
        for U,V,T in lines:
            pairs.append((a,-a*V//1000))
    for a in [0,250,500,750,1000,1700,3000,6000]:
        for b in [-650,-520,-430,-310,-200,-100,0,80,190,330,460,610,810,970]:
            pairs.append((a,b))
    # D*N*1000 times the lower bound for that objective.
    def lower(c,b):
        return max(N*(100*cap*1000-c*(100*U+V*T)
                       +min(left*(1000*b+c*V),right*(1000*b+c*V)))*(D//100000)
                   for U,V,T in lines)
    coeff=[(c,b,lower(c,b))for c,b in pairs]
    use_KK=n<=17
    if use_KK:
        H=shadows(n)
        tab=[]
        for j,w in enumerate(W):
            t=[]
            v=0
            for i in range(w+1):
                if j==0:v=i
                elif v<comb(n-1,j) and v+1+H[j][v+1]<=i:v+=1
                # x coeft 2v-i; v = largest size for layer omitting n.
                a=(Z[j+1]-Z[j])*i
                if j<n:a+=L[j+1]*(H[n-j][i]*w-i*W[j+1])//W[j+1]
                a=(a*w+M[j+1]*i*(w-i))//(w*w)
                t.append(((2*v-i)*D,a,i*D))
            tab.append(t)
    # For n>=18 use the weaker spectral bounds and ignore the nonnegative
    # shadow term. Each layer contribution is convex over its interval.
    @lru_cache(None)
    def upper(j,l,h,c,b):
        if use_KK:
            return max(1000*x-c*y+b*m for x,y,m in tab[j][l:h+1])
        w=W[j]
        def val(i):
            x=-((-D*((n-2*j)*i*w-2*i*(w-i)))//(n*w))
            y=((Z[j+1]-Z[j])*i*w+M[j+1]*i*(w-i))//(w*w)
            return 1000*x-c*y+b*i*D
        return max(val(l),val(h))
    def explore(lo,hi,depth=0):
        ck(depth<300)
        for j in range(n,0,-1):
            if use_KK:l=H[j][lo[j]]
            else:
                # m_(j-1) >= m_j / (1-c_j (1-m_j))
                a=j*(n+1-j)
                l=(lo[j]*a*W[j-1]-1)//max(1,(a-n)*W[j]+n*lo[j])+1
            lo[j-1]=max(lo[j-1],l)
            if lo[j-1]>hi[j-1]:return 1
        for j in range(1,n+1):
            if use_KK:h=bisect_right(H[j],hi[j-1])-1
            else:
                a=j*(n+1-j)
                z=a*W[j-1]-n*hi[j-1]
                h=W[j] if z==0 else (a-n)*hi[j-1]*W[j]//z
            hi[j]=min(hi[j],h)
            if lo[j]>hi[j]:return 1
        if 100*sum(lo)>right*N or 100*sum(hi)<left*N:return 1
        for c,b,t in coeff:
            if sum(upper(j,l,h,c,b)for j,(l,h) in enumerate(zip(lo,hi)))<t:return 1
        j=max(range(n+1),key=lambda k:hi[k]-lo[k])
        if hi[j]==lo[j]:
            raise ArithmeticError((n,case,lo))
        mid=(lo[j]+hi[j])//2
        h=hi.copy();h[j]=mid
        l=lo.copy();l[j]=mid+1
        return explore(lo,h,depth+1)+explore(l,hi,depth+1)
    lo=[0]*(n+1);lo[0]=1
    hi=W.copy();hi[-1]=0
    count=explore(lo,hi)
    upper.cache_clear()
    return count

if __name__=='__main__':
    ck(4*q*(1-q)>S*S)
    ck(q**4/2>F('.4975') and S/(4*q*(1+q**5))<F('.0089'))
    total=0
    for n in range(10,28):
        x=verify(n,0);y=verify(n,1)
        print(n,x,y,flush=True)
        total+=x+y
    ck(1000*comb(28,14)<150*2**28)
    print("Radial caps passed",total)
