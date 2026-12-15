"""High-mean split cap. Use beside radial_check.py and the g coefficient files."""
from radial_check import ck, D, F, comb, coefs, shadows, bisect_right, lru_cache
import sys

def verify(n):
    W=[comb(n,j) for j in range(n+1)]
    N=2**n
    Z,L,M=coefs(n)
    left,right,cap=86,91,55
    lines=[(105,650,88)]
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
    @lru_cache(None)
    def upper(j,l,h,c,b):
        return max(1000*x-c*y+b*m for x,y,m in tab[j][l:h+1])
    def explore(lo,hi,depth=0):
        ck(depth<300)
        for j in range(n,0,-1):
            l=H[j][lo[j]]
            lo[j-1]=max(lo[j-1],l)
            if lo[j-1]>hi[j-1]:return 1
        for j in range(1,n+1):
            h=bisect_right(H[j],hi[j-1])-1
            hi[j]=min(hi[j],h)
            if lo[j]>hi[j]:return 1
        if 100*sum(lo)>right*N or 100*sum(hi)<left*N:return 1
        for c,b,t in coeff:
            if sum(upper(j,l,h,c,b)for j,(l,h) in enumerate(zip(lo,hi)))<t:return 1
        j=max(range(n+1),key=lambda k:hi[k]-lo[k])
        if hi[j]==lo[j]:
            raise ArithmeticError((n,lo))
        mid=(lo[j]+hi[j])//2
        h=hi.copy();h[j]=mid
        l=lo.copy();l[j]=mid+1
        return explore(lo,h,depth+1)+explore(l,hi,depth+1)
    lo=[0]*(n+1);lo[0]=1
    hi=W.copy();hi[-1]=0
    count=explore(lo,hi)
    upper.cache_clear()
    return count

K=[0]*4+[5,10,20,40]+list(range(50,1000,50))+[960,980,990,995]+[1000]*4
G=10**11
@lru_cache(None)
def basis(m):
    t=1000*m
    b=[int(i<=t<j) for i,j in zip(K,K[1:])]
    for d in (1,2,3):
        nxt=[]
        for i in range(len(b)-1):
            x,y,z,w=K[i],K[i+d],K[i+1],K[i+d+1]
            nxt.append(((t-x)/(y-x)*b[i] if x<y else 0)+((w-t)/(w-z)*b[i+1] if z<w else 0))
        b=nxt
    ck(sum(b)==1)
    return tuple((i,a) for i,a in enumerate(b) if a)
def bezier(values):
    x,y,z,t=values
    u=27*y-8*x-t
    v=27*z-8*t-x
    return (x,(2*u-v)/18,(2*v-u)/18,t)

def guard(n):
    V=[[F(int(w),G) for w in row.split()] for row in open('g%d.txt'%n)]
    ck(len(V)==31 and all(len(row)==3 for row in V))
    for j in range(344,364):
        m=[F(3*j+k,1200) for k in range(4)]
        B,A1,A2=[bezier(sum(u*V[i][r] for i,u in basis(t)) for t in m) for r in range(3)]
        ck(min(*A1,*A2)>0)
        for t,Y in zip(m,B):
            ck(F(105,1000)-F(65,100)*(t-F(88,100))>Y)

if __name__=='__main__':
    # L16(.86) from the supporting line j=6, slope 1/4.
    bound=((16-2*6)*F(14,100)+F(sum(2*(6-r)*comb(16,r) for r in range(6)),2**16))/16
    ck(bound<F(55,1000))
    ck(len(sys.argv)>=3)
    for n in map(int,sys.argv[1:]):
        guard(n)
        print("Tail guard passed",n)
    print("Tail caps passed",sum(verify(n) for n in range(10,16)))
