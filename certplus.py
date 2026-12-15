from pair_cert import Poly,x,y,z,bern,verify,check
from sympy import Rational as R, cancel,prod
from certann import Q, bound, cert16

A=[100,177,196,347]; K=[0,1,4,32]
def check_profile():
    s=x/10; t=y/2
    r=R('.711')*s
    C=[R(a,1000) for a in A]
    U=1-3*s
    D=(1+r)*(1-r)**2
    G=D-2*(1+5*r)*s*U*sum(C)
    H=prod((1+k*t)*(1+2*k*t) for k in K)
    P=U*sum(c*t*(1-t)*cancel(H/(1+k*t)) for c,k in zip(C,K))
    N=U*sum(c*(1+k)*cancel(H/((1+k*t)*(1+2*k*t))) for c,k in zip(C,K))
    Ka=R('.041')-R('.135')*r
    w=4*Ka*G**2*H**2-D*N*(2*G*P+(7*D-2*G)*t*t*N)
    h=Poly(w,x,y,z).clear_denoms(convert=True)[1]
    M=bern(h)
    print('Profile polynomial',h.degree_list(),verify(M,0,0,0,restrict=False),'leaves')
    t=R('.30')
    der=sum(c*(1-2*t-k*t*t)/(1+k*t)**2 for c,k in zip(C,K))
    check(der>0)

def run():
    check_profile()
    table=[(517,400),(514,373),(510,360),(510,346),(508,320),
           (509,290),(510,250),(511,210),(512,170),(513,147)]
    total=0
    for j,(a,b) in enumerate(table,1):
        lam,bonus=Q(a,1000),Q(b,100000)
        grid=sorted(set([Q(h,5000) for l,h,z in cert16.small if h<50*j]+[Q(i,500) for i in range(5*j+1)]))
        count=0
        T0,T1=Q('.05'),Q('.25')
        for l,h in zip(grid,grid[1:]):
            for t in T0,T1:
                m=(1-Q('1.3')*h*h)*t
                q=(1-3*h)*m*(1-m)*sum(Q(a,1000)/(1+k*m) for a,k in zip(A,K))-(Q('.70711')-Q('.24')*l-lam)*t
                check(q>=4*bonus)
            r,n=bound(l,h,T0,T1,lam,bonus)
            check(r>=0)
            count+=n
        print('OR plus row',j,'passed',len(grid)-1,'strips and',count,'triangles',flush=True)
        total+=count
    print('Total',total)
if __name__=='__main__':
    run()
