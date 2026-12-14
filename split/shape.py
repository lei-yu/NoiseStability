"""Verify spline endpoints and strict concavity on all means using integers."""
def table(path):
    V=[[int(w) for w in row.split()] for row in open(path)]
    assert len(V)==31 and all(len(row)==3 for row in V)
    for M in [V,V[::-1]]:
        assert [r[0] for r in M[:4]]==[M[1][0]*k for k in (0,1,3,7)]
        assert all(r[1:]==M[0][1:] for r in M[:4])
    return V
def run(prefix,ns,d,k1,k2):
    D=10**11
    N=1000
    def Q(k,i):
        return (100*(100-k)*i*i*(300*N-k*i),(100*N-k*i)**3)
    q=[[Q(k,i) for i in range(N+1)] for k in (k1,k2)]
    V=[table(prefix+str(n)+'.txt') for n in ns]
    bound=10**6
    for h,(m,n) in enumerate(zip(ns,ns[1:])):
        for (_,u,v),(_,w,z) in zip(V[h],V[h+1]):
            for a,b in ((2*m*u,2*m*v),(m*w+n*u,m*z+n*v),(2*n*w,2*n*z)):
                A,B=q
                J=2*d*D
                for i in range(N):
                    c,r=A[i+(a<0)]
                    f,t=B[i+(b<0)]
                    y=J*r*t
                    x=y+a*c*t+b*f*r
                    assert x>0,(prefix,m,n,a,b,i)
                    bound=min(bound,(10**6*x)//y)
    assert bound >= {"k":108316, "g":113888}[prefix]
    print(prefix,'PASS',bound,'/10^6')
run('k',[*range(70,321,10),325],1000,30,85)
run('g',[15,*range(500,7001,500)],100000,50,94)
