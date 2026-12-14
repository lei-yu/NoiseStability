"""Endpoint variant of the OR annulus."""
from certann import Q,check,bound

def run():
    grid=[Q(j,5000) for j in [0,4,10,16,20,22,25]]
    lam,bonus=Q('.54'),Q('.0043')
    T0,T1=Q(1,16),Q('.16')
    count=0
    for l,h in zip(grid,grid[1:]):
        for t in T0,T1:
            m=(1-h*h)*t
            q=(Q('.575')-Q('1.31')*h)*m*(1-m)/(1+3*m)-(Q('.70711')-Q('.24')*l-lam)*t
            check(q>=4*bonus)
        r,n=bound(l,h,T0,T1,lam,bonus)
        check(r>=0)
        count+=n
    print('Extra OR annulus passed',len(grid)-1,'strips and',count,'triangles')
if __name__=='__main__':
    run()
