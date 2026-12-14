"""Exact cap and OR comparisons for g*.txt."""
from fractions import Fraction as Q
from functools import lru_cache
import sys
K=[0]*4+[5,10,20,40]+list(range(50,1000,50))+[960,980,990,995]+[1000]*4
D=10**11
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
    assert sum(b)==1
    return tuple((i,a) for i,a in enumerate(b) if a)
def bezier(values):
    x,y,z,t=values
    u=27*y-8*x-t
    v=27*z-8*t-x
    return (x,(2*u-v)/18,(2*v-u)/18,t)
assert 32*176776**2<10**12
def check(n,upper):
    a,b=[(517,400),(514,373),(510,360),(510,346),(508,320),(509,290),(510,250)][(upper-1)//1000]
    s=Q(n,100000)
    V=[[Q(int(w),D) for w in row.split()] for row in open('g%d.txt'%n)]
    assert len(V)==31 and all(len(row)==3 for row in V)
    margin=Q(1)
    for j in range(220,340):
        m=[Q(3*j+k,1200) for k in range(4)]
        B,A1,A2=[bezier(sum(u*V[i][r] for i,u in basis(t)) for t in m) for r in range(3)]
        assert min(*A1,*A2)>0
        for t,Y in zip(m,B):
            if j<252:
                margin=min(margin,Q(246,1000)-Q(205,1000)*(t-Q(56,100))-Y)
            else:
                margin=min(margin,Q(219,1000)-Q(31,100)*(t-Q(67,100))-Y,Q(182,1000)-Q(52,100)*(t-Q(75,100))-Y)
            if 275<=j<325:
                margin=min(margin,Q(176776,1000000)-s/16-Q(a,1000)*(t-Q(3,4))+Q(b,100000)-Y)
    assert margin>0,(n,upper,margin)
    return margin
knots=list(map(int,sys.argv[1:]))
assert len(knots)>=2 and 0<knots[0]<knots[-1]<=7000
for i,j in zip(knots,knots[1:]):
    assert i<j
    margin=min(check(i,j),check(j,j))
    print('PASS',i,j,'margin >',int(10**7*margin)-1,'/ 10^7')
