from pair_cert import *
from sympy import Rational as Q, cancel
def sc(c0='.575',c1='1.31',kk=3,smax='.15'):
 s=x*Q(smax); t=y/2
 R=Q('.711')*s
 gamma=1-2*(1+5*R)*s*(Q(c0)-Q(c1)*s)/((1+R)*(1-R)**2)
 c=Q(c0)-Q(c1)*s;k=Q(kk)
 P=c*t*(1-t)/(1+k*t); N=c*(1+k)/(1+k*t)/(1+2*k*t)
 Ka=Q('.041')-Q('.135')*R
 w=4*Ka*gamma**2-N*(2*gamma*P+(7-2*gamma)*t*t*N)
 h=Poly(cancel(w).as_numer_denom()[0],x,y,z)
 M=bern(h)
 print('poly',h.degree_list(),M[0,0,0]>0)
 print(verify(M,0,0,0,restrict=False))
if __name__=='__main__':
 sc()
