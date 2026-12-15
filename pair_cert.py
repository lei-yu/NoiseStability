from sympy import Poly, symbols
import numpy as np
from math import factorial,comb
x,y,z=symbols('x y z')
def conv(n):
 return np.array([[comb(i,j)*factorial(j)*factorial(n-j) if i>=j else 0 for j in range(n+1)] for i in range(n+1)],dtype=object)
def split(n):
 return np.array([[comb(i,j)<<(n-i) if i>=j else 0 for j in range(n+1)] for i in range(n+1)],dtype=object)
def integer(P):
 M=np.zeros(tuple(d+1 for d in P.degree_list()),dtype=object)
 for i,c in P.terms():M[i]=int(c)
 return M
def bern(P):
 M=integer(P)
 for i,n in enumerate(P.degree_list()):
    M=np.moveaxis(np.tensordot(conv(n),M,axes=(1,i)),0,i)
 return M
def check(t):
 if not t: raise RuntimeError("Verification failed")
def verify(M,x,y,z,d=0,p=0,restrict=True):
 if M.min()>=0 or restrict and x*y*z*100>=12*(1<<d):return 1
 if d>=46:raise ArithmeticError([x,y,z,d,M.min(),p])
 S=split(M.shape[0]-1)
 l=np.tensordot(M,S,axes=([0],[1]))
 r=np.tensordot(M[::-1],S,axes=([0],[1]))[:,:,::-1]
 return verify(l,y,z,2*x,d+1,p+1,restrict)+verify(r,y,z,2*x+1,d+1,p+1,restrict)
def build():
 X,Y,Z=[Poly(a,x,y,z) for a in [x,y,z]]
 R=X*Y*Z
 E=(1+Y*Z)*(1+Z)
 V=((1+3*R)*(2-X-X*Y)+8*R**2)*E-8*Y*Z**2*(1+R)**2
 P=(1-X)*(1-Y*Z)+Y*(1-X*Y)*(1-Z)
 L=(8+R)*(8+X**2*Z**2*(1-Y**2)**2)
 T=4*(1+Y)
 # L0=T/(XYL) and S=XP/(1+R)
 # target L0*(S + 7*1.99 R^2 L0 X^2*(1-Y)^2)-(.041-.135 R)*V^2/(E^2*(1-R)^6)
 A=T*(1-R)**6*E**2*(1000*P*L+13930*X**2*Y*Z**2*T*(1-Y)**2*(1+R))
 B=(41-135*R)*(1+R)*Y*V**2*L**2
 return A-B
if __name__=='__main__':
 p=build();print(p.degree_list(),flush=True)
 n=verify(bern(p),0,0,0)
 print("passed",n)
