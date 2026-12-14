from fractions import Fraction as F
import sys
kn=[0]*4+[1,2,4,8]+list(range(10,200,10))+[192,196,198,199]+[200]*4
def get(p):
 C=[[F(int(u),10**11) for u in l.split()] for l in open(p)]
 assert len(C)==31 and len(kn)==35
 def sp(j,l):
  t=[F(i,200) for i in kn]
  d=[[C[i][l],F(0),F(0),F(0)] for i in range(j-3,j+1)]
  for r in range(1,4):
   for h in range(3,r-1,-1):
    i=j-3+h
    u=t[i+4-r]-t[i]
    d[h]=[((t[i+4-r]-t[j])*d[h-1][k]+(t[j]-t[i])*d[h][k]+(d[h][k-1]-d[h-1][k-1] if k else 0))/u for k in range(4)]
  return d[-1]
 a=[[sp(i,l) for l in range(3)]for i in range(3,31)]
 assert a[14][1][0]==0 and a[14][2][0]==0
 assert all(c[j]==0 for r in [0,-1] for l,c in enumerate(a[r]) for j in range(1+int(l==0),4))
 return a
for x in sys.argv[1:]:
 a=get(x)
 with open(x+'.in','w') as out:
  for r in a:
   for q in r: print(*[float(e).hex() for e in q],file=out)
