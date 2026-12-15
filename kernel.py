import sympy as S
h,t=S.symbols('h t')
c=(h*(2+h))**2/2
B=1-S.Rational(13,5)*c;E=c/h-S.Rational(13,5)*c
D=1-t*B+t*t*E
U=2*c*t*D+c*c*t*t
P=S.cancel((2*c*t*D**4-U*((1-t)*D**2+U))/(c*t*t*(1-t)))
a,b=S.Rational(3,20),S.Rational(37,200)
for name,F in [('P',P),('D',D),('E',E),('B',B)]:
 F=S.Poly(F,h,t)
 n,m=F.degree(h),F.degree(t)
 # power after h=(a+b*x)/(1+x), t=y/(1+y)
 G=sum(v*(a+b*h)**i*(1+h)**(n-i)*t**j*(1+t)**(m-j) for (i,j),v in F.terms())
 G=S.Poly(G,h,t)
 print(name,n,m,min(G.coeffs()),len(G.coeffs()),min(float(w)for w in G.coeffs()))
 assert min(G.coeffs())>0 and len(G.coeffs())==(n+1)*(m+1)
