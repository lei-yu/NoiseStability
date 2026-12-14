#include<bits/stdc++.h>
using namespace std;
using D=double;
inline D sq(D a){return a*a;}
const D EPS=3.e-14;
struct A{
 D u,a,b,c,e;
 A(D u=0,D a=0,D b=0,D c=0,D e=0):u(u),a(a),b(b),c(c),e(e+1e-180){}
 D lin()const{return fabs(a)+fabs(b)+fabs(c);}
 D r()const{return lin()+e;}
 D n()const{return abs(u)+r();}
 D lo()const{assert(isfinite(u)&&isfinite(r()));return u-r()-EPS*n()-1e-180;}
 D hi()const{return u+r()+EPS*n()+1e-180;}
 A en()const{return {u,a,b,c,e+EPS*(1+n())};}
};
A operator-(A v){return {-v.u,-v.a,-v.b,-v.c,v.e};}
A operator+(A x,A y){
 return {x.u+y.u,x.a+y.a,x.b+y.b,x.c+y.c,x.e+y.e+EPS*(x.n()+y.n())};}
A operator-(A x,A y){return x+(-y);}
A operator*(A x,A y){
 D e=x.e*abs(y.u)+y.e*abs(x.u)+x.r()*y.r()+EPS*x.n()*y.n();
 return {x.u*y.u,x.u*y.a+y.u*x.a,x.u*y.b+y.u*x.b,x.u*y.c+y.u*x.c,e};}
A operator*(D x,A y){return {x*y.u,x*y.a,x*y.b,x*y.c,abs(x)*(y.e+EPS*y.n())};}
A operator*(A y,D x){return x*y;}
A inv(A x){
 if(x.lo()<=0)return {0,0,0,0,1e12};
 D t=1/x.u;
 return {t,-t*t*x.a,-t*t*x.b,-t*t*x.c,t*t*(x.e+sq(x.r())/x.lo())+EPS*t};
}
A rt(A x){
 if(x.lo()<=0)return {0,0,0,0,1e6};
 D h=sqrt(x.u);D s=sqrt(x.lo())+h;
 return {h,x.a/(2*h),x.b/(2*h),x.c/(2*h),(x.e+sq(x.r()/s))/(2*h)+EPS*h};
}
A ratn(int n,int d){return A(D(n)/d).en();}
constexpr int T=28;
const int knots[]={0,1,2,4,8,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,192,196,198,199,200};
const int ksel[2]={500,940};
struct Spline{
 A c[T][3][4];
 void read(string fname){
 FILE*f=fopen(fname.c_str(),"r");assert(f);
 for(auto &r:c)for(auto &z:r)for(auto &v:z){double t;assert(fscanf(f,"%la",&t)==1);v=A(t).en();}
 fclose(f);
 }
};
Spline sp0,sp1;
A knot(int j){return ratn(knots[j],200);}
A psi(A x,A h){
 // x(1-h/x)_+^3, x,h>=0
 if(x.hi()<=h.lo())return 0;
 D t=x.u>0?clamp(h.u/x.u,0.,1.):1.;
 D p=(1+2*t)*sq(1-t),q=-3*sq(1-t);
 D err=0;
 for(auto X:{max(0.,x.lo()),x.hi()})for(auto Y:{max(0.,h.lo()),h.hi()}){
  D v=X>Y?X*sq(1-Y/X)*(1-Y/X):0;
  err=max(err,v-p*X-q*Y);
 }
 err+=1e-13*(1+x.n()+h.n());
 return p*x+q*h+A(err*.5,0,0,0,err*.5);
}
struct Par{
 A s,x,X,V[3],S[3],T1[3],N[3],lam;
 void eval(int j,A m,A X0,A sn,A w){
  x=X0;s=sn;X=x*x;lam=x*inv(s);
  A y=m-knot(j);
  auto get=[&](int i,int l,int k){return sp0.c[i][l][k]+w*(sp1.c[i][l][k]-sp0.c[i][l][k]);};
  for(int l=0;l<3;l++){
    A c[4];for(int k=0;k<=3;k++)c[k]=get(j,l,k);
    V[l]=c[0]+y*(c[1]+y*(c[2]+y*c[3]));
    T1[l]=c[1]+y*(2.*c[2]+3.*y*c[3])+X*c[3];
    N[l]=-c[2]-3.*y*c[3];
  }
  for(int i=1;i<T;i++){
   A h=i<=j?m-knot(i):knot(i)-m;
   if(h.lo()>=x.hi())continue;
   A P=.5*psi(x,h);
   for(int l=0;l<3;l++){
    A D=(get(i,l,3)-get(i-1,l,3))*P;
    N[l]=N[l]-D; T1[l]=T1[l]+(i<=j?-D:D)*x;
   }
  }
  for(int l=0;l<3;l++)S[l]=V[l]-X*N[l];
 }
};
struct Pt{
 A LL[3],MM[3],NN[4],DD[3],u,v;
 // a=larger root, z=smaller/larger
 void make(A s,A a,A z){
  u=1-a;v=1-z;
  A b=a*z,P=a+b,r=rt(z*z+.25*s*s*(1-z*z)*(1-z*z));
  A nu=.25*(1+z)*(1+z)*inv(r+z)*inv(rt(1+z*z+2*r)+1+z);
  A d=a*nu*s*s*v*v;
  LL[0]=.5*(1+z*z);MM[0]=.5*z;
  NN[0]=1-P;NN[3]=.5*P;DD[0]=nu;
  for(int j=1;j<3;j++){
   A k=ratn(ksel[j-1],1000);
   A X=inv(1-k*a),Y=inv(1-k*b);
   LL[j]=.5*a*(X+z*z*z*Y); MM[j]=.5*b*z*Y;
   // (H(a)-H(b))/(a-b), H(a)=a²−(1-k)a³/(1-ka)
   NN[j]=P-(1-k)*(P*P-a*b-k*a*b*P)*X*Y;
   // curvature formula
   A F=(1-k*a)*(1-k*b);
   A F1=F+2.*k*(-1+k*(P+d))*d;
   A c=(1-k)*inv(k*k)*(1+(F+2.*(1-.5*k*P)*(-1+k*(P+d)))*X*Y*inv(F1));
   DD[j]=nu*c;
  }
 }
};
struct Cf{
 A l[3],m[3],n[4],d[3];
 void init(const Par&p,A K,A q){
  A X=p.X,s=p.s,x=p.x;
  l[0]=K;n[0]=q;d[0]=1;n[3]=p.N[0]+K*p.S[0]-2.*s*q*p.T1[0];
  for(int j=1;j<3;j++){
   l[j]=s*(p.N[j]+K*p.S[j]-2.*s*q*p.T1[j]);
   d[j]=s*p.V[j];
   n[j]=.5*(1-K*X)*p.T1[j]+s*q*p.S[j];
  }
  for(int j=0;j<3;j++)m[j]=l[j]*p.lam;
 }
};
struct Row{D g,k,q,v,a=0,z=0;D operator()(D K,D Q){return (v-k*K-q*Q)/g;}};
struct LP{
 vector<Row> lines;
 D K=0,q=0,w=0,scale;
 void init(const Par&p,bool dense){
  lines.clear();
  D l=p.lam.u;
  D h=max(.004,p.V[0].u);
  scale=1/h;
  D x=p.x.u,s=p.s.u;
  // rows v>=k*K+q*Q+g*slack
  lines.push_back({.15*h,-1.,0.,0.});
  lines.push_back({h,x*x,2*s*x,1.});
  lines.push_back({h,x*x,-2*s*x,1.});
  lines.push_back({.2*h,1.,0.,10./(h*h)});
  lines.push_back({h,0.,1.,80./h});
  lines.push_back({h,0.,-1.,80./h});
  Cf C[3];for(int i=0;i<3;i++)C[i].init(p,D(i==1),D(i==2));
  vector<double> zz;
  for(int i=0;i<=40;i++)zz.push_back(sq(i/40.));
  for(double t=.025;t<6;t*=1.18)if(t*l<h)zz.push_back(1-t*l/h);
  if(l<.32*h){for(double t=.3;t<1.95;t*=1.026)if(t*l<h)zz.push_back(1-t*l/h);}if(dense){for(int i=0;i<65;i++)zz.push_back(sq((i+.5)/65.));for(double t=.025;t<6;t*=1.04)if(t*l<h)zz.push_back(1-t*l/h);} int first=zz.size();
  if(l>.16)for(double t=(dense?.012:.22);t<=(dense?7:3.5);t*=(dense?1.022:1.047))if(t*s<1.)zz.push_back(t*s);
  int iy=0;
  for(double z:zz){iy++;
   double xi=(1-z)/l;
   int n=iy>first?(dense?72:48):(l<.36*h?(dense?72:36):24);
   for(int ia=0;ia<=(iy>first?(dense?29:12):n);ia++){double a=1-sq(ia/D(n));
    double b=a*z;
    double r=hypot(z,s*(1-z*z)/2);
    double nu=.25*sq(1+z)/(r+z)/(sqrt(1+z*z+2*r)+1+z);
    double delta=a*nu*s*s*sq(1-z);
    double P=a+b;
    double Y[3]={(1-a+z*(1-b))/2},Z[4]={1-P,0,0,P*.5},J[3]={nu};
    for(int j=1;j<=2;j++){
     double k=ksel[j-1]*.001,F=(1-k*a)*(1-k*b),F1=F+2*k*(-1+k*(P+delta))*delta;
     Y[j]=.5*a*((1-a)/(1-k*a)+z*z*(1-b)/(1-k*b));
     Z[j]=P-(1-k)*(P*P-a*b-k*a*b*P)/F;
     J[j]=nu*(1-k)/(k*k)*(1+(F+2*(1-.5*k*P)*(-1+k*(P+delta)))/F/F1);
    }
    double r0[3],wt=xi*.5+Y[0]/h;
    if(!wt) continue;
    for(int i=0;i<3;i++){
     auto&c=C[i];D v=-xi*c.n[3].u*Z[3];
     for(int j=0;j<3;j++)v+=c.l[j].u*Y[j]-xi*c.n[j].u*Z[j]+xi*xi*c.d[j].u*J[j];
     r0[i]=v;
    }
    lines.push_back({wt,r0[0]-r0[1],r0[0]-r0[2],r0[0],a,z});
   }
  }
  // limit at z=a=1
  double t[3];for(int i=0;i<3;i++){
   auto&c=C[i];t[i]=.5*c.m[0].u+c.n[0].u-c.n[3].u;
   for(int j=1;j<=2;j++)t[i]+=(.5*c.m[j].u+c.n[j].u)/(1-ksel[j-1]*.001);
  }
  lines.push_back({.5,t[0]-t[1],t[0]-t[2],t[0]});
 }
 Row opt[3];D nk[3],nq[3];bool solve(){
  int ind[3]={0,1,2};
  for(int it=0;it<60;it++){
   D a[3][3],h[3][3];
   for(int i=0;i<3;i++){
    Row&t=lines[ind[i]];a[i][0]=t.g;a[i][1]=t.k;a[i][2]=t.q;
   }
   for(int i=0;i<3;i++){
    D *x=a[(i+1)%3],*y=a[(i+2)%3];
    for(int j=0;j<3;j++)h[i][j]=x[(j+1)%3]*y[(j+2)%3]-x[(j+2)%3]*y[(j+1)%3];
   }
   D det=0;for(int j=0;j<3;j++)det+=a[0][j]*h[0][j];if(abs(det)<1e-27)return false;
   K=q=w=0;
   for(int i=0;i<3;i++){
    D u=lines[ind[i]].v/det;
    w+=u*h[i][0];K+=u*h[i][1];q+=u*h[i][2];
   }
   int pick=-1;D err=1e-9*(1+abs(w));
   for(int i=0;i<(int)lines.size();i++){
    auto&t=lines[i];D e=(t.g*w+t.k*K+t.q*q-t.v)/(t.g);
    if(e>err){pick=i;err=e;}
   }
   if(pick<0){for(int i=0;i<3;i++){nk[i]=h[i][1]/det;nq[i]=h[i][2]/det;opt[i]=lines[ind[i]];} return true;}
   auto&r=lines[pick];D rat=1e20;int k=-1;
   for(int j=0;j<3;j++){
    auto z=h[j];D b=r.g*z[0]+r.k*z[1]+r.q*z[2];
    if(b/det>1e-13&&z[0]/b<rat){rat=z[0]/b;k=j;}
   }
   if(k<0)return false;ind[k]=pick;
  }
  return false;
 }
};
