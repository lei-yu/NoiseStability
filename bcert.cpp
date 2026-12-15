// Exact check of a boundary profile. Run with output of uplenum.cpp on standard input.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr I U=I(1)<<42, limit=I(1)<<60;
thread_local bool valid=true;
I checked(W t) {
 if(t>limit || t< -limit){valid=false;return 0;}
 return I(t);
}
I proposed(double x){
 if(!(abs(x)<double(limit)/U)){valid=false;return 0;}
 return I(x*U);
}
I divide_up(W a,I b) {
 if(b<=0 || a<0){valid=false;return 0;}
 return checked((a+b-1)/b);
}
// (a + b*xi + c*eta + d*zeta +/- e)/U, with three variables in [-1,1].
struct A {
 I a,b,c,d,e;
 A(I a,I b,I c,I d,I e):a(checked(a)),b(checked(b)),c(checked(c)),d(checked(d)),e(checked(e)){}
 A(double x=0):A(proposed(x),0,0,0,0){}
 I radius()const{return abs(b)+abs(c)+abs(d)+e;}
 I norm()const{return abs(a)+radius();}
 I lo()const{return a-radius();}
 I hi()const{return a+radius();}
 double mid()const{return double(a)/U;}
};
A number(I numerator,I denominator){
 I a=checked(W(numerator)*U/denominator);
 return A(a,0,0,0,1);
}
A dec(I x){return number(x,10000);}
A operator-(A x){return A(-x.a,-x.b,-x.c,-x.d,x.e);}
A operator+(A x,A y){
 return A(x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e);}
A operator-(A x,A y){return x+(-y);}
A operator*(A x,A y){
 W rem=W(x.e)*abs(y.a)+W(y.e)*abs(x.a)+W(x.radius())*y.radius();
 auto mul=[&](I p,I q){return checked((W(p)*y.a+W(q)*x.a)/U);};
 return A(checked(W(x.a)*y.a/U),mul(x.b,y.b),mul(x.c,y.c),mul(x.d,y.d),
          checked(W(divide_up(rem,U))+4));
}
A inv(A x){
 I den=abs(x.a)-x.radius();
 if(den<=0){valid=false;return 0;}
 double q=1/x.mid(),u=-q*q/U;
 A y(proposed(q),proposed(u*x.b),proposed(u*x.c),proposed(u*x.d),0);
 y.e=divide_up(W(U)*(1-x*y).norm(),den);
 return y;
}
A operator/(A x,A y){return x*inv(y);}
A sq(A x){return x*x;}

constexpr int N=28;
constexpr I K[N]={0, 1000, 4000, 10000, 25000, 80000, 280000, 1200000, 4800000, 20000000, 100000000, -450, -700, -820, -910, -960, -980, -995, -999, 350, 2200, 6500, -250, -580, -764, -866, -930, -975};
constexpr I w[N]={120848575051982,8404461377190,-222742622219798,-54849350237720,5258264453577,-669123296016,708675051396,-104099698487,658498093636,-324995197765,610207028070,-156917519291068,230000000000000,-230000000000000,230000000000000,3298346040650,-8769843376291,112008386792,-4929464209,-230000000000000,173375737994300,158547306873990,230000000000000,-230000000000000,166718549658569,-70770391382553,-134837917296774,14704331058578};
A k[N],B[N];
A pol(A m,A *a){
 A value=0;
 for(int i=0;i<N;i++)value=value+a[i]/(1+k[i]*m);
 return m*(1-m)*value;
}
bool test(A m,A t,int rule,int part) {
 A x=0;
 if(rule==1){
    A a=part<5?m:1-m;
    int j=part<5?part:9-part;
    int offsets[]={0,2,22,114,374};
    A cap=((9-2*j)*a+number(offsets[j],512))/9;
    x=t*cap;
 }
 A Bv=0,T=0,N0=0;
 for(int i=0;i<N;i++){
  A l=k[i],z=1+l*m, d=inv(z);
  Bv=Bv+B[i]*d;
  if(rule!=1) continue;
  A num=B[i];
  A r=l*x,D=inv(z-r),E=inv(z+r);
  T=T+num*(1-2*m-l*(m*m-x*x))*D*E;
  N0=N0+num*(1+l)*d*D*E;
 }
 A J=m*(1-m)*Bv;
 if(rule==2)return (dec(13200)-m*Bv).lo()>0;
 if(rule==3)return (dec(13800)-m*Bv).lo()>0;
 if(rule==0)return Bv.lo()>0;
 return (1-4*N0*(J-x*T)).lo()>0;
}
long long verify(I l,I r,I u,I v,int rule,int part,int depth=0) {
 A m((l+r)/2,(r-l+1)/2,0,0,0),t((u+v)/2,0,(v-u+1)/2,0,0);
 valid=true;
 if(test(m,t,rule,part)&&valid)return 1;
 if(depth>75){
   fprintf(stderr,"Failed %d part %d: %.13g %.13g\n",rule,part,m.mid(),t.mid());exit(1);}
 if((r-l)>max(1.e-7,min(m.mid(),1-m.mid()))*.55*(v-u)) {
  I h=(l+r)/2;
  return verify(l,h,u,v,rule,part,depth+1)+verify(h,r,u,v,rule,part,depth+1);
 }
 I h=(u+v)/2;
 return verify(l,r,u,h,rule,part,depth+1)+verify(l,r,h,v,rule,part,depth+1);
}
long long line(I l,I r,A *a,A slope,A point,A intercept,int depth=0){
 valid=true;
 A m((l+r)/2,(r-l+1)/2,0,0,0);
 A h=intercept-(m-point)*slope-pol(m,a);
 if(valid && h.lo()>0)return 1;
 if(depth>45){fprintf(stderr,"Line failed %.12g %.12g\n",m.mid(),h.mid());exit(1);}
 return line(l,(l+r)/2,a,slope,point,intercept,depth+1)+line((l+r)/2,r,a,slope,point,intercept,depth+1);
}
void check(bool b){if(!b||!valid)abort();}
int main(){
 for(int i=0;i<N;i++){
   k[i]=number(K[i],1000);B[i]=number(w[i],1000000000000LL);}
 int total=0;
 for(int i=0;i<=256;i++) {
    int j,g,n,h;
    check(scanf("%d%d%d%d",&j,&g,&n,&h)==4);
    check(j==i && h==int(i==128||i>=189&&i<=195)+int(i>=189&&i<=193)+int(i==191)); total+=n;
    if(i>0&&i<256)check((number(g,512000000)-pol(i/256.,B)).lo()>0);
 }
 check(total==16175190);
 puts("Eight-bit check passed.");
 long long count=line(dec(4719).lo(),dec(5281).hi(),B,dec(500),.5,number(25210,100000));
 count+=line(dec(6874).lo(),dec(8126).hi(),B,dec(5400),.75,number(18162,100000));
 printf("Lines passed. %lld boxes\n",count);
 printf("Positivity passed. %lld boxes\n",verify(0,U,0,0,0,0));fflush(stdout);
 printf("Tail %lld %lld\n",verify(U*127/128,dec(9956).hi(),0,0,2,0),verify(dec(9956).lo(),U,0,0,3,0));
 int grid[]={0,1,10,46,130,256,382,466,502,508,512};
 long long s=0;
 #pragma omp parallel for reduction(+:s) schedule(dynamic)
 for(int part=0;part<9;part++) {
   long long n=verify(grid[part]*(U/512),grid[part+1]*(U/512),0,U,1,part);
   printf("Part %d passed, %lld boxes\n",part,n);fflush(stdout);s+=n;
 }
 printf("PASS %lld boxes\n",s);
}
