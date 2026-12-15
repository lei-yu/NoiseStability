// Exact profile at positive noise. Run without standard input.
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
constexpr I v[N]={-175000000000000,-48599536532262,-7234841646780,-539736168390,300959136234,245685623437,260497873788,256195181279,202413732707,230075434293,241651815803,98793000795957,82865997658007,-175000000000000,-163518056199948,-12447925410243,2696903113165,-63642951547,2081566432,125573675209594,17454754361712,2974819949886,85322298488798,-175000000000001,72209690103917,175000000000000,97966493142158,-2147579332580};
constexpr I w[N]={120848575051982,8404461377190,-222742622219798,-54849350237720,5258264453577,-669123296016,708675051396,-104099698487,658498093636,-324995197765,610207028070,-156917519291068,230000000000000,-230000000000000,230000000000000,3298346040650,-8769843376291,112008386792,-4929464209,-230000000000000,173375737994300,158547306873990,230000000000000,-230000000000000,166718549658569,-70770391382553,-134837917296774,14704331058578};
A k[N],b[N],B[N];
A pol(A m,A *a){
 A value=0;
 for(int i=0;i<N;i++)value=value+a[i]/(1+k[i]*m);
 return m*(1-m)*value;
}
A pos(A H){
 if(H.lo()>=0)return H;
 if(H.hi()<=0)return 0;
 I u=H.hi();
 return A(u/2,0,0,0,(u+1)/2);
}
A dotm(A z,A *a){
 A y=0;
 for(int i=0;i<N;i++)y=y+a[i]/(1+k[i]*z);
 return y;
}
bool test(A z,A t,int rule,bool left){
 A b0=0,d=0,d2=0;
 A m=left?z:1-z,Z=1-m;
 if(rule==2){
   if((t*t*m-dec(1370)*dec(1370)*Z).lo()>0)return true;
 }
 for(int i=0;i<N;i++){
   A y=inv(1+k[i]*z),v=b[i]*y;
   b0=b0+v;
   d=d+v*y*(1-2*z-k[i]*z*z);
   if(rule==0)d2=d2+v*(1+k[i])*y*y;
 }
 A P=z*(1-z)*b0,D=pos(d);
 if(rule==0){
   if(b0.lo()<=0||d.norm()>=4*U||(z*(1-z)*b0*b0-dec(4900)).hi()>=0)return false;
   if(z.hi()>=U/2 && (z-dec(5020)).lo()<=0 && (d+dec(600)).lo()<=0)return false;
   if(d2.lo()<0 && (d.hi()>0||(z-dec(8200)).lo()<=0))return false;
   if((z-dec(8200)).lo()<=0 && (d+1).lo()<=0)return false;
   if((z-dec(9800)).hi()>=0 && (1-z*b0).lo()<=0)return false;
   if((z-dec(9800)).lo()<=0 && ((dec(996175)/100-dec(50)*D+(z.hi()<dec(8100).lo()?number(372,100000)*pos(-d):0))*dotm(z,B)-b0).lo()<=0)return false;
   return true;
 }
 A L=1-number(2253,100000)*D;
 A x=rule==1?dec(400)*P*t:m*t;
 A u=Z*b0;
 if(rule==2&&(t-dec(400)*u).hi()<0)return true;
 A T=0,N0=0;
 for(int i=0;i<N;i++){
   A l=k[i];
   A y=1+l*z;
   A v=b[i]*inv(y-l*x)*inv(y+l*x);
   T=T+v*(1-2*z-l*(z*z-x*x));
   N0=N0+v*(1+l)/y;
 }
 if(N0.hi()<=0)return true;
 if(rule==1)return (number(44341,100000)*L-2*N0*P*(1+dec(400)*(pos(-T)+dec(200)))).lo()>0;
 A U0=u-t*T,lim=U0-t/2;
 if(lim.lo()<=0 && (dec(3950)-N0*x).lo()<=0)return false;
 if(lim.hi()>=0 && (t*(L-(2-L)*(4*N0*m*U0+number(126,100000)+number(625,100000)*pos(T)+number(251,100000)*pos(-T)))-(2-L)*number(3760,1000000)*u).lo()<=0)return false;
 return true;
}
long long verify(I l,I r,I u,I v,int rule,bool left,int depth=0) {
 A m((l+r)/2,(r-l+1)/2,0,0,0),t((u+v)/2,0,(v-u+1)/2,0,0);
 valid=true;
 if(test(m,t,rule,left)&&valid)return 1;
 if(depth>80){
   fprintf(stderr,"bound %lld %lld%lld %lld\n",l,r,u,v);
   fprintf(stderr,"Failed %d: %.15g %.15g valid%d\n",rule,m.mid(),t.mid(),valid);exit(1);}
 double ratio=rule==1?.002:(.5/max(.02,t.mid()));
 if((r-l)>max(1.e-5,min(m.mid(),1-m.mid()))*ratio*(v-u)) {
  I h=(l+r)/2;
  return verify(l,h,u,v,rule,left,depth+1)+verify(h,r,u,v,rule,left,depth+1);
 }
 I h=(u+v)/2;
 return verify(l,r,u,h,rule,left,depth+1)+verify(l,r,h,v,rule,left,depth+1);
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
   k[i]=number(K[i],1000);b[i]=number(v[i],1000000000000LL);B[i]=number(w[i],1000000000000LL);}
 check((pol(.5,b)-number(250060,1000000)).lo()>0);
 long long c=line(dec(4799).lo(),dec(5201).hi(),b,dec(500),.5,number(25017,100000));
 c+=line(dec(7139).lo(),dec(7861).hi(),b,dec(5400),.75,number(18091,100000));
 printf("Lines %lld\n",c);fflush(stdout);
 for(int j=0;j<3;j++)for(int p=0;p<2;p++){
    long long n=verify(p?U/2:0,p?(j==0?U:dec(9800).hi()):U/2,0,j==0?0:U,j,p==0);
    printf("Part %d %d passed %lld boxes\n",j,p,n);fflush(stdout);
 }
}
