// Upper band of the one-sided half-order induction.
// g++ -std=c++17 -O3 -fopenmp upper.cpp -o upper && ./upper
// All certified enclosures use integer arithmetic. Floating point only
// proposes trial parameters, reciprocals and square roots. Each proposal
// is checked by an exact residual or used as a freely chosen dyadic number.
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
constexpr I U=I(1)<<44, limit=I(1)<<60;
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
A root(A x){
 if(x.lo()<=0){valid=false;return 0;}
 double q=sqrt(x.mid()),u=.5/(q*U);
 A y(proposed(q),proposed(u*x.b),proposed(u*x.c),proposed(u*x.d),0);
 y.e=divide_up(W(U)*(x-y*y).norm(),y.lo());
 return y;
}
constexpr int sizes=28;
constexpr I K[18]={3, 11, 35, 120, 400, 1200, 3800, 10000, 30000, -30000, -16500, -12000, -10700, -10250, -10080, -10028, -10009, -10003};
constexpr I coefficients[sizes][19]={
 {778017104383, 1337429, -2611012, 25433297, 66610784, 1297819030, 4874869230, 39832968536, 288782441573, -90000000000, -60000000000, 106300201240, -2276315882, -1137102068, 574518202, -150351218, 51609764, -17048739, 4159980},
 {778867669425, 1356757, -2723282, 25961829, 65250486, 1315546572, 4815512641, 40692975699, 286752570935, -90000000000, -60000000000, 107589832818, -2705294067, -1005776319, 541239187, -142148162, 48927800, -16177474, 3952957},
 {779716096328, 1376029, -2835209, 26489738, 63896707, 1333269363, 4756312538, 41552513972, 284723175206, -90000000000, -60000000000, 108877032204, -3133588355, -874665898, 508013192, -133958886, 46251165, -15308432, 3746614},
 {780562338351, 1395242, -2946790, 27017011, 62549523, 1350987005, 4697271704, 42411560634, 282694328222, -90000000000, -60000000000, 110161762836, -3561185155, -743775248, 474841392, -125783697, 43579969, -14441657, 3540966},
 {781406420574, 1414398, -3058027, 27543663, 61208880, 1368699862, 4638388149, 43270127231, 280665990977, -90000000000, -60000000000, 111444044426, -3988091451, -613101882, 441723004, -117622243, 40913954, -13576955, 3335934},
 {782249579625, 1433508, -3168997, 28069970, 59873557, 1386415667, 4579608914, 44128665992, 278636454229, -90000000000, -60000000000, 112724936013, -4414704899, -482510663, 408619649, -109461458, 38245684, -12709557, 3129681},
 {785571921943, 1479892, -3459116, 29243939, 55633322, 1422244364, 4397781385, 46008116806, 272896774609, -90000000000, -60000000000, 115701363326, -5279405739, -261001604, 357691096, -97344553, 34325390, -11440689, 2828909},
 {786380540528, 1498534, -3567081, 29760650, 54348319, 1439721793, 4340854643, 46853071314, 270913789928, -90000000000, -60000000000, 116956814143, -5699327249, -131962311, 324917851, -89262139, 31684444, -10583399, 2625445},
 {786516960358, 1509750, -3626309, 30101948, 53855136, 1452306571, 4317335185, 47421825642, 269933123459, -90000000000, -60000000000, 117751175273, -6000000000, -27773773, 297031566, -82266779, 29388572, -9837315, 2448333},
 {784948240104, 1502186, -3562218, 29998432, 55364504, 1452460083, 4378523875, 47288971924, 271500231110, -90000000000, -60000000000, 117379299116, -6000000000, 14103352, 281347162, -77978232, 27949651, -9366307, 2336081},
 {783351873256, 1494254, -3495690, 29886712, 56915529, 1452388600, 4441396485, 47143280862, 273110919030, -90000000000, -60000000000, 116995128618, -6000000000, 56753013, 265399410, -73619513, 26487698, -8887985, 2222157},
 {781725488263, 1485922, -3426520, 29766051, 58511579, 1452071376, 4506094793, 46983611711, 274769157726, -90000000000, -60000000000, 116597661585, -6000000000, 100241335, 249166007, -69184696, 25000767, -8401727, 2106418},
 {780065845579, 1477147, -3354428, 29635436, 60157265, 1451479991, 4572812304, 46808411002, 276480352815, -90000000000, -60000000000, 116185501148, -6000000000, 144671723, 232609726, -64662037, 23483345, -7904530, 1987790},
 {778370277528, 1467897, -3279181, 29494028, 61856409, 1450590887, 4641709941, 46616387639, 278248988153, -90000000000, -60000000000, 115757534431, -6000000000, 190112235, 215708748, -60046647, 21934635, -7396745, 1866538},
 {776635807303, 1458130, -3200520, 29340896, 63613275, 1449377803, 4712967059, 46406102369, 280080064037, -90000000000, -60000000000, 115312517100, -6000000000, 236639843, 198438212, -55332792, 20353521, -6878592, 1742891},
 {774854362172, 1447741, -3117735, 29173483, 65439456, 1447769257, 4787069764, 46173660491, 281987118259, -90000000000, -60000000000, 114847038198, -6000000000, 284481103, 180721459, -50500048, 18733250, -6347884, 1616335},
 {773019417035, 1436645, -3030258, 28989735, 67344292, 1445707640, 4864410358, 45915916526, 283981087634, -90000000000, -60000000000, 114358339890, -6000000000, 333818879, 162496689, -45531971, 17068397, -5802873, 1486461},
 {771133322794, 1424868, -2938259, 28790272, 69325048, 1443210017, 4944874470, 45633821319, 286058492514, -90000000000, -60000000000, 113847930434, -6000000000, 384025306, 144478639, -41036251, 15807681, -5463231, 1412162},
 {769166468071, 1412031, -2839235, 28566060, 71422588, 1440023773, 5030178762, 45313526324, 288267898052, -90000000000, -60000000000, 113302127218, -6000000000, 437153950, 124902772, -35654247, 13972908, -4851673, 1264976},
 {767119923544, 1398148, -2733260, 28317366, 73635797, 1436155885, 5120278263, 44955414589, 290607847838, -90000000000, -60000000000, 112721765604, -6000000000, 492790823, 104233897, -29779254, 11855141, -4112139, 1084056},
 {764973160823, 1382940, -2618471, 28037479, 75995138, 1431418726, 5216448400, 44549326695, 293113416243, -90000000000, -60000000000, 112098882037, -6000000000, 550721686, 83260481, -24216482, 10073649, -3550591, 951425},
 {762688690276, 1365921, -2491653, 27714788, 78553198, 1425487368, 5320898911, 44077488103, 295846705215, -90000000000, -60000000000, 111416837922, -6000000000, 612825568, 60623542, -18003047, 7952329, -2839484, 779069},
 {759909534358, 1317689, -2159391, 26652733, 84398069, 1400299197, 5536077339, 42998739255, 299995487121, -90000000000, -60000000000, 110621768002, -6000000000, 679223752, 36644392, -11444180, 5716906, -2088160, 595856},
 {757198571328, 1295648, -1999088, 26210363, 87510034, 1390987998, 5664317981, 42330950761, 303424261711, -90000000000, -60000000000, 109755651071, -6000000000, 753610901, 9904511, -4177821, 3261284, -1262292, 392203},
 {764874929920, 1327297, -2191493, 27044457, 84876547, 1417869556, 5540240677, 43919310294, 297555201548, -90000000000, -40051797860, 107041056299, -6000000000, 828909907, -14374261, 2028949, 1185672, -550958, 211469},
 {786261790816, 1432301, -2866119, 29623257, 74382910, 1494217368, 5071549513, 48572425396, 279154833940, -90000000000, 5581365472, 102087984189, -6000000000, 896678016, -32793035, 6181550, -157752, -80411, 86366},
 {812602831825, 1562375, -3705252, 32797685, 61207045, 1587514508, 4484498263, 54287758721, 256359548922, -90000000000, 60836666248, 96215016642, -6000000000, 968350290, -51227546, 10015555, -1347659, 329035, -23911},
 {847006720771, 1732835, -4809188, 36930418, 43713800, 1708080476, 3706862007, 61716054082, 226459715560, -90000000000, 131868810420, 88807974265, -6000000000, 1049169278, -71369471, 13895592, -2410153, 629740, -94146},
};
thread_local int cell;
A coeff(int i,A h) {
 auto c=[](int j,int k){return number(coefficients[j][k],1000000000000LL);};
 return c(cell,i)+(c(cell+1,i)-c(cell,i))*((h-dec(1845+5*cell))*2000);
}
struct Profile {
 A h,M,C[19];
 Profile(A H): h(H),M(.5*(1+h)) {
  
  for(int i=0;i<19;i++)C[i]=coeff(i,H);
 }
 A B(A m)const{
  A p=C[0];
  for(int i=0;i<18;i++)p=p+C[i+1]/(m+dec(K[i]));
  return M+(m-.5)*p;}
 void diff(A m,A x,A &T,A &N)const {
  T=C[0];N=0;
  for(int i=0;i<18;i++){
   A t=m+dec(K[i]),q=C[i+1]*(dec(K[i])+.5)/(t-x)/(t+x);
   T=T+q; N=N+q/t;
  }
 }
};
struct Seed {
 double a,lambda,P,d,Q,D;
};
double generate(double B,double S,double T,double N,double m,double x,double c,double e,double V,Seed &seed) {
 double z=x*x;
 double A0=2*N/(c+sqrt(c*c+4*e*z*N/S));
 double D=A0/S,al=1-e*D*D*z*z,ga=c+2*e*D*z;
 double P=clamp((T-.5)/(S-m+z*A0),0.,.90/max(1e-10,x)),Lmax=1;
 for(int j=0;j<5;j++){
  Lmax=clamp((1-(2*P*(T-.5)-P*(S-m)*P)/A0)/(1-P*P*z),0.,1.);
  P=clamp((T-.5)/(S-m+z*A0*Lmax),0.,.90/max(1e-10,x));
 }
 double lam=sqrt(max(1e-10,V)/max(1e-7,m-S*S-z*A0*Lmax));
 auto eval=[&](double a){
  double d0=(1+a*a*m)*S-2*a*m+.5*a*a*(lam*(m-S*S)+V/lam);
  double d1=1+a*a*(m-lam*S);
  double q=2*a-a*a*lam*.5,d=clamp(q/(2*a*a),0.,Lmax);
  double beta=max(0.,q-2*a*a*d)/(1-P*P*z);
  d0+=beta*z*(P*(S-m)*P-2*P*(T-.5));
  double F=a*a*d*d+beta;
  double Q=(T-a*.5)/max(1e-12,d0+F*A0*z);
  double k=ga*(d1+beta*(2*P*x+P*P*z))-al*F;
  double mx=al/(ga+sqrt(max(0.,ga*ga+k*al)));
  Q=clamp(Q,0.,min(12000.,.998*mx/max(1.e-10,x)));
  seed={a,lam,P,d,Q,D};
  return -N-e*D*D*z*S+ga*(2*Q*(T-a*.5)-d0*Q*Q)/(1+Q*Q*F*z);
 };
 double l=.001,u=1.2;
 for(int j=0;j<28;j++){
  double a=(2*l+u)/3,b=(l+2*u)/3;
  if(eval(a)<eval(b))l=a;else u=b;
 }
 return eval((l+u)/2);
}
bool verify(A h,A m,A t,int part,bool upper,bool debug=false) {
 Profile f(h);
 A ss=sq(h*(2+h)),r=1-ss;

 if(part<0){
  for(I pole:{10}){
   A m0=dec(pole),l=number(-690775528,100000000)/(1+ss),p=1;
   for(int j=37;j>=1;j--)p=1+l*p/j;
   if(!((p-f.B(m0)).lo()>0))return false;
  }
  return true;
 }
 if(part==9){
    return (1-(1-dec(12700)*h*(2+h)/2)*(1-m)-f.B(m)).lo()>0;
 }
 if(part==8){
  A T,N; f.diff(m,0,T,N);
  A diff=(1+ss)*m*T-f.B(m);
  if(debug)fprintf(stderr,"T %g rad %g, e.a %g rad %g v %d\n",T.mid(),double(T.radius())/U,diff.mid(),double(diff.radius())/U,valid);
  return part==8?diff.lo()>0:diff.hi()<0;
 }
 A n=part<4?m:1-m;
 int j=part<4?part:7-part;
 A x=t*(j==0?n:j==1?(2*n+1./64)/3:j==2?(n+1./8)/3:A(5./32));
 A c=ss*.5,e=dec(640);
 A X=x*x;
 A B=f.B(m),T,N;
 f.diff(m,x,T,N);
 A S=B-X*N;
 if(part>=6 && x.lo()>0 && (m+x-dec(9980)).lo()>=0){
   A improvement = 1-(1-dec(12700)*h*(2+h)/2)*(1-m-x)-(S+x*T);
   if(improvement.lo()>0) {
     if((S+.5*improvement-B).lo()>0)return true;
     auto ratio = [](A a,A b){
       if(b.lo()<=0){valid=false;return A(0);}
       double p=a.mid()/b.mid();
       A g(proposed(p),proposed((a.b-p*b.b)/double(b.a)),proposed((a.c-p*b.c)/double(b.a)),proposed((a.d-p*b.d)/double(b.a)),0);
       g.e=divide_up(W(U)*(a-b*g).norm(),b.lo());
       return g;};
     S=S+.5*improvement;
     A hT=ratio(.5*improvement,x);
     T=T+hT;
     N=N-ratio(hT,x);
   }
 }

 if(debug)fprintf(stderr,"valid=%d B=%g S=%g T=%g N=%g Nrad=%g\n",valid,B.mid(),S.mid(),T.mid(),N.mid(),double(N.radius())/U);
 if(!valid)return false;
 if(!(S.lo()>0&&T.lo()>0))return false;
 if((f.M*(S+x*T)-B).lo()>0)return true;
 if((S-x*T).lo()>=0&&(ss*sq(S*T)-(B+S)*N*(B*B-X*T*T)).lo()>0)return true;
 if(N.lo()<=0)return false;
 A V=r*(r*(m*(1-m)-x*.5)+ss*(n-x*.5)*.5);
 Seed seed;
 double base=generate(B.mid(),S.mid(),T.mid(),max(.00001,N.mid()),m.mid(),x.mid(),c.mid(),e.mid(),V.mid(),seed);
 if(debug)fprintf(stderr,"a=%g lam=%g Q=%g base=%g S=%g T=%g N=%g\n",seed.a,seed.lambda,seed.Q,base,S.mid(),T.mid(),N.mid());
 A a=seed.a,lam=seed.lambda,P=seed.P,d=seed.d,Q=seed.Q,D=seed.D/64;
 if(!(lam.a>0&&Q.a>0&&P.a>=0&&a.a>=0&&d.a>=0&&D.a>=0))return false;
 A num=2*a-a*a*(lam*.5+2*d),den=1-X*P*P;
 if(!(den.lo()>0))return false;
 A beta=A(max(I(0),num.hi()),0,0,0,0)/den;
 A al=1-e*sq(64*X*D),ga=c+128*e*X*D;
 A d0=S+a*a*(m*S+.5*(lam*(m-S*S)+V/lam))-2*a*m;
 d0=d0+beta*X*(P*(S-m)*P-2*P*(T-.5));
 A d1=1+a*a*(m-lam*S)+beta*(2*P*x+X*P*P);
 A G=1+X*Q*Q*(a*a*d*d+beta);
 A cost=al*G-ga*(2*Q*x+X*Q*Q*d1);
 A gap=ga*(2*Q*(T-a*.5)-d0*Q*Q)-G*(N+4096*e*X*D*S*D);
 if(debug)fprintf(stderr,"h=%g m=%g x=%g base=%g cost=%g gap=%g rad=%g\n",h.mid(),m.mid(),x.mid(),base,cost.mid(),gap.mid(),double(gap.radius())/U);
 return cost.lo()>0&&gap.lo()>0;
}
// Closed boxes in units of 1/U. Endpoints overlap at a subdivision.
struct Box {
 I a,b,c,d,e,f;
 A H()const{return A((a+b)/2,(b-a+1)/2,0,0,0);}
 A M()const{return A((c+d)/2,0,(d-c+1)/2,0,0);}
 A T()const{return A((e+f)/2,0,0,(f-e+1)/2,0);}
};
long long run(Box box,int part,bool upper,int depth=0){
 valid=true;
 if(verify(box.H(),box.M(),box.T(),part,upper)&&valid)return 1;
 if(depth>85){
   valid=true;
   verify(box.H(),box.M(),box.T(),part,upper,true);
   fprintf(stderr,"FAILED part %d h %.13g m %.13g t %.13g\n",
           part,box.H().mid(),box.M().mid(),box.T().mid());exit(1);}
 double hscore=double(box.b-box.a)*11;
 double mscore=double(box.d-box.c)/max(.002,min(box.M().mid(),1-box.M().mid()));
 double tscore=double(box.f-box.e)*(.25+box.T().mid()*.5);
 Box l=box,u=box;
 if(hscore>=mscore&&hscore>=tscore)l.b=u.a=(box.a+box.b)/2;
 else if(mscore>=tscore)l.d=u.c=(box.c+box.d)/2;
 else l.f=u.e=(box.e+box.f)/2;
 return run(l,part,upper,depth+1)+run(u,part,upper,depth+1);
}

// Exhaustive base case. Each monotone truth table is obtained by gluing ordered sections.
#include <vector>
using Mask=uint32_t;
long long basecells=0;
void small(Mask f,I l,I u,int depth=0) {
 valid=true;
 A h((l+u)/2,(u-l+1)/2,0,0,0),r=root(1-sq(h*(2+h)));
 A p=(1-r)*.5,q=1-p;
 A v[32];
 for(int i=0;i<32;i++)v[i]=int((f>>i)&1u);
 for(int k=1;k<32;k*=2)for(int i=0;i<32;i++)if(!(k&i)){
  A x=v[i],y=v[i+k];
  v[i]=x+p*(y-x);v[i+k]=y+p*(x-y);
 }
 A total=0;
 for(A y:v)total=total+root(y);
 Profile F(h);
 A residual=total/32-F.B(__builtin_popcount(f)/32.);
 if(valid&&residual.lo()>0){basecells++;return;}
 if(depth>=20){fprintf(stderr,"failed small %u,%g, %g\\n",f,h.mid(),residual.mid());exit(1);}
 small(f,l,(l+u)/2,depth+1);
 small(f,(l+u)/2,u,depth+1);
}
void base(){
 vector<Mask> fs={0,1};
 for(int k=1;k<32;k*=2){
  vector<Mask> g;
  for(Mask a:fs)for(Mask b:fs)if(!(a&~b))g.push_back(a|(b<<k));
  fs.swap(g);
 }
 int tested=0;
 for(Mask f:fs){
  if(!f||f==~Mask(0))continue;
  bool dictator=false;
  for(int k=1;k<32;k*=2){
   Mask d=0;
   for(int j=0;j<32;j++)if(j&k)d|=Mask(1)<<j;
   if(f==d)dictator=true;
  }
  if(dictator)continue;
  tested++;
  for(cell=0;cell<sizes-1;cell++)
   small(f,dec(1845+5*cell).lo(),dec(1850+5*cell).hi());
 }
 printf("Tested %d five-bit functions on %lld intervals.\n",tested,basecells);
}

int main(){
 base();
 const I bounds[]={dec(10).lo(),U/64,7*U/64,22*U/64,U/2,42*U/64,57*U/64,63*U/64,dec(9980).hi()};
 for(int part:{-1,8,9,0,1,2,3,4,5,6,7}){
  I ml=part<0?0:part<8?bounds[part]:part==8?0:dec(9980).lo();
  I mh=part<0?0:part<8?bounds[part+1]:part==8?dec(10).hi():U;
  long long count=0;
  #pragma omp parallel for reduction(+:count) schedule(dynamic)
  for(int j=0;j<sizes-1;j++){
   cell=j;
   bool split=part>=0&&part<8;
   I hl=dec(1845+5*j).lo(),hr=dec(1850+5*j).hi();
   count+=run({hl,hr,ml,mh,0,split?U:0},part,false);
  }
  printf("Part %d passed on %lld leaves\n",part,count);fflush(stdout);
 }
}
