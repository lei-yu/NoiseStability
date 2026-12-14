// Cubic induction for the one-sided half-order problem.
// g++ -std=c++17 -O3 -fopenmp -march=native cubic.cpp -o cubic && ./cubic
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
constexpr I U=I(1)<<40, limit=I(1)<<60;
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
constexpr int start=150, sizes=36;
constexpr I K[16]={20, 60, 200, 600, 1500, 3500, 10000, 40000, -30000, -18000, -13000, -11100, -10400, -10150, -10050, -10010};
constexpr I coefficients[sizes][17]={
 {4263328624585, 693144843, -1369617031, 8097817455, -18349342649, 159397341603, 54208708446, 618144559329, 40000000000000, 18740940923099, -4308173983357, 1155520346858, -317339225051, 102907894564, -26057591451, 2258195393, 199053585},
 {4914653913781, 693144843, -1333736197, 7915451852, -16667721966, 149428565160, 109804957500, 361064334908, 40000000000000, 21563720979570, -5340558255383, 1369612744018, -359136357895, 108394029057, -26057591451, 2207826095, 199053585},
 {5353883365138, 693144843, -1299917003, 7747920453, -15103484075, 140530149239, 157483190013, 165176087236, 40000000000000, 23307417732816, -5903857227851, 1469410772364, -375897591611, 110292457287, -26057591451, 2215427429, 199053585},
 {5772590672272, 693144843, -1263825380, 7566757518, -13464749219, 131354375031, 205577897667, -27686981398, 40000000000000, 24933598487952, -6412937870007, 1555401093950, -389551302347, 111722967623, -26057591451, 2235080659, 199053585},
 {6182104333474, 693144843, -1228525791, 7391181158, -11854728925, 122307949421, 253242627335, -218224239804, 40000000000000, 26508235917471, -6897638220354, 1634814945539, -401657060158, 112922039820, -26057591451, 2259065858, 199053585},
 {6604893949833, 693144843, -1177515706, 7142839766, -9973799667, 112265877945, 304106766079, -419359783656, 40000000000000, 28114264753912, -7385674886549, 1712533998334, -413004604193, 113968149920, -26057591451, 2289442537, 199053585},
 {7028901335117, 693144843, -1125010409, 6886320419, -8045963176, 101984854376, 355920288120, -623616094649, 40000000000000, 29709514931900, -7863909486857, 1786628293053, -423429054530, 114890443902, -26057591451, 2320737346, 199053585},
 {7377739701443, 693144843, -1072657634, 6633703501, -6160123389, 92105334473, 404910438501, -806709629052, 40000000000000, 30909277784123, -8163465071755, 1815010361595, -423911311212, 114632282731, -26057591451, 2336314573, 199053585},
 {7723164993620, 693144843, -1021083362, 6383540538, -4266042641, 82127831507, 454370806012, -990923261135, 40000000000000, 32077454156514, -8444786642326, 1837837998216, -423090062504, 114214558630, -26057591451, 2350021931, 199053585},
 {8050927741192, 693144843, -971092020, 6144307698, -2442885612, 72608591217, 501676173621, -1165499405543, 40000000000000, 33185751965041, -8709133997557, 1858591915528, -422042883293, 113773723259, -26057591451, 2364326046, 199053585},
 {7745416456319, 693144843, -973936196, 6246567139, -2775785312, 75876778840, 489699807218, -1055468762566, 40000000000000, 31670626667639, -8005008814797, 1683991506577, -384416076323, 108841073597, -26057591451, 2398900193, 199053585},
 {8077410031321, 693144843, -946245095, 6144385650, -1691097633, 69647373024, 527021742099, -1206138113927, 40000000000000, 32947457624257, -8388426188727, 1745553140045, -393667618120, 109732281873, -26057591451, 2426141927, 199053585},
 {8496101570709, 693144843, -913146294, 6007402125, -377279326, 61987201809, 571532916536, -1394287277662, 40000000000000, 34575256255099, -8892830256329, 1827134747073, -405647520829, 110888110365, -26057591451, 2451267651, 199053585},
 {8730311787063, 693144843, -893951126, 5961627117, 347783364, 57932678690, 599046851747, -1500608184163, 40000000000000, 35417123141522, -9092528716968, 1839505446932, -401422056717, 108895891531, -26057591451, 2732574712, 199053585},
 {8455592413088, 693144843, -955949717, 6429708004, -1996776025, 70428131444, 558452821372, -1325501325546, 40000000000000, 34437305343219, -8717669145064, 1760015130085, -381005242839, 103466694346, -26057591451, 3390826634, 199053585},
 {8791916871503, 693144843, -950899803, 6467468188, -1628565715, 66993164855, 589488893690, -1469356389343, 40000000000000, 35699647400969, -9063382852212, 1798404777523, -382371913614, 103076676497, -26057591451, 3447609060, 199053585},
 {9361804971168, 693144843, -881620823, 6107713417, 970938421, 52898291149, 658643247721, -1752495450576, 40000000000000, 37785003299626, -9667556591766, 1877332077953, -389915467371, 103612069939, -26057591451, 3440473753, 199053585},
 {9272327264829, 693144843, -979664301, 6778728977, -2183030087, 66475248214, 627215965463, -1657402865390, 40000000000000, 37506369887759, -9522345335514, 1838665117833, -379765284920, 101550158575, -26057591451, 3606749765, 199053585},
 {9124100378058, 693144843, -971382875, 6820215444, -2212525158, 68677165848, 619486365674, -1582610950704, 40000000000000, 36897741072903, -9250247849386, 1779040517680, -368120944054, 100119367960, -26057591451, 3606749765, 199053585},
 {8982359939857, 693144843, -955271904, 6811970721, -1934101235, 69218939290, 617968426569, -1525846566811, 40000000000000, 36244690507457, -8940796107933, 1706292291299, -351721903195, 96733832125, -25557028149, 3606749765, 199053585},
 {9071816762908, 693144843, -905411091, 6585333480, -264637553, 61644357959, 651559647581, -1611775100416, 40000000000000, 36337798988838, -8837751321235, 1657723337787, -336628284425, 92667841091, -24788256011, 3606749765, 199053585},
 {9532180885399, 693144843, -832187391, 6206733978, 2397131591, 47861474600, 716120260643, -1858158197181, 40000000000000, 37936990198103, -9260058293679, 1701418833902, -337404576901, 91737977307, -24542141137, 3606749765, 199053585},
 {9757920602521, 693144843, -798642855, 6068981209, 3714583124, 40898350524, 753375931427, -1987666892730, 40000000000000, 38636563151064, -9381987344937, 1694915278569, -329859069000, 89193830477, -24028907159, 3606749765, 199053585},
 {9855137736773, 693144843, -791305354, 6070856647, 4378405876, 37050145327, 777787707997, -2058176493887, 40000000000000, 38822960091225, -9326613180628, 1657458732466, -316984406002, 85593519793, -23339544552, 3606749765, 199053585},
 {9864456367627, 693144843, -789684483, 6107677719, 4836022408, 34467425411, 795785081149, -2093780120316, 40000000000000, 38629085364396, -9126905015197, 1588295953865, -295043274205, 78569956534, -21792652057, 3606749765, 199053585},
 {9735387297482, 693144843, -810191667, 6287721011, 4392510933, 37107240818, 791489780643, -2040672610690, 40000000000000, 38008094969073, -8819038096240, 1511885375151, -276296011611, 74023120977, -20979932677, 3606749765, 199053585},
 {9625077269252, 693144843, -832158486, 6476785423, 3903418066, 39941774884, 786951873149, -1991054566580, 40000000000000, 37483144984000, -8549786290930, 1443103888222, -258920244848, 69743942917, -20210715923, 3606749765, 199053585},
 {9822958421782, 693144843, -779153887, 6224318447, 5828511006, 30643275727, 829597142782, -2124997193715, 40000000000000, 38013769427932, -8599871289489, 1422298340529, -249327800451, 67147970133, -19757993242, 3606749765, 199053585},
 {9600309780307, 693144843, -771792350, 6279111891, 5718024242, 33640233958, 817223184708, -2023210673556, 40000000000000, 37077979652242, -8204474786548, 1337241787698, -231752207810, 63993690837, -19385346875, 3606749765, 199053585},
 {9201090025787, 693144843, -794437464, 6520530605, 4541623743, 42062484275, 783361486836, -1831606406042, 40000000000000, 35455610545360, -7567842103516, 1204127579701, -202584277260, 57067704823, -17899069128, 3606749765, 80021524},
 {8096073722262, 693144843, -1119837338, 8605665012, -6579429483, 95045489690, 603645234233, -1163766626048, 40000000000000, 31476584758330, -6204613913228, 945407382913, -143737336409, 39036680409, -12254882330, 2986197721, -199053585},
 {5470745533583, 693144843, -2202366050, 14839087659, -37622033077, 234784730736, 129984567956, 512047151029, 40000000000000, 22526665930953, -3387260533421, 475514774307, -51916159846, 13743086194, -4090323847, 1285718720, -167807018},
 {5667898849282, 693144843, -2177920832, 14778763198, -36820374088, 231011796224, 154409177588, 425429392621, 40000000000000, 23296051857696, -3603066516311, 509434184886, -57767999198, 15164668266, -4522799771, 1381441730, -174196823},
 {5688916107386, 693144843, -2184501894, 14910684847, -37161245433, 233557357786, 152612084541, 443541104448, 40000000000000, 23464688068926, -3637710506590, 515938855981, -59004253635, 15474614294, -4618256807, 1402263625, -175546547},
 {5925724731114, 693144843, -2114703945, 14589512124, -35047585799, 224323328105, 193419416505, 312282450787, 40000000000000, 24298501776414, -3851874832773, 544907821132, -63290210269, 16414132488, -4890000411, 1460828770, -179394727},
 {6238633486679, 693144843, -2025240589, 14149245641, -32248315320, 211514341036, 248197059099, 129379403992, 40000000000000, 25366569045928, -4128832998790, 581623551391, -68614363364, 17566166280, -5220830597, 1531976883, -184072320},
};
thread_local int cell;
A coeff(int i,A h) {
 auto c=[](int j,int k){return number(coefficients[j][k],10000000000000LL);};
 return c(cell,i)+(c(cell+1,i)-c(cell,i))*((h-dec(10*start+10*cell))*1000);
}
struct Profile {
 A h,M,C[17];
 Profile(A H): h(H),M(.5*(1+h)) {
  
  for(int i=0;i<17;i++)C[i]=coeff(i,H);
 }
 A B(A m)const{
  A p=C[0];
  for(int i=0;i<16;i++)p=p+C[i+1]/(m+dec(K[i]));
  return M+(m-.5)*p;}
 void diff(A m,A x,A &T,A &N)const {
  T=C[0];N=0;
  for(int i=0;i<16;i++){
   A t=m+dec(K[i]),q=C[i+1]*(dec(K[i])+.5)/(t-x)/(t+x);
   T=T+q; N=N+q/t;
  }
 }
};

// Numerical proposals only. No candidate is accepted without the integer test.
#include <vector>
using V6=array<double,6>;
struct Row{
 V6 a;
 double b;
};
struct LP{
 static constexpr int n=6;
 static double dot(const V6& a,const V6& b){
  double s=0;for(int j=0;j<n;j++)s+=a[j]*b[j];return s;
 }
 vector<Row> rows; V6 opt,lam; V6 inv[n];
 void init(V6 bound) {
  rows.clear();
  for(int i=0;i<n;i++){
   inv[i]={};inv[i][i]=1;opt[i]=bound[i];lam[i]=i==5?1:0;
   rows.push_back({inv[i],bound[i]});
   V6 neg={};neg[i]=-1;
   rows.push_back({neg,i==4?0:bound[i]});
  }
 }
 bool run(){
  for(int k=0;k<140;k++){
   int idx=-1;double bad=2e-9;
   for(int j=0;j<int(rows.size());j++){
    const Row&r=rows[j];double e=dot(r.a,opt)-r.b;
    if(e>bad){bad=e;idx=j;}
   }
   if(idx<0)return true;
   V6 d;
   double rat=1.e18;int u=-1;
   for(int j=0;j<n;j++){
    d[j]=dot(inv[j],rows[idx].a);
    if(d[j]>1.e-11&&lam[j]<rat*d[j])u=j,rat=lam[j]/d[j];
   }
   if(u<0)return false;
   for(int i=0;i<n;i++){inv[u][i]/=d[u];opt[i]-=bad*inv[u][i];}
   for(int j=0;j<n;j++)if(j!=u){
    for(int i=0;i<n;i++)inv[j][i]-=d[j]*inv[u][i];
    lam[j]=max(0.,lam[j]-d[j]*rat);
   }
   lam[u]=rat;
  }
  return false;
 }
};
struct Problem{
 bool aux=false;
 double m,x,c,a,d,S,T,N,J,bb,dd,ap; LP lp;
 Problem(double m,double x,double c,double a,double d,double S,double T,double N,double J,double bb,double dd):m(m),x(x),c(c),a(a),d(d),S(S),T(T),N(N),J(J),bb(bb),dd(dd),ap(max(0.,a)){}
 Row row(double b, double r)const{
  double t=r*x,v=t*t,y=b/(1+t),u=y*y,y3=y*u,m0=u*(1+v),C=y3*(1+3*v),z=y*r,D=y3*r*(3+v);
  double cost=c*y*r*r*(1+3*u*(a-ap*v))/(1-bb*v+dd*v*v);
  return Row{{2*(z-a*D-T-d*C),1-2*y*z,S-y+a*C+x*x*d*D,m-m0,J-m0*m0,1.},cost+d*D-N};
 }
 double fun(double b,double r)const{
  Row R=row(b,r);
  return R.b-LP::dot(R.a,lp.opt);
 }
 void start(){
  double t=aux?max(.075,min(m,1-m)):min(m,1-m),Q=(aux?1:2)/t,K=1/(t*t);
  lp.init({Q,Q,K,K,K,3/t});
  lp.rows.push_back({{2*x,0,x*x,0,0,.0001},.97});
  lp.rows.push_back({{-2*x,0,x*x,0,0,.0001},.97});
  if(aux){
  lp.rows.push_back({{-1,0,0,0,0,0},-.001});
  for(double k:{0.,d})for(double e:{0.,.13}) {
    double r=1-2*c;double dp=2*(m+e)*(1-r*r)+r*r-r*c;
    lp.rows.push_back({{4*N,0,T-2*N*e+k,1,dp,.001},-.012});
  }
  }
  for(int j=0;j<=10;j++){
   double b=.5-.5*cos(.3141592653589*j);
   for(int k=0;k<=8;k++){
    double r=k/((8-k)*t*1.5+(k+1e-9)*x);
    lp.rows.push_back(row(b,r));
   }
  }
 }
 double refine(){
  auto [Q,W,K,L,M,g]=lp.opt;
  double R=d*(1-x*x*K)+2*Q*a, Z=2*Q*d-K*a, U0=2*Q*T-W-K*S-L*m-M*J-N;
  double sc=min(1./x,10./(aux?max(.075,min(m,1.-m)):min(m,1.-m)));
  auto energy=[&](double b,double r){
   double t=x*r,y=b/(1+t),v=t*t,z=y*(1+v);
   double lin=K-2*Q*r+c*r*r/(1-bb*v+dd*v*v);
   double cub=Z*(1+3*v)+R*r*(3+v)+3*c*r*r*(a-ap*v)/(1-bb*v+dd*v*v);
   return U0+y*(lin+L*z+2*W*r*y+cub*y*y+M*y*z*z);
  };
  constexpr int nu=12,nw=13;
  double h0[nu+1],f[nu+1],r0[nu+1];
  double v0=1.e70;
  for(int j=0;j<=nu;j++){
   double b=.5-.5*cos(3.14159265359*j/nu);h0[j]=b;
   double r=0,u=energy(b,r);
   for(int k=1;k<=nw;k++){
    double p=sc*(k*k)/(nw*nw),a0=energy(b,p);
    if(a0<u)r=p,u=a0;
   }
   f[j]=u;r0[j]=r;
  }
  for(int j=0;j<=nu;j++)if((j==0||f[j]<=f[j-1])&&(j==nu||f[j]<=f[j+1])){
   double b=h0[j],r=r0[j],cur=f[j];
   double h=.2,w=sc*.14;
   for(int j=0;j<17;j++){
    double l=energy(b,r-w),u=energy(b,r+w);
    double rr=clamp(r+w*((l+u>2*cur)?clamp(.5*(l-u)/(l+u-2*cur),-1.,1.):(l<u?-1.:1.)),0.,sc);
    if(double v=energy(b,rr);v<cur)cur=v,r=rr;
    l=energy(b-h,r);u=energy(b+h,r);
    double bb0=clamp(b+h*((l+u>2*cur)?clamp(.5*(l-u)/(l+u-2*cur),-1.,1.):(l<u?-1.:1.)),0.,1.);
    if(double v=energy(bb0,r);v<cur)cur=v,b=bb0;
    h*=.7;w*=.7;
   }
   if(cur<g*.98)lp.rows.push_back(row(b,r));
   v0=min(v0,cur);
  }
  return v0;
 }
 double extra(){
  auto [Q,W,K,L,M,g]=lp.opt;
  double R=d*(1-x*x*K)+2*Q*a,Z=2*Q*d-K*a,U0=2*Q*T-W-K*S-L*m-M*J-N;
  double sc=min(1./x,10./(aux?max(.075,min(m,1.-m)):min(m,1.-m))),lo=1.e90;
  auto eval=[&](double r,bool add=false){
   double t=x*r,v=t*t,den=1+t,d0=c*r*r/(1-bb*v+dd*v*v);
   double c1=K-2*Q*r+d0;
   double c2=L*(1+v)+2*W*r;
   double c3=Z*(1+3*v)+R*r*(3+v)+3*d0*(a-ap*v);
   double c4=M*(1+v)*(1+v),yy=1/den;
   auto e=[&](double y){return y*(c1+y*(c2+y*(c3+y*c4)));};
   auto der=[&](double y){return c1+y*(2*c2+y*(3*c3+y*4*c4));};
   double best=e(yy),p=yy;
   if(best>0)best=0,p=0;
   auto range=[&](double l,double h){
    if(l<h&&der(l)<0&&der(h)>0){
     for(int it=0;it<18;it++){double b=(l+h)*.5;if(der(b)<0)l=b;else h=b;}
     double z=(l+h)*.5;
     if(double v=e(z);v<best)best=v,p=z;
    }
   };
   double a0=12*c4,b0=3*c3,f0=2*c2,D=b0*b0-a0*f0;
   if(a0>1e-12&&D>0){
    double l=(-b0-sqrt(D))/a0,u=(-b0+sqrt(D))/a0;
    range(0,min(l,yy));range(max(u,0.),yy);
   }else if(a0<=1e-12&&abs(b0)>1e-12){
    double u=-.5*f0/b0;
    if(b0>0)range(max(u,0.),yy);else range(0,min(u,yy));
   }else range(0,yy);
   if(add&&U0+best<.98*g)lp.rows.push_back(row(p*den,r));
   lo=min(lo,U0+best);
   return U0+best;
  };
  constexpr int nn=40;
  double rr[nn+1],u[nn+1];
  for(int j=0;j<=nn;j++){
   rr[j]=sc*(j*j)/(nn*nn);u[j]=eval(rr[j]);
  }
  eval(0,true);eval(sc,true);
  for(int j=1;j<nn;j++)if(u[j]<=u[j-1]&&u[j]<u[j+1]&&u[j]<U0){
   double l=rr[j-1],h=rr[j+1];
   for(int it=0;it<18;it++){
    double p0=(2*l+h)/3,p1=(l+2*h)/3;
    if(eval(p0)<eval(p1))h=p1;else l=p0;
   }
   eval((l+h)*.5,true);
  }
  // always check the branches at b=1 and near vanishing x
  double last=1.e90,prev=1.e90;
  auto test=[&](double r){return fun(1,r)+g;};
  for(int j=0;j<=nn;j++){
   double cur=test(rr[j]);
   if(j>=2&&prev<last&&prev<=cur){
    double l=rr[j-2],h=rr[j];
    for(int it=0;it<21;it++){
     double p0=(2*l+h)/3,p1=(l+2*h)/3;
     if(test(p0)<test(p1))h=p1;else l=p0;
    }
    double z=(l+h)/2;
    if(test(z)<.98*g)lp.rows.push_back(row(1.,z));
    lo=min(lo,test(z));
   }
   last=prev;prev=cur;
  }
  return lo;
 }
 bool solve(int deep,int tries=30){
  start();
  for(int i=0;i<tries;i++){
   if(!lp.run())return false;
   double f=deep?min(extra(),refine()):refine();
   if(f>=.75*lp.opt[5])return true;
  }
  return true;
 }
};

// The verified degree-(4,8) polynomial.
template<class D>
array<array<D,9>,5> poly(D x,D bb,D dd,D c,D a,D ap,D Q,D W,D R,D K,D L,D M,D Z,D U0){
 // P=(1+2v)^4 ((1+v)^4-bb v²(1+v)^2+dd v^4) times normalized residual
 array<array<D,9>,5>P{};
 D D0[5]={1,4,6-bb,4-2*bb,1-bb+dd};
 auto add=[&](D k,int j,int r,initializer_list<int> vals){
  int i=0;
  for(int coeff:vals){
    D z=k*coeff;
    if(r==2)P[j][i+r]=P[j][i+r]+z;
    else for(int a1=0;a1<5;a1++){
     D y=z*D0[a1];
     if(i+a1+r>=1&&r==0)y=y*x;
     if(i+a1+r>=2)y=y*x;
     P[j][i+a1+r]=P[j][i+a1+r]+y;
    }
    i++;
  }
 };
 add(U0,0,0,{1,8,24,32,16});
 add(K,1,0,{1,7,18,20,8}); // (1+v)(1+2v)^3
 add(L,2,0,{1,6,14,16,8}); // (1+2v+2v²)(1+2v)^2
 add(Z,3,0,{1,5,12,16,8}); // (1+3v+6v²+4v³)(1+2v)
 add(M,4,0,{1,4,8,8,4});
 add(-2*Q,1,1,{1,6,12,8});
 add(2*W,2,1,{1,5,8,4});
 add(R,3,1,{3,12,16,8});
 add(c,1,2,{1,9,33,63,66,36,8});
 add(3*c*a,3,2,{1,7,20,30,25,11,2});
 add(-3*c*ap,3,2,{0,0,1,5,9,7,2});
 return P;
}
using Poly=array<A,9>;
using B4=array<Poly,5>;
using U8=array<I,9>;
constexpr int ch8[]={1,8,28,56,70,56,28,8,1};
inline I half(W p){return I(p>=0?p/2:(p-1)/2);}
inline A avg(A x,A y){return A((x.a+y.a)/2,(x.b+y.b)/2,(x.c+y.c)/2,(x.d+y.d)/2,(x.e+y.e)/2+3);}
bool uv(U8 v,int depth=0){
 if(v[0]<=0||v[8]<=0)return false;
 bool fine=true;for(int j=1;j<8;j++)fine&=v[j]>0;
 if(fine)return true;
 if(depth>=23)return false;
 U8 r; r[8]=v[8];
 for(int i=1;i<=8;i++){
  for(int j=8;j>=i;j--)v[j]=half(W(v[j])+v[j-1]);
  r[8-i]=v[8];
 }
 return uv(v,depth+1)&&uv(r,depth+1);
}
thread_local bool relaxed=false;
bool one(const Poly &p,const A&x){
 if(p[0].lo()<=0||p[8].lo()<=0)return false;
 bool high=true;for(int j=2;j<=8;j++)high&=p[j].lo()>=0;
 if(high){
  if(p[1].lo()>=0||W(4)*p[0].lo()*p[2].lo()>W(p[1].lo())*p[1].lo())return true;
  if(relaxed||(p[0].norm()<200*U&&p[1].norm()<200*U&&p[2].norm()<200*U)){
    A t=p[0]*p[2]*4-p[1]*p[1];
    if(t.lo()>0)return true;
  }
  // tangent bound at a nominal minimizer
  double y0=max(0.,-p[1].mid()/(2*max(.00001,p[2].mid())));
  for(int j=0;j<3;j++){
   double q=0,w=0;
   for(int k=8;k>=2;k--)q=q*y0*x.mid()+k*p[k].mid(),w=w*y0*x.mid()+k*(k-1)*p[k].mid();
   y0-=(y0*q+p[1].mid())/w;
  }
  if(y0>0&&y0<1000.&&y0*x.mid()<.3){
   A C=0,B=0,z=x*y0;
   for(int k=8;k>=3;k--)C=C*z+(k-1)*p[k],B=B*z+(k-2)*p[k];
   C=C*z+p[2];B=p[1]-B*z*y0;
   if(C.lo()>0&&(relaxed||(C.norm()<100*U&&p[0].norm()<500*U&&B.norm()<500*U))&&(4*p[0]*C-B*B).lo()>0)return true;
  }
 }
 Poly a=p;
 if(x.lo()<=0)return false;
 A xx=x;
 a[0]=p[0]*xx*xx;a[1]=p[1]*xx;
 U8 u;
 for(int j=0;j<=8;j++)u[j]=a[j].lo()/ch8[j]-1;

 if(uv(u))return true;
 for(int j=0;j<8;j++){
  for(int k=0;k<=8;k++){
   const A &y=a[k];
   I v=y.a-y.e+(j&1?y.b:-y.b)+(j&2?y.c:-y.c)+(j&4?y.d:-y.d);
   u[k]=v/ch8[k]-1;
  }

  if(!uv(u))return false;
 }
 return true;
}
bool many(B4& b,const A&x,int depth=0){
 if(depth==0&&(b[0][0].lo()<=0||!one(b[4],x)))return false;
 bool ok=true;for(int j=1;j<4&&ok;j++)ok=one(b[j],x);
 if(ok)return true;
 if(depth>=16)return false;
 B4 r;r[4]=b[4];
 for(int i=1;i<=4;i++){
  for(int j=4;j>=i;j--)for(int k=0;k<=8;k++)b[j][k]=avg(b[j][k],b[j-1][k]);
  r[4-i]=b[4];
 }
 if(!one(b[4],x))return false;
 return many(b,x,depth+1)&&many(r,x,depth+1);
}
B4 bezier(B4 p){
 B4 b;
 // All coefficients scaled by 12.
 constexpr int mat[5][5]={{12},{12,3},{12,6,2},{12,9,6,3},{12,12,12,12,12}};
 for(int j=0;j<=4;j++)for(int k=0;k<=8;k++){
  b[j][k]=0.;
  for(int i=0;i<=j;i++){
   A v=p[i][k];int t=mat[j][i];
   b[j][k]=b[j][k]+A(checked(W(t)*v.a),checked(W(t)*v.b),checked(W(t)*v.c),checked(W(t)*v.d),checked(W(t)*v.e));
  }
 }
 return b;
}
thread_local int curdepth;
bool verify(A h,A m,A t,int part,bool upper,bool debug=false){
 Profile f(h);A s=h*(2+h),ss=s*s,r=1-ss,c=ss*.5;
 A d=dec(6300)*s,a=d*(m-.5);
 if(part<0){
   // at m=l use B(l) <= l^beta - a*l^(2-beta)
   A l=dec(130),al=d*(l-.5);
   A logl=number(-434280593,100000000),z=logl/(1+ss),p=1;
   for(int j=33;j>=1;j--)p=1+p*z/j;
   return (p-al*l*l/p-f.B(l)).lo()>0;
 }
 if(part==8){
   A T,N; f.diff(m,0,T,N);
   A l=dec(130),al=d*(l-.5);
   A logl=number(-434280593,100000000),z=logl/(1+ss),p=1;
   for(int j=33;j>=1;j--)p=1+p*z/j;
   A diff=(1+ss)*m*T-f.B(m)+2*ss*al*m*l/p;
   // Compare B(m) with p*(m/l)^beta - a(l)*l*l/p*(m/l)^(2-beta).
   return diff.lo()>0;
 }

 A n=part<4?m:1-m;
 int j=part<4?part:7-part;
 A x=t*(j==0?n:j==1?(2*n+1./64)/3:j==2?(n+1./8)/3:A(5./32));
 A X=x*x,T,N;f.diff(m,x,T,N);A S=f.B(m)-X*N;
 A V=r*(r*(m*(1-m)-x*.5)+ss*(n-x*.5)*.5),J=V+m*m;
 A bb=1-dec(26000)*c,dd=.5*h*sq(2+h)-dec(26000)*c;
 A ap=part<4?A(0.):a;
 Problem pr(m.mid(),x.mid(),c.mid(),a.mid(),d.mid(),S.mid(),T.mid(),N.mid(),J.mid(),bb.mid(),dd.mid());
 if(!valid)return false;
 if(!pr.solve(part==0||(part==1&&curdepth>=23),relaxed?20:30)){if(debug)fprintf(stderr,"LP failed\n");return false;}
 auto [Q0,W0,K0,L0,M0,g]=pr.lp.opt;
 A Q=Q0,W1=W0,K1=K0,L=L0,M=max(0.,M0);
 if(debug)fprintf(stderr,"S %g T %g N %g J %g solution %.6f %.6f %.6f %.6f %.6f %g\n",S.mid(),T.mid(),N.mid(),J.mid(),Q0,W0,K0,L0,M0,g);
 if((1-X*K1-2*x*Q).lo()<=0||(1-X*K1+2*x*Q).lo()<=0)return false;
 A R=d*(1-X*K1)+2*a*Q,Z=2*Q*d-K1*a,U0=2*Q*T-W1-K1*S-N-L*m-M*J;
 auto b=bezier(poly(x,bb,dd,c,a,ap,Q,W1,R,K1,L,M,Z,U0));
 if(!valid){if(debug)fprintf(stderr,"invalid after polynomial\n");return false;}
 return many(b,x);
}
bool auxiliary(A h,A m,A t,int part,bool upper,bool debug=false){
 A s=h*(2+h),ss=s*s,r=1-ss,c=ss*.5;
 A d=dec(6300)*s,a=d*(m-.5);
 A n=1-m;
 A u= start+cell<165?dec(8230):start+cell<170?dec(8218):start+cell<175?dec(8208):start+cell<181?dec(8201):dec(8200)-.875*(h-dec(1810));
 A w=dec(7950);
 A Y=m*(1-a)+s*n*(u-w*n);
 if(part==10 || part==11){Profile f(h);return part==10?(f.B(m)-Y).lo()>0:(Y-f.B(m)).lo()>0;}
 A x=t*n,X=x*x,T=1-d*(2*m-.5)+s*(2*w*n-u),N=d+w*s;A S=Y-X*N;
 A V=r*(r*(m*(1-m)-x*.5)+ss*(n-x*.5)*.5),J=V+m*m;
 A bb=1-dec(26000)*c,dd=.5*h*sq(2+h)-dec(26000)*c;
 A ap=part<4?A(0.):a;
 Problem pr(m.mid(),x.mid(),c.mid(),a.mid(),d.mid(),S.mid(),T.mid(),N.mid(),J.mid(),bb.mid(),dd.mid());
 if(!valid)return false;
 pr.aux=true;
 if(!pr.solve(curdepth>=23)){if(debug)fprintf(stderr,"LP failed\n");return false;}
 auto [Q0,W0,K0,L0,M0,g]=pr.lp.opt;
 A Q=Q0,W1=W0,K1=K0,L=L0,M=max(0.,M0);
 if(debug)fprintf(stderr,"S %g T %g N %g J %g solution %.6f %.6f %.6f %.6f %.6f %g\n",S.mid(),T.mid(),N.mid(),J.mid(),Q0,W0,K0,L0,M0,g);
 if((1-X*K1-2*x*Q).lo()<=0||(1-X*K1+2*x*Q).lo()<=0)return false;
 if(Q.lo()<0)return false;
 for(A me:{dec(8700),A(1.)}){
   A Tp=T-2*N*(me-m),jp=2*me*(1-sq(r))+sq(r)-r*c;
   A zz=-4*Q*N-K1*Tp-L-M*jp;
   if(zz.lo()<0||(zz-K1*d).lo()<0)return false;
 }
 A R=d*(1-X*K1)+2*a*Q,Z=2*Q*d-K1*a,U0=2*Q*T-W1-K1*S-N-L*m-M*J;
 auto b=bezier(poly(x,bb,dd,c,a,ap,Q,W1,R,K1,L,M,Z,U0));
 if(!valid){if(debug)fprintf(stderr,"invalid after polynomial\n");return false;}
 return many(b,x);
}
// Closed boxes in units of 1/U. Endpoints overlap at a subdivision.
struct Box {
 I a,b,c,d,e,f;
 A H()const{return A((a+b)/2,(b-a+1)/2,0,0,0);}
 A M()const{return A((c+d)/2,0,(d-c+1)/2,0,0);}
 A T()const{return A((e+f)/2,0,0,(f-e+1)/2,0);}
};
long long run(Box box,int part,bool upper,int depth=0){
 valid=true;curdepth=depth;relaxed=part>=2&&part<=5;
 auto test=upper?auxiliary:verify;
 if(test(box.H(),box.M(),box.T(),part,upper,false)&&valid)return 1;
 if(depth>65){
   valid=true;
   test(box.H(),box.M(),box.T(),part,upper,true);
   fprintf(stderr,"FAILED part %d h %.13g m %.13g t %.13g\n",
           part,box.H().mid(),box.M().mid(),box.T().mid());exit(1);}
 double hscore=double(box.b-box.a)*(upper?7:(relaxed?4:1.8));
 double mscore=double(box.d-box.c)/max(upper?.075:.002,min(box.M().mid(),1-box.M().mid()));
 double tscore=double(box.f-box.e)*(relaxed?.75+.45/(.07+box.T().mid()):.4+.23/(.07+box.T().mid()));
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
 A total=0;A a=dec(6300)*h*(2+h)*(__builtin_popcount(f)/32.-.5);
 for(A y:v)total=total+root(y)*(1-a*y);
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
   small(f,dec(10*(start+cell)).lo(),dec(10*(start+1+cell)).hi());
 }
 printf("Tested %d five-bit functions on %lld intervals.\n",tested,basecells);
}


int main(){
 base();
 // The rational profile uses the six ranges 0 through 5 and the two
 // left endpoint tests -1 and 8. The quadratic profile uses the
 // comparison tests 10 and 11 and the monotone extension test 6.
 const I bounds[]={dec(130).lo(),U/64,7*U/64,22*U/64,U/2,42*U/64,57*U/64};
 for(int part:{-1,8,10,11,6,2,3,4,5,0,1}){
  bool aux=part==6||part>=10;
  I ml=part<0||part==8?0:part==10?dec(7400).lo():part==11?57*U/64:part==6?dec(8700).lo():bounds[part];
  I mh=part<0?0:part==8?dec(130).hi():part==11?U:aux?dec(8700).hi():bounds[part+1];
  long long count=0;
  #pragma omp parallel for reduction(+:count) schedule(dynamic)
  for(int j=0;j<sizes-1;j++){
   cell=j;
   I hl=dec(10*(start+j)).lo(),hr=dec(10*(start+1+j)).hi();
   count+=run({hl,hr,ml,mh,0,(part>=0&&part<=6)?U:0},part,aux);
  }
  printf("Part %d passed on %lld leaves\n",part,count);fflush(stdout);
 }
}
