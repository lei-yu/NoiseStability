// Check rational profiles of means for increasing shifted indicators on six bits.
// Compile with g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined
// Input from files gNNN.txt in the current directory, in increasing order
// ./lowbase 15 500 1000
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;using W=__int128_t;
constexpr I U=I(1)<<43,den=I(100000000000);
constexpr int n=6,N=1<<n,L=31;
struct R{
 I l,h;
 R(I a=0):l(a*U),h(a*U){}
 R(I a,I b):l(a),h(b){}
};
R rat(I a,I b){
 assert(b>0);I t=W(a)*U/b;
 return R(t-(a<0),t+(a>0));
}
R operator+(R a,R b){return R(a.l+b.l,a.h+b.h);}
R operator-(R a,R b){return R(a.l-b.h,a.h-b.l);}
R operator*(R a,R b){
 W u=(W)a.l*b.l,v=(W)a.h*b.h;
 if(a.l<0||b.l<0){
  W w=(W)a.l*b.h,z=(W)a.h*b.l; W q=min({u,v,w,z});v=max({u,v,w,z});u=q;
 }
 return R(u/U-1,v/U+1);
}
R pos(R a){assert(a.h>=0);return R(max<I>(a.l,0),a.h);}
R operator/(R a,R b){
 assert(b.l>0);return a*R(W(U)*U/b.h,1+W(U)*U/b.l);
}
I root(I a){
 assert(a>=0);I y=sqrt(double(a)*U);
 while(W(y)*y>W(a)*U)--y;
 while(W(y+1)*(y+1)<=W(a)*U)++y;
 return y;
}
R rt(R a){a=pos(a);return R(root(a.l),root(a.h)+1);}
R hull(R a,R b){return R(min(a.l,b.l),max(a.h,b.h));}
using Profile=array<R,3>;
struct Table{
 R s;
 array<Profile,N+1>M;
 Table(int j):s(rat(j,100000)){
  ifstream file("g"+to_string(j)+".txt");
  I v[L][3];
  for(auto &row:v)for(auto &x:row){file>>x; assert(file&&abs(x)<10*den);}
  for(int j=1;j<=2;j++)assert(v[14][j]+v[16][j]+4*v[15][j]==0);
  // cubic B-spline evaluation at each i/N by the Cox-de Boor recursion.
  int t[]={0,0,0,0,5,10,20,40,50,100,150,200,250,300,350,400,450,500,550,600,650,700,750,800,850,900,950,960,980,990,995,1000,1000,1000,1000};
  static_assert(sizeof(t)/sizeof(int)==L+4);
  for(int i=1;i<N;i++){
   R a[L+3]={};
   for(int k=0;k<L+3;k++)if(i*1000>=t[k]*N&&i*1000<t[k+1]*N)a[k]=1;
   for(int r=1;r<=3;r++)for(int k=0;k<L+3-r;k++){
    R x=0;
    if(t[k+r]>t[k])x=x+rat(i*1000-t[k]*N,N*(t[k+r]-t[k]))*a[k];
    if(t[k+1+r]>t[k+1])x=x+rat(t[k+1+r]*N-i*1000,N*(t[k+1+r]-t[k+1]))*a[k+1];
    a[k]=x;
   }
   for(int k=0;k<L;k++)for(int h=0;h<=2;h++)M[i][h]=M[i][h]+a[k]*rat(v[k][h],den);
  }
  assert(M[N/2][0].l>(rat(1,2)/(1+rt(1+s))).h);
 }
};
using Mask=uint64_t;
Mask lo[N],hi[N];using Row=array<uint8_t,n+1>;
struct Fun{int m;Row r[N];};
vector<Fun> fs;int total=0;
void record(Mask f){
 ++total;
 if(!f||!~f||f==~Mask(0)<<(N/4)||f==~Mask(0)<<(N/2))return;
 Fun z={}; z.m=__builtin_popcountll(f);
 for(int x=0;x<N;x++){
  z.r[x][0]=f>>x&1;
  for(int y=0;y<N;y++)if((f>>y^f>>x)&1)z.r[x][__builtin_popcount(y^x)]++;
 }
 fs.push_back(z);
}
void rec(Mask u,Mask f){
 if(!u){record(f);return;}
 int x=__builtin_ctzll(u);rec(u&~lo[x],f);rec(u&~hi[x],f|(hi[x]&u));
}
void enumerate(){
 for(int i=0;i<N;i++){
  lo[i]|=Mask(1)<<i;
  for(int j=0;j<n;j++)if(i>>j&1){
   if(!j)lo[i]|=lo[i-1];
   else if(!(i>>(j-1)&1))lo[i]|=lo[i-(1<<(j-1))];
  }
 }
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(lo[x]>>y&1)hi[y]|=Mask(1)<<x;
 rec(~Mask(0),0);assert(total==1173&&fs.size()==1169);
}
int check(const Table& a,const Table& b,const Fun&f,int l,int h){
 constexpr int D=1<<18;
 R u=rat(l,D),v=rat(h,D);
 auto mix=[&](R A,R B){return hull(A+(B-A)*u,A+(B-A)*v);};
 R s=mix(a.s,b.s);
 const auto&p0=a.M[f.m],p1=b.M[f.m];
 R B=mix(p0[0],p1[0]),A1=mix(p0[1],p1[1]),A2=mix(p0[2],p1[2]);
 R r=1/(2*(1+rt(1-s*s))),p=s*s*r,q=1-p;
 R power[n+1],coef[n+1];power[0]=1;
 for(int j=1;j<=n;j++)power[j]=power[j-1]*q;
 for(int j=1;j<=n;j++){coef[j]=r*power[n-j];r=r*p;}
 R a1=rat(1,2),a2=rat(47,50),sum=0;
 for(auto&z:f.r){
  R t=0;
  for(int j=1;j<=n;j++)if(z[j])t=t+R(z[j])*coef[j];
  // s^2 t is the probability of disagreeing with the current vertex.
  R y,G;
  if(!z[0]){
   R a=rt(t);y=s*a;G=a*(1-y);
  }else{
   y=rt(1-s*s*t);G=s*t*y/(1+y);
  }
  sum=sum+G*(1+s*y*(A1/(1-a1*y)+A2/(1-a2*y)));
 }
 if(sum.l>N*B.h)return 1;
 if(h-l<=1){cerr<<"failed "<<f.m<<' '<<l<<' '<<double(s.l)/U<<' '<<double(sum.l-N*B.h)/U/N<<endl;exit(1);}
 return check(a,b,f,l,(l+h)/2)+check(a,b,f,(l+h)/2,h);
}
int main(int argc,char **argv){
 assert(argc>=2);enumerate();Table a(atoi(argv[1]));
 long long count=0;
 for(int j=2;j<=max(argc-1,2);j++){
  int u=atoi(argv[argc==2?1:j]);Table b(u);
  for(auto&f:fs)count+=check(a,b,f,0,1<<18);
  cout<<"PASS "<<u<<" count "<<count<<endl;a=b;
 }
}
