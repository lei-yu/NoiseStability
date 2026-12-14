#include "lift.hpp"
long long start=0,eva=0,tot=0,visited=0;
bool trace=false;int dep0;
struct H{
 D u,a,b,c,e,f,r;
 D rad()const{return abs(a)+abs(b)+abs(c)+abs(e)+abs(f)+r;}
 D lo()const{assert(isfinite(u)&&isfinite(rad()));return u-rad()-EPS*(abs(u)+rad())-1e-180;}
 D hi()const{return u+rad()+EPS*(abs(u)+rad());}
};
template<int n> H linear(const A*x,const A*y){
 H h={};
 for(int j=0;j<n;j++){
  auto w=x[j],v=y[j];h.u+=w.u*v.u;h.a+=w.a*v.u;h.b+=w.b*v.u;
  h.c+=w.c*v.u+w.u*v.c;h.e+=w.u*v.a;h.f+=w.u*v.b;
  h.r+=w.e*abs(v.u)+v.e*abs(w.u)+w.r()*v.r()+EPS*w.n()*v.n();
 }
 h.r+=1e-180;return h;
}
H sub(H x,H y){return {x.u-y.u,x.a-y.a,x.b-y.b,x.c-y.c,x.e-y.e,x.f-y.f,x.r+y.r+1e-180+EPS*(abs(x.u)+abs(y.u)+x.rad()+y.rad())};}
H trans(A x){return {x.u,x.a,x.b,x.c,0,0,x.e};}
H trans1(A x){return {x.u,0,0,x.c,x.a,x.b,x.e};}
H mul(H x,H y){D a=x.rad(),b=y.rad();return {x.u*y.u,x.a*y.u+x.u*y.a,x.b*y.u+x.u*y.b,x.c*y.u+x.u*y.c,x.e*y.u+x.u*y.e,x.f*y.u+x.u*y.f,abs(x.u)*y.r+abs(y.u)*x.r+a*b+1e-180+EPS*(abs(x.u)+a)*(abs(y.u)+b)};}
bool quad(H C,H R,H V,D lo,D hi){
 D de=V.lo();
 if(!(de>0))return false;
 D t=clamp(-.5*R.u/V.u,lo,hi);
 D err=3e-13*(C.rad()+abs(C.u)+R.rad()+abs(R.u)+V.rad()+abs(V.u)+1);
 D rel=err*(1+t*t);
 D z=C.u+t*(R.u+t*V.u)-C.r-t*(R.r+t*V.r)-rel;
 if(z<=0)return false;
 D df=R.u+2*t*V.u,e=R.r+2*t*V.r+err*(1+t);
 auto test=[&](D x,D y,D w){
  z-=abs(x+t*(y+t*w));e+=abs(y+2*t*w);
 };
 test(C.a,R.a,V.a);test(C.b,R.b,V.b);test(C.c,R.c,V.c);test(C.e,R.e,V.e);test(C.f,R.f,V.f);
 if(z<=0)return false;
 D g=max({0.,t==lo?0.:df+e,t==hi?0.:e-df});
 return 4*z*de>g*g+err*(1+t*t)*(1+de+e+abs(df));
}
struct Node{
 Pt P;int c=-1;D a,z,h,k;A s;
};
D faila,failz;int faildep;deque<Node>tree;
A ss,wide;
bool independent(D z,D k){return z-k>=.06&&dep0<20;}
void makep(Pt&p,A s,D a,D z,D h,D k){
 p.make(s,A(a,h),A(z,0,k));
 if(independent(z,k))for(auto&v:p.DD){v.e+=abs(v.c)+1.e-14*v.n();v.c=0.;}
}
int add(D a,D z,D h,D k){
 Pt P;A input=independent(z,k)?wide:ss;makep(P,input,a,z,h,k);
 tree.push_back({P,-1,a,z,h,k,input});return (int)tree.size()-1;
}
bool two(int i,const Cf&C,A l,int dep=0){
 auto&Q=tree[i];auto&p=Q.P;eva++;
 A input=independent(Q.z,Q.k)?wide:ss;
 if(Q.s.u!=input.u||Q.s.c!=input.c||Q.s.e!=input.e){Q.s=input;makep(p,input,Q.a,Q.z,Q.h,Q.k);}
 auto L=linear<3>(C.l,p.LL);
 auto R=sub(linear<3>(C.m,p.MM),linear<4>(C.n,p.NN));
 auto Dd=linear<3>(C.d,p.DD);
 D u0=Q.a+Q.h==1?0:p.u.lo(),u1=p.u.hi(),v0=Q.z+Q.k==1?0:p.v.lo(),v1=p.v.hi();
 D le=L.lo(),re=R.lo(),de=Dd.lo(),u=le*(le>0?u0:u1);
 D leps=(abs(le)+abs(re)+abs(de)+L.rad()+R.rad()+Dd.rad()+1)*2e-13;
 if(le>=0&&re>=0&&de>=0)return true;
 if(de>0){
  bool joint=true;
  for(int j:{-1,1}){
   D uj=1-Q.a-j*Q.h, rj=R.u+j*R.e-(R.rad()-abs(R.e))-leps;
   if(le<0 || (rj<0 && 4*uj*le*de<=sq(rj)+leps*(1+abs(u)+de)))joint=false;
  }
  if(joint)return true;

  if(u>leps&&4*u*de>sq(min(re,0.))+leps*(1+abs(u)+de))return true;
  D lo=max(0.,v0/l.hi()*(1.-EPS)),hi=l.lo()>0?v1/l.lo()*(1.+EPS):numeric_limits<D>::infinity();
  if(2*lo*de+re>leps*(1+lo)&&u+lo*(re+lo*de)>leps*(1+lo+lo*lo))return true;
  if(isfinite(hi)&&2*hi*de+re<-leps*(1+hi)&&u+hi*(re+hi*de)>leps*(1+hi+hi*hi))return true;
 }
 auto h=trans1(p.u),v=trans1(p.v),lam=trans(l);
 auto hL=mul(h,L);
 if(de>0){
  D lo=max(0.,v0/l.hi()*(1.-EPS)),hi=l.lo()>0?v1/l.lo()*(1.+EPS):numeric_limits<D>::infinity();
  if(quad(hL,R,Dd,lo,hi))return true;
  if(Q.a<.94){
   auto C0=sub(hL,mul(v,sub(H{},linear<3>(C.l,p.MM))));
   auto R0=sub(H{},linear<4>(C.n,p.NN));
   if(quad(C0,R0,Dd,lo,hi))return true;
  }
 }
 auto Z=sub(mul(hL,mul(lam,lam)),mul(v,sub(mul(v,sub(H{},Dd)),mul(lam,R))));
 if(Z.lo()>0)return true;
 if(Z.u+Z.r<abs(Z.a)+abs(Z.b)+abs(Z.c))return false;
 if(dep>=49||eva-start>(dep0>34?120000:5000)){ if(trace)printf("L %.9g %.9g R %.9g %.9g D %.9g %.9g xi %.9g var %g %g inside %g\n",L.u,L.rad(),R.u,R.rad(),Dd.u,Dd.rad(),p.v.u/l.u,Q.h,Q.k,Z.u);faila=Q.a;failz=Q.z;faildep=dep;return false;}
 if(Q.c<0){
  
  D h=Q.h,k=Q.k;bool first=h/(1.1-Q.a)>k*(1./(ss.u+Q.z)+.25/(1.0001-Q.z));
  if(first){Q.c=add(Q.a-h/2,Q.z,h/2,k);add(Q.a+h/2,Q.z,h/2,k);}
  else{Q.c=add(Q.a,Q.z-k/2,h,k/2);add(Q.a,Q.z+k/2,h,k/2);}
 }
 return two(Q.c,C,l,dep+1)&&two(Q.c+1,C,l,dep+1);
}
//trace
A ma0,sa,sb;
int count0=0, failtype=0;
LP lp;
int stage=0;bool run(int j,D a,D h,D b,D k,D l,D r,int dep=0){
 visited++;
  if(tree.size()>40000){tree.clear();add(.5,.5,.5,.5);}
  if(visited%5000==0){printf("visited %lld m %.8g b %.8g dep %d time %.2f\n",visited,a,b,dep,double(clock())/CLOCKS_PER_SEC);fflush(stdout);}
 // m inside knot interval, x=t L7(m)
 A m=A(a,h,0,0,1e-13).en(); A t=A(b,0,k).en();A w=A(l,0,0,r).en();
 A z=m.u<.5?m:1-m;int n=0;
 if(z.u>1./128)n=1;
 if(z.u>8./128)n=2;
 if(z.u>29./128)n=3;
 A cap=(D(7-2*n)*z+ratn((int[]){0,2,18,76}[n],128))*ratn(1,7);
 if(m.u>.55&&m.u<.63)cap=ratn(9,100);
 if(m.u>.63&&m.u<.85)cap=ratn(75,1000); if(m.u>.86&&m.u<.91)cap=ratn(55,1000);
 A x=cap*t;
 Par p;A s=sa+(sb-sa)*w;ss=s;if(stage)x=x*s;
 p.eval(j,m,x,s,w);if(stage)p.lam=cap*t;
 
 bool good=false;Par mid=p;
 if(p.lam.u<.32*p.V[0].u) mid.lam.u=max(.0000001,p.lam.u-.76*abs(p.lam.b));
 lp.init(mid,dep>26);
 Cf C;
 if(!lp.solve()){fprintf(stderr,"solver fail %.12g %.12g\n",m.u,x.u);exit(1);}
 D K=lp.K,q=lp.q;
 if(lp.w>0&&(1.-p.X*K-2*abs(q)*s*x).lo()>0){
  A ka(K),qa(q);
 // affine adjustments to be inserted
 A chang=p.lam-A(p.lam.u);
 D B0=max(.001,p.V[0].u);
 D gg=clamp(1-2*p.lam.u/B0,0.,1.);
 A rel=(p.V[0]-B0)*(-gg/B0);
 ka=A(K,2*K*rel.a,0,2*K*rel.c);
 qa=A(q,q*rel.a,0,q*rel.c);
 if(gg>0){
 // make R(1,1) stationary w.r.t. m and s
 Cf c0,c1;c0.init(p,ka,qa);c1.init(p,ka,qa+1.);
 auto end=[](const Cf&t){A val=.5*t.m[0]+t.n[0]-t.n[3];
   for(int j=1;j<=2;j++)val=val+(.5*t.m[j]+t.n[j])*(1./(1.-.001*ksel[j-1]));return val;};
 auto Z=end(c0);D delta=end(c1).u-Z.u;
 if(abs(delta)>.05){
 qa.a-=gg*Z.a/delta;qa.c-=gg*Z.c/delta;
 }
 }
 if(p.lam.u>.25*B0 || (z.u<.20 && m.u>.5)){
 Cf cm;cm.init(p,K,q);
 A U,V;
 for(int i=0;i<3;i++){
   auto&row=lp.opt[i];
   D aa=row.a,zz=row.z;
   if(aa==0&&zz==0)continue;
   Pt z0;A xi,za;
   if(p.lam.u>.25*B0){za=zz;xi=(1.-zz)*inv(p.lam);}
   else{xi=(1.-zz)/mid.lam.u;za=A(zz,-p.lam.a*xi.u,0,-p.lam.c*xi.u);}
   z0.make(p.s,aa,za);
   A val=-1.*xi*cm.n[3]*z0.NN[3];
   for(int j=0;j<3;j++){
    auto term=z0.DD[j];
    term.b=0;
    val=val+cm.l[j]*((1.-aa)*z0.LL[j]+(1.-za)*z0.MM[j])-xi*cm.n[j]*z0.NN[j]+xi*xi*cm.d[j]*term;
   }
   U=U+val*lp.nk[i];V=V+val*lp.nq[i];
 }
 if(isfinite(U.lin()+V.lin())&&U.lin()<K*.36&&V.lin()<(.5+abs(q))*.36){
 if(p.lam.u>.25*B0){ka=A(K,U.a,U.b,U.c);qa=A(q,V.a,V.b,V.c);}
 else {ka=A(K,U.a,0,U.c);qa=A(q,V.a,0,V.c);}
 }
 }
 C.init(p,ka,qa);
  dep0=dep;start=eva;good=ka.lo()>0&&(1.-p.X*ka-2.*qa*s*x).lo()>0&&(1.-p.X*ka+2.*qa*s*x).lo()>0&&two(0,C,p.lam);
 }
 if(trace||dep>=56)printf("m %.9g x %.9g r %.9g hw %.6g kw %.6g sl %.9g K %.9g q %.9g test %d failed at %.8g %.8g C0 %.8g %.8g B %.8g f %.8g\n",m.u,x.u,w.u,h,k,lp.w,K,q,good,faila,failz,C.n[3].u,C.n[3].r(),p.V[0].u,p.N[0].u);
 if(good){tot++;return true;}
 if(dep>=56)return false;
 D M=h/(.003+z.u),B=k*cap.u/(stage?1.:s.u)/(.01+z.u+p.lam.u*.40)*.50,S=r*abs(sb.u-sa.u)*(stage?.045:.24)/s.u;
 if(M>=max(B,S))return run(j,a-h/2,h/2,b,k,l,r,dep+1)&&run(j,a+h/2,h/2,b,k,l,r,dep+1);
 if(B>=S)return run(j,a,h,b-k/2,k/2,l,r,dep+1)&&run(j,a,h,b+k/2,k/2,l,r,dep+1);
 return run(j,a,h,b,k,l-r/2,r/2,dep+1)&&run(j,a,h,b,k,l+r/2,r/2,dep+1);
}
int main(int argc,char**argv){
 int d=atoi(argv[1]),e=atoi(argv[2]);sa=ratn(d,100000);sb=ratn(e,100000);
 sp0.read("g"+to_string(d)+".txt.in");sp1.read("g"+to_string(e)+".txt.in");
 ss=A((sa.u+sb.u)/2,0,0,abs(sb.u-sa.u)/2,1e-14);
 wide=A(ss.u,0,0,0,ss.c+1.e-12);add(.5,.5,.5,.5);
 if(argc>5 && atoi(argv[3])<0){trace=true;run(atoi(argv[3]),atof(argv[4]),0,atof(argv[5]),0,.5,0,54);printf("eval %lld\n",eva);return 0;}
 for(int j=atoi(argv[3]);j<atoi(argv[4]);j++){
  vector<double> v={max(.0025,knot(j).u),min(.9975,knot(j+1).u)};
  for(double a:{1.,8.,29.,99.,120.,127.})if(v[0]<a/128&&a/128<v[1])v.push_back(a/128);
  if(argc>5){if(v[0]<atof(argv[5]))v[0]=atof(argv[5]);if(v[1]>atof(argv[6]))v[1]=atof(argv[6]);}if(v[0]<.63&&v[1]>.63)v.push_back(.63);for(double b:{.86,.91})if(v[0]<b&&v[1]>b)v.push_back(b);sort(v.begin(),v.end());
  for(int i=1;i<v.size();i++){
   double a=(v[i]+v[i-1])/2,h=(v[i]-v[i-1])/2;
   int divisions=1;
   if(d==15)divisions=32;
   for(int div=0;div<divisions;div++){
    int width=(d==15 && (div==15||div==20))?(div==15?5:12):1;
    if(d==15&&width==1)continue;
    double w=(div+.5*width)/divisions,r=.5*width/divisions;
    
    double left=sa.u+(sb.u-sa.u)*(w-r),right=sa.u+(sb.u-sa.u)*(w+r);
    if(d==15 && div<7)continue;
    D k=1.;while(2*k*right<.999999)k*=2;
    stage=1;if(!run(j,a,h,k*.5,k*.5,w,r))return 1;
    D lo=floor(128*left*k-1e-6)/128;
    stage=0;if(!run(j,a,h,(1+lo)*.5,(1-lo)*.5,w,r))return 1;
   }
  }
  printf("%d boxes %lld visited %lld tree %ld eval %lld t %.2f\n",j,tot,visited,tree.size(),eva,double(clock())/CLOCKS_PER_SEC);fflush(stdout);
 }
}
