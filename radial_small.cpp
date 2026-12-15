// Direct check on 7 to 9 bits for the two split caps.
// Compile with GNU C++17.
#include <bitset>
#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
template<int n> struct Check {
  static constexpr int M=1<<n;
  using Mask=bitset<M>;
  Mask lo[M],hi[M],bits[n];
  long long counts[2]={};
  long long mingap[2]={1000000000000LL,1000000000000LL};
  // floor(10^6 sqrt(h))
  int d[10]={0,1000000,1414213,1732050,2000000,2236067,2449489,2645751,2828427,3000000};
  void record(const Mask &F){
     int m=F.count(),x=2*int((F&bits[0]).count())-m;
     long long sum=0;
     if(100*m<55*M||100*m>85*M||2000*x<150*M)return;
     if(100*m<63*M&&1000*x<90*M)return;
     Mask B=~F;
     for(int i=B._Find_first();i<M;i=B._Find_next(i)){
        int h=0;
        for(int j=1;j<M;j*=2) if(!(i&j)) h+=F[i|j];
        sum+=4975LL*d[h]-89000000LL*h;
     }
     for(int i=0;i<2;i++){
        if(!i&& (100*m>63*M||1000*x<90*M))continue;
        if(i&& 100*m<63*M)continue;
        // Envelope in units 10^-5, summed over M vertices.
        long long cap= !i ? (24600LL*M+205*(56LL*M-100*m)):
           min(18200LL*M+520*(75LL*M-100*m),21900LL*M+310*(67LL*M-100*m));
        long long gap=sum-cap*100000;
        if(gap<=0)abort();
        mingap[i]=min(mingap[i],gap);
        counts[i]++;
     }
  }
  void visit(Mask A,Mask F){
     if(100*F.count()>85*M||100*(A|F).count()<55*M)return;
     int mx=int(((A|F)&bits[0]).count())-int((F&~bits[0]).count());
     if(2000*mx<150*M)return;
     if(A.none()){record(F);return;}
     int k=A._Find_first();
     visit(A&~lo[k],F);
     visit(A&~hi[k],F|(hi[k]&A));
  }
  void run(){
    for(int i=0;i<=n;i++)if(d[i]<0||1LL*d[i]*d[i]>1000000000000LL*i)abort();
    for(int i=0;i<M;i++){
      lo[i].set(i);
      for(int h=0;h<n;h++)if((i>>h)&1){
        bits[h].set(i);
        if(!h||!(i&(1<<(h-1))))lo[i]|=lo[i-(1<<h)+(h?1<<(h-1):0)];
      }
    }
    for(int i=0;i<M;i++)for(int j=0;j<M;j++)if(lo[i][j])hi[j].set(i);
    visit(~Mask(),Mask());
    printf("Small radial check n=%d: %lld %lld, gaps %lld %lld\n",n,counts[0],counts[1],mingap[0],mingap[1]);fflush(stdout);
  }
};
// A finite verification of the shadow recursion up to dimension 17.
void shadows(){
  constexpr int n=17;
  int C[n+1][n+1]={};
  for(int r=0;r<=n;r++){
    C[r][0]=1;
    for(int i=1;i<=r;i++)C[r][i]=C[r-1][i]+C[r-1][i-1];
  }
  vector<int> K[n+1];
  K[1].assign(n+1,1);K[1][0]=0;
  long long checked=0;
  for(int j=2;j<=n;j++){
    K[j].push_back(0);
    for(int r=j-1;r<n;r++)
      for(int i=1;i<=C[r][j-1];i++)
        K[j].push_back(C[r][j-1]+K[j-1][i]);
    if(K[j].size()!=1u+C[n][j])abort();
    for(int a=0;a<=C[n-1][j];a++)
      for(int b=0;b<=C[n-1][j-1];b++){
        if(max(K[j][a],b)+K[j-1][b]<K[j][a+b])abort();
        ++checked;
      }
  }
  printf("Shadow recursion passed %lld pairs\n",checked);
}
int main(){
  shadows();
  Check<7>().run();
  Check<8>().run();
  Check<9>().run();
}
