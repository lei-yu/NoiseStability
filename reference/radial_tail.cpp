// Direct check on 7 to 9 bits for the high-mean split cap.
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
  long long count=0;
  
  // floor(10^6 sqrt(h))
  int d[10]={0,1000000,1414213,1732050,2000000,2236067,2449489,2645751,2828427,3000000};
  void record(const Mask &F){
     int m=F.count(),x=2*int((F&bits[0]).count())-m;
     long long sum=0;
     if(100*m<86*M||100*m>91*M||1000*x<55*M)return;
     Mask B=~F;
     for(int i=B._Find_first();i<M;i=B._Find_next(i)){
        int h=0;
        for(int j=1;j<M;j*=2) if(!(i&j)) h+=F[i|j];
        sum+=4975LL*d[h]-89000000LL*h;
     }
     long long cap=10500LL*M+650*(88LL*M-100*m);
     if(sum<=cap*100000)abort();
     count++;
  }
  void visit(Mask A,Mask F){
     if(100*F.count()>91*M||100*(A|F).count()<86*M)return;
     int mx=int(((A|F)&bits[0]).count())-int((F&~bits[0]).count());
     if(2000*mx<110*M)return;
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
    printf("Tail check n=%d: %lld\n",n,count);
  }
};
int main(){
  Check<7>().run();
  Check<8>().run();
  Check<9>().run();
}
