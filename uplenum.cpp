#include <bitset>
#include <cmath>
#include <algorithm>
#include <iostream>
using namespace std;
using Mask=bitset<256>;
Mask lo[256],hi[256],bits[8];
int totals[257],val[257],exempt[257],q[9];long long cnt;
void record(const Mask &F){
 auto t=F.count();
 totals[t]++;cnt++;
 int err=0;
 if(t==128 && F==bits[7])err=1;
 if((F^(bits[7]|bits[6])).count()<=3)err=2;
 if(err){exempt[t]++;return;}
 Mask v0,v1,v2,v3;
 Mask B=~F;
 int w=0;
 for(int j=1;j<=128;j*=2){
  Mask d=B & ~bits[__builtin_ctz(j)] & (F>>j);
  Mask z=v0&d;v0^=d;d=z;
  z=v1&d;v1^=d;d=z;
  z=v2&d;v2^=d;d=z;
  v3^=d;
 }
 w=q[8]*v3.count()+q[1]*(v0&~v1&~v2).count()+q[2]*(~v0&v1&~v2).count()+q[3]*(v0&v1&~v2).count()+q[4]*(~v0&~v1&v2).count()+q[5]*(v0&~v1&v2).count()+q[6]*(~v0&v1&v2).count()+q[7]*(v0&v1&v2).count();
 val[t]=min(val[t],w);
}
void rec(Mask A,Mask F){
 if(A.none()){record(F);return;}
 int k=A._Find_first();rec(A&~lo[k],F);rec(A&~hi[k],F|(hi[k]&A));
}
int main(){
 for(int j=0;j<=8;j++){q[j]=int(1e6*sqrt(j));if(1LL*q[j]*q[j]>1000000000000LL*j)abort();}
 for(int i=0;i<=256;i++)val[i]=2000000000;
 for(int i=0;i<256;i++){lo[i].set(i);for(int h=0;h<8;h++)if((i>>h)&1){bits[h].set(i);if(!h||!(i&(1<<(h-1))))lo[i]|=lo[i-(1<<h)+(h?1<<(h-1):0)];}}
 for(int i=0;i<256;i++)for(int j=0;j<256;j++)if(lo[i][j])hi[j].set(i);
 rec(~Mask(),Mask());cerr<<cnt<<endl;
 for(int j=0;j<=256;j++)cout<<j<<" "<<val[j]<<" "<<totals[j]<<" "<<exempt[j]<<endl;
}
