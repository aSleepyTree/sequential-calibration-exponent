// Lower relaxation via interval labels and reflection-free, colex indexing.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I = std::int64_t;
constexpr int M=64, H=8, W=65536;
I choose[2*M+H][H+2];
int cell[M][(H+1)*(H+1)], K, scale;

inline int solve(const int *p,int m){
 int lo=0,hi=W; I best=0;
 while(hi-lo>1){
   int q=(lo+hi)/2;
   I value=I(1)<<60; int slope=0;
   for(int j=0;j<m;j+=2){
     I line=I(W-q)*p[j]+I(q)*p[j+1];
     if(line<value) value=line,slope=p[j+1]-p[j];
   }
   best=std::max(best,value);
   if(slope>0)lo=q;else if(slope<0)hi=q;else break;
 }
 return int(best/W);
}
struct Compute {
 int depth=0;
 int a[H]{};
 const int* next=nullptr;
 int* own;
 void enumerate(int n,int b,I offset) {
   if(n==0){
     int v[2*M];
     if(next){
       int j=0;
       I rank=0;
       for(int i=0;i<depth;i++)rank+=choose[a[i]+i+1][i+2];
       for(int x=0;x<2*K;++x){
         while(j<depth&&a[j]<=x){
          rank+=choose[a[j]+j][j+1]-choose[a[j]+j+1][j+2];j++;
         }
         v[x]=next[rank+choose[x+j][j+1]];
       }
       own[offset]=solve(v,2*K);
     } else {
       int m=0,sum=0;
       v[m++]=0; v[m++]=cell[0][H+1];
       v[m++]=cell[K-1][1]; v[m++]=0;
       for(int i=0;i<depth;){
         int c=a[i]/2,s=0;
         do{s+=(a[i++]%2)? H+1:1;}while(i<depth && a[i]/2==c);
         auto co=cell[c];
         sum+=co[s];
         v[m++]=co[s+1]-co[s];
         v[m++]=co[s+H+1]-co[s];
       }
       for(int j=0;j<m;j++)v[j]+=sum;
       own[offset]=solve(v,m);
     }
     return;
   }
   for(int v=0;v<=b;++v){
      a[n-1]=v;
      enumerate(n-1,v,offset+choose[v+n-1][n]);
   }
 }
};
extern "C" int lower(int t,int k,int z,int* ends){
 assert(t>0&&t<=H&&k>0&&k<=M&&z>0&&z<=5000);
 K=k;scale=z*32768;
 for(int i=0;i<2*K+H;++i){
  choose[i][0]=1;
  for(int j=1;j<=H;++j)choose[i][j]=j>i?0:choose[i-1][j-1]+choose[i-1][j];
 }
 for(int i=0;i<K;++i)for(int x=0;x<=t;++x)for(int y=0;y+x<=t;++y)
   cell[i][x+y*(H+1)]=std::max({0,y*z-(x+y)*ends[i+1],(x+y)*ends[i]-y*z})*32768;
 std::vector<int> next;
 for(int d=t-1;d>0;--d){
   std::vector<int> own(choose[d+2*K-1][d]);
   #pragma omp parallel for schedule(dynamic,1) if(own.size()>10000)
   for(int last=0;last<2*K;last++){
     Compute f;f.depth=d;
     f.next=next.empty()?nullptr:next.data();
     f.own=own.data();f.a[d-1]=last;
     f.enumerate(d-1,last,choose[last+d-1][d]);
   }
   next.swap(own);
 }
 if(t==1)return std::min(cell[0][H+1],cell[K-1][1])/2;
 return solve(next.data(),2*K);
}
