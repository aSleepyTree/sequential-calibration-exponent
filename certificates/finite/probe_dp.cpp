// Small horizon calibration, integral scores scaled by lcm(1,...,T).
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <unordered_map>
#include <vector>
#include <numeric>
#include <array>

namespace {
constexpr int MAX_H=8, MAX_G=24;
using State = std::array<int16_t,MAX_G>;
struct Hash {
 size_t operator()(const State& s) const{
  uint64_t result=0;
  for(int i=0;i<MAX_G;i+=4) { uint64_t term; __builtin_memcpy(&term,&s[i],8);
   result=(result^term)*0x9ddfea08eb382d69ULL;
  }
  return result ^ (result>>27);
 }
};
struct Edge {int child[2], cost[2], act;};
struct Layer {
 std::vector<int> begin{0};
 std::vector<Edge> edges;
 int size() const {return int(begin.size())-1;}
};
struct Frame {std::vector<double> value; std::vector<int> choice;};

struct Tree {
 const int T,N;
 int scale=1;
 std::vector<int> grid,den;
 Layer layers[MAX_H];
 std::vector<Frame> bell;
 bool shrink;
 // Cap unused excess of large residuals with an additive offset. A
 // positive residual e >= r*p incurs y-p at each future reuse. Only
 // the largest such p is needed. Likewise on negatives.
 int reduce(State &s, int r){
   int accu=0,largest=0,smallest=N-1;
   for(int i=0;i<N;++i){
     if(s[i]==0) continue;
     if(s[i]>=r*grid[i]) largest=i;
     if(s[i]<=-r*(scale-grid[i])) smallest=std::min(smallest,i);
   }
   for(int i=0;i<N;++i) {
     int extra=0;
     if(s[i]>0 && s[i]>=r*grid[i]) extra=s[i]-(i==largest?r*grid[i]:0);
     if(s[i]<0 && -s[i]>=r*(scale-grid[i])) extra=s[i]+(i==smallest?r*(scale-grid[i]):0);
     s[i]-=extra; accu+=std::abs(extra);
   }
   return accu;
 }
 Tree(int t,int d,bool sh) : T(t),N(count(d)),bell(1<<t),shrink(sh) {
   assert(t>=1&&t<=MAX_H && d>=1&&d<=MAX_H);
   for(int i=1;i<=std::max(t,d);++i) scale=std::lcm(scale,i);
   for(int i=0;i<=scale;++i) if(scale/std::gcd(scale,i)<=d){
      grid.push_back(i); den.push_back(scale/std::gcd(scale,i));
   }
   assert(N<=MAX_G && (int)grid.size()==N);
   std::vector<State> cur{State{}};
   for(int depth=0;depth<t;++depth) {
     Layer &l=layers[depth];
     std::vector<State> next;
     std::unordered_map<State,int,Hash> index;
     int r=t-depth;
     for(const auto &s:cur){
       for(int i=0;i<N;++i){
         if(shrink && s[i]==0 && den[i]>r) continue;
         Edge edge{}; edge.act=i;
         for(int y=0;y<2;++y){
           State h=s; h[i]+=y*scale-grid[i];
           edge.cost[y]=reduce(h,r-1);
           if(r>1){
             auto [it,newly]=index.emplace(h,next.size());
             if(newly)next.push_back(h);
             edge.child[y]=it->second;
           }
         }
         l.edges.push_back(edge);
       }
       l.begin.push_back(l.edges.size());
     }
     cur.swap(next);
     if(getenv("DP_DETAIL"))fprintf(stderr,"layer %d has %d states, %zu edges\n",depth,l.size(),l.edges.size());
   }
 }
 static int count(int d){
   int n=1;
   for(int j=1;j<=d;++j)for(int i=1;i<=j;++i)n+=std::gcd(i,j)==1;
   return n;
 }
 void path(int h,int s,int d,int* p) const{
   if(d==T)return;
   auto &e=layers[d].edges[bell[h].choice[s]];
   p[h-1]=grid[e.act];
   for(int y=0;y<2;++y)path(2*h+y,e.child[y],d+1,p);
 }
 double oracle(const double* law,int* p){
   double m[2<<MAX_H];
   for(int j=1<<T;j<2<<T;++j)m[j]=law[j-(1<<T)];
   for(int d=T-1;d>=0;--d){
    const Layer& l=layers[d];
    #pragma omp parallel for if(l.size()*(1<<d)>20000) schedule(static)
    for(int h=1<<d;h<2<<d;++h){
     int a=h*2,b=a+1;
     m[h]=m[a]+m[b];
     auto &f=bell[h];f.value.resize(l.size()); f.choice.resize(l.size());
     for(int s=0;s<l.size();++s){
       double v=1e300; int arg=-1;
       for(int j=l.begin[s];j<l.begin[s+1];++j) {
         const auto &e=l.edges[j];
         double x=e.cost[0]*m[a]+e.cost[1]*m[b];
         if(d+1<T)x+=bell[a].value[e.child[0]]+bell[b].value[e.child[1]];
         if(x<v)v=x,arg=j;
       }
       f.value[s]=v;f.choice[s]=arg;
     }
    }
   }
   path(1,0,0,p);
   return bell[1].value[0]/scale;
 }
 void subtree(int h,int s,int d,int *p,int a){
   if(d==T)return;
   auto &e=layers[d].edges[bell[h].choice[s]];
   p[a-1]=grid[e.act];
   for(int y=0;y<2;++y)subtree(2*h+y,e.child[y],d+1,p,2*a+y);
 }
 int choices(int *labels, double *f, int *p){
   int cnt=0;
   for(auto &a:layers[0].edges){
     int s=a.child[0];
     for(int i=layers[1].begin[s];i<layers[1].begin[s+1];i++){
       auto &b=layers[1].edges[i];
       *(labels++)=grid[a.act]; *(labels++)=grid[b.act];
       for(int y=0;y<=1;y++){
         *(f++)=bell[4+y].value[b.child[y]]/scale;
         subtree(4+y,b.child[y],2,p,1);
         p+=(1<<(T-2))-1;
       }
       ++cnt;
     }
   }
   return cnt;
 }
 // Integer pilot values used to skip actions with an irrecoverable gap.
 int64_t mass[2<<MAX_H]{};
 std::vector<int64_t> c[2<<MAX_H];
 void pilot(const int64_t* weights){
   for(int i=0;i<1<<(T-1);i++)mass[(1<<T)+i]=weights[i];
   for(int d=T-1;d>=1;--d){
     const auto &l=layers[d];
     #pragma omp parallel for schedule(dynamic,1) if(l.size()*(1<<d)>20000)
     for(int h=1<<d;h<3<<(d-1);++h){
       int a=2*h,b=a+1; mass[h]=mass[a]+mass[b];
       c[h].resize(l.size());
       for(int s=0;s<l.size();s++){
         int64_t best=INT64_MAX;
         for(int i=l.begin[s];i<l.begin[s+1];++i){
           const Edge &e=l.edges[i];
           int64_t u=mass[a]*e.cost[0]+mass[b]*e.cost[1];
           if(d+1<T)u+=c[a][e.child[0]]+c[b][e.child[1]];
           best=std::min(best,u);
         }
         c[h][s]=best;
       }
     }
   }
 }
 // Return (cost0, child0, cost1, child1) for edges close to optimal.
 // Reflection allows using the initial zero subproblem on both branches.
 int candidates(int h,int s,int64_t slack,int* out)const{
   int d=31-__builtin_clz(unsigned(h));
   const Layer &l=layers[d];
   int64_t val[MAX_G],best=INT64_MAX;
   Edge chosen[MAX_G];
   int k=0;
   for(int i=l.begin[s];i<l.begin[s+1];++i){
     Edge e=l.edges[i];
     int a=2*h,b=2*h+1;
     if(h==1) {
       const Edge &other=l.edges[N-1-i];
       e.cost[1]=other.cost[0];e.child[1]=other.child[0];b=a;
     }
     val[k]=mass[a]*e.cost[0]+mass[b]*e.cost[1];
     if(d+1<T) val[k]+=c[a][e.child[0]]+c[b][e.child[1]];
     best=std::min(best,val[k]);chosen[k++]=e;
   }
   int cnt=0;
   for(int i=0;i<k;i++)if(val[i]<=best+slack){
     for(int j=0;j<2;j++) {*(out++)=chosen[i].cost[j];*(out++)=chosen[i].child[j];}
     cnt++;
   }
   return cnt;
 }
 // Pure or two-action mixtures, rounding the upper bound upward.
 int64_t upper(){
   constexpr int64_t W=1000000000LL;
   std::vector<int64_t> child{0};
   for(int d=T-1;d>=0;--d){
     const Layer& l=layers[d]; std::vector<int64_t> next(l.size());
     for(int s=0;s<l.size();++s){
       int64_t a[MAX_G],b[MAX_G],opt=INT64_MAX;
       int k=0;
       for(int j=l.begin[s];j<l.begin[s+1];++j){
         const Edge& e=l.edges[j];
         a[k]=e.cost[0]*W+child[e.child[0]];
         b[k]=e.cost[1]*W+child[e.child[1]];
         opt=std::min(opt,std::max(a[k],b[k]));++k;
       }
       for(int i=0;i<k;++i)if(a[i]>b[i])for(int j=0;j<k;++j)if(a[j]<b[j]){
         int64_t u=b[j]-a[j],v=a[i]-b[i];
         __int128 z=__int128(a[i])*u+__int128(a[j])*v;
         opt=std::min(opt,int64_t((z+u+v-1)/(u+v)));
       }
       next[s]=opt;
     }
     next.swap(child);
   }
   return child[0];
 }
 double adaptive(){
   std::vector<double> child{0.0};
   for(int d=T-1;d>=0;--d){
     const Layer& l=layers[d];
     std::vector<double> v(l.size());
     #pragma omp parallel for if(l.size()>2000)
     for(int s=0;s<l.size();++s){
       double c[MAX_G],sl[MAX_G]; int k=0;
       for(int j=l.begin[s];j<l.begin[s+1];++j){
         auto &e=l.edges[j];
         c[k]=e.cost[0]+child[e.child[0]];
         sl[k]=e.cost[1]+child[e.child[1]]-c[k];++k;
       }
       double lo=0,hi=1,best=0;
       for(int iter=0;iter<45;++iter){
         double q=(lo+hi)/2,z=1e200,g=0;
         for(int i=0;i<k;++i)if(c[i]+q*sl[i]<z)z=c[i]+q*sl[i],g=sl[i];
         best=std::max(best,z);
         if(g>0)lo=q;else hi=q;
       }
       v[s]=best;
     }
     v.swap(child);
   }
   return child[0]/scale;
 }
};
}
extern "C" {
void* create(int t,int d,int sh){return new Tree(t,d,sh);}
double oracle(Tree* g,double* law,int* p){return g->oracle(law,p);}
int choices(Tree* g,int* labels,double *f,int *p){return g->choices(labels,f,p);}
int64_t upper(Tree* g){return g->upper();}
void pilot(Tree* g,const int64_t* law){g->pilot(law);}
int candidates(Tree* g,int h,int s,int64_t slack,int* out){return g->candidates(h,s,slack,out);}
double adaptive(Tree* g){return g->adaptive();}
void release(Tree* g){delete g;}
}
