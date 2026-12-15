#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using F=uint8_t;

#ifndef MIXED
#define MIXED 0
#endif
constexpr int dim=MIXED?21:22,u=MIXED?7:6,gen=295,crossOffset=dim*u,carryOffset=crossOffset+u*(u-1)/2,variableOffset=carryOffset+u,powerOffset=variableOffset+gen,width=powerOffset+dim*(dim-1)/2;
using V=array<F,dim>;using U=array<F,u>;using Eq=array<F,width>;
using Map=array<V,dim>;
array<Map,u> maps;vector<pair<int,int>> sparse[u][dim];
F plus3(F a,F b){F x=a+b;return x>=3?x-3:x;}
V action(int i,const V& v){V res{};for(int j=0;j<dim;j++){
 int z=0;for(auto term:sparse[i][j])z+=term.second*v[term.first];res[j]=z%3;
}return res;}
struct Edge {int dest=0;U a{};V v{};Eq z{};};
Edge prod(const Edge& x,const Edge& y){
 Edge r=y;for(int j=0;j<width;j++)r.z[j]=plus3(x.z[j],y.z[j]);
 for(int i=u-1;i>=0;i--)for(int b=0;b<x.a[i];b++){
  for(int j=0;j<dim;j++)r.z[i*dim+j]=plus3(r.z[i*dim+j],r.v[j]);
  V next{};for(int l=0;l<dim;l++){
   int val=0;for(auto e:sparse[i][l])val+=e.second*r.v[e.first];
   next[l]=val%3;
  }r.v=next;
 }

 // Central product on the exponent-three class-two kernel in BCH coordinates.
 int id=powerOffset;
 for(int j=0;j<dim;j++)for(int l=0;l<j;l++,id++){
  int term=x.v[j]*r.v[l]-x.v[l]*r.v[j];
  r.z[id]=plus3(r.z[id],(18+2*term)%3);
 }
 for(int j=0;j<dim;j++)r.v[j]=plus3(r.v[j],x.v[j]);
 int k=crossOffset;
 for(int i=0;i<u;i++){
  for(int j=0;j<i;j++,k++)r.z[k]=plus3(r.z[k],(x.a[i]*y.a[j])%3);
  int sum=x.a[i]+y.a[i];r.a[i]=sum%3;
  if(sum>=3){if(i<6){
   int l=15+i;
   for(int j=0;j<dim;j++)if(j!=l){int hi=max(j,l),lo=min(j,l),id=powerOffset+hi*(hi-1)/2+lo;
    int term=j>l?r.v[j]:-r.v[j];r.z[id]=plus3(r.z[id],(9+2*term)%3);}
   r.v[l]=plus3(r.v[l],1);
  }r.z[carryOffset+i]=plus3(r.z[carryOffset+i],1);}
 }

 return r;
}
Edge inverse(const Edge& x){
 Edge y;for(int k=0;k<dim;k++)y.v[k]=(3-x.v[k])%3;
 for(int i=0;i<u;i++){y.a[i]=(3-x.a[i])%3;if(i<6 && x.a[i])y.v[15+i]=plus3(y.v[15+i],2);}
 for(int i=u-1;i>=0;i--)for(int j=0;j<y.a[i];j++)y.v=action(i,y.v);
 auto r=prod(x,y);assert(r.a==U{} && r.v==V{});
 for(int j=0;j<width;j++)y.z[j]=(3-r.z[j])%3;
 return y;
}
struct Action{
 int ns,ng;vector<Edge> es;
 Edge& at(int s,int j,bool neg){return es[(s*ng+j)*2+neg];}
 Edge walk(int s,const vector<int>&w){Edge h;h.dest=s;for(int a:w)h=prod(h,at(h.dest,abs(a)-1,a<0));return h;}
 void invert(){for(int s=0;s<ns;s++)for(int j=0;j<ng;j++){
  auto &h=at(s,j,0);auto k=inverse(h);k.dest=s;at(h.dest,j,1)=k;
 }}
};
vector<int> word(istream& f){int n;f>>n;assert(n>=0);vector<int>w(n);for(int&x:w)f>>x;return w;}
int main(int argc,char**argv){
 assert(argc==2);ifstream f("tower-input.txt"),p(MIXED?"ab-mixed-input.txt":"ternary-input.txt");ofstream output(MIXED?"power-mixed-rows.txt":"power-three-rows.txt");
 int ng,nr,z;f>>ng>>nr;assert(ng==gen);
 for(int i=0;i<5*ng;i++)f>>z;
 Action t{1,ng,vector<Edge>(2*ng)};vector<Edge> initial;
 for(int j=0;j<ng;j++){
  auto &h=t.at(0,j,0);for(auto &d:h.a){p>>z;d=z;}for(auto &d:h.v){p>>z;d=z;}h.z[variableOffset+j]=1;initial.push_back(h);
 }
 for(int i=0;i<u;i++)for(int j=0;j<dim;j++)for(int k=0;k<dim;k++){
  p>>z;maps[i][j][k]=z;if(z)sparse[i][j].push_back({k,z});
 }assert(p);t.invert();
 vector<Eq> trivial(28);
 for(int l=0;l<28;l++){
  auto& w=trivial[l];if(l<dim){
   for(int i=0;i<u;i++)for(int j=0;j<dim;j++)w[i*dim+j]=(maps[i][l][j]+3-(l==j))%3;
   for(int i=0;i<u;i++)w[carryOffset+i]=(i<6 && l==15+i);
  }
  for(int j=0;j<gen;j++)w[variableOffset+j]=(l<dim?initial[j].v[l]:initial[j].a[l-dim]);
 }
 for(auto &w:trivial){for(auto x:w)output<<int(x);output<<'\n';}
 auto emit=[&](const Eq& row){
  for(auto &v:trivial){int s=0;for(int j=0;j<width;j++)s+=row[j]*v[j];assert(s%3==0);}
  for(auto x:row)output<<int(x);output<<'\n';
 };
 // Conjugation by the lifts of U preserves the alternating commutator form.
 for(int i=0;i<u;i++)for(int j=0;j<dim;j++)for(int l=0;l<j;l++){
  Eq row{};int id=powerOffset;
  for(int t=0;t<dim;t++)for(int v=0;v<t;v++,id++){
   int c=maps[i][t][j]*maps[i][v][l]-maps[i][t][l]*maps[i][v][j]-(t==j&&v==l);
   row[id]=(9+c)%3;
  }emit(row);
 }
 // Associativity must hold on the standard normal form representatives.
 vector<Edge> symbols;for(int i=0;i<u;i++)for(int e=1;e<=2;e++){
  Edge h;h.a[i]=e;symbols.push_back(h);
 }
 for(int j=0;j<dim;j++)for(int e=1;e<=2;e++){Edge h;h.v[j]=e;symbols.push_back(h);}
 for(int i=0;i<2*u;i++)for(int j=0;j<(int)symbols.size();j++)for(int k=0;k<(int)symbols.size();k++){
  if(j>=2*u && k>=2*u && j!=k)continue;
  auto l=prod(prod(symbols[i],symbols[j]),symbols[k]);
  auto r=prod(symbols[i],prod(symbols[j],symbols[k]));
  assert(l.a==r.a && l.v==r.v);Eq row{};bool nz=false;
  for(int h=0;h<width;h++){row[h]=(l.z[h]+3-r.z[h])%3;nz|=bool(row[h]);}if(nz)emit(row);
 }
 auto relation=[&](Action& t,int s,const vector<int>&w){auto h=t.walk(s,w);assert(h.dest==s&&h.a==U{}&&h.v==V{});emit(h.z);};
 for(int i=0;i<nr;i++){auto w=word(f);if(i<700)relation(t,0,w);}
 for(int step=6;step>=1;step--){
  int index,g;f>>index>>g;Action a{index*t.ns,g,vector<Edge>(size_t(index)*t.ns*g*2)};
  for(int i=0;i<index;i++)for(int j=0;j<g;j++){
   int d;f>>d;auto w=word(f);for(int s=0;s<t.ns;s++){auto h=t.walk(s,w);h.dest+=d*t.ns;a.at(i*t.ns+s,j,0)=h;}
  }a.invert();t=move(a);cerr<<"STEP "<<step<<" "<<t.ns<<endl;
 }
 f>>nr;vector<vector<int>> rel;for(int i=0;i<nr;i++)rel.push_back(word(f));assert(f);mt19937 rng(811);
 int count=atoi(argv[1]);for(int i=0;i<count;i++){int s=rng()%t.ns,r=rng()%nr;relation(t,s,rel[r]);}
 cout<<"CENTRAL_EQUATIONS "<<count<<" "<<width<<endl;
}
