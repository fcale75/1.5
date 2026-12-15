#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Z=int64_t;
struct Edge { int dest, e; vector<Z> a; };
struct Action {
 int n, states,gens; bool twisted; vector<Edge> es;
 Edge& edge(int s,int g,bool inv){return es[(size_t(s)*gens+g)*2+inv];}
 const Edge& edge(int s,int g,bool inv)const{return es[(size_t(s)*gens+g)*2+inv];}
};
void add(vector<Z>& a,const vector<Z>& b,int phase,int sign) {
 if(!phase){for(size_t i=0;i<a.size();++i)a[i]+=sign*b[i];return;}
 for(size_t i=0;i<a.size();i+=2) {
  Z x=b[i],y=b[i+1];if(phase==1){a[i]-=sign*y;a[i+1]+=sign*(x-y);}
  else {a[i]+=sign*(y-x);a[i+1]-=sign*x;}
 }
}
void setinv(Action& t){
 for(int s=0;s<t.states;s++)for(int j=0;j<t.gens;j++){
  const auto& h=t.edge(s,j,false);auto& k=t.edge(h.dest,j,true); k.dest=s;k.e=(3-h.e)%3;k.a.assign(t.n,0);add(k.a,h.a,k.e,-1);
 }
}
Edge walk(const Action& t,int s,const vector<int>& w){
 Edge h{s,0,vector<Z>(t.n)};
 for(int a:w){const auto& k=t.edge(h.dest,abs(a)-1,a<0);add(h.a,k.a,h.e,1);h.dest=k.dest;h.e=(h.e+k.e)%3;}
 return h;
}
Z maximum(const Action& t){Z v=1;for(const auto& e:t.es)for(Z x:e.a)v=max(v,(Z)llabs(x));return v;}
vector<int> word(istream& f){int l;f>>l;assert(l>=0);vector<int> w(l);for(int& a:w)f>>a;return w;}
int main(int argc,char**argv){
 assert(argc==5);const bool mixed=atoi(argv[4]);int rank=atoi(argv[1]), samples=atoi(argv[2]);ifstream f(mixed?"mixed-input.txt":"tower-input.txt");ofstream out(argv[3]);int ng,nr;f>>ng>>nr;
 vector<int> values(ng);for(int r=0;r<(mixed?7:5);r++)for(int j=0,v;j<ng;j++){f>>v;if(r==rank)values[j]=v;}
 int skip=-1;if(mixed||rank)skip=find_if(values.begin(),values.end(),[](int a){return a!=0;})-values.begin();
 int width=(ng-bool(rank||mixed))*((rank||mixed)?2:1);
 Action t{width,1,ng,bool(rank),vector<Edge>(ng*2)};
 for(int j=0,c=0;j<ng;j++){auto& h=t.edge(0,j,false);h={0,values[j],vector<Z>(width)};if(j!=skip){h.a[c]=1;c+=((rank||mixed)?2:1);}}
 setinv(t);out<<width<<' '<<(rank+(mixed?5:0))<<'\n';
 auto emit=[&](const Edge& h){assert(h.e==0);for(auto v:h.a)out<<v<<' ';out<<'\n';};
 for(int i=0;i<nr;i++){auto w=word(f);if(i<700)emit(walk(t,0,w));}
 for(int step=6;step>=1;step--){
  int index,g;f>>index>>g;auto bound=maximum(t);
  Action u{width,index*t.states,g,bool(rank),vector<Edge>(size_t(index)*t.states*g*2)};
  for(int i=0;i<index;i++)for(int j=0;j<g;j++){
   int dest;f>>dest;auto w=word(f);assert((__int128)8*(w.size()+1)*bound<LLONG_MAX);
   for(int s=0;s<t.states;s++){auto h=walk(t,s,w);h.dest+=dest*t.states;u.edge(i*t.states+s,j,false)=move(h);}
  }
  setinv(u);cerr<<"STAGE "<<step<<" SHEETS "<<u.states<<" BOUND "<<maximum(u)<<endl;t=move(u);
 }
 assert(t.states==5616 && t.gens==4);f>>nr;vector<vector<int>> rels;for(int i=0;i<nr;i++)rels.push_back(word(f));assert(f);
 mt19937 rng(567127);auto b=maximum(t);
 for(int i=0;i<samples;i++){int s=rng()%t.states;auto& w=rels[rng()%nr];assert((__int128)8*(w.size()+1)*b<LLONG_MAX);
  auto h=walk(t,s,w);assert(h.dest==s);emit(h);
 }
 cerr<<"FULL_RELATIONS "<<samples<<" ON "<<width<<" COORDINATES"<<endl;
}
