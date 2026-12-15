#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
struct Edge { int d,e,v; };
const int mult[3][4]={{0,1,2,3},{0,2,3,1},{0,3,1,2}};
Edge product(Edge a,Edge b){return {b.d,(a.e+b.e)%3,a.v^mult[a.e][b.v]};}
struct Action{
 int ns,ng;vector<Edge> e;
 Edge& at(int s,int j,int a){return e[(j*2+a)*ns+s];}
 Edge follow(int s,const vector<int>&w){
  Edge h{s,0,0};for(int a:w)h=product(h,at(h.d,abs(a)-1,a<0));return h;
 }
 void invert(){
  for(int s=0;s<ns;s++)for(int j=0;j<ng;j++){
   auto h=at(s,j,0);int be=(3-h.e)%3;at(h.d,j,1)={s,be,mult[be][h.v]};
  }
 }
};
vector<int> word(istream& f){int l;f>>l;assert(l>=0);vector<int>w(l);for(int&x:w)f>>x;return w;}
int main(int argc,char**argv){
 assert(argc==2);int j0=atoi(argv[1]);assert(j0==0||j0==1);
 ifstream f("mixed-input.txt"),coord("witness-"+to_string(j0)+".txt"), lifts("stage-words.txt");
 int ng,nr;f>>ng>>nr;vector<int> e(ng);for(int r=0;r<7;r++)for(int j=0,z;j<ng;j++){f>>z;if(r==j0)e[j]=z;}
 int skip=find_if(e.begin(),e.end(),[](int z){return z!=0;})-e.begin();bool nz=false;
 Action t{1,ng,vector<Edge>(2*ng)};
 for(int j=0;j<ng;j++){int z=0;if(j!=skip)coord>>z;assert(z>=0&&z<4);nz|=bool(z);t.at(0,j,0)={0,e[j],z};}assert(nz&&coord);t.invert();
 for(int i=0;i<nr;i++){auto w=word(f);auto h=t.follow(0,w);assert(h.d==0&&h.e==0&&h.v==0);}
 for(int step=6;step>=1;step--){
  int index,g;f>>index>>g;Action u{index*t.ns,g,vector<Edge>(index*t.ns*g*2)};
  for(int i=0;i<index;i++)for(int j=0;j<g;j++){int d;f>>d;auto w=word(f);
   for(int s=0;s<t.ns;s++){auto h=t.follow(s,w);h.d+=d*t.ns;u.at(i*t.ns+s,j,0)=h;}
  }u.invert();
  int n;lifts>>n;assert(n==t.ng);
  for(int j=0;j<n;j++){auto w=word(lifts);for(int s=0;s<t.ns;s++){
   auto h=u.follow(s,w),k=t.at(s,j,0);assert(h.d==k.d&&h.e==k.e&&h.v==k.v);
  }} t=move(u);
 }
 assert(t.ns==5616);f>>nr;vector<vector<int>> rels;for(int i=0;i<nr;i++)rels.push_back(word(f));assert(f&&lifts);
 // Evaluate a word on all cosets simultaneously. Generator arrays are contiguous.
 vector<unsigned> h(t.ns),dest(t.ns);vector<unsigned> gen[8];
 for(int j=0;j<4;j++)for(int neg=0;neg<2;neg++){
  for(int s=0;s<t.ns;s++){auto a=t.at(s,j,neg);gen[j*2+neg].push_back((a.d<<4)|(a.e<<2)|a.v);}
 }
 unsigned table[16][16]={};for(unsigned a=0;a<12;a++)for(unsigned b=0;b<12;b++)
  table[a][b]=((((a>>2)+(b>>2))%3)<<2)|((a&3)^mult[a>>2][b&3]);
 for(auto&w:rels){
  for(int s=0;s<t.ns;s++)h[s]=unsigned(s)<<4;
  for(int a:w){auto& g=gen[2*(abs(a)-1)+(a<0)];
   for(int s=0;s<t.ns;s++){auto v=h[s],b=g[v>>4];h[s]=(b&~15u)|table[v&15][b&15];}
  }
  for(int s=0;s<t.ns;s++){if(h[s]!=(unsigned(s)<<4)){cout<<"FAILED "<<j0<<" "<<(&w-&rels[0])<<" "<<s<<" "<<(h[s]&15)<<endl;return 2;}}
 }
 cout<<"VERIFIED_NONZERO "<<j0<<" "<<nr<<" "<<t.ns<<" "<<size_t(nr)*t.ns<<" RELATOR_LIFTS, ALL GENERATOR MAPS"<<endl;
}
