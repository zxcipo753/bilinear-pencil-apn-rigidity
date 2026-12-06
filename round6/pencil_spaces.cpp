// Enumerate the normal vectors of the fifteen right-evaluation hyperplanes.
// A fixed hyperplane of input labels gives a small exact augmentation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using namespace std;
using U16=uint16_t; using U32=uint32_t;
int dot(int x,int y){return popcount(unsigned(x&y))&1;}
int image(int M,int x){int out=0;while(x){int i=countr_zero(unsigned(x));out^=M>>(4*i)&15;x&=x-1;}return out;}
struct Lin {array<uint8_t,16> p{},d{};};
vector<Lin> planeGroup;
unordered_set<U32> covered;
int normal[16],word[16],normTensor[16][16];
map<int,long long> dimensions,feasible,localFeasible,subcounts;
long long prefixMass=0,prefixOrbits=0,matchingCount=0;
ofstream output, prefixFile;
struct Basis{
 array<int,16>b{};int rank=0;
 bool add(int x){while(x){int k=bit_width(unsigned(x))-1;if(b[k])x^=b[k];else{b[k]=x;rank++;return true;}}return false;}
};
vector<int> nullspace(Basis const&e){
 vector<int> elems{0};
 for(int free=0;free<16;free++)if(!e.b[free]){
  int v=1<<free;for(int j=0;j<16;j++)if(e.b[j]&&dot(e.b[j],v))v^=1<<j;
  auto n=elems.size();for(unsigned j=0;j<n;j++)elems.push_back(v^elems[j]);
 }
 return elems;
}
vector<vector<int>> subs[8][5];
void makeSubs(int n,int r,int nxt,vector<int> piv,vector<int> rows){
 if(int(piv.size())==r){
  vector<int> free;
  for(int i=0;i<r;i++)for(int b=piv[i]+1;b<n;b++)if(find(piv.begin(),piv.end(),b)==piv.end())free.push_back(8*i+b);
  for(int mask=0;mask<1<<free.size();mask++){auto v=rows;for(int i=0;i<int(free.size());i++)if(mask>>i&1)v[free[i]/8]^=1<<(free[i]%8);subs[n][r].push_back(v);}
  return;
 }
 for(int j=nxt;j<n;j++){auto a=piv,b=rows;a.push_back(j);b.push_back(1<<j);makeSubs(n,r,j+1,a,b);}
}
void endMatching(long long weight,Basis const&e){
 int d=16-e.rank;dimensions[d]+=weight;matchingCount+=weight;
 if(d<3)return;auto E=nullspace(e);
 for(int a=1;a<16;a++){Basis val;for(int j=0;j<d;j++)val.add(image(E[1<<j],a));if(val.rank!=3)return;}
 feasible[d]+=weight;localFeasible[d]++;
 if(d>7)throw runtime_error("unexpected dimension");
 for(int r=3;r<=min(d,4);r++)for(auto const&sub:subs[d][r]){
  bool good=true;array<int,4> rows{};for(int i=0;i<r;i++)rows[i]=E[sub[i]];
  for(int a=1;a<16&&good;a++){Basis val;for(int i=0;i<r;i++)val.add(image(rows[i],a));good=val.rank==3;}
  if(!good)continue;
  subcounts[r]+=weight;
  output<<weight<<' '<<r;for(int i=0;i<r;i++)output<<' '<<rows[i];output<<'\n';
 }
}
void tail(int a,int used,long long weight,Basis const&e){
 if(a==16){endMatching(weight,e);return;}
 for(int l=1;l<16;l++)if(!(used>>l&1)&&dot(a,l)){
  auto v=e;v.add(normTensor[a][l]);tail(a+1,used|(1<<l),weight,v);
 }
}
void front(int a,int used,U32 packed,Basis const&e){
 if(a==8){
  prefixMass++;
  if(covered.contains(packed))return;
  long long weight=0;
  for(auto const&g:planeGroup){
   U32 k=0;for(int j=1;j<8;j++)k|=U32(g.d[normal[j]])<<(4*(g.p[j]-1));
   weight+=covered.insert(k).second;
  }
  if(!weight)throw runtime_error("partial orbit");prefixOrbits++;prefixFile<<packed<<' '<<weight<<'\n';
  tail(8,used,weight,e);return;
 }
 for(int l=1;l<16;l++)if(!(used>>l&1)&&dot(a,l)){
  normal[a]=l;auto v=e;v.add(normTensor[a][l]);front(a+1,used|(1<<l),packed|(U32(l)<<(4*(a-1))),v);
 }
}
int main(){
 for(int a=1;a<16;a++)for(int l=1;l<16;l++){int v=0;for(int j=0;j<4;j++)if(a>>j&1)v|=l<<(4*j);normTensor[a][l]=v;}
 for(int m=0;m<65536;m++){Lin g;bool used[16]={};int n=0;
  for(int i=0;i<16;i++){g.p[i]=image(m,i);if(!used[g.p[i]]){used[g.p[i]]=true;n++;}}
  if(n!=16||g.p[1]>=8||g.p[2]>=8||g.p[4]>=8)continue;
  for(int l=0;l<16;l++)for(int k=0;k<16;k++){bool ok=true;for(int i:{1,2,4,8})ok&=dot(l,i)==dot(k,g.p[i]);if(ok)g.d[l]=k;}
  planeGroup.push_back(g);
 }
 if(planeGroup.size()!=1344)throw runtime_error("hyperplane stabilizer");
 for(int n=3;n<=7;n++)for(int r=3;r<=min(n,4);r++)makeSubs(n,r,0,{},{});
 output.open("pencil/spaces.txt");prefixFile.open("pencil/prefixes.txt");Basis z;front(1,0,0,z);
 if(covered.size()!=prefixMass)throw runtime_error("prefix coverage");
 cout<<"hyperplane partials "<<prefixMass<<" orbits "<<prefixOrbits<<" perfect matchings "<<matchingCount<<'\n';
 for(auto [k,n]:dimensions)cout<<"ambient dimension "<<k<<" count "<<n<<" all-ranks-three "<<feasible[k]<<" prefix-reduced "<<localFeasible[k]<<'\n';
 for(auto [k,n]:subcounts)cout<<"pencil spaces dimension "<<k<<" labelled subspaces "<<n<<'\n';
}
