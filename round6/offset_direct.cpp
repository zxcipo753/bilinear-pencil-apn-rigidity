// Independent verification. Assign the sixteen offset values in truth-table order.
// Prune by the axis and swap displacements only; check full differential rows
// directly on every remaining 256-point graph.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <thread>
#include <vector>
using namespace std;
using Byte=uint8_t;
struct Constraint {Byte i,j,k,p;};
int dir[16][16],dirs[35][3],translateMask[16][65536];
const int order[]={0,1,2,4,8,3,5,6,7,9,10,12,11,13,14,15};
vector<Constraint> when[16];
void init(){
 int points=0;
 for(int a=1;a<16;a++)for(int b=a+1;b<16;b++)if(a==(min({a,b,a^b}))&&b<(a^b)){
  int vs[]={a,b,a^b};for(int j=0;j<3;j++)dirs[points][j]=vs[j];for(int u:vs)for(int v:vs)if(u!=v)dir[u][v]=points;points++;}
 if(points!=35)throw runtime_error("planes");
 for(int k=5;k<16;k++)for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)for(int c=b+1;c<k;c++)
  if((order[a]^order[b]^order[c])==order[k])when[k].push_back({Byte(order[a]),Byte(order[b]),Byte(order[c]),Byte(dir[order[a]^order[b]][order[a]^order[c]])});
 for(int v=0;v<16;v++)for(unsigned s=1;s<65536;s++)translateMask[v][s]=translateMask[v][s&(s-1)]|(1<<(v^countr_zero(s)));
}
struct Direct{
 Byte B[16][16]{},Q[16]{},out[256];unsigned allowed[35];
 uint64_t nodes=0,full=0,success=0; bool save=false; vector<pair<uint64_t,uint32_t>> conflicts;
 bool testGraph(){
  for(int i=0;i<256;i++){int x=i>>4,y=i&15;out[i]=((B[x][y]^Q[x])<<4)|(B[y][x]^Q[y]);}
  for(int h=1;h<256;h++){array<uint64_t,4> seen{};uint8_t first[256]{};for(int i=0;i<256;i++)if(i<(i^h)){
    int v=out[i]^out[i^h];if(seen[v/64]>>(v%64)&1){if(save){uint64_t packed=0;for(int j=0;j<16;j++)packed|=uint64_t(Q[j])<<(4*j);conflicts.emplace_back(packed,unsigned(h+(i<<8)+(unsigned(first[v])<<16)));}return false;}first[v]=i;seen[v/64]|=1ULL<<(v%64);}}
  return true;
 }
 void prepare(uint64_t code){
  nodes=full=success=0;conflicts.clear();
  for(int i=0;i<16;i++)for(int j=0;j<16;j++){
   int v=0;for(int r=0;r<4;r++)for(int k=0;k<4;k++)if((i>>r&1)&&(j>>k&1))v^=(code>>(16*r+4*k))&15;B[i][j]=v;
  }
  int c[16]{},t[16]{};
  for(int a=1;a<16;a++){int k=0;for(int b=1;b<16;b++)if(!B[b][a]){if(k)throw runtime_error("kernel");k=b;}
   if(!k||!B[a][k])throw runtime_error("illegal pencil");c[a]=B[a][k];t[a]=B[a][a];}
  for(int p=0;p<35;p++){auto [x,y,z]=dirs[p];int polar=t[x]^t[y]^t[z];
   auto bad=1U|(1U<<c[x])|(1U<<c[y])|(1U<<c[z])|(1U<<polar)|(1U<<(polar^t[x]))|(1U<<(polar^t[y]))|(1U<<(polar^t[z]));
   allowed[p]=65535U^bad;}
 }
 void search(int k){
  nodes++;
  if(k==16){full++;success+=testGraph();return;}
  unsigned mask=65535;
  for(auto [a,b,c,p]:when[k]){mask&=translateMask[Q[a]^Q[b]^Q[c]][allowed[p]];if(!mask)return;}
  for(;mask;mask&=mask-1){Q[order[k]]=countr_zero(mask);search(k+1);}
 }
};
int main(int argc,char**argv){
 if(argc!=4&&argc!=6)return 1;init();ifstream in(argc==4?"pencil/usable.bin":argv[4],ios::binary);ofstream cert;if(argc==6)cert.open(argv[5]);vector<uint64_t> cases;uint64_t v;while(in.read((char*)&v,8))cases.push_back(v);
 int lo=stoi(argv[1]),hi=min(int(cases.size()),stoi(argv[2]));atomic<int>next=lo;mutex lock;long long count=0,leaves=0,ok=0;
 auto worker=[&]{Direct d;d.save=argc==6;for(;;){int i=next.fetch_add(32);if(i>=hi)break;long long n=0,f=0,s=0;
  for(int j=i;j<min(hi,i+32);j++){d.prepare(cases[j]);d.search(5);n+=d.nodes;f+=d.full;s+=d.success;if(d.success)throw runtime_error("APN hit");if(d.save){lock_guard hold(lock);for(auto [q,w]:d.conflicts)cert<<j<<' '<<cases[j]<<' '<<q<<' '<<w<<'\n';}}
  lock_guard guard(lock);count+=n;leaves+=f;ok+=s;cout<<i<<' '<<min(hi,i+32)<<' '<<n<<' '<<f<<' '<<s<<'\n';}};
 vector<thread> thr;for(int j=0;j<stoi(argv[3]);j++)thr.emplace_back(worker);for(auto&t:thr)t.join();
 cerr<<hi-lo<<" representatives "<<count<<" nodes "<<leaves<<" offsets passing unary tests "<<ok<<" APN\n";
}
