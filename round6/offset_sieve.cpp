#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;
using Mask=uint16_t;
int plane[16][16],labels[16],forms[140],dirs[140];
struct Rel{uint8_t p,t,a,b,c,d;};vector<Rel> relations;
void setup(){
 int n=0;for(int a=0;a<16;a++)for(int b=0;b<16;b++)plane[a][b]=35;
 for(int a=1;a<16;a++)for(int b=a+1;b<16;b++)if(b<(a^b)){
  int v[]={a,b,a^b};for(int c:v)for(int d:v)if(c!=d)plane[c][d]=n;n++;
 }
 int count=0;for(int u=0;u<256;u++)for(int v=u+1;v<256;v++)if(v<(u^v)){
  int a=u>>4,b=u&15,c=v>>4,d=v&15;
  relations.push_back({uint8_t(plane[a][c]),uint8_t(plane[b][d]),uint8_t(a),uint8_t(b),uint8_t(c),uint8_t(d)});
 }
 for(int x=1,j=0;x<16;x++)if(!has_single_bit(unsigned(x)))labels[x]=1<<j++;
 for(int a=1;a<16;a++)for(int b=a+1;b<16;b++)if(b<(a^b)){
  for(int x=0;x<16;x++)if(x<(x^a)&&x<(x^b)&&x<(x^a^b)){
   forms[count]=labels[x]^labels[x^a]^labels[x^b]^labels[x^a^b];
   dirs[count++]=plane[a][b];
  }
 }
 if(n!=35||count!=140||relations.size()!=10795)throw runtime_error("direction inventory");
}
int apply(uint16_t m,int x){int v=0;for(;x;x&=x-1)v^=m>>(4*countr_zero(unsigned(x)))&15;return v;}
struct State{
 alignas(16) Mask dom[36],used[36];
};
struct Unit{uint16_t low;uint8_t p;};
struct Solver{
 Mask forbidden[35][16][36];vector<Unit> level[11];int assigned[2048];uint16_t basis[11];
 int B[16][16];uint64_t nodes=0,leaves=0;unsigned long long hash=0;int proofDepth=11;
 bool prepare(uint64_t code,State&s){
  fill(&forbidden[0][0][0],&forbidden[0][0][0]+35*16*36,0);
  fill(s.dom,s.dom+36,65535);fill(s.used,s.used+36,0);
  for(int x=0;x<16;x++){uint16_t m=0;for(int j=0;j<4;j++)if(x>>j&1)m^=code>>(16*j);
   for(int y=0;y<16;y++)B[x][y]=apply(m,y);}
  // An unordered relation is inserted at its lower-indexed direction, with its transpose below.
  for(const auto&r:relations){
   int p=r.p,t=r.t;
   int u=B[r.a][r.d]^B[r.c][r.b], v=B[r.b][r.c]^B[r.d][r.a];
   if(p==35&&t==35){if((u|v)==0)return false;continue;}
   if(p==35){if(!u)s.dom[t]&=~(1<<v);continue;}
   if(t==35){if(!v)s.dom[p]&=~(1<<u);continue;}
   if(p==t&&u==v){s.dom[p]&=~(1<<u);continue;}
   forbidden[p][u][t]|=1<<v;forbidden[t][v][p]|=1<<u;
  }
  for(int p=0;p<35;p++)if(!s.dom[p])return false;
  // Choose a binary basis of affine plane sums. Once one sum is assigned,
  // every form in its coset of the old span becomes known at the same time.
  array<int,2048> reduced{},coord{};for(int i=0;i<2048;i++)reduced[i]=i;
  for(int k=0;k<11;k++){
   array<int,2048> score{};
   for(int j=0;j<140;j++)if(reduced[forms[j]])score[reduced[forms[j]]]+=24-popcount(s.dom[dirs[j]]);
   auto it=max_element(score.begin(),score.end());int best=it-score.begin();
   if(*it==0)throw runtime_error("dependent forms");
   level[k].clear();basis[k]=best;
   for(int j=0;j<140;j++)if(reduced[forms[j]]==best)level[k].push_back({(uint16_t)coord[forms[j]],(uint8_t)dirs[j]});
   int pivot=bit_width(unsigned(best))-1;
   for(int j=0;j<2048;j++)if(reduced[j]>>pivot&1){reduced[j]^=best;coord[j]^=1<<k;}
  }
  assigned[0]=0;return true;
 }
 static unsigned shifted(unsigned mask,int t){
  if(t&1)mask=(mask&0xaaaa)>>1|(mask&0x5555)<<1;
  if(t&2)mask=(mask&0xcccc)>>2|(mask&0x3333)<<2;
  if(t&4)mask=(mask&0xf0f0)>>4|(mask&0x0f0f)<<4;
  if(t&8)mask=(mask>>8)|((mask&255)<<8);
  return mask;
 }
 bool put(State&n,int p,int v) const{
  Mask b=1<<v;if(!(n.dom[p]&b))return false;
  if(n.used[p]&b)return true;
  n.used[p]|=b;
  // Each direction always attains at least one value.
  for(int i=0;i<35;i++)if((n.used[i]&forbidden[p][v][i])||
        !(n.dom[i]&=~forbidden[p][v][i]))return false;
  return true;
 }
 void dfs(int k,State const&s){
  nodes++;
  if(k==11){leaves++;return;}
  unsigned options=65535;
  for(auto [low,p]:level[k]){options&=shifted(s.dom[p],assigned[low]);if(!options)return;}
  for(int bits=options;bits;bits&=bits-1){
   int v=countr_zero(unsigned(bits));State n=s;bool good=true;
   for(auto [low,p]:level[k])if(!put(n,p,v^assigned[low])){good=false;break;}
   if(!good)continue;
   for(int i=0;i<(1<<k);i++)assigned[(1<<k)+i]=v^assigned[i];
   dfs(k+1,n);
  }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;setup();ifstream f("pencil/usable.bin",ios::binary);vector<uint64_t> list;uint64_t v;while(f.read((char*)&v,8))list.push_back(v);
 int first=stoi(argv[1]),end=min(int(list.size()),stoi(argv[2])),threads=stoi(argv[3]);
 atomic<int> next=first;mutex mu;long long total=0,survivors=0;auto begin=chrono::steady_clock::now();
 auto worker=[&]{
  Solver s;for(;;){int start=next.fetch_add(128);if(start>=end)break;uint64_t m=0,w=0;
   for(int i=start;i<min(end,start+128);i++){State st;s.nodes=s.leaves=0;if(s.prepare(list[i],st))s.dfs(0,st);m+=s.nodes;w+=s.leaves;
    if(s.leaves){lock_guard lock(mu);cout<<"surviving "<<i<<' '<<list[i]<<' '<<s.leaves<<endl;}}
   lock_guard lock(mu);total+=m;survivors+=w;cout<<start<<' '<<min(end,start+128)<<' '<<m<<' '<<w<<' '<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
  }
 };
 vector<thread> pool;for(int i=0;i<threads;i++)pool.emplace_back(worker);for(auto&t:pool)t.join();cerr<<end-first<<" pencils nodes "<<total<<" surviving offsets "<<survivors<<'\n';
}
