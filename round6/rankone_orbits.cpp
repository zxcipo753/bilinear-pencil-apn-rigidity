// Direct classification of every projective septic. This uses evaluations at eight
// input directions as coordinates and never uses conjugacy classes from Burnside.
#define main six_checker_unused
#include "six_orbit_audit.cpp"
#undef main
#include <unordered_map>
using V32=uint32_t;
struct Transform{int a,b,c,d,f;array<Byte,17> dst{},fac{};};
using Smap=array<uint16_t,16>;
struct Tot{long long low=0,lines=0,rest=0;};
int rayIndex[256],rayFactor[256],offset[9],J8[8][8],inverse[16];uint32_t sizes[8];
uint8_t eval[17][8],valsLo[17][4][256];
vector<Transform> projective;vector<int> lineReps;vector<int> normals(65536);
vector<uint64_t> seen;
int kmul(int a,int b){return co[mul[K[a]][K[b]]];}
int inv16(int x){return co[pw[254][K[x]]];}
uint32_t times(int s,uint32_t v){return scalar[s][v&65535]|(uint32_t(scalar[s][v>>16])<<16);}
uint32_t flag(uint32_t v){int p=(31-countl_zero(v))/4;int k=v>>(4*p);return offset[p]+(times(inverse[k],v)&((uint32_t(1)<<(4*p))-1));}
uint32_t unpack(int v){int p=7;while(v<offset[p])p--;return (uint32_t(1)<<(4*p))+(v-offset[p]);}
void values(uint32_t v,array<int,17>&ys){for(int y=0;y<17;y++)ys[y]=valsLo[y][0][v&255]^valsLo[y][1][v>>8&255]^valsLo[y][2][v>>16&255]^valsLo[y][3][v>>24];}
int transformX(Transform const&g,int x,int t=1){int u=pw[1<<g.f][K[co[x]%16]],v=pw[1<<g.f][K[co[x]>>4]];
 return mul[K[t]][emb[(co[mul[K[g.a]][u]^mul[K[g.c]][v]])+16*co[mul[K[g.b]][u]^mul[K[g.d]][v]]]];}
Transform getG(int a,int b,int c,int d,int f){Transform g{a,b,c,d,f};int inv=f?1<<(8-f):1;
 for(int j=0;j<17;j++){int x=transformX(g,rootRay(j));g.dst[j]=rayIndex[x];g.fac[j]=co[pw[inv][pw[11][K[rayFactor[x]]]]];}return g;}
int applyRay(Transform const&g,int i,array<int,17>const&H){
 int inv=g.f?1<<(8-g.f):1;return kmul(g.fac[i],co[pw[inv][K[H[g.dst[i]]]]]);}
struct Quick{array<array<uint32_t,256>,4> t{};Quick(Transform const&g){array<int,17> y;for(int b=0;b<4;b++)for(unsigned z=0;z<256;z++){
  values(z<<(8*b),y);for(int i=0;i<8;i++)t[b][z]|=uint32_t(applyRay(g,i,y))<<(4*i);}}
 uint32_t operator()(uint32_t z) const{return t[0][z&255]^t[1][z>>8&255]^t[2][z>>16&255]^t[3][z>>24];}};
void setupAll(){
 for(int i=0;i<256;i++)for(int j=0;j<256;j++)mul[i][j]=poly(i,j);
 for(int i=0;i<256;i++){pw[0][i]=1;for(int j=1;j<256;j++)pw[j][i]=mul[pw[j-1][i]][i];}
 int n=0;for(int i=0;i<256;i++)if(pw[16][i]==i)K[n++]=i;
 for(int i=0;i<256;i++){emb[i]=K[i%16]^mul[2][K[i/16]];co[emb[i]]=i;}
 for(int i=1;i<16;i++)inverse[i]=inv16(i);
 for(int j=0;j<17;j++)for(int k=1;k<16;k++){int x=mul[rootRay(j)][K[k]];rayIndex[x]=j;rayFactor[x]=k;}
 for(int k=0;k<16;k++)for(int i=0;i<65536;i++){int z=0;for(int j=0;j<4;j++)z|=kmul(k,(i>>(4*j))&15)<<(4*j);scalar[k][i]=z;}
 // Interpolate the square (a true degree-seven polynomial) at t=K[0..7].
 for(int r=0;r<17;r++)for(int j=0;j<8;j++){
  int acc=1;for(int h=0;h<8;h++)if(h!=j){int den=inv16(j^h);acc=kmul(acc,r==16?den:kmul(den,r^h));}
  eval[r][j]=co[pw[8][K[acc]]];
 }
 for(int i=0;i<17;i++)for(int b=0;b<4;b++)for(int z=0;z<256;z++)valsLo[i][b][z]=kmul(eval[i][2*b],z%16)^kmul(eval[i][2*b+1],z/16);
 for(int i=0;i<8;i++){sizes[i]=1u<<(4*i);offset[i+1]=offset[i]+sizes[i];}
 for(int f=0;f<4;f++)for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int c=0;c<16;c++)for(int d=0;d<16;d++)
  if((a?a:b?b:c?c:d)==1&&kmul(a,d)!=kmul(b,c))projective.push_back(getG(a,b,c,d,f));
 require(projective.size()==16320);seen.resize((offset[8]+63)/64);
 for(int x=1;x<65536;x++){int j=countr_zero(unsigned(x))/4;normals[x]=scalar[inverse[(x>>(4*j))&15]][x];if(normals[x]==x)lineReps.push_back(x);}
}
map<pair<int,int>,Smap> rawOps;map<Smap,Tot> cache;
const Smap& op(int gid,int t){auto key=make_pair(gid,t);auto [it,unseen]=rawOps.try_emplace(key);if(!unseen)return it->second;
 auto const&g=projective[gid];int inv=g.f?1<<(8-g.f):1;int sx[256];for(int x=0;x<256;x++)sx[x]=transformX(g,x,t);
 for(int i=0;i<16;i++){int p=0,q=0;for(int x=1;x<256;x++){
  int z=mul[emb[1<<(i%8)]][pw[i<8?21:76][sx[x]]];int y=pw[inv][z^pw[16][z]];p^=mul[y][pw[234][x]];q^=mul[y][pw[179][x]];}
  it->second[i]=co[p]|(co[q]<<8);}
 return it->second;}
Tot fixed(Smap const&g){auto [it,ins]=cache.try_emplace(g);if(!ins)return it->second;
 array<int,65536> action{},in{};int kernel=0;
 for(int v=0;v<65536;v++){if(v)action[v]=action[v&(v-1)]^g[countr_zero(unsigned(v))];int d=action[v]^v;in[d]=1;kernel+=!d;}
 long long n=0,f=0;for(int l:lineReps)if(normals[action[l]]==l){n++;int inter=0;for(int c=0;c<16;c++)inter+=in[scalar[c][l]];require((kernel*inter)%16==0);f+=kernel*inter/16;}
 return it->second={kernel,n,f-n};}
int main(){
 setupAll();int primitive=1;while(pw[3][K[primitive]]==1||pw[5][K[primitive]]==1)primitive++;
 vector<Quick> gens;for(auto g:{getG(0,1,1,0,0),getG(1,0,1,1,0),getG(primitive,0,0,1,0),getG(1,0,0,1,1)})gens.emplace_back(g);
 long long hist[8][5]{};ofstream forms("rankone/forms.tsv"),ops("rankone/stabilizer_ops.tsv");vector<int> queue;
 for(int start=0;start<offset[8];start++)if(!(seen[start/64]>>(start%64)&1)){
  uint32_t h=unpack(start);array<int,17> y;values(h,y);int z=count(y.begin(),y.end(),0);require(z<8);
  int pivot=0;while(!y[pivot])pivot++;
  seen[start/64]|=1ULL<<(start%64);queue.clear();queue.push_back(start);
  for(size_t j=0;j<queue.size();j++){auto v=unpack(queue[j]);for(auto const&g:gens){int k=flag(g(v));uint64_t mask=1ULL<<(k%64);if(!(seen[k/64]&mask)){seen[k/64]|=mask;queue.push_back(k);}}}
  int count=0;long long low=0,lines=0,rank2=0;vector<Smap> used;
  for(int j=0;j<int(projective.size());j++){auto&g=projective[j];auto yp=applyRay(g,pivot,y);if(!yp)continue;
   int a=kmul(yp,inverse[y[pivot]]);bool same=true;for(int i=0;i<8&&same;i++)same=applyRay(g,i,y)==kmul(a,y[i]);if(!same)continue;
   for(int t=1;t<16;t++){int inv=g.f?1<<(8-g.f):1;int factor=inv16(kmul(a,co[pw[inv][pw[11][K[t]]]]));
    Smap e=op(j,t);for(auto&u:e)u=scalar[factor][u];auto f=fixed(e);count++;low+=f.low;lines+=f.lines;rank2+=f.rest;
    if(find(used.begin(),used.end(),e)==used.end())used.push_back(e);}
  }
  require(queue.size()*count==244800&&low%count==0&&lines%count==0&&rank2%count==0);
  hist[z][0]++;hist[z][1]+=low/count;hist[z][2]+=lines/count;hist[z][3]+=rank2/count;hist[z][4]+=queue.size();
  int cfs[8]={};for(int x=1;x<256;x++){int v=mul[pw[11][K[rayFactor[x]]]][K[y[rayIndex[x]]]];for(int i=0;i<8;i++)cfs[i]^=mul[v][pw[255-J[i]][x]];}
  forms<<start<<' '<<z<<' '<<queue.size()<<' '<<count<<' '<<lines/count;for(int c:cfs)forms<<' '<<c;forms<<'\n';
  {ops<<start<<' '<<used.size()<<'\n';for(auto const&e:used){for(int i=0;i<16;i++)ops<<e[i]<<(i==15?'\n':' ');}}
 }
 long long size=0;for(int z=0;z<8;z++){cout<<z;for(auto v:hist[z])cout<<' '<<v;cout<<endl;size+=hist[z][4];}
 require(size==286331153);cout<<"projective septics "<<size<<" computed normalized operations "<<cache.size()<<endl;
}
