#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using Bytes = std::array<int, 256>;
constexpr int variables=40, monomials=821, words=(monomials+63)/64;
constexpr int maxPlanes=2159, witnessWords=(maxPlanes+63)/64;
using Poly=std::array<uint64_t,words>;
using Witness=std::array<uint64_t,witnessWords>;
int mul[256][256], powerTable[256][256];
const int qexps[]={6,36,66,96,136};
struct Plane { int a,b; std::array<uint64_t,256> forms{}; };
std::vector<Plane> planes;
int times(int a,int b){
  int p=0; while(b){ if(b&1)p^=a; b>>=1; a=(a<<1)^((a&128)?0x11b:0); } return p;
}
void init(){
  for(int a=0;a<256;a++)for(int b=0;b<256;b++)mul[a][b]=times(a,b);
  for(int x=0;x<256;x++){ int t=1; for(int e=0;e<256;e++){powerTable[e][x]=t;t=mul[t][x];} }
  if(powerTable[85][3]==1||powerTable[51][3]==1||powerTable[15][3]==1)throw 1;
  for(int a=1;a<256;a++) for(int b=a+1;b<256;b++){
    if((a^b)<=b)continue;
    bool least=true;
    for(int i=1;i<5;i++){
      int h=powerTable[i*51][3]; std::array<int,3> v={mul[a][h],mul[b][h],mul[a^b][h]};
      std::sort(v.begin(),v.end()); if(v[0]<a || (v[0]==a&&v[1]<b))least=false;
    }
    if(!least)continue;
    Plane p{};p.a=a;p.b=b;
    for(int j=0;j<5;j++){
      const int *q=powerTable[qexps[j]]; int k=q[a]^q[b]^q[a^b];
      for(int i=0;i<8;i++) for(int n=1;n<256;n++)
        if(std::popcount((unsigned)(n&mul[k][1<<i]))%2) p.forms[n]|=1ULL<<(j*8+i);
    }
    planes.push_back(p);
  }
  if(planes.size()!=maxPlanes)throw 2;
}
// Coefficients are ordered as 1, the 40 linear monomials, then the 780
// square-free products in lexicographic order. The diagonal reduces via z_i²=z_i.
Poly product(uint64_t A,int ca,uint64_t B,int cb){
  Poly p{}; p[0]=(ca&cb)|(((A&B)^(ca?B:0)^(cb?A:0))<<1);
  int pos=41;
  for(int i=0;i<39;i++){
    auto bits=(((A>>i&1)?B:0)^((B>>i&1)?A:0))>>(i+1);
    int word=pos/64, shift=pos%64;
    p[word]^=bits<<shift;
    if(shift&&word+1<words) p[word+1]^=bits>>(64-shift);
    pos+=39-i;
  }
  return p;
}
struct Pivot{Poly eq{};Witness w{};};
void axpy(Poly &a,const Poly&b){for(int j=0;j<words;j++)a[j]^=b[j];}
void axpy(Witness &a,const Witness&b){for(int j=0;j<witnessWords;j++)a[j]^=b[j];}
struct Outcome{int rank=0,seen=0;std::vector<int> cert;};
Outcome test(const Bytes &lut){
  std::vector<Pivot> piv(monomials);Outcome o;
  for(int i=0;i<maxPlanes;i++){
    const auto &p=planes[i];int a=p.a,b=p.b;
    auto sec=[&](int x){ return lut[x]^lut[x^a]^lut[x^b]^lut[x^a^b];};
    int v=sec(0); std::array<int,8> base{};
    for(int j=0;j<8;j++){
      int t=sec(1<<j)^v; while(t){int k=std::bit_width((unsigned)t)-1;
        if(!base[k]){base[k]=t;break;} t^=base[k];}
    }
    // Rank six makes membership in this derivative image a quadratic Boolean
    // predicate, the product of the two affine normal equations.
    if(std::count(base.begin(),base.end(),0)!=2)continue;
    int normals[2]={}, count=0;
    for(int n=1;n<256&&count<2;n++){
      bool ok=true;for(int u:base)if(std::popcount((unsigned)(n&u))%2){ok=false;break;}
      if(ok)normals[count++]=n;
    }
    if(count!=2)throw 3;
    Poly eq=product(p.forms[normals[0]],1^(std::popcount((unsigned)(v&normals[0]))&1),
                    p.forms[normals[1]],1^(std::popcount((unsigned)(v&normals[1]))&1));
    Witness w{};w[i/64]|=1ULL<<(i%64);o.seen++;
    for(int j=words-1;j>=0;j--)while(eq[j]){
      int k=j*64+std::bit_width(eq[j])-1;
      if(k==0){
        // The pivot is the constant polynomial 1. The recorded row combination
        // is a certificate for every choice of all forty quadratic parameters.
        for(int j2=0;j2<maxPlanes;j2++)if((w[j2/64]>>(j2%64))&1)
          o.cert.push_back(planes[j2].a*256+planes[j2].b);
        return o;
      }
      auto &pv=piv[k];
      if(!pv.eq[k/64]){pv.eq=eq;pv.w=w;o.rank++;goto nextplane;}
      axpy(eq,pv.eq);axpy(w,pv.w);
    }
    nextplane:;
  } return o;
}
int main(int argc,char**argv){
  if(argc==5 && std::string(argv[1])=="--block"){
    init();std::ifstream src(argv[2]);std::ofstream ledger(argv[3]),proof(argv[4]);
    if(!src||!ledger||!proof)return 1;
    std::string header;std::getline(src,header);int id,size,sparse,a,b,c,d;
    ledger<<"root size seen rank witnesses\n";
    while(src>>id>>size>>sparse>>a>>b>>c>>d){
      Bytes lut{};for(int x=0;x<256;x++)lut[x]=mul[a][powerTable[21][x]]^mul[b][powerTable[81][x]]^mul[c][powerTable[76][x]]^mul[d][powerTable[196][x]];
      auto r=test(lut);ledger<<id<<' '<<size<<' '<<r.seen<<' '<<r.rank<<' '<<r.cert.size()<<'\n';
      if(!r.cert.empty()){proof<<id;for(int v:r.cert)proof<<' '<<v;proof<<'\n';}
    }
    return src.eof()?0:1;
  }
  if(argc!=3){std::cerr<<"usage: cubic_sieve ledger certificates\n";return 1;}
  init(); std::ofstream log(argv[1]),proof(argv[2]);if(!log||!proof)return 1;
  log<<"e f j orbit_mod covered phase rank plane_count witnesses\n";
  std::vector<int> exps;for(int d=1;d<255;d++)if(d%5==1&&std::popcount((unsigned)d)==3)exps.push_back(d);
  int finished=0,closed=0;
  for(int e:exps)for(int f:exps){
    if(f<e)continue;
    int g=f==e?1:std::gcd(255,f-e); std::set<int> used;
    for(int j=0;j<g;j++){
      if(used.contains(j))continue;
      int t=j,orb=0;do{used.insert(t);orb++;t=2*t%g;}while(t!=j);
      int c=powerTable[j][3];Bytes lut{};
      for(int x=0;x<256;x++)lut[x]=powerTable[e][x]^(f==e?0:mul[c][powerTable[f][x]]);
      auto r=test(lut);
      const bool done=!r.cert.empty();int covered=f==e?255:255*(255/g)*orb;
      log<<e<<' '<<(f==e?0:f)<<' '<<j<<' '<<g<<' '<<covered<<' '<<(done?"xor":"pending")<<' '<<r.rank<<' '<<r.seen<<' '<<r.cert.size()<<'\n';
      if(done){proof<<e<<' '<<(f==e?0:f)<<' '<<j;for(int w:r.cert)proof<<' '<<w;proof<<'\n';closed++;}
      finished++;
    }
    log.flush();proof.flush();
  }
  std::cout<<"representatives "<<finished<<" closed "<<closed<<" planes "<<planes.size()<<"\n";
}
