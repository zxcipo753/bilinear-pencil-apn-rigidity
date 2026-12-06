#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
int mult[256][256],pw[255][256],partner36[256];
int product(int a,int b){unsigned p=0;for(;b;b>>=1,a=(a<<1)^((a&128)?0x11b:0))if(b&1)p^=a;return p;}
constexpr int deg[]={6,36,66,96,136};
int moment(int mask, int i, int val){
  int bit=0;for(int x=0;x<256;x++){int y=pw[21][x]^mult[val][pw[deg[i]][x]];bit^=(y&mask)==mask;}return bit;
}
void init(){
  for(int x=0;x<256;x++)for(int y=0;y<256;y++)mult[x][y]=product(x,y);
  for(int x=0;x<256;x++){pw[0][x]=1;for(int k=1;k<255;k++)pw[k][x]=mult[x][pw[k-1][x]];}
  // In a product of three output bits only the cubic core and at most one
  // quadratic coefficient contribute to the parity over all 256 inputs.
  array<uint64_t,41> piv{};
  for(int m=1;m<256;m++)if(popcount((unsigned)m)==3){
    int c=moment(m,0,0);uint64_t eq=c;
    for(int i=0;i<5;i++)for(int j=0;j<8;j++)eq|=uint64_t(c^moment(m,i,1<<j))<<(1+8*i+j);
    while(eq){int k=bit_width(eq)-1;if(!piv[k]){piv[k]=eq;break;}eq^=piv[k];}
  }
  for(int k=0;k<=40;k++)if(bool(piv[k])!=(k>=9&&k<=16))throw 1;
  for(int a=0;a<256;a++){uint64_t v=1|(a<<1);
    for(int k=9;k<=16;k++)if(popcount(v&piv[k])&1)v|=1ULL<<k;
    partner36[a]=(v>>9)&255;
  }
}
using Bits=array<uint64_t,4>;
struct Condition{int a,b,k[5];array<Bits,256> block{};};
int main(int argc,char**argv){
  if(argc!=2)return 1;init();vector<Condition> cond;
  for(int a=1;a<256;a++)for(int b=a+1;b<256;b++){
    if((a^b)<=b)continue;
    // Use only the least representative under the multiplicative subgroup of order five.
    bool least=true;for(int j=1;j<5;j++){int h=pw[51*j][3];
      array<int,3> z{mult[h][a],mult[h][b],mult[h][a^b]};sort(z.begin(),z.end());
      if(z[0]<a||(z[0]==a&&z[1]<b))least=false;
    }
    if(!least)continue;
    Condition w{};w.a=a;w.b=b;
    for(int i=0;i<5;i++)w.k[i]=pw[deg[i]][a]^pw[deg[i]][b]^pw[deg[i]][a^b];
    array<bool,256> bad{};
    for(int x=0;x<256;x++)bad[pw[21][x]^pw[21][x^a]^pw[21][x^b]^pw[21][x^a^b]]=true;
    // block[y] stores all c96 values giving a collision after the other
    // coefficients have supplied four-point sum y.
    for(int y=0;y<256;y++)for(int z=0;z<256;z++)if(bad[y^mult[z][w.k[3]]])w.block[y][z/64]|=1ULL<<(z%64);
    cond.push_back(w);
  }
  ofstream out(argv[1]);if(!out)return 1;
  out<<"c136 pairs completions max_prefix survivors\n";
  for(int j=-1;j<5;j++){
    int s=j<0?0:pw[j][3];int maxPrefix=0;uint64_t survivors=0;
    for(int a=0;a<256;a++){
      vector<int> fixed(cond.size());for(size_t i=0;i<cond.size();i++){
        auto &w=cond[i];fixed[i]=mult[a][w.k[0]]^mult[partner36[a]][w.k[1]]^mult[s][w.k[4]];
      }
      for(int b=0;b<256;b++){
        Bits rem{~0ULL,~0ULL,~0ULL,~0ULL}; size_t i=0;
        while(i<cond.size()&&(rem[0]|rem[1]|rem[2]|rem[3])){
          auto &w=cond[i];const Bits &bad=w.block[fixed[i]^mult[b][w.k[2]]];i++;
          for(int z=0;z<4;z++)rem[z]&=~bad[z];
        }
        maxPrefix=max(maxPrefix,(int)i);for(auto u:rem)survivors+=popcount(u);
        if(rem[0]|rem[1]|rem[2]|rem[3]){cerr<<"survivor "<<s<<' '<<a<<' '<<b<<'\n';}
      }
    }
    out<<s<<" 65536 16777216 "<<maxPrefix<<' '<<survivors<<'\n';out.flush();
  }
}
