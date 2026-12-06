#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Table=array<uint8_t,256>;
int m[256][256],pw[256][256],ks[16],ki[256],linearMask[3][256];
Table coeffs[3][256];
vector<int> dirs;
int prod(int a,int b){int v=0;while(b){if(b&1)v^=a;b>>=1;a=(a<<1)^((a&128)?283:0);}return v;}
int tr(int x){return x^pw[16][x];}
void init(){
  for(int a=0;a<256;a++)for(int b=0;b<256;b++)m[a][b]=prod(a,b);
  for(int x=0;x<256;x++){pw[0][x]=1;for(int j=1;j<256;j++)pw[j][x]=m[x][pw[j-1][x]];}
  int n=0;for(int x=0;x<256;x++)if(pw[16][x]==x){ki[x]=n;ks[n++]=x;}
  if(n!=16)abort();
  int ex[]={6,36,136};
  for(int j=0;j<3;j++)for(int c=0;c<(j==2?16:256);c++)for(int x=0;x<256;x++){
    int t=m[j==2?ks[c]:c][pw[ex[j]][x]];coeffs[j][c][x]=ki[j==2?t:tr(t)];
  }
  bool seen[256]={};
  for(int x=1;x<256;x++)if(!seen[x]){
    dirs.push_back(x);for(int j=0;j<5;j++)seen[m[x][pw[51*j][3]]]=true;
  }
  // Three nonzero output characters modulo the order-five action.
  bool masks[16]={};int idx=0;
  for(int s=1;s<16;s++)if(!masks[s]){
    for(int t=0;t<5;t++){
      int s1=0;
      for(int b=0;b<4;b++)s1|=(popcount((unsigned)(s&ki[m[ks[1<<b]][pw[51*t][3]]]))%2)<<b;
      masks[s1]=true;
    }
    for(int h=0;h<256;h++)for(int bit=0;bit<8;bit++)
      linearMask[idx][h]|=(popcount((unsigned)(s&ki[tr(m[h][1<<bit])]))%2)<<bit;
    linearMask[idx][0]=0;idx++;
  }
  if(idx!=3)abort();
}
array<int,3> masks(){
  vector<int> chosen;bool got[16]={};
  for(int s=1;s<16;s++)if(!got[s]){
    chosen.push_back(s);
    for(int t=0;t<5;t++){int u=0;for(int b=0;b<4;b++)u|=(popcount((unsigned)(s&ki[m[ks[1<<b]][pw[51*t][3]]]))&1)<<b;got[u]=true;}
  }
  return {chosen[0],chosen[1],chosen[2]};
}
struct DirData{array<uint8_t,128> x,y;};
int main(int argc,char**argv){
  if(argc!=5){cerr<<"usage: projections p q exclusive_c_limit survivors\\n";return 1;}
  init();int p=atoi(argv[1]),q=atoi(argv[2]),lim=atoi(argv[3]);ofstream out(argv[4]);if(!out)return 1;
  Table core{};for(int x=0;x<256;x++)core[x]=ki[tr(m[p][pw[21][x]]^m[q][pw[76][x]])];
  vector<DirData> dd;
  for(int a:dirs){DirData item{};int j=0;for(int x=0;x<256;x++)if(x<(x^a)){item.x[j]=x;item.y[j++]=x^a;}dd.push_back(item);}
  auto chars=masks();long long total=0,good=0,balanced=0,passes=0;array<long long,52> rejects{};
  for(int c=0;c<lim;c++)for(int d=0;d<256;d++){
    Table base{};for(int x=0;x<256;x++)base[x]=core[x]^coeffs[0][c][x]^coeffs[1][d][x];
    for(int e=0;e<16;e++){
      total++;Table g{};for(int x=0;x<256;x++)g[x]=base[x]^coeffs[2][e][x];
      array<uint16_t,51> saturated{};int idx=0;
      for(auto &dir:dd){
        array<uint8_t,16> counts{};bool ok=true;
        for(int i=0;i<128;i++){int b=g[dir.x[i]]^g[dir.y[i]];if(++counts[b]>16){ok=false;break;}}
        if(!ok)break;
        for(int b=0;b<16;b++)if(counts[b]==16)saturated[idx]|=1<<b;
        idx++;
      }
      if(idx!=51){rejects[idx]++;continue;}good++;
      bool h_ok[256];fill(h_ok,h_ok+256,true);
      for(int j=0;j<3;j++){
        int wal[256];
        for(int x=0;x<256;x++)wal[x]=1-2*(popcount((unsigned)(chars[j]&g[x]))%2);
        for(int step=1;step<256;step*=2)for(int block=0;block<256;block+=2*step)for(int i=block;i<block+step;i++){
          int a=wal[i],b=wal[i+step];wal[i]=a+b;wal[i+step]=a-b;
        }
        for(int h=0;h<256;h++)h_ok[h]&=wal[linearMask[j][h]]==0;
      }
      for(int h=0;h<256;h++)if(h_ok[h]){
        balanced++;bool ok=true;
        for(int j=0;j<51;j++)if(saturated[j]&(1<<ki[tr(m[h][dirs[j]])])){ok=false;break;}
        if(ok){passes++;out<<p<<' '<<q<<' '<<c<<' '<<d<<' '<<e<<' '<<h<<'\n';}
      }
    }
  }
  cout<<p<<' '<<q<<" nonlinear "<<total<<" bounded "<<good<<" with_balanced_linear "<<balanced<<" survivors "<<passes<<'\n';
}
