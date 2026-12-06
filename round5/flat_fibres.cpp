// Rebuild the whole projected table. A 16-point fibre containing t is affine
// exactly when a translate through t is closed under XOR. Test one target per H5 orbit.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Tab=array<uint8_t,256>;
int m[256][256],pw[256][256];vector<int> K;
int prod(int x,int y){int r=0;while(y){if(y&1)r^=x;x=2*x^((x&128)?283:0);y>>=1;}return r;}
int tr(int v){return v^pw[16][v];}
bool flat(const array<uint8_t,16>& points){
 array<uint64_t,4> set{};auto t=points[0];
 for(int x:points)set[(t^x)>>6]|=1ULL<<((t^x)&63);
 for(int i=1;i<16;i++)for(int j=1;j<i;j++){
   int c=points[i]^points[j];if(!(set[c>>6]&(1ULL<<(c&63))))return false;}
 return true;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;int p=stoi(argv[1]),q=stoi(argv[2]);ifstream src(argv[3]);
 for(int a=0;a<256;a++)for(int b=0;b<256;b++)m[a][b]=prod(a,b);
 for(int x=0;x<256;x++){pw[0][x]=1;for(int e=1;e<256;e++)pw[e][x]=m[x][pw[e-1][x]];}
 for(int x=0;x<256;x++)if(pw[16][x]==x)K.push_back(x);
 array<unsigned char,256> which;which.fill(4);which[0]=0;bool marked[256]={};int t=0;
 for(int x:K)if(x&&!marked[x]){which[x]=++t;for(int j=0;j<5;j++)marked[m[x][pw[51*j][3]]]=true;}
 if(t!=3)return 1;
 Tab base,core,lin[256],v6[256],v36[256],v136[16];
 for(int x=0;x<256;x++){
   core[x]=tr(m[p][pw[21][x]]^m[q][pw[76][x]]);
   for(int c=0;c<256;c++){lin[c][x]=tr(m[c][x]);v6[c][x]=tr(m[c][pw[6][x]]);v36[c][x]=tr(m[c][pw[36][x]]);}
   for(int c=0;c<16;c++)v136[c][x]=m[K[c]][pw[136][x]];}
 int old=-1;long ans[16]={};int pp,qq,c,d,e,h;
 while(src>>pp>>qq>>c>>d>>e>>h){
   if(pp!=p||qq!=q)return 1;
   int part=(c<<12)|(d<<4)|e;if(part!=old){for(int x=0;x<256;x++)base[x]=core[x]^v6[c][x]^v36[d][x]^v136[e][x];old=part;}
   array<array<uint8_t,16>,4> fibres{};int count[4]={};
   for(int x=0;x<256;x++){int i=which[base[x]^lin[h][x]];if(i<4){if(count[i]==16)return 1;fibres[i][count[i]++]=x;}}
   int mask=0;for(int i=0;i<4;i++){if(count[i]!=16)return 1;if(flat(fibres[i]))mask|=1<<i;}ans[mask]++;
 }
 cout<<p<<' '<<q;for(int mask=0;mask<16;mask++)cout<<' '<<ans[mask];cout<<'\n';return src.eof()?0:1;
}
