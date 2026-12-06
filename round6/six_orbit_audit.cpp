#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Byte=uint8_t; using Entry=array<int,33>;
Byte mul[256][256], pw[256][256], K[16], emb[256], co[256];
uint16_t scalar[16][65536];
void require(bool p){if(!p)throw runtime_error("six-orbit audit failed");}
int poly(int a,int b){int z=0;for(int i=0;i<8;i++)if((a>>i)&1)z^=b<<i;for(int k=14;k>=8;k--)if((z>>k)&1)z^=283<<(k-8);return z;}
const int J[]={11,26,41,56,131,146,161,176};
int rootRay(int j){return j==16?1:K[j]^2;}
int main(){
 for(int a=0;a<256;a++)for(int b=0;b<256;b++)mul[a][b]=poly(a,b);
 for(int a=0;a<256;a++){pw[0][a]=1;for(int i=1;i<256;i++)pw[i][a]=mul[pw[i-1][a]][a];}
 int n=0;for(int a=0;a<256;a++)if(pw[16][a]==a)K[n++]=a;require(n==16);
 for(int i=0;i<256;i++){emb[i]=K[i%16]^mul[2][K[i/16]];co[emb[i]]=i;}
 for(int k=0;k<16;k++)for(int v=0;v<65536;v++){int z=0;for(int j=0;j<4;j++)z|=co[mul[K[k]][K[(v>>(4*j))&15]]]<<(4*j);scalar[k][v]=z;}
 int line[17], split[256]={};for(int l=0;l<17;l++){line[l]=emb[l==16?16:1+16*l];for(int k=1;k<16;k++)split[mul[line[l]][K[k]]]=16*l+k;}
 ifstream groups("six/stabilizers.txt"),hfile("six/actions.txt");int t;for(int i=0;i<256;i++)hfile>>t;
 for(int shapeNo=0;shapeNo<4;shapeNo++){
  int s,ng,tag,empty,cf[8];groups>>s>>ng;hfile>>tag>>empty;require(tag==s&&empty==0);for(int&i:cf)hfile>>i;
  map<Entry,int> expected,found;for(int i=0;i<ng;i++){int m;groups>>m;Entry e;for(int&v:e)groups>>v;expected[e]=m;}
  int H[256],a=0,b=0;
  for(int x=0;x<256;x++){
   int u=K[co[x]&15],v=K[co[x]>>4],p=x;for(int j=0;j<17;j++)if(s>>j&1)p=mul[p][j==16?v:u^mul[K[j]][v]];
   H[x]=pw[128][p];int h=0;for(int j=0;j<8;j++)h^=mul[cf[j]][pw[J[j]][x]];require(H[x]==h);
   if(H[x]&&!a)a=x;
   if(a&&H[x]&&pw[15][mul[H[x]][pw[254][H[a]]]]!=1&&!b)b=x;
  }
  require(a&&b);
  for(int f=0;f<4;f++)for(int u=1;u<256;u++)for(int v=1;v<256;v++){
   if(pw[15][mul[u][pw[254][v]]]==1)continue;
   auto change=[&](int x){int z=co[x];return mul[u][pw[1<<f][K[z%16]]]^mul[v][pw[1<<f][K[z/16]]];};
   bool valid=true;for(int j=0;j<17&&valid;j++)valid=(!H[change(rootRay(j))])==bool(s>>j&1);
   if(!valid)continue;
   int inv=f?(1<<(8-f)):1, x0=pw[inv][H[change(a)]], x1=pw[inv][H[change(b)]];
   int output[256];for(int i=0;i<16;i++)for(int j=0;j<16;j++)output[mul[x0][K[i]]^mul[x1][K[j]]]=mul[H[a]][K[i]]^mul[H[b]][K[j]];
   int inputs[256];for(int x=0;x<256;x++){inputs[x]=change(x);require(output[pw[inv][H[inputs[x]]]]==H[x]);}
   Entry e{};for(int l=0;l<17;l++)e[16+l]=split[output[pw[inv][line[l]]]];
   int g=e[16]%16,gInv=co[pw[254][K[g]]];
   for(int l=0;l<17;l++){int z=e[16+l];e[16+l]=(z&~15)|co[mul[K[z%16]][K[gInv]]];}
   for(int bit=0;bit<16;bit++){
    int vals[256],p=0,q=0;
    for(int x=0;x<256;x++){int z=mul[emb[1<<(bit%8)]][pw[bit<8?21:76][inputs[x]]];
     vals[x]=pw[inv][z^pw[16][z]];p^=mul[vals[x]][pw[234][x]];q^=mul[vals[x]][pw[179][x]];}
    for(int x=0;x<256;x++){int z=mul[p][pw[21][x]]^mul[q][pw[76][x]];vals[x]^=z^pw[16][z];}
    for(int j=0;j<8;j++)for(int x=0;x<256;x++)if(x&(1<<j))vals[x]^=vals[x^(1<<j)];
    for(int x=0;x<256;x++)if(popcount(unsigned(x))>2)require(!vals[x]);
    e[bit]=scalar[g][co[p]|(co[q]<<8)];
   }
   ++found[e];
  }
  require(found==expected);
  ifstream in("six/orbits-"+to_string(s)+".bin",ios::binary);uint32_t packed;set<int> reps;
  while(in.read((char*)&packed,4)){
   int u=packed&65535,v=packed>>16;int flag=-1;
   if(!u){require(v!=0);flag=16*65535+v-1;}
   else for(int l=0;l<16;l++)if(v==scalar[l][u]){require(flag==-1);flag=l*65535+u-1;}
   require(flag>=0&&reps.insert(flag).second);
  }
  const int all=17*65535;vector<unsigned> minFlag(all);for(int i=0;i<all;i++)minFlag[i]=i;long long fixed=0, allFixed=0;
  for(auto const& [e,weight]:found){
   vector<int> image(65536,0);for(int x=1;x<65536;x++)image[x]=image[x&(x-1)]^e[countr_zero(unsigned(x))];
   // A fixed pair solves (G-I)(u,0)=(G-I)(0,v). Count equal signatures by a merge.
   array<vector<uint32_t>,2> signatures;
   for(int c=0;c<2;c++){
    int l=c==0?0:16, z=e[16+l];auto& v=signatures[c];v.reserve(65536);
    for(int x=0;x<65536;x++){unsigned first=scalar[z%16][image[x]], dst=z/16;
     uint32_t both=dst==16?first<<16:first|(uint32_t(scalar[dst][first])<<16);
     v.push_back(both^(uint32_t(x)<<(16*c)));}
    sort(v.begin(),v.end());
   }
   size_t i=0,j=0;auto& u=signatures[0];auto& v=signatures[1];
   while(i<u.size()&&j<v.size()){
    if(u[i]<v[j]){i++;continue;} if(u[i]>v[j]){j++;continue;}
    size_t ia=i,ja=j;auto key=u[i];while(i<u.size()&&u[i]==key)i++;while(j<v.size()&&v[j]==key)j++;
    allFixed+=int64_t(i-ia)*int64_t(j-ja);
   }
   for(int l=0;l<17;l++)for(int x=1;x<65536;x++){int ix=l*65535+x-1,z=e[16+l],to=(z/16)*65535+scalar[z%16][image[x]]-1;
    minFlag[ix]=min(minFlag[ix],unsigned(to));fixed+=ix==to;}
  }
  map<int,int> hist;for(int ix=0;ix<all;ix++){require(reps.contains(minFlag[ix]));if(ix==int(minFlag[ix]))require(reps.contains(ix));hist[minFlag[ix]]++;}
  require(hist.size()==reps.size()&&fixed==(long long)ng*reps.size());
  require(allFixed%ng==0); cout<<s<<" rank2 S "<<(allFixed/ng-1-hist.size())<<endl;
  cout<<s<<" effective "<<ng<<" flags "<<all<<" representatives "<<hist.size()<<" Burnside numerator "<<fixed<<endl;
 }
 require(bool(groups)&&bool(hfile));return 0;
}
