#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Op=array<int,16>;
int m[256][256],pw[256][256],enc[256],decodeK[256],K[16],theta,ray[17],H[256],jexp[]={11,26,41,56,131,146,161,176};
int mul(int a,int b){int p=0;for(int i=0;i<8;i++)if(b>>i&1)p^=a<<i;for(int i=14;i>=8;i--)if(p>>i&1)p^=283<<(i-8);return p;}
int tr(int x){return x^pw[16][x];}
int scale(int k,int t){return decodeK[m[k][enc[t&255]]]|(decodeK[m[k][enc[t>>8]]]<<8);}
int run(const Op&g,int v){int u=0;while(v){u^=g[countr_zero((unsigned)v)];v&=v-1;}return u;}
int canonical(int x){for(int i=0;i<4;i++)if(int s=(x>>(4*i))&15)return scale(pw[254][K[s]],x);return 0;}
int insert(array<int,16>&b,int v){while(v){int p=bit_width((unsigned)v)-1;if(b[p])v^=b[p];else {b[p]=v;return 1;}}return 0;}
int main(int argc,char**argv){
 if(argc!=2)return 1;ifstream src(argv[1]);int dummy;for(int i=0;i<256;i++)src>>dummy;
 for(int i=0;i<256;i++)for(int j=0;j<256;j++)m[i][j]=mul(i,j);
 for(int x=0;x<256;x++){pw[0][x]=1;for(int e=1;e<256;e++)pw[e][x]=m[pw[e-1][x]][x];}
 int n=0;for(int x=0;x<256;x++)if(pw[16][x]==x)K[n++]=x;else if(!theta)theta=x;
 for(int i=0;i<256;i++){enc[i]=K[i%16]^m[theta][K[i/16]];decodeK[enc[i]]=i;}
 for(int i=0;i<16;i++)ray[i]=K[i]^theta;ray[16]=1;
 vector<int> projective;for(int v=1;v<65536;v++)if(canonical(v)==v)projective.push_back(v);
 for(int it=0;it<5;it++){
   int sh,expected,reference[8];src>>sh>>expected;for(auto &c:reference)src>>c;
   set<Op> other;for(int j=0;j<expected;j++){Op s{};for(int &v:s)src>>v;other.insert(s);}
   array<int,8> poly{};poly[0]=1;int degree=0;
   for(int i=0;i<17;i++)if(sh>>i&1){int root=pw[135][ray[i]];
     array<int,8> next{};for(int k=0;k<=degree;k++){next[k]^=m[root][poly[k]];next[k+1]^=poly[k];}degree++;poly=next;}
   for(int x=0;x<256;x++){H[x]=0;for(int l=0;l<8;l++)H[x]^=m[poly[(1+2*((jexp[l]-11)/15))%17]][pw[jexp[l]][x]];}
   int pt=1;while(H[pt]==0)pt++;int inv=pw[254][H[pt]];
   for(int l=0;l<8;l++)if(m[inv][poly[(1+2*((jexp[l]-11)/15))%17]]!=reference[l])throw runtime_error("J mismatch");
   for(int &x:H)x=m[x][inv];
   set<Op> ops;
   for(int k=0;k<4;k++)for(int a=1;a<256;a++)for(int b=1;b<256;b++){
     if(pw[16][m[b][pw[254][a]]]==m[b][pw[254][a]])continue;
     auto trans=[&](int x){int c=decodeK[x];return m[a][pw[1<<k][K[c%16]]]^m[b][pw[1<<k][K[c/16]]];};
     bool ok=true;for(int i=0;i<17;i++)if((H[trans(ray[i])]==0)!=bool((sh>>i)&1)){ok=false;break;}
     if(!ok)continue;array<int,256> perm{};for(int x=0;x<256;x++)perm[x]=trans(x);
     int iq=(4-k)%4;int factor=pw[254][pw[1<<iq][H[perm[pt]]]];
     Op g{};
     for(int t=0;t<16;t++){int c=enc[1<<(t%8)],jp=t<8?21:76,p=0,q=0;
       for(int x=1;x<256;x++){
         int z=m[factor][pw[1<<iq][tr(m[c][pw[jp][perm[x]]])]];
         p^=m[z][pw[234][x]];q^=m[z][pw[179][x]];}
       g[t]=decodeK[p]|(decodeK[q]<<8);
     }ops.insert(g);
   }
   if(ops!=other)throw runtime_error("action mismatch");
   long long fixedPairs=0,fixedSmall=0;
   for(auto&g:ops){
     array<int,16> im{};int rank=0;for(int j=0;j<16;j++)rank+=insert(im,g[j]^(1<<j));
     int ker=1<<(16-rank);fixedSmall+=ker;
     for(int v:projective)if(canonical(run(g,v))==v){
       auto tmp=im;int added=0;for(int j=0;j<4;j++)added+=insert(tmp,scale(K[1<<j],v));
       fixedPairs+=ker*(16>>added)/16;}
   }
   if(fixedPairs%ops.size()||fixedSmall%ops.size())throw runtime_error("Burnside");
   cout<<sh<<' '<<ops.size()<<' '<<fixedPairs/ops.size()<<' '<<fixedSmall/ops.size()<<'\n';
 }
}
