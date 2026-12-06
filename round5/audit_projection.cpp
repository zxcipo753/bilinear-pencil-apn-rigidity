// Read the claimed survivor stream in coefficient order, verifying acceptance
// and rejection independently. Balance is determined by direct fibre counts.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
int M[256][256],P[256][256],K[16],idx[256];
using Bytes=array<uint8_t,256>;
int prod(int a,int b){int z=0;for(int i=0;i<8;i++)if(b&(1<<i))z^=a<<i;for(int i=14;i>=8;i--)if(z&(1<<i))z^=283<<(i-8);return z;}
int tr(int x){return x^P[16][x];}
int main(int argc,char**argv){
 if(argc!=4)return 2;int p=stoi(argv[1]),q=stoi(argv[2]);ifstream src(argv[3]);if(!src)return 1;
 for(int a=0;a<256;a++)for(int b=0;b<256;b++)M[a][b]=prod(a,b);
 for(int x=0;x<256;x++){P[0][x]=1;for(int e=1;e<256;e++)P[e][x]=M[P[e-1][x]][x];}
 int num=0;for(int x=0;x<256;x++)if(P[16][x]==x){K[num]=x;idx[x]=num++;}
 int cat[16]={},target[4]={};int type=0;for(int j=1;j<16;j++)if(!cat[j]){type++;target[type]=K[j];
    for(int u=0;u<5;u++)cat[idx[M[K[j]][P[51*u][3]]]]=type;}
 int ray[51];array<array<pair<int,int>,128>,51> pairs;
 for(int i=0;i<51;i++){int a=ray[i]=P[i][3];for(int j=0;j<128;j++)pairs[i][j]={M[a][2*j],M[a][2*j+1]};}
 Bytes lin[256]{},c6[256]{},c36[256]{},e136[16]{},core{};
 for(int x=0;x<256;x++){
   core[x]=idx[tr(M[p][P[21][x]]^M[q][P[76][x]])];
   for(int c=0;c<256;c++){lin[c][x]=idx[tr(M[c][x])];c6[c][x]=idx[tr(M[c][P[6][x]])];c36[c][x]=idx[tr(M[c][P[36][x]])];}
   for(int e=0;e<16;e++)e136[e][x]=idx[M[K[e]][P[136][x]]];}
 long long kept=0,capacity=0,balanced=0,flatZero=0,nonzeroFibres=0;
 for(int c=0;c<256;c++)for(int d=0;d<256;d++){
   Bytes base{};for(int x=0;x<256;x++)base[x]=core[x]^c6[c][x]^c36[d][x];
   for(int e=0;e<16;e++){
     Bytes f;for(int x=0;x<256;x++)f[x]=base[x]^e136[e][x];
     vector<pair<int,int>> full;bool ok=true;
     for(int i=50;i>=0&&ok;i--){
       int cnt[16]={};for(auto [x,y]:pairs[i]){if(++cnt[f[x]^f[y]]>16){ok=false;break;}}
       if(ok)for(int m=0;m<16;m++)if(cnt[m]==16)full.emplace_back(ray[i],m);
     }
     if(!ok)continue;capacity++;
     for(int h=0;h<256;h++){
       int n[4]={};bool accept=true;
       for(int a:ray){int t=cat[f[a]^lin[h][a]];n[t]++;
         if(n[t]>(t?16:3)){accept=false;break;}}
       if(!accept)continue;balanced++;
       for(auto [a,m]:full)if(lin[h][a]==m){accept=false;break;}
       if(!accept)continue;
       int z[6];for(auto&v:z)if(!(src>>v))throw runtime_error("survivor file ended early");
       if(z[0]!=p||z[1]!=q||z[2]!=c||z[3]!=d||z[4]!=e||z[5]!=h)throw runtime_error("survivor mismatch");
       kept++;
       // H5-equivariance recovers the actual point in each of the three chosen nonzero fibres.
       int zeros[3]={},nz=0,basis[4][8]={},origin[4]={},ng[4]={},dim[4]={};
       for(int a:ray){
         int val=f[a]^lin[h][a],kind=cat[val];
         if(!kind){zeros[nz++]=a;continue;}
         int point=M[a][M[target[kind]][P[254][K[val]]]];
         if(!ng[kind]++)origin[kind]=point;
         int vec=point^origin[kind];
         while(vec){int b=std::bit_width((unsigned)vec)-1;
           if(basis[kind][b])vec^=basis[kind][b];
           else{basis[kind][b]=vec;dim[kind]++;break;}}
       }
       int r=M[zeros[0]][P[254][zeros[1]]],s=M[zeros[0]][P[254][zeros[2]]];
       if(P[16][r]==r&&P[16][s]==s)flatZero++;
       for(int k=1;k<=3;k++){if(ng[k]!=16||dim[k]<4)throw runtime_error("fibre dimension");
         if(dim[k]==4)nonzeroFibres++;}
     }
   }
 }
 int trailing;if(src>>trailing)throw runtime_error("extra survivors");
 cout<<p<<' '<<q<<" nonlinear bounded "<<capacity<<" balanced "<<balanced<<" survivors "<<kept<<" affine_zero_fibres "<<flatZero<<" nonzero_flat_orbits "<<nonzeroFibres<<'\n';
}
