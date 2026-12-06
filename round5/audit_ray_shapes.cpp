// Reconstruct projective images from E=K^2, identifying each K-line via its 15th powers.
// This uses E-linearized field substitutions, without projective fractions or Burnside counting.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
int m[256][256],po[256][256];
int pm(int x,int y){int z=0;for(int j=0;j<8;j++)if(y>>j&1)z^=x<<j;for(int j=14;j>=8;j--)if(z>>j&1)z^=283<<(j-8);return z;}
int main(){
 for(int x=0;x<256;x++)for(int y=0;y<256;y++)m[x][y]=pm(x,y);
 for(int x=0;x<256;x++){po[0][x]=1;for(int j=1;j<256;j++)po[j][x]=m[x][po[j-1][x]];}
 vector<int> ray;int index[256]={};
 for(int x=0;x<256;x++)if(po[16][x]==x)ray.push_back(x^2);
 ray.push_back(1);for(int i=0;i<17;i++)index[po[15][ray[i]]]=i;
 set<array<uint8_t,17>> group;
 for(int k=0;k<4;k++)for(int a=0;a<256;a++)for(int b=0;b<256;b++){
   if(m[a][po[16][a]]==m[b][po[16][b]])continue;
   array<uint8_t,17> perm{};int used=0;for(int j=0;j<17;j++){int x=po[1<<k][ray[j]];
     int y=m[a][x]^m[b][po[16][x]];perm[j]=index[po[15][y]];used|=1<<perm[j];}
   if(used!=131071)return 1;group.insert(perm);
 }
 if(group.size()!=16320)return 1;
 for(int z:{6,7}){
   vector<int> shapes=z==6?vector<int>{63,95,123,399}:vector<int>{127,319,367,415,871};
   set<int> all;int marked=0;
   for(int s:shapes){set<int> orbit;set<array<uint8_t,17>> stabilizer;
     for(auto &g:group){int t=0;for(int i=0;i<17;i++)if(s>>i&1)t|=1<<g[i];orbit.insert(t);if(t==s)stabilizer.insert(g);}
     for(int t:orbit)if(!all.insert(t).second)return 1;
     int seen=0,part=0;for(int j=0;j<17;j++)if((s>>j&1)&&!(seen>>j&1)){
       part++;for(auto &g:stabilizer)seen|=1<<g[j];}
     if(seen!=s)return 1;marked+=part;cout<<z<<' '<<s<<' '<<orbit.size()<<' '<<stabilizer.size()<<' '<<part<<'\n';
   }
   for(int x=0;x<131072;x++)if((popcount((unsigned)x)==z)!=all.contains(x))return 1;
   cout<<z<<"-sets "<<all.size()<<" orbits "<<shapes.size()<<" marked "<<marked<<'\n';
 }
 ifstream f("marked_six/shapes.txt");if(!f)return 1;map<int,int> covered;
 int id,s,j,expected,exponents[]={11,26,41,56,131,146,161,176};vector<int>K;int u[256],v[256];
 for(int x=0;x<256;x++)if(po[16][x]==x)K.push_back(x);
 for(int a:K)for(int b:K){int x=a^m[2][b];u[x]=a;v[x]=b;}
 while(f>>id>>s>>j>>expected){
   int coeff[8];for(auto&c:coeff)f>>c;set<int> o;
   for(auto &g:group){int t=0;for(int i=0;i<17;i++)if(s>>i&1)t|=1<<g[i];if(t==s)o.insert(g[j]);}
   if(o.size()!=expected||id!=32*s+j)return 1;for(int r:o){if(covered[s]>>r&1)return 1;covered[s]|=1<<r;}
   for(int x=0;x<256;x++){int h=0;for(int k=0;k<8;k++)h^=m[coeff[k]][po[exponents[k]][x]];
     auto line=[&](int i){return i==16?v[x]:u[x]^m[K[i]][v[x]];};int z=line(j);
     for(int k=0;k<17;k++)if(s>>k&1)z=m[z][line(k)];
     if(m[h][h]!=z||po[16][h]!=h)return 1;}
 }
 for(auto [s,t]:covered)if(s!=t)return 1;
 if(covered.size()!=4)return 1;
 cout<<"eight marked sextics: disjoint stabilizer images and all 2048 cubic evaluations verified\n";
}
