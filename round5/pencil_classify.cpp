#include <array>
#include <algorithm>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int t[512][8],im[8];
int compose(int a,int b){return t[a][t[b][1]]+(t[a][t[b][2]]<<3)+(t[a][t[b][4]]<<6);}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 vector<int> gl,good;bool ok[512]={};int I=273;
 for(int M=0;M<512;M++){int used=0;for(int y=0;y<8;y++){
   int v=0;for(int i=0;i<3;i++)if(y>>i&1)v^=(M>>(3*i))&7;t[M][y]=v;used|=1<<v;}
   if(used==255)gl.push_back(M);}
 for(int g:gl){ok[g^I]=true;good.push_back(g^I);}
 set<int> seen;long long full=0,aps=0,reps=0;vector<int> inv(512);
 for(int T:gl)for(int R:gl)if(compose(T,R)==I)inv[T]=R;
 ofstream out(argv[1]);out<<"representative orbit normalized_offsets APN\n";
 for(int i:good)for(int j:good)if(ok[i^j])for(int k:good)if(ok[i^k]&&ok[j^k]&&ok[i^j^k]){
   int rows[]={0,i,j,i^j,k,i^k,j^k,i^j^k};
   int id=i+(j<<9)+(k<<18);
   if(seen.contains(id))continue;
   bool valid=true;
   for(int a=1;a<8&&valid;a++){int n=0;for(int b=1;b<8;b++)if(!t[rows[b]][a]){n++;if(!t[rows[a]][b])valid=false;}valid&=n==1;}
   if(!valid)continue;
   set<int> orb;
   for(int T:gl){int v=0;for(int b=0;b<3;b++)v|=compose(inv[T],compose(rows[t[T][1<<b]],T))<<(9*b);orb.insert(v);}
   seen.insert(orb.begin(),orb.end());int hits=0;
   for(int h=0;h<4096;h++){
     int off[8]={};for(int n=0;n<4;n++)off[array<int,4>{3,5,6,7}[n]]=(h>>(3*n))&7;
     int f[64];for(int x=0;x<8;x++)for(int y=0;y<8;y++)f[8*x+y]=8*(t[rows[x]][y]^off[x])+(t[rows[y]][x]^off[y]);
     bool apn=true;
     for(int a=1;a<64&&apn;a++){
       uint64_t vals=0;for(int x=0;x<64;x++)if(x<(x^a)){
         auto bit=1ULL<<(f[x]^f[x^a]);if(vals&bit){apn=false;break;}vals|=bit;}
     }
     if(apn){hits++;if(aps==0)cout<<"first APN "<<id<<' '<<i<<' '<<j<<' '<<k<<" offset "<<h<<'\n';aps++;}
   }
   reps++;full+=orb.size();out<<id<<' '<<orb.size()<<" 4096 "<<hits<<'\n';
 }
 cout<<"pencils "<<full<<" representatives "<<reps<<" witnessed APN normalized pairs "<<aps<<'\n';
}
