#include <array>
#include <bit>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#include <map>
#include <algorithm>
using namespace std;
struct F{int id,z,count;array<int,8>c;};
int main(int argc,char**argv){
 if(argc!=3)return 2;int lo=stoi(argv[1]),hi=stoi(argv[2]);vector<F> fs;
 ifstream in("rankone/forms.tsv"),op("rankone/stabilizer_ops.tsv");string dummy;
 ifstream old("six/actions.txt");getline(old,dummy);
 string dir="rankone/z"+to_string(lo)+"-"+to_string(hi);filesystem::create_directories(dir);ofstream acts(dir+"/actions.txt");acts<<dummy<<'\n';
 int km[16][16];istringstream words(dummy);for(auto&r:km)for(auto&v:r)words>>v;
 array<int,65536> norm{},loc{};vector<uint16_t> lines;for(int i=1;i<65536;i++){
  int p=countr_zero(unsigned(i))/4,fac=(i>>(4*p))&15,k=1;while(km[k][fac]!=1)k++;int v=0;for(int j=0;j<4;j++)v|=km[k][i>>(4*j)&15]<<(4*j);norm[i]=v;if(v==i){loc[v]=lines.size();lines.push_back(v);}}
 string ln;long long total=0;int nsh=0;
 while(getline(in,ln)){istringstream row(ln);F f;int orbit,stab,s,ng;row>>f.id>>f.z>>orbit>>stab>>f.count;for(int&v:f.c)row>>v;op>>s>>ng;if(s!=f.id||!ng)return 1;
  bool retain=lo<=f.z&&f.z<=hi;vector<int> canon(lines.begin(),lines.end());
  for(int k=0;k<ng;k++){int cols[16];for(int &v:cols)op>>v;if(!retain)continue;
   array<array<uint16_t,256>,2> tbl{};for(int j=0;j<2;j++)for(int i=1;i<256;i++)tbl[j][i]=tbl[j][i&(i-1)]^cols[8*j+countr_zero(unsigned(i))];
   for(int l=0;l<int(lines.size());l++){int x=lines[l],y=norm[tbl[0][x%256]^tbl[1][x/256]];canon[l]=min(canon[l],y);}
  }
  if(!retain)continue;acts<<s<<" 0";for(int c:f.c)acts<<' '<<c;acts<<'\n';ofstream file(dir+"/orbits-"+to_string(s)+".bin",ios::binary);
  int n=0;for(int i=0;i<int(lines.size());i++)if(canon[i]==lines[i]){uint32_t p=uint32_t(lines[i])<<16;file.write((char*)&p,4);n++;}
  if(n!=f.count)throw runtime_error("Burnside vs minima");total+=n;nsh++;
 }
 cout<<nsh<<" shapes "<<total<<" cubic cores "<<endl;return 0;
}
