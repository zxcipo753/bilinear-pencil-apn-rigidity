#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Map=array<uint16_t,16>;
int mult[16][16],inverse[16];
int at(int x,int i){return (x>>(4*i))&15;}
int smul(int k,int x){int v=0;for(int i=0;i<4;i++)v|=mult[k][at(x,i)]<<(4*i);return v;}
uint16_t action(const Map&g,int a){int r=0;while(a){r^=g[countr_zero((unsigned)a)];a&=a-1;}return r;}
Map compose(const Map&f,const Map&g){Map out{};for(int i=0;i<16;i++)out[i]=action(f,g[i]);return out;}
int pack(int p,int u){int low=(1<<(4*p))-1;return (u&low)|((u>>4)&~low);}
int expand(int p,int k){int low=(1<<(4*p))-1;return (k&low)|((k&~low)<<4);}
struct Step{int start;array<array<uint16_t,16>,3> transition;};
int main(int argc,char**argv){
  if(argc!=3)return 1;ifstream in(argv[1]);if(!in)return 1;
  for(auto &r:mult)for(auto &v:r)in>>v;
  for(int i=1;i<16;i++)for(int j=1;j<16;j++)if(mult[i][j]==1)inverse[i]=j;
  vector<int> lines;array<int,65536> ordinal{},pivot{};
  for(int v=1;v<65536;v++){int p=countr_zero((unsigned)v)/4;pivot[v]=p;
    if(at(v,p)==1){ordinal[v]=lines.size();lines.push_back(v);}
  }
  if(lines.size()!=4369)throw runtime_error("projective lines");
  for(int sh=0;sh<5;sh++){
    int shape,order,dummy;in>>shape>>order;for(int i=0;i<8;i++)in>>dummy;
    set<Map> all;for(int i=0;i<order;i++){Map g{};for(auto &v:g)in>>v;all.insert(g);}
    Map identity{};for(int i=0;i<16;i++)identity[i]=1u<<i;
    set<Map> subgroup{identity};vector<Map> gen;
    for(auto &g:all)if(!subgroup.contains(g)){
      gen.push_back(g);vector<Map> queue(subgroup.begin(),subgroup.end());
      for(size_t i=0;i<queue.size();i++)for(auto &s:gen){
        auto v=compose(s,queue[i]);if(subgroup.insert(v).second)queue.push_back(v);
      }
    }
    if(subgroup!=all)throw runtime_error("input actions not a group");
    vector<vector<Step>> steps(lines.size(),vector<Step>(gen.size()));
    for(size_t l=0;l<lines.size();l++)for(size_t j=0;j<gen.size();j++){
      int v=lines[l],p=pivot[v],w=action(gen[j],v),q=pivot[w];
      w=smul(inverse[at(w,q)],w);
      auto &s=steps[l][j];s.start=ordinal[w]<<12;
      for(int k=0;k<3;k++)for(int c=0;c<16;c++){
        int u=action(gen[j],expand(p,c<<(4*k)));
        s.transition[k][c]=pack(q,u^smul(at(u,q),w));
      }
    }
    vector<uint8_t> seen(lines.size()*4096);vector<int> queue;
    ofstream file(string(argv[2])+"/orbits-"+to_string(shape)+".bin",ios::binary);
    if(!file)throw runtime_error("representative file");
    long long reps=0,mass=0;
    for(unsigned s=0;s<seen.size();s++)if(!seen[s]){
      int v=lines[s>>12];uint32_t pair=(uint32_t(v)<<16)|expand(pivot[v],s&4095);
      file.write((char*)&pair,sizeof(pair));reps++;seen[s]=1;queue.clear();queue.push_back(s);
      for(size_t j=0;j<queue.size();j++){
        int k=queue[j]&4095;
        for(const auto &g:steps[queue[j]>>12]){
          int dest=g.start+(g.transition[0][k&15]^g.transition[1][(k>>4)&15]^g.transition[2][k>>8]);
          if(!seen[dest]){seen[dest]=1;queue.push_back(dest);}
        }
      }
      mass+=queue.size();
    }
    // v=0, the pointwise output group acts trivially on u.
    vector<bool> deficient(65536);int small=0;
    for(int u=0;u<65536;u++)if(!deficient[u]){small++;for(auto &g:all)deficient[action(g,u)]=true;}
    cout<<shape<<" group "<<order<<" generators "<<gen.size()<<" states "<<mass<<" full_rank_orbits "<<reps<<" deficient_orbits "<<small<<endl;
  }
}
