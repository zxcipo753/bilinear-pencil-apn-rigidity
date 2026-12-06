#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
int image(unsigned M,int x){int v=0;for(;x;x&=x-1)v^=(M>>(4*countr_zero(unsigned(x))))&15;return v;}
using Key=array<uint16_t,4>;
Key rref(Key z){Key b{};int k=0;for(int j=0;j<16;j++){int p=k;while(p<4&&!(z[p]>>j&1))p++;if(p==4)continue;swap(z[p],z[k]);for(int i=0;i<4;i++)if(i!=k&&(z[i]>>j&1))z[i]^=z[k];if(++k==4)break;}return z;}
struct Group{array<uint8_t,16> g{},h{};};
vector<Group> gl;
int conj(int m,const Group&g){int n=0;for(int j=0;j<4;j++)n|=int(g.g[image(m,g.h[1<<j])])<<(4*j);return n;}
int spanRank(const vector<int>&v){int seen=1;for(int x:v){int n=seen;for(int i=0;i<16;i++)if(seen>>i&1)n|=1<<(i^x);seen=n;}return countr_zero(unsigned(popcount(unsigned(seen))));}
int main(){
 for(int m=0;m<65536;m++){Group g;int seen=0;for(int x=0;x<16;x++){int t=image(m,x);g.g[x]=t;g.h[t]=x;seen|=1<<t;}if(seen==65535)gl.push_back(g);}
 if(gl.size()!=20160)return 1;
 ifstream in("pencil/spaces.txt");map<Key,long long> unaccounted;int r;long long w;
 while(in>>w>>r){Key z{};for(int j=0;j<r;j++)in>>z[j];unaccounted[rref(z)]+=w;}
 ofstream specs("pencil/classes.txt"),survivors("pencil/usable.bin",ios::binary),allclasses("pencil/span_classes.bin",ios::binary);
 long long tot[5]{},normalCount[5]{},posCount[5]{},usableCount[5]{},reduced[5]{},fullReduced[5]{},shapes[5]{};
 while(!unaccounted.empty()){
  Key W=unaccounted.begin()->first;int r=4-(W[3]==0);
  vector<uint16_t> elements(1<<r);for(int i=1;i<1<<r;i++)elements[i]=elements[i&(i-1)]^W[countr_zero(unsigned(i))];
  set<Key> orbit;vector<int> stabilizer;
  for(int i=0;i<int(gl.size());i++){Key z{};for(int j=0;j<r;j++)z[j]=conj(W[j],gl[i]);z=rref(z);if(z==W)stabilizer.push_back(i);orbit.insert(z);}
  long long collected=0;for(auto const&v:orbit){auto it=unaccounted.find(v);if(it!=unaccounted.end()){collected+=it->second;unaccounted.erase(it);}}
  if(collected!=orbit.size()||size_t(stabilizer.size())*orbit.size()!=gl.size())throw runtime_error("space conjugacy mass");
  tot[r]+=collected;shapes[r]++;
  int tables[16][16]{};for(int x=0;x<1<<r;x++)for(int a=0;a<16;a++)tables[x][a]=image(elements[x],a);
  vector<uint8_t> seen(65536);long long rankPass=0,mutualPass=0,reps=0,allReps=0,param=0;
  for(int t=0;t<65536;t++){
   int eight=(t|(t>>4)|(t>>8)|(t>>12))&8;if(r==3&&eight)continue;
   vector<int> tv;for(int i=0;i<4;i++)tv.push_back((t>>(4*i))&15);
   if(spanRank(tv)!=r)continue;param++;
   if(seen[t])continue;
   array<int,16> T{};for(int x=0;x<16;x++)T[x]=image(t,x);
   vector<int> disp;bool good=true;
   for(int a=1;a<16;a++){
    int k=0;for(int b=1;b<16;b++)if(!tables[T[b]][a]){if(k)throw runtime_error("not corank 1");k=b;}
    if(!k)throw runtime_error("no kernel");
    disp.push_back(tables[T[a]][k]);good&=disp.back()!=0;
   }
   int rank=spanRank(disp);
   if(rank<2)continue;
   set<int> orb;
   for(int i:stabilizer){int tt=0;for(int j=0;j<4;j++){int m=conj(elements[T[gl[i].h[1<<j]]],gl[i]);
     int k=find(elements.begin(),elements.end(),m)-elements.begin();if(k==elements.size())throw runtime_error("label conjugacy");
     tt|=k<<(4*j);}orb.insert(tt);seen[tt]=true;}
   if(*orb.begin()!=t)throw runtime_error("label representative");rankPass+=orb.size();allReps++;
   uint64_t packed=0;for(int j=0;j<4;j++)packed|=uint64_t(elements[T[1<<j]])<<(16*j);
   allclasses.write((char*)&packed,8);
   if(good){mutualPass+=orb.size();reps++;survivors.write((char*)&packed,8);}
  }
  if(param!=(r==4?20160:2520))throw runtime_error("parameter maps");
  normalCount[r]+=param*collected;posCount[r]+=rankPass*collected;usableCount[r]+=mutualPass*collected;
  reduced[r]+=reps;fullReduced[r]+=allReps;
  specs<<r;for(int i=0;i<r;i++)specs<<' '<<W[i];specs<<" stabilizer "<<stabilizer.size()<<" space_orbit "<<collected<<" span_labelled "<<rankPass<<" no_mutual "<<mutualPass<<" span_orbits "<<allReps<<" usable_orbits "<<reps<<'\n';
 }
 for(int r:{3,4})cout<<r<<" spaces "<<tot[r]<<" conjugacy_classes "<<shapes[r]<<" labelled_pencils "<<normalCount[r]<<" span_pencils "<<posCount[r]<<" span_orbits "<<fullReduced[r]<<" no_mutual_pencils "<<usableCount[r]<<" usable_orbits "<<reduced[r]<<endl;
}
