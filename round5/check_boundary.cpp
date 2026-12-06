// Independent checker: evaluate collision indicators at all 821 Boolean inputs
// of weight at most two. Neither the generator's pivot equations nor its normal
// vectors are supplied to this program.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <mutex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using namespace std;namespace fs=std::filesystem;
constexpr int WDS=13,NPROBE=821;
using Wordset=array<uint64_t,WDS>;
int M[256][256],P[256][256],K[16],emb[256],theta,orbitSize[65536];
uint8_t q21[256][256],q76[256][256],thetaMap[256];
array<uint64_t,4> orth[256];
struct Plane{uint8_t a,b,sum;array<array<uint8_t,4>,6> offsets;array<Wordset,256> tests{};};
vector<Plane> planes;
int multiply(int a,int b){int c=0;for(int i=0;i<8;i++)if(b>>i&1)c^=a<<i;
 for(int j=14;j>=8;j--)if(c>>j&1)c^=283<<(j-8);return c;}
void setup(){
 for(int a=0;a<256;a++)for(int b=0;b<256;b++)M[a][b]=multiply(a,b);
 for(int a=0;a<256;a++){P[0][a]=1;for(int d=1;d<256;d++)P[d][a]=M[P[d-1][a]][a];}
 int k=0;for(int b=0;b<256;b++)if(P[16][b]==b)K[k++]=b;else if(!theta)theta=b;
 for(int b=0;b<256;b++){emb[b]=K[b%16]^M[theta][K[b/16]];thetaMap[b]=M[theta][b];
   for(int x=0;x<256;x++){int f=M[emb[b]][P[21][x]],g=M[emb[b]][P[76][x]];
     q21[b][x]=f^P[16][f];q76[b][x]=g^P[16][g];}
   for(int n=0;n<256;n++)if(popcount((unsigned)(n&b))%2==0)orth[b][n/64]|=1ULL<<(n%64);}
 // Construct all binary lines, group their five scaled copies and sort their least keys.
 vector<int> keys;bool seen[65536]={};
 for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if(b<(a^b)&&!seen[256*a+b]){
   array<int,5> orbit;
   for(int j=0;j<5;j++){int s=P[51*j][3];array<int,3> xyz{M[a][s],M[b][s],M[a^b][s]};sort(xyz.begin(),xyz.end());
     orbit[j]=256*xyz[0]+xyz[1];seen[orbit[j]]=true;}
   sort(orbit.begin(),orbit.end());if(adjacent_find(orbit.begin(),orbit.end())!=orbit.end())throw runtime_error("plane orbit");keys.push_back(orbit[0]);
 }
 sort(keys.begin(),keys.end());
 vector<array<uint8_t,256>> correction;
 for(int e:{6,36,66,96,136})for(int i=0;i<8;i++){array<uint8_t,256> f{};for(int x=0;x<256;x++)f[x]=M[P[e][x]][1<<i];correction.push_back(f);}
 for(int code:keys){
   int a=code/256,b=code%256;Plane w{};w.a=a;w.b=b;w.sum=a^b;
   // Complete {a,b} to a basis using the highest coordinate vectors first.
   vector<int> span{0,a,b,a^b};int count=0;
   for(int i=7;i>=0;i--){int t=1<<i;if(find(span.begin(),span.end(),t)!=span.end())continue;
     size_t l=span.size();for(size_t j=0;j<l;j++)span.push_back(t^span[j]);
     w.offsets[count++]={(uint8_t)t,(uint8_t)(t^a),(uint8_t)(t^b),(uint8_t)(t^a^b)};}
   if(count!=6)throw runtime_error("basis");
   array<int,NPROBE> vals{};for(int i=0;i<40;i++){auto &f=correction[i];vals[i+1]=f[0]^f[a]^f[b]^f[a^b];}
   int t=41;for(int i=1;i<=40;i++)for(int j=i+1;j<=40;j++)vals[t++]=vals[i]^vals[j];
   for(int n=0;n<256;n++)for(int i=0;i<NPROBE;i++)if(popcount((unsigned)(n&vals[i]))%2==0)w.tests[n][i/64]|=1ULL<<(i%64);
   planes.push_back(w);
 }
 if(planes.size()!=2159)throw runtime_error("plane list");
}
struct Shape{int id;array<uint8_t,256> H;vector<uint32_t> reps;};
struct Job{int s;size_t start,end;string stem;};
bool addWitness(Wordset&result,const array<uint8_t,256>&lut,const Plane&w){
 int c=lut[0]^lut[w.a]^lut[w.b]^lut[w.sum];
 array<uint64_t,4> m{~0ULL,~0ULL,~0ULL,~0ULL};
 for(const auto &p:w.offsets){int r=c^lut[p[0]]^lut[p[1]]^lut[p[2]]^lut[p[3]];
   for(int j=0;j<4;j++)m[j]&=orth[r][j];}
 if(popcount(m[0])+popcount(m[1])+popcount(m[2])+popcount(m[3])!=4)return false;
 m[0]&=~1ULL;int ns[2],l=0;
 for(int t=3;t>=0&&l<2;t--)while(m[t]&&l<2){
   int b=63-countl_zero(m[t]);ns[l++]=64*t+b;m[t]^=1ULL<<b;}
 uint64_t rev0=0ULL-(popcount((unsigned)(c&ns[0]))&1),rev1=0ULL-(popcount((unsigned)(c&ns[1]))&1);
 for(int j=0;j<WDS;j++)result[j]^=(w.tests[ns[0]][j]^rev0)&(w.tests[ns[1]][j]^rev1);
 return true;
}
#ifndef APN_SHAPE_COUNT
#define APN_SHAPE_COUNT 5
#endif
int main(int argc,char**argv){
 if(argc!=3)return 2;fs::path root=argv[1];int workers=stoi(argv[2]);setup();vector<Shape> sh;vector<Job> jobs;
 ifstream f(root/"actions.txt");int d;for(int j=0;j<256;j++)f>>d;
 for(int s=0;s<APN_SHAPE_COUNT;s++){
   int num,c[8];Shape h{};f>>h.id>>num;for(int &z:c)f>>z;for(int j=0;j<num*16;j++)f>>d;
   int exp[]={11,26,41,56,131,146,161,176};
   for(int x=0;x<256;x++)for(int j=0;j<8;j++)h.H[x]^=M[c[j]][P[exp[j]][x]];
   ifstream in(root/("orbits-"+to_string(h.id)+".bin"),ios::binary);uint32_t z;while(in.read((char*)&z,4))h.reps.push_back(z);
   if(h.reps.empty())return 2;
   for(size_t i=0;i<h.reps.size();i+=8192){size_t e=min(i+8192,h.reps.size());jobs.push_back({s,i,e,to_string(h.id)+"-"+to_string(i)+"-"+to_string(e)});}
   sh.push_back(std::move(h));
 }
 sort(jobs.begin(),jobs.end(),[](const auto&a,const auto&b){return pair(a.start,a.s)<pair(b.start,b.s);});
 atomic<size_t> next=0,done=0;mutex mu;fs::create_directories(root/"audit");auto clk=chrono::steady_clock::now();
 auto worker=[&]{
  for(;;){size_t j=next++;if(j>=jobs.size())return;const auto& job=jobs[j];const auto&s=sh[job.s];
   auto src=root/"certificates"/(job.stem+".bits");auto log=root/"audit"/(job.stem+".txt");
   if(fs::exists(log)){done+=job.end-job.start;continue;}
   while(!fs::exists(src))this_thread::sleep_for(chrono::seconds(2));
   ifstream in(src,ios::binary);long long count=0,wits=0;vector<size_t> pending;
   array<uint8_t,256> lut{};
   for(size_t i=job.start;i<job.end;i++){
     uint32_t z=s.reps[i];for(int x=0;x<256;x++)lut[x]=s.H[x]^q21[z&255][x]^q76[(z>>8)&255][x]^thetaMap[q21[(z>>16)&255][x]^q76[z>>24][x]];
     int l=in.get(),h=in.get();if(l<0||h<0)throw runtime_error("truncated");int bytes=l+256*h;
     if(bytes>270)throw runtime_error("direction bitmap too large");
     if(!bytes){pending.push_back(i);continue;}
     Wordset truth{};for(int k=0;k<bytes;k++){int v=in.get();if(v<0)throw runtime_error("short bitmap");
       if(k==bytes-1&&!v)throw runtime_error("nonminimal bitmap");
       while(v){int b=countr_zero((unsigned)v),idx=8*k+b;
         if(idx>=(int)planes.size()||!addWitness(truth,lut,planes[idx]))throw runtime_error("rank");wits++;v&=v-1;}}
     for(int k=0;k<WDS;k++){uint64_t mask=k==WDS-1?(1ULL<<(NPROBE%64))-1:~0ULL;
       if((truth[k]&mask)!=mask)throw runtime_error("false polynomial identity");}
     count++;
   }
   if(in.get()!=EOF)throw runtime_error("extra data");ofstream out(log.string()+".tmp");
   out<<s.id<<' '<<job.start<<' '<<job.end<<' '<<count<<' '<<wits<<'\n';
   for(size_t i:pending)out<<"pending "<<i<<' '<<s.reps[i]<<'\n';
   out.close();if(!out)throw runtime_error("receipt");fs::rename(log.string()+".tmp",log);
   size_t total=done.fetch_add(job.end-job.start)+(job.end-job.start);
   lock_guard<mutex> hold(mu);cout<<s.id<<' '<<job.start<<' '<<job.end<<' '<<count<<' '<<wits<<' '<<total<<' '
     <<chrono::duration<double>(chrono::steady_clock::now()-clk).count()<<endl;
  }
 };
 vector<thread> threads;for(int k=0;k<workers;k++)threads.emplace_back(worker);for(auto &t:threads)t.join();
}
