// The per-core eliminator is the Round 4 reference generator.
// Shards are indexed by the deterministic representatives in orbits-S.bin.
#define main round_four_entry_point
#include "../round4/cubic_sieve.cpp"
#undef main
#include <atomic>
#include <chrono>
#include <filesystem>
#include <mutex>
#include <thread>
namespace fs=std::filesystem;
namespace {
struct ShapeData {int id;Bytes H;std::vector<uint32_t> reps;};
struct Job {int shape;size_t begin,end;};
constexpr size_t batchSize=8192;
int planeId[65536],K[16],embed[256];
uint8_t trace21[256][256],trace76[256][256],thetaMultiple[256];
void put16(std::ostream &s,unsigned v){s.put(v&255);s.put((v>>8)&255);}
}
#ifndef APN_SHAPE_COUNT
#define APN_SHAPE_COUNT 5
#endif
int main(int argc,char **argv){
 if(argc!=4){std::cerr<<"usage: boundary_scan directory threads limit-per-shape (0 for all)\n";return 2;}
 fs::path work=argv[1];const int workers=std::stoi(argv[2]);size_t limit=std::stoul(argv[3]);
 init();int n=0;for(int x=0;x<256;x++)if(powerTable[16][x]==x)K[n++]=x;
 std::fill(planeId,planeId+65536,-1);
 for(int i=0;i<(int)planes.size();i++)planeId[planes[i].a*256+planes[i].b]=i;
 for(int a=0;a<256;a++){embed[a]=K[a%16]^mul[2][K[a/16]];thetaMultiple[a]=mul[2][a];
   for(int x=0;x<256;x++){int c=mul[embed[a]][powerTable[21][x]],d=mul[embed[a]][powerTable[76][x]];
     trace21[a][x]=c^powerTable[16][c];trace76[a][x]=d^powerTable[16][d];}}
 std::ifstream actions(work/"actions.txt");for(int i=0;i<256;i++)actions>>n;
 std::vector<ShapeData> shapes;std::vector<Job> jobs;int es[]={11,26,41,56,131,146,161,176};
 fs::create_directories(work/"certificates");
 for(int k=0;k<APN_SHAPE_COUNT;k++){
   int id,num,c[8];actions>>id>>num;for(int &z:c)actions>>z;
   for(int j=0;j<16*num;j++)actions>>n;
   ShapeData sh{id,{},{}};
   for(int x=0;x<256;x++)for(int t=0;t<8;t++)sh.H[x]^=mul[c[t]][powerTable[es[t]][x]];
   std::ifstream f(work/("orbits-"+std::to_string(id)+".bin"),std::ios::binary);
   uint32_t z;while((!limit||sh.reps.size()<limit)&&f.read((char*)&z,4))sh.reps.push_back(z);
   if(sh.reps.empty())return 2;
   for(size_t i=0;i<sh.reps.size();i+=batchSize)jobs.push_back({k,i,std::min(i+batchSize,sh.reps.size())});
   shapes.push_back(std::move(sh));
 }
 // Round-robin by shard number so early diagnostics cover all five shapes.
 std::sort(jobs.begin(),jobs.end(),[](auto a,auto b){return std::pair(a.begin,a.shape)<std::pair(b.begin,b.shape);});
 std::atomic<size_t> next=0,processed=0,found=0;std::mutex log;auto clk=std::chrono::steady_clock::now();
 auto run=[&]{
  for(;;){size_t j=next++;if(j>=jobs.size())return;auto job=jobs[j];const auto &s=shapes[job.shape];
    std::string stem=std::to_string(s.id)+"-"+std::to_string(job.begin)+"-"+std::to_string(job.end);
    fs::path dest=work/"certificates"/(stem+".bits");
    if(fs::exists(dest)){processed+=job.end-job.begin;continue;}
    const auto temp=dest.string()+".partial";std::ofstream out(temp,std::ios::binary);
    if(!out)throw std::runtime_error("cannot create certificate shard");
    uint64_t wins=0,wits=0;Bytes lut{};
    for(size_t i=job.begin;i<job.end;i++){
      uint32_t z=s.reps[i];int p=z&255,q=(z>>8)&255,r=(z>>16)&255,t=z>>24;
      for(int x=0;x<256;x++)lut[x]=s.H[x]^trace21[p][x]^trace76[q][x]^thetaMultiple[trace21[r][x]^trace76[t][x]];
      auto result=test(lut);
      if(result.cert.empty()){put16(out,0);continue;}
      int last=planeId[result.cert.back()];int bytes=last/8+1;std::array<uint8_t,(maxPlanes+7)/8> bits{};
      for(int ab:result.cert){int w=planeId[ab];if(w<0)throw std::runtime_error("unknown plane");bits[w/8]|=1<<(w%8);}
      put16(out,bytes);out.write((char*)bits.data(),bytes);wins++;wits+=result.cert.size();
    }
    out.close();if(!out)throw std::runtime_error("write failed");fs::rename(temp,dest);
    size_t total=processed.fetch_add(job.end-job.begin)+(job.end-job.begin);found+=wins;
    std::lock_guard<std::mutex> hold(log);
    std::cout<<s.id<<' '<<job.begin<<' '<<job.end<<' '<<wins<<' '<<wits<<' '<<total<<' '
       <<std::chrono::duration<double>(std::chrono::steady_clock::now()-clk).count()<<std::endl;
  }
 };
 std::vector<std::thread> pool;for(int k=0;k<workers;k++)pool.emplace_back(run);for(auto &t:pool)t.join();
}
