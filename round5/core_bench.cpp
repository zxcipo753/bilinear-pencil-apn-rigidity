#define main previous_sieve
#include "../round4/cubic_sieve.cpp"
#undef main
#include <chrono>
int main(int argc,char**argv){
 if(argc!=5)return 1;init();std::ifstream data(argv[1]),raw(argv[2],std::ios::binary);
 if(!data||!raw)return 1;int shape=std::stoi(argv[3]),limit=std::stoi(argv[4]),n,c[8],e[]={11,26,41,56,131,146,161,176};
 for(int i=0;i<256;i++)data>>n;
 for(int id=0,maps;id!=shape;){data>>id>>maps;for(int &v:c)data>>v;if(id!=shape)for(int j=0;j<maps*16;j++)data>>n;}
 int K[16],t=0;for(int x=0;x<256;x++)if(powerTable[16][x]==x)K[t++]=x;
 int theta=2;auto embed=[&](int x){return K[x%16]^mul[theta][K[x/16]];};
 Bytes H{};for(int x=0;x<256;x++)for(int i=0;i<8;i++)H[x]^=mul[c[i]][powerTable[e[i]][x]];
 auto clk=std::chrono::steady_clock::now();int wins=0;long long directions=0;
 for(int i=0;i<limit;i++){
   uint32_t z;if(!raw.read((char*)&z,4))return 1;int u=z&65535,v=z>>16;
   Bytes lut{};for(int x=0;x<256;x++){
     int f=mul[embed(u%256)][powerTable[21][x]]^mul[embed(u/256)][powerTable[76][x]];
     int g=mul[embed(v%256)][powerTable[21][x]]^mul[embed(v/256)][powerTable[76][x]];
     lut[x]=H[x]^f^powerTable[16][f]^mul[theta][g^powerTable[16][g]];
   }
   auto out=test(lut);if(!out.cert.empty())wins++;directions+=out.cert.size();
 }
 std::cout<<limit<<" checked "<<wins<<" XOR refutations "<<directions<<" directions seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-clk).count()<<'\n';
}
