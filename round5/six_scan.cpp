#define main round4_generator
#include "../round4/cubic_sieve.cpp"
#undef main
int main(){
  init();
  std::ifstream in("six_cores.txt"); std::ofstream out("six_xor.txt");
  int id,size,marks; const int J[]={11,26,41,56,131,146,161,176};
  while(in>>id>>size>>marks){
    Bytes lut{};
    for (int e:J){int c; in>>c; for(int x=0;x<256;x++)lut[x]^=mul[c][powerTable[e][x]];}
    auto r=test(lut);out<<id;for(int p:r.cert)out<<' '<<p;out<<'\n';
    std::cout<<id<<' '<<size<<' '<<r.rank<<' '<<r.seen<<' '<<r.cert.size()<<'\n';
    if(r.cert.empty())return 1;
  }
  return in.eof()?0:2;
}
