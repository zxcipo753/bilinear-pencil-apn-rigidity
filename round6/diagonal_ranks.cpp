#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
int main(int argc,char**argv){
    if(argc!=2)return 1;
    std::ifstream in(argv[1],std::ios::binary);
    if(!in)return 2;
    std::array<std::uint64_t,5> hist{};std::uint64_t p;
    while(in.read(reinterpret_cast<char*>(&p),sizeof(p))){
        std::array<int,4> piv{};int rank=0;
        for(unsigned a=1;a<16&&rank<4;a++){
            int value=0;
            for(int j=0;j<4;j++)for(int k=0;k<4;k++)
                if((a>>j&1)&&(a>>k&1))value^=(p>>(16*j+4*k))&15;
            while(value){
                unsigned lead=std::bit_width(unsigned(value))-1;
                if(!piv[lead]){piv[lead]=value;rank++;break;}value^=piv[lead];
            }
        }
        hist[rank]++;
    }
    for(int r=0;r<=4;r++)std::cout<<r<<" "<<hist[r]<<"\n";
}
