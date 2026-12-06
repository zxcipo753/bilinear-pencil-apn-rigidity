#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
// Count unordered chords of the actual open permutation. No graph-displacement
// test, table-difference loop or vectorized finite-field library is used here.
int main(){
    std::ifstream records("pencil/exceptions.txt"),ledger("pencil/opened_witnesses.tsv");
    std::string head;std::getline(ledger,head);std::map<int,int>hist;int id;std::uint64_t p,q,w;
    while(records>>id>>p>>q>>w){
        std::array<std::array<int,16>,16> rows{};
        for(int x=0;x<16;x++){
            unsigned m=0;for(int k=0;k<4;k++)if(x>>k&1)m^=(p>>(16*k))&65535;
            rows[x][0]=int(q>>(4*x)&15);
            for(int y=1;y<16;y++){
                int j=std::countr_zero(unsigned(y)),v=1<<j;
                rows[x][y]=rows[x][y^v]^v^((m>>(4*j))&15);
            }
        }
        std::array<int,256> perm;perm.fill(-1);
        for(int x=0;x<16;x++)for(int y=0;y<16;y++){
            int i=16*rows[x][y]+x;if(perm[i]>=0)throw std::runtime_error("row not invertible");
            perm[i]=16*rows[y][x]+y;
        }
        std::array<std::uint8_t,65536> chords{};
        for(int i=0;i<256;i++)for(int j=0;j<i;j++)chords[((i^j)<<8)|(perm[i]^perm[j])]++;
        int value=2*int(*std::max_element(chords.begin(),chords.end()));
        int idx,a,b,c,d,dy,delta;std::uint64_t qkey;
        if(!(ledger>>idx>>qkey>>a>>b>>c>>d>>dy>>delta)||idx!=id||q!=qkey||delta!=value||value<4||
           (a^b)!=(c^d)||dy!=(perm[a]^perm[b])||dy!=(perm[c]^perm[d]))throw std::runtime_error("opened certificate mismatch");
        hist[value]++;
    }
    int recordsCount=0;for(auto [v,n]:hist){std::cout<<v<<" "<<n<<'\n';recordsCount+=n;}
    if(recordsCount!=464)return 1;
}
