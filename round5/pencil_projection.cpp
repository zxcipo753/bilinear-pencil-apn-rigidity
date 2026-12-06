#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// Directly compute unordered graph displacements in each axis direction.
int main() {
    std::ifstream input("pencil_fibres.txt");
    std::string title;
    std::getline(input, title);
    unsigned pencil, orbit, count, oldSolutions;
    std::cout << "pencil translate_span APN_offsets graph_axis\n";
    while (input >> pencil >> orbit >> count >> oldSolutions) {
        unsigned bilinear[8][8]{};
        for (unsigned x=0; x<8; ++x)
            for (unsigned y=0; y<8; ++y)
                for (unsigned i=0; i<3; ++i)
                    for (unsigned j=0; j<3; ++j)
                        if ((x&(1U<<i)) && (y&(1U<<j)))
                            bilinear[x][y] ^= pencil>>(9*i+3*j)&7U;
        unsigned annihilators=0;
        for (unsigned mask=0; mask<8; ++mask) {
            bool orthogonal=true;
            for (unsigned a=1; a<8; ++a)
                for (unsigned k=1; k<8; ++k)
                    if (!bilinear[k][a] && std::popcount(mask&bilinear[a][k])%2)
                        orthogonal=false;
            annihilators+=orthogonal;
        }
        unsigned apn=0, axis=0;
        for (unsigned offset=0; offset<4096; ++offset) {
            unsigned q[8]{};
            constexpr unsigned places[]={3,5,6,7};
            for (unsigned j=0; j<4; ++j) q[places[j]]=offset>>(3*j)&7U;
            bool apnOK=true, axisOK=true;
            for (unsigned a=1; a<8; ++a) {
                unsigned imageMask=0;
                std::array<unsigned,8> graphMask{};
                for (unsigned y=0; y<8; ++y) if (y<(y^a)) {
                    unsigned value=q[y]^q[y^a];
                    imageMask|=1U<<value;
                    for (unsigned x=0; x<8; ++x) {
                        const unsigned u=a^bilinear[x][a], v=value^bilinear[y][x]^bilinear[y^a][x];
                        if (graphMask[u] & (1U<<v)) axisOK=false;
                        graphMask[u]|=1U<<v;
                    }
                }
                apnOK &= std::popcount(imageMask)==4;
            }
            apn+=apnOK;axis+=axisOK;
        }
        if (!std::has_single_bit(annihilators)) throw std::runtime_error("invalid annihilator cardinality");
        std::cout<<pencil<<' '<<3-std::countr_zero(annihilators)<<' '<<apn<<' '<<axis<<'\n';
    }
    if (input.bad()) return 1;
}
