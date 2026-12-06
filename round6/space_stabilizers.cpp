#define main classification_main
#include "pencil_independent.cpp"
#undef main
int main(){
    groups();readRepresentatives();
    for(auto const&[ref,r]:reps){
        std::vector<int> codes;
        for(auto j:r.stab){
            auto& g=gl[j].forward;codes.push_back(g[1]+16*g[2]+256*g[4]+4096*g[8]);
        }
        std::sort(codes.begin(),codes.end());
        std::cout<<ref<<' '<<(r.elems.size()==8?3:4);
        for(auto c:codes)std::cout<<' '<<c;
        std::cout<<'\n';
    }
}
