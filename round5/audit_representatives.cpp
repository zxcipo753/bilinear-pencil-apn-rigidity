// Check each serialized representative is the distinct lexicographic minimum of its actual orbit.
// Burnside gives the number of disjoint orbits independently in orbit_audit.cpp.
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Op=array<unsigned,16>;
unsigned m[16][16],scaled[16][65536],canonical[65536],pivot[65536];
unsigned act(const Op &g,unsigned u){
 unsigned w=0;while(u){w^=g[countr_zero(u)];u&=u-1;}return w;
}
int main(){
 ifstream src("actions.txt"),counts("burnside.log");
 for(auto&r:m)for(auto&v:r)src>>v;
 for(int a=0;a<16;a++)for(int u=0;u<65536;u++)for(int j=0;j<4;j++)scaled[a][u]|=m[a][u>>(4*j)&15]<<(4*j);
 for(unsigned u=1;u<65536;u++){
   int p=countr_zero(u)/4;pivot[u]=p;
   int d=(u>>(4*p))&15,k=1;while(m[k][d]!=1)k++;
   canonical[u]=scaled[k][u];}
 for(int s=0;s<5;s++){
   int sh,n,t,sh2,n2,expected,def;src>>sh>>n;counts>>sh2>>n2>>expected>>def;
   if(sh!=sh2||n!=n2)throw runtime_error("shapes");for(int i=0;i<8;i++)src>>t;
   vector<array<unsigned,65536>> lut(n);
   for(auto&G:lut){Op g;for(auto&c:g)src>>c;for(unsigned u=1;u<65536;u++)G[u]=G[u&(u-1)]^g[countr_zero(u)];}
   ifstream file("orbits-"+to_string(sh)+".bin",ios::binary);
   uint32_t rep=0,last=0;int num=0;unsigned long long sum=0;
   while(file.read((char*)&rep,4)){
     unsigned v=rep>>16,u=rep&65535,stabilizer=0;
     if(rep<=last||!v||canonical[v]!=v)throw runtime_error("not sorted or normalized");
     for(const auto &G:lut){
       unsigned y=canonical[G[v]],x=G[u];x^=scaled[(x>>(4*pivot[y]))&15][y];
       uint32_t key=(y<<16)|x;
       if(key<rep)throw runtime_error("not the minimum");
       stabilizer+=key==rep;
     }
     if(!stabilizer||n%stabilizer)throw runtime_error("orbit size");
     sum+=n/stabilizer;num++;last=rep;
   }
   if(num!=expected||sum!=17895424)throw runtime_error("coverage");
   cout<<sh<<" distinct canonical representatives "<<num<<" orbit-size sum "<<sum<<'\n';
 }
}
