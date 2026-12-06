// Produce transport witnesses in both stages of the finite pencil classification.
#define main unused_pencil_audit
#include "pencil_independent.cpp"
#undef main
int pack(gmap const&g){return g[1]|(g[2]<<4)|(g[4]<<8)|(g[8]<<12);}
int main(){
 groups();readRepresentatives();map<uint64_t,pair<uint64_t,int>> spaceWitness;
 for(auto const&[ref,R]:reps)for(int j=0;j<int(gl.size());j++){
  space v;for(int b:R.elems)v.push_back(conjugate(b,gl[j]));spaceWitness.try_emplace(key(v),ref,j);}
 ifstream sf("pencil/spaces.txt");ofstream reduced("pencil/space_witness.tsv");int w,r;while(sf>>w>>r){
  space b(r);for(auto&m:b)sf>>m;auto v=closure(b);auto [ref,g]=spaceWitness.at(key(v));
  uint32_t prefix=0;for(int a=1;a<=7;a++){int s=0;for(int m:v)s|=1<<leftMap(m,a);
   int l=0;for(int j=1;j<16;j++){bool ann=true;for(int i=0;i<16;i++)if((s>>i&1)&&bit(j,i))ann=false;if(ann){check(!l);l=j;}}
   prefix|=l<<(4*(a-1));}
  reduced<<prefix<<' '<<w<<' '<<r<<' '<<key(v)<<' '<<ref<<' '<<pack(gl[g].forward)<<'\n';
 }
 struct Cert{uint32_t code,ip,op;};ifstream cf("pencil/usable.bin",ios::binary),wt("pencil/post_witness.bin",ios::binary);
 map<uint64_t,Cert> covered;uint64_t k;Cert c;while(cf.read((char*)&k,8)){wt.read((char*)&c,12);covered.emplace(k,c);}
 ifstream pf("pencil/post_reps.bin",ios::binary);vector<uint64_t> post;while(pf.read((char*)&k,8))post.push_back(k);
 ofstream lab("pencil/label_witness.bin",ios::binary),info("pencil/label_ledger.tsv");
 for(auto const&[ref,R]:reps){if(R.elems.size()!=16)continue;
  int num=0;array<uint16_t,16> rows{};
  // The parametrizing row matrices use the sorted element coordinates of R.
  for(auto const&T:gl){for(int x=0;x<16;x++)rows[x]=R.elems[T.forward[x]];
   bool viable=true;for(int x=1;x<16&&viable;x++){int i=0;for(int y=1;y<16;y++)if(!leftMap(rows[y],x))i=y;check(i);viable=leftMap(rows[x],i)!=0;}
   if(!viable)continue;int how=0;uint32_t t=pack(T.forward);
   for(int j:R.stab){uint64_t raw=0;for(int b=0;b<4;b++)raw|=uint64_t(conjugate(rows[gl[j].inv[1<<b]],gl[j]))<<(16*b);
    auto it=covered.find(raw);if(it==covered.end())continue;how++;auto e=it->second;
    gmap inp{},out{};for(int x=0;x<16;x++){
     inp[x]=leftMap(e.ip,gl[j].forward[x]);
     out[x]=gl[j].inv[leftMap(e.op,x)];}
    uint64_t p=post[e.code];int I=pack(inp),O=pack(out);for(int a=0;a<4;a++)for(int b=0;b<4;b++){int x=inp[1<<a],y=inp[1<<b],s=0;for(int u=0;u<4;u++)if(x>>u&1)s^=leftMap((p>>(16*u))&65535,y);
     check(out[s]==leftMap(rows[1<<a],1<<b));}
    uint32_t ws[]={t,e.code,uint32_t(I),uint32_t(O)};lab.write((char*)&ref,8);lab.write((char*)ws,16);break;
   }
   check(how==1);num++;
  }
  info<<ref<<' '<<num<<'\n';
 }
}
