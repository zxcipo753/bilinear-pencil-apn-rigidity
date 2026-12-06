#define main previous_driver
#include "pencil_independent.cpp"
#undef main
struct Keeper{uint64_t target;uint16_t transform;};
int packMap(gmap const&g){return g[1]|(g[2]<<4)|(g[4]<<8)|(g[8]<<12);}
int main(){
 groups();readRepresentatives();
 unordered_map<uint64_t,Keeper> transport;map<uint64_t,vector<uint16_t>> alt;
 for(auto const&[k,R]:reps){
  if(R.elems.size()!=16)continue;
  for(int i=0;i<int(gl.size());i++){space w;for(auto m:R.elems)w.push_back(conjugate(m,gl[i]));transport.emplace(key(w),Keeper{k,(uint16_t)i});}
  int s[16]{};for(int a=1;a<16;a++)for(auto m:R.elems)s[a]|=1<<leftMap(m,a);
  for(int i=0;i<int(gl.size());i++){bool good=true;for(int a=1;a<16&&good;a++)good=!(s[a]>>gl[i].forward[a]&1);if(good)alt[k].push_back(i);}
  check(alt[k].size()==16||alt[k].size()==32);
 }
 ifstream f("pencil/usable.bin",ios::binary);vector<uint64_t> B;unordered_map<uint64_t,int> index;uint64_t z;
 while(f.read((char*)&z,8)){index.emplace(z,B.size());B.push_back(z);}
 vector<int> what(B.size(),-1);ofstream transfers("pencil/post_witness.bin",ios::binary),record("pencil/post_reps.bin",ios::binary);
 using Wtn=array<uint32_t,3>;vector<Wtn> ws(B.size());
 long long n=0;map<int,int> hist;
 for(int i=0;i<int(B.size());i++)if(what[i]<0){uint64_t b=B[i];array<int,16> rows{};
  for(int x=1;x<16;x++)rows[x]=rows[x&(x-1)]^((b>>(16*countr_zero(unsigned(x))))&65535);
  space s(rows.begin(),rows.end());auto keyW=key(s);check(reps.contains(keyW));
  int ord=n++;record.write((char*)&b,8);set<int> orbit;
  for(int aid:alt[keyW]){
   // Substitute the output basis A^-1, then transport the new row space to its catalogued representative.
   array<int,16> post{};for(int x=0;x<16;x++){int m=0;for(int j=0;j<4;j++)m|=int(gl[aid].inv[leftMap(rows[x],1<<j)])<<(4*j);post[x]=m;}
   auto dst=transport.at(key(space(post.begin(),post.end())));
   auto tr=gl[dst.transform];G g{};g.forward=tr.inv;g.inv=tr.forward;
   for(auto h:reps.at(dst.target).stab){gmap pin{},pout{};
    for(int x=0;x<16;x++){pin[x]=tr.forward[gl[h].inv[x]];pout[x]=gl[h].forward[g.forward[gl[aid].inv[x]]];}
    uint64_t v=0;for(int j=0;j<4;j++)for(int l=0;l<4;l++)v|=uint64_t(pout[leftMap(rows[pin[1<<j]] ,pin[1<<l])])<<(16*j+4*l);
    auto it=index.find(v);if(it==index.end())continue;
    int dest=it->second;check(what[dest]==-1||what[dest]==ord);what[dest]=ord;orbit.insert(dest);ws[dest]={(uint32_t)ord,(uint32_t)packMap(pin),(uint32_t)packMap(pout)};
   }
  }
  check(what[i]==ord);hist[orbit.size()]++;
 }
 for(auto w:ws)transfers.write((char*)w.data(),12);
 cout<<"two-sided tensor representatives "<<n<<" covered "<<B.size()<<endl;for(auto [sz,k]:hist)cout<<"reduced class size "<<sz<<" count "<<k<<endl;
}
