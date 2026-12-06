// Independent cover by prescribing right null-vectors for output characters.
// All possible matrices are recovered row by row and all subspaces are cut
// out by zero, one, or two dual equations on that concrete solution space.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
void check(bool v){if(!v)throw runtime_error("independent pencil coverage");}
int bit(int x,int y){return popcount(unsigned(x&y))%2;}
using gmap=array<uint8_t,16>;struct G{gmap forward{},inv{},dual{};};
vector<G> gl;vector<int> groupH;
int leftMap(int m,int x){int t=0;for(int y=0;y<4;y++)t^= ((x>>y)&1)*((m>>(4*y))&15);return t;}
uint16_t trans(int m){int r=0;for(int x=0;x<4;x++)for(int y=0;y<4;y++)r|=((m>>(4*x+y))&1)<<(4*y+x);return r;}
uint16_t conjugate(int m,G const&g){int n=0;for(int j=0;j<4;j++)n|=int(g.forward[leftMap(m,g.inv[1<<j])])<<(4*j);return n;}
using space=vector<uint16_t>;
space closure(space bs){space s{0};for(int b:bs){int n=s.size();for(int i=0;i<n;i++)s.push_back(s[i]^b);}sort(s.begin(),s.end());return s;}
uint64_t key(space s){
 sort(s.begin(),s.end());int n=1,k=0;uint64_t v=0;
 for(unsigned i=1;i<s.size();i<<=1){v|=uint64_t(s[i])<<(16*k);k++;}
 return v;
}
struct Rep{space elems;vector<int> stab;};map<uint64_t,Rep> reps;unordered_set<uint64_t> allSpaces;
void readRepresentatives(){
 ifstream f("pencil/classes.txt");string line;
 while(getline(f,line)){istringstream in(line);int r;in>>r;space bs(r);for(auto&z:bs)in>>z;
  space s=closure(bs);auto id=key(s);check(!reps.count(id));Rep h{s,{}};unordered_set<uint64_t> orb;
  for(int j=0;j<int(gl.size());j++){space out;for(auto z:s)out.push_back(conjugate(z,gl[j]));auto k=key(out);orb.insert(k);if(k==id)h.stab.push_back(j);}
  check(orb.size()*h.stab.size()==20160);for(auto k:orb)check(allSpaces.insert(k).second);reps.emplace(id,h);
 }
 check(reps.size()==76);
}
long long partials=0,partialClasses=0,complete=0,byDim[7]{},valid[5]{};
unordered_set<uint32_t> covered;
int rad[16];
void process(int weight){
 complete+=weight;space S;
 // Rows of M are the four vectors m_i satisfying (sum of selected rows) . rad[lambda]=0.
 for(int a=0;a<16;a++)if(!bit(a,rad[1]))
 for(int b=0;b<16;b++)if(!bit(b,rad[2])&&!bit(a^b,rad[3]))
 for(int c=0;c<16;c++)if(!bit(c,rad[4])&&!bit(c^a,rad[5])&&!bit(c^b,rad[6])&&!bit(c^b^a,rad[7]))
 for(int d=0;d<16;d++){
  int rows[]={d,d^a,d^b,d^b^a,d^c,d^a^c,d^b^c,d^a^b^c};bool ok=true;
  for(int j=0;j<8&&ok;j++)ok=!bit(rows[j],rad[8+j]);if(ok)S.push_back(trans(a|(b<<4)|(c<<8)|(d<<12)));
 }
 sort(S.begin(),S.end());check(has_single_bit(S.size()));int d=countr_zero(unsigned(S.size()));check(d<=5);byDim[d]+=weight;if(d<3)return;
 int eval[32][16]{};for(int a=1;a<16;a++){int s=0;for(int v=0;v<int(S.size());v++){eval[v][a]=leftMap(S[v],a);s|=1<<eval[v][a];}if(popcount(unsigned(s))!=8)return;}
 for(int i=0;i<int(S.size());i++)for(int j=0;j<i;j++)check((S[i]^S[j])==S[i^j]);
 for(int u=0;u<int(S.size());u++)for(int v=0;v<int(S.size());v++){
  if(u&&(v<=u||v>=(u^v)))continue;
  int r=d-(u!=0)-(v!=0);if(r!=3&&r!=4)continue;
  space w;unsigned vals[16]{};
  for(int i=0;i<int(S.size());i++)if(!bit(i,u)&&!bit(i,v)){w.push_back(S[i]);for(int a=1;a<16;a++)vals[a]|=1<<eval[i][a];}
  bool good=true;for(int a=1;a<16;a++)good&=popcount(vals[a])==8;
  if(good){check(allSpaces.contains(key(w)));valid[r]+=weight;}
 }
}
void assign(int mask,unsigned used,uint32_t packed,int weight){
 if(mask==8){
  partials++;if(covered.contains(packed))return;
  weight=0;for(int j:groupH){uint32_t s=0;for(int l=1;l<8;l++)s|=uint32_t(gl[j].forward[rad[l]])<<(4*(gl[j].dual[l]-1));weight+=covered.insert(s).second;}
  partialClasses++;
 }
 if(mask==16){process(weight);return;}
 for(int v=1;v<16;v++)if(!(used>>v&1)&&bit(mask,v)){rad[mask]=v;assign(mask+1,used|(1<<v),mask<8?packed|(uint32_t(v)<<(4*(mask-1))):packed,weight);}
}
void groups(){
 for(int a=1;a<16;a++)for(int b=1;b<16;b++)if(b!=a)for(int c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))
 for(int d=1;d<16;d++){int m=a|(b<<4)|(c<<8)|(d<<12);G g;int bits=0;for(int v=0;v<16;v++){int u=leftMap(m,v);g.forward[v]=u;g.inv[u]=v;bits|=1<<u;}if(bits!=65535)continue;
  for(int l=0;l<16;l++)for(int j=0;j<4;j++)g.dual[l]|=bit(l,g.inv[1<<j])<<j;
  if(g.dual[1]<8&&g.dual[2]<8&&g.dual[4]<8)groupH.push_back(gl.size());gl.push_back(g);}
 check(gl.size()==20160&&groupH.size()==1344);
}
void labels(){
 unordered_set<uint64_t> span,good;for(auto item:{pair{"pencil/span_classes.bin",&span},pair{"pencil/usable.bin",&good}}){ifstream f(item.first,ios::binary);uint64_t z;while(f.read((char*)&z,8))check(item.second->insert(z).second);}
 const size_t ns=span.size(),ng=good.size();long long mass=0,mGood=0;
 for(auto&[id,R]:reps){
  auto const&W=R.elems;int n=W.size();unordered_set<uint64_t> tested;
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++)for(int d=0;d<n;d++){
   int tl[]={a,b,c,d};uint64_t p=0;for(int j=0;j<4;j++)p|=uint64_t(W[tl[j]])<<(16*j);if(tested.contains(p))continue;
   int row[16],mask=0;for(int x=0;x<16;x++){int v=0;for(int j=0;j<4;j++)if(x>>j&1)v^=tl[j];mask|=1<<v;row[x]=W[v];}if(popcount(unsigned(mask))!=n)continue;
   vector<int> ks;int hspan=1;bool usable=true;
   for(int x=1;x<16;x++){int k=0;for(int i=1;i<16;i++)if(!leftMap(row[i],x)){check(!k);k=i;}check(k);int v=leftMap(row[x],k);usable&=v!=0;
    int s=hspan;for(int i=0;i<16;i++)if(s>>i&1)hspan|=1<<(i^v);}
   if(popcount(unsigned(hspan))<4)continue;
   set<uint64_t> orb;for(int j:R.stab){uint64_t t=0;for(int b=0;b<4;b++)t|=uint64_t(conjugate(row[gl[j].inv[1<<b]],gl[j]))<<(16*b);orb.insert(t);tested.insert(t);}
   int members=0,membersGood=0;for(auto t:orb){members+=span.erase(t);membersGood+=good.erase(t);}
   check(members==1&&membersGood==int(usable));mass+=(20160/R.stab.size())*orb.size();if(usable)mGood+=(20160/R.stab.size())*orb.size();
  }
 }
 check(span.empty()&&good.empty());cout<<"span classes "<<ns<<" labelled "<<mass<<" usable classes "<<ng<<" labelled "<<mGood<<endl;
}
int main(){groups();readRepresentatives();assign(1,0,0,1);check(partials==covered.size()&&allSpaces.size()==valid[3]+valid[4]);
 cout<<"dual-flag prefixes "<<partials<<" prefix classes "<<partialClasses<<" full matchings "<<complete<<endl;
 for(int i=1;i<=5;i++)cout<<"solution dimension "<<i<<' '<<byDim[i]<<endl;
 cout<<"rank three spaces "<<valid[3]<<" rank four spaces "<<valid[4]<<" conjugacy classes "<<reps.size()<<endl;labels();return 0;}
