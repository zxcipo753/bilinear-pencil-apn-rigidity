#include <array>
#include <iostream>
#include <vector>
using namespace std;
int main(){
  unsigned char tab[512][8];vector<int> good;bool ok[512]={};
  for(int M=0;M<512;M++){
    int mask=0;
    for(int y=0;y<8;y++){int z=0;for(int j=0;j<3;j++)if(y>>j&1)z^=(M>>(3*j))&7;
      tab[M][y]=z;mask|=1<<(y^z);}
    if(mask==255){ok[M]=true;good.push_back(M);}
  }
  long long all=0,injective=0,noCommon=0,necessary=0;
  for(int i:good)for(int j:good)if(ok[i^j])for(int k:good)if(ok[i^k]&&ok[j^k]&&ok[i^j^k]){
    int rows[]={0,i,j,i^j,k,i^k,j^k,i^j^k};all++;
    bool inj=true;for(int x=1;x<8;x++)inj&=rows[x]!=0;injective+=inj;
    bool found=false,rank=true;
    for(int a=1;a<8;a++){int kernels=0;for(int b=1;b<8;b++)if(!tab[rows[b]][a]){kernels++;if(!tab[rows[a]][b])found=true;}rank&=kernels==1;}
    if(!found){if(noCommon==0)cout<<"example "<<i<<' '<<j<<' '<<k<<'\n';noCommon++;necessary+=rank;}
  }
  cout<<"normalized pencils "<<all<<" injective "<<injective<<" without mutual pair "<<noCommon<<" also corank one "<<necessary<<'\n';
}
