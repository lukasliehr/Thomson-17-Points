// Decode graph6, apply the combinatorial conditions and test reusable inequalities.
#include <bit>
#include <cassert>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
int main(int argc,char**argv){
    assert(argc==4);
    ifstream in(argv[1]);
    assert(in);
    vector<array<int64_t,71>> parts;
    int64_t w[71][16]={};
    array<int64_t,71> t;
    int l=0;
    while(in>>t[0]){
        assert(l<16);
        for(int i=1;i<=70;i++)assert(in>>t[i]);
        for(int i=0;i<=70;i++)w[i][l]=t[i];
        l++;
    }
    assert(in.eof()&&l>=1);
    FILE* out[7];
    for(int k=0;k<7;k++){
        out[k]=fopen((string(argv[2])+to_string(k)+".g6").c_str(),"wb"); assert(out[k]);
    }
    int cap=stoi(argv[3]);
    assert(7<=cap&&cap<=9);
    unsigned char key[25];
    long long all=0,H0[7]={},valid[7]={},left[7]={};
    while(auto sz=fread(key,1,25,stdin)){
        assert(sz==25 && key[0]==80 && key[24]==10 && ((key[23]-63)&3)==0);
        unsigned g[17]={};int m=0,t3=0;
        for(int j=1,k=0;j<17;j++)for(int i=0;i<j;i++,k++){
            int b=key[1+k/6]-63;assert(0<=b&&b<64);
            if((b>>(5-k%6))&1) g[i]|=1u<<j,g[j]|=1u<<i,m++;
        }
        int d[17],v=0;
        for(int i=0;i<17;i++){
            d[i]=popcount(g[i]);assert(d[i]>=4&&d[i]<=6);
            v+=d[i]==4;
            for(unsigned a=g[i]&((1u<<i)-1);a;a&=a-1)t3+=popcount(g[i]&g[countr_zero(a)]);
        }
        int r=45-m;
        assert(0<=r&&r<=6&&t3%3==0);
        ++all;
        int H=t3/3-2*m+60;
        assert(H==0||H==1); if(H)continue;
        H0[r]++;
        if(v>cap)continue;
        valid[r]++;
        int64_t s[16]; copy(w[0],w[0]+16,s);
        for(int i=1;i<17;i++)for(int j=0;j<i;j++){
            int e=(g[i]>>j)&1, c=popcount(g[i]&g[j]);
            assert(c<=6-4*e);
            auto &a=w[1+35*e+7*(d[i]+d[j]-8)+c];
            for(int k=0;k<16;k++)s[k]+=a[k];
        }
        if(*max_element(s,s+l)>=0)continue;
        ++left[r];assert(fwrite(key,1,25,out[r])==25);
    }
    assert(feof(stdin));
    cout<<"input "<<all<<", tables "<<l<<", n4 cap "<<cap<<"\nD  H=0  valid  left\n";
    for(int k=0;k<=6;k++){
        cout<<k<<" "<<H0[k]<<" "<<valid[k]<<" "<<left[k]<<"\n";
        assert(!fclose(out[k]));
    }
}
