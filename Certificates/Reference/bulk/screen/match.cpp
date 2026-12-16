#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
// Map the 40 candidate edges to a target with at most k missing edges.
// Pole 4 is first. The first cycle is put in canonical dihedral order.
// Edges in the target can be arbitrary. All input graphs have 17 vertices.
struct Match {
    using mask=unsigned;
    static constexpr int N=17;
    static constexpr int ids[N]={4,1,8,16,15,14,2,3,9,6,7,0,11,10,13,12,5};
    int target[N],deg[N],p[N],pc[N],from[N][N];
    bool go(int i,int remain,mask avail) {
        if(i==N)return true;
        int v=ids[i], need=pc[v];
        mask part=avail;
        if(i<=5 && i>=2)part &= ~((2u<<p[1])-1);
        if(i==5)part &= ~((2u<<p[8])-1);
        if(i==16)part &= ~((2u<<p[4])-1);
        mask nbr=0;
        for(int j=0;j<need;j++)nbr|=1u<<p[from[v][j]];
        while(part) {
            int u=__builtin_ctz(part); part&=part-1;
            int miss=need-__builtin_popcount(nbr&target[u]);
            if(miss>remain)continue;
            if(deg[v]-need-__builtin_popcount(avail&target[u])>remain-miss)continue;
            p[v]=u;
            if(go(i+1,remain-miss,avail^(1u<<u)))return true;
        }
        return false;
    }
};
extern "C" int match(const uint8_t*g,const uint8_t*h,int*out,int k) {
    Match q{};
    for(int i=0;i<17;i++) {
        int v=q.ids[i];
        for(int j=0;j<17;j++){
            q.target[v]|=h[17*v+j]<<j;
            q.deg[v]+=g[17*v+j];
            if(j<i && g[17*v+q.ids[j]])q.from[v][q.pc[v]++]=q.ids[j];
        }
    }
    for(int a=0;a<=k;a++)
        if(q.go(0,a,(1u<<17)-1)) {
            std::copy(q.p,q.p+17,out);
            return a;
        }
    return k+1;
}
