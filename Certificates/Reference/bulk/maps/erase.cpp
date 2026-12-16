// Independent coverage checker for the complete 17-point graph lists.
// No graph generated here is discarded on equality of hashes alone.
#define CHECKER
#include "tri.cpp"
#include "prices.h"
#include <omp.h>
#include <atomic>
using namespace std;
struct Edge {
  int a,b;
  Edge()=default;
  Edge(int a,int b):a(a),b(b){}
  explicit Edge(U uv){a=countr_zero(uv); b=countr_zero(uv&(uv-1));}
  U common(const Graph &g) const {return g.a[a]&g.a[b];}
};
struct Quad {Edge e[2];};
struct Counts {Wide paths[7]={},valid[7]={},cut[7]={},priced[7]={},covered[7]={},tried[7]={};};
struct Signature {
  Wide color[17],hash;
  static Wide mix(Wide x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
  Signature(const Graph &g){
    Wide q[17];
    for(int i=0;i<17;i++) {
      U s=0;EACH(j,g.a[i])s+=1u<<(4*(g.degree(j)-4));
      q[i]=mix(s+1);
    }
    hash=0;
    for(int i=0;i<17;i++){
      Wide v=q[i]*0xffabb55ull;
      EACH(j,g.a[i])v+=q[j];
      color[i]=mix(v);
      hash+=color[i];
    }
  }
};
struct Archive {
  vector<Graph> keys;
  unordered_multimap<Wide,int> by_hash;
  void load(const string& path,int deficit){
    FILE *f=fopen(path.c_str(),"rb");assert(f);
    unsigned char s[25];
    for(;;){
      auto got=fread(s,1,sizeof(s),f);
      if(!got)break;
      assert(got==sizeof(s)&&s[0]==80&&s[24]==10);
      Graph g; int k=0;
      for(int j=1;j<17;j++)for(int i=0;i<j;++i,++k){
        auto x=s[k/6+1]; assert(63<=x && x<=126);
        if(((x-63)>>(5-k%6))&1)g.add(i,j);
      }
      int sum=0;
      for(int i=0;i<17;i++){assert(4<=g.degree(i)&&g.degree(i)<=6);sum+=g.degree(i);}
      assert(sum==90-2*deficit&&((s[23]-63)&3)==0);
      by_hash.emplace(Signature(g).hash,(int)keys.size());
      keys.push_back(g);
    }
    assert(feof(f));assert(!fclose(f));
  }
  static bool iso(const Graph& g,const Graph& h,const Signature& s){
    Signature t(h);int p[17];U pool[17];
    for(int i=0;i<17;i++){
      U r=0;for(int j=0;j<17;j++)if(s.color[i]==t.color[j])r|=bit(j);
      if(!r)return false;pool[i]=r;
    }
    auto rec=[&](auto &self,int i,U used)->bool{
      if(i==17){
        // Explicit permutation and every bit, regardless of search decisions.
        U u=0;
        for(int v=0;v<17;v++){
          u|=bit(p[v]);
          for(int w=0;w<17;w++)if(g.edge(v,w)!=h.edge(p[v],p[w]))return false;
        }
        return u==bit(17)-1;
      }
      EACH(j,pool[i]&~used){
        bool ok=true;
        for(int v=0;v<i;v++)if(g.edge(i,v)!=h.edge(j,p[v])){ok=false;break;}
        if(!ok)continue;
        p[i]=j;
        if(self(self,i+1,used|bit(j)))return true;
      }
      return false;
    };
    return rec(rec,0,0);
  }
  bool match(const Graph&g)const{
    Signature s(g);
    auto [first,last]=by_hash.equal_range(s.hash);
    for(auto it=first;it!=last;++it)if(iso(g,keys[it->second],s))return true;
    return false;
  }
};
Archive db;
Prices prices;
bool separating_pair(const Graph& g){
  for(int i=0;i<17;i++)for(int j=0;j<i;j++){
    U left=(bit(17)-1)^bit(i)^bit(j),q=left&-left;
    while(q){
      int a=countr_zero(q);left^=bit(a);
      q=(q|g.a[a])&left;
    }
    if(left)return true;
  }
  return false;
}
struct Traversal {
  Counts tot;
  Graph g;
  Edge edges[48];
  Quad quads[6];
  // Favor filling quadrilaterals at low-degree vertices. All ties are followed.
  Wide score(Edge e)const {
    int a=e.a,b=e.b;
    Wide x=0,y=0;
    EACH(i,g.a[a])x+=1ULL<<(4*(g.degree(i)-4));
    EACH(i,g.a[b])y+=1ULL<<(4*(g.degree(i)-4));
    return (Wide(g.degree(a)+g.degree(b))<<56)+(Wide(g.degree(a)*g.degree(b))<<48)+x+y;
  }
  bool selected(int d)const {
    Wide best=score(quads[d-1].e[0]);
    for(int i=0;i<d;i++)for(Edge e:quads[i].e){
      if(!g.edge(e.a,e.b) && popcount(e.common(g))==2 && score(e)<best)return false;
    }
    return true;
  }
  void walk(int d,int n4,int excess,int length){
    tot.paths[d]++;
    if(!excess && n4<=8){
      tot.valid[d]++;
      if(prices.excluded(g)){tot.priced[d]++;}
      else if(db.match(g)){tot.covered[d]++;}
      else if(separating_pair(g)){tot.cut[d]++;}
      else{
        cerr<<"Unrecognized graph deficit "<<d<<endl;
        for(U a:g.a)cerr<<a<<" ";cerr<<endl;abort();
      }
    }
    if(d==6)return;
    for(int j=0;j<length;j++){
      Edge e=edges[j];
      int x=g.degree(e.a),y=g.degree(e.b);
      if(x<5||y<5)continue;
      int k=n4+(x==5)+(y==5),l=excess-(x>6)-(y>6);
      if(k>8||l>2*(5-d))continue;
      U c=e.common(g);
      if(popcount(c)!=2)continue;
      Edge f(c);
      if(g.edge(f.a,f.b))continue;
      tot.tried[d]++;
      g.del(e.a,e.b);
      quads[d].e[0]=e;quads[d].e[1]=f;
      if(selected(d+1)){
        swap(edges[j],edges[length-1]);
        walk(d+1,k,l,length-1);
        swap(edges[j],edges[length-1]);
      }
      g.add(e.a,e.b);
    }
  }
  void run(const Graph& start){
    g=start;
    int m=0,n4=0,cost=0;
    for(int i=0;i<17;i++){
      n4+=g.degree(i)==4;
      cost+=max(0,g.degree(i)-6);
      assert(g.degree(i)>=4 && g.degree(i)<=12);
      EACH(j,g.a[i]&((1u<<i)-1)){assert(m<48); edges[m++]=Edge(i,j);}
    }
    assert(m==45);
    walk(0,n4,cost,m);
  }
};
int main(int argc,char**argv){
  assert(argc>=3);
  int workers=atoi(argv[1]);assert(workers>0);
  string dir=argv[2];int stride=argc>=4?atoi(argv[3]):1;assert(stride>=1);
  db.by_hash.reserve(2700000);db.keys.reserve(2700000);
  for(int d=0;d<=6;d++)db.load(dir+"/data"+to_string(d)+".g6",d);
  prices.load("../special/tables.txt");
  cout<<"Read "<<db.keys.size()<<" targets. Stride "<<stride<<endl;
  FILE* f=fopen("tri17.bin","rb");assert(f);
  vector<Graph> layer; Graph g;
  for(;;){auto bytes=fread(&g,1,sizeof(g),f); if(!bytes)break; assert(bytes==sizeof(g));layer.push_back(g);}
  assert(feof(f));assert(!fclose(f));assert(layer.size()>0);
  vector<Traversal> visit(workers);
  double t=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,32) num_threads(workers)
  for(int i=0;i<(int)layer.size();i+=stride) visit[omp_get_thread_num()].run(layer[i]);
  cout<<"depth visited final histogram explicit_bijection two_cut next_trials"<<endl;
  for(int d=0;d<7;d++){
    Wide a=0,b=0,c=0,u=0,v=0,w=0;
    for(auto& h:visit){auto&q=h.tot;a+=q.paths[d];b+=q.valid[d];c+=q.priced[d];u+=q.covered[d];v+=q.cut[d];w+=q.tried[d];}
    assert(b==c+u+v);cout<<d<<' '<<a<<' '<<b<<' '<<c<<' '<<u<<' '<<v<<' '<<w<<endl;
  }
  cout<<(stride==1?"PASS full coverage":"sample only")<<" elapsed "<<omp_get_wtime()-t<<endl;
}
