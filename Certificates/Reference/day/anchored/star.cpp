// Directed integer enclosure of every path of three sectors in a 6-valent link.
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
#include <array>
#ifdef NDEBUG
#error Run with assertions
#endif
using Z=long long;
using W=__int128;
using namespace std;
constexpr Z a=330,b=734,S=100000000,J=1000000;
Z root(Z x){ // floor of sqrt
 assert(0<=x&&x<=S*S);
 Z l=0,h=S+1;
 while(l+1<h){Z m=(l+h)/2;if(m*m<=x)l=m;else h=m;}
 return l;
}
Z ceildiv(Z p,Z q){assert(q>0);return p/q+(p%q>0);}
Z cosupper(Z p,Z q,Z C){ // ceil S (C/1000 - pq/10^6) / sqrt(...)
 Z D=(J-p*p)*(J-q*q),N=(1000*C-p*q)*S;
 Z l=-1,h=S+1;
 while(l+1<h){Z m=(l+h)/2;if(W(m)*m*D<=W(N)*N)l=m;else h=m;}
 assert(l<S);
 return N<0?-l:l+(W(l)*l*D!=W(N)*N);
}
struct Angle{
 Z x,y;
 explicit Angle(Z c):x(c),y(root(S*S-c*c)){assert(-S<=c&&c<=S);}
};
Z pluscos(Angle l,Angle r){return ceildiv(l.x*r.x-l.y*r.y,S);}
const int n=100;
int main(){
 vector<Z> cuts={330,350,370,380,390,395,400,410,420,430,440,450,460,470,480,490,500,510,520,530,540,550,560,570,575,580,590,600,610,620,625,630,640,650,675,700,734};
 vector<Z> r=cuts;
 for(Z t=a;t<b;t+=5)r.push_back(t);
 sort(r.begin(),r.end());r.erase(unique(r.begin(),r.end()),r.end());
 int m=int(r.size())-1;assert(m<n);
 static Z C[n][n],D[n][n],R[n][n],T[n][n];
 for(int i=0;i<m;i++)for(int j=0;j<m;j++){
  C[i][j]=D[i][j]=-S;
  for(Z p:{r[i],r[i+1]})for(Z q:{r[j],r[j+1]}){
   C[i][j]=max(C[i][j],cosupper(p,q,b));
   D[i][j]=max(D[i][j],cosupper(p,q,a));
  }
  assert(C[i][j]>=0);
  R[i][j]=root((J-r[i+1]*r[i+1])*(J-r[j+1]*r[j+1]));
  T[i][j]=-S*J;
 }
 // Precompute the necessary two-step bounds, then add a final angle.
 static Z X[n][n][n],Y[n][n][n];
 for(int i=0;i<m;i++)for(int u=0;u<m;u++)for(int v=0;v<m;v++){
  X[i][u][v]=min(D[i][v],pluscos(Angle(C[i][u]),Angle(C[u][v])));
  Y[i][u][v]=root(S*S-X[i][u][v]*X[i][u][v]);
 }
 static Z sinC[n][n];
 for(int i=0;i<m;i++)for(int u=0;u<m;u++)sinC[i][u]=root(S*S-C[i][u]*C[i][u]);
 for(int i=0;i<m;i++)for(int j=0;j<=i;j++){
  Z best=-S;
  for(int u=0;u<m;u++)for(int v=0;v<m;v++){
   Z c1=ceildiv(X[i][u][v]*C[v][j]-Y[i][u][v]*sinC[v][j],S);
   Z c2=ceildiv(X[j][v][u]*C[u][i]-Y[j][v][u]*sinC[u][i],S);
   best=max(best,min(c1,c2));
  }
  assert(best<0);
  T[i][j]=T[j][i]=r[i+1]*r[j+1]*S+best*R[i][j];
 }
 for(auto cap:{650LL,734LL})for(auto pp: vector<pair<int,int>>{{1000,0},{1125,0},{700,700},{840,840},{675,675},{800,800},{825,825},{850,850},{735,735},{750,750}}){
  Z worst=-S*J;int at=0,bt=0;
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(r[i+1]<=cap && (!pp.second||r[j+1]<=cap)){
   Z margin=T[i][j]-S*(pp.first*r[i]+pp.second*r[j]);
   if(margin>worst){worst=margin;at=i;bt=j;}
  }
  fprintf(stderr,"%lld,%d,%d,%lld,%lld,%lld\n",cap,pp.first,pp.second,ceildiv(worst,S),r[at],r[bt]);
 }
 puts("cap_milli,one_radial_cap_micro,both_radial_cap_micro,other_two_unrestricted_micro");
 for(Z h:cuts)if(h>a){
  Z u=-S*J,v=u,w=u;
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){
   if(r[i+1]<=h)u=max(u,T[i][j]);
   if(r[i+1]<=h&&r[j+1]<=h)v=max(v,T[i][j]);
   w=max(w,T[i][j]);
  }
  printf("%lld,%lld,%lld,%lld\n",h,ceildiv(u,S),ceildiv(v,S),ceildiv(w,S));
 }
}
