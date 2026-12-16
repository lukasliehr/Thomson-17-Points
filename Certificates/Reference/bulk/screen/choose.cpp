// Branch scoring. Follows the same two-well variance idea as zonal/branch.py.
// Only the two children on the exact integer partition matter for the proof.
#include <cstdint>
#include <cmath>
#include <algorithm>
using namespace std;
extern "C" int choose(const double *g,const double *V,const unsigned char *cuts,const double *base,const double *weights, double beta, double temp, double qpow, double tilt, int steps) {
 constexpr int N=18,K=6,r[]={0,9,12,16,19,21,25};
 double best=-1; int arg=-1;
 for (int i=0,p=0;i<N;i++)for(int j=i+1;j<N;j++,p++){
   int a=cuts[2*p], b=cuts[2*p+1];
   if(b-a<2)continue;
   double z[K]={};
   for(int l=0;l<K;l++)for(int k=r[l];k<r[l+1];k++)z[l]+=V[N*k+i]*V[N*k+j];
   constexpr int M=32;
   double t[M],q[M],v[M],mn=1e40;
   for(int h=0;h<M;h++){
      double x=t[h]=g[2*p]+(g[2*p+1]-g[2*p])*(h/(M-1.));
      double y=1/sqrt(2-2*x)-2*z[0]*x,u=2,w=2*x;
      for(int l=1;l<K;l++){
        double d=((2*l+1)*x*w-l*u)/(l+1);
        y-=z[l]*d;u=w;w=d;
      }
      mn=min(mn,v[h]=y);
   }
   if(temp>0){
     for(int h=0;h<M;h++){
       double d=(v[h]-mn)/(temp*1.e-6);
       q[h]=d>25?0:exp(-max(0.,d-.38));
     }
   } else {
     double tau=-1.e-6*temp,shift=mn+tau;
     for(int j=0;j<7;j++){
       double sum=0;int len=0;
       for(int h=0;h<M;h++){
         sum+=max(0.,shift-v[h]);len+=shift>v[h];
       }
       if(abs(sum-tau)<1.e-12)break;
       shift+=(tau-sum)/max(len,1);
     }
     for(int h=0;h<M;h++)q[h]=max(0.,shift-v[h]);
   }
   double sum=0,m=0;
   for(int h=0;h<M;h++) {sum+=q[h];m+=q[h]*t[h];}
   m/=sum;
   double d=0,u=0,local=-1,split=.5*(g[2*p]+g[2*p+1]),side=.5;
   for(int h=0;h<M-1;h++){
     d+=(m-t[h])*q[h]/sum;u+=q[h]/sum;
     if(u<1.e-5||u>1-1.e-5)continue;
     double w=d*d/max(.05,u*(1-u))*(1+min(.75,(v[h]-mn)*1800));
     if(w<=local)continue;
     split=m+(.5-tilt)*d*(1/(1-u)-1/u); local=w;side=u;
   }
   if(local<=0)local=1.e-9*(g[2*p+1]-g[2*p]);
   double score=weights[p]*local*pow(max(.25,1+m),beta)*pow(side*(1-side),qpow);
   if(score>best){
      best=score;
      int cut=clamp(int(round(steps*(sqrt(2-2*split)-base[2*p])/(base[2*p+1]-base[2*p]))),a+1,b-1);
      arg=p+256*cut+(side>.5?65536:0);
   }
 }
 return arg;
}
