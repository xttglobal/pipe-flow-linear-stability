// Template input for low/make.py and replay/forms.py. Only the formula is used.
#include "../aff2.hpp"
#include "ray.hpp"
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <chrono>
#include <string>
using std::max;using std::min;
const double pad=1.000000000001;
struct Box {double lo[5],hi[5];int dep=0;};
std::string mode;
int sg,ctrl=0;
bool detail=false,slope=true;
double A=6.5,S=.75,F=.4; int n;
double lower(const Af &x){return max(0.,(x.x[0]-x.dev())/pad);}
double upper(const Af &x){return x.mag()*pad;}
Af range(double a,double b){
 if(!(0<=a&&a<=b&&std::isfinite(b)))throw Fail("range");
 Af x((a+b)*.5);x.r=.5*(b-a)*pad+1e-14*b;return x;
}
Af root(Af a){
 if(a.dev()<.42*a.x[0])return sqrtT(a);
 double l=std::sqrt(lower(a)),h=std::sqrt(upper(a));if(h<1e-20)return range(0,h*pad);
 // sqrt is concave, secant defect <= (h-l)^2/(4(h+l)).
 double e=(h-l)*(h-l)/(4*(h+l))*pad;
 Af r=(a+Af(l*h))*(1./(l+h))+Af(.5*e);
 r.r+=.5*e+1e-13*h;
 if(r.dev()>.51*(h-l))return range(l/pad,h*pad);
 return r;
}
#include "../outer/positive.hpp"
long calls=0;
double value(Box b,double*sc){
 calls++;
 try{
   const double invZ=1./128;
   bool big=mode=="F";
   if(big){
     if(b.hi[0]*b.hi[1]*pad<invZ)return -1;
     b.lo[1]=max(b.lo[1],invZ/b.hi[0]/pad);
     b.lo[0]=max(b.lo[0],invZ/b.hi[1]/pad);
     if(b.lo[1]*(1-b.hi[2])>3*b.hi[2]*pad)return -1;
     b.lo[2]=max(b.lo[2],b.lo[1]/(3+b.lo[1])/pad);
   }
   if(n>0){
     double t=big?1-b.hi[1]:1-invZ/b.lo[0];
     if(n*n+t*(b.lo[0]*b.lo[0]-n*n)>49*pad)return -1;
     b.hi[0]=min(b.hi[0],sqrt(n*n+(49.-n*n)/t)*pad);
   }
   Af z[5];for(int i=0;i<5;i++){
     double a=b.lo[i],d=b.hi[i];if(d<a)return -1;
     z[i]=Af::sym(.5*(a+d),.5*(d-a)*pad+1e-15*max(std::abs(a),std::abs(d)),i);
   }
   Af one(1),k=z[0],u=inv(k),w=z[2],s=n?double(n*n)*u*u:z[4],r=z[3],Y=z[1];
   Af y,v,ku,lu,ryv,rate;
   Af su=inv(sqrtT(k));
   if(big){
     y=Y;v=invZ*r*r;ku=su;double ll=std::sqrt(invZ/(b.hi[0]*b.hi[1])),lh=min(1.,std::sqrt(invZ/(b.lo[0]*b.lo[1])));
     lu=r*range(ll/pad,lh*pad);
     ryv=std::sqrt(invZ)*r*root(y);
   }else if(mode=="R"){
     y=invZ*u*Y;v=invZ*Y*r*r;ku=su;lu=r;ryv=invZ*Y*r*su;
   }else{
     v=invZ*Y;y=v*u*r*r;ku=r*su;lu=one;ryv=v*r*su;
   }
   rate=2.*y*root(2.*y);
   // c is determined by y,w. Use a scalar range also at y=w=0.
   double l=lower(y),h=upper(y),a=b.lo[2],d=b.hi[2];
   double lo=d>0?max(0.,l*(1-d)/d/pad):0,hi=a>0?min(3.,h*(1-a)/a*pad):3.;
   if(lo>3*pad)return -1;
   double sl=sqrt(.5+lo),sh=sqrt(.5+hi);Af sa=range(sl/pad,sh*pad),isa=range(1/(sh*pad),pad/sl);
   Af rr=range(std::sqrt((l+lo)/(.5+lo))/pad,std::sqrt(min(1.,(h+hi)/(.5+hi)))*pad);
   In<Af> in{k,u,s,y,w,sa,isa,v,ryv,ku,lu,rate,rr,sg,n>0};
   return test(path(in,ctrl,A,S,F),sc);
 }catch(Fail&f){if(detail)printf("%s\n",f.what());return 1e10;}
}
int main(int argc,char**argv){
 if(argc<4)return 1;
 mode=argv[1];sg=atoi(argv[2]);n=atoi(argv[3]);
 auto env=[](const char*name,double d){return getenv(name)?atof(getenv(name)):d;};
 ctrl=int(env("CTRL",0)); A=env("A",A);S=env("S",S);F=env("FLOOR",F);
 double kl=n==0?7:n==1?1.73205:n,kh=n?sqrt(98-n*n)*pad:100;
 Box initial{{kl,0.,0.,0.,0.},{kh,mode=="F"?.5:1.,1.,1.,n?0.:1.},0};
 if(argc==6||argc==14)for(int i=0;i<(argc-4)/2;i++){initial.lo[i]=atof(argv[4+2*i]);initial.hi[i]=atof(argv[5+2*i]);}
 double original[D]; for(int k=0;k<D;k++)original[k]=initial.hi[k]-initial.lo[k];
 int maxd=env("MAXD",50),trial=env("TRIAL",20);
 auto now=[](){return std::chrono::steady_clock::now();};auto start=now();
 auto seconds=[&](){return std::chrono::duration<double>(now()-start).count();};
 double limit=env("TLIM",1e6),vol=0,worst=-1e20;
 detail=getenv("DBG");
 std::vector<Box> st{initial};long ok=0,fail=0;int depth=0;
 auto print=[](const Box&b){for(int k=0;k<D;k++)printf(" [%.6g,%.6g]",b.lo[k],b.hi[k]);puts("");};
 auto child=[](Box b,int k,int side){(side?b.lo:b.hi)[k]=.5*(b.lo[k]+b.hi[k]);b.dep++;return b;};
 while(!st.empty()){
  Box b=st.back();st.pop_back();
  if(seconds()>limit){printf("CUT");print(b);fail++;break;}
  double sc[D]={},v=value(b,sc);
  if(v<0){ok++;vol+=std::ldexp(1.,-b.dep);worst=max(worst,v);depth=max(depth,b.dep);continue;}
  if(b.dep>=maxd){if(fail++<5){printf("FAIL %.5g",v);print(b);} if(fail>50)break; continue;}
  int k=-1;double best=0;
  double weights[]={1.8,2.,2.,.6,.5};
  for(int i=0;i<D;i++)if(b.hi[i]>b.lo[i]){
   double s=(b.hi[i]-b.lo[i])/original[i]*weights[i]+min(sc[i],4.);
   if(s>best){best=s;k=i;}
  }
  if(b.dep>=trial&&v<1e6){
   double bestv=1e20;int winner=-1;
   for(int i=0;i<D;i++)if(b.hi[i]>b.lo[i]){
    double w[D],val=max(value(child(b,i,0),w),value(child(b,i,1),w));
    if(val<bestv){winner=i;bestv=val;}
   }
   if(bestv<v*.95-.015&&winner>=0)k=winner;
  }
  if(k<0){printf("FAIL point %.5g\n",v);fail++;break;}
  st.push_back(child(b,k,1));st.push_back(child(b,k,0));
 }
 printf("chart %s %d n %d ctrl %d ok %ld FAIL %ld worst %.4g depth %d calls %ld volume %.8g seconds %.3f\n",
   mode.c_str(),sg,n,ctrl,ok,fail,worst,depth,calls,vol,seconds());
 return fail!=0;
}
