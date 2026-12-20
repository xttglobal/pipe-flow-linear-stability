// Direct verification of the derivative on the two segments.
#include "model.hpp"
#include <string>
#include <cstdio>
#include <chrono>
#include <vector>
#include <cstdlib>
#include <cassert>
using T=Model<5>;
template<class M> using Mat=std::array<std::array<M,6>,6>;
template<class M> M rat(double z){return M::interval(z,1.e-15);}
#include FORMULAS

using V=std::array<double,5>;
struct Domain{V a{},b{};};
struct Chart{char part,face;int n,sg;Domain root;};
struct Empty{};
const double h0=1./128;
T bound(double l,double h){
 finite_bound(l);finite_bound(h);if(!(l>=0&&l<=h))throw Reject("bad bounds");
 return T::interval((l+h)*.5,(h-l)*.5+1e-12*h+tiny);
}
T square_root(T x){ // Only for a priori nonnegative real arguments.
 if(x.dev()<.45*finite_bound(x.center().real()))return sqrtT(x);
 return bound(std::sqrt(x.lower())/guard,safe(std::sqrt(x.norm())));
}
struct Speed{
 T a,b,r;
 Speed(double j,const T &y,const Domain& box){
  double l=y.lower(), h=finite_min(j,safe(y.norm()));
  double x=box.a[2],w=box.b[2];
  double m=w>0?l*(1-w)/w/guard:0,M=x>0?finite_min(3.,safe(h*(1-x)/x)):3.;
  if(finite_bound(m)>finite_bound(M))throw Empty{};
  a=bound(std::sqrt(j+m)/guard,safe(std::sqrt(j+M)));
  b=bound(1/std::sqrt(j+M)/guard,safe(1/std::sqrt(j+m)));
  r=bound(std::sqrt((l+m)/(j+m))/guard,safe(std::sqrt((h+M)/(j+M))));
 }
};
Mat<T> form(const Chart& c,Domain box,int ctrl){
 auto &a=box.a,&b=box.b;
 for(double x:a)finite_bound(x);
 for(double x:b)finite_bound(x);
 int n=c.n,sg=c.sg;
 char t=c.face;
 bool low=c.part=='l';
 if(c.part=='m'||low){
   if(t=='F'){
     if(finite_bound(b[0]*b[1]*guard)<h0)throw Empty{};
     a[0]=finite_max(a[0],h0/b[1]/guard);
     a[1]=finite_max(a[1],h0/b[0]/guard);
     a[2]=finite_max(a[2],a[1]/(a[1]+3)/guard);
   }
   if(n&&!low){
     double yhi=t=='F'?b[1]:h0/a[0];
     b[0]=finite_min(b[0],safe(std::sqrt(n*n+(49.-n*n)/(1-yhi))));
   }
 }
 if(c.part=='w'){
   if(t=='X'){
     if(a[0]>0)b[1]=finite_min(b[1],.01*guard/a[0]);
     if(a[1]>0){b[0]=finite_min(b[0],.01*guard/a[1]);b[3]=finite_min(b[3],safe(std::sqrt(h0/a[1])));}
     if(a[3]>0)b[1]=finite_min(b[1],h0*guard/(a[3]*a[3]));
   }else if(t=='T'||t=='R'){
     double xi=a[0]*(t=='T'?a[0]:a[1]);
     if(finite_bound(xi)>0){
       b[3]=finite_min(b[3],safe(std::sqrt(h0/xi)));
       if(t=='T')b[1]=finite_min(b[1],.1*guard/xi);
     }
   }
 }
 T z[5];
 for(int j=0;j<5;j++){
   if(finite_bound(a[j])>finite_bound(b[j]))throw Empty{};
   z[j]=T::variable(a[j],b[j],j);
 }
 T A=z[0],B=z[1],w=z[2],C=z[3],s=z[4],one(1);
 if(c.part=='a'){
   T re=t=='H'?one:w,p=t=='H'?w:t=='K'?one:C;
   return axis(A,B,re*re,p,sg?T(sg):C,re,8,ctrl);
 }
 if(c.part=='b'||c.part=='d'){
   T re=B*sqrtT(inv(28.*A)),p=sg?w:one;
   auto eta=rat<T>(c.part=='b'?.36:.6),tau=rat<T>(c.part=='b'?1.65:.55);
   return core(A,double(n*n)*A*A,re*re,p,sg?T(sg)-p*p:w,re,8,ctrl,eta,tau,8,1);
 }
 if(c.part=='w'){
   T u,y,v,xi,p,sp,su,az,au,cz,cu,bz;
   if(t=='X'){
     y=A;u=y*B;sp=C;p=C*C;v=p*B;su=square_root(u);
     az=au=one;cz=cu=C*B;bz=B*su;
   }else{
     if(t=='T'||t=='R'){
       if(t=='T'){xi=A*A;su=B*xi;az=one;bz=B;}
       else{su=A;xi=B*su;az=B;bz=one;}
       v=xi*C*C;sp=xi*C;au=one;cu=C;cz=az*C;
     }else{
       v=A;xi=v*C*C;sp=v*C;au=C;cu=one;
       if(t=='Z'){su=sp*B;az=C;cz=one;bz=B;}
       else{su=bound(0,.1*guard);az=B*C;cz=B;bz=one;}
     }
     p=sp*sp;u=su*su;y=u*xi;
   }
   Speed g(.5,y,box);
   Big<T> in{u,s,y,w,g.a,g.b,v,p,sp,su,az,au,cz,cu,bz,2.*y*square_root(2.*y),g.r,sg};
   return wide(in,ctrl);
 }
 T k=A,u=inv(k),su=sqrtT(u),y,v,ku,lu,ryv;
 if(n)s=double(n*n)*u*u;
 if(t=='F'){
   y=B;v=h0*C*C;ku=su;
   lu=C*bound(std::sqrt(h0/(b[0]*b[1]))/guard,finite_min(1.,safe(std::sqrt(h0/(a[0]*a[1])))));
   ryv=C*square_root(h0*y);
 }else if(t=='R'){
   y=h0*B*u;v=h0*B*C*C;ku=su;lu=C;ryv=h0*B*C*su;
 }else{
   v=h0*B;y=v*C*C*u;ku=C*su;lu=one;ryv=v*C*su;
 }
 double j=low?.625:.5;
 Speed g(j,y,box);T d=y*rat<T>(1/j);T rate=d*square_root(d);
 if(low)return small::path(small::In<T>{k,u,s,y,w,g.a,g.b,v,ryv,ku,lu,rate,g.r,sg,true},ctrl);
 return path(In<T>{k,u,s,y,w,g.a,g.b,v,ryv,ku,lu,rate,g.r,sg,n!=0},ctrl);
}
// Reduce the centre by six unit triangular changes of coordinates, last pivot first.
// Every occurrence of the chosen complex shear is multiplied with rounding control.
double compare(const Mat<T>& h,V& influence){
 double d[6],v[6][6]{},scale[6]{},weights[6],hmax=0;
 for(int i=0;i<6;i++){
   double x=h[i][i].center().real();
   if(!(finite_bound(x)>0))return 1e6;
   scale[i]=std::sqrt(x);
   d[i]=h[i][i].real_lower()/guard;
   weights[i]=1./scale[i];
   finite_bound(d[i]);finite_bound(weights[i]);
   hmax=finite_max(hmax,(x-d[i])/x);
   for(int j=0;j<i;j++){
     double y=v[i][j]=v[j][i]=h[i][j].norm();
     finite_bound(y);
   }
 }
 for(int i=0;i<6;i++)for(int j=0;j<=i;j++)
   for(int k=0;k<5;k++)influence[k]+=length(h[i][j].c[k+1])/(scale[i]*scale[j]);
 // Positive diagonal scaling by iterated Jacobi, with a positive forcing.
 for(int m=0;m<6&&hmax<1;m++){
   double err=0,z[6];
   for(int i=0;i<6;i++){
     double x=0;
     for(int j=0;j<6;j++)x+=v[i][j]*weights[j];
     finite_bound(weights[i]);finite_bound(x);if(!(weights[i]>0&&d[i]>0))return 1e6;
     err=finite_max(err,(safe(x)/finite_bound(d[i]*weights[i])+tiny)*guard);
     z[i]=finite_bound((x+.005*scale[i])/d[i]);
   }
   if(err<1)return err-1;
   if(m==5)return err-1;
   std::copy_n(z,6,weights);
 }
 return hmax;
}
bool test(Mat<T> h,V &influence){
 V raw{};if(compare(h,raw)<0)return true;
 // Row/column i <- row/column i - alpha row/column p for i<p.
 // All other entries, including the small remainders in later columns, stay in play.
 for(int p=5;p>0;p--){
   double d=h[p][p].center().real();
   if(!(finite_bound(d)>0))return false;
   for(int i=0;i<p;i++){
     cd alpha=h[i][p].center()/d;
     length(alpha);if(alpha==cd(0))continue;
     for(int j=0;j<6;j++)h[i][j]-=alpha*h[p][j];
     for(int j=0;j<6;j++)h[j][i]-=std::conj(alpha)*h[j][p];
   }
 }
 return compare(h,influence)<0;
}
std::vector<Chart> chartlist(){
 std::vector<Chart> a;
 for(int sg:{1,-1,0})for(char t:std::string("HKB")){
   if((sg==0)==(t=='B'))continue;
   a.push_back({'a',t,0,sg,{{0,0,0,sg?0.:-1.,0},{.143,1,1,1,0}}});
 }
 for(int sg:{1,-1,0})for(int n=1;n<=7;n++){
   double l=n==7?.7559:1./7/guard,r=n==7?1.:guard/n;
   a.push_back({n==7?'d':'b','C',n==7?1:n,sg,{{l,0,sg?0.:-2.,0,0},{r,1,sg?1.:0.,0,0}}});
 }
 for(int sg:{-1,1}){
   for(char t:std::string("XTRZQ")){
     double b=t=='X'?.5:t=='T'?1.:t=='R'?.1*guard:h0;
     a.push_back({'w',t,0,sg,{{},{b,1,1,t=='X'?.62:1.,1}}});
   }
   for(int n=-1;n<=6;n++)for(char t:std::string("FRZ")){
     double k=n==-1?1.:n==0?7.:n==1?1.73205:n;
     double K=n==-1?1.732051:n==0?100.:safe(std::sqrt(98.-n*n));
     a.push_back({n<0?'l':'m',t,std::abs(n),sg,{{k,0,0,0,0},{K,t=='F'?(n<0?.625:.5):1.,1,1,n?0.:1.}}});
   }
 }
 return a;
}
void controls(){
 for(auto c:chartlist()){
   if(c.sg!=1)continue;
   if(c.part=='b'&&c.n!=1)continue;
   if(c.part=='w'&&c.face!='X')continue;
   if(c.part=='m'&&(c.face!='F'||c.n!=2))continue;
   if(c.part=='l'&&c.face!='F')continue;
   Domain b=c.root;
   for(int i=0;i<5;i++)b.a[i]=b.b[i]=.5*(b.a[i]+b.b[i]);
   if(c.part=='w')b.a=b.b={.1,.05,.5,.3,.5};
   if(c.part=='m')b.a=b.b={2, .25,.5,.5,0};
   if(c.part=='l')b.a=b.b={1.25,.25,.5,.5,0};
   for(int i=0;i<=2;i++){
     V weights{};
     if(test(form(c,b,i),weights)!=(i==0)){
       printf("control failed %c%c n%d change %d\n",c.part,c.face,c.n,i);std::exit(1);
     }
   }
 }
 puts("controls refused");
}
long calls=0,stop=0,passed=0,empty=0;
int maxdepth=0;
bool verify(const Chart& c,Domain b,int depth=0){
 if(stop&&calls>=stop)return false;
 calls++;
 maxdepth=max(maxdepth,depth);
 V score{};
 try{
   if(test(form(c,b,0),score)){passed++;return true;}
 }catch(const Empty&){empty++;return true;}
 catch(const Reject&){}
 double best=-1;int split=0;
 for(int j=0;j<5;j++){
   double width=b.b[j]-b.a[j];
   if(finite_bound(width)<=0)continue;
   double size=width/(c.root.b[j]-c.root.a[j]);
   if(j==0&&(c.part=='m'||c.part=='l')) size=width/b.b[0];
   double weight[5]={1.4,1.3,1.7,.55,.45};
   if(c.part=='a'){weight[0]=.4;weight[1]=.6;weight[2]=1.3;weight[3]=2.;}
   if(c.part=='b'||c.part=='d'){weight[1]=.8;weight[2]=1.8;}
   double value=size*weight[j]+finite_min(1.,.35*score[j]);
   if(finite_bound(value)>best){best=value;split=j;}
 }
 double l=b.a[split],r=b.b[split],x=(l+r)*.5;
 if(depth>56||!(l<finite_bound(x)&&x<r)){
   printf("failed at depth %d",depth);
   for(int j=0;j<5;j++)printf(" [%.16g,%.16g]",b.a[j],b.b[j]);
   puts("");return false;
 }
 Domain left=b;left.b[split]=x;b.a[split]=x;
 return verify(c,left,depth+1)&&verify(c,b,depth+1);
}
int main(int argc,char**argv){
 setvbuf(stdout,nullptr,_IOLBF,0);
 auto charts=chartlist();assert(charts.size()==83);
 if(argc<2)return 1;
 if(std::string(argv[1])=="controls"){controls();return 0;}
 if(argc>=3)stop=atol(argv[2]);
 int count=0;
 for(auto&c:charts){
   if(std::string(argv[1]).find(c.part)==std::string::npos)continue;
   auto t=std::chrono::steady_clock::now();
   calls=passed=empty=maxdepth=0;count++;
   bool ok=verify(c,c.root);
   double dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();
   printf("part %c face %c n %d sg %d pass %ld skip %ld calls %ld depth %d seconds %.3f %s\n",c.part,c.face,c.n,c.sg,passed,empty,calls,maxdepth,dt,ok?"OK":"INCOMPLETE");
   if(!ok&&(!stop||calls<stop))return 1;
   if(ok&&calls!=2*(passed+empty)-1)return 1;
 }
 if(stop||!count)return 2;
 printf("== complete %d\n",count);
}
