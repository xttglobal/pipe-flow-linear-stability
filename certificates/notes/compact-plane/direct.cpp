// Compact proof by transverse planes. Compare at x=1/2+3i/16.
#define DIM 3
#include "../replay/plane.hpp"
#include <cstdio>
#include <chrono>
#include <iostream>
#include <string>
#include <cstring>
#include <cstdint>

const cd I(0,1);
const B one(1);
struct Box{
 int n;
 double l[3],u[3];
 double width(int j)const{return u[j]-l[j];}
 double mid(int j)const{return (u[j]+l[j])*.5;}
};
double pow2(double a){return finite_bound(std::ldexp(1,int(std::round(finite_bound(std::log2(a))))));}
constexpr double imag=.1875;
constexpr int degree=19;
int phase=0,block=0;
struct Flow{
 int n;
 B k,L,c;
 double r;
 Flow(const Box& b):n(b.n){
   k=B::variable(b.l[0],b.u[0],0);
   L=B::variable(b.l[1],b.u[1],1);
   c=B::variable(b.l[2],b.u[2],2);
   r=pow2(std::sqrt(b.mid(0)));
 }
 ODE chord(cd x,cd dx){
    bool initial=x==cd(0);
    B invN=inv(B(n*n)+L*x);
    B a=initial?B(dx):one;
    ODE f;
    f.step=initial?one:B(.5*dx);
    f.n=initial?n:0;f.a=B(n*n);f.ell=L*a;
    if(!initial){f.base=inv(B(x));f.p=-dx*f.base;}
    f.q=-dx*L*invN;f.r=r*a;
    f.u=2.*a*L*invN;f.b=cd(0,4.*n*n/r)*a*k*invN;
    f.m=I*k*(one-x-c)*a;f.m1=-I*dx*k*a;
    return f;
 }
 Weights scale(cd x){
   double e=n*n+length(x)*L.norm(),p=e+length(x)*k.norm()*(one-x-c).norm();
   double u=pow2(std::sqrt(p)),v=pow2(std::sqrt(e));
   return {1,2,1,u,2*u,v};
 }
 Plane outward(cd m){
   phase=0;Plane f;
   cd x=m*(1./1024);
   auto w=scale(x),b=w;
   for(int j=0;j<3;j++)b[j+3]=n*b[j];
   f.push(chord(0.,x).transfer(degree,b,w));
   phase=1;
   for(int h=0;h<10;h++){
     int steps=4;
     while(steps<64&&finite_bound(std::sqrt(n*n+length(x)*(L.norm()+k.norm()*(one-x-c).norm())))>steps*5)steps*=2;
     cd dx=x*(1./steps);
     for(int j=0;j<steps;j++){
       auto end=scale(x+dx);block=h;
       f.push(chord(x,dx).transfer(degree,w,end));
       w=end;x+=dx;
     }
   }
   length(x);if(x!=m)throw Reject("endpoint");
   return f;
 }
 Plane inward(cd m){
   phase=2;
   Plane f;f.frame.setZero();int perm[]={1,3,4,0,2,5};
   for(int i=0;i<6;i++)f.frame(perm[i],i)=1;
   double z=std::sqrt(n*n+L.norm()+k.norm()*(B(.6)+B(c.norm())).norm());
   int steps=8;while(steps<128&&finite_bound(z)>steps*3.5)steps*=2;
   cd dx=(m-1.)*(1./steps),x=1.;
   auto w=scale(x);
   for(int j=0;j<steps;j++){
     auto end=scale(x+dx);block=j;
     f.push(chord(x,dx).transfer(degree,w,end));
     w=end;x+=dx;
   }
   length(x);if(x!=m)throw Reject("endpoint");
   return f;
 }
 double test(double *weight,int ctrl=0){
   cd x(.5,imag);
   auto f=outward(x),g=inward(x);
   phase=3;
   M6 m{};E6 mid;
   for(int i=0;i<6;i++)for(int j=0;j<6;j++){
      Plane& p=j<3?f:g;
      B a(p.frame(i,j%3));
      for(int k=0;k<3;k++)a+=p.frame(i,k+3)*p.coeff(k,j%3);
      m[i][j]=a;mid(i,j)=a.center();
   }
   if(ctrl){
     // A wrong column can force an exact intersection of the two subspaces.
     for(int i=0;i<6;i++)for(int j=0;j<(ctrl==1?1:3);j++){
        m[i][j+3]=m[i][j];mid(i,j+3)=mid(i,j);
     }
   }
   finite_matrix(mid);auto V=mid.inverse().eval();
   // Singular negative controls must be refused before any residual.
   if(ctrl&&!V.allFinite())throw Reject("singular control");
   finite_matrix(V);
   Eigen::Matrix<double,6,6> Q;
   for(int i=0;i<6;i++)for(int j=0;j<6;j++){
     B a(i==j?-1:0);
     for(int k=0;k<6;k++)a+=V(i,k)*m[k][j];
     for(int k=0;k<3;k++)weight[k]=finite_bound(weight[k]+length(a.c[k+1]));
     Q(i,j)=a.norm();
   }
   finite_matrix(Q);
   Eigen::Matrix<double,6,1> v;v.setOnes();
   double best=1e40;
   for(int i=0;i<10;i++){
     auto w=(Q*v).eval();
     finite_matrix(v);finite_matrix(w);if(v.minCoeff()<1e-40)throw Reject("comparison");
     double z=0;
     for(int j=0;j<6;j++)z=finite_max(z,safe(w[j])/v[j]*guard);
     best=finite_min(best,z);
     v=(w.array()+1.e-18)/finite_max(w.maxCoeff(),1.e-18);
   }
   return best;
 }
};
std::string tree;
int calls;
double worst;
bool run(Box b,int d){
 double w[3]={};calls++;
 try{
   Flow f(b);
   double bound=f.test(w);
   if(bound<1){tree+='0';worst=finite_max(worst,bound);return true;}
 }catch(const Reject&){}
 if(d>=24||calls>4096){
    printf("reject depth %d phase %d block %d",d,phase,block);
    for(int j=0;j<3;j++)printf(" [%.17g,%.17g]",b.l[j],b.u[j]);
    puts("");return false;
 }
 double p=b.mid(0),l=b.mid(1),s=b.mid(2),j=b.n;
 double size[3]={b.width(0)/p,b.width(1)/(l+j*j),b.width(2)/(.12+std::abs(s-.55))};
 int k=0;for(int i=0;i<3;i++){size[i]+=finite_min(1.,w[i]*.08);if(finite_bound(size[i])>size[k])k=i;}
 double x=b.mid(k);
 if(!(b.l[k]<finite_bound(x)&&x<b.u[k]))return false;
 Box left=b;left.u[k]=b.l[k]=x;
 tree+=char('1'+k);
 return run(left,d+1)&&run(b,d+1);
}
void controls(){
 Box b{1,{2000,1,.3},{2000,1,.3}};
 for(int i=0;i<=2;i++){
  bool pass=false;
  try{double w[3]={};pass=Flow(b).test(w,i)<1;}catch(const Reject&){}
  if(pass!=(i==0))throw Reject("control");
 }
 puts("controls refused");
}
double next(){
 uint64_t bits;
 if(!(std::cin>>bits))throw Reject("input");
 double x;
 static_assert(sizeof(x)==sizeof(bits));std::memcpy(&x,&bits,sizeof(x));
 finite_bound(x);
 return x;
}
int main(){
 int id,total=0,bad=0;long count=0;Box b;
 setvbuf(stdout,nullptr,_IOLBF,0);
 auto start=std::chrono::steady_clock::now();
 auto sec=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 controls();
 while(std::cin>>id>>b.n){
   for(int j=0;j<3;j++){b.l[j]=next();b.u[j]=next();}
   calls=0;tree.clear();worst=0;
   if(run(b,0))printf("pass %d %d %.17g %s\n",id,calls,worst,tree.c_str());
   else{printf("FAIL %d\n",id);bad++;}
   total++;count+=calls;
   if(total%128==0)printf("progress %d calls %ld seconds %.2f\n",total,count,sec());
 }
 printf("tiles %d calls %ld FAIL %d seconds %.3f\n",total,count,bad,sec());
 return bad||!total;
}
