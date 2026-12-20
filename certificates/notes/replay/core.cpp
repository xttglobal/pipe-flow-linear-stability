// The first fast scale is 8m_0. At the join J = 8 sqrt(G). Test the regular solution on
// the three small-frequency faces and the four faces for n=1,...,6.
#define DIM 2
#include "plane.hpp"
#include <chrono>
#include <fstream>
#include <string>
#include <iostream>
using std::string;
const cd I(0,1);
const B one(1);
struct Ray{
 int n;
 B A,R,V,X;
 bool low;
 ODE generator(double z,double delta)const{
   bool origin=delta==0;
   ODE f;
   B x=z*X,l=A*x,v=R*x,d=double(n*n)*one,a=origin?quot(one,n*n):inv(d+l);
   f.a=d;f.ell=l;f.r=v;f.base=one;
   f.u=2.*l*a;f.b=4.*I*v*double(n*n)*a;
   f.m=I*V*x;
   if(origin){
     f.n=n;f.step=one;f.m1=-I*v*v;f.p=B(0);f.q=-l*a;
   }else{
     B h=quot(B(delta),z);f.step=.5*h;f.m-=I*v*v;
     f.m1=-I*v*v*h;f.p=-h;f.q=-h*l*a;
   }
   return f;
 }
 Weights units(double z)const{
   auto scale=[](double a){return finite_bound(std::ldexp(1.,int(std::round(.5*finite_bound(std::log2(a))))));};
   double d=n*n+z*A.norm(),u=scale(d+z*(V.norm()+z*R.norm()*R.norm()));
   return {1,2,1,u,2*u,scale(d)};
 }
 bool sign(Plane&P,const Weights&w,int ctrl)const{
   B l=A*X,t=R*X,N=double(n*n)*one+l,ga=double(n*n)*inv(N),alpha=2.*(one-ga);
   B M=N+I*(V*X-t*t),im=inv(M),m=one-N*im,rm=inv(sqrtT(M)),r=4.*I*t*ga*im,r2=r*(m-B(2));
   B m2=double(n*n)*one+A,u=inv(sqrtT(m2)),f=quot(m2,49);
   B ir=sqrtT(m2)*inv(sqrtT(N));
   B rot=B::interval(low?.55:1.65,4e-16)*(one-f)*inv(N);
   B cross=B::interval(1.3,3e-16)*(ir+I*rot);
   B plus=1.5625*inv(m2),minus=plus*(one+9.*f),a=-.75*f;
   if(ctrl==1)plus=-plus;
   if(ctrl==2)cross=-cross;
   A6 col[3];
   for(int j=0;j<3;j++){
     A6 q;
     for(int i=0;i<6;i++){
       B h(P.frame(i,j));for(int k=0;k<3;k++)h+=P.frame(i,k+3)*P.coeff(k,j);
       q[i]=w[i]*h;
     }
     B y=q[0]-r*q[2],v=q[1]-r2*q[2],D=q[3]+alpha*q[1]-r*q[5],F=q[4]-alpha*q[1]-r2*q[5];
     auto &c=col[j];
     c[0]=y+rm*D;c[2]=y-rm*D;
     c[1]=v+rm*F-.25*m*c[2];c[3]=v-rm*F-.25*m*c[0];
     c[4]=q[2]-t*im*(v+m*y);c[5]=u*(q[5]-t*im*(F+m*D));
   }
   M3 form;
   E3 centre;
   for(int i=0;i<3;i++)for(int j=0;j<3;j++){
     auto &b=col[i],&c=col[j];
     B v=plus*(16.*conjT(b[0])*c[0]+conjT(b[1])*c[1])-minus*(16.*conjT(b[2])*c[2]+conjT(b[3])*c[3]);
     v+=a*(conjT(b[4])*c[4]+conjT(ir*b[5])*(ir*c[5]))+cross*conjT(b[4])*c[5]+conjT(cross*b[5])*c[4];
     form[i][j]=v;centre(i,j)=v.center();
   }
   finite_matrix(centre);Eigen::LLT<E3> chol(centre);
   if(chol.info()!=Eigen::Success)return false;
   E3 U=chol.matrixU().solve(E3::Identity());
   finite_matrix(U);
   for(int i=0;i<3;i++){
     double diag=0,row=0;
     for(int j=0;j<3;j++){
       B g;
       for(int k=0;k<3;k++)for(int l=0;l<3;l++)g+=std::conj(U(k,i))*form[k][l]*U(l,j);
       if(i==j)diag=g.real_lower();else row+=g.norm();
     }
     if(!(diag>safe(row)))return false;
   }
   return true;
 }
 bool run(int ctrl=0)const{
   const int N=17;
   Plane P;double t=1./256;
   Weights a=units(t),w=a;
   for(int i=0;i<3;i++)a[i+3]=n*a[i];
   P.push(generator(t,0).transfer(N,a,w));
   for(int l=0;l<8;l++){
     int m=l>=6?8:4;double h=t/m;
     for(int i=0;i<m;i++){
       auto end=units(t+h);
       P.push(generator(t,h).transfer(N,w,end));
       t+=h;w=end;
     }
   }
   if(t!=1.)throw Reject("axis endpoint");
   return sign(P,w,ctrl);
 }
};
int n,kind;bool low;
struct Box{double lo[2],hi[2];};
long leaves=0,calls=0,extra=0,checked=0;int stride=1;
size_t pos;
auto start=std::chrono::steady_clock::now();
string why;
bool verify(Box b,int depth=0){
 B x=B::variable(b.lo[0],b.hi[0],0),y=B::variable(b.lo[1],b.hi[1],1);
 Ray o{n,kind?x:B(49-n*n),kind==0?x:kind==1?B(28):y,kind<2?y:B(kind==2?-784:784),
       B::interval(cd(1,low?.6:.36),2e-16),low};
 calls++;
 try{if(o.run())return true;why="Gram";}
 catch(Reject&x){why=x.what();}
 if(depth>=14)return false;
 int k=depth%2;Box c=b;c.hi[k]=b.lo[k]=.5*(b.lo[k]+b.hi[k]);extra++;
 return verify(c,depth+1)&&verify(b,depth+1);
}
void tree(const string&s,Box b,int d=0){
 if(pos>=s.size()||d>34)throw Reject("incomplete tree");
 int k=s[pos++]-'1';
 if(k==-1){
    if(leaves++%stride)return;
    checked++;
    if(!verify(b)){
      printf(" [%.9g,%.9g] [%.9g,%.9g] %s\n",b.lo[0],b.hi[0],b.lo[1],b.hi[1],why.c_str());
      throw Reject("section");
    }
    return;
 }
 if(k<0||k>=2)throw Reject("tag");
 Box c=b;c.hi[k]=b.lo[k]=.5*(b.lo[k]+b.hi[k]);
 tree(s,c,d+1);tree(s,b,d+1);
}
int main(int argc,char**argv){
 try{
  if(argc>1)stride=std::stoi(argv[1]);if(stride<=0)return 2;
  for(bool alt:{false,true}){
    low=alt;
    std::ifstream input(low?"../contour/low/axis.log":"../contour/core/sections.log");
    for(n=1;n<=(low?1:6);n++)for(kind=low?1:0;kind<4;kind++){
      string s,h="n "+std::to_string(n)+" kind "+std::to_string(kind)+" order 15 divs 4 ctrl 0 ";
      while(getline(input,s)&&s.substr(0,h.size())!=h){}
      if(!getline(input,s)||s.substr(0,5)!="tree ")throw Reject("missing face");
      pos=5;
      tree(s,{{0.,kind<2?-784.:0.},{kind?(low?.75:49.-n*n):28.,kind<2?784.:28.}});
      if(pos!=s.size())throw Reject("extra tags");
      printf("low %d n %d face %d leaves %ld checked %ld calls %ld extra %ld sec %.4g\n",low,n,kind,leaves,checked,calls,extra,std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());fflush(stdout);
    }
  }
  if(leaves!=4134+335)throw Reject("count");
  Ray o{1,B(48),B(12),B(156),B::interval(cd(1,.36),2e-16),false};
  if(!o.run()||o.run(1)||o.run(2))throw Reject("control");
  puts("controls refused");puts(stride==1?"== done":"== sample");
 }catch(std::exception&e){printf("FAIL %s\n",e.what());return 1;}
}
