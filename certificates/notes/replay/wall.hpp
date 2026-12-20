// End condition and differential equation in §§11.1 and 13. Independent replay.
#pragma once
#include "plane.hpp"
#include "../contour/low/coeff.hpp"
const cd I(0,1);
const B one(1),dx=B::interval(cd(1,-.36),2e-16);
inline B dec(double x){return B::interval(x,2*eps*std::abs(x));}
inline B region(double l,double h){
 if(!(finite_bound(l)<=finite_bound(h)))throw Reject("interval");
 return B::interval(.5*(l+h),safe(.5*(h-l)+1e-14*(std::abs(l)+std::abs(h))));
}
inline bool sign3(const M3&gram){
 R3 R=R3::Zero();
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)
  R(i,j)=i==j?-(-gram[i][i]).real_lower():gram[i][j].norm();
 finite_matrix(R);if(R.diagonal().maxCoeff()>=0)return false;
 Eigen::Vector3d x=R.inverse()*R.diagonal();
 finite_matrix(x);if(x.minCoeff()<=0)return false;
 for(int i=0;i<3;i++){
   double a=0;for(int j=0;j<3;j++)if(i!=j)a+=x[j]*R(i,j);
   if(!(safe(a)<finite_bound(-x[i]*R(i,i))))return false;
 }
 return true;
}
struct Excluded{};
struct Wall{
 B w,xi,y,s,Z,k;int sg;bool low;
 B iz,chi,H0,H1,r1,r2;
 void setup(){
   iz=inv(Z);chi=y*iz;B g=xi*iz;H0=s*g*g;H1=(one-s)*g*g;
   r1=2.*chi*(one-s);r2=4.*I*chi*w*s*iz;
 }
 ODE step(int l,int count)const{
   double h=1./count,t=l*h;
   B x=one-t*y*dx,H=one-t*y*(one-s)*dx,ih=inv(H),ix=inv(x);
   ODE f;
   f.step=(-.5*h)*dx*Z;f.base=ix;f.p=h*y*dx*ix;f.q=h*y*(one-s)*dx*ih;
   f.a=H0;f.ell=H1;f.m=I*(w*t*dx-double(sg)*(one-w));
   f.m1=I*h*w*dx;f.r=one;f.u=r1*ih;f.b=r2*ih;
   return f;
 }
 // Recover the original wall variables, eliminate the slow component,
 // and reorder as (minus-fast, slow derivative, plus-fast, slow value/Z).
 M6 terminal(const Weights&v)const{
   M6 mat;
   B x=one-y*dx,H=one-y*(one-s)*dx,ih=inv(H);
   B al=2.*x*(one-s)*ih,gamma=s*ih;
   B a=I*x*(w*dx-double(sg)*(one-w)),p=xi*iz;
   B M=p*p*H+a,im=inv(M),rm=inv(sqrtT(M)),m=a*im;
   B r=4.*I*chi*iz*w*x*gamma*im,rw=r*(m-B(2));
   for(int i=0;i<6;i++){
    A6 q{};q[i]=B(v[i]);
    B sy=chi*al*q[1],Y=q[0]-r*q[2],W=q[1]-rw*q[2];
    B D=q[3]+sy-r*q[5],F=q[4]-sy-rw*q[5];
    mat[2][i]=q[5]-x*im*(F+m*D);
    mat[5][i]=iz*(q[2]-x*im*(W+m*Y));
    mat[0][i]=Y-D*rm;mat[3][i]=Y+D*rm;
    mat[1][i]=W-F*rm-.25*m*mat[3][i];
    mat[4][i]=W+F*rm-.25*m*mat[0][i];
   }
   return mat;
 }
 void small(B&z,B&o,B&u)const{
   B L=k*k-one,m=one+.375*L,N=one+B::interval(cd(.375,.225),1e-16)*L;
   B f=quot(m,49),ir=k*inv(sqrtT(N)),ik=inv(k);
   B r=dec(1.6)*y,t=one-r,j=w*w*inv(w*w+(one-w)*(one-w)),h=one-j;
   B b[4]={h*h*h,3.*h*h*j,3.*h*j*j,j*j*j},a[3]={3.*t*r*r,3.*t*t*r,t*t*t};
   B corr[4];
   for(int i=0;i<4;i++){
    if(sg<0)corr[i]=2.*negcoef[2*i]*r*t+negcoef[2*i+1]*t*t;
    else for(int l=0;l<4;l++)for(int d=0;d<3;d++)
     corr[i]+=poscoef[12*i+3*l+d]*b[l]*a[d];
   }
   z=k*xi*(-.46875*f+ik*ik*corr[0]);
   o=xi*(dec(1.3)*(ir+I*dec(.55)*(one-f)*k*inv(sqrtT(m))*inv(N))+ik*(corr[1]+I*corr[2]));
   u=-.75*f*ir*conjT(ir)-dec(.015)*t+y*ik*corr[3];
 }
 bool sign(const Plane&P,int ctrl)const{
   double y0=low?.625:.5,yl=finite_min(y0,y.lower()),yh=finite_min(y0,y.norm());
   double wl=w.lower(),wh=finite_min(1.,w.norm()),a=xi.lower(),b=xi.norm();
   double cl=wh?finite_max(0.,yl*(1-wh)/(wh*guard)):0,ch=wl?finite_min(3.,yh*(1-wl)/wl*guard):3.;
   if(finite_bound(cl)>finite_bound(ch*guard))throw Excluded{};
   B G=one-y*(one-s),H=one-y*(one-s)*dx;
   double gl=finite_max(1-y0,G.lower()),gh=finite_min(1.,G.norm());
   double kl=low?k.lower():finite_max(std::sqrt(3.)/guard,a/(yh*guard));
   double kh=low?k.norm():yl?b/yl*guard:1e20;
   if(finite_bound(kl)>finite_bound(kh*guard))throw Excluded{};
   double fl=finite_min(1.,gl*kl*kl/49/guard),fh=finite_min(1.,gh*kh*kh/49*guard);
   auto base=[&](double q){double r=q/y0,m=.4+7.6*r*std::sqrt(r);return m*m;};
   double cm=100*(y0+cl)/(gh*base(yh)*guard),cp=100*(y0+ch)/(gl*base(yl))*guard;
   B z,o,u;
   if(low)small(z,o,u);
   else{
    B ir=inv(sqrtT(H));
    double l=3.3*yl*(1-fh)/(kh*kh*std::sqrt(gh))/guard;
    double h=3.3*yh*(1-fl)/(kl*kl*std::sqrt(gl))*guard;
    o=dec(1.3)*xi*(ir+I*region(l,h)*inv(H));
    z=B(-.75*fl*a*a/guard);
    if(b<2)z+=6.5*(1-2*yl)*guard/kl*xi;
    else z+=B(safe(6.5*finite_min(.125,yh*(1-2*yl))));
    u=B(-.75*fl*(.35+1.3*yl)/(H.norm()*guard));
   }
   double slope=.75/Z.lower()*(1-(yl/y0)*std::sqrt((yl+cl)/(y0+cl))/guard);
   u+=B(safe(slope));
   if(ctrl==1)cm=-cp;
   if(ctrl==2)u=B(10000);
   finite_bound(cp);finite_bound(cm);
   M3 R{},gram{};
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)R[i][j]=P.coeff(i,j);
   for(int i=0;i<3;i++)for(int j=0;j<3;j++){
    B v=cp*(16.*conjT(R[0][i])*R[0][j]+conjT(R[1][i])*R[1][j])+z*conjT(R[2][i])*R[2][j];
    if(i==j)v+=i==2?u:B(-(i==0?16.:1.)*(1+9*fl)*cm/guard);
    if(i==2)v+=conjT(o)*R[2][j];
    if(j==2)v+=o*conjT(R[2][i]);
    gram[i][j]=v;
   }
   return sign3(gram);
 }
 bool run(int ctrl,int count=64,int degree=16){
  setup();
  Plane P;P.frame.setZero();int perm[]={1,3,4,0,2,5};
  for(int i=0;i<6;i++)P.frame(perm[i],i)=1;
  double v=std::ldexp(1.,int(std::round(std::log2(Z.center().real()/(1+xi.center().real())))));
  Weights basis{1,2,v,1,2,1},wt{1,2,4,1,2,2};
  for(int l=0;l<count;l++){
    auto f=step(l,count).transfer(degree,wt,wt);
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)f[i][j]=f[i][j]*(basis[j]*wt[i]/(basis[i]*wt[j]));
    P.push(f);
  }
  P.push(terminal(basis),true);
  return sign(P,ctrl);
 }
};
