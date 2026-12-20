// A fundamental step for the regular ODE in derivative coordinates D,T,F.
// The poles at zero and N=0 are both simple. Time is normalized to [0,1].
#pragma once
#include "plane.hpp"
using V6=std::array<Af,6>;
const cd ii(0,1);
const Af ray=disk(cd(1,.36),1e-16);
struct Par {int n;Af L,R,B;};
struct Weight {
  double w[6];
  Weight(const Par &p,double t){
    double n2=p.n*p.n, m2=n2+t*p.L.mag();
    auto pow2=[](double a){return finite_bound(std::ldexp(1.,int(std::nearbyint(.5*finite_bound(std::log2(a))))));};
    double a=pow2(m2+t*(p.B.mag()+t*p.R.mag()*p.R.mag())),b=pow2(m2);
    w[0]=1;w[1]=2;w[2]=1;w[3]=a;w[4]=2*a;w[5]=b;
  }
};
inline Af quotient(Af y,double d){Af z=y*(1./d);z.r+=UU*z.mag();return z;}
struct Op{
  Af g,l,m,r,c,q,b,z;
  double n,n2;
  Op(const Par&p,double a,bool atzero):n(p.n),n2(n*n){
    Af x=Af(ray)*a;
    l=p.L*x;m=ii*p.B*x;r=p.R*x;c=-ii*r*r;
    Af s=atzero?quotient(Af(1),n2):inv(Af(n2)+l);
    g=l*s;q=2.*g;b=4.*ii*r*(s*n2);z=l+m;
  }
  // W = A0 V + C P + A2 Q + G T.
  V6 apply(const V6 &V,const V6 &P,const V6 &Q,const V6 &T){
    Af X=q*T[1],Y=q*(T[3]+T[4])+b*T[2];
    return {V[3]+X,V[4]-X,V[5],
            n2*V[0]+z*P[0]+c*Q[0]-Y,
            n2*V[1]+z*P[1]-m*P[0]+c*(Q[1]-Q[0])+2.*Y,
            n2*V[2]+l*P[2]+r*P[1]+q*T[5]};
  }
  double norm(const Weight&w,double h,bool atzero){
    // Bound the row sums of the series norms after diagonal scaling by w.
    double a[6]={};
    double y=atzero?0:1/(1-h),d=1/(1-g.mag()*h),e=atzero?1:1+h;
    if(!(finite_bound(h*g.mag())<.98))throw Fail("pole");
    double Z=z.mag()+c.mag()*e;
    auto &v=w.w;
    a[0]=(y*v[3]+d*q.mag()*v[1])/v[0];a[1]=(y*v[4]+d*q.mag()*v[1])/v[1];a[2]=y*v[5]/v[2];
    double J=d*(q.mag()*(v[3]+v[4])+b.mag()*v[2]);
    a[3]=((y*n2+Z)*v[0]+J)/v[3];
    a[4]=((y*n2+Z)*v[1]+(m.mag()+c.mag()*e)*v[0]+2*J)/v[4];
    a[5]=((y*n2+l.mag())*v[2]+r.mag()*v[1]+d*q.mag()*v[5])/v[5];
    for(double x:a)finite_bound(x);
    return finite_bound(*std::max_element(a,a+6)*up);
  }
};
long pushes=0;
AA block(const Par &p,int order,double a,double h0,const Weight &w,const Weight &dest){
  const bool start=h0==0; // first section t=a or a later step [a,a+h0]
  Op o(p,a,start);Af h=start?Af(1):quotient(Af(h0),a);double H=finite_bound(h.mag()*up);
  if(start)H=1;
  double rho=o.norm(w,H,start);
  double gap=start?2*(order+1)-rho:order+1-H*.5*rho;
  if(!(finite_bound(gap)>.25))throw Fail("step size");
  AA out{};
  Af hg=h*o.g;double q=finite_bound(hg.mag()*up);
  V6 zero{};
  for(int col=0;col<(start?3:6);col++){
    V6 P{},V{},T{},old{},Q{},sum{};
    P[col]=Af(1);
    if(start)P[col+3]=Af(p.n);
    double err=0;
    for(int j=0;j<=order;j++){
      for(int i=0;i<6;i++){
        if(!start)V[i]=P[i]-h*V[i];
        T[i]=P[i]-hg*T[i];
        Q[i]=start?old[i]:P[i]+h*old[i];
        sum[i]+=P[i];
      }
      auto F=o.apply(V,P,Q,T);
      if(j==order){
        auto F0=o.apply(V,zero,zero,zero),G=o.apply(zero,zero,zero,T),C=o.apply(zero,zero,P,zero);
        double vfac=start?0:H/(1-H),tfac=q/(1-q);
        for(int i=0;i<6;i++){
          double x=F[i].mag()+vfac*F0[i].mag()+tfac*G[i].mag()+H*C[i].mag();
          err=finite_max(err,x/w.w[i]);
        }
        err*=up*(start?1:H*.5)/gap;
        if(!(finite_bound(err)<.1))throw Fail("series width");
        break;
      }
      old=P;
      if(start){
        double d=p.n+2*j+2,den=d*d-p.n*p.n;
        for(int i=0;i<3;i++){
          P[i]=quotient(d*F[i]+F[i+3],den);
          P[i+3]=quotient(double(p.n*p.n)*F[i]+d*F[i+3],den);
        }
      }else for(int i=0;i<6;i++)P[i]=quotient(h*F[i],2.*(j+1));
    }
    for(int i=0;i<6;i++){
      sum[i].r+=err*w.w[i]*up;
      out[i][col]=sum[i]*((start?1:w.w[col])/dest.w[i]);
    }
  }
  if(start)for(int i=3;i<6;i++)out[i][i]=Af(1);
  return out;
}
