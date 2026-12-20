// One transfer on t in [0,1], both orientations. Two simple poles.
// At the origin, strip the regular t^(n/2) factor before taking coefficients.
#pragma once
#include "model.hpp"
using B=Model<DIM>;
using A6=std::array<B,6>;
using M6=std::array<A6,6>;
using Weights=std::array<double,6>;
inline B quot(const B&x,double d){
 B a=x*(1./d);a.r=safe(a.r+2*eps*a.norm());return a;
}
struct ODE{
 B step,base,p,q,a,ell,m,m1,r,u,b;
 int n=0; // positive only on first Frobenius block
 // P' = step * [base A P/(1-pt) + C P/(1-qt) + (D+tE)P].
 // A = [0 I; a I 0]; A/(...) is on the left at the axis.
 A6 pole(const A6&v)const{
  if(n)return {};
  return {base*v[3],base*v[4],base*v[5],(base*a)*v[0],(base*a)*v[1],(base*a)*v[2]};
 }
 A6 other(const A6&v)const{
  B x=u*v[1],y=u*(v[3]+v[4])+b*v[2];
  return {x,-x,B(0),-y,2.*y,u*v[5]};
 }
 A6 linear(const A6&s)const{
  return {B(0),B(0),B(0),m1*s[0],m1*(s[1]-s[0]),B(0)};
 }
 M6 transfer(int N,const Weights&wt,const Weights&out)const{
  const double P=p.norm(),Q=q.norm();
  if(!(P<.95&&Q<.95))throw Reject("pole");
  double x=n?0:base.norm()/(1-P),y=1/(1-Q);
  double t=u.norm()*y,j=t*(wt[3]+wt[4])+b.norm()*wt[2]*y;
  double w=m.norm()+m1.norm(),g=x*a.norm()+ell.norm(),z=step.norm();
  double rho=safe(z*finite_max({(x*wt[3]+t*wt[1])/wt[0],x*wt[4]/wt[1]+t,x*wt[5]/wt[2],
              ((g+w)*wt[0]+j)/wt[3],((g+w)*wt[1]+w*wt[0]+2*j)/wt[4],
              (g*wt[2]+r.norm()*wt[1])/wt[5]+t}));
  double gap=(n?2.:1.)*(N+1)-rho;
  if(!(gap>.2))throw Reject("tail");
  M6 mat;
  B low=base*a;
  for(int col=0;col<(n?3:6);col++){
    A6 f{},h{},v{},sum{},last{};
    f[col]=B(1);if(n)f[col+3]=B(n);
    for(int k=0;k<=N;k++){
      for(int i=0;i<6;i++){
        sum[i]+=f[i];if(!n)v[i]=f[i]+p*v[i];
        if(i)h[i]=f[i]+q*h[i];
      }
      A6 rhs=other(h);
      if(!n)for(int i=0;i<3;i++){rhs[i]+=base*v[i+3];rhs[i+3]+=low*v[i];}
      B Y=m*f[0]+m1*last[0];
      rhs[3]+=ell*f[0]+Y;
      rhs[4]+=(ell+m)*f[1]+m1*last[1]-Y;
      rhs[5]+=ell*f[2]+r*f[1];
      if(k==N){
        // Residual on the truncated series: coefficient N, then two
        // geometric sequences from N+1 and one polynomial coefficient.
        auto A=pole(v),C=other(h),E=linear(f);
        double err=0;
        for(int i=0;i<6;i++)err=finite_max(err,(rhs[i].norm()+P/(1-P)*A[i].norm()+Q/(1-Q)*C[i].norm()+E[i].norm())/wt[i]);
        err=safe(z*err/gap);
        if(!(err<.25))throw Reject("tail width");
        for(int i=0;i<6;i++){
          sum[i].r=safe(sum[i].r+err*wt[i]);
          mat[i][col]=sum[i]*((n?1.:wt[col])/out[i]); // powers of two
        }
      }else{
        last=f;
        if(n){
          double d=n+2*(k+1),den=d*d-n*n;
          for(int i=0;i<3;i++){
            f[i]=quot(d*rhs[i]+rhs[i+3],den);
            f[i+3]=quot(double(n*n)*rhs[i]+d*rhs[i+3],den);
          }
        }else{
          B factor=quot(step,k+1);
          for(int i=0;i<6;i++)f[i]=factor*rhs[i];
        }
      }
    }
  }
  if(n)for(int i=3;i<6;i++)mat[i][i]=B(1);
  return mat;
 }
};
