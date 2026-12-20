#pragma once
#include "propagate.hpp"
#include <Eigen/Dense>
using E6=Eigen::Matrix<cd,6,6>;
using E3=Eigen::Matrix<cd,3,3>;
using R3=Eigen::Matrix<double,3,3>;
using M3=std::array<std::array<B,3>,3>;
struct Plane{
 E6 frame=E6::Identity();
 M3 G{};
 R3 err=R3::Zero();
 B coeff(int i,int j)const{
   B f=G[i][j];f.r=safe(f.r+err(i,j));return f;
 }
 void push(const M6&phi,bool final=false){
  M6 raw,T;
  E6 mid;
  for(int i=0;i<6;i++)for(int j=0;j<6;j++){
    for(int k=0;k<6;k++)raw[i][j]+=phi[i][k]*frame(k,j);
    mid(i,j)=raw[i][j].center();
  }
  finite_matrix(mid);
  if(final){
    frame=E6::Identity();T=raw;
  }else{
    // A QR decomposition only chooses a frame. Bound its actual defect.
    frame=mid.householderQr().householderQ();
    finite_matrix(frame);
    double defect=0,top=0;
    for(int i=0;i<6;i++){
      double row=0;
      for(int j=0;j<6;j++){
        B a(i==j?-1.:0.);
        for(int k=0;k<6;k++){
          cd h=std::conj(frame(k,i));T[i][j]+=h*raw[k][j];
          a+=B(h)*frame(k,j);
        }
        row+=a.norm();top=finite_max(top,T[i][j].norm());
      }
      defect=finite_max(defect,safe(row));
    }
    if(!(defect<1e-7))throw Reject("defect");
    for(auto &r:T)for(auto &x:r)x.r=safe(x.r+defect*top/(1-defect));
  }
  // Split T=(A B; C D). Form X=A+BG, Y=C+DG.
  M3 X,Y;
  E3 x;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){
    X[i][j]=T[i][j];Y[i][j]=T[i+3][j];
    for(int k=0;k<3;k++){X[i][j]+=T[i][k+3]*G[k][j];Y[i][j]+=T[i+3][k+3]*G[k][j];}
    x(i,j)=X[i][j].center();
  }
  finite_matrix(x);E3 J=x.inverse();
  finite_matrix(J);
  R3 absJ;
  M3 K,H;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){
    absJ(i,j)=mag(J(i,j));
    K[i][j]=B(i==j?1.:0.);
    for(int k=0;k<3;k++){
      K[i][j]-=X[i][k]*J(k,j);H[i][j]+=Y[i][k]*J(k,j);
    }
  }
  // F is just a candidate. Its actual residual is used below.
  M3 F=H;
  for(int it=0;it<2;it++){
    M3 f=H;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)f[i][j]+=F[i][k]*K[k][j];
    F=f;
  }
  for(auto &r:F)for(auto &z:r)z.r=0;
  R3 D,U,V,W;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){
    B r=H[i][j]-F[i][j],d=T[i+3][j+3];
    for(int k=0;k<3;k++){
      r+=F[i][k]*K[k][j];d-=F[i][k]*T[k][j+3];
    }
    D(i,j)=r.norm();U(i,j)=d.norm();V(i,j)=K[i][j].norm();W(i,j)=T[i][j+3].norm();
  }
  R3 R=(D+U*err*absJ)*guard,Q=(V+W*err*absJ)*guard;
  finite_matrix(R);finite_matrix(Q);
  // A positive supersolution for the error, checked by substitution.
  R3 inv=(R3::Identity()-Q).inverse();
  finite_matrix(inv);R3 test=(R.array()+1e-42).matrix()*inv;
  test*=1.00000001;
  finite_matrix(test);if(test.minCoeff()<=0||test.maxCoeff()>1.5)throw Reject("graph");
  R3 rhs=(R+test*Q)*guard;
  finite_matrix(rhs);if(!(test.array()>rhs.array()).all())throw Reject("contraction");
  err=test;G=F;
 }
};
