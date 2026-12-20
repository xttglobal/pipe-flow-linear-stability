// Graph enclosure of §11.4.
#pragma once
#include <Eigen/Dense>
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <algorithm>
using C6=Eigen::Matrix<cd,6,6>;
using C3=Eigen::Matrix<cd,3,3>;
using R3=Eigen::Matrix<double,3,3>;
using AA=std::array<std::array<Af,6>,6>;
using A3=std::array<std::array<Af,3>,3>;

constexpr double up=1+1e-11;
double normsup(const R3 &a){finite_matrix(a);
  auto rows=a.rowwise().sum().eval();finite_matrix(rows);
  return finite_bound(up*rows.maxCoeff());}
Af disk(cd z,double r){Af a(z);a.r=r;return a;}

struct Plane{
  C6 T=C6::Zero();
  A3 G{};
  R3 E=R3::Zero();
  Plane(){T=C6::Identity();}
  void push(const AA &phi){
    C6 mid;
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)mid(i,j)=phi[i][j].mid();
    finite_matrix(mid);C6 proposal=mid*T;finite_matrix(proposal);
    C6 U=proposal.householderQr().householderQ();finite_matrix(U);
    // Compute M=U^{-1} phi T. Enclose the small difference from U^* phi T
    // with the row norm of U^* U - I evaluated in ball arithmetic.
    AA a,m;
    double defect=0,mag=0;
    for(int i=0;i<6;i++){
      double f=0;
      for(int j=0;j<6;j++){
        Af q(i==j?-1.:0.);
        for(int k=0;k<6;k++){
          a[i][j]+=phi[i][k]*T(k,j);
          q+=Af(std::conj(U(k,i)))*U(k,j);
        }
        f+=q.mag();
      }
      defect=finite_max(defect,f*up);
    }
    if(!(defect<1e-8))throw Fail("basis");
    for(int i=0;i<6;i++)for(int j=0;j<6;j++){
      for(int k=0;k<6;k++)m[i][j]+=std::conj(U(k,i))*a[k][j];
      mag=finite_max(mag,m[i][j].mag());
    }
    for(auto &row:m)for(auto &v:row)v.r+=up*mag*defect/(1-defect);
    // X = A + B G, Y = C + D G.
    A3 X,Y,F; C3 x;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
      X[i][j]=m[i][j];Y[i][j]=m[3+i][j];
      for(int k=0;k<3;k++){X[i][j]+=m[i][k+3]*G[k][j];Y[i][j]+=m[i+3][k+3]*G[k][j];}
      x(i,j)=X[i][j].mid();
    }
    finite_matrix(x);C3 J=x.inverse();finite_matrix(J); // any right preconditioner
    // Three fixed-point iterations give the polynomial through degree two.
    // The residual below is recomputed for this exact binary polynomial.
    A3 H,K;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
      K[i][j]=Af(i==j?1.:0.);
      for(int k=0;k<3;k++){
        K[i][j]-=X[i][k]*J(k,j);H[i][j]+=Y[i][k]*J(k,j);
      }
    }
    F=H;
    for(int it=0;it<2;it++){
      A3 V=H;
      for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)V[i][j]+=F[i][k]*K[k][j];
      F=V;
    }
    for(auto &row:F)for(auto &v:row)v.r=0;
    R3 r,b,d,k0;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
      Af y=H[i][j]-F[i][j],v=m[i+3][j+3];
      for(int k=0;k<3;k++){
        y+=F[i][k]*K[k][j];v-=F[i][k]*m[k][j+3];
      }
      r(i,j)=y.mag();d(i,j)=v.mag();b(i,j)=m[i][j+3].mag();k0(i,j)=K[i][j].mag();
    }
    R3 Q=(k0+b*E*J.cwiseAbs())*up;
    double q=normsup(Q); if(!(q<.95))throw Fail("graph inverse");
    R3 base=(r+d*E*J.cwiseAbs())*up;
    // Componentwise contraction: E' <= base + E' Q. Iterate from an upper bound.
    E.setConstant(finite_bound(normsup(base)/(1-q)*up));
    for(int i=0;i<8;i++) E=(base+E*Q)*up;
    finite_matrix(E);if(!(E.maxCoeff()<1))throw Fail("graph width");
    G=F;T=U;
  }
};
