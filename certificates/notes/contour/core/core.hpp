// Constant ray X=1+.36i. Local m^2=n^2+Lt, u=1/m, s=n^2/m^2.
// e=1/max(1,sqrt(lambda),sqrt(lambda |b-1|)), p=e sqrt(lambda), B=p^2 (b-1).
#pragma once
#include "../outer/outer.hpp"
template<class T> Mat<T> core(T u,T s,T e,T p,T B,T re,double J,int ctrl=0,double eta=.36,double tau=1.65,double jf=8,double neg=2,double amp=1){
  cd I(0,1),X(1,eta);T one(1),zero(0);
  T H=s+(one-s)*X,ih=inv(H),gam=s*ih,al=2.*(one-s)*X*ih,be=2.*al*gam;
  T e2=e*e,p2=p*p,m0=I*X*(B-I*eta*p2),D=e2*H+m0,iv=inv(D),mu=sqrtT(D),im=inv(mu);
  T a=X*iv,ae=X*im,m=m0*iv;
  T mp0=(2.*m0-2.*I*X*X*p2)*iv,lm=e2*al*H*iv+mp0,mp=mp0-m*lm;
  // Bars (Rb,Sb,rp,sp,c1,c2,b1,b2) factor out p to keep p=0 regular.
  T Rb=4.*I*p*a*gam,Sb=-Rb*(2.*one-m),R=p*Rb,S=p*Sb;
  T rp=Rb*(2.*one-al-lm),sp=-rp*(2.*one-m)+Rb*mp;
  T c1=be*Sb-Rb*X*S,c2=-Sb*(be+X*S),b1=-2.*al*Rb-rp,b2=2.*al*Rb-sp;
  T w0=2.*one-lm,w1=w0*m+mp,U0=w0+al,U1=w1+al*(2.*one-m);
  T u2=u*u,ua=u2*e2*a,cp=c2+m*c1,bp=b2+m*b1;
  T L=H+u2*X*S+ua*p*((Sb+m*Rb)*H-u2*cp),A0=al-ua*p*bp;
  T du=-.5*u*(one-s); // u times d log u/d log t
  Mat<T> A{},P{},Pdot{},M{};
  for(int b=0;b<6;b++){
    T Y=(b==0||b==2)?T(.5):zero,w=(b==1||b==3)?T(.5):zero;
    T Yp=b==0?T(.5):b==2?T(-.5):zero,wp=b==1?T(.5):b==3?T(-.5):zero;
    T Z=b==4?one:zero,U=b==5?one:zero;
    T W=Z+J*p*e*a*(w+m*Y),V=U+J*p*ae*(wp+m*Yp);
    T f=b<4?e:re,g=b<4?re:one;
    T f1=f*e*u2*(1./J),f2=f1*e*im;
    T G0=-f1*u*rp*W,G1=-f1*u*sp*W;
    T P0=-u*e*(al+.5*lm)*Yp+u2*e2*im*(be-R*X)*w+f2*((u2*c1-Rb*H)*W+u*b1*V);
    T P1=u*e*(2.*al*Yp+(al-.5*lm)*wp)-im*(m0*Y+u2*e2*(be+X*S)*w)+f2*((u2*c2-Sb*H)*W+u*b2*V);
    A[0][b]=.5*(G0+P0+mu*(Y+Yp))+e*du*(Y+Yp);
    A[2][b]=.5*(G0-P0-mu*(Y-Yp))+e*du*(Y-Yp);
    A[1][b]=.5*(G1+P1+mu*(w+wp))+e*du*(w+wp);
    A[3][b]=.5*(G1-P1-mu*(w-wp))+e*du*(w-wp);
    A[4][b]=.5*g*(U+u*ua*p*(sp+m*rp)*W-u*J*p*e*a*(w0*w+w1*Y));
    A[5][b]=.5*g*(L*W+u*A0*V-u2*J*p*e*a*(-be-X*S+m*(be-R*X))*w-u*J*p*ae*(U0*wp+U1*Yp))+du*U;
  }
  T b=-.25*m,bc=conjT(b),bd=-.125*u*e*mp,bdc=conjT(bd);
  double sign=ctrl==1?-1.:1.;
  T r=inv(u)* (1./7); // m/7
  T dr=.5*u*(one-s)*r;
  T Z=r*r,dZ=2.*r*dr;
  T f=one-Z;
  T a1=100.*sign*((J*J/(jf*jf))*f+Z), a3=-100.*sign*((J*J/(jf*jf)*neg)*f+10.*Z);
  T a0=16.*a1, a2=16.*a3;
  T da1=100.*sign*(1-J*J/(jf*jf))*e*dZ,da3=-100.*sign*(10-J*J/(jf*jf)*neg)*e*dZ;
  P[0][0]=a0+bc*a3*b;P[0][3]=bc*a3;P[3][0]=a3*b;P[3][3]=a3;
  P[1][1]=a1;P[1][2]=a1*b;P[2][1]=bc*a1;P[2][2]=a2+bc*a1*b;
  Pdot[0][0]=a3*(bc*bd+bdc*b);Pdot[0][3]=a3*bdc;Pdot[3][0]=a3*bd;
  Pdot[2][2]=a1*(bc*bd+bdc*b);Pdot[1][2]=a1*bd;Pdot[2][1]=a1*bdc;
  T ir=inv(sqrtT(H)),ic=conjT(ir),id=-.25*u*ir*(al-2.*(one-s)),idc=conjT(id);
  Pdot[0][0]+=16.*da1+bc*da3*b;Pdot[0][3]+=bc*da3;Pdot[3][0]+=da3*b;Pdot[3][3]=da3;
  Pdot[1][1]=da1;Pdot[1][2]+=da1*b;Pdot[2][1]+=bc*da1;Pdot[2][2]+=16.*da3+bc*da1*b;
  T sum=ctrl==2?T(-1.3):T(1.3),diff=-.75*Z,ddiff=-.75*dZ;
  T rot=tau*amp*(u2-one*(1./49)),drot=2.*tau*amp*u2*du;
  T mix=ir+I*rot*ih, dmix=id+I*ih*(drot-rot*.5*u*(al-2.*(one-s)));

  P[4][4]=T(diff);P[4][5]=sum*mix;P[5][4]=sum*conjT(mix);P[5][5]=diff*ir*ic;
  Pdot[4][4]=ddiff;Pdot[4][5]=sum*dmix;Pdot[5][4]=sum*conjT(dmix);Pdot[5][5]=ddiff*ir*ic+diff*(id*ic+ir*idc);
  for(int a=0;a<6;a++)for(int b=0;b<6;b++){
    T v=Pdot[a][b];for(int k=0;k<6;k++)v+=P[a][k]*A[k][b]+conjT(A[k][a])*P[k][b];
    M[a][b]=v;
  }
  return M;
}
