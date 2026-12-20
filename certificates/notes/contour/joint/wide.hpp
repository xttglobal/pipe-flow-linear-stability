// Straight wall segment x=1-y dx, dx=1-.36i.
// k, u=1/k, s=n²/k², w=y/(y+|c|), a0=.5+|c|, v=h/(y sqrt(y+|c|)).
// y and v can vanish. The last two rows already include the slow metric.
#pragma once
#include "../outer/outer.hpp"
template<class T> struct Big{
 T u,s,y,w,sa,isa,v,p,sp,su,az,au,cz,cu,bz,rate,rr;
 int sg;
};
template<class T> Mat<T> wide(Big<T> i,int ctrl=0,double cut=6.5,double S0=.75,double floor=.4,double Sz=4.){
 const cd I(0,1),dx(1,-.36);T one(1),zero(0);
 T u=i.u,s=i.s,y=i.y,v=i.v,w=i.w,az=i.az,au=i.au,cz=i.cz,cu=i.cu,bz=i.bz,su=i.su;
  T x=one-y*dx,phi=dx*inv(x)*.5,H=one-(one-s)*y*dx,ih=inv(H);
  T gam=s*ih,al=2.*(one-s)*x*ih,be=2.*al*gam,G=one-y*(one-s),ig=inv(G);
  T p=i.p,m0=I*x*(w*dx-double(i.sg)*(one-w)),D=p*p*H+m0,iv=inv(D),mu=sqrtT(D),im=inv(mu);
  T a=x*iv,ae=x*im,m=m0*iv,R=4.*I*w*a*gam,B=-R*(2.*one-m);
  T mp0=(2.*y*m0-2.*I*w*x*x)*iv,lm=p*p*al*H*y*iv+mp0,mp=mp0-m*lm;
  T rp=R*(y*(2.*one-al)-lm),sp=-rp*(2.*one-m)+R*mp;
  T c1=be*B*y-R*x*B,c2=-B*(be*y+x*B),b1=-2.*al*y*R-rp,b2=2.*al*y*R-sp;
  T w0=2.*y-lm,w1=w0*m+mp,U0=w0+y*al,U1=w1+y*al*(2.*one-m);
  T v2=v*v,cp=c2+m*c1,bp=b2+m*b1,ap=sp+m*rp,L=H*(one+y*v2*a*(B+m*R)),L1=x*B-y*v2*a*cp;
  T Z0=v2*a*ap,Da=al-v2*a*bp;
  T f=one,df=zero;
  T base=floor*one+(8.-floor)*i.rate, j=base*sqrtT(G)*i.isa,ij=i.sa*inv(base)*inv(sqrtT(G));
  T dj=v*(.5*w+1.5*(8.-floor)*i.rate*inv(base)-.5*y*(one-s)*ig);

  T ir=inv(sqrtT(H)),ic=conjT(ir),dr=-(one-s)*dx*ih,dir=.5*ir*dr;
  T asc=u*u*inv(sqrtT(G))*ih,ascd=asc*(dr-.5*(one-s)*ig);
  T Z=-.75*f-2.*cut*u*u-Sz*(one-2.*y)*(.0078125*one-v),O=1.3*(ir+3.3*I*y*(one-f)*asc);
  T Od=1.3*(dir+3.3*I*((y*(one-f))*ascd-((one-f)+y*df)*asc));
  T h=.35*one+1.3*y;
  T U=-.75*f*ir*ic*h+S0*v*(one-2.*y*i.rr);
  T Ud=-.75*((df*h-1.3*f)*ir*ic+f*h*(dir*ic+ir*conjT(dir)));
  if(ctrl==2){O=-O;Od=-Od;}
  Mat<T> A{},P{},Pdot{},N{},M{};
  for(int b=0;b<6;b++){
    T Y=(b==0||b==2)?T(.5):zero,q=(b==1||b==3)?T(.5):zero;
    T Yp=b==0?T(.5):b==2?T(-.5):zero,qp=b==1?T(.5):b==3?T(-.5):zero;
    T Wf=p*j*a*(q+m*Y),Uf=j*ae*(qp+m*Yp);
    T scale=b<4?v:(b==4?cz:cu),W=Wf+(b==4?one:zero),V=Uf+(b==5?one:zero);
    T f1=scale*v*ij, f2=f1*v*y;
    T G0=-f1*u*rp*W,G1=-f1*u*sp*W;
    T P0=-(al*y+.5*lm)*v*Yp+im*(v2*y*(be*y-R*x)*q+f2*(u*c1*W+b1*V)-f1*y*p*R*H*W);
    T P1=v*(2.*al*y*Yp+(al*y-.5*lm)*qp)+im*(-m0*Y-v2*y*(be*y+x*B)*q+f2*(u*c2*W+b2*V)-f1*y*p*B*H*W);
    A[0][b]=phi*(G0+P0+mu*(Y+Yp))+dj*(Y+Yp);
    A[2][b]=phi*(G0-P0-mu*(Y-Yp))+dj*(Y-Yp);
    A[1][b]=phi*(G1+P1+mu*(q+qp))+dj*(q+qp);
    A[3][b]=phi*(G1-P1-mu*(q-qp))+dj*(q-qp);
    if(b<4){
      T UF=u*L1*Wf+y*Da*Uf-y*v*j*a*(-be*y-x*B+m*(be*y-R*x))*q-j*ae*(U0*qp+U1*Yp);
      T ZF=y*Z0*Wf-p*j*a*(w0*q+w1*Y),ZB=u*u*Z0*Wf-u*v*j*a*(w0*q+w1*Y);
      N[4][b]=phi*(cz*(Z*ZF+cut*ZB+O*UF)+i.sp*az*O*L*Wf);
      N[5][b]=phi*(cu*(conjT(O)*ZF+U*UF)+i.sp*au*U*L*Wf);
    }
  }
  N[4][4]=phi*((Z*u*az*az+cut*y*bz*bz)*Z0+O*(az*L+su*bz*L1)*az);
  N[4][5]=phi*(Z*az+cut*su*bz+O*u*az*Da)*au;
  N[5][4]=phi*(conjT(O)*u*az*Z0+U*(az*L+su*bz*L1))*au;
  N[5][5]=phi*(conjT(O)+U*u*Da)*au*au;
  Pdot[4][4]=-2.*Sz*(.0078125*one-v)*u*az*az+cut*bz*bz+Sz*(one-2.*y)*(one+.5*w)*cz*cz;
  Pdot[4][5]=Od*u*az*au;Pdot[5][4]=conjT(Pdot[4][5]);Pdot[5][5]=Ud*u*au*au+S0*(one+.5*w)*cu*cu;
  T b=-.25*m,bc=conjT(b),bd=-.25*phi*v*mp,bdc=conjT(bd);
  double sign=ctrl==1?-1.:1.;
  T a0(1600*sign),a1(100*sign),a3=-100.*sign*(one+9.*f),a2=16.*a3,ad=-900.*sign*df*y*v;
  P[0][0]=a0+bc*a3*b;P[0][3]=bc*a3;P[3][0]=a3*b;P[3][3]=a3;
  P[1][1]=a1;P[1][2]=a1*b;P[2][1]=bc*a1;P[2][2]=a2+bc*a1*b;
  Pdot[0][0]=a3*(bc*bd+bdc*b)+ad*bc*b;Pdot[0][3]=a3*bdc+ad*bc;Pdot[3][0]=a3*bd+ad*b;Pdot[3][3]=ad;
  Pdot[2][2]=a1*(bc*bd+bdc*b)+16.*ad;Pdot[1][2]=a1*bd;Pdot[2][1]=a1*bdc;
  for(int a=0;a<4;a++)for(int b=0;b<6;b++)for(int d=0;d<4;d++)N[a][b]+=P[a][d]*A[d][b];
  for(int a=0;a<6;a++)for(int b=0;b<6;b++)M[a][b]=Pdot[a][b]+N[a][b]+conjT(N[b][a]);
  return M;
}
