// Coefficients F,O,U of the slow form [[F/y,O],[O*,U]] before adding
// the short-scale slope to U. dF and dO include the factor y, dU does not.
#pragma once
#include "coeff.hpp"
template<class T> struct Slow { T F,O,U,dF,dO,dU; };
template<class T> Slow<T> flux(const T& k,const T& u,const T& y,const T& w,int sg){
 const cd I(0,1);T one(1),L=k*k-one,m2=one+.375*L,H=one+cd(.375,.225)*L;
 T f=(1./49)*m2,ir=k*inv(sqrtT(H)),z=one-1.6*y,r=one-z;
 T g=1.3*(ir+.55*I*(one-f)*k*inv(sqrtT(m2))*inv(H));
 Slow<T> out{-.46875*f,g,-.75*f*ir*conjT(ir)-.015*z,T(0),T(0),T(-.024)};
 T b[4]{},bp[4]{},a[3]{},ap[3]{};
 int p=sg<0?2:3,q=sg<0?0:3;
 if(q){
   T h=w*w*inv(w*w+(one-w)*(one-w)),j=one-h,dh=-2.*h*j;
   b[0]=j*j*j;b[1]=3.*h*j*j;b[2]=3.*h*h*j;b[3]=h*h*h;
   bp[0]=-3.*dh*j*j;bp[1]=3.*dh*j*(j-2.*h);bp[2]=3.*dh*h*(2.*j-h);bp[3]=3.*dh*h*h;
 }else b[0]=one;
 if(p==3){
   a[0]=3.*z*r*r;a[1]=3.*z*z*r;a[2]=z*z*z;
   ap[0]=3.*r*r*(r-2.*z);ap[1]=3.*r*z*(2.*r-z);ap[2]=3.*r*z*z;
 }else{
   a[0]=2.*z*r;a[1]=z*z;ap[0]=2.*r*(r-z);ap[1]=2.*r*z;
 }
 const double *C=sg<0?negcoef:poscoef;
 T c[4]{},d[4]{};
 for(int i=0;i<=q;i++)for(int j=0;j<p;j++){
   T t=b[i]*a[j],dt=b[i]*ap[j]+bp[i]*a[j];
   for(int l=0;l<4;l++){double v=C[(l*(q+1)+i)*p+j];c[l]+=v*t;d[l]+=v*dt;}
 }
 out.F+=u*u*c[0];out.O+=u*(c[1]+I*c[2]);out.U+=y*u*c[3];
 out.dF=u*u*d[0];out.dO=u*(d[1]+I*d[2]);out.dU+=u*(d[3]-c[3]);
 return out;
}
