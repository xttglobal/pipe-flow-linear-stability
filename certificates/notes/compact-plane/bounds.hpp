// Independent compact check.
// Three independent real symbols. All coefficient arrays are binary64.
#pragma once
#include "../replay/finite.hpp"
#include <complex>
#include <cmath>
#include <limits>
#include <stdexcept>
using cd=std::complex<double>;
static_assert(std::numeric_limits<double>::is_iec559);
constexpr double stretch=1.000000000001, dust=1e-140, UU=2.3e-16;
struct Fail:std::runtime_error{using std::runtime_error::runtime_error;};
inline double pad(double x){return finite_bound(x*stretch+dust);}
inline double length2(cd z){return finite_bound(z.real()*z.real()+z.imag()*z.imag());}
inline double modulus(cd z){return pad(std::sqrt(length2(z)));}
struct Af{
  cd c{},l[3]{},q[6]{};
  double r=0;
  Af()=default;
  Af(double x):c(x){}
  Af(cd x):c(x){}
  cd mid()const{return c;}
  static Af sym(double x,double d,int j){Af a(x);a.l[j]=d;return a;}
  double linear()const{
    double s=0;for(auto x:l)s+=std::sqrt(length2(x));return pad(s);
  }
  double quadratic()const{
    double s=0;for(auto x:q)s+=std::sqrt(length2(x));return pad(s);
  }
  double dev()const{return pad(linear()+quadratic()+r);}
  double mag()const{
    double s=pad(modulus(c)+dev());
    return s;
  }
  double taxicab()const{
    double s=std::abs(c.real())+std::abs(c.imag());
    for(auto x:l)s+=std::abs(x.real())+std::abs(x.imag());
    for(auto x:q)s+=std::abs(x.real())+std::abs(x.imag());
    return pad(s);
  }
  Af operator-()const{
    Af a=*this;a.c=-c;
    for(auto&x:a.l)x=-x;
    for(auto&x:a.q)x=-x;
    return a;
  }
  Af& operator+=(const Af&b){
    c+=b.c;
    for(int i=0;i<3;i++)l[i]+=b.l[i];
    for(int i=0;i<6;i++)q[i]+=b.q[i];
    r=pad(r+b.r+UU*taxicab());return *this;
  }
  Af& operator-=(const Af&b){return *this+=-b;}
};
inline Af operator+(Af a,const Af&b){return a+=b;}
inline Af operator-(Af a,const Af&b){return a-=b;}
inline Af operator*(const Af&a,const Af&b){
  Af f(a.c*b.c);
  for(int i=0;i<3;i++)f.l[i]=a.c*b.l[i]+a.l[i]*b.c;
  int k=0;
  for(int i=0;i<3;i++)for(int j=i;j<3;j++,k++)
    f.q[k]=a.c*b.q[k]+a.q[k]*b.c+
           (i==j?a.l[i]*b.l[i]:a.l[i]*b.l[j]+a.l[j]*b.l[i]);
  double A=a.taxicab(),B=b.taxicab(),qa=a.quadratic(),qb=b.quadratic();
  double hi=qa*b.linear()+qb*a.linear()+qa*qb;
  f.r=pad(hi+A*b.r+B*a.r+a.r*b.r+24*UU*A*B);
  return f;
}
inline Af operator*(const Af&a,cd z){
  Af f(a.c*z);
  for(int i=0;i<3;i++)f.l[i]=a.l[i]*z;
  for(int i=0;i<6;i++)f.q[i]=a.q[i]*z;
  f.r=pad((a.r+8*UU*a.taxicab())*modulus(z));return f;
}
inline Af operator*(cd z,const Af&a){return a*z;}
inline Af operator*(double z,const Af&a){return a*cd(z);}
inline Af operator*(const Af&a,double z){return a*cd(z);}

// Taylor expansion at the exact binary centre. Coefficient evaluation
// errors have a separate allowance from the nonpolynomial remainder.
inline Af expand(const Af&a,cd c,cd v,cd w,double tail){
  Af h=a;h.c=0.;
  Af f=h*v+(h*h)*w;f.c=c;
  double d=a.dev();
  f.r=pad(f.r+tail+128*UU*(modulus(c)+modulus(v)*d+modulus(w)*d*d));
  return f;
}
inline Af inv(const Af&a){
  double u=length2(a.c);
  if(!(u>1e-32&&u<1e32))throw Fail("centre");
  double m=std::sqrt(u)/stretch,d=a.dev();
  if(!(d<.9*m))throw Fail("inverse");
  cd v=std::conj(a.c)/u;
  return expand(a,v,-v*v,v*v*v,pad(d*d*d/(m*m*m*(m-d))));
}
inline Af sqrtT(const Af&a){
  // Only called for positive real kappa.
  double x=finite_bound(a.c.real());finite_bound(a.c.imag());
  if(!(a.c.imag()==0&&x>1e-4&&x<1e6))throw Fail("sqrt centre");
  double d=pad(a.dev()/x),s=std::sqrt(x);
  if(!(d<.9))throw Fail("root");
  return expand(a,s,.5/s,-.125/(x*s),pad(s*d*d*d/(16*(1-d))));
}
