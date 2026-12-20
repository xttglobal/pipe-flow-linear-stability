// Quadratic replay arithmetic.
// Range on [-1,1]^d. Basis 1, linear terms, then quadratic terms by rows.
#pragma once
#include <complex>
#include <array>
#include <cmath>
#include <algorithm>
#include <stdexcept>
#include <limits>
using cd=std::complex<double>;
using std::max;using std::min;
struct Reject:std::runtime_error{using std::runtime_error::runtime_error;};
#include "finite.hpp"
constexpr double guard=1.000000000001,eps=1.12e-16,tiny=1e-146;
static_assert(std::numeric_limits<double>::is_iec559);
inline double length(cd x){return finite_bound(std::sqrt(x.real()*x.real()+x.imag()*x.imag()));}
inline double safe(double x){return finite_bound(x*guard+tiny);}
inline double mag(cd x){return length(x)*(1+5*eps)+tiny;}
inline double lower(cd x){return finite_max(0.,length(x)/guard-tiny);}
template<int d>struct Model{
 static constexpr int dim=d,n=1+d+d*(d+1)/2;
 std::array<cd,n> c{};
 double r=0;
 Model()=default;
 Model(double a){c[0]=a;}
 Model(cd a){c[0]=a;}
 static Model interval(cd z,double radius){Model f(z);f.r=radius;return f;}
 static Model variable(double lo,double hi,int i){
   if(!(finite_bound(hi)>=finite_bound(lo)&&i>=0&&i<d))throw Reject("variable");
   Model a((lo+hi)*.5);a.c[i+1]=(hi-lo)*.5;
   a.r=4*eps*(std::abs(lo)+std::abs(hi))+tiny;
   return a;
 }
 cd center()const{return c[0];}
 double sum(int start,int stop)const{
  double a=0;for(int i=start;i<stop;i++)a+=length(c[i]);return finite_bound(a*(1+40*eps)+tiny);
 }
 double dev()const{return finite_bound((sum(1,n)+r)*(1+4*eps)+tiny);}
 double norm()const{return finite_bound((sum(0,n)+r)*(1+4*eps)+tiny);}
 double lower()const{return finite_max(0.,::lower(c[0])-dev())/guard;}
 double real_lower()const{
  double x=0;for(int i=1;i<n;i++)x+=std::abs(c[i].real());
  return finite_bound(c[0].real()-safe(x+r));
 }
 Model operator-()const{Model b;for(int i=0;i<n;i++)b.c[i]=-c[i];b.r=r;return b;}
 Model& operator+=(const Model&b){
  double l=0;
  for(int i=0;i<n;i++){
   c[i]+=b.c[i];
   l+=std::abs(c[i].real())+std::abs(c[i].imag());
  }
  r=(r+b.r+3*eps*l)*(1+5*eps)+tiny;
  return *this;
 }
 Model& operator-=(const Model&b){return *this+=-b;}
 friend Model operator+(Model a,const Model&b){return a+=b;}
 friend Model operator-(Model a,const Model&b){return a-=b;}
 friend Model operator*(const Model&a,const Model&b){
  Model z;z.c[0]=a.c[0]*b.c[0];
  for(int i=1;i<=d;i++)z.c[i]=a.c[0]*b.c[i]+a.c[i]*b.c[0];
  int k=d+1;
  for(int i=1;i<=d;i++)for(int j=i;j<=d;j++,k++){
   z.c[k]=a.c[0]*b.c[k]+a.c[k]*b.c[0]+a.c[i]*b.c[j];
   if(i!=j)z.c[k]+=a.c[j]*b.c[i];
  }
  double p=a.sum(1,d+1),q=b.sum(1,d+1),u=a.sum(d+1,n),v=b.sum(d+1,n);
  double A=mag(a.c[0])+p+u,B=mag(b.c[0])+q+v;
  z.r=(u*(q+v)+p*v+a.r*(B+b.r)+A*b.r+48*eps*A*B)*(1+32*eps)+tiny;
  return z;
 }
 friend Model operator*(const Model&a,cd b){
  Model z;double l=0;
  for(int i=0;i<n;i++){z.c[i]=a.c[i]*b;l+=std::abs(a.c[i].real())+std::abs(a.c[i].imag());}
  z.r=((a.r+12*eps*l)*mag(b))*(1+16*eps)+tiny;return z;
 }
 friend Model operator*(cd b,const Model&a){return a*b;}
 friend Model operator*(const Model&a,double b){return a*cd(b);}
 friend Model operator*(double b,const Model&a){return a*cd(b);}
 friend Model conjT(Model a){for(auto &x:a.c)x=std::conj(x);return a;}
 friend Model realT(Model a){for(auto &x:a.c)x=x.real();return a;}
 friend Model inv(const Model&a){
   // Any approximate reciprocal suffices. H=1-u*a, 1/a=u(1+H+H^2)+u H^3/(1-H).
   length(a.c[0]);cd u=1./a.c[0];length(u);Model h=Model(1)-a*u;double t=h.norm();
   if(!(t<.92))throw Reject("reciprocal");
   Model z=u*(Model(1)+h+h*h);z.r=safe(z.r+mag(u)*t*t*t/(1-t));return z;
 }
 friend Model sqrtT(const Model&a){
   // Check the centre chosen by the library using only its square.
   length(a.c[0]);cd s=std::sqrt(a.c[0]);length(s);if(!(s.real()>0))throw Reject("root");
   Model w=Model(s)*s;
   double delta=safe((a-w).norm()+w.r);
   length(w.c[0]);if(!(w.c[0].real()>delta||std::abs(w.c[0].imag())>delta))throw Reject("branch");
   Model h=(a-w)*inv(w);double t=h.norm();
   if(!(t<.92))throw Reject("root radius");
   Model z=s*(Model(1)+.5*h-.125*h*h);
   z.r=safe(z.r+mag(s)*t*t*t/(16*(1-t)));return z;
 }
 // Restrict each parameter to either half of its interval.
 Model octant(unsigned code)const{
  Model f(c[0]);double x[d+1];
  for(int i=1;i<=d;i++){
    x[i]=code&(1u<<(i-1))?.5:-.5;f.c[i]=.5*c[i];f.c[0]+=c[i]*x[i];
  }
  int k=d+1;
  for(int i=1;i<=d;i++)for(int j=i;j<=d;j++,k++){
   f.c[k]=.25*c[k];f.c[0]+=c[k]*(x[i]*x[j]);
   f.c[i]+=.5*x[j]*c[k];f.c[j]+=.5*x[i]*c[k];
  }
  f.r=safe(r+1e-13*sum(0,n));return f;
 }
};
