// Reject non-finite data before reducing bounds. This failure is fatal,
// including inside a trial that would otherwise trigger subdivision.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <initializer_list>
[[noreturn]] inline void nonfinite(){
 std::fputs("FAIL non-finite operand\n",stderr);std::fflush(stderr);
 std::_Exit(70);
}
template<class M> inline void finite_matrix(const M& m){
 if(!m.allFinite())nonfinite();
}
inline double finite_bound(double x){
 if(!std::isfinite(x))nonfinite();
 return x;
}
inline double finite_max(std::initializer_list<double> a){
 for(double x:a)finite_bound(x);
 return std::max(a);
}
inline double finite_max(double a,double b){return std::max(finite_bound(a),finite_bound(b));}
inline double finite_min(double a,double b){return std::min(finite_bound(a),finite_bound(b));}
