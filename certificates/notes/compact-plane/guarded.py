"""Assemble the compact verifier with absolute rounding allowances.

The input partitions, Taylor recursion and two graph projections are those of
verify.cpp. Fail closed if any specialization no longer identifies its target.
"""
from pathlib import Path
import subprocess
import sys

def read(p):
    return Path(p).read_text()

def amend(s,a,b,n=1):
    if s.count(a)!=n:raise ValueError(a)
    return s.replace(a,b)

frame=read('../contour/core/plane.hpp')
frame=amend(frame,'#pragma once','')
frame=amend(frame,'struct Plane{','''inline R3 abs_bound(const C3& a){
  R3 r;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)r(i,j)=modulus(a(i,j));
  return r;
}
inline R3 bound(R3 a){
  finite_matrix(a);if(a.minCoeff()<0)throw Fail("bound");
  R3 b=(a.array()*up+dust).matrix();finite_matrix(b);return b;
}
struct Plane{''')
frame=amend(frame,'J.cwiseAbs()', 'abs_bound(J)',2)
frame=amend(frame,'R3 Q=(k0+b*E*abs_bound(J))*up;', 'R3 Q=bound(k0+b*E*abs_bound(J));')
frame=amend(frame,'R3 base=(r+d*E*abs_bound(J))*up;', 'R3 base=bound(r+d*E*abs_bound(J));')
frame=amend(frame,'E=(base+E*Q)*up;', 'E=bound(base+E*Q);')
frame=amend(frame,'v.r+=up*mag*defect/(1-defect);','v.r=pad(v.r+mag*defect/(1-defect));')
step=subprocess.check_output([sys.executable,'-B','flow.py'],text=True)
step=amend(step,'#pragma once','')
step=amend(step,'#include "plane.hpp"','')
step=amend(step,'z.r+=UU*z.mag();','z.r=pad(z.r+UU*z.mag());')
step=amend(step,'if(start)H=1;', '''if(start)H=1;
  else if(!(H<.5))throw Fail("pole at zero");''')
step=amend(step,'V6 zero{};', '''if(!(q<.98))throw Fail("geometric tail");
  V6 zero{};''')
step=amend(step,'sum[i].r+=err*w.w[i]*up;', 'sum[i].r=pad(sum[i].r+err*w.w[i]);')
test=read('verify.cpp')
test=amend(test,'v.r+=up*bound*defect/(1-defect);','v.r=pad(v.r+bound*defect/(1-defect));')
test=amend(test,'puts("controls refused");','''// A squared modulus can underflow at 2^-600.
 Af small(cd(0x1p-600,0));
 if(!(length2(small.c)==0 && small.mag()>=0x1p-600))return 1;
 puts("absolute floor passed");
 puts("controls refused");''')
print('#include "bounds.hpp"')
print(frame,step,test,sep='\n')
