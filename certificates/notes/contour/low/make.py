"""Specialize the joint transfer and derivative, leaving the common algebra intact."""
from pathlib import Path
import sys
def joint(file):
    return Path('../joint',file).read_text()
def block(src,begin,end,repl):
    assert src.count(begin)==src.count(end)==1,(begin,end)
    i=src.index(begin);j=src.index(end,i)
    return src[:i]+repl+src[j:]
def sub(src,*repls):
    for old,new in repls:
        assert old in src, old
        src=src.replace(old,new)
    return src
def ray():
    h=block(joint('ray.hpp'),'  T ir=','  if(ctrl==2)', '''  auto q0=flux(k,u,y,w,i.sg);
  T F=q0.F,O=q0.O,Od=q0.dO,U=q0.U+S0*v*(one-1.6*y*i.rr);
  T Ud=q0.dU;
''')
    h=sub(h,('(Z*kz+cut*u*lz)','F'),('(Z*kz*kz+cut*y*lz*lz)','(F*y)'),
          ('-.75*df*kz*kz+cut*lz*lz','F+q0.dF'),('Od*kz*ku','Od*ku'))
    c=joint('cert.cpp')
    c=sub(c,('#include "ray.hpp"','#include "metric.hpp"\n'+h),('rate=2.*y*root(2.*y)','rate=1.6*y*root(1.6*y)'),
          ('.5+lo','.625+lo'),('.5+hi','.625+hi'),('mode=="F"?.5','mode=="F"?.625'))
    return block(c,' double kl=n==',' Box initial',' double kl=1.,kh=1.732051;\n')
if __name__=='__main__' and sys.argv[1]=='ray':print(ray().replace('#pragma once',''))
