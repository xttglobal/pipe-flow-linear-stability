"""Specialize the first core solver to general straight steps x(1+h z)."""
from pathlib import Path
src=Path('../contour/core/flow.hpp').read_text()
def replace(a,b):
    global src
    if src.count(a)!=1:raise ValueError(a)
    src=src.replace(a,b)
replace('const Af ray=disk(cd(1,.36),1e-16);','')
replace('Op(const Par&p,double a,bool atzero)', 'Op(const Par&p,Af x,bool atzero)')
replace('Af x=Af(ray)*a;', '')
replace('double a,double h0,', 'cd x,cd dx,')
replace('const bool start=h0==0;', 'const bool start=dx==cd(0);')
replace('Op o(p,a,start);Af h=start?Af(1):quotient(Af(h0),a);','Op o(p,Af(x),start);Af h=start?Af(1):dx*inv(Af(x));')
replace('AA block(', 'AA advance(')
print(src)
