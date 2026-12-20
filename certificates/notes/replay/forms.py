"""Use the derivative expressions as data. Enclose every non-dyadic constant."""
from pathlib import Path
import os
import re
import sys
def formula(src):
    src=src[src.index('template<class T>'):]
    src=src.replace('double eta=.36','T eta=rat<T>(.36)').replace('double tau=1.65','T tau=rat<T>(1.65)')
    src=src.replace('cd I(0,1),X(1,eta);','cd I(0,1); T X=T(1)+I*eta;')
    src=src.replace('cd I(0,1),dx(1,-.36);','cd I(0,1);const T dx=T(1)-I*rat<T>(.36);')
    src=src.replace('cd(.375,.225)','(T(.375)+I*rat<T>(.225))')
    src=src.replace('double floor=.4','T floor=rat<T>(.4)')
    src=src.replace('double sum=ctrl==2?', 'T sum=ctrl==2?')
    src=src.replace('T(-.024)','-rat<T>(.024)')
    for c in ['1./49','1./7','1.3','3.3','.35','.55','1.6','.015']:
        src=re.sub(re.escape(c)+r'(?![0-9])','rat<T>('+c+')',src)
    from fractions import Fraction
    number=r'(?:\d+\.\d*|\.\d+|\d+)(?:[Ee][-+]?\d+)?'
    token=r'(?<![\w.])('+number+r')(?![\w.])'
    for line in src.splitlines():
        code=re.sub(r'rat<T>\('+number+r'(?:/'+number+r')?\)', '@', line.split('//')[0])
        for literal in re.findall(token,code):
            d=Fraction(literal).denominator
            if d & (d-1):raise ValueError((literal,line))
        for divisor in re.findall(r'/\s*'+token,code):
            n=Fraction(divisor).numerator
            if not n or n & (n-1):raise ValueError((divisor,line))
    return src
base=Path('../contour')
print('#include "../contour/low/coeff.hpp"')
for name in ['outer/axis','core/core','joint/ray','joint/wide','low/metric']:
    print(formula((base/(name+'.hpp')).read_text()))
os.chdir(base/'low')
sys.path.insert(0,'.')
import make
print('namespace small {')
print(formula(make.ray().split('#include <cstdio>')[0]))
print('}')
