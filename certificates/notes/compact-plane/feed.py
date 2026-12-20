"""Pair each root with its exact bisection tree. The bounds are recomputed."""
from input import read,bits
from pathlib import Path
from math import isfinite
import sys
def parse(t):
    depth=[0]
    for ch in t:
        if not depth or ch not in '0123':raise ValueError('nodes')
        d=depth.pop()
        if d>24:raise ValueError('depth')
        if ch!='0':depth.extend([d+1]*2)
    if depth:raise ValueError('truncated')
    return len(t)
def trees(path,part,count):
    lines=Path(path).read_text().splitlines()
    if lines[-1]!='== done' or 'controls refused' not in lines:raise ValueError('incomplete')
    if lines.count(f'partition {part} {count}')!=1:raise ValueError('partition')
    table={};nodes=0
    for line in lines:
        if line.startswith('pass '):
            _,i,size,upper,t=line.split()
            i=int(i)
            if i in table or not isfinite(float(upper)) or not 0<=float(upper)<1 or parse(t)!=int(size):raise ValueError(line)
            table[i]=t;nodes+=len(t)
    if set(table)!=set(range(part,37554,count)):raise ValueError('IDs')
    if not lines[-2].startswith(f'tiles {len(table)} calls {nodes} FAIL 0 seconds '):raise ValueError('counts')
    return table
def feed(path,part,count):
    table=trees(path,part,count)
    for i,n,x in read():
        if i in table:print(i,n,*map(bits,x),table.pop(i))
    if table:raise ValueError('missing root')
if __name__=='__main__':feed(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
