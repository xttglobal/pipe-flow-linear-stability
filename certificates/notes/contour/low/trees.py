"""Read the low frequency trees and their control verdicts."""
import sys
from pathlib import Path
sys.path.insert(0,'../joint')
from trees import parse

def check(name,seq):
    lines=iter(Path(name+'.log').read_text().splitlines())
    def read(tag):return next(l for l in lines if l.startswith(tag+' '))
    for mode,sg in seq:
        a='[49,128]' if mode=='cap' else '[0,0.625]'
        if read('root')!=f'root {mode} {sg} n 1 ctrl 0 ord 15 divs 64 [0,1] [1,1.732051] '+a:raise ValueError('limits')
        fields=read('trials').split();r=dict(zip(fields[::2],fields[1::2]))
        if r['FAIL']!='0' or float(r['worst'])>=0 or r['vol']!='1':raise ValueError('pass')
        tree=read('tree').split()[1];z=parse(tree,3)
        if z!=tuple(int(r[s]) for s in ('ok','skip','dep')):raise ValueError('counts')
        try:parse(tree[:-1],3)
        except (StopIteration,ValueError):pass
        else:raise ValueError('removed leaf undetected')
        print(mode,sg,*z)
    for ctrl in (1,2):
        if f'ctrl {ctrl} ' not in read('root') or not read('trials').endswith('FAIL 1'):raise ValueError('sign control')
    if list(lines)[-1]!='== done':raise ValueError('end')
for name in sys.argv[1:] or ('negative','cap','raywall'):
    check(name,{'negative':[('ray',-1),('cap',-1)],'cap':[('cap',1)],'raywall':[('ray',1)]}[name])
