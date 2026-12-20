"""Check the exact bisection structure and roots of the moving wall transfer.

Checks completeness and counts. The numerical tests at leaves and the
parameter clips require a separate replay.
"""
import sys
from pathlib import Path
from fractions import Fraction as F
import re

def roots():
    for n in range(1,4):
        yield ('cap1tight' if n==1 else 'cap'+str(n)),('cap',1,n,F('.866'),2)
    for name,mode,sg,a,b in [('capmid','cap',1,2,8),('caphigh','cap',1,8,49),
                             ('capneg','cap',-1,F('.866'),49),('rayneg','ray',-1,0,49),
                             ('raylow','ray',1,0,2),('rayhigh','ray',1,2,49)]:
        yield name,(mode,sg,0,a,b)

def parse(tree,dim=4):
    it=iter(tree)
    def visit(d):
        c=next(it)
        if c in '0s':
            return int(c=='0'),int(c=='s'),d
        if c not in '1234'[:dim] or d>=38:raise ValueError('split')
        a,b,p=visit(d+1)
        x,y,q=visit(d+1)
        return a+x,b+y,max(p,q)
    answer=visit(0)
    if next(it,None) is not None:raise ValueError('trailing subtree')
    return answer

def check(lines,root):
    mode,sg,n,a,b=root
    head=next(l for l in lines if l.startswith('root '))
    if head.split()[:11]!=f'root {mode} {sg} n {n} ctrl 0 ord 15 divs 64'.split():raise ValueError('root')
    limits=[(F(l),F(h)) for l,h in re.findall(r'\[([.\d]+),([.\d]+)\]',head)]
    if limits!=[(0,1),(a,b),(35,128) if mode=='cap' else (0,F('.5')),(0,1)]:raise ValueError('limits')
    fields=next(l for l in lines if l.startswith('trials ')).split()
    results=dict(zip(fields[::2],fields[1::2]))
    if results['FAIL']!='0' or float(results['worst'])>=0 or F(results['vol'])!=1:raise ValueError('pass')
    for line in lines:
        if line.startswith('split '):continue
        if not line.startswith('tree '):raise ValueError(line[:50])
        answer=parse(line.split()[1],3 if n else 4)
        if answer!=tuple(int(results[s]) for s in ('ok','skip','dep')):raise ValueError('counts')
        if list(lines)!=['== done']:raise ValueError('finish')
        return answer
    raise ValueError('no tree')

def main(only):
    for name,root in roots():
        if only and name not in only:continue
        lines=Path(name+'.log').read_text().splitlines()
        print(name,*check(iter(lines),root))
        i=next(i for i,l in enumerate(lines) if l.startswith('tree '))
        lines[i]=lines[i][:-1]
        try:check(iter(lines),root)
        except (ValueError,StopIteration):pass
        else:raise ValueError('removed leaf undetected')
    if set(only)-dict(roots()).keys():raise ValueError('unknown tree')
    print('All requested trees complete, removed leaves detected.')
if __name__=='__main__':main(sys.argv[1:])
