"""Check the archived computation records. No numerical solver is run."""
import json
from pathlib import Path
import hashlib
import sys
import os
import subprocess
import gzip
from collections import Counter
from contextlib import contextmanager

base=Path(__file__).resolve().parent

@contextmanager
def cwd(name):
    old=os.getcwd()
    os.chdir(base/name)
    try:yield
    finally:os.chdir(old)

def require(v,why):
    if not v:raise ValueError(why)
def read(file):return Path(file).read_text().splitlines()
def checked(log,manifest):
    lines=read(log)
    prefix=[]
    for row in read(manifest):
        digest,name=row.split()
        require(digest==hashlib.sha256(Path(name).read_bytes()).hexdigest(),name+' checksum')
        prefix.append(name+': OK')
    require(lines[:len(prefix)]==prefix,log+' sources')
    return lines[len(prefix):]
def fields(s):
    f=s.split()
    require(len(f)%2==0 and len(set(f[::2]))==len(f)//2,s[:180])
    return dict(zip(f[::2],f[1::2]))
def allints(f,tags):return tuple(int(f[x]) for x in tags.split())
def energy():
    with cwd('../energy'):
        counts=[]
        for i in range(1,11):
            lines=checked(f'check{i}.log','check.sha256')
            r=json.loads(lines[-1])
            require(r['n']==i and r['mode']=='cert' and r['Re']=='81' and
                    r['lam0']=='-1/2000' and r['a0']==r['at']=='0' and
                    Path(r['boxes']).name==f'n{i}.boxes', 'energy parameters')
            require(all(r[k] is True for k in ('coverage_point','coverage_line','j01_bound','ok'))
                    and r['fails']==r['problems']==[], 'energy verdict')
            counts.append(r['accepted_subboxes'])
        require(counts==[2719,1532,945,576,351,204,132,79,46,25],'energy counts')
        print('Energy determinant across 10 orders,',sum(counts),'accepted subintervals.')
def tiling():
    with cwd('wall-scalar'):
        counts=Counter()
        with gzip.open('check/tiles.txt.gz','rt') as inp:
            for row in inp:counts[int(row.split()[0])]+=1
        lines=checked('check/tiling.log','check/tile.sha256')
        require(len(lines)==38 and lines[-1]=='== done','tiling end')
        for n,line in enumerate(lines[:35],1):
            require(line.startswith(f'n={n} [0.01,10000.0] boxes {counts[n]} cells ') and line.endswith(' HOLES 0'),line)
        require(lines[-3].endswith(' HOLES 1') and lines[-2].startswith('  hole '),'tiling control')
        require(sum(counts.values())==37554 and max(counts)<=35,'tile count')
        print('Compact tiling covers 35 modes and 37554 boxes, removed tile detected.')
def compact():
    with cwd('compact-plane'):
        subprocess.run([sys.executable,'-B','collect.py'],check=True)
def zero():
    with cwd('replay'):
        lines=checked('zero.log','zero.sha256')
        require(lines[0]=='stride 1' and lines[-3:]==['control 1 rejected','control 2 rejected','== done'],'n=0 controls')
        require(len(lines)==9 and lines[5]=='unchanged control passed','n=0 roots')
        expected=[(-1,0),(-1,1),(1,0),(1,1)]
        total=0
        for row,key in zip(lines[1:5],expected):
            f=fields(row)
            leaves,probes,extra=allints(f,'leaves probes extra')
            total+=leaves
            require(leaves>0 and extra>=0 and probes==total+2*extra,row)
            require(allints(f,'sign cap checked')==(*key,total),row)
        require(total==176982,'n=0 count')
        print('Axisymmetric integral across 4 roots,',total,'verified leaves.')
def core():
    with cwd('replay'):
        lines=checked('core.log','core.sha256')
        require(lines[-2:]==['controls refused','== done'],'section controls')
        want={(0,n,j) for n in range(1,7) for j in range(4)}|{(1,1,j) for j in range(1,4)}
        count=extra=0
        for line in lines[:-2]:
            f=fields(line);want.remove(allints(f,'low n face'))
            n,m,calls,splits=allints(f,'leaves checked calls extra')
            require(n==m and n>count and splits>=extra and calls==n+2*splits,line)
            count,extra=m,splits
        require(not want and count==4469,'sections')
        print('Regular planes across 27 faces,',count,'verified leaves.')
def identities():
    with cwd('contour'):
        lines=checked('identities.log','identities.sha256')
        require(lines[:5]==['axis, 12 row identities']*2+[f'{key} 18 row identities' for key in ('ray','wide','small')],'row identities')
        require(len(lines)==9 and lines[-1]=='== done','algebra completion')
        for line,key in zip(lines[5:8],('core/core','joint/ray','joint/wide')):
            require(line.startswith('control rejected '+key+'.hpp '),line)
        print('Generator substitutions matched 78 row identities, three perturbations rejected.')
def derivative():
    with cwd('replay'):
        lines=checked('derivative.log','derivative.sha256')
        require(lines[0]=='controls refused' and lines[-2:]==['== complete 83','== done'],'derivative controls')
        keys={('a',s,0,0) for s in 'HK'}|{('a','B',0,sg) for sg in (1,-1)}
        keys|={('b','C',n,sg) for n in range(1,7) for sg in (-1,0,1)}
        keys|={('d','C',1,sg) for sg in (-1,0,1)}
        keys|={('l',t,1,sg) for t in 'FRZ' for sg in (-1,1)}
        keys|={('m',t,n,sg) for t in 'FRZ' for n in range(7) for sg in (-1,1)}
        keys|={('w',t,0,sg) for t in 'XTRZQ' for sg in (-1,1)}
        total=empty=0
        for s in lines[1:-2]:
            require(s.endswith(' OK'),s)
            f=fields(s[:-3]);keys.remove((f['part'],f['face'],*allints(f,'n sg')))
            m,e,c=allints(f,'pass skip calls')
            require(m>0 and e>=0 and c==2*(m+e)-1,s)
            total+=m;empty+=e
        require(not keys,'missing derivative')
        print('Contour derivative across 83 roots,',total,'positive,',empty,'empty.')
parts={'pos-ray':2,'pos-cap':3,'rayneg':2,'capneg':5,'cap1tight':2,'cap2':2,
       'cap3':1,'caphigh':6,'capmid':7,'raylow':6,'rayhigh':5}
groups=['small-neg',*parts]
def primary(root):
    if '-' in root:
        s,kind=root.split('-')
        file='negative' if s=='neg' else 'raywall' if kind=='ray' else 'cap'
        with cwd('contour/low'):
            out=subprocess.check_output([sys.executable,'-B','trees.py',file],text=True)
            row=next(r for r in out.splitlines() if r.startswith(kind+' '))
            a,b=map(int,row.split()[2:4])
            head=next(line for line in read(file+'.log') if line.startswith('root '+kind+' ') and ' ctrl 0 ' in line)
    else:
        with cwd('contour/joint'):
            row=subprocess.check_output([sys.executable,'-B','trees.py',root],text=True).splitlines()[0]
            a,b=map(int,row.split()[1:3])
            head=next(line for line in read(root+'.log') if line.startswith('root '))
    return head,a,b
def piece(it,key,head,count,i,m):
    require(next(it)==head+f' stride 1 part {i} of {m}',key+' range')
    size=len(range(i,count,m))
    for n in range(2048,size+1,2048):
        require(next(it).startswith('progress '+str(n)+' calls '),key+' progress')
    f=fields(next(it))
    require(allints(f,'leaves checked')==(count,size),key+' leaves')
    empty,extra,calls=allints(f,'empty extra calls')
    require(0<=empty<=size and extra==0 and calls==size-empty,key+' call count')
    require(next(it)=='controls refused' and next(it)=='== done',key+' controls')
    return size,empty,extra,calls
def wall(group):
    with cwd('replay'):
        paired=group=='small-neg'
        if paired:it=iter(checked('small-neg.log','wall.sha256'))
        for key in ['neg-ray','neg-cap'] if paired else [group]:
            head,a,b=primary(key)
            m=parts.get(key,1)
            rows=[]
            for i in range(m):
                if paired:require(next(it)=='== root '+key,key+' root')
                else:it=iter(checked(f'{key}-{i}.log','part.sha256'))
                rows.append(piece(it,key,head,a+b,i,m))
                if not paired:require(list(it)==['== complete'],key+' end')
            count,empty,extra,calls=map(sum,zip(*rows))
            require(count==a+b,key+' total')
            print('Wall',key,'verified',count,'leaves,',empty,'excluded,',extra,'extra splits.')
            yield count,empty,extra,calls
        if paired:require(list(it)==['== complete'],group+' end')
def main(args):
    funcs={'energy':energy,'tiling':tiling,'compact':compact,'zero':zero,'core':core,'identities':identities,'derivative':derivative}
    rows=[]
    for k in args or [*funcs,*groups]:
        if k in funcs:funcs[k]()
        else:rows.extend(wall(k))
    if rows:
        n,e,s,c=map(sum,zip(*rows))
        print('Wall totals across',len(rows),'roots,',n,'leaves,',e,'excluded,',s,'extra splits,',c,'sign tests.')
    if not args:
        require(len(rows)==13 and (n,e,s,c)==(448191,13783,0,434408),'wall totals')
        print('All required computational returns present.')
if __name__=='__main__':main(sys.argv[1:])
