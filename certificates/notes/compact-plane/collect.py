"""Verify one-to-one coverage, output completeness and cross-log identity."""
from pathlib import Path
from hashlib import sha256
import sys
from feed import trees,parse
from input import read

def require(test,why):
    if not test:raise ValueError(why)

def integrity(file):
    names=[]
    for line in Path(file).read_text().splitlines():
        check,path=line.split()
        require(sha256(Path(path).read_bytes()).hexdigest()==check,'source '+path)
        names.append(path+': OK')
    return names

def part(i,directory,full=True):
    name=directory/f'direct{i}.log'
    lines=Path(name).read_text().splitlines()
    prefix=integrity('direct.sha256')
    require(lines[:len(prefix)]==prefix,'source checks')
    table=trees(name,i,16)
    leaves={k:(len(v)+1)//2 for k,v in table.items()}
    try:parse(table[i][:-1])
    except ValueError:pass
    else:raise ValueError('incomplete tree accepted')
    print('partition',i,'direct',len(leaves),'leaves',sum(leaves.values()),end='')
    if full:
        text=(directory/f'guard{i}.log').read_text().splitlines()
        prefix=integrity('guard.sha256')
        require(text[:len(prefix)]==prefix,'verifier source checks')
        require(text[len(prefix)]==f'partition {i} 16','wrong verifier partition')
        digest,source=text[len(prefix)+1].split(maxsplit=1)
        require(Path(source).name==name.name and sha256(name.read_bytes()).hexdigest()==digest,'input hash')
        begin=len(prefix)+2
        require(text[begin]=='absolute floor passed','tiny modulus control')
        begin+=1
        require(text[begin]=='controls refused' and text[-1]=='== done','verifier incomplete')
        ids={};nodes=0
        for s in text[begin+1:-2]:
            if s.startswith('progress '):continue
            key,k,t=s.split()
            k,t=int(k),int(t)
            require(key=='pass' and k in leaves and k not in ids and t>=leaves[k] and (t-leaves[k])%2==0,'tile proof')
            ids[k]=t;nodes+=t
        require(ids.keys()==leaves.keys(),'missing tile')
        f=text[-2].split();r=dict(zip(f[::2],f[1::2]))
        require([int(r[k]) for k in ('tiles','leaves','calls','FAIL')]==[len(ids),sum(leaves.values()),nodes,0],'totals')
        require(2*int(r['extra'])+int(r['leaves'])==nodes,'extra splits')
        print(' independently verified',len(ids),'extra splits',r['extra'],end='')
    print()
    return set(leaves)

def main(args):
    full='--direct' not in args
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--directory',type=Path,default=Path('.'))
    parser.add_argument('--direct',action='store_true')
    parser.add_argument('parts',type=int,nargs='*')
    options=parser.parse_args(args)
    parts=options.parts
    ids=set()
    for i in parts or range(16):
        batch=part(i,options.directory,full)
        require(not ids.intersection(batch),'duplicate')
        ids.update(batch)
    if not parts:
        require(ids=={i for i,_,_ in read()},'coverage')
        print('All 37554 compact boxes accounted for.' if full else 'Primary cover only.')
if __name__=='__main__':main(sys.argv[1:])
