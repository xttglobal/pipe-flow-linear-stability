"""Exact binary64 endpoints from the compact tiling."""
import gzip,struct,sys,math
def endpoint(s):
    x=float(s)
    if not math.isfinite(x):raise ValueError('non-finite endpoint')
    return x
def read():
    with gzip.open('../wall-scalar/check/tiles.txt.gz','rt') as f:
        for i,line in enumerate(f):
            t=line.split()
            yield i,int(t[0]),[endpoint(x) for x in t[1:7]]
def bits(x):
    return struct.unpack('Q',struct.pack('d',x))[0]
def emit(part,count):
    if not 0<=part<count:raise ValueError('partition')
    for i,n,x in read():
        if i%count==part:print(i,n,*map(bits,x))
    if i!=37553:raise ValueError('tile count')
if __name__=='__main__':emit(*map(int,sys.argv[1:]))
