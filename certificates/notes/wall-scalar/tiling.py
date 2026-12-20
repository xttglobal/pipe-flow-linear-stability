#!/usr/bin/env python3
"""Check the closed cover and endpoint exclusions of Computation 6.1 using 30-decimal interval arithmetic."""
import sys,math,gzip
from mpmath import iv,besseljzero
from mpmath import mp
def finite(x):
    if not all(mp.isfinite(mp.make_mpf(e)) for e in x._mpi_):
        raise ArithmeticError("non-finite interval endpoint")
    return x

def scalar(x):
    v=float(x)
    if not math.isfinite(v):raise ArithmeticError("non-finite scalar")
    return v
iv.dps=30
def J(n):
    # Certify the lower bound independently. sqrt(x) J_n(x) has consecutive
    # zeros more than pi apart, including its initial zero, for n >= 1.
    # At nodes <= 3 apart check the alternating series, ending at a negative
    # term after the terms have begun decreasing. besseljzero only proposes z.
    from fractions import Fraction
    z = Fraction(float(besseljzero(n,1))*(1-1e-12))
    count = math.ceil(z/3)
    for i in range(1,count+1):
        x2=(z*i/count)**2/4
        term=total=Fraction(1)
        for k in range(1,401):
            term *= -x2/(k*(n+k))
            total += term
            if k%2 and k*(n+k)>x2 and total>0:
                break
        else:
            raise ValueError("uncertified Bessel lower bound")
    return iv.mpf(z.numerator)/z.denominator
def excl(n,k1,L0,L1,j):
    """no zero on the line for every (kappa,L) with kappa<=k1, L0<=L<=L1"""
    k1,L0,L1=iv.mpf(k1),iv.mpf(L0),iv.mpf(L1); l0=iv.sqrt(L0)
    if finite(k1).b<finite(81*l0).a: return True
    if k1.b<finite(l0*(L0+max(finite(iv.mpf('5.78')).a,(n-1)**2))).a: return True
    mu=n*n*j*j/(n*n+L1); A=1-k1/(n*mu)
    if finite(A).a>0 and finite(iv.mpf(4)/n*(L1/n+k1/iv.sqrt(mu))).b<finite(A*(j*j+L0)).a: return True
    return False
def fills(n,k0,k1,L0,L1,j,full):
    """Test the two endpoints of a connected interval directly."""
    k0,k1,L0,L1=map(iv.mpf,(k0,k1,L0,L1))
    def outside(d,b):
        if finite(d).a<=finite(b).b: return False
        w=iv.sqrt(k1/n+k0*(d-b))
        u=n*k0*(d-b)/w
        A=4*k1+4*L1*w/n
        return finite((j*j+L0)*u).a>finite(A).b or finite(k0*d*u).a>finite(A+iv.sqrt(L1*A*u)/n).b
    left,right=full[0]
    for lo,hi in full[1:]:
        if lo>right:
            if right>=0: break
            left=lo
        right=max(right,hi)
    return (outside(-iv.mpf(left),iv.mpf(2)/(n*n)) and
            outside(iv.mpf(right)-1,iv.mpf(int(n==1))/16))
def main(a):
    drop=-1
    if a[0]=='--drop': drop=int(a[1]); a=a[2:]
    n=int(a[0]); K0,K1=scalar(a[1]),scalar(a[2]); B=[]
    for f in a[3:]:
        for s in (gzip.open(f,"rt") if f.endswith(".gz") else open(f)):
            if s[:1].isdigit():
                t=s.split()
                if int(t[0])==n:
                    v=tuple(map(scalar,t[1:7])); B.append(v)
    if drop>=0: B.pop(drop%len(B))
    j=J(n); holes=[]; cnt=[0,0,0]
    def rec(a,b,L0,L1,C,dep):
        if holes: return  # first hole suffices
        # C: boxes meeting the open cell
        if excl(n,b,L0,L1,j): cnt[0]+=1; return
        full=sorted((x[4],x[5]) for x in C if x[0]<=a and x[1]>=b and x[2]<=L0 and x[3]>=L1)
        if full and fills(n,a,b,L0,L1,j,full):
            cnt[1]+=1
            return
        # split at an edge of a box inside the cell, the most central one
        E=[(abs(math.log(e/a)/math.log(b/a)-.5),0,e) for x in C for e in x[:2] if a<e<b]+[(abs((e-L0)/(L1-L0)-.5),1,e) for x in C for e in x[2:4] if L0<e<L1]
        if not E:
            if dep<40 and not C and (scalar(b/a)>1.0005 or scalar(L1-L0)>scalar(1e-3*(1+L1))):   # region near the excluded set: bisect
                E=[(0,0,math.sqrt(a*b))] if scalar(b/a-1)>scalar((L1-L0)/(1+L1)) else [(0,1,(L0+L1)/2)]
            else: holes.append((a,b,L0,L1,full[:2],full[-1:])); cnt[2]+=1; return
        for score,_,edge in E: scalar(score); scalar(edge)
        _,w,e=min(E)
        for p in (((a,e,L0,L1),(e,b,L0,L1)) if w==0 else ((a,b,L0,e),(a,b,e,L1))):
            rec(*p,[x for x in C if x[0]<p[1] and x[1]>p[0] and x[2]<p[3] and x[3]>p[2]],dep+1)
    Lm=max(x[3] for x in B) if B else 0.
    Lt=(K1/81)**2*1.0001+1                                # beyond: kappa<81 l
    sys.setrecursionlimit(10000)
    rec(K0,K1,0.,max(Lm,scalar(Lt)),B,0)
    print(f"n={n} [{K0},{K1}] boxes {len(B)} cells excluded {cnt[0]} covered {cnt[1]} HOLES {cnt[2]}",flush=True)
    for h in holes[:5]: print("  hole",h)
    if holes: sys.exit(2)
main(sys.argv[1:])
