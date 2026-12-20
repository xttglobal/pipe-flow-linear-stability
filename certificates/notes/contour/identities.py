"""Compare the generator rows in §12.1 with the coefficient formulas in
outer/axis.hpp, core/core.hpp, joint/ray.hpp, joint/wide.hpp and low/make.py. Chart substitutions and form derivatives are given in §§12.2–12.3.
No spectral computation, box choice, or floating point approximation.
"""
import ast
from pathlib import Path
import re
import os
import sys
from sympy import symbols,Rational,expand,conjugate

# Only the arithmetic subset in the named expressions is read.
def expr(env,src):
    def rec(a):
        if isinstance(a,ast.Name):return env[a.id]
        if isinstance(a,ast.Constant):return Rational(str(a.value))
        if isinstance(a,ast.UnaryOp) and isinstance(a.op,ast.USub):return -rec(a.operand)
        if isinstance(a,ast.BinOp):
            x,y=rec(a.left),rec(a.right)
            if isinstance(a.op,ast.Add):return x+y
            if isinstance(a.op,ast.Sub):return x-y
            if isinstance(a.op,ast.Mult):return x*y
            if isinstance(a.op,ast.Div):return x/y
        if isinstance(a,ast.Call) and len(a.args)==1:
            val=rec(a.args[0])
            if a.func.id=='conjT':return conjugate(val)
            if a.func.id=='inv':return 1/val
            if a.func.id=='T':return val
        raise ValueError(ast.dump(a))
    return rec(ast.parse(src.strip().replace('i.sp','rootp'),mode='eval').body)
def decl(env,src,begin,end):
    assert src.count(begin)==1 and src.count(end)==1,(begin,end)
    section=src.split(begin)[1].split(end)[0]
    for line in section.strip().split(';'):
        if not line.strip():continue
        for q in line.strip().removeprefix('T ').split(','):
            name,formula=q.split('=')
            env[name.strip()]=expr(env,formula)
def matrix(env,src,name):
    found=re.findall(re.escape(name)+r'=(.*?);',src)
    if len(found)!=1:raise ValueError(name)
    return expr(env,found[0])

# g scales fast data, 1/u scales T/h. Raw equations use dots = theta.
Y,B,Yp,Bp,z,U=symbols('Y B Yp Bp z U')
al,be,rho,j,drho,mu,H=symbols('alpha beta rho logM drho mu H')
def raw(x,h,u,g,Mroot,R,S,dR,dS,fast):
    # Construct the six physical variables and differentiate there,
    # keeping the changes in the coordinate scales separate.
    A=g*Y if fast else 0
    W1=g*B if fast else 0
    Ap=g*Mroot*Yp if fast else 0
    W1p=g*Mroot*Bp if fast else 0
    Z=0 if fast else z*h
    T=0 if fast else U*h/u
    M=Mroot**2
    C=x/M
    W=Z+C*(W1+rho*A)
    V=T+C*(W1p+rho*Ap)
    n=H/u**2
    # Residual after R and S cancel the two undifferentiated lift terms.
    # Retain alpha, beta, rho, j, drho as symbols.
    dA=Ap-dR*W
    dB=W1p-dS*W
    dV=n*W+al*V+x*(W1+S*W)
    dAp=M*A-al*(Ap+R*V)+be*(W1+S*W)-dR*V-R*dV
    dBp=M*(W1-rho*A)-be*(W1+S*W)+2*al*(Ap+R*V)+al*(W1p+S*V)-dS*V-S*dV
    dZ=V-C*((2-j)*(W1+rho*A)+dB+rho*dA+drho*A)
    dT=dV-C*((2-j)*(W1p+rho*Ap)+dBp+rho*dAp+drho*Ap)
    first=(dAp-j*Ap/2)/Mroot
    second=(dBp-j*W1p/2)/Mroot
    deriv=[(dA+first)/g,(dB+second)/g,(dA-first)/g,(dB-second)/g,dZ/h,u*dT/h]
    state=[Y+Yp,B+Bp,Y-Yp,B-Bp,0,0] if fast else [0,0,0,0,z,U]
    return state,deriv
def same(name,x,y):
    r=expand(x-y)
    if r!=0:raise ValueError(name,str(r)[:300])
def axis(src):
    t,u,p,r,X,J=symbols('t u p r X J')
    e=r*r
    rb,sb,rp,sp,du=symbols('Rb Sb rp sp du')
    h=t*u*e/p
    for fast in [True,False]:
        state,d=raw(t*X,h,u,J/u,mu/(u*e),p*rb/t,p*sb/t,p*rp/t,p*sp/t,fast)
        v=dict(one=1,al=al,be=be,m=rho,lm=j,mp=drho,Rb=rb,Sb=sb,R=p*rb,S=p*sb,
               rp=rp,sp=sp,u=u,X=X,J=J,mu=mu,im=1/mu,H=H,a=X/mu**2,ae=X/mu,
               p=p,e=e,e2=e*e,m0=rho*mu**2,du=du)
        decl(v,src,'+Rb*mp;','  T du=')
        v.update(Y=Y if fast else 0,Yp=Yp if fast else 0,w=B if fast else 0,wp=Bp if fast else 0,
                 Z=state[4],U=state[5],f=e if fast else r,g=r if fast else 1)
        decl(v,src,'U=b==5?one:zero;','    T f=b<4?e:re')
        decl(v,src,'g=b<4?re:one;','    A[0][b]=')
        for i in range(6):
            v0=matrix(v,src,f'A[{i}][b]')
            f=(r if fast else 1)*(r if i<4 else 1)
            expected=f*(u*d[i]/2+(du*state[i] if i!=4 else 0))
            same(('axis',fast,i),v0,expected)
    print('axis, 12 row identities')
def ray(src,wide=False,small=False):
    x,ry,rv,rk,ra,j1,phi,dj=symbols('x ry rv rk ra j1 phi dj')
    Zs,O,Us,cut=symbols('Zs O Us cut')
    rr,ss,rp,sp=symbols('R S rp sp')
    y,v,k=ry**2,rv**2,rk**2
    u=1/k
    h=y*v*ra
    g=k*j1*ra
    diag=Zs+cut*u**2/y
    hf=ry*rv
    zz,zu=symbols('zz zu')
    hz=ry/zz if wide else y
    hu=ry/zu
    for col in ('fast','z','u'):
        fast=col=='fast'
        state,d=raw(x,h,u,g,mu/(y*v),rr/y,ss/y,rp/y**2,sp/y**2,fast)
        q=dict(one=1,y=y,u=u,k=k,m=rho,al=al,be=be,lm=y*j,mp=y*drho,x=x,
               R=rr,B=ss,rp=rp,sp=sp,mu=mu,im=1/mu,m0=rho*mu**2,H=H,
               a=x/mu**2,ae=x/mu,p=k*y*v,v=v,j=j1,ij=1/j1,phi=phi,dj=dj,
               Z=Zs,F=y*diag,O=O,U=Us,cut=cut,kz=y,iz=1,lz=u,ryv=hf,ku=hu,lu=hu*rv/ry,
               az=rk*ry/zz,au=rk*ry/zu,cz=rv/zz,cu=rv/zu,bz=1/(rk**2*ry*zz),
               su=1/rk,rootp=rk*ry*rv)
        decl(q,src,'+R*mp;','  T f=')
        q.update(Y=Y if fast else 0,q=B if fast else 0,Yp=Yp if fast else 0,qp=Bp if fast else 0)
        decl(q,src,'qp=b==1?T(.5):b==3?T(-.5):zero;','    T scale=b<4?')
        hc={'fast':hf,'z':hz,'u':hu}[col]
        q.update(scale=hf*hc/y,W=q['Wf']+int(col=='z'),V=q['Uf']+int(col=='u'))
        decl(q,src,'V=Uf+(b==5?one:zero);','    A[0][b]=')
        sub={z:int(col=='z'),U:int(col=='u')}
        d=[e.subs(sub) if hasattr(e,'subs') else e for e in d]
        for i in range(4):
            expected=phi*hf*hc*d[i]+dj*state[i]
            same((wide,small,col,i),matrix(q,src,f'A[{i}][b]'),expected)
        if fast:decl(q,src,'if(b<4){','      N[4][b]=')
        label={'fast':'b','z':'4','u':'5'}[col]
        for i,(f,t,a) in enumerate([(diag,O,hz),(conjugate(O),Us,hu)],4):
            expected=phi*hc*a*(f*d[4]+t*d[5])
            same((wide,small,col,i),matrix(q,src,f'N[{i}][{label}]'),expected)
    print('wide' if wide else 'small' if small else 'ray', '18 row identities')
def low_ray():
    old=os.getcwd()
    try:
        os.chdir('low');sys.path.insert(0,'.')
        import make
        return make.ray().split('#include <cstdio>')[0]
    finally:
        os.chdir(old);sys.path.pop(0)
def main():
    axis(Path('outer/axis.hpp').read_text())
    axis(Path('core/core.hpp').read_text())
    ray(Path('joint/ray.hpp').read_text())
    ray(Path('joint/wide.hpp').read_text(),wide=True)
    ray(low_ray(),small=True)
    for fun,name,before,after in [
        (axis,'core/core.hpp','(u2*c1-Rb*H)','(u2*c1+Rb*H)'),
        (ray,'joint/ray.hpp','-k*v*j*a*(w0*q+w1*Y)','-k*y*v*j*a*(w0*q+w1*Y)'),
        (lambda a:ray(a,wide=True),'joint/wide.hpp','cut*su*bz','cut*su*az')]:
        s=Path(name).read_text()
        if s.count(before)!=1:raise ValueError(before)
        try:fun(s.replace(before,after))
        except ValueError as e:
            if not isinstance(e.args[0],tuple):raise
            print('control rejected',name,e.args[0])
        else:raise ValueError('bad expression accepted')
if __name__=='__main__':main()
