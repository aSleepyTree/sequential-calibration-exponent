"""Interval tangent test of sparse polygons, using integers on every subinterval."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json
from mpmath import iv
R=10**12
U=10**125
ROOT=Path(__file__).resolve().parent

def require(ok,context):
    if not ok:raise ArithmeticError(context)

@lru_cache(None)
def ceil_power(n,d,k):
    # U*(n/d)^((k-1)/k), rounded up with certified error <1.
    goal=U**k*n**(k-1)
    scale=d**(k-1)
    if n==d:return U
    q=iv.mpf(n)/d
    z=U*q**(iv.mpf(k-1)/k)
    guess=int(z.a)+1
    while (guess-1)**k*scale>=goal:guess-=1
    while guess**k*scale<goal:guess+=1
    require((guess-1)**k*scale<goal<=guess**k*scale,'root')
    return guess

def linear_upper(i,d,k):
    # Tangent at the midpoint, except at a panel ending at 1.
    j=2*i+1 if i+1<d else 2*d
    f=ceil_power(j,2*d,k)
    return tuple((f*(j+2*(k-1)*r)+k*j-1)//(k*j) for r in (i,i+1))

@lru_cache(None)
def bounds(i,d,k,side):
    u=(U*i//d,U*(i+1)//d)
    require(U%d==0,'grid')
    v=linear_upper(i,d,k)
    z=(U-u[0],U-u[1])
    t=linear_upper(d-i-1,d,k)[::-1]
    return (v,u,z,t) if side==0 else (u,v,z,t)

def test(k,pars,side,i=0,d=1):
    x,y,a,b,f,cn,cd=pars
    j,h,z,t=bounds(i,d,k,side)
    B0,B1=(R*U-y*v for v in h)
    A0,A1=(f*U-a*x*u-b*y*v for u,v in zip(j,h))
    mult=a*cd*R*R
    if (min(B0,B1,A0,A1)>=0
            and cn*B0*A0>=mult*z[0]*t[0]
            and cn*B1*A1>=mult*z[1]*t[1]
            and cn*(B0*A1+B1*A0)>=mult*(z[0]*t[1]+z[1]*t[0])):
        return 1
    require(d<2**65,(k,pars,side,i,d))
    return test(k,pars,side,2*i,2*d)+test(k,pars,side,2*i+1,2*d)

def verify():
    iv.dps=145
    rows=json.loads((ROOT/'polygons.json').read_text())
    require([k for k,*_ in rows]==[5,6,7,8,10,12,16],'parameters')
    require([a for k,a,c,v in rows]==['.0099','.0035','.00136','.00056','.000105','.000021','.00000096'],'intercepts')
    for k,alpha,c,v in rows:
        require(all(type(x)==int for x in v),'vertices')
        c=Q(c);alpha=Q(alpha)
        require(len(v)==9 and 0<v[0]<R and min(v)*c>R,'start')
        require(1<c and iv.log(iv.mpf(c.numerator)/c.denominator)<2*iv.log(2)*alpha.numerator/alpha.denominator,'scale')
        planes=[(8,i,8*d) for i,d in enumerate(v)]+[(i,8,8*d) for i,d in enumerate(v[:8])]
        vertices=[(v[0],0)]
        for i in range(8):
            y=8*(v[i+1]-v[i])
            vertices.append((v[i]-i*y//8,y))
        vertices=vertices+[(y,x) for x,y in vertices]
        count=0
        for x,y in vertices:
            require(0<=x<R and 0<=y<R and all(a*x+b*y<=f for a,b,f in planes),'infeasible vertex')
            for a,b,f in planes:
                for side in (0,1):
                    count+=test(k,(x,y,a,b,f,c.numerator,c.denominator),side)
        print('sparse polygon',k,'alpha',alpha,'beta',Q(2*k-1,2*k),'vertices',len(vertices),'panels',count,flush=True)
if __name__=='__main__':verify()
