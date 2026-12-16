"""Exact bivariate Bernstein certificates for the derivative-dependent polygons."""
from functools import lru_cache
from math import comb
from fractions import Fraction as Q
import numpy as np

F = (9998314676, 10047433749, 10120728611, 10286217453, 10589723975, 11341416148, 12178752390, 13016088653, 13960540733, 13334122811, 12762633597, 12236640704, 11761171256, 11285701829, 10847165242, 10421797398, 9998314676)
S = 10**10
N = 8
C = Q("5139/5000")
ALPHA = Q("99/5000")
BETA = Q(7,8)


def require(v,msg):
    if not v:
        raise ArithmeticError(msg)


class Poly:
    """Sparse bivariate polynomial in r (first index) and T (second)."""
    def __init__(self,a):
        self.a=a if isinstance(a,dict) else {(0,0):int(a)}

    def __add__(self,other):
        d=self.a.copy()
        rhs=other if isinstance(other,Poly) else Poly(other)
        for k,v in rhs.a.items(): d[k]=d.get(k,0)+v
        return Poly({k:v for k,v in d.items() if v})

    __radd__=__add__

    def __mul__(self,other):
        if not isinstance(other,Poly):
            return Poly({k:v*other for k,v in self.a.items() if v*other})
        d={}
        for (i,j),x in self.a.items():
            for (u,v),y in other.a.items():
                k=(i+u,j+v)
                d[k]=d.get(k,0)+x*y
        return Poly({k:v for k,v in d.items() if v})

    __rmul__=__mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self,other):
        return self+(-other)

    def __rsub__(self,other):
        return (-self)+other

    def __pow__(self,k):
        if not k: return Poly(1)
        if k==1: return self
        if k%2: return self*(self**(k-1))
        s=self**(k//2)
        return s*s

    def bernstein(self):
        nr=max(i for i,j in self.a)
        nt=max(j for i,j in self.a)
        a=np.zeros((nr+1,nt+1),dtype=object)
        for ij,x in self.a.items(): a[ij]=x
        return matrix(nr,0)@a@matrix(nt,0).T


@lru_cache(None)
def matrix(d,task):
    a=np.zeros((d+1,d+1),dtype=object)
    for j in range(d+1):
        for i in range(j+1):
            a[j,i]=comb(d-i,j-i) << (d-j if task else 0)
    return a


def check_bernstein(a,depth=0,axis=0):
    global panels,deepest
    if np.min(a)>=0:
        panels+=1
        deepest=max(deepest,depth)
        return
    require(depth<34 and min(a[0,0],a[0,-1],a[-1,0],a[-1,-1])>=0,
            ('failed Bernstein',depth,a.shape,min(a[0,0],a[0,-1],a[-1,0],a[-1,-1])))
    if axis: a=a.T
    mat=matrix(a.shape[0]-1,1)
    for b in (mat@a, mat[::-1,::-1]@a):
        check_bernstein(b.T if axis else b,depth+1,int(depth%4==2))


def geometry():
    sides=[(N,i) for i in range(N+1)]+[(i,N) for i in reversed(range(N))]
    d=[v*N for v in F]
    require(len(d)==len(sides) and d[0]==d[-1] and 0<d[0]<N*S,'cap')
    corners=[(F[0],0)]
    for (a,b),(h,k),f,g in zip(sides,sides[1:],d,d[1:]):
        det=a*k-b*h
        require(det>0 and (f*k-g*b)%det==0 and (a*g-h*f)%det==0,'integer vertex')
        corners.append(((f*k-g*b)//det,(a*g-h*f)//det))
    corners.append((0,F[-1]))
    for x,y in corners:
        require(0<=x<S and 0<=y<S and all(a*x+b*y<=f for (a,b),f in zip(sides,d)), 'geometry')
    require(min(d)*C.numerator>=S*C.denominator*N,'initial')
    return sides,d,corners


def verify():
    global panels,deepest
    panels=deepest=tests=0
    power=2*ALPHA
    require(1<C and C**power.denominator<2**power.numerator,'exponent')
    sides,d,corners=geometry()
    r=Poly({(1,0):1})
    T=Poly({(0,1):1})
    w=r**4
    z=1-w
    for side,parameter in enumerate((T,1-T)):
        K=4-z*parameter
        L=4*K
        H=16*w
        M=r**3*K**2
        if side: H,M=M,H
        unit=(C.denominator*S*S*L**2)**4*z**11
        for j,((x0,y0),(y1,x1)) in enumerate(zip(corners,reversed(corners))):
            x=x0+(x1-x0)*T
            y=y0+(y1-y0)*T
            B=L*S-H*y
            for i,(a,b) in enumerate(sides):
                delta=d[-1-i]-d[i]
                D=min(d[i],d[-1-i])
                J=H if delta>=0 else M
                A=z*(D*L-a*M*x-b*H*y)+4*abs(delta)*(J-w*L)
                try:
                    check_bernstein(A.bernstein())
                    if a:
                        P=(C.numerator*B*A)**4-a**4*unit
                        check_bernstein(P.bernstein())
                except ArithmeticError as error:
                    raise ArithmeticError((side,j,i)) from error
                tests+=1
    cap=2*BETA/(2*BETA+1-ALPHA)
    require(ALPHA+BETA==Q("2237/2500") and cap==Q("8750/13651"),'powers')
    print(f'Derivative polygons: {tests} tests, {panels} panels, depth {deepest}')
    print(f'c={C}, alpha={ALPHA}, beta={BETA}, b(1)<={ALPHA+BETA}, E<={cap}')


if __name__=='__main__':
    verify()
