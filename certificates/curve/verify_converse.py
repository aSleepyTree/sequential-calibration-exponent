"""Exact bivariate Bernstein certificates for the derivative-dependent polygons."""
from functools import lru_cache
from math import comb
from fractions import Fraction as Q
import numpy as np

F = (9999404453, 10021482951, 10050489494, 10097176361, 10170994232, 10287407697, 10452723959, 10666008569, 10937194969, 11256931357, 11617656351, 12014839725, 12478357110, 12969383529, 13460409979, 13951436457, 13512367199, 13128350664, 12762638243, 12416199630, 12095032948, 11793469057, 11511742444, 11250510110, 11009761929, 10789817953, 10590582215, 10413284152, 10256545918, 10118720149, 9999400220)
G_HALF = (9999406336, 10151741025, 10306696488, 10466923471, 10637177363, 10822833390, 11026544915, 11251785996, 11511742444, 11793469057, 12095032948, 12416199630, 12762638243, 13130328282, 13528311373, 13951440457)
N = 15
S = 10**10
C = Q(4193,4000)
ALPHA = Q(17,500)
BETA = Q(6,7)

def require(v,msg):
    if not v:
        raise ArithmeticError(msg)


class Poly:
    """Sparse bivariate polynomial in r (first index) and R (second)."""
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
        nr=45
        nt=6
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


@lru_cache(None)
def weights(left,depth):
    """Take a tangent at (t/b)^7, near z at the midpoint of the r-interval."""
    b=1<<20
    m=2*left+1
    n=2<<depth
    lo=0
    hi=b
    rhs=b**7*(n**7-m**7)
    while hi>lo+1:
        x=(lo+hi)//2
        if (x*n)**7<rhs:lo=x
        else:hi=x
    t=hi
    return 7*t**2*b**5, 2*t**7, 5*b**7


def halves(a,axis):
    u=a.T if axis else a
    mat=matrix(u.shape[0]-1,1)
    l=mat@u
    r=mat[::-1,::-1]@u
    if axis:return l.T,r.T
    return l,r


def test_panel(P,QZ,a,cache,path=0,depth=0,left=0,rd=0):
    global panels,deepest
    K,U,V=weights(left,rd)
    Q0,Q1=QZ
    if np.min(K*P-a*(U*Q0+V*Q1))>=0:
        panels+=1
        deepest=max(deepest,depth)
        return
    require(depth<43,('failed tangent',depth,left,rd))
    axis=int(depth%4==3)
    if (path,depth) not in cache:
        cache[path,depth]=tuple(zip(halves(Q0,axis),halves(Q1,axis)))
    for k,(p,qz) in enumerate(zip(halves(P,axis),cache[path,depth])):
        test_panel(p,qz,a,cache,2*path+k,depth+1,left if axis else 2*left+k,rd+1-axis)


def geometry(F):
    sides=[(N,i) for i in range(N+1)]+[(i,N) for i in reversed(range(N))]
    d=[v*N for v in F]
    require(len(d)==len(sides) and 0<d[0]<N*S and 0<d[-1]<N*S,'caps')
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
    require(N==15 and S==10**10 and C==Q(4193,4000) and
            ALPHA==Q(17,500) and BETA==Q(6,7),'parameters')
    power=2*ALPHA
    require(1<C and C**power.denominator<2**power.numerator,'exponent')
    sides,d0,c0=geometry(F)
    _,dm,cm=geometry(G_HALF+G_HALF[-2::-1])
    c1=[(y,x) for x,y in reversed(c0)]
    require(all(a+b<=2*g for a,b,g in zip(d0,reversed(d0),dm)), 'piecewise concavity')
    r=Poly({(1,0):1})
    R=Poly({(0,1):1})
    w=r**7
    z=1-w
    for phase,(start,end) in enumerate(((c0,cm),(cm,c1))):
        # T=(phase+R)/2
        a2=phase+R
        for side,parameter in enumerate((a2,2-a2)):
            cache={}
            K=7-z*parameter
            L=7*K
            H=49*w
            M=r**5*K**2
            if side: H,M=M,H
            unit=C.denominator*S*S*L**2*z**2
            QZ=(unit.bernstein(),(unit*z).bernstein())
            for j,((x0,y0),(x1,y1)) in enumerate(zip(start,end)):
                x=x0+(x1-x0)*R
                y=y0+(y1-y0)*R
                B=L*S-H*y
                for i,(a,b) in enumerate(sides):
                    for f,g in ((d0[i],2*dm[i]-d0[i]),(2*dm[i]-d0[-1-i],d0[-1-i])):
                        require((g-f)%2==0, 'integral slope factor')
                        J=H if g>=f else M
                        A=z*(min(f,g)*L-a*M*x-b*H*y)+(7*abs(g-f)//2)*(J-w*L)
                        P=(C.numerator*B*A).bernstein()
                        try:
                            test_panel(P,QZ,a,cache)
                        except ArithmeticError as error:
                            raise ArithmeticError((phase,side,j,i,f,g)) from error
                        tests+=1
    cap=2*BETA/(2*BETA+1-ALPHA)
    require(ALPHA+BETA==Q(3119,3500) and
            cap==Q(2000,3127) and cap<Q(64,100),'powers')
    require(tests==7936 and panels==18974 and deepest==25,'panel totals')
    print(f'Derivative polygons: {tests} tests, {panels} panels, depth {deepest}')
    print(f'c={C}, alpha={ALPHA}, beta={BETA}, b(1)<={ALPHA+BETA}, E<={cap}')


if __name__=='__main__':
    verify()
