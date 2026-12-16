"""Rational checks on the curve knots, chord values and reduction constants."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import lower_verify as lower

ROOT = Path(__file__).resolve().parent
KNOTS = [
 (11040995949, 10076295689),
 (54794916453, 47868235852),
 (209405787264, 174641372765),
 (273448731362, 225017551045),
 (368727663073, 296994342541),
 (449238949170, 356608039982),
 (552403338718, 429626281247),
 (576628730367, 446689800778),
 (612209086721, 471093859505),
 (698702701071, 529088149401),
 (1247053373485, 796694583272)]
# Rounded outwards using the floor checks at 14 places in lower_verify.main().
MAIN = [(874397989924,641703277038), (999757541228,709152911515),
        (1000333017856,709440360908)]
A, B = Q(17,500), Q(6,7)
LINES = [(A,B),(Q(99,5000),Q(7,8))]+[
    (Q(x),Q(2*k-1,2*k)) for k,x in zip([5,6,7,8,10,12,16],
        ['.0099','.0035','.00136','.00056','.000105','.000021','.00000096'])]
ALL = [(Q(x,10**12), Q(y,10**12)) for x,y in
         sorted(KNOTS+MAIN+[(0,0),(2*10**12,10**12)])]
SAMPLES = '0 .01 .05 .1 .25 .5 .75 .9 1 1.1 1.127 1.25 1.5 1.75 2'.split()

def bounds(t):
    if t>=2:
        return Q(1),Q(1)
    lo=max(b+(t-a)*(d-b)/(c-a)
           for (a,b),(c,d) in combinations(ALL,2) if a<=t<=c)
    hi=min([t,Q(1)]+[a+t*b for a,b in LINES])
    return lo,hi

def round_out(x,upper):
    s=10**6
    y= -((-x*s)//1) if upper else (x*s)//1
    return '%d.%06d' % (y//s,y%s)

def check(ok,item):
    if not ok:
        raise ValueError(item)

def reductions():
    d=A+B
    t0=Q('.3545')
    t1=d/2
    tc=B/(2*(1-A))
    cap=2*B/(1+2*B-A)
    check(0<A<B<1 and d==Q(3119,3500) and 2*B>1+A,'product')
    check((1-A)/B==Q(1127,1000),'crossing')
    check(cap==Q(2000,3127)==4*tc/(4*tc+1)<Q('.639591')<Q(8000,12297),'cap')
    check(2/(4-d)==Q(7000,10881) and (2-d)/(4-d)==Q(3881,10881),'transfer')
    check(Q(1,4)<t0<tc<t1<Q(1,2) and tc==Q(500,1127),'sigma')
    big=(1-2*tc)**2/((2-tc)*(4*tc+1))
    small=(1-t1)*((A+1-B)*t0-A)/((2-t0)*(2*B-A-t0))
    check(small>Q('.007')>big==Q(16129,5484758)>Q('.00294069'),'gap')
    print('Exact E ceiling',cap,'transfer',2/(4-d),(2-d)/(4-d),'gap',big)
    for (a,b),(c,d) in zip(ALL,ALL[1:]):
        check(0<=b<d<=1 and 0<d-b<=c-a and bounds(c)[0]<=bounds(c)[1], 'knot')
    check(bounds(Q(1))[0]>Q('.70927401'),'diagonal')
    check(max((1+b)/(2+a) for a,b in ALL)>Q('.57114682'),'calibration')
    check(bounds(Q('1.127'))[1]==1,'active cap')
    print('a, lower chord, upper line')
    for v in SAMPLES:
        lo,hi=bounds(Q(v))
        print(v,round_out(lo,False),round_out(hi,True))

def verify():
    for i, (x,y) in enumerate(KNOTS,1):
        path=ROOT/'curve'/('p%02d.txt'%i)
        a,c,b,d=lower.shape(lower.verify_data(path))
        check((x-1)<a*10**12<=c*10**12<=x and y<=b*10**12<=d*10**12<y+1,path)
        print(path.name,'lower knot in 1e-12 units',x,y)
    reductions()

if __name__=='__main__':
    verify()
