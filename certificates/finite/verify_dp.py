"""Replay finite-horizon bounds without any floating-point optimizer."""
import ctypes as ct
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import json
import math
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent

def check(test):
    if not test:
        raise ValueError("finite-horizon certificate failed")

def upper_oblivious(data,t,z):
    # First reports are selected symmetrically. For either opening bit,
    # use the policy for a leading zero, reflecting if necessary.
    policy = data['policy']
    weights = {}
    for a,opts in policy.items():
        check(str(int(a))==a and 0<=int(a)<=z and str(z-int(a)) in policy and opts)
        weights[a] = {}
        for b,branches in opts.items():
            check(str(int(b))==b and 0<=int(b)<=z and len(branches)==2)
            for trees in branches:
                check(trees)
                for w,c in trees:
                    check(type(w)==int and w>0 and len(c)==(1<<(t-2))-1)
                    check(all(type(i)==int and 0<=i<=z for i in c))
            weights[a][b]=sum(w for w,c in branches[0])
    ma={a:sum(v.values()) for a,v in weights.items()}
    total=2*sum(ma.values())
    result=F(0)
    for y in range(1<<(t-1)):
        bits=list(map(int,f'{y:0{t}b}'))
        val=F(0)
        for a,opts in policy.items():
            qa=F(ma[a]+ma[str(z-int(a))],total)
            for b,branches in opts.items():
                qb=F(weights[a][b],ma[a])
                s=0
                d=0
                for w,c in branches[bits[1]]:
                    reports=[int(a),int(b)]
                    h=1
                    for bit in bits[2:]:
                        reports.append(c[h-1])
                        h=2*h+bit
                    residuals={}
                    for p,bit in zip(reports,bits):
                        residuals[p]=residuals.get(p,0)+z*bit-p
                    s+=w*sum(map(abs,residuals.values()))
                    d+=w
                val+=qa*qb*F(s,z*d)
        result=max(result,val)
    return result

def compile_lib(tmp):
    file=str(Path(tmp)/'dp.so')
    subprocess.run(['g++','-std=c++17','-O3','-fopenmp','-fPIC','-shared',
                    str(ROOT/'probe_dp.cpp'),str(ROOT/'probe_dp_cells.cpp'),'-o',file],
                   env=dict(os.environ,TMPDIR=tmp),check=True)
    lib=ct.CDLL(file)
    i,ptr,long=ct.c_int,ct.c_void_p,ct.c_int64
    for f,ret,args in [(lib.create,ptr,[i,i,i]),(lib.release,None,[ptr]),
                       (lib.pilot,None,[ptr,ptr]),(lib.upper,long,[ptr]),
                       (lib.candidates,i,[ptr,i,i,long,ptr]),
                       (lib.lower,i,[i,i,i,ptr]),(lib.omp_set_num_threads,None,[i])]:
        f.restype=ret
        f.argtypes=args
    lib.omp_set_num_threads(8)
    return lib

def active_tree(lib,g,t,z,law,err=1):
    # Work in units of 10^-9. Every scaled pilot mass is below 10^9+1.
    unit=10**9
    pilot=[x*unit//sum(law) for x in law]
    lib.pilot(g,(ct.c_int64*len(law))(*pilot))

    @lru_cache(None)
    def actions(h,s):
        d=h.bit_length()-1
        # Each fixed continuation costs at most t*z per path.
        slack=2*t*z*(1<<(t-d))*err
        out=(ct.c_int*(24*4))()
        count=lib.candidates(g,h,s,slack,out)
        check(1<=count<=24)
        return tuple(tuple(out[4*i:4*i+4]) for i in range(count))

    def oracle(law):
        check(all(abs(v*unit-sum(law)*p)<=err*sum(law) for v,p in zip(law,pilot)))
        mass={(1<<t)+i:x for i,x in enumerate(law)}
        for d in reversed(range(1,t)):
            for h in range(1<<d,3<<(d-1)):
                mass[h]=mass[2*h]+mass[2*h+1]

        @lru_cache(None)
        def dp(h,s):
            if h>=1<<t:
                return 0,(0,)
            a=2*h
            b=2 if h==1 else a+1
            best=None
            for u,i,v,j in actions(h,s):
                x,l=dp(a,i)
                y,r=dp(b,j)
                score=x+y+u*mass[a]+v*mass[b]
                if best is None or score<best:
                    best=score
                    if h==1:
                        vec=tuple(k+m+u+v for k,m in zip(l,r))
                    else:
                        vec=tuple(k+u for k in l)+tuple(m+v for m in r)
            return best,vec
        val,vec=dp(1,0)
        check(sum(x*y for x,y in zip(law,vec))==val)
        dp.cache_clear()
        return F(val,z*2*sum(law)),vec
    return oracle

def finite(lib,t):
    data=json.loads((ROOT/f'probe_dp_{t}.json').read_text())
    z=math.lcm(*range(1,t+1))
    check(data['T']==t and data['scale']==z)
    ou=upper_oblivious(data,t,z)
    law=data['law']
    check(len(law)==1<<(t-1) and all(type(n)==int and n>=0 for n in law))
    check(0<sum(law))
    p=lib.create(t,t,1)
    try:
        ol=active_tree(lib,p,t,z,law)(law)[0]
    finally:
        lib.release(p)
    g=lib.create(t,min(t,4),0)
    try:
        au=F(lib.upper(g),10**9*z)
    finally:
        lib.release(g)
    k=20
    al=F(lib.lower(t,k,k,(ct.c_int*(k+1))(*range(k+1))),32768*k)
    return ol,ou,al,au

EXACT={
    3:F(17,18),
    4:F(3665,3144),
    5:F(18807172994,13985825923),
    6:F(231371587947568223,153518105408887026),
    7:F(62325344088585936279956156303834328099331,37377359114203002417511304116188175479058),
    8:F(371665466132667813430371414730077144484440591153393285396661927843599186160644074227,204949617685330841867026453256252726462949606474710325869770556982783321032839073920),
}

# Floors of all four rational bounds times 10^7.
EXPECTED={
    3:(9444444,9444444,9699386,10357142),
    4:(11657124,11657124,11902679,12770143),
    5:(13447309,13447309,13701721,14762713),
    6:(15071289,15071289,15291610,16594816),
    7:(16674624,16674624,16803848,18325856),
    8:(18134479,18134479,18270874,20027238),
}

def main():
    with tempfile.TemporaryDirectory() as tmp:
        lib=compile_lib(tmp)
        for t in range(3,9):
            ol,ou,al,au=finite(lib,t)
            check(0<ol==ou==EXACT[t]<al<=au<=t)
            floors=tuple(x*10**7//1 for x in (ol,ou,al,au))
            check(floors==EXPECTED[t])
            a,b,c,d=floors
            print(f'T={t}  Vo={ol}  10^7 Va in [{c}, {d+1}]', flush=True)

if __name__=='__main__':
    main()
