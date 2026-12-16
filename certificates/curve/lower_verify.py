"""Exact finite-state address flow and outward rational interval certificates."""
from fractions import Fraction as Q
from pathlib import Path
from bisect import bisect_right
from functools import lru_cache

ROOT = Path(__file__).resolve().parent
PREC = 138
S = 10**PREC
J = 160


def check(test, message='invalid certificate'):
    if not test:
        raise ValueError(message)


def small_log(n, d, terms=J):
    """Integer endpoints in units of 1/S for log(n/d), 1<=n/d<=2."""
    check(0 < d <= n <= 2*d)
    a, b = n-d, n+d
    lo, hi = S*a//b, (S*a+b-1)//b
    a, b = a*a, b*b
    l = h = 0
    for j in range(terms):
        t = 2*j+1
        l += 2*lo//t
        h += (2*hi+t-1)//t
        lo = lo*a//b
        hi = (hi*a+b-1)//b
    return l, h+(2*hi*b+(2*terms+1)*(b-a)-1)//((2*terms+1)*(b-a))


LOG2 = small_log(2, 1)
COARSE = {i: small_log(i, 64) for i in range(64, 128)}


@lru_cache(None)
def log(x):
    check(x > 0)
    n, d = x.numerator, x.denominator
    k = n.bit_length()-d.bit_length()
    n <<= max(0, -k)
    d <<= max(0, k)
    if n < d:
        n *= 2
        k -= 1
    i = 64*n//d
    dl, dh = COARSE[i]
    l, h = small_log(n*64, d*i, 35)
    l, h = l+dl, h+dh
    a, b = LOG2[::1 if k >= 0 else -1]
    return l+k*a, h+k*b


def stationary(T, B):
    """Solve transpose(T)*p=B*p and sum(p)=1, then verify directly."""
    n = len(T)
    A = [[T[j][i]-B*(j == i) for j in range(n)]+[0] for i in range(n-1)]
    A.append([1]*(n+1))
    # Fraction-free elimination. The explicit check below is independent of
    # the construction of p and suffices to certify stationarity.
    prev = 1
    for i in range(n-1):
        r = next((j for j in range(i, n) if A[j][i]), None)
        check(r is not None, 'singular stationarity system')
        A[i], A[r] = A[r], A[i]
        pivot = A[i][i]
        for j in range(i+1, n):
            h = A[j][i]
            for k in range(i+1, n+1):
                z, rem = divmod(pivot*A[j][k]-h*A[i][k], prev)
                check(not rem, 'non-exact elimination')
                A[j][k] = z
            A[j][i] = 0
        prev = pivot
    p = [Q(0)]*n
    for i in range(n-1, -1, -1):
        check(A[i][i] != 0, 'singular stationarity system')
        p[i] = (Q(A[i][-1])-sum(A[i][k]*p[k] for k in range(i+1, n)))/A[i][i]
    check(sum(p) == 1 and min(p) >= 0)
    for i in range(n):
        check(sum(p[j]*T[j][i] for j in range(n)) == B*p[i], 'flow imbalance')
    return p


def read_table(path):
    words = iter(path.read_text().splitlines())
    D, B, n = map(int, next(words).split())
    check(D > 0 and B > 0 and n > 0)
    X = [Q(0)]
    tabs = []
    for _ in range(n):
        marker, x, m = next(words).split()
        x, m = Q(int(x), D), int(m)
        check(marker == 'state' and X[-1] < x <= Q(1, 2) and m > 0)
        X.append(x)
        tab = {}
        for _ in range(m):
            v, *a = next(words).split()
            v = '' if v == 'M' else v
            check(set(v) <= {'+', '-'} and v not in tab)
            a, b, cp, cm, *e = map(int, a)
            check(0 <= a <= b <= D and cp >= 0 and cm >= 0 and len(e) % 2 == 0)
            flow = dict(zip(e[::2], e[1::2]))
            check(len(flow)*2 == len(e))
            check(all(1 <= j <= n and z > 0 for j, z in flow.items()))
            tab[v] = a, b, cp, cm, flow
        check('' in tab and all(v[:-1] in tab for v in tab))
        tabs.append(tab)
    check(X[-1] == Q(1, 2) and next(words, None) is None)
    return D, B, X, tabs


def verify_data(path):
    D, B, X, tabs = read_table(path)
    T = [[0]*len(tabs) for _ in tabs]
    rows = []
    for i, tab in enumerate(tabs):
        row = []
        mass = {}
        # Aggregate all prefix, sign and strict-suffix masses from the terminal law.
        U = {v: [0, 0] for v in tab}
        C = {v: [0, 0] for v in tab}
        for v, (_, _, cp, cm, _) in tab.items():
            for t, z in enumerate((cp, cm)):
                w = v+'+-'[t]
                check(not z or w not in tab)
                if z:
                    mass[w] = z
        check(sum(mass.values()) == D)
        check(sum(z for w,z in mass.items() if w.endswith('+')) == X[i+1]*D)
        for w, z in mass.items():
            mn, mx = D, 0
            for r in range(len(w)-1, -1, -1):
                v, t = w[:r], int(w[r] == '-')
                a, b = tab[v][:2]
                U[v][t] += z
                if w[-1] == w[r] and (mx <= a if t else mn >= b):
                    C[v][t] += z
                mn, mx = min(mn, a), max(mx, b)
        for v, (a,b,_,_,flow) in tab.items():
            if not flow:
                continue
            check(a < b and min(C[v]) > 0 and min(U[v]) > 0)
            u = Q(sum(U[v]), D)
            h2 = Q(C[v][0]*C[v][1], U[v][0]*U[v][1])
            check(0 < h2 <= 1)
            q = Q(min(U[v]), sum(U[v]))
            k = min(len(X)-2, bisect_right(X, q)-1)
            d = (q-X[k])/(X[k+1]-X[k])
            mu = {k: 1-d, k+1: d}
            check(0 <= d <= 1 and sum(X[j]*m for j, m in mu.items()) == q)
            for j, z in flow.items():
                check(mu.get(j, 0) > 0)
                T[i][j-1] += z
                p = Q(z, B)
                row.append((z, Q(D, b-a), u*mu[j]/p, h2))
        check(sum(T[i]) == B, 'unnormalized address flow')
        rows.append(row)
    pi = stationary(T, B)
    bounds = [[Q(0), Q(0)] for _ in range(3)]
    for c, row in zip(pi, rows):
        total = [[0, 0] for _ in range(3)]
        for z, inv_width, ratio, h2 in row:
            for k in (0, 1):
                total[0][k] += 2*z*log(inv_width)[k]
                total[1][k] += 2*z*log(ratio)[k]
                total[2][k] += z*(2*log(ratio)[k]+log(h2)[k])
        for i in range(3):
            for k in (0, 1):
                bounds[i][k] += c*total[i][k]/(2*B*S)
    for l, h in bounds:
        check(0 < l <= h < l+Q(1, 10**125), 'rate precision')
    return bounds


def floor_text(x, places=14):
    z = x.numerator*10**places//x.denominator
    return '%d.%0*d' % (z//10**places, places, z%10**places)


def shape(bounds):
    (nl, nh), (rl, rh), (ll, lh) = bounds
    return rl/nh, rh/nl, ll/nh, lh/nl


def main():
    if 2*S*9 >= (2*J+1)*8*3**(2*J+1):
        raise ValueError('insufficient series length')
    expected = [
        '1.17298373928280 1.02565462384176 0.75270750941024 0.87439798992344 0.64170327703815',
        '1.08928529914954 1.08902119237290 0.77246984136285 0.99975754122739 0.70915291151543',
        '1.08964708749629 1.09000995943247 0.77303962301606 1.00033301785536 0.70944036090832',
    ]
    cert = []
    for name in ['lower_cal.txt', 'lower_diag_a.txt', 'lower_diag_b.txt']:
        row = verify_data(ROOT/name)
        knot = shape(row)
        for (l, h), want in zip(row+[knot[:2], knot[2:]], expected[len(cert)].split()):
            check(floor_text(l) == floor_text(h) == want, 'transcribed knot')
        cert.append(row)
        print(name, 'N R L (floor, 14 decimals)', *(floor_text(l) for l,h in row))
        print('  a and lower ordinate', floor_text(shape(row)[0]), floor_text(shape(row)[2]))
    (nl,nh),(rl,rh),(ll,lh)=cert[0]
    cal = (nl+ll)/(2*nh+rh)
    al,ah,bl,bh = shape(cert[1])
    cl,ch,dl,dh = shape(cert[2])
    check(ah < 1 < cl and bh < dl)
    # Moving either knot to the right decreases the interpolated value.
    diag = bl+(1-ah)*(dl-bl)/(ch-ah)
    check(cal > Q('0.57114682') and diag > Q('0.70927401'))
    cal_upper = (nh+lh)/(2*nl+rl)
    diag_upper = bh+(1-al)*(dh-bh)/(cl-al)
    for l, h in [(cal, cal_upper), (diag, diag_upper)]:
        check(l <= h < l+Q(1, 10**120), 'exponent precision')
    print('lower: rate enclosure widths < 1e-125')
    print('lower: E and b(1) lower endpoints', floor_text(cal), floor_text(diag))


if __name__ == '__main__':
    main()
