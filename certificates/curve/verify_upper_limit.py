"""Interval check of four finite obstructions in Appendix C.7."""

from fractions import Fraction as Q
from mpmath import iv

CAP = Q(6432394, 10**7)
DIAGONAL = Q(9037355, 10**7)
# fmt: off
CAP_RUN=(12846,19752,23146,25031,26185,26958,27400,27709,27921,28053,28141,
         28203,28246,28272,28291,28302,28312,28317,28321,28323,28325,
         28326,28327,28327,28330,28311,28432,27687,32377,8283)
DIAG_RUN=(12745,19241,22430,24213,25235,25849,26227,26465,26611,26704,
          26764,26802,26825,26841,26850,26856,26860,26862,26866,
          26850,26959,26274,30720,7422)
# fmt: on


def num(x):
    return iv.mpf(x.numerator) / x.denominator


def step(p, a, h, run):
    # Reciprocal c at alpha=h-a*beta. Prime denotes d/dp.
    safe = all(type(i) is int and 0 < i < 100000 for i in run)
    if not safe:
        raise ArithmeticError("switch domain")
    if not 0 < p < 1:
        raise ArithmeticError("tangency parameter")
    p, a, h = map(num, (p, a, h))
    logd = a * iv.log(2)
    x = d = iv.mpf(2) ** (a * (1 + p) - 2 * h)
    u = x * logd
    y = v = iv.mpf(0)
    for z in run:
        w = iv.mpf(z) / 100000
        r = w**p
        t = r * x
        if not (0 < t < 1):
            raise ArithmeticError("denominator")
        dt = r * (u + x * iv.log(w))
        b = d * (1 - w) ** (1 + p) / (1 - t)
        x, y = w * y + b, t
        u, v = w * v + b * (logd + iv.log(1 - w) + dt / (1 - t)), dt
    return x, u


POWER_RUN = (
    (-56, 739, -111, 749, -127, 768, -128, 828)
    + (-112, 988, 836) * 18
    + (-114, 985, 788, -133, 889, 97)
)
POWER_DIAG = (
    (-52, 749, -101, 759, -114, 777, -114, 838)
    + (-99, 989, 839) * 8
    + (-100, 986, 793, -115, 894, 85)
)


def power_step(p, a, h, run):
    if not 0 < p < 1:
        raise ArithmeticError("tangency parameter")
    p, a, h = map(num, (p, a, h))
    logd = a * iv.log(2)
    y = d = iv.mpf(2) ** (a * (1 + p) - 2 * h)
    v = y * logd
    x = u = iv.mpf(0)
    for z in run:
        if not (type(z) is int and 0 < abs(z) < 1000):
            raise ArithmeticError("power test domain")
        w = iv.mpf(abs(z)) / 1000
        r = w**p
        b = d * (1 - w) ** (1 + p)
        db = b * (logd + iv.log(1 - w))
        x, u = w * x, w * u
        y, v = r * y, r * (v + y * iv.log(w))
        if z > 0:
            if not y < 1:
                raise ArithmeticError("denominator in x")
            x += b / (1 - y)
            u += db / (1 - y) + b * v / (1 - y) ** 2
        else:
            if not x < 1:
                raise ArithmeticError("denominator in y")
            y += b / (1 - x)
            v += db / (1 - x) + b * u / (1 - x) ** 2
    return x, u


def check():
    if CAP != Q(".6432394") or DIAGONAL != Q(".9037355"):
        raise ArithmeticError("limits")
    old = iv.dps
    iv.dps = 140
    try:
        for a, h, p, run in [
            (2 / CAP - 2, Q(1), Q(".759510797740"), CAP_RUN),
            (Q(1), DIAGONAL, Q(".764731611999"), DIAG_RUN),
        ]:
            x, u = step(p, a, h, run)
            if not (x > 1 + num(Q(1, 10**7)) and abs(u) < num(Q(1, 10**10))):
                raise ArithmeticError(("tangent", x, u))
            print(
                f"Two-profile obstruction at a={a}, h={h}, {len(run)} switches, 140-decimal interval check passed."
            )
        for a, h, p, run in [
            (2 / Q(".6395") - 2, 1, Q(".70957738520149"), POWER_RUN),
            (1, Q(".8907"), Q(".72058659399854"), POWER_DIAG),
        ]:
            x, u = power_step(p, a, h, run)
            if not (x > 1 + num(Q(1, 10**7)) and abs(u) < num(Q(1, 10**10))):
                raise ArithmeticError(("power-pair tangent", x, u))
            print(
                f"Universal viability obstruction at a={a}, h={h}, {len(run)} steps after the first."
            )
    finally:
        iv.dps = old


if __name__ == "__main__":
    check()
