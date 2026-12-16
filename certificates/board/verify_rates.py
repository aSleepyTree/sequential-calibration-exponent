"""Exact rational checks on the transfer, the schedule estimates and the comparison."""

from fractions import Fraction as F
from math import lcm
import probe_transfer as probe


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


MAIN = (F(47, 1750), F(6, 7))
SEPARATE = (F(7, 200), F(7, 8))


def transfer_check():
    K = 10**12
    check(F(1, K) < F(1, 2), "initial diagonal")
    check(F(3, K) + F(2, 10**9) < F(1, 10**7), "errors at switch")
    # The first term is the cost of mixing at the exact zero of the mean
    # coefficient, the second is the change from rounding the probability.
    check(F(1, 8) + F(2, 8) < 2, "mixing increment")
    check(8 * 8 == 64 and F(64, 1024) == F(1, 16), "interval constant")
    check(F(1, 2) > F(1, 8), "sign of drift after noise")
    check((F(3, 2) + F(1, 8)) / 3 + F(1, 16) + F(1, 10) < 1, "updates to saturation")
    # For all i, evaluate report offsets relative to iw in units of w
    # before clipping. A parent has index floor(i/2) and width 2w.
    for parity in (0, 1):
        for plus, minus in [(-F(1, 2), F(3, 2)), (-1 - parity, 3 - parity)]:
            check(plus - (-3) >= 1 and 4 - minus >= 1, "parent correction")
    for (alpha, beta), q, width_exponent in (
        (MAIN, 7, F(47, 250)),
        (SEPARATE, 8, F(7, 25)),
    ):
        check(q * (1 - beta) == 1 and 1 + q * (beta - 2) == -q, "table constants")
        check(q * alpha == width_exponent and q * beta == q - 1, "moment inequality")
    print("Verified powers and copy factors for the two table inequalities")
    check(3 * 64 == 192, "midpoint noise")
    for (a, b), d, ratio, p, c, power in (
        (MAIN, F(221, 250), F(1453, 250), F(500, 779), F(279, 779), 1750),
        (SEPARATE, F(91, 100), F(168, 25), F(200, 309), F(109, 309), 200),
    ):
        check(0 < a < b < 1 and a + b == d and d < F(12, 13), "transfer hypothesis")
        check(lcm(a.denominator, b.denominator) == power, "denominator clearing")
        check((b - a) / (1 - b) == ratio and 1 < ratio < 12, "scale slope")
        coarse = a - b + 12 * (1 - b)
        fine = a - b + 1 - b
        check(coarse > 0 > fine and (1 - d) / 11 < 1, "geometric bounds")
        check(
            2 / (4 - d) == p and (2 - d) / (4 - d) == c and p + c == 1,
            "calibration powers",
        )
        check(p < F(81, 125) < F(13, 20), "strict target")
        check(0 < p / 2 < 1 - p < F(1, 2), "threshold path")
        print(
            "Verified product",
            a,
            b,
            "scale exponents",
            coarse,
            fine,
            "time and log powers",
            p,
            c,
        )
    check(
        F(13, 20) - F(500, 779) == F(127, 15580) and F(500, 779) < F(200, 309), "margin"
    )


def schedules():
    probe.verify()
    products = [probe.dai, probe.chen, probe.seed, SEPARATE, MAIN]
    for a, b in products:
        check(0 < a <= b and a + b < 1, "profile monotonicity")
    check(
        probe.profile_peak([(F(0), F(1)), *products]) == (F(221, 250), 1),
        "new profile envelope",
    )
    check(probe.robust_peak(products) == F(500, 779), "new transfer")
    check(
        probe.ideal_peak(products) == (F(3000, 4703), F(1500, 4703)), "ideal sign peak"
    )
    print("New threshold envelope 500/779 and sign-only peak 3000/4703 verified")


def comparison():
    a, b = MAIN
    first, last = F(9, 40), (a + b) / 2
    check(3**40 > 2**40 * 6**9 and 3**2 > 2**3 and F(3, 2) ** 3 < 2**2, "majority play")
    check(2 * b > 1 + a and a < first < last < min(b, F(1, 2)), "profile range")
    A = (1 - a) / b
    lower = 2 / (2 + A)
    check(
        A == F(1703, 1500) and lower == F(3000, 4703) < F(16, 25), "lower index ceiling"
    )
    check(1 / (2 - last) == F(500, 779), "upper index ceiling")
    x, y = F(10, 1024), F(9, 1024)
    check(2**10 == 1024 and F(1024 + 1, 2) > 2**9, "fair list witness")
    critical = (1 - x + (A - 1) * y) / (2 * (A - x))
    check(first < critical < last and critical == F(1522827, 3457744), "critical t")
    gap = 1 / (2 - critical) - lower
    check(gap == F(83787032, 25361684683) > F(3303, 10**6), "gap")

    def left(t):
        return (1 - t) * ((1 + a - b) * t - a) / ((2 - t) * (2 * b - a - t))

    def right(t):
        return (
            (1 - 2 * t)
            * (1 - x + y - 2 * t)
            / ((2 - t) * (3 * (2 * t - y) + (1 - 2 * t) * (1 - x)))
        )

    # On cross multiplication the rational identities below have degree
    # at most four. Five distinct arguments verify all coefficients.
    for j in range(5):
        t = first + (critical - first) * j / 4
        at = (t - a) / (b - t)
        check(a + b * at == t * (1 + at) and 0 <= at <= 1, "left intersection")
        check(1 / (2 - t) - (1 + a + b * at) / (2 + at) == left(t), "left identity")
        at = 1 + (1 - 2 * t) * (1 - x) / (2 * t - y)
        check(1 / (2 - t) - 2 / (2 + at) == right(t), "right identity")
    check(
        (1 + a - b) * first - a > 0
        and (1 + a - b) * (1 - 2 * last) + a > 0
        and 2 * b - a - last > 0,
        "left monotonicity",
    )
    check(left(first) == F(24583, 7268270) > gap, "left endpoint")
    check(
        1 - x + y - 2 * critical > 0
        and 2 * first > y
        and (2 - 2 * critical) * (4 + 2 * x) > 1 - x - 3 * y,
        "right monotonicity",
    )
    check(right(critical) == gap, "right endpoint")
    slope = (2 * critical - y) / (1 - x)
    offset = 2 * critical - slope
    check((slope, offset) == (F(380625, 432218), F(327, 1728872)), "comparison line")
    check(
        slope * x + offset == y
        and slope * A + offset == 1
        and F(2, 3) < b < slope < 1
        and 0 < offset < slope
        and 2 * slope > 1 + offset,
        "extremal profile",
    )
    print("Verified ceiling on SPR lower formula", lower, "and gap of indices >=", gap)


def verify():
    transfer_check()
    schedules()
    comparison()


if __name__ == "__main__":
    verify()
