"""Exact exponent probe for multiscale threshold schedules. Run with python3 -B.
All entries model derived upper estimates, not actual game lower bounds.
"""

from fractions import Fraction as Q

seed = (Q(103, 4400), Q(10, 11))
chen = (Q(15, 1000), Q(935, 1000))
dai = (Q(82540892, 10**10), Q(9574603467, 10**10))


def envelope(x, u, products):
    return min([x, u] + [a * x + b * u for a, b in products])


def cost(x, y, products):
    # Width T^(-x), threshold T^y. Local scaling, no gain assumed from
    # wider parents, extra stacks or integer effects. Exponents only.
    u = 1 - x - y
    if not (0 <= x <= y and u >= 0):
        raise ValueError("invalid stage")
    return max(min(2 * x, 1 - y), y + envelope(x, u, products))


def robust_peak(products):
    # At fixed width, sign cost is nondecreasing in y.
    # Minimum over y is at x, 1-x, or an affine branch meeting 1-y.
    d = min(a + b for a, b in products)
    x = 1 / (4 - d)

    def cases(a, b):
        if b == 1:
            return Q(0)
        return ((1 - b) + (b - a) * x) / (2 - b)

    tries = {x, 1 - x, 1 - 2 * x}
    tries.update(cases(a, b) for a, b in [(Q(1), Q(0)), *products])
    result = min(cost(x, y, products) for y in tries if x <= y <= 1 - x)
    if result != 2 * x:
        raise ArithmeticError("incorrect critical-width peak")
    return result


def ideal_peak(products):
    # Only for comparison. Imagine a cost with NO allowance
    # for inactive counter noise. Keep m=T^(1-2x) always.
    lines = [(Q(0), Q(2)), (Q(1), Q(-1))]
    lines.extend((b, 1 + a - 2 * b) for a, b in products)
    pts = {Q(0), Q(1, 2)}
    pts.update((c - d) / (f - e) for c, e in lines for d, f in lines if e != f)
    return max((min(c + e * x for c, e in lines), x) for x in pts if 0 <= x <= Q(1, 2))


def profile_peak(lines):
    # b(a) is the lower envelope of c+e*a. Maximize 2*b(a)/(1+a)
    # exactly on [0,1] since each ratio is monotone per affine piece.
    pts = {Q(0), Q(1)}
    pts.update((c - d) / (f - e) for c, e in lines for d, f in lines if e != f)
    return max(
        (2 * min(c + e * a for c, e in lines) / (1 + a), a) for a in pts if 0 <= a <= 1
    )


def verify():
    lines = [(Q(0), Q(1)), dai, chen, seed]
    d_star, aspect = profile_peak(lines)
    if (d_star, aspect) != (Q(373, 400), 1):
        raise ArithmeticError("product envelope")
    if 2 / (4 - d_star) != robust_peak(lines[1:]) or 2 / (4 - d_star) != Q(800, 1227):
        raise ArithmeticError("transfer rate")
    d_diag, a_diag = profile_peak([lines[0], (d_star, Q(0))])
    if a_diag != d_star or 2 / (4 - d_diag) != (1 + d_star) / (2 + d_star):
        raise ArithmeticError("diagonal-only calculation")
    if ideal_peak(lines[1:]) != (Q(8000, 12297), Q(4000, 12297)):
        raise ArithmeticError("idealized sign cost")
    print(
        "Exact threshold estimates agree: product envelope",
        2 / (4 - d_star),
        "diagonal-only",
        2 / (4 - d_diag),
        "idealized sign cost",
        Q(8000, 12297),
    )


if __name__ == "__main__":
    verify()
    for name, products in [
        ("Dai", [dai]),
        ("Chen", [chen]),
        ("Seed", [seed]),
        ("Envelope", [dai, chen, seed]),
    ]:
        diagonal = envelope(1, 1, products)
        floor = robust_peak(products)
        peak, x = ideal_peak(products)
        print(
            name,
            "diagonal",
            diagonal,
            "threshold cost",
            floor,
            float(floor),
            "ideal sign cost",
            peak,
            float(peak),
            "at scale",
            x,
        )
    print(
        "Target 13/20 requires d <",
        4 - 2 / Q(13, 20),
        "or, with ideal costs, (1-a)/b >",
        2 / Q(13, 20) - 2,
    )
