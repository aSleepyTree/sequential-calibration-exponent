"""Independent rational audit of the mixture strategy, with no tangent grid.

Usage: python3 -B verify_second.py PATH_TO_CERTIFICATE
The optional argument defaults to weighted.json from this file.
"""

import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

S = 10**10
R = 10**15
EPS = F(1, 10**7)
FLOOR = 1 - F(1, 10**8)


def check(condition, why):
    if not condition:
        raise ArithmeticError(why)


def unique(rows):
    obj = dict(rows)
    check(len(rows) == len(obj), "duplicate JSON field")
    return obj


def rat(i):
    check(type(i) is int, "expected integer")
    return F(i, S)


def ordered(xs):
    ys = list(map(rat, xs))
    check(ys and sorted(set(ys)) == ys, "expected increasing sequence")
    return ys


def unit_grid(xs):
    ys = ordered(xs)
    check(ys[0] == 0 and ys[-1] == 1, "expected partition of [0,1]")
    return ys


def up(x):
    return -((-x.numerator * R) // x.denominator)


def get_root(f, q):
    """Floor of R times the positive qth root, using exact integer tests."""
    check(f >= 0, "negative radicand")
    if f == 0:
        return 0
    a = f.numerator * R**q
    b = f.denominator
    target = a // b
    # Newton iteration for the integer q-th root from an upper bound.
    # The last integer comparison below is the only acceptance test.
    h = 1 << ((target.bit_length() + q - 1) // q)
    while h:
        h_new = ((q - 1) * h + target // h ** (q - 1)) // q
        if h_new >= h:
            break
        h = h_new
    check(h**q * b <= a < (h + 1) ** q * b, "integer root")
    return h


def upper_chord(a, b, k, q):
    """An affine majorant of (kv)^beta on [a,b], evaluated at both ends.

    Use the slope m of a chord of rounded values. For any m>0 the global
    maximum of (kv)^beta - mv on v>=0 is (k*beta/m)^(q-1)/q.
    """
    lo = get_root((k * a) ** (q - 1), q)
    hi = get_root((k * b) ** (q - 1), q)
    check(hi > lo, "chord resolution")
    m = F(hi - lo, R) / (b - a)
    intercept = (k * (q - 1) / (q * m)) ** (q - 1) / q
    return [F(up(intercept + m * x), R) for x in (a, b)]


def polygon(lines):
    """Sweep sorted supports to construct the active upper polygon."""
    active = []
    for slope, cap in lines:
        # Pop lines whose first intersection falls before their active range.
        while active:
            old, height, first = active[-1]
            start = (cap - height) / (slope - old)
            if start > first:
                break
            active.pop()
        if not active:
            start = F(0)
        active.append((slope, cap, start))
    end = min(h / (1 + s) for s, h in lines)
    check(end == lines[-1][1] / 2, "diagonal")
    result = []
    for y in [a for _, _, a in active if a < end] + [end]:
        x = min(h - y * s for s, h in lines)
        check(0 <= y <= x, "polygon vertex")
        result.append((x, y))
    return result


def verify(path=None):
    if path is None:
        path = Path(__file__).resolve().parent / "weighted.json"
    verify_text(Path(path).read_text(encoding="ascii"))


def verify_text(raw):
    data = json.loads(raw, object_pairs_hook=unique)
    fields = "q d k D scale slopes supports thresholds splits slices vertices"
    check(
        set(data) == set(fields.split())
        and type(data["scale"]) is int
        and data["scale"] == S,
        "certificate format",
    )
    q = data["q"]
    check(type(q) is int and q >= 2, "integer exponent")
    d, k, D = [rat(data[f]) for f in ("d", "k", "D")]
    beta = F(q - 1, q)
    alpha = d - beta
    check(0 < alpha < beta and d < F(12, 13) and 0 < k <= 1, "parameters")
    check(1 < D and D**alpha.denominator < 2**alpha.numerator, "board factor")
    slopes = unit_grid(data["slopes"])
    caps = list(map(rat, data["supports"]))
    check(len(caps) == len(slopes) and min(caps) >= 1 and caps[0] + EPS <= D, "caps")
    shape = polygon(list(zip(slopes, caps)))
    split = unit_grid(data["splits"])
    unit_grid(data["slices"])  # Validate format. The z proof ignores these nodes.
    ts = ordered(data["thresholds"])
    check(0 < ts[0] and ts[-1] <= 10**6, "thresholds")
    check(len(shape) == len(data["vertices"]), "number of vertices")
    knots = [F(0)] + sorted(1 / (1 + t) for t in ts) + [F(1)]
    checks = 0
    v_count = 0
    z_depth = 0
    v_depth = 0
    denominator = FLOOR * F(get_root((1 + k) ** (q - 1), q), R)
    check(denominator > 0, "block normalization")

    # The weighted version retains the early segment at speed delta.
    # The separate-restart version corresponds to h=0 and delta=0.
    arities = {
        len(atom)
        for _, _, actions in data["vertices"]
        for row in actions
        for atom in row
    }
    check(arities in ({6}, {7}), "atom format")
    weighted = arities == {7}

    expected_params = (
        (7, F(221, 250), F(101878, 100000), F(1, 250))
        if weighted
        else (8, F(91, 100), F(102455, 100000), F(1, 200))
    )
    check((q, d, D, k) == expected_params, "theorem parameters")

    @lru_cache(maxsize=65536)
    def basis(z, i, h):
        early = min(1 - z, ts[i] * z)
        carried = (1 - z) - early + F(h, 1000) ** q * early
        return (get_root(early ** (q - 1), q), get_root(carried ** (q - 1), q))

    @lru_cache(maxsize=8192)
    def zpower(z):
        return get_root(z ** (q - 1), q)

    def action(raw):
        check(type(raw) is list and 1 <= len(raw) <= 21, "action")
        entries = {}
        mass = 0
        for item in raw:
            check(type(item) is list and all(type(n) is int for n in item), "atom")
            if weighted:
                i, h, m, p, n, r, s = item
                check(500 <= h <= 1000, "speed")
            else:
                i, m, p, n, r, s = item
                h = 0
                check((i, h) not in entries, "repeated threshold")
            mass += m
            check(0 <= i < len(ts) and m > 0, "atom weight/index")
            for v, w in [(p, n), (r, s)]:
                check(
                    F(1, 32) <= F(v, m) <= 32 and F(m, v) <= F(w, m) <= 32,
                    "atom ratios",
                )
            adj = F(h, 1000) ** (q - 1)
            terms = (p - r * adj, n - s * adj, r, s)
            check(min(terms) >= 0, "negative coefficient")
            old = entries.get((i, h), [F(0)] * 4)
            entries[i, h] = [v + F(z, S) for v, z in zip(old, terms)]
        check(mass == S, "mass normalization")
        return entries

    # All expression values use the common denominator S*R^2. Coefficients
    # of the z powers are rounded upward once. Lower extrapolation inputs
    # bound this *same surrogate*, which majorizes the original expression.
    supports = [(i, S, h) for i, h in zip(data["slopes"], data["supports"])]
    supports += [(S, i, h) for i, h in zip(data["slopes"][:-1], data["supports"][:-1])]
    limits = [(h - int(S * EPS)) * R**2 for i, j, h in supports]
    limits.append((data["D"] - int(S * EPS)) * R**2)

    def test_curves(triple, coeffs):
        a, c, u = map(up, triple)
        # Errors of the floor powers are at most one integer in units 1/R.
        p_error = a + sum(p + r for i, p, n, r, s in coeffs)
        n_error = u + sum(n + s for i, p, n, r, s in coeffs)
        errors = [i * p_error + j * c for i, j, h in supports] + [S * n_error]
        table = {}

        def sample(z):
            if z not in table:
                zpow = zpower(z)
                pval, nval = a * zpow, u * zpow
                for i, p, n, r, s in coeffs:
                    left, right = basis(z, *i)
                    pval += p * left + r * right
                    nval += n * left + s * right
                yval = c * zpow
                table[z] = [i * pval + j * yval for i, j, h in supports] + [S * nval]
            return table[z]

        def cover(l, h, depth):
            nonlocal checks, z_depth
            checks += 1
            z_depth = max(z_depth, depth)
            a, b = (2 * l + h) / 3, (l + 2 * h) / 3
            # For concave f on [l,h], the chord through a,b extrapolates
            # above f on the two outside thirds. The chord through l,a
            # extrapolates above f on the central third. Use the corresponding
            # upper endpoint bounds including the signs of the multipliers.
            L, A, B, H = sample(l), sample(a), sample(b), sample(h)
            ok = True
            for left, x, y, right, e, cap in zip(L, A, B, H, errors, limits):
                if max(left, x, y, right) > cap:
                    return False
                if max(2 * x - y, 2 * y - x, 2 * x - left, x, y) + 2 * e > cap:
                    ok = False
            if ok:
                return True
            if depth >= 18:
                return False
            return (
                cover(l, a, depth + 1)
                and cover(a, b, depth + 1)
                and cover(b, h, depth + 1)
            )

        return all(cover(l, h, 0) for l, h in zip(knots, knots[1:]))

    for (x, y), row in zip(shape, data["vertices"]):
        A, B = map(rat, row[:2])
        check(
            len(row) == 3 and min(A, B) >= F(1, 32) and max(A, B) <= 32, "block ratios"
        )
        policy = [action(item) for item in row[2]]
        check(len(policy) == 4 * (len(split) - 1), "corner indexing")
        # The largest continuous intrablock expression after optimizing
        # over splits occurs at r = min(k,j/base^q), or k at zero base.
        for base, j in [(x, A ** (-q) + B ** (-q)), (y, A**q + B**q)]:
            r = min(k, j / base**q) if base else k
            cost = base + F(1 + get_root(j * r ** (q - 1), q), R)
            budget = D * F(get_root((1 + r) ** (q - 1), q), R)
            check(cost <= budget, "partial block")
        for pos, (low, high) in enumerate(zip(split, split[1:])):
            for side in range(2):
                pl, ph = policy[4 * pos + side], policy[4 * pos + 2 + side]
                keys = sorted(pl.keys() | ph.keys())
                blank = [F(0)] * 4

                def test_v(l, h, depth):
                    nonlocal v_count, v_depth
                    v_depth = max(v_depth, depth)
                    f = upper_chord(l, h, k, q)
                    g = upper_chord(1 - h, 1 - l, k, q)[::-1]
                    for v, plus, minus in zip((l, h), f, g):
                        weight = (v - low) / (high - low)
                        blend = []
                        for i in keys:
                            coef = [
                                up((1 - weight) * s + weight * t)
                                for s, t in zip(pl.get(i, blank), ph.get(i, blank))
                            ]
                            blend.append((i, *coef))
                        a = (x + plus / A) / denominator
                        c = (y + minus * B) / denominator
                        triple = (
                            (c, a, a + minus / B / denominator)
                            if side
                            else (a, c, c + A * plus / denominator)
                        )
                        if not test_curves(triple, blend):
                            if depth >= 15:
                                return False
                            mid = (l + h) / 2
                            return test_v(l, mid, depth + 1) and test_v(
                                mid, h, depth + 1
                            )
                    v_count += 1
                    return True

                check(
                    test_v(low, high, 0),
                    ("unresolved v interval", x, y, side, low, high),
                )
    expected_counts = (220, 0, 18578, 3) if weighted else (180, 0, 10680, 2)
    check((v_count, v_depth, checks, z_depth) == expected_counts, "audit dimensions")
    print(
        "Independent rational secant audit passed",
        d,
        "power",
        2 / (4 - d),
        "weighted" if weighted else "separate restarts",
    )
    print(
        "Covered",
        v_count,
        "split intervals with max depth",
        v_depth,
        "and tested",
        checks,
        "time intervals with max depth",
        z_depth,
    )


if __name__ == "__main__":
    check(len(sys.argv) <= 2, "expected at most one certificate path")
    verify(*sys.argv[1:])
