"""Exact verification of weighted fractional SPR schedules. Uses only integers and rationals."""

from fractions import Fraction as Q
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
UNIT = 10**10
R = 10**15
PAD = Q(1, 10**8)
SLACK = Q(1, 10**7)


def require(ok, what):
    if not ok:
        raise ValueError(what)


def strict_object(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate key")
    return result


def integer(x):
    require(type(x) is int, "noninteger")
    return x


def val(x):
    return Q(integer(x), UNIT)


def seq(xs, start=None, end=None):
    require(type(xs) is list and len(xs) >= 2, "grid")
    r = list(map(val, xs))
    require(all(l < h for l, h in zip(r, r[1:])), "ordering")
    require(start is None or r[0] == start, "first element")
    require(end is None or r[-1] == end, "last element")
    return r


def ceil(x):
    return -(-x.numerator // x.denominator)


def bracket(x, q):
    """Return an exact integer enclosure of R times x^((q-1)/q)."""
    require(x >= 0, "power domain")
    if not x:
        return 0, 0
    a = R**q * x.numerator ** (q - 1)
    b = x.denominator ** (q - 1)
    # The candidate may be inexact. Only the integer tests decide.
    r = int(R * float(x) ** ((q - 1) / q))
    if r**q * b > a or (r + 1) ** q * b <= a:
        lo, hi = 0, max(1, 2 * r + 2)
        while hi**q * b <= a:
            hi *= 2
        while hi - lo > 1:
            t = (lo + hi) // 2
            if t**q * b <= a:
                lo = t
            else:
                hi = t
        r = lo
    require(r**q * b <= a < (r + 1) ** q * b, "power enclosure")
    return r, r + 1


def tangent(mid, x, q):
    """Ceiling of an upper tangent at x, scaled by R."""
    require(x >= 0 and mid >= 0, "affine domain")
    if not mid:
        require(x == 0, "tangent at zero")
        return 0
    return ceil(bracket(mid, q)[1] * (1 + (q - 1) * x / mid) / q)


def vertices(slopes, supports):
    require(len(slopes) == len(supports), "support lengths")
    require(all(z > 0 for z in supports), "support signs")
    ymax = min(f / (1 + l) for l, f in zip(slopes, supports))
    require(ymax == supports[-1] / 2, "diagonal endpoint")

    def height(y):
        return min(f - l * y for l, f in zip(slopes, supports))

    ys = {Q(0), ymax}
    for i, (l, f) in enumerate(zip(slopes, supports)):
        for m, g in zip(slopes[:i], supports[:i]):
            y = (f - g) / (l - m)
            if 0 < y < ymax and f - l * y == height(y):
                ys.add(y)
    return [(height(y), y) for y in sorted(ys)]


def run_grid(q, thresholds, slices, pairs):
    # Each first power is L^beta, the second (R + delta L)^beta,
    # both with affine bases between consecutive knots.
    knots = [Q(0), *(1 / (1 + t) for t in reversed(thresholds)), Q(1)]
    speed = {h: Q(h, 1000) ** q for i, h in pairs}

    def bases(z):
        return [min(1 - z, t * z) for t in thresholds], [
            max(Q(0), 1 - (1 + t) * z) for t in thresholds
        ]

    for a, b in zip(knots, knots[1:]):
        partition = [a + (b - a) * u for u in slices]
        for l, h in zip(partition, partition[1:]):
            mid = (l + h) / 2
            P, Q0 = bases(mid)
            for z in (l, h):
                L, S = bases(z)
                terms = [tangent(m, x, q) for m, x in zip(P, L)]
                cost = {
                    (i, v): tangent(Q0[i] + speed[v] * P[i], S[i] + speed[v] * L[i], q)
                    for i, v in pairs
                }
                yield tangent(mid, z, q), terms, cost


def block_grid(q, k, splits, x, y, A, B):
    W = (1 - PAD) * Q(bracket(1 + k, q)[0], R)
    for l, h in zip(splits, splits[1:]):
        m = (l + h) / 2
        for v in (l, h):
            H = Q(tangent(k * m, k * v, q), R)
            L = Q(tangent(k * (1 - m), k * (1 - v), q), R)
            a = x + H / A
            c = y + L * B
            for side in [(a, c, c + A * H), (c, a, a + L / B)]:
                yield tuple(ceil(V * R / W) for V in side)


def check_mixture(action, grid, triple, slopes, supports, D, num, q):
    M = 1000 ** (q - 1)
    a, c, u = triple
    require(type(action) is list and 1 <= len(action) <= 21, "atom count")
    total = 0
    for atom in action:
        require(type(atom) is list and len(atom) == 7, "atom shape")
        i, h, m, p, n, r, s = map(integer, atom)
        require(0 <= i < num and 500 <= h <= 1000, "threshold or speed index")
        require(
            p * M >= r * h ** (q - 1) and n * M >= s * h ** (q - 1), "increasing prices"
        )
        require(
            m > 0 and m <= 32 * min(p, n, r, s) and max(p, n, r, s) <= 32 * m,
            "bias range",
        )
        require(min(p * n, r * s) >= m * m, "reciprocal test")
        total += m
    require(total == UNIT, "mass")
    packed = []
    for i, h, m, p, n, r, s in action:
        e = h ** (q - 1)
        packed.append((i, h, M * p - e * r, M * n - e * s, M * r, M * s))
    # Combined normalized sign counts use denominator R^2 UNIT M.
    margin = D * R * R * UNIT * M
    for z, left, right in grid:
        P = a * z * UNIT * M
        Y = c * z * UNIT * M
        N = u * z * UNIT * M
        for i, h, p, n, r, s in packed:
            P += R * (p * left[i] + r * right[i, h])
            N += R * (n * left[i] + s * right[i, h])
        margin = min(margin, (D * R * R * M - N) * UNIT)
        for lam, f in zip(slopes, supports):
            margin = min(
                margin,
                f * R * R * UNIT * M - max(UNIT * P + lam * Y, lam * P + UNIT * Y),
            )
    require(
        margin >= SLACK * R**2 * UNIT**2 * M,
        ("run margin", float(Q(margin, R**2 * UNIT**2 * M))),
    )
    return Q(margin, M)


def verify(path=ROOT / "weighted.json"):
    verify_text(Path(path).read_text(encoding="ascii"))


def verify_text(raw):
    data = json.loads(raw, object_pairs_hook=strict_object)
    require(
        set(data)
        == set(
            "q d k D scale slopes supports thresholds splits slices vertices".split()
        ),
        "keys",
    )
    q = integer(data["q"])
    d = val(data["d"])
    D = val(data["D"])
    k = val(data["k"])
    require(integer(data["scale"]) == UNIT and q >= 2, "scale or q")
    beta = Q(q - 1, q)
    alpha = d - beta
    require(0 < alpha < beta and d < Q(12, 13), "exponents")
    require(
        (q, d, D, k) == (7, Q(221, 250), Q(101878, 100000), Q(1, 250)),
        "theorem parameters",
    )
    require(1 < D and D**alpha.denominator < 2**alpha.numerator, "board scaling")
    require(0 < k <= 1, "block duration")
    slopes = seq(data["slopes"], 0, 1)
    supports = list(map(val, data["supports"]))
    thresholds = seq(data["thresholds"])
    require(thresholds[0] > 0 and thresholds[-1] <= 10**6, "threshold range")
    splits = seq(data["splits"], 0, 1)
    slices = seq(data["slices"], 0, 1)
    require(
        1 <= min(supports) and supports[0] <= D - SLACK,
        "first epoch and individual cap",
    )
    region = vertices(slopes, supports)
    require(len(region) == len(data["vertices"]), "vertex count")
    pairs = {
        (integer(atom[0]), integer(atom[1]))
        for _, _, actions in data["vertices"]
        for row in actions
        for atom in row
    }
    require(
        all(0 <= i < len(thresholds) and 500 <= h <= 1000 for i, h in pairs),
        "pair domain",
    )
    grid = list(run_grid(q, thresholds, slices, pairs))
    count = atoms = 0
    margin = UNIT**2 * R**2
    for (x, y), row in zip(region, data["vertices"]):
        A, B, actions = row
        A = val(A)
        B = val(B)
        require(Q(1, 32) <= min(A, B) and max(A, B) <= 32, "block biases")
        for h, j in ((x, A ** (-q) + B ** (-q)), (y, A**q + B**q)):
            require(h**q + j <= D**q or j >= D**q * k / (1 + k), "partial block")
        corners = list(block_grid(q, k, splits, x, y, A, B))
        require(len(actions) == len(corners), "corner count")
        for triple, action in zip(corners, actions):
            m = check_mixture(
                action,
                grid,
                triple,
                data["slopes"],
                data["supports"],
                data["D"],
                len(thresholds),
                q,
            )
            margin = min(margin, m)
            count += 1
            atoms += len(action)
    require(
        (len(region), count, atoms, len(grid) * count) == (11, 440, 5507, 193600),
        "certificate dimensions",
    )
    print("SPR weighted schedule verified", q, alpha, beta, d, 2 / (4 - d))
    print(
        "vertices",
        len(region),
        "mixtures",
        count,
        "atoms",
        atoms,
        "run tangent endpoint tests",
        len(grid) * count,
    )
    print(
        "minimum certified margin >=",
        f"0.{int(Q(margin, R**2 * UNIT**2)*10**12):012d}",
        "including block factor",
        1 - PAD,
    )


if __name__ == "__main__":
    verify()
