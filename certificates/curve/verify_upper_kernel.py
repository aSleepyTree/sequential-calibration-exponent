"""Check two upper certificates for the paired-profile test by univariate subdivision."""

from fractions import Fraction as Q
from functools import lru_cache
from mpmath import iv, mp

# fmt: off
L=(0,2,4,6,8,10,20,30,40,50,60,70,80,81,82,83,84,85,86,87,90,93,96,
   99,102,110,118,126,134,142,158,174,190,200)
CAP_DATA=(999998913055, 1001426029406, 1002896663169, 1004411295883, 1005970532629,
          1007574966131, 1016309296240, 1026262845295, 1037516637050, 1050108720777,
          1064103608159, 1079517333027, 1096394961601, 1098164159959, 1099947906523,
          1101746204339, 1103559055464, 1105386460981, 1107229467103, 1109087464464,
          1114748949464, 1120543974967, 1126472514162, 1132534224633, 1138729692889,
          1155915387925, 1174099939867, 1193204515426, 1213213093649, 1234106970683,
          1278464498723, 1326087120293, 1377116956437, 1410550159188)
DIAG_DATA=(999996684405, 1001293578616, 1002631953849, 1004012092636, 1005434644286,
          1006900248137, 1014909657213, 1024090822429, 1034531383012, 1046277662047,
          1059405857002, 1073937159147, 1089928585343, 1091608241281, 1093303231978,
          1095013408129, 1096738235948, 1098477725318, 1100231885082, 1102000723045,
          1107398506899, 1112929934314, 1118596773172, 1124398184237, 1130334803523,
          1146826952378, 1164334962458, 1182801590311, 1202198175480, 1222508386012,
          1265790700609, 1312468345911, 1362559459244, 1395542816660)
# fmt: on
R = 10**120
S = 720720 * 10**12


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def num(z):
    return iv.mpf(z.numerator) / z.denominator


def certificate(a, h, p, c, F):
    # a,h specify the desired line evaluation alpha+a*beta=h.
    alpha = h - a * (1 + p) / 2
    need(a == 1 or (1 + p > 1 + alpha and 2 / (2 + a) == Q(".64324")), "cap conversion")
    need(0 < p < 1 and c > 1 and 0 < alpha and num(c) < iv.mpf(2) ** num(2 * alpha), "parameters")
    need(
        len(L) == len(F) and L[0] == 0 and L[-1] == 200 and all(x < y for x, y in zip(L, L[1:])),
        "shape",
    )
    planes = [(200, l, f * 720720 * 200) for l, f in zip(L, F)]
    planes += [(b, a, f) for a, b, f in planes[-2::-1]]
    corners = [(F[0] * 720720, 0)]
    for (r, s, f), (u, v, g) in zip(planes, planes[1:]):
        z = r * v - s * u
        need(z > 0 and (v * f - s * g) % z == 0 and (r * g - u * f) % z == 0, "vertex")
        corners.append(((v * f - s * g) // z, (r * g - u * f) // z))
    corners.append((0, F[0] * 720720))
    for x, y in corners:
        need(0 <= x < S and 0 <= y < S and all(r * x + s * y <= f for r, s, f in planes), "corner")

    @lru_cache(None)
    def upper(z):
        if z == 0 or z == 1:
            return int(z) * R
        v = num(z) ** num(p)
        m = (
            int(
                mp.mpf(z.numerator) ** (mp.mpf(p.numerator) / p.denominator)
                / mp.mpf(z.denominator) ** (mp.mpf(p.numerator) / p.denominator)
                * R
            )
            + 2
        )
        need(num(Q(m - 4, R)) < v < num(Q(m, R)), "power enclosure")
        return m

    @lru_cache(None)
    def panel(i, n, swap):
        # Dyadic [i/n,(i+1)/n]. Tangent at right endpoint if that is 1.
        mid = Q(2 * i + 1, 2 * n) if i + 1 < n else Q(1)
        out = []
        for j in (i, i + 1):
            w = Q(j, n)
            t = upper(mid) * (1 + p * (w / mid - 1))
            W = j * R // n
            T = -((-t.numerator) // t.denominator)
            g = upper(1 - w) * (n - j)
            G = (g + n - 1) // n
            out.append((W, T, G) if swap else (T, W, G))
        return out

    def prove(i, n):
        (j0, h0, z0), (j1, h1, z1) = panel(i, n, swap)
        A0, A1 = f * R - r * x * j0 - s * y * h0, f * R - r * x * j1 - s * y * h1
        B0, B1 = S * R - y * h0, S * R - y * h1
        k = r * S * S * R * c.denominator
        if (
            min(A0, A1) >= 0
            and min(B0, B1) > 0
            and (
                c.numerator * A0 * B0 >= k * z0
                and c.numerator * A1 * B1 >= k * z1
                and c.numerator * (A0 * B1 + A1 * B0) >= k * (z0 + z1)
            )
        ):
            return 1
        need(n < 2**32, ("panel", p, x, y, r, s, i, n, swap))
        return prove(i * 2, n * 2) + prove(i * 2 + 1, n * 2)

    count = 0
    for x, y in corners:
        for r, s, f in planes:
            for swap in [False, True]:
                count += prove(0, 1)
    print(f"Paired profiles: p={p}, c={c}, {len(planes)} faces, {count} subintervals.")
    return count


def check():
    old = iv.dps
    iv.dps = 145
    try:
        with mp.workdps(145):
            cap_count = certificate(2 / Q(".64324") - 2, 1, Q(".75951"), Q("1.03400776"), CAP_DATA)
            diag_count = certificate(1, Q(".90374"), Q(".76473"), Q("1.03007542"), DIAG_DATA)
            need((cap_count, diag_count) == (32698, 32466), "subinterval counts")
    finally:
        iv.dps = old


if __name__ == "__main__":
    check()
