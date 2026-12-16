"""Ensure malformed and mathematically invalid schedules fail at the intended tests.

Corruptions are passed directly in memory, bypassing the digest check.
"""

import json
from pathlib import Path
import verify_mixture
import verify_second
import verify_weighted

ROOT = Path(__file__).resolve().parent


def must_reject(checker, raw, kind, reason):
    try:
        checker.verify_text(raw)
    except kind as exc:
        detail = exc.args[0]
        if isinstance(detail, tuple):
            detail = detail[0]
        if detail != reason:
            raise RuntimeError(f"Expected {reason!r}, got {detail!r}") from exc
        return
    raise RuntimeError(
        f"Corrupted schedule accepted by {checker.__name__}, expected {reason!r}"
    )


def check_table(path, primary):
    text = path.read_text(encoding="ascii")

    def both(raw, first, second):
        must_reject(primary, raw, ValueError, first)
        must_reject(verify_second, raw, ArithmeticError, second)

    both('{"q":7,' + text.lstrip()[1:], "duplicate key", "duplicate JSON field")
    data = json.loads(text)
    row = data["vertices"][0][2][0]
    mass = row[0][-5]
    # Keep sign coefficients positive and monotone but violate the price product.
    row[0][-4:] = [mass // 2] * 4
    both(json.dumps(data), "reciprocal test", "atom ratios")
    # Retain all atom counts, masses, ratios and endpoint policy indexing.
    # At z=0 the late charge in each direction becomes 32.
    for atom in row:
        atom[-4:] = [32 * atom[-5]] * 4
    both(json.dumps(data), "run margin", "unresolved v interval")
    print(
        "Both checks rejected duplicate field, invalid product and excessive run costs"
    )


if __name__ == "__main__":
    check_table(ROOT / "weighted.json", verify_weighted)
    check_table(ROOT / "certificate.json", verify_mixture)
