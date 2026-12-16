"""Read-only verification of the two SPR tables and rate computations."""

import hashlib
import sys
from pathlib import Path

sys.dont_write_bytecode = True
import verify_mixture
import verify_rates
import verify_rejection
import verify_second
import verify_weighted


ROOT = Path(__file__).resolve().parent
TABLES = [
    (
        "weighted.json",
        "f6661ea44a0f2c1c7c81bd0bfc65237b7c81d9c52e89b53ea7b7daa3bb790d64",
        verify_weighted,
    ),
    (
        "certificate.json",
        "71632a14b9dafe3569d6558e8b7383acb839e90d7799b23b2bcc38410da09298",
        verify_mixture,
    ),
]


def main():
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 -B verify.py")
    for name, expected, implementation in TABLES:
        path = ROOT / name
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != expected:
            raise ValueError("unexpected certificate digest for " + name)
        print(name, "SHA256", digest, flush=True)
        implementation.verify(path)
        verify_second.verify(path)
        verify_rejection.check_table(path, implementation)
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError("certificate changed during verification")
    verify_rates.verify()
    print("PASS. Both continuous certificates and the rational rate checks passed.")
    print(
        "The game induction, forecasting proof and algorithmic reasoning are in the manuscripts."
    )


if __name__ == "__main__":
    main()
