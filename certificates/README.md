# Offline certificates for sequential calibration

Run from the directory containing this README. The inputs are fixed witnesses. The checks require no optimizer, network, TeX installation or search archive. Use Python 3.10 or newer, NumPy and mpmath, plus g++ with C++17 and OpenMP. A tested combination is Python 3.11.2, NumPy 1.24.4, mpmath 1.3.0 and g++ 12.2.0 on 64-bit Linux. The finite verifier builds a temporary shared library and requires a writable filesystem from which shared libraries can be loaded.

```bash
set -e
export OMP_THREAD_LIMIT=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -B curve/lower_verify.py
python3 -B curve/verify_curve.py
python3 -B curve/verify_converse.py
python3 -B curve/verify_supplement.py
python3 -B curve/verify_family.py
python3 -B curve/verify_upper_kernel.py
python3 -B curve/verify_upper_limit.py
python3 -B board/verify.py
python3 -B finite/verify_dp.py
```

The commands are independent and run sequentially. A successful check exits with status zero. The finite check is the largest, with about 2.44 GiB peak resident memory in a single-thread replay. Allow additional memory for the system, compiler and allocator. The OpenMP thread limit overrides the verifier's request for up to eight threads.

## Which claims the files certify

| Manuscript | Inputs and checks | Expected evidence |
|---|---|---|
| Theorem 2, posterior splitting | Three integer tables in `curve/lower_*.txt`, read by `lower_verify.py` | Rates enclosed to width below 10^-125. Lower endpoints 0.57114682197571 and 0.70927401917401. |
| Figure 1 | `curve/curve/p01.txt` through `p11.txt` and the preceding three tables | `verify_curve.py` checks eleven additional knots and rational chord interpolation. Its printed upper column is the independent viability envelope. |
| Derivative bounds | `verify_converse.py` and `verify_supplement.py`, with embedded integer arrays | 7,936 and 612 polynomial tests respectively. The first gives 2000/3127. |
| Other product lines and obstructions | `polygons.json`, `verify_family.py`, `verify_upper_kernel.py`, `verify_upper_limit.py` | Seven sparse polygons, two fixed polygon certificates, two obstruction strings for each criterion. |
| Theorems 2 and 3, Appendix B | `board/weighted.json` and `board/certificate.json` | `verify.py` checks the retained and restart strategies by two enclosures, checks malformed inputs and verifies the exponents. The schedule calculation imports `probe_transfer.py`. |
| Theorem 5 | `finite/probe_dp_3.json` through `probe_dp_8.json`, `probe_dp.cpp` and `probe_dp_cells.cpp` | Six equal rational oblivious bounds. The two adaptive endpoints are printed in units of 10^-7. |

For Figure 1 use `bounds(a)` from `curve/verify_curve.py` with rational arguments. The lower curve is the greatest chord bracketing the argument. Add the product line 47/1750 + 6a/7 by taking its minimum with the printed upper envelope. For panel (b) apply (1 + ordinate)/(2 + a) to each bound. The two lines with slopes 7/8 and 6/7 cross at 247/625. The line 0.0099 + 9a/10 delays the active switch to 1187/3000. The combined maximum is 3000/4703 at 1703/1500. The TeX figure contains vector coordinates and requires no external plotting program.

The scripts verify finite witnesses and arithmetic. The substitution, limit, information, minimax and online-strategy arguments are proved analytically in the manuscript. The supplement does not contain a runtime implementation of the full forecaster.

To reproduce the sharper obstruction margin in the paper, run this additional evaluation of the same interval recurrence from the supplement directory. Use the exact rational argument before rounding any display values.

```bash
PYTHONPATH=curve python3 -B - <<'PY'
from verify_upper_limit import POWER_RUN, Q, iv, num, power_step
iv.dps = 140
x, dx = power_step(Q(".70957738520149"), Q(1442,1279), 1, POWER_RUN)
assert x > num(Q("1.0000575210")) and abs(dx) < num(Q("1e-10"))
assert x - abs(dx) > num(Q("1.0000575"))
print(x, dx)
PY
```

## Complete script index

| Path from this directory | Paper | Role |
|---|---|---|
| `board/verify.py` | Theorems 2–3, B.1 and B.5 | Run both continuous checks, input integrity checks and the rate calculations. |
| `board/verify_weighted.py` | B.1, B.5 | Retained-child tangent bounds for `weighted.json`. |
| `board/verify_mixture.py` | B.1, B.5 | Restart-strategy tangent bounds for `certificate.json`. |
| `board/verify_second.py` | B.5 | Independent secant and rational enclosure tests for both tables. |
| `board/verify_rejection.py` | B.5 | Check that invalid inputs and excessive costs are rejected. |
| `board/verify_rates.py` | A.5, B.2–B.5 | Exact constants, rational rate calculations and conversion gap. |
| `board/probe_transfer.py` | B.4 | Rational intersections for the multiscale schedule comparison, imported by the rate checker. |
| `curve/lower_verify.py` | Theorem 2, A.3–A.4, C.1 | Reconstruct carries and stationary laws for the three integer tables `lower_cal.txt`, `lower_diag_a.txt`, `lower_diag_b.txt`. |
| `curve/verify_curve.py` | Figure 1, C.6 | Check the other eleven tables in `curve/curve/p01.txt` through `p11.txt`, interpolate chords and evaluate the viability lines. |
| `curve/verify_converse.py` | C.3 | Check the derivative-dependent polygons by integer subdivision. |
| `curve/verify_supplement.py` | C.4 | Verify the second, interpolated family of polygons. |
| `curve/verify_family.py` | C.6 | Check seven sparse upper lines from `polygons.json`. |
| `curve/verify_upper_kernel.py` | C.7 | Certify the two fixed polygon bounds with interval arithmetic. |
| `curve/verify_upper_limit.py` | C.7 | Four obstruction sequences and tangent bounds for the two criteria. |
| `finite/verify_dp.py` | Theorem 5, E | Verify the fixed laws and randomized policies in `probe_dp_3.json` through `probe_dp_8.json` against the two recursions. |
| `finite/probe_dp.cpp` | E.2–E.4 | Best-response states, exact pruning interface and adaptive upper bounds. |
| `finite/probe_dp_cells.cpp` | E.1 | Twenty-cell relaxation for adaptive lower bounds. |

In the two strategy tables the field `D` holds the board factor κ. The array `thresholds` lists the relative times τ. Neither field records the calibration horizon or its dyadic depth.
