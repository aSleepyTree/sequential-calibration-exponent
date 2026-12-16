# The Exponent of Sequential Calibration Against Adaptive and Oblivious Adversaries

**Zhen Zou** · zouzhen@mail.ustc.edu.cn

Adaptive and oblivious opponents give the same exponent for cumulative exact binary calibration error. The common exponent lies in (0.5711468219, 3000/4703]. At each horizon from three through eight, the adaptive value is strictly larger.

This repository contains two independent forms of evidence. [Lean 4](lean4/README.md) formalizes the core same-horizon theorem. The [offline certificate checks](certificates/README.md) establish the finite inequalities used by the numerical bounds, the explicit forecaster and the short-horizon games.

## Two-minute start

From the repository root, with Python 3.10 or newer, run the rational rate checks. They require only the standard library.

```bash
python3 -B certificates/board/verify_rates.py
```

Look for the product exponents 47/1750 and 6/7, time and logarithmic powers 500/779 and 279/779, and the ceiling 3000/4703. To check the lower witnesses as well, run

```bash
python3 -B certificates/curve/lower_verify.py
```

The last line reports lower endpoints 0.57114682197571 and 0.70927401917401. These quick checks cover the arithmetic and the three main lower tables. The [full sequence](certificates/README.md) also needs NumPy, mpmath and a C++17 compiler with OpenMP. Allow extra time for the full checks and the first Lean build.

## What Lean verifies

The [88-line definitions](lean4/CalibLean/Defs.lean) specify the simultaneous game, exact score, two minimax values, sign preservation with reuse and the variational exponent. The [main proofs](lean4/CalibLean/Main.lean) combine the finite word and flow arguments with the probability bounds. For D = 1 + floor(log₂ T) and every integer T ≥ 1, the declarations in namespace `CalibLean` establish the following.

| Declaration | Conclusion |
|---|---|
| `main_sandwich` | 2⁻⁴⁷ Tᴱ D⁻⁷ ≤ V_o(T) ≤ V_a(T) ≤ 2²⁴ Tᴱ D^(3−2E). |
| `main_sandwich_with_witnesses` | A single oblivious law and a randomized policy, including an adaptive upper-tail probability of at most T⁻². |
| `ratio_polylog` | 1 ≤ V_a(T)/V_o(T) ≤ 2⁷¹ D⁹. |
| `equal_exponents` | Both log-value / log-horizon limits equal E. |

Section 6 of the paper also proves a stronger lower bound 2⁻⁴⁴ Tᴱ D⁻⁶ and ratio bound 2⁶⁸ D^(9−2E) by disjointness across age bands. This improvement is a paper proof. The numerical exponent interval, explicit polynomial-bit strategy, sparse staircase and finite games are outside the Lean theorem statements.

Use elan and the pinned toolchain and manifest in `lean4/`. A first build fetches dependencies and the Mathlib cache.

```bash
cd lean4
lake exe cache get
lake build CalibLean
lake env lean CalibLean/AuditAxioms.lean
```

The [axiom audit](lean4/CalibLean/AuditAxioms.lean) prints the dependencies of each declaration. The expected set is `propext`, `Classical.choice`, `Quot.sound`. The formalization contains no proof holes.

## Certificate index

| Path relative to `certificates/` | Paper | Role |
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

Appendix D proves the sparse limits analytically. The certificate witnesses are fixed inputs and the checks do not require a numerical search or an optimization solver. The payload key `D` in the two board certificates encodes the paper's board factor κ. It is separate from the dyadic depth in Theorem 1.
