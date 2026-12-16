# Lean 4 proof of the core equivalence

The library formalizes exact binary calibration in Lean 4.37.0 with the Mathlib revision locked in `lake-manifest.json`. The file `CalibLean/Defs.lean` gives the 88-line interface. The formalized split sums over child age bands separately. Section 6 of the paper improves this estimate by disjointness. Only the earlier constants below are part of the formal proof.

## Audited theorems in CalibLean/Main.lean

With exact unmerged calibration error `calScore`, minimax oblivious value `V_o(T)`, minimax adaptive value `V_a(T)`, SPR exponent curve `bExp(a)`, variational exponent `EExp = sup_{a >= 0} (1 + bExp(a)) / (2 + a)`, and `D(T) = 1 + Nat.log 2 T` (defined in 88 lines in `CalibLean/Defs.lean`):

1. **`CalibLean.main_sandwich`** (and **`CalibLean.main_sandwich_with_witnesses`**):
   For every horizon `T >= 1`:
   `2^(-47) * T^EExp * D(T)^(-7) <= V_o(T) <= V_a(T) <= 2^24 * T^EExp * D(T)^(3 - 2 * EExp)`
   with an oblivious bit-string witness `ν : OblivLaw T` and a randomized forecaster `F : RandForecaster T` achieving both the expected bound and `T^(-2)` tail probability against every adaptive adversary `G`.
2. **`CalibLean.equal_exponents`**:
   `lim_{T -> infty} log(V_o(T)) / log(T) = lim_{T -> infty} log(V_a(T)) / log(T) = EExp`.
3. **`CalibLean.ratio_polylog`**:
   For every horizon `T >= 1`: `1 <= V_a(T) / V_o(T) <= 2^71 * D(T)^9`.

## Reproduce the proof and inspect its axioms

From this directory, with elan, Git and the toolchain available, run

```bash
lake exe cache get
lake build CalibLean
lake env lean CalibLean/AuditAxioms.lean
```

The first build needs the pinned dependencies and their compiled cache. The last command prints the dependencies of the four declarations. Each should list only `propext`, `Classical.choice` and `Quot.sound`. The formalization has no proof holes or custom axioms. No numerical certificate is used in the proof.

## Reading the modules alongside the paper

Section 3 corresponds to `Counts`, Section 4 to `FlowCore` and `FlowTable`, and Section 5 to `UpperCore` and `UpperBound`. The numerical equation tags in the source comments are local to the formalization. In particular, the batch transfer and the future-return identity (14–15 in `Lower`) appear in Appendix A.1, and the sequence of split arguments (16–22 in `Split`) corresponds to Section 6. The child-age-band estimate in the paper is stronger than its formal counterpart.

## Module structure

| Module | Lines | Scope |
| --- | ---: | --- |
| `CalibLean/Defs.lean` | 88 | Top-level definitions (`UnitI`, `play`, `calScore`, `V_o`, `V_a`, `sprVal`, `bExp`, `EExp`, `D`) |
| `CalibLean/DefsBridge.lean` | 899 | Measurability and lifting: `calScore` measurability, `V_o <= V_a`, pure/finite lifting |
| `CalibLean/WordBase.lean` | 121 | Finite word laws, strict suffix masses, `strictCount`, `geomCount`, `UVal`, `reflectLaw` |
| `CalibLean/MinimaxFlow.lean` | 575 | Finite minimax, real-capacity bipartite max-flow = min-cut, exact constant bounds |
| `CalibLean/Counts.lean` | 3,521 | SPR sandwich, multi-level substitution, `bExp` concavity/continuity, `EExp`, geometric bound |
| `CalibLean/FlowCore.lean` | 2,726 | Run-head two-age filter, weak-to-strict property, rank decomposition & Lemma 7 flow bound |
| `CalibLean/FlowTable.lean` | 619 | Min-cut dual + minimax + plurality rounding for deterministic prefix table (Lemma 8) |
| `CalibLean/Lower.lean` | 4,139 | Dyadic band filtering, batched Bernoulli accounting, Huber potential, oblivious lower transfer |
| `CalibLean/UpperCore.lean` | 3,419 | Finite dyadic grid minimax, finite-tree supermartingale concentration, excursion charging |
| `CalibLean/UpperBound.lean` | 89 | Unconditional adaptive upper bound (`2^24 T^E D^(3 - 2E)` + `T^(-2)` tail) |
| `CalibLean/Split.lean` | 4,030 | Multiscale split reverse-growth `A(X^2) <= 512 D(X)^(5/2) A(X)^2` & same-horizon lower core |
| `CalibLean/Main.lean` | 605 | Final assembly of `main_sandwich`, `main_sandwich_with_witnesses`, `equal_exponents`, `ratio_polylog` |
| `CalibLean/AuditAxioms.lean` | 6 | `#print axioms` verification entrypoint |
