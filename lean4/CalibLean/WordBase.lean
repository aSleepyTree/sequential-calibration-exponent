import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.List
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite Word Laws, Strict Suffix Counts, and Geometric Counts

Purely finite combinatorial layer shared across `Counts`, `Flow`, `Lower`, `Upper`, and `Split`.
Contains ZERO `MeasureTheory` imports.
-/

open scoped Classical BigOperators

namespace CalibLean

/-- Words of length at most `m` over `Fin n`. -/
abbrev Word (n m : ℕ) : Type := { w : List (Fin n) // w.length ≤ m }

/-- Nonempty words of length at most `m` over `Fin n` (candidate prefixes). -/
abbrev NeWord (n m : ℕ) : Type := { h : List (Fin n) // 1 ≤ h.length ∧ h.length ≤ m }

noncomputable instance instFintypeWord (n m : ℕ) : Fintype (Word n m) := by
  let S : Finset (List (Fin n)) :=
    (Finset.range (m + 1)).biUnion fun k =>
      Finset.univ.image (fun f : Fin k → Fin n => List.ofFn f)
  let SW : Finset (Word n m) := S.subtype fun w => w.length ≤ m
  refine ⟨SW, fun ⟨w, hw⟩ => ?_⟩
  simp only [SW, Finset.mem_subtype, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, S]
  exact ⟨w.length, Nat.lt_succ_of_le hw, fun i => w.get i, List.ofFn_get w⟩

noncomputable instance instFintypeNeWord (n m : ℕ) : Fintype (NeWord n m) := by
  let S : Finset (Word n m) := Finset.univ.filter fun w => 1 ≤ w.1.length
  refine Fintype.ofEquiv S
    { toFun := fun ⟨⟨w, hle⟩, hmem⟩ => ⟨w, (Finset.mem_filter.mp hmem).2, hle⟩
      invFun := fun ⟨w, h1, hle⟩ => ⟨⟨w, hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- A finite probability distribution over words of length at most `m` on `Fin n`. -/
structure WordLaw (n m : ℕ) where
  prob : Word n m → ℝ
  nonneg : ∀ w, 0 ≤ prob w
  sum_eq_one : ∑ w : Word n m, prob w = 1

/-- Last symbol of a nonempty word. -/
def lastSym {n m : ℕ} (h : NeWord n m) : Fin n :=
  h.1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1))

/-- `h` is a prefix of `w` and every subsequent symbol in `w` is strictly greater than `lastSym h`. -/
def hasStrictRight {n m : ℕ} (h : NeWord n m) (w : Word n m) : Prop :=
  ∃ s : List (Fin n), w.1 = h.1 ++ s ∧ ∀ x ∈ s, lastSym h < x

/-- `h` is a prefix of `w` and every subsequent symbol in `w` is strictly less than `lastSym h`. -/
def hasStrictLeft {n m : ℕ} (h : NeWord n m) (w : Word n m) : Prop :=
  ∃ s : List (Fin n), w.1 = h.1 ++ s ∧ ∀ x ∈ s, x < lastSym h

/-- Joint probability that `h` occurs as prefix with strictly greater suffix. -/
noncomputable def rMass {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictRight h w), P.prob w

/-- Joint probability that `h` occurs as prefix with strictly smaller suffix. -/
noncomputable def lMass {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictLeft h w), P.prob w

/-- Probability that `h` occurs as a prefix of a word drawn from `P`. -/
noncomputable def prefMass {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n m => h.1 <+: w.1), P.prob w

/-- Expected length of a word drawn from `P`. -/
noncomputable def meanLen {n m : ℕ} (P : WordLaw n m) : ℝ :=
  ∑ w : Word n m, P.prob w * (w.1.length : ℝ)

/-- Strict suffix count objective `∑_h min(r(h), l(h))`. -/
noncomputable def strictCount {n m : ℕ} (P : WordLaw n m) : ℝ :=
  ∑ h : NeWord n m, min (rMass P h) (lMass P h)

/-- Geometric suffix count `G(P) = ∑_h √(r(h) l(h))`. -/
noncomputable def geomCount {n m : ℕ} (P : WordLaw n m) : ℝ :=
  ∑ h : NeWord n m, Real.sqrt (rMass P h * lMass P h)

/-- Maximum strict count `U(n, m) = sup_P strictCount P`. -/
noncomputable def UVal (n m : ℕ) : ℝ :=
  ⨆ P : WordLaw n m, strictCount P

/-- Alphabet reflection `c ↦ (n - 1) - c` on `Fin n`. -/
def reflectWord {n m : ℕ} (w : Word n m) : Word n m :=
  ⟨w.1.map Fin.rev, by simpa using w.2⟩

/-- Reflected word law reversing alphabet order. -/
noncomputable def reflectLaw {n m : ℕ} (P : WordLaw n m) : WordLaw n m where
  prob w := P.prob (reflectWord w)
  nonneg w := P.nonneg _
  sum_eq_one := by
    let e : Word n m ≃ Word n m :=
      { toFun := reflectWord
        invFun := reflectWord
        left_inv := fun ⟨w, hw⟩ => by ext; simp [reflectWord, List.map_map]
        right_inv := fun ⟨w, hw⟩ => by ext; simp [reflectWord, List.map_map] }
    simpa [e] using (Equiv.sum_comp e P.prob).trans P.sum_eq_one

lemma rMass_nonneg {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : 0 ≤ rMass P h :=
  Finset.sum_nonneg fun w _ => P.nonneg w

lemma lMass_nonneg {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : 0 ≤ lMass P h :=
  Finset.sum_nonneg fun w _ => P.nonneg w

lemma strictCount_le_geomCount {n m : ℕ} (P : WordLaw n m) :
    strictCount P ≤ geomCount P := by
  refine Finset.sum_le_sum fun h _ => ?_
  have hr := rMass_nonneg P h
  have hl := lMass_nonneg P h
  have hmin : 0 ≤ min (rMass P h) (lMass P h) := le_min hr hl
  rw [← Real.sqrt_sq hmin]
  apply Real.sqrt_le_sqrt
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin hr

end CalibLean
