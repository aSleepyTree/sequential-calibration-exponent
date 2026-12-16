import CalibLean.Defs
import CalibLean.WordBase
import CalibLean.MinimaxFlow
import CalibLean.FlowCore
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Quantitative Endpoint Lower Bound via Budget-Square-Root Splitting

This version of the Section 6 split sums the child age bands separately:
- `S1` (`AVal_bounds_and_limit`): `1 ≤ AVal X ≤ X ^ E` and `log (AVal X) / log X → E`.
- `S2` (`parent_geom_mean_length_bound`): `geomCount Q ≤ 6 * AVal X * √(meanLen Q / X)`.
- `S3` (`one_split_bound`): Eqs. 18–19 for a single split level and parent/child age pair.
- `S4` (`split_reverse_growth`): `AVal (X ^ 2) ≤ 512 * (D X) ^ (5 / 2) * (AVal X) ^ 2`.
- `S5` (`iterate_split_lower`): `X ^ E / (4096 * (D X) ^ (5 / 2)) ≤ AVal X`.
- `S6` (`geom_to_strict_dyadic`): `(geomCount P) ^ 2 / (128 * D X) ≤ UVal (n ^ 2) (m ^ 2)`.
- `S7_core` (`exists_dyadic_pair_for_lower`): quantitative lower-bound witness at every `T ≥ 16`.
-/

open scoped Classical BigOperators

namespace CalibLean

/-! ## Section 0: Basic `WordLaw`, `geomCount`, `D`, and `AVal` Infrastructure -/

/-- Valid dyadic alphabet and length-budget pairs `(n, m)` with `n = 2 ^ a`, `1 ≤ m`, `n ^ 2 * m ≤ X`. -/
abbrev DyadicPair (X : ℕ) : Type :=
  { p : ℕ × ℕ // (∃ a : ℕ, p.1 = 2 ^ a) ∧ 1 ≤ p.2 ∧ p.1 ^ 2 * p.2 ≤ X }

/-- Finite dyadic-alphabet maximum `A(X)` (Eq. 16). -/
noncomputable def AVal (X : ℕ) : ℝ :=
  ⨆ p : DyadicPair X, ⨆ P : WordLaw p.1.1 p.1.2, (p.1.1 : ℝ) * geomCount P

lemma geomCount_nonneg {n m : ℕ} (P : WordLaw n m) : 0 ≤ geomCount P :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma strictCount_nonneg {n m : ℕ} (P : WordLaw n m) : 0 ≤ strictCount P :=
  Finset.sum_nonneg fun h _ => le_min (rMass_nonneg P h) (lMass_nonneg P h)

lemma prefMass_nonneg {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : 0 ≤ prefMass P h :=
  Finset.sum_nonneg fun w _ => P.nonneg w

lemma rMass_le_prefMass {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) :
    rMass P h ≤ prefMass P h := by
  unfold rMass prefMass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
  intro w hw
  rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, _⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, hs.symm⟩⟩

lemma lMass_le_prefMass {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) :
    lMass P h ≤ prefMass P h := by
  unfold lMass prefMass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
  intro w hw
  rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, _⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, hs.symm⟩⟩

/-- Number of nonempty prefixes of `w : Word n m` equals `w.1.length`. -/
lemma card_neWord_prefix {n m : ℕ} (w : Word n m) :
    (Finset.univ.filter (fun h : NeWord n m => h.1 <+: w.1)).card = w.1.length := by
  rw [← Finset.card_range w.1.length]
  refine Finset.card_bij (fun (h : NeWord n m) _ => h.1.length - 1) ?_ ?_ ?_
  · intro h hh
    have hp := (Finset.mem_filter.mp hh).2
    have hlen := hp.length_le
    have hpos := h.2.1
    exact Finset.mem_range.mpr (by omega)
  · intro h₁ hh₁ h₂ hh₂ heq
    have hp₁ := (Finset.mem_filter.mp hh₁).2
    have hp₂ := (Finset.mem_filter.mp hh₂).2
    have hlen_eq : h₁.1.length = h₂.1.length := by
      have := h₁.2.1; have := h₂.2.1; omega
    rcases hp₁ with ⟨s₁, hs₁⟩
    rcases hp₂ with ⟨s₂, hs₂⟩
    have e1 : h₁.1 = w.1.take h₁.1.length := by rw [← hs₁, List.take_left]
    have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hs₂, List.take_left]
    exact Subtype.ext (by rw [e1, e2, hlen_eq])
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨⟨w.1.take (i + 1), ?_, ?_⟩, ?_, ?_⟩
    · simp [Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    · simp [Nat.min_eq_left (Nat.succ_le_of_lt hi)]
      exact (Nat.succ_le_of_lt hi).trans w.2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.take_prefix (i + 1) w.1⟩
    · simp [Nat.min_eq_left (Nat.succ_le_of_lt hi)]

/-- Sum of prefix masses over all nonempty prefixes equals expected word length. -/
lemma sum_prefMass_eq_meanLen {n m : ℕ} (P : WordLaw n m) :
    ∑ h : NeWord n m, prefMass P h = meanLen P := by
  unfold prefMass meanLen
  calc
    ∑ h : NeWord n m, ∑ w ∈ Finset.univ.filter (fun w : Word n m => h.1 <+: w.1), P.prob w
        = ∑ h : NeWord n m, ∑ w : Word n m, (if h.1 <+: w.1 then P.prob w else 0) := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_filter _ _
    _ = ∑ w : Word n m, ∑ h : NeWord n m, (if h.1 <+: w.1 then P.prob w else 0) := Finset.sum_comm
    _ = ∑ w : Word n m, P.prob w * ((Finset.univ.filter (fun h : NeWord n m => h.1 <+: w.1)).card : ℝ) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ w : Word n m, P.prob w * (w.1.length : ℝ) := by
          refine Finset.sum_congr rfl fun w _ => by rw [card_neWord_prefix]

/-- `geomCount P ≤ meanLen P`. -/
lemma geomCount_le_meanLen {n m : ℕ} (P : WordLaw n m) : geomCount P ≤ meanLen P := by
  rw [← sum_prefMass_eq_meanLen P]
  refine Finset.sum_le_sum fun h _ => ?_
  have hr := rMass_le_prefMass P h
  have hl := lMass_le_prefMass P h
  have hp := prefMass_nonneg P h
  rw [← Real.sqrt_sq hp, sq]
  exact Real.sqrt_le_sqrt (mul_le_mul hr hl (lMass_nonneg P h) hp)

lemma geomCount_le_budget {n m : ℕ} (P : WordLaw n m) : geomCount P ≤ (m : ℝ) :=
  (geomCount_le_meanLen P).trans (meanLen_le_bound P)

lemma strictCount_le_budget {n m : ℕ} (P : WordLaw n m) : strictCount P ≤ (m : ℝ) :=
  (strictCount_le_geomCount P).trans (geomCount_le_budget P)

/-- Trivial empty-word law (witnessing `Nonempty (WordLaw n m)` for all `n, m`). -/
noncomputable def emptyWordLaw (n m : ℕ) : WordLaw n m where
  prob w := if w.1 = [] then 1 else 0
  nonneg w := by split_ifs <;> norm_num
  sum_eq_one := by
    have huniq : ∀ w : Word n m, (w.1 = []) ↔ w = ⟨[], Nat.zero_le m⟩ := fun w => by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; rw [h]
    simp_rw [huniq]
    simp

instance instNonemptyWordLaw (n m : ℕ) : Nonempty (WordLaw n m) := ⟨emptyWordLaw n m⟩

/-- Deterministic singleton-word law `[⟨0, hn⟩]` for `1 ≤ n, 1 ≤ m`. -/
noncomputable def singletonLaw (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : WordLaw n m where
  prob w := if w.1 = [⟨0, hn⟩] then 1 else 0
  nonneg w := by split_ifs <;> norm_num
  sum_eq_one := by
    let w₀ : Word n m := ⟨[⟨0, hn⟩], by simpa using hm⟩
    have huniq : ∀ w : Word n m, (w.1 = [⟨0, hn⟩]) ↔ w = w₀ := fun w => by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; rw [h]
    simp_rw [huniq]
    simp

lemma rMass_singletonLaw_self {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    rMass (singletonLaw n m hn hm) ⟨[⟨0, hn⟩], le_rfl, hm⟩ = 1 := by
  let w₀ : Word n m := ⟨[⟨0, hn⟩], by simpa using hm⟩
  let h₀ : NeWord n m := ⟨[⟨0, hn⟩], le_rfl, hm⟩
  have hmem : w₀ ∈ Finset.univ.filter (fun w : Word n m => hasStrictRight h₀ w) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], by simp [w₀, h₀], by simp⟩
  unfold rMass singletonLaw
  dsimp only
  rw [Finset.sum_eq_single w₀]
  · simp [w₀]
  · intro w _ hne
    have : w.1 ≠ [⟨0, hn⟩] := fun h => hne (Subtype.ext h)
    simp [this]
  · intro hnot; exact absurd hmem hnot

lemma lMass_singletonLaw_self {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    lMass (singletonLaw n m hn hm) ⟨[⟨0, hn⟩], le_rfl, hm⟩ = 1 := by
  let w₀ : Word n m := ⟨[⟨0, hn⟩], by simpa using hm⟩
  let h₀ : NeWord n m := ⟨[⟨0, hn⟩], le_rfl, hm⟩
  have hmem : w₀ ∈ Finset.univ.filter (fun w : Word n m => hasStrictLeft h₀ w) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], by simp [w₀, h₀], by simp⟩
  unfold lMass singletonLaw
  dsimp only
  rw [Finset.sum_eq_single w₀]
  · simp [w₀]
  · intro w _ hne
    have : w.1 ≠ [⟨0, hn⟩] := fun h => hne (Subtype.ext h)
    simp [this]
  · intro hnot; exact absurd hmem hnot

lemma one_le_strictCount_singletonLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 ≤ strictCount (singletonLaw n m hn hm) := by
  let h₀ : NeWord n m := ⟨[⟨0, hn⟩], le_rfl, hm⟩
  have hle : min (rMass (singletonLaw n m hn hm) h₀) (lMass (singletonLaw n m hn hm) h₀) ≤
      strictCount (singletonLaw n m hn hm) :=
    Finset.single_le_sum (fun h _ => le_min (rMass_nonneg _ h) (lMass_nonneg _ h)) (Finset.mem_univ h₀)
  rw [rMass_singletonLaw_self, lMass_singletonLaw_self, min_self] at hle
  exact hle

lemma one_le_geomCount_singletonLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 ≤ geomCount (singletonLaw n m hn hm) :=
  (one_le_strictCount_singletonLaw hn hm).trans (strictCount_le_geomCount _)

lemma bddAbove_strictCount (n m : ℕ) :
    BddAbove (Set.range fun P : WordLaw n m => strictCount P) :=
  ⟨(m : ℝ), by rintro _ ⟨P, rfl⟩; exact strictCount_le_budget P⟩

lemma bddAbove_geomCount_scaled (n m : ℕ) :
    BddAbove (Set.range fun P : WordLaw n m => (n : ℝ) * geomCount P) :=
  ⟨(n : ℝ) * (m : ℝ), by
    rintro _ ⟨P, rfl⟩
    exact mul_le_mul_of_nonneg_left (geomCount_le_budget P) (Nat.cast_nonneg n)⟩

lemma bddAbove_AVal (X : ℕ) :
    BddAbove (Set.range fun p : DyadicPair X => ⨆ P : WordLaw p.1.1 p.1.2, (p.1.1 : ℝ) * geomCount P) := by
  refine ⟨(X : ℝ), ?_⟩
  rintro _ ⟨p, rfl⟩
  refine ciSup_le fun P => ?_
  have h1 : (p.1.1 : ℝ) * geomCount P ≤ (p.1.1 : ℝ) * (p.1.2 : ℝ) :=
    mul_le_mul_of_nonneg_left (geomCount_le_budget P) (Nat.cast_nonneg _)
  have h2 : p.1.1 * p.1.2 ≤ X := by
    rcases p.2.1 with ⟨a, ha⟩
    have hpos : 1 ≤ p.1.1 := by rw [ha]; exact Nat.one_le_two_pow
    have hsq : p.1.1 ≤ p.1.1 ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_right p.1.2 hsq).trans p.2.2.2
  exact h1.trans (by exact_mod_cast h2)

lemma le_UVal {n m : ℕ} (P : WordLaw n m) : strictCount P ≤ UVal n m :=
  le_ciSup (bddAbove_strictCount n m) P

lemma one_le_UVal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : 1 ≤ UVal n m :=
  (one_le_strictCount_singletonLaw hn hm).trans (le_UVal _)

lemma le_AVal {X a m : ℕ} (hm : 1 ≤ m) (hbud : (2 ^ a) ^ 2 * m ≤ X) (P : WordLaw (2 ^ a) m) :
    ((2 ^ a : ℕ) : ℝ) * geomCount P ≤ AVal X := by
  let p : DyadicPair X := ⟨(2 ^ a, m), ⟨a, rfl⟩, hm, hbud⟩
  have h1 : ((2 ^ a : ℕ) : ℝ) * geomCount P ≤ ⨆ Q : WordLaw p.1.1 p.1.2, (p.1.1 : ℝ) * geomCount Q :=
    le_ciSup (bddAbove_geomCount_scaled p.1.1 p.1.2) P
  exact h1.trans (le_ciSup (bddAbove_AVal X) p)

lemma nonempty_DyadicPair {X : ℕ} (hX : 1 ≤ X) : Nonempty (DyadicPair X) :=
  ⟨⟨(1, 1), ⟨0, rfl⟩, le_rfl, by simpa using hX⟩⟩

lemma one_le_AVal {X : ℕ} (hX : 1 ≤ X) : 1 ≤ AVal X := by
  have h := le_AVal (X := X) (a := 0) (m := 1) le_rfl (by simpa using hX) (singletonLaw 1 1 le_rfl le_rfl)
  have h1 := one_le_geomCount_singletonLaw (n := 1) (m := 1) le_rfl le_rfl
  simpa using h1.trans (by simpa using h)

lemma AVal_nonneg {X : ℕ} (hX : 1 ≤ X) : 0 ≤ AVal X :=
  le_trans zero_le_one (one_le_AVal hX)

lemma AVal_pos {X : ℕ} (hX : 1 ≤ X) : 0 < AVal X :=
  lt_of_lt_of_le zero_lt_one (one_le_AVal hX)

lemma sqrt_div_two_le_AVal {X : ℕ} (hX : 1 ≤ X) : Real.sqrt (X : ℝ) / 2 ≤ AVal X := by
  let s := Nat.sqrt X
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by simpa using hX)
  let a := Nat.log 2 s
  have hpow_le : 2 ^ a ≤ s := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : s < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) s
  have hbud : (2 ^ a) ^ 2 * 1 ≤ X := by
    have h1 : (2 ^ a) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hpow_le 2
    have h2 : s ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
    simpa using h1.trans h2
  have hA : ((2 ^ a : ℕ) : ℝ) ≤ AVal X := by
    have h1 := one_le_geomCount_singletonLaw (n := 2 ^ a) (m := 1) Nat.one_le_two_pow le_rfl
    have h2 := le_AVal (X := X) (a := a) (m := 1) le_rfl hbud
      (singletonLaw (2 ^ a) 1 Nat.one_le_two_pow le_rfl)
    have h3 : ((2 ^ a : ℕ) : ℝ) * 1 ≤ ((2 ^ a : ℕ) : ℝ) * geomCount (singletonLaw (2 ^ a) 1 Nat.one_le_two_pow le_rfl) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith
  have hX_lt : (X : ℝ) ≤ (2 * ((2 ^ a : ℕ) : ℝ)) ^ 2 := by
    have h1 : X < (s + 1) ^ 2 := Nat.lt_succ_sqrt' X
    have h2 : s + 1 ≤ 2 * 2 ^ a := by rw [pow_succ'] at hlt_pow; omega
    have h3 : (s + 1) ^ 2 ≤ (2 * 2 ^ a) ^ 2 := Nat.pow_le_pow_left h2 2
    have h4 : X ≤ (2 * 2 ^ a) ^ 2 := le_trans (Nat.le_of_lt h1) h3
    exact_mod_cast h4
  have hsqrt : Real.sqrt (X : ℝ) ≤ 2 * ((2 ^ a : ℕ) : ℝ) := by
    have hnn : 0 ≤ 2 * ((2 ^ a : ℕ) : ℝ) := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hX_lt
  linarith

/-- Order-preserving alphabet embedding `Fin n ↪ Fin n'` for `n ≤ n'`. -/
def embedWord {n n' m : ℕ} (hle : n ≤ n') (w : Word n m) : Word n' m :=
  ⟨w.1.map (Fin.castLE hle), by simpa using w.2⟩

def embedNeWord {n n' m : ℕ} (hle : n ≤ n') (h : NeWord n m) : NeWord n' m :=
  ⟨h.1.map (Fin.castLE hle), by simpa using h.2.1, by simpa using h.2.2⟩

lemma embedWord_injective {n n' m : ℕ} (hle : n ≤ n') :
    Function.Injective (embedWord (m := m) hle) := by
  intro w₁ w₂ heq
  apply Subtype.ext
  have hlist : w₁.1.map (Fin.castLE hle) = w₂.1.map (Fin.castLE hle) := congrArg Subtype.val heq
  exact List.map_injective_iff.mpr (Fin.castLE_injective hle) hlist

lemma embedNeWord_injective {n n' m : ℕ} (hle : n ≤ n') :
    Function.Injective (embedNeWord (m := m) hle) := by
  intro h₁ h₂ heq
  apply Subtype.ext
  have hlist : h₁.1.map (Fin.castLE hle) = h₂.1.map (Fin.castLE hle) := congrArg Subtype.val heq
  exact List.map_injective_iff.mpr (Fin.castLE_injective hle) hlist

/-- Pushforward of a `WordLaw n m` along an alphabet embedding `n ≤ n'`. -/
noncomputable def embedWordLaw {n n' m : ℕ} (hle : n ≤ n') (P : WordLaw n m) : WordLaw n' m where
  prob y := ∑ w ∈ Finset.univ.filter (fun w : Word n m => embedWord hle w = y), P.prob w
  nonneg _ := Finset.sum_nonneg fun w _ => P.nonneg w
  sum_eq_one := by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Word n m)))
      (t := (Finset.univ : Finset (Word n' m))) (g := embedWord hle) (f := P.prob)
      (fun _ _ => Finset.mem_univ _)
    simpa [hsum] using P.sum_eq_one

lemma rMass_le_rMass_embedWordLaw {n n' m : ℕ} (hle : n ≤ n') (P : WordLaw n m) (h : NeWord n m) :
    rMass P h ≤ rMass (embedWordLaw hle P) (embedNeWord hle h) := by
  unfold rMass embedWordLaw
  dsimp only
  have hfib :
      ∑ y ∈ Finset.univ.filter (fun y : Word n' m => hasStrictRight (embedNeWord hle h) y),
        ∑ w ∈ Finset.univ.filter (fun w : Word n m => embedWord hle w = y), P.prob w =
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictRight (embedNeWord hle h) (embedWord hle w)),
        P.prob w := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun w : Word n m => hasStrictRight (embedNeWord hle h) (embedWord hle w)))
      (t := Finset.univ.filter (fun y : Word n' m => hasStrictRight (embedNeWord hle h) y))
      (g := embedWord hle) (f := P.prob)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' => ⟨h' ▸ (Finset.mem_filter.mp hy).2, h'⟩, fun h' => h'.2⟩
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
  rw [hfib]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
  intro w hw
  rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, hgt⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.map (Fin.castLE hle), ?_, ?_⟩
  · simp [embedWord, embedNeWord, hs]
  · intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    have hlt : lastSym h < c := hgt c hc
    have hlast : lastSym (embedNeWord hle h) = Fin.castLE hle (lastSym h) := by
      simp [lastSym, embedNeWord, List.getLast_map]
    rw [hlast]
    exact hlt

lemma lMass_le_lMass_embedWordLaw {n n' m : ℕ} (hle : n ≤ n') (P : WordLaw n m) (h : NeWord n m) :
    lMass P h ≤ lMass (embedWordLaw hle P) (embedNeWord hle h) := by
  unfold lMass embedWordLaw
  dsimp only
  have hfib :
      ∑ y ∈ Finset.univ.filter (fun y : Word n' m => hasStrictLeft (embedNeWord hle h) y),
        ∑ w ∈ Finset.univ.filter (fun w : Word n m => embedWord hle w = y), P.prob w =
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictLeft (embedNeWord hle h) (embedWord hle w)),
        P.prob w := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun w : Word n m => hasStrictLeft (embedNeWord hle h) (embedWord hle w)))
      (t := Finset.univ.filter (fun y : Word n' m => hasStrictLeft (embedNeWord hle h) y))
      (g := embedWord hle) (f := P.prob)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' => ⟨h' ▸ (Finset.mem_filter.mp hy).2, h'⟩, fun h' => h'.2⟩
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
  rw [hfib]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
  intro w hw
  rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, hlt⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.map (Fin.castLE hle), ?_, ?_⟩
  · simp [embedWord, embedNeWord, hs]
  · intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    have hlt' : c < lastSym h := hlt c hc
    have hlast : lastSym (embedNeWord hle h) = Fin.castLE hle (lastSym h) := by
      simp [lastSym, embedNeWord, List.getLast_map]
    rw [hlast]
    exact hlt'

lemma geomCount_le_embedWordLaw {n n' m : ℕ} (hle : n ≤ n') (P : WordLaw n m) :
    geomCount P ≤ geomCount (embedWordLaw hle P) := by
  unfold geomCount
  calc
    ∑ h : NeWord n m, Real.sqrt (rMass P h * lMass P h)
        ≤ ∑ h : NeWord n m, Real.sqrt (rMass (embedWordLaw hle P) (embedNeWord hle h) *
            lMass (embedWordLaw hle P) (embedNeWord hle h)) := by
          refine Finset.sum_le_sum fun h _ => Real.sqrt_le_sqrt ?_
          exact mul_le_mul (rMass_le_rMass_embedWordLaw hle P h)
            (lMass_le_lMass_embedWordLaw hle P h) (lMass_nonneg P h)
            (rMass_nonneg (embedWordLaw hle P) (embedNeWord hle h))
    _ = ∑ g ∈ Finset.univ.image (embedNeWord hle),
          Real.sqrt (rMass (embedWordLaw hle P) g * lMass (embedWordLaw hle P) g) := by
          rw [Finset.sum_image (fun _ _ _ _ h => embedNeWord_injective hle h)]
    _ ≤ ∑ g : NeWord n' m,
          Real.sqrt (rMass (embedWordLaw hle P) g * lMass (embedWordLaw hle P) g) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Real.sqrt_nonneg _

/-- Basic inequalities for `D T = 1 + Nat.log 2 T`. -/
lemma one_le_D (T : ℕ) : 1 ≤ D T := by
  unfold D; omega

lemma D_pos (T : ℕ) : (0 : ℝ) < (D T : ℝ) :=
  Nat.cast_pos.mpr (one_le_D T)

lemma D_mono {X Y : ℕ} (h : X ≤ Y) : D X ≤ D Y :=
  Nat.add_le_add_left (Nat.log_mono_right h) 1

lemma lt_two_pow_D (X : ℕ) : X < 2 ^ D X := by
  unfold D
  rw [Nat.add_comm]
  exact Nat.lt_pow_succ_log_self (by decide) X

lemma D_pow_le {X k : ℕ} (hX : 1 ≤ X) (hk : 1 ≤ k) : D (X ^ k) ≤ k * D X := by
  have hlt : X ^ k < 2 ^ (k * D X) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (lt_two_pow_D X) (by omega)
  have hpos : 0 < X ^ k := Nat.pow_pos (by omega)
  have hlog : Nat.log 2 (X ^ k) < k * D X := by
    by_contra hge
    push Not at hge
    have h1 : 2 ^ (k * D X) ≤ 2 ^ Nat.log 2 (X ^ k) := Nat.pow_le_pow_right (by decide) hge
    have h2 : 2 ^ Nat.log 2 (X ^ k) ≤ X ^ k := Nat.pow_log_le_self 2 (by omega)
    omega
  change 1 + Nat.log 2 (X ^ k) ≤ k * D X
  omega

/-- Finite Cauchy-Schwarz in geometric-mean form:
    `∑ i ∈ s, √(a i * b i) ≤ √((∑ i ∈ s, a i) * (∑ i ∈ s, b i))`. -/
lemma sum_sqrt_mul_le_sqrt_mul_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, Real.sqrt (a i * b i) ≤ Real.sqrt ((∑ i ∈ s, a i) * (∑ i ∈ s, b i)) := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (a i * b i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hsum_nn]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  have hlhs : ∑ i ∈ s, Real.sqrt (a i * b i) = ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) :=
    Finset.sum_congr rfl fun i hi => Real.sqrt_mul (ha i hi) (b i)
  have ha_sq : ∑ i ∈ s, (Real.sqrt (a i)) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  have hb_sq : ∑ i ∈ s, (Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)
  rw [hlhs, ← ha_sq, ← hb_sq]
  exact hcs

/-- Cauchy-Schwarz for sum of square roots:
    `∑ i ∈ s, √(a i) ≤ √(s.card * ∑ i ∈ s, a i)`. -/
lemma sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, Real.sqrt (a i) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, a i) := by
  have h := sum_sqrt_mul_le_sqrt_mul_sum s (fun _ => (1 : ℝ)) a (fun _ _ => zero_le_one) ha
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- Cauchy-Schwarz for sum of squares:
    `(∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, (x i) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (x i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) x
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-! ## Section 1 (`S1`): Bounds and Asymptotic Limit of `AVal` (Eq. 16) -/

private lemma UVal_pow_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hU_supermult : ∀ n₁ m₁ n₂ m₂ : ℕ, 1 ≤ n₁ → 1 ≤ m₁ → 1 ≤ n₂ → 1 ≤ m₂ →
      UVal n₁ m₁ * UVal n₂ m₂ ≤ UVal (n₁ * n₂) (m₁ * m₂)) :
    ∀ d : ℕ, 1 ≤ d → (UVal n m) ^ d ≤ UVal (n ^ d) (m ^ d)
  | 0, hd => by omega
  | 1, _ => by simp
  | d + 2, _ => by
      have ih := UVal_pow_le hn hm hU_supermult (d + 1) (by omega)
      have hU_nn : 0 ≤ UVal n m := le_trans zero_le_one (one_le_UVal hn hm)
      calc
        (UVal n m) ^ (d + 2) = (UVal n m) ^ (d + 1) * UVal n m := pow_succ _ _
        _ ≤ UVal (n ^ (d + 1)) (m ^ (d + 1)) * UVal n m :=
              mul_le_mul_of_nonneg_right ih hU_nn
        _ ≤ UVal (n ^ (d + 1) * n) (m ^ (d + 1) * m) :=
              hU_supermult _ _ _ _ (Nat.one_le_pow _ _ hn) (Nat.one_le_pow _ _ hm) hn hm
        _ = UVal (n ^ (d + 2)) (m ^ (d + 2)) := rfl

/-- `S1` (Eq. 16): `1 ≤ AVal X ≤ X ^ E` for all `X ≥ 1`, and `log (AVal X) / log X → E`. -/
theorem AVal_bounds_and_limit {E : ℝ}
    (hE : (13 : ℝ) / 25 < E ∧ E ≤ 2 / 3)
    (hG : ∀ {n m : ℕ}, 1 ≤ n → ∀ P : WordLaw n m,
      geomCount P ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen P) ^ E)
    (hU_lim : ∀ ε > 0, ∃ n m : ℕ, 2 ≤ n ∧ 1 ≤ m ∧
      Real.log ((n : ℝ) * UVal n m) / Real.log ((n : ℝ) ^ 2 * m) > E - ε)
    (hU_supermult : ∀ n m n' m' : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ n' → 1 ≤ m' →
      UVal n m * UVal n' m' ≤ UVal (n * n') (m * m'))
    (_hU_mono : ∀ {n n' m m' : ℕ}, n ≤ n' → m ≤ m' → UVal n m ≤ UVal n' m') :
    (∀ X : ℕ, 1 ≤ X → 1 ≤ AVal X ∧ AVal X ≤ (X : ℝ) ^ E) ∧
    Filter.Tendsto (fun X : ℕ => Real.log (AVal X) / Real.log (X : ℝ)) Filter.atTop (nhds E) := by
  have hE0 : 0 < E := by linarith [hE.1]
  have hbounds : ∀ X : ℕ, 1 ≤ X → 1 ≤ AVal X ∧ AVal X ≤ (X : ℝ) ^ E := by
    intro X hX
    refine ⟨one_le_AVal hX, ?_⟩
    have : Nonempty (DyadicPair X) := nonempty_DyadicPair hX
    refine ciSup_le fun p => ciSup_le fun P => ?_
    rcases p.2.1 with ⟨a, ha⟩
    have hn_pos_nat : 1 ≤ p.1.1 := by rw [ha]; exact Nat.one_le_two_pow
    have hn_pos : (0 : ℝ) < (p.1.1 : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hmean_le : meanLen P ≤ (p.1.2 : ℝ) := meanLen_le_bound P
    have hbud : ((p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ)) ≤ (X : ℝ) := by exact_mod_cast p.2.2.2
    calc
      (p.1.1 : ℝ) * geomCount P
          ≤ (p.1.1 : ℝ) * ((p.1.1 : ℝ) ^ (2 * E - 1) * (meanLen P) ^ E) :=
            mul_le_mul_of_nonneg_left (hG hn_pos_nat P) (le_of_lt hn_pos)
      _ = (p.1.1 : ℝ) ^ (2 * E) * (meanLen P) ^ E := by
            rw [← mul_assoc]
            congr 1
            conv_lhs => arg 1; rw [← Real.rpow_one (p.1.1 : ℝ)]
            rw [← Real.rpow_add hn_pos]
            congr 1; ring
      _ ≤ (p.1.1 : ℝ) ^ (2 * E) * (p.1.2 : ℝ) ^ E := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hn_pos) _)
            exact Real.rpow_le_rpow (meanLen_nonneg P) hmean_le (le_of_lt hE0)
      _ = ((p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ)) ^ E := by
            rw [Real.mul_rpow (sq_nonneg _) (Nat.cast_nonneg _), ← Real.rpow_natCast,
              ← Real.rpow_mul (le_of_lt hn_pos)]
            simp [mul_comm]
      _ ≤ (X : ℝ) ^ E :=
            Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hbud (le_of_lt hE0)
  refine ⟨hbounds, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, m, hn2, hm1, hratio⟩ := hU_lim (ε / 2) (by linarith)
  have hn1 : 1 ≤ n := by omega
  set B : ℕ := n ^ 2 * m
  have hB_ge : 4 ≤ B := by
    have : 4 ≤ n ^ 2 := by nlinarith
    exact le_trans this (Nat.le_mul_of_pos_right _ hm1)
  have hB_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB_gt1
  set V : ℝ := (n : ℝ) * UVal n m
  have hV_ge : 2 ≤ V := by
    have hU1 : 1 ≤ UVal n m := one_le_UVal hn1 hm1
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hlogV_pos : 0 < Real.log V := Real.log_pos (by linarith)
  have hB_cast : (B : ℝ) = (n : ℝ) ^ 2 * (m : ℝ) := by simp [B]
  rw [← hB_cast] at hratio
  -- Choose `X₀` large enough so `(Real.log V / Real.log B) * (Real.log (4 * B) / Real.log X) < ε / 2`
  have hC_pos : 0 < Real.log (4 * (B : ℝ)) := Real.log_pos (by linarith)
  let M_real : ℝ := max (4 * (B : ℝ))
    (Real.exp (2 * (Real.log V / Real.log (B : ℝ)) * Real.log (4 * (B : ℝ)) / ε + 1))
  refine ⟨max 2 (Nat.ceil M_real), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := by omega
  have hXM : M_real ≤ (X : ℝ) :=
    le_trans (Nat.le_ceil M_real) (by exact_mod_cast (le_trans (le_max_right _ _) hX))
  have hX_ge_4B : 4 * B ≤ X := by
    have h1 : (4 * (B : ℝ)) ≤ (X : ℝ) := le_trans (le_max_left _ _) hXM
    exact_mod_cast h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  -- Upper bound: `log (AVal X) / log X ≤ E`
  have hupper : Real.log (AVal X) / Real.log (X : ℝ) ≤ E := by
    have hA_le := (hbounds X hX1).2
    have hA_pos := AVal_pos hX1
    have hlog_le : Real.log (AVal X) ≤ Real.log ((X : ℝ) ^ E) := Real.log_le_log hA_pos hA_le
    rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < X))] at hlog_le
    exact (div_le_iff₀ hlogX_pos).mpr hlog_le
  -- Lower bound via `d = Nat.log B (X / 4)`
  let d : ℕ := Nat.log B (X / 4)
  have hX4_ge : B ≤ X / 4 := by omega
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ Nat.log B (X / 4) := by
      have h1 : B ^ 1 ≤ X / 4 := by simpa using hX4_ge
      exact Nat.le_log_of_pow_le (by omega) h1
    exact this
  have hBd_le : 4 * B ^ d ≤ X := by
    have h1 : B ^ d ≤ X / 4 := Nat.pow_log_le_self B (by omega)
    omega
  have hX_le_4Bd1 : X ≤ 4 * B ^ (d + 1) := by
    have h1 : X / 4 < B ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) (X / 4)
    omega
  -- Show `V ^ d ≤ AVal X`
  have hVd_le_A : V ^ d ≤ AVal X := by
    let a : ℕ := 1 + Nat.log 2 (n ^ d)
    have hnd_pos : 1 ≤ n ^ d := Nat.one_le_pow d n hn1
    have hnd_le_pow : n ^ d ≤ 2 ^ a := by
      have : n ^ d < 2 ^ (Nat.log 2 (n ^ d) + 1) := Nat.lt_pow_succ_log_self (by decide) (n ^ d)
      rw [Nat.add_comm] at this
      exact Nat.le_of_lt this
    have hpow_le_2nd : 2 ^ a ≤ 2 * n ^ d := by
      have h1 : 2 ^ Nat.log 2 (n ^ d) ≤ n ^ d := Nat.pow_log_le_self 2 (by omega)
      change 2 ^ (1 + Nat.log 2 (n ^ d)) ≤ 2 * n ^ d
      rw [pow_add, pow_one]
      omega
    have hbud : (2 ^ a) ^ 2 * m ^ d ≤ X := by
      have h1 : (2 ^ a) ^ 2 ≤ 4 * (n ^ d) ^ 2 := by nlinarith
      have h2 : (2 ^ a) ^ 2 * m ^ d ≤ 4 * (n ^ d) ^ 2 * m ^ d := Nat.mul_le_mul_right _ h1
      have h3 : 4 * (n ^ d) ^ 2 * m ^ d = 4 * B ^ d := by
        simp only [B, mul_pow, ← pow_mul, mul_comm 2 d]
        ring
      omega
    have hU_le : ((n ^ d : ℕ) : ℝ) * UVal (n ^ d) (m ^ d) ≤ AVal X := by
      unfold UVal
      rw [Real.mul_iSup_of_nonneg (Nat.cast_nonneg _)]
      refine ciSup_le fun P => ?_
      have h1 : strictCount P ≤ geomCount (embedWordLaw hnd_le_pow P) :=
        (strictCount_le_geomCount P).trans (geomCount_le_embedWordLaw hnd_le_pow P)
      have h2 : ((n ^ d : ℕ) : ℝ) * strictCount P ≤
          ((2 ^ a : ℕ) : ℝ) * geomCount (embedWordLaw hnd_le_pow P) :=
        mul_le_mul (by exact_mod_cast hnd_le_pow) h1 (strictCount_nonneg P) (Nat.cast_nonneg _)
      exact h2.trans (le_AVal (Nat.one_le_pow d m hm1) hbud (embedWordLaw hnd_le_pow P))
    have hU_pow := UVal_pow_le hn1 hm1 hU_supermult d hd_pos
    calc
      V ^ d = (n : ℝ) ^ d * (UVal n m) ^ d := mul_pow _ _ _
      _ = ((n ^ d : ℕ) : ℝ) * (UVal n m) ^ d := by push_cast; rfl
      _ ≤ ((n ^ d : ℕ) : ℝ) * UVal (n ^ d) (m ^ d) :=
            mul_le_mul_of_nonneg_left hU_pow (Nat.cast_nonneg _)
      _ ≤ AVal X := hU_le
  -- Convert `V ^ d ≤ AVal X` and `X ≤ 4 * B ^ (d + 1)` to log lower bound
  have hlogA_ge : (d : ℝ) * Real.log V ≤ Real.log (AVal X) := by
    have h := Real.log_le_log (pow_pos (by linarith : 0 < V) d) hVd_le_A
    simpa [Real.log_pow] using h
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (4 * (B : ℝ)) + (d : ℝ) * Real.log (B : ℝ) := by
    have hX_le_r : (X : ℝ) ≤ (4 * (B : ℝ)) * (B : ℝ) ^ d := by
      have : (X : ℝ) ≤ ((4 * B ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hX_le_4Bd1
      push_cast [pow_succ'] at this
      linarith
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX_le_r
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    exact h
  have hd_ge : (Real.log (X : ℝ) - Real.log (4 * (B : ℝ))) / Real.log (B : ℝ) ≤ (d : ℝ) := by
    rw [div_le_iff₀ hlogB_pos]
    linarith
  have hlogX_big : 2 * (Real.log V / Real.log (B : ℝ)) * Real.log (4 * (B : ℝ)) / ε < Real.log (X : ℝ) := by
    have h1 : Real.exp (2 * (Real.log V / Real.log (B : ℝ)) * Real.log (4 * (B : ℝ)) / ε + 1) ≤ (X : ℝ) :=
      le_trans (le_max_right _ _) hXM
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have herr_lt : (Real.log V / Real.log (B : ℝ)) * (Real.log (4 * (B : ℝ)) / Real.log (X : ℝ)) < ε / 2 := by
    have hmul : (Real.log V / Real.log (B : ℝ)) * Real.log (4 * (B : ℝ)) < (ε / 2) * Real.log (X : ℝ) := by
      have h := (div_lt_iff₀ hε).mp (by linarith : 2 * (Real.log V / Real.log (B : ℝ)) * Real.log (4 * (B : ℝ)) / ε < Real.log (X : ℝ))
      linarith
    rw [mul_div_assoc', div_lt_iff₀ hlogX_pos]
    exact hmul
  have hlower : E - ε < Real.log (AVal X) / Real.log (X : ℝ) := by
    have hstep1 : (Real.log V / Real.log (B : ℝ)) * (1 - Real.log (4 * (B : ℝ)) / Real.log (X : ℝ)) ≤
        Real.log (AVal X) / Real.log (X : ℝ) := by
      have h1 : (Real.log (X : ℝ) - Real.log (4 * (B : ℝ))) / Real.log (B : ℝ) * Real.log V ≤
          Real.log (AVal X) :=
        (mul_le_mul_of_nonneg_right hd_ge (le_of_lt hlogV_pos)).trans hlogA_ge
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hlogX_pos)
      have heq : (Real.log (X : ℝ) - Real.log (4 * (B : ℝ))) / Real.log (B : ℝ) * Real.log V / Real.log (X : ℝ) =
          (Real.log V / Real.log (B : ℝ)) * (1 - Real.log (4 * (B : ℝ)) / Real.log (X : ℝ)) := by
        field_simp [hlogX_pos.ne', hlogB_pos.ne']
      rwa [heq] at h2
    have hstep2 : Real.log V / Real.log (B : ℝ) - ε / 2 <
        (Real.log V / Real.log (B : ℝ)) * (1 - Real.log (4 * (B : ℝ)) / Real.log (X : ℝ)) := by
      have : (Real.log V / Real.log (B : ℝ)) * (1 - Real.log (4 * (B : ℝ)) / Real.log (X : ℝ)) =
          Real.log V / Real.log (B : ℝ) - (Real.log V / Real.log (B : ℝ)) * (Real.log (4 * (B : ℝ)) / Real.log (X : ℝ)) := by
        ring
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Section 2 (`S2`): Parent Geometric Count via Mean Length -/

/-- Extract block `b` of length at most `k` from a word `w`. -/
def blockSlice {p M : ℕ} (k b : ℕ) (w : Word p M) : Word p k :=
  ⟨(w.1.drop (b * k)).take k, by simp⟩

/-- Conditional law on `Word p k` given that block `b` is nonempty (when `prob_nonempty > 0`). -/
private lemma geomCount_blockSlice_le {p M k b X p' : ℕ} (hk : 1 ≤ k) (hp_le : p ≤ p')
    (hp'_dyadic : ∃ a' : ℕ, p' = 2 ^ a') (hbud : p' ^ 2 * k ≤ X) (Q : WordLaw p M) :
    geomCount (pushforwardLaw (blockSlice k b) Q) ≤
      (∑ w ∈ Finset.univ.filter (fun w : Word p M => b * k < w.1.length), Q.prob w) *
        (AVal X / (p' : ℝ)) := by
  set Qb := pushforwardLaw (blockSlice k b) Q
  set pb : ℝ := ∑ w ∈ Finset.univ.filter (fun w : Word p M => b * k < w.1.length), Q.prob w
  have hpb_nn : 0 ≤ pb := Finset.sum_nonneg fun w _ => Q.nonneg w
  have hp'_pos : (0 : ℝ) < (p' : ℝ) := by
    rcases hp'_dyadic with ⟨a', rfl⟩
    exact Nat.cast_pos.mpr Nat.one_le_two_pow
  -- Show `∑_{u ≠ []} Qb.prob u = pb`
  have hsum_ne : ∑ u ∈ Finset.univ.filter (fun u : Word p k => u.1 ≠ []), Qb.prob u = pb := by
    unfold Qb pushforwardLaw pb
    dsimp only
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun w : Word p M => b * k < w.1.length))
      (t := Finset.univ.filter (fun u : Word p k => u.1 ≠ []))
      (g := blockSlice k b) (f := Q.prob)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hu_ne : u.1 ≠ [] := (Finset.mem_filter.mp hu).2
      constructor
      · intro h
        refine ⟨?_, h⟩
        have hlen : 0 < ((w.1.drop (b * k)).take k).length := by
          have : (blockSlice k b w).1 ≠ [] := h ▸ hu_ne
          exact List.length_pos_of_ne_nil this
        simp only [List.length_take, List.length_drop] at hlen
        omega
      · intro h; exact h.2
    · intro w hw
      have hlt : b * k < w.1.length := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply List.ne_nil_of_length_pos
      simp only [blockSlice, List.length_take, List.length_drop]
      omega
  by_cases hpb0 : pb = 0
  · -- If `pb = 0`, every nonempty `u` has `Qb.prob u = 0`, so `geomCount Qb = 0`
    have hzero : ∀ u : Word p k, u.1 ≠ [] → Qb.prob u = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => Qb.nonneg u)).mp (hsum_ne.trans hpb0)
      intro u hu
      exact hall u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    have hg0 : geomCount Qb = 0 := by
      unfold geomCount
      refine Finset.sum_eq_zero fun g _ => ?_
      have hr0 : rMass Qb g = 0 := by
        unfold rMass
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, _⟩
        apply hzero u
        intro hnil
        rw [hnil] at hs
        have hgnil := (List.append_eq_nil_iff.mp hs.symm).1
        have hlen : g.1.length = 0 := by rw [hgnil]; rfl
        have := g.2.1; omega
      rw [hr0, zero_mul, Real.sqrt_zero]
    rw [hg0, hpb0, zero_mul]
  · have hpb_pos : 0 < pb := lt_of_le_of_ne hpb_nn (Ne.symm hpb0)
    -- Construct conditional law `Qcond : WordLaw p k`
    let Qcond : WordLaw p k :=
      { prob := fun u => if u.1 = [] then 0 else Qb.prob u / pb
        nonneg := fun u => by split_ifs; exact le_rfl; exact div_nonneg (Qb.nonneg u) (le_of_lt hpb_pos)
        sum_eq_one := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Word p k => u.1 = [])]
          have h1 : ∑ u ∈ Finset.univ.filter (fun u : Word p k => u.1 = []),
              (if u.1 = [] then (0 : ℝ) else Qb.prob u / pb) = 0 := by
            refine Finset.sum_eq_zero fun u hu => by simp [(Finset.mem_filter.mp hu).2]
          have h2 : ∑ u ∈ Finset.univ.filter (fun u : Word p k => ¬ u.1 = []),
              (if u.1 = [] then (0 : ℝ) else Qb.prob u / pb) = 1 := by
            calc
              ∑ u ∈ Finset.univ.filter (fun u : Word p k => u.1 ≠ []),
                  (if u.1 = [] then (0 : ℝ) else Qb.prob u / pb)
                  = ∑ u ∈ Finset.univ.filter (fun u : Word p k => u.1 ≠ []), (Qb.prob u / pb) :=
                    Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_filter.mp hu).2]
              _ = (∑ u ∈ Finset.univ.filter (fun u : Word p k => u.1 ≠ []), Qb.prob u) / pb :=
                    (Finset.sum_div _ _ _).symm
              _ = 1 := by rw [hsum_ne, div_self (ne_of_gt hpb_pos)]
          linarith }
    have hr_eq : ∀ g : NeWord p k, rMass Qcond g = rMass Qb g / pb := by
      intro g
      unfold rMass
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => ?_
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, _⟩
      have hu_ne : u.1 ≠ [] := by
        intro hnil; rw [hnil] at hs
        have hgnil := (List.append_eq_nil_iff.mp hs.symm).1
        have hlen : g.1.length = 0 := by rw [hgnil]; rfl
        have := g.2.1; omega
      simp [Qcond, hu_ne]
    have hl_eq : ∀ g : NeWord p k, lMass Qcond g = lMass Qb g / pb := by
      intro g
      unfold lMass
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => ?_
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, _⟩
      have hu_ne : u.1 ≠ [] := by
        intro hnil; rw [hnil] at hs
        have hgnil := (List.append_eq_nil_iff.mp hs.symm).1
        have hlen : g.1.length = 0 := by rw [hgnil]; rfl
        have := g.2.1; omega
      simp [Qcond, hu_ne]
    have hgeom_eq : geomCount Qb = pb * geomCount Qcond := by
      unfold geomCount
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hr_eq g, hl_eq g]
      have hdiv : rMass Qb g / pb * (lMass Qb g / pb) = (rMass Qb g * lMass Qb g) / pb ^ 2 := by ring
      rw [hdiv, Real.sqrt_div (mul_nonneg (rMass_nonneg Qb g) (lMass_nonneg Qb g)),
        Real.sqrt_sq (le_of_lt hpb_pos), mul_div_cancel₀ _ (ne_of_gt hpb_pos)]
    have hQcond_le : geomCount Qcond ≤ AVal X / (p' : ℝ) := by
      rw [le_div_iff₀' hp'_pos]
      rcases hp'_dyadic with ⟨a', rfl⟩
      have h1 := geomCount_le_embedWordLaw hp_le Qcond
      have h2 := le_AVal hk hbud (embedWordLaw hp_le Qcond)
      exact (mul_le_mul_of_nonneg_left h1 (le_of_lt hp'_pos)).trans h2
    rw [hgeom_eq]
    exact mul_le_mul_of_nonneg_left hQcond_le (le_of_lt hpb_pos)

/-- Block decomposition upper bound on `geomCount Q` into blocks of length `k`. -/
private lemma geomCount_le_sum_blocks {p M k : ℕ} (hk : 1 ≤ k) (Q : WordLaw p M) :
    geomCount Q ≤ ∑ b ∈ Finset.range (M / k + 1), geomCount (pushforwardLaw (blockSlice k b) Q) := by
  let Bmax := M / k + 1
  -- Partition `h : NeWord p M` by block index `b(h) = (h.1.length - 1) / k`
  have hpart_b :
      geomCount Q = ∑ b ∈ Finset.range Bmax,
        ∑ h ∈ Finset.univ.filter (fun h : NeWord p M => (h.1.length - 1) / k = b),
          Real.sqrt (rMass Q h * lMass Q h) := by
    unfold geomCount
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range Bmax)
      (g := fun h : NeWord p M => (h.1.length - 1) / k)]
    intro h _
    rw [Finset.mem_range]
    have h1 : (h.1.length - 1) / k ≤ M / k := Nat.div_le_div_right (by have := h.2.2; omega)
    omega
  rw [hpart_b]
  refine Finset.sum_le_sum fun b _ => ?_
  let H_b := Finset.univ.filter (fun h : NeWord p M => (h.1.length - 1) / k = b)
  let Qb := pushforwardLaw (blockSlice k b) Q
  -- Map each `h ∈ H_b` to its nonempty block suffix `u(h) = h.1.drop (b * k) : NeWord p k`
  have hu_valid : ∀ h ∈ H_b, 1 ≤ (h.1.drop (b * k)).length ∧ (h.1.drop (b * k)).length ≤ k := by
    intro h hh
    have hb : (h.1.length - 1) / k = b := (Finset.mem_filter.mp hh).2
    have h1 : b * k ≤ h.1.length - 1 := by rw [← hb]; exact Nat.div_mul_le_self _ _
    have h2 : h.1.length - 1 < b * k + k := by
      have := Nat.lt_div_mul_add (a := h.1.length - 1) (b := k) (by omega)
      rw [hb] at this
      exact this
    have hpos := h.2.1
    simp only [List.length_drop]
    omega
  let mkU : NeWord p M → NeWord p k := fun h =>
    if hm : h ∈ H_b then ⟨h.1.drop (b * k), hu_valid h hm⟩
    else ⟨h.1.take 1, by simp [h.2.1], by simp [hk]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := H_b) (t := Finset.univ) (g := mkU)
    (fun _ _ => Finset.mem_univ _)]
  unfold geomCount
  refine Finset.sum_le_sum fun u _ => ?_
  let S_u := H_b.filter (fun h => mkU h = u)
  -- Check that `h ∈ S_u` fixes `h.1.length = b * k + u.1.length`
  have hlen_u : ∀ h ∈ S_u, h.1.length = b * k + u.1.length := by
    intro h hh
    have hm := Finset.mem_filter.mp hh
    have hu_eq : h.1.drop (b * k) = u.1 := by
      have := hm.2
      simp only [mkU, hm.1, ↓reduceDIte] at this
      exact congrArg Subtype.val this
    have hb : (h.1.length - 1) / k = b := (Finset.mem_filter.mp hm.1).2
    have h1 : b * k ≤ h.1.length - 1 := by rw [← hb]; exact Nat.div_mul_le_self _ _
    have hpos := h.2.1
    have hlen := congrArg List.length hu_eq
    simp only [List.length_drop] at hlen
    omega
  -- Check disjointness of prefix events across `h ∈ S_u`
  have hdisj : ∀ h₁ ∈ S_u, ∀ h₂ ∈ S_u, h₁ ≠ h₂ →
      ∀ w : Word p M, ¬ (h₁.1 <+: w.1 ∧ h₂.1 <+: w.1) := by
    intro h₁ hh₁ h₂ hh₂ hne w ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
    have hl := (hlen_u h₁ hh₁).trans (hlen_u h₂ hh₂).symm
    have e1 : h₁.1 = w.1.take h₁.1.length := by rw [← hs₁, List.take_left]
    have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hs₂, List.take_left]
    exact hne (Subtype.ext (by rw [e1, e2, hl]))
  -- Check `lastSym u = lastSym h` for `h ∈ S_u`
  have hlast_u : ∀ h ∈ S_u, lastSym u = lastSym h := by
    intro h hh
    have hm := Finset.mem_filter.mp hh
    have hu_eq : h.1.drop (b * k) = u.1 := by
      have := hm.2
      simp only [mkU, hm.1, ↓reduceDIte] at this
      exact congrArg Subtype.val this
    have hu_ne : u.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one u.2.1)
    have hdrop_ne : h.1.drop (b * k) ≠ [] := hu_eq ▸ hu_ne
    change u.1.getLast hu_ne = h.1.getLast _
    have h1 : u.1.getLast hu_ne = (h.1.drop (b * k)).getLast hdrop_ne := by
      congr 1; exact hu_eq.symm
    exact h1.trans (List.getLast_drop hdrop_ne)
  -- `∑ h ∈ S_u, rMass Q h ≤ rMass Qb u`
  have hR_le : ∑ h ∈ S_u, rMass Q h ≤ rMass Qb u := by
    rw [rMass_pushforwardLaw]
    unfold rMass
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => Q.nonneg w)
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwr⟩
      rcases (Finset.mem_filter.mp hwr).2 with ⟨s, hs, hgt⟩
      have hm := Finset.mem_filter.mp hh
      have hu_eq : h.1.drop (b * k) = u.1 := by
        have := hm.2
        simp only [mkU, hm.1, ↓reduceDIte] at this
        exact congrArg Subtype.val this
      have hlen_h := hlen_u h hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.take (k - u.1.length), ?_, ?_⟩
      · dsimp only [blockSlice]
        rw [hs, List.drop_append_of_le_length (by omega), hu_eq, List.take_append]
        rw [List.take_of_length_le u.2.2]
      · intro x hx
        rw [hlast_u h hh]
        exact hgt x (List.mem_of_mem_take hx)
    · intro h₁ hh₁ h₂ hh₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases (Finset.mem_filter.mp hw₁).2 with ⟨s₁, hs₁, _⟩
      rcases (Finset.mem_filter.mp hw₂).2 with ⟨s₂, hs₂, _⟩
      exact hdisj h₁ hh₁ h₂ hh₂ hne w ⟨⟨s₁, hs₁.symm⟩, ⟨s₂, hs₂.symm⟩⟩
  -- `∑ h ∈ S_u, lMass Q h ≤ lMass Qb u`
  have hL_le : ∑ h ∈ S_u, lMass Q h ≤ lMass Qb u := by
    rw [lMass_pushforwardLaw]
    unfold lMass
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => Q.nonneg w)
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwl⟩
      rcases (Finset.mem_filter.mp hwl).2 with ⟨s, hs, hlt⟩
      have hm := Finset.mem_filter.mp hh
      have hu_eq : h.1.drop (b * k) = u.1 := by
        have := hm.2
        simp only [mkU, hm.1, ↓reduceDIte] at this
        exact congrArg Subtype.val this
      have hlen_h := hlen_u h hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.take (k - u.1.length), ?_, ?_⟩
      · dsimp only [blockSlice]
        rw [hs, List.drop_append_of_le_length (by omega), hu_eq, List.take_append]
        rw [List.take_of_length_le u.2.2]
      · intro x hx
        rw [hlast_u h hh]
        exact hlt x (List.mem_of_mem_take hx)
    · intro h₁ hh₁ h₂ hh₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases (Finset.mem_filter.mp hw₁).2 with ⟨s₁, hs₁, _⟩
      rcases (Finset.mem_filter.mp hw₂).2 with ⟨s₂, hs₂, _⟩
      exact hdisj h₁ hh₁ h₂ hh₂ hne w ⟨⟨s₁, hs₁.symm⟩, ⟨s₂, hs₂.symm⟩⟩
  calc
    ∑ h ∈ S_u, Real.sqrt (rMass Q h * lMass Q h)
        ≤ Real.sqrt ((∑ h ∈ S_u, rMass Q h) * (∑ h ∈ S_u, lMass Q h)) :=
          sum_sqrt_mul_le_sqrt_mul_sum S_u (rMass Q) (lMass Q)
            (fun h _ => rMass_nonneg Q h) (fun h _ => lMass_nonneg Q h)
    _ ≤ Real.sqrt (rMass Qb u * lMass Qb u) :=
          Real.sqrt_le_sqrt (mul_le_mul hR_le hL_le
            (Finset.sum_nonneg fun h _ => lMass_nonneg Q h) (rMass_nonneg Qb u))

/-- Auxiliary version of `S2` with free parameters `p, M` to avoid dependent type unfolding. -/
private lemma parent_geom_mean_length_bound_aux {X j p M : ℕ} (hX : 1 ≤ X)
    (hp : p = 2 ^ j) (hM : M ≤ X / p ^ 2) (Q : WordLaw p M) :
    geomCount Q ≤ 6 * AVal X * Real.sqrt (meanLen Q / (X : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hμ_nn : 0 ≤ meanLen Q := meanLen_nonneg Q
  by_cases hμ0 : meanLen Q = 0
  · have hg0 : geomCount Q ≤ 0 := (geomCount_le_meanLen Q).trans (le_of_eq hμ0)
    have hrhs : 0 ≤ 6 * AVal X * Real.sqrt (meanLen Q / (X : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (AVal_nonneg hX)) (Real.sqrt_nonneg _)
    exact hg0.trans hrhs
  · have hμ_pos : 0 < meanLen Q := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    by_cases hμ1 : meanLen Q < 1
    · -- Case `0 < meanLen Q < 1`: `geomCount Q ≤ meanLen Q < √(meanLen Q)` and `AVal X ≥ √X / 2`
      have hA_ge : Real.sqrt (X : ℝ) / 2 ≤ AVal X := sqrt_div_two_le_AVal hX
      have hμ_le_sqrt : meanLen Q ≤ Real.sqrt (meanLen Q) := by
        conv_lhs => rw [← Real.sqrt_sq hμ_nn]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hsqrt_div : Real.sqrt (meanLen Q / (X : ℝ)) = Real.sqrt (meanLen Q) / Real.sqrt (X : ℝ) :=
        Real.sqrt_div hμ_nn (X : ℝ)
      have hsqrtX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
      calc
        geomCount Q ≤ meanLen Q := geomCount_le_meanLen Q
        _ ≤ Real.sqrt (meanLen Q) := hμ_le_sqrt
        _ ≤ 3 * Real.sqrt (meanLen Q) := by linarith [Real.sqrt_nonneg (meanLen Q)]
        _ = 6 * (Real.sqrt (X : ℝ) / 2) * (Real.sqrt (meanLen Q) / Real.sqrt (X : ℝ)) := by
              field_simp [hsqrtX_pos.ne']; ring
        _ ≤ 6 * AVal X * (Real.sqrt (meanLen Q) / Real.sqrt (X : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsqrtX_pos))
              linarith
        _ = 6 * AVal X * Real.sqrt (meanLen Q / (X : ℝ)) := by rw [hsqrt_div]
    · -- Case `1 ≤ meanLen Q`: block length `k = ⌈meanLen Q⌉₊`, dyadic `p' ≤ √(X / k)`
      push Not at hμ1
      let k : ℕ := Nat.ceil (meanLen Q)
      have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have : meanLen Q ≤ 0 := Nat.ceil_eq_zero.mp h0
        linarith)
      have hμ_le_k : meanLen Q ≤ (k : ℝ) := Nat.le_ceil (meanLen Q)
      have hk_lt_2μ : (k : ℝ) < 2 * meanLen Q := by
        have hlt : (k : ℝ) < meanLen Q + 1 := Nat.ceil_lt_add_one hμ_nn
        linarith
      have hk_le_M : k ≤ M := Nat.ceil_le.mpr (meanLen_le_bound Q)
      have hp2k_le_X : p ^ 2 * k ≤ X :=
        (Nat.mul_le_mul_left (p ^ 2) (hk_le_M.trans hM)).trans (Nat.mul_div_le X (p ^ 2))
      have hp2_le_Xk : p ^ 2 ≤ X / k :=
        (Nat.le_div_iff_mul_le (by omega)).mpr hp2k_le_X
      let s : ℕ := Nat.sqrt (X / k)
      have hp_le_s : p ≤ s := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le_Xk)
      have hp_pos1 : 1 ≤ p := by rw [hp]; exact Nat.one_le_two_pow
      have hs_pos : 1 ≤ s := le_trans hp_pos1 hp_le_s
      let a' : ℕ := Nat.log 2 s
      let p' : ℕ := 2 ^ a'
      have hp_le_p' : p ≤ p' := by
        rw [hp]
        have hj_le : j ≤ a' := Nat.le_log_of_pow_le (by decide) (by rwa [← hp])
        exact Nat.pow_le_pow_right (by decide) hj_le
      have hp'2k_le_X : p' ^ 2 * k ≤ X := by
        have h1 : p' ≤ s := Nat.pow_log_le_self 2 (by omega)
        have h2 : p' ^ 2 ≤ X / k :=
          (Nat.pow_le_pow_left h1 2).trans (by simpa [sq] using Nat.sqrt_le (X / k))
        exact (Nat.mul_le_mul_right k h2).trans (Nat.div_mul_le_self X k)
      have hp'_pos : (0 : ℝ) < (p' : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
      -- Lower bound `X / k ≤ 4 * p' ^ 2`
      have hXk_lt_4p'2 : (X : ℝ) / (k : ℝ) ≤ 4 * (p' : ℝ) ^ 2 := by
        have h1 : X < k * (X / k + 1) := Nat.lt_mul_div_succ X (by omega)
        have h2 : X / k < (s + 1) ^ 2 := Nat.lt_succ_sqrt' (X / k)
        have h3 : X / k + 1 ≤ (s + 1) ^ 2 := h2
        have h4 : s < 2 * p' := by
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
          simpa [p', a', pow_succ'] using this
        have h5 : (s + 1) ^ 2 ≤ 4 * p' ^ 2 := by nlinarith
        have h6 : X ≤ k * (4 * p' ^ 2) := by
          have : X ≤ k * (s + 1) ^ 2 := le_trans (Nat.le_of_lt h1) (Nat.mul_le_mul_left k h3)
          exact this.trans (Nat.mul_le_mul_left k h5)
        have h6r : (X : ℝ) ≤ (k : ℝ) * (4 * (p' : ℝ) ^ 2) := by exact_mod_cast h6
        rw [div_le_iff₀ (Nat.cast_pos.mpr hk_ge1)]
        linarith
      -- Expected number of nonempty blocks is at most `1 + meanLen Q / k ≤ 2`
      have hsum_pb :
          ∑ b ∈ Finset.range (M / k + 1),
            (∑ w ∈ Finset.univ.filter (fun w : Word p M => b * k < w.1.length), Q.prob w) ≤ 2 := by
        have hswap :
            ∑ b ∈ Finset.range (M / k + 1),
              (∑ w ∈ Finset.univ.filter (fun w : Word p M => b * k < w.1.length), Q.prob w) =
            ∑ w : Word p M, Q.prob w *
              (((Finset.range (M / k + 1)).filter (fun b => b * k < w.1.length)).card : ℝ) := by
          calc
            ∑ b ∈ Finset.range (M / k + 1),
                ∑ w ∈ Finset.univ.filter (fun w : Word p M => b * k < w.1.length), Q.prob w
                = ∑ b ∈ Finset.range (M / k + 1),
                    ∑ w : Word p M, (if b * k < w.1.length then Q.prob w else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
            _ = ∑ w : Word p M,
                  ∑ b ∈ Finset.range (M / k + 1), (if b * k < w.1.length then Q.prob w else 0) :=
                  Finset.sum_comm
            _ = ∑ w : Word p M, Q.prob w *
                  (((Finset.range (M / k + 1)).filter (fun b => b * k < w.1.length)).card : ℝ) := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hswap]
        have hcard_le : ∀ w : Word p M,
            (((Finset.range (M / k + 1)).filter (fun b => b * k < w.1.length)).card : ℝ) ≤
              1 + (w.1.length : ℝ) / (k : ℝ) := by
          intro w
          by_cases hw0 : w.1.length = 0
          · have hemp : (Finset.range (M / k + 1)).filter (fun b => b * k < w.1.length) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro b hb; simp [hw0] at hb
            rw [hemp]; simp; positivity
          · have hsub : (Finset.range (M / k + 1)).filter (fun b => b * k < w.1.length) ⊆
                Finset.range ((w.1.length - 1) / k + 1) := by
              intro b hb
              have hlt : b * k < w.1.length := (Finset.mem_filter.mp hb).2
              rw [Finset.mem_range]
              have : b * k ≤ w.1.length - 1 := by omega
              have hdiv : b ≤ (w.1.length - 1) / k := (Nat.le_div_iff_mul_le (by omega)).mpr this
              omega
            have hc : ((Finset.range (M / k + 1)).filter (fun b => b * k < w.1.length)).card ≤
                (w.1.length - 1) / k + 1 :=
              (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
            have hdiv_r : (((w.1.length - 1) / k : ℕ) : ℝ) ≤ (w.1.length : ℝ) / (k : ℝ) := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr hk_ge1)]
              have hmul : ((w.1.length - 1) / k) * k ≤ w.1.length :=
                (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
              exact_mod_cast hmul
            have hcr : (((Finset.range (M / k + 1)).filter (fun b => b * k < w.1.length)).card : ℝ) ≤
                (((w.1.length - 1) / k : ℕ) : ℝ) + 1 := by exact_mod_cast hc
            linarith
        calc
          ∑ w : Word p M, Q.prob w *
              (((Finset.range (M / k + 1)).filter (fun b => b * k < w.1.length)).card : ℝ)
              ≤ ∑ w : Word p M, Q.prob w * (1 + (w.1.length : ℝ) / (k : ℝ)) :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hcard_le w) (Q.nonneg w)
          _ = (∑ w : Word p M, Q.prob w) + (∑ w : Word p M, Q.prob w * (w.1.length : ℝ)) / (k : ℝ) := by
                simp_rw [mul_add, mul_one, mul_div_assoc', Finset.sum_add_distrib, ← Finset.sum_div]
          _ = 1 + meanLen Q / (k : ℝ) := by rw [Q.sum_eq_one]; rfl
          _ ≤ 2 := by
                have : meanLen Q / (k : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk_ge1)).mpr hμ_le_k
                linarith
      -- Combine block bound with `2 / p' ≤ 6 * √(meanLen Q / X)`
      have hgeom_le : geomCount Q ≤ 2 * (AVal X / (p' : ℝ)) := by
        calc
          geomCount Q
              ≤ ∑ b ∈ Finset.range (M / k + 1), geomCount (pushforwardLaw (blockSlice k b) Q) :=
                geomCount_le_sum_blocks hk_ge1 Q
          _ ≤ ∑ b ∈ Finset.range (M / k + 1),
                (∑ w ∈ Finset.univ.filter (fun w : Word p M => b * k < w.1.length), Q.prob w) *
                  (AVal X / (p' : ℝ)) :=
                Finset.sum_le_sum fun b _ =>
                  geomCount_blockSlice_le hk_ge1 hp_le_p' ⟨a', rfl⟩ hp'2k_le_X Q
          _ = (∑ b ∈ Finset.range (M / k + 1),
                ∑ w ∈ Finset.univ.filter (fun w : Word p M => b * k < w.1.length), Q.prob w) *
                  (AVal X / (p' : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ 2 * (AVal X / (p' : ℝ)) :=
                mul_le_mul_of_nonneg_right hsum_pb (div_nonneg (AVal_nonneg hX) (le_of_lt hp'_pos))
      have hconst : 2 / (p' : ℝ) ≤ 6 * Real.sqrt (meanLen Q / (X : ℝ)) := by
        have hsq : (2 / (p' : ℝ)) ^ 2 ≤ (6 * Real.sqrt (meanLen Q / (X : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hμ_nn (le_of_lt hX_pos)), div_pow]
          have h1 : (X : ℝ) / (2 * meanLen Q) ≤ 4 * (p' : ℝ) ^ 2 := by
            have hdiv : (X : ℝ) / (2 * meanLen Q) ≤ (X : ℝ) / (k : ℝ) :=
              div_le_div_of_nonneg_left (le_of_lt hX_pos) (Nat.cast_pos.mpr hk_ge1) (le_of_lt hk_lt_2μ)
            exact hdiv.trans hXk_lt_4p'2
          have h2 : (X : ℝ) ≤ 8 * meanLen Q * (p' : ℝ) ^ 2 := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * meanLen Q)).mp h1
            linarith
          rw [div_le_iff₀ (sq_pos_of_pos hp'_pos)]
          have h3 : (4 : ℝ) * (X : ℝ) ≤ 36 * meanLen Q * (p' : ℝ) ^ 2 := by nlinarith
          have h4 : (4 : ℝ) ≤ 36 * (meanLen Q / (X : ℝ)) * (p' : ℝ) ^ 2 := by
            have h := div_le_div_of_nonneg_right h3 (le_of_lt hX_pos)
            have heq1 : (4 : ℝ) * (X : ℝ) / (X : ℝ) = 4 := mul_div_cancel_right₀ 4 hX_pos.ne'
            have heq2 : 36 * meanLen Q * (p' : ℝ) ^ 2 / (X : ℝ) = 36 * (meanLen Q / (X : ℝ)) * (p' : ℝ) ^ 2 := by ring
            rw [heq1, heq2] at h
            exact h
          linarith
        have hnn1 : 0 ≤ 2 / (p' : ℝ) := by positivity
        have hnn2 : 0 ≤ 6 * Real.sqrt (meanLen Q / (X : ℝ)) := by positivity
        nlinarith [sq_nonneg (2 / (p' : ℝ) - 6 * Real.sqrt (meanLen Q / (X : ℝ)))]
      calc
        geomCount Q ≤ 2 * (AVal X / (p' : ℝ)) := hgeom_le
        _ = AVal X * (2 / (p' : ℝ)) := by ring
        _ ≤ AVal X * (6 * Real.sqrt (meanLen Q / (X : ℝ))) :=
              mul_le_mul_of_nonneg_left hconst (AVal_nonneg hX)
        _ = 6 * AVal X * Real.sqrt (meanLen Q / (X : ℝ)) := by ring

/-- `S2`: For any `X ≥ 1`, dyadic `p = 2 ^ j`, and `Q : WordLaw p (X / p ^ 2)`,
    `geomCount Q ≤ 6 * AVal X * √(meanLen Q / X)`. -/
theorem parent_geom_mean_length_bound {X j : ℕ} (hX : 1 ≤ X)
    (Q : WordLaw (2 ^ j) (X / (2 ^ j) ^ 2)) :
    geomCount Q ≤ 6 * AVal X * Real.sqrt (meanLen Q / (X : ℝ)) :=
  parent_geom_mean_length_bound_aux hX rfl le_rfl Q

/-! ## Section 3 (`S3`): Dyadic Projections, Filtered Runs, and `one_split_bound` (Eqs. 18–19) -/

/-- Projection of `Fin (2 ^ a)` onto `2 ^ j` consecutive blocks of size `2 ^ (a - j)`. -/
def blockProj (a j : ℕ) (hj : j ≤ a) (c : Fin (2 ^ a)) : Fin (2 ^ j) :=
  ⟨c.val / 2 ^ (a - j), by
    have hpow : 2 ^ a = 2 ^ j * 2 ^ (a - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
    have hlt : c.val < 2 ^ (a - j) * 2 ^ j := by rw [mul_comm, ← hpow]; exact c.isLt
    exact Nat.div_lt_of_lt_mul hlt⟩

lemma blockProj_mono {a j : ℕ} (hj : j ≤ a) {c₁ c₂ : Fin (2 ^ a)} (h : c₁ ≤ c₂) :
    blockProj a j hj c₁ ≤ blockProj a j hj c₂ :=
  Nat.div_le_div_right h

lemma blockProj_zero (a : ℕ) (c : Fin (2 ^ a)) :
    blockProj a 0 (Nat.zero_le a) c = ⟨0, by simp⟩ := by
  ext
  simp [blockProj, Nat.div_eq_of_lt c.isLt]

lemma blockProj_self (a : ℕ) (c : Fin (2 ^ a)) :
    blockProj a a le_rfl c = c := by
  ext
  simp [blockProj]

/-- Which half (`false` = lower, `true` = upper) of its level-`j` parent block `c` lies in. -/
def halfBit (a j : ℕ) (hj : j < a) (c : Fin (2 ^ a)) : Bool :=
  decide ((blockProj a (j + 1) hj c).val % 2 = 1)

/-- Position of `c` within its level-`(j + 1)` child block of size `2 ^ (a - (j + 1))`. -/
def withinBlock (a j : ℕ) (_hj : j < a) (c : Fin (2 ^ a)) : Fin (2 ^ (a - (j + 1))) :=
  ⟨c.val % 2 ^ (a - (j + 1)), Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))⟩

lemma blockProj_child_val {a j : ℕ} (hj : j < a) (c : Fin (2 ^ a)) :
    (blockProj a (j + 1) hj c).val =
      2 * (blockProj a j (Nat.le_of_lt hj) c).val + if halfBit a j hj c then 1 else 0 := by
  have hsub : a - j = (a - (j + 1)) + 1 := by omega
  have hpow : 2 ^ (a - j) = 2 ^ (a - (j + 1)) * 2 := by rw [hsub, pow_succ]
  have hdiv : (blockProj a (j + 1) hj c).val / 2 = (blockProj a j (Nat.le_of_lt hj) c).val := by
    simp only [blockProj, hpow, Nat.div_div_eq_div_mul]
  have hmod := Nat.div_add_mod (blockProj a (j + 1) hj c).val 2
  have hmod_lt : (blockProj a (j + 1) hj c).val % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold halfBit
  rw [hdiv] at hmod
  split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega

lemma blockProj_child_eq_of_parent_and_half {a j : ℕ} (hj : j < a) {c₁ c₂ : Fin (2 ^ a)}
    (hp : blockProj a j (Nat.le_of_lt hj) c₁ = blockProj a j (Nat.le_of_lt hj) c₂)
    (hb : halfBit a j hj c₁ = halfBit a j hj c₂) :
    blockProj a (j + 1) hj c₁ = blockProj a (j + 1) hj c₂ := by
  ext
  rw [blockProj_child_val hj c₁, blockProj_child_val hj c₂, hp, hb]

lemma withinBlock_lt_of_same_child {a j : ℕ} (hj : j < a) {c₁ c₂ : Fin (2 ^ a)}
    (hsame : blockProj a (j + 1) hj c₁ = blockProj a (j + 1) hj c₂) (hlt : c₁ < c₂) :
    withinBlock a j hj c₁ < withinBlock a j hj c₂ := by
  have hdiv : c₁.val / 2 ^ (a - (j + 1)) = c₂.val / 2 ^ (a - (j + 1)) := congrArg Fin.val hsame
  have h1 := Nat.div_add_mod c₁.val (2 ^ (a - (j + 1)))
  have h2 := Nat.div_add_mod c₂.val (2 ^ (a - (j + 1)))
  rw [hdiv] at h1
  have hlt_v : c₁.val < c₂.val := hlt
  change c₁.val % 2 ^ (a - (j + 1)) < c₂.val % 2 ^ (a - (j + 1))
  omega

/-- Projected word at level `j ≤ a`. -/
def projList (a j : ℕ) (hj : j ≤ a) (w : List (Fin (2 ^ a))) : List (Fin (2 ^ j)) :=
  w.map (blockProj a j hj)

@[simp]
lemma projList_length (a j : ℕ) (hj : j ≤ a) (w : List (Fin (2 ^ a))) :
    (projList a j hj w).length = w.length :=
  List.length_map _

lemma projList_append (a j : ℕ) (hj : j ≤ a) (w₁ w₂ : List (Fin (2 ^ a))) :
    projList a j hj (w₁ ++ w₂) = projList a j hj w₁ ++ projList a j hj w₂ :=
  List.map_append

lemma projList_prefix {a j : ℕ} (hj : j ≤ a) {h w : List (Fin (2 ^ a))} (hp : h <+: w) :
    projList a j hj h <+: projList a j hj w := by
  rcases hp with ⟨s, rfl⟩
  exact ⟨projList a j hj s, (projList_append a j hj h s).symm⟩

lemma projList_getLast {a j : ℕ} (hj : j ≤ a) {w : List (Fin (2 ^ a))} (hw : w ≠ []) :
    (projList a j hj w).getLast (by simp [projList, hw]) = blockProj a j hj (w.getLast hw) := by
  simp [projList, List.getLast_map]

/-- Predicate on original prefixes testing whether the level-`k` projected prefix has age pair `(u, v)`. -/
def projAgePred (a k : ℕ) (hk : k ≤ a) (u v : ℕ) (h : List (Fin (2 ^ a))) : Bool :=
  ageFilterPred u v (projList a k hk h)

/-- Filter original symbols keeping positions whose level-`k` projection has age pair `(u, v)`. -/
def projAgeKeep (a k : ℕ) (hk : k ≤ a) (u v : ℕ) (w : List (Fin (2 ^ a))) : List (Fin (2 ^ a)) :=
  prefFilter (projAgePred a k hk u v) w

lemma projList_prefFilterAux_projAgePred (a k : ℕ) (hk : k ≤ a) (u v : ℕ) :
    ∀ (pref s : List (Fin (2 ^ a))),
      projList a k hk (prefFilterAux (projAgePred a k hk u v) pref s) =
        prefFilterAux (ageFilterPred u v) (projList a k hk pref) (projList a k hk s)
  | _, [] => rfl
  | pref, c :: rest => by
      have hcat : projList a k hk (pref ++ [c]) = projList a k hk pref ++ [blockProj a k hk c] := by
        simp [projList]
      have hpred_eq : ageFilterPred u v (projList a k hk pref ++ [blockProj a k hk c]) =
          projAgePred a k hk u v (pref ++ [c]) := by
        simp [projAgePred, hcat]
      have ih := projList_prefFilterAux_projAgePred a k hk u v (pref ++ [c]) rest
      rw [hcat] at ih
      simp only [projList, List.map_cons, prefFilterAux] at ih ⊢
      change (if projAgePred a k hk u v (pref ++ [c]) = true then
          c :: prefFilterAux (projAgePred a k hk u v) (pref ++ [c]) rest
        else prefFilterAux (projAgePred a k hk u v) (pref ++ [c]) rest).map (blockProj a k hk) =
        if ageFilterPred u v (projList a k hk pref ++ [blockProj a k hk c]) = true then
          blockProj a k hk c :: prefFilterAux (ageFilterPred u v)
            (projList a k hk pref ++ [blockProj a k hk c]) (rest.map (blockProj a k hk))
        else prefFilterAux (ageFilterPred u v)
          (projList a k hk pref ++ [blockProj a k hk c]) (rest.map (blockProj a k hk))
      rw [hpred_eq]
      by_cases hc : projAgePred a k hk u v (pref ++ [c]) = true
      · simp only [hc, ↓reduceIte, List.map_cons]
        exact congrArg (blockProj a k hk c :: ·) ih
      · simp only [hc]
        exact ih

lemma projList_projAgeKeep (a k : ℕ) (hk : k ≤ a) (u v : ℕ) (w : List (Fin (2 ^ a))) :
    projList a k hk (projAgeKeep a k hk u v w) = ageFilter u v (projList a k hk w) := by
  simpa [projAgeKeep, ageFilter, prefFilter, projList] using
    projList_prefFilterAux_projAgePred a k hk u v [] w

lemma projAgeKeep_length (a k : ℕ) (hk : k ≤ a) (u v : ℕ) (w : List (Fin (2 ^ a))) :
    (projAgeKeep a k hk u v w).length = (ageFilter u v (projList a k hk w)).length := by
  rw [← projList_length a k hk (projAgeKeep a k hk u v w), projList_projAgeKeep]

/-! ### Maximal constant runs in a list `fw : List (Fin d)` -/

/-- Start index (inclusive) of the maximal constant run in `fw` containing `pos`. -/
def runStart {d : ℕ} (fw : List (Fin d)) (pos : ℕ) : ℕ :=
  (pos + 1) - tailRunLen (fw.take (pos + 1))

/-- End index (exclusive) of the maximal constant run in `fw` containing `pos`. -/
def runEnd {d : ℕ} (fw : List (Fin d)) (pos : ℕ) (hpos : pos < fw.length) : ℕ :=
  (pos + 1) + tailRunLenAux (fw[pos]'hpos) (fw.drop (pos + 1))

lemma runStart_le {d : ℕ} (fw : List (Fin d)) {pos : ℕ} (hpos : pos < fw.length) :
    runStart fw pos ≤ pos := by
  have hne : fw.take (pos + 1) ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp; omega
  have h1 := tailRunLen_pos hne
  unfold runStart
  omega

lemma runEnd_le_length {d : ℕ} (fw : List (Fin d)) {pos : ℕ} (hpos : pos < fw.length) :
    runEnd fw pos hpos ≤ fw.length := by
  have h := tailRunLenAux_le_length (fw[pos]'hpos) (fw.drop (pos + 1))
  simp only [List.length_drop] at h
  unfold runEnd
  omega

lemma tailRunLenAux_replicate_prepend {d : ℕ} (c : Fin d) (xs : List (Fin d)) :
    ∀ k : ℕ, tailRunLenAux c (List.replicate k c ++ xs) = k + tailRunLenAux c xs
  | 0 => by simp
  | k + 1 => by
      simp [List.replicate_succ, tailRunLenAux, tailRunLenAux_replicate_prepend c xs k]
      omega

lemma getElem_eq_of_mem_run {d : ℕ} (fw : List (Fin d)) {pos : ℕ} (hpos : pos < fw.length)
    {t : ℕ} (ht_lo : runStart fw pos ≤ t) (ht_hi : t < runEnd fw pos hpos) :
    fw[t]'(lt_of_lt_of_le ht_hi (runEnd_le_length fw hpos)) = fw[pos]'hpos := by
  have ht_lt : t < fw.length := lt_of_lt_of_le ht_hi (runEnd_le_length fw hpos)
  by_cases hle : t ≤ pos
  · let pref := fw.take (pos + 1)
    have hpref_len : pref.length = pos + 1 := by simp [pref, Nat.min_eq_left (Nat.succ_le_of_lt hpos)]
    have hpref_ne : pref ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpref_last : pref.getLast hpref_ne = fw[pos]'hpos := by
      rw [List.getLast_eq_getElem]
      simp [pref, hpref_len]
    rcases tailRunLen_decomp pref hpref_ne with ⟨pre, hpre_eq, _⟩
    have hpre_len : pre.length = runStart fw pos := by
      have hl := congrArg List.length hpre_eq
      simp only [List.length_append, List.length_replicate, hpref_len] at hl
      have htrl_le : tailRunLen pref ≤ pos + 1 := by
        simpa [hpref_len] using tailRunLen_le_length pref
      change pre.length = (pos + 1) - tailRunLen pref
      omega
    have ht_pref : t < pref.length := by omega
    have h1 : fw[t]'ht_lt = pref[t]'ht_pref := by simp [pref]
    rw [h1]
    have h2 : pref[t]'ht_pref = (pre ++ List.replicate (tailRunLen pref) (pref.getLast hpref_ne))[t]'(by rwa [← hpre_eq]) := by
      congr 1
    rw [h2, List.getElem_append_right (by omega), List.getElem_replicate, hpref_last]
  · push Not at hle
    let suf := fw.drop (pos + 1)
    rcases tailRunLenAux_decomp (fw[pos]'hpos) suf with ⟨rest, hrest_eq, _⟩
    have hidx : t - (pos + 1) < tailRunLenAux (fw[pos]'hpos) suf := by
      have hlt_end : t < (pos + 1) + tailRunLenAux (fw[pos]'hpos) suf := ht_hi
      omega
    have hsuf_lt : t - (pos + 1) < suf.length :=
      lt_of_lt_of_le hidx (tailRunLenAux_le_length _ _)
    have h1 : fw[t]'ht_lt = suf[t - (pos + 1)]'hsuf_lt := by
      simp only [suf, List.getElem_drop]
      congr 1; omega
    rw [h1]
    have h2 : suf[t - (pos + 1)]'hsuf_lt =
        (List.replicate (tailRunLenAux (fw[pos]'hpos) suf) (fw[pos]'hpos) ++ rest)[t - (pos + 1)]'(by rwa [← hrest_eq]) := by
      congr 1
    rw [h2, List.getElem_append_left (by simp [hidx]), List.getElem_replicate]

lemma runStart_eq_and_runEnd_eq_of_const_between {d : ℕ} (fw : List (Fin d))
    {pos₁ pos₂ : ℕ} (hle : pos₁ ≤ pos₂) (hpos₂ : pos₂ < fw.length)
    (hconst : ∀ t (ht : t < fw.length), pos₁ ≤ t → t ≤ pos₂ → fw[t]'ht = fw[pos₁]'(lt_of_le_of_lt hle hpos₂)) :
    runStart fw pos₁ = runStart fw pos₂ ∧
      runEnd fw pos₁ (lt_of_le_of_lt hle hpos₂) = runEnd fw pos₂ hpos₂ := by
  have hpos₁ : pos₁ < fw.length := lt_of_le_of_lt hle hpos₂
  let c := fw[pos₁]'hpos₁
  have hc₂ : fw[pos₂]'hpos₂ = c := hconst pos₂ hpos₂ hle le_rfl
  -- Part 1: `fw.take (pos₂ + 1) = fw.take (pos₁ + 1) ++ replicate (pos₂ - pos₁) c`
  have htake_eq : fw.take (pos₂ + 1) = fw.take (pos₁ + 1) ++ List.replicate (pos₂ - pos₁) c := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left (Nat.succ_le_of_lt hpos₁), Nat.min_eq_left (Nat.succ_le_of_lt hpos₂)]
      omega
    · intro i hi₁ hi₂
      simp only [List.getElem_take]
      by_cases hi : i < (fw.take (pos₁ + 1)).length
      · rw [List.getElem_append_left hi, List.getElem_take]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_replicate]
        simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hpos₁)] at hi
        simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hpos₂)] at hi₁
        exact hconst i (by omega) (by omega) (by omega)
  have hne₁ : fw.take (pos₁ + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hlast₁ : (fw.take (pos₁ + 1)).getLast hne₁ = c := by
    rw [List.getLast_eq_getElem]
    simp [c, Nat.min_eq_left (Nat.succ_le_of_lt hpos₁)]
  have htrl₂ : tailRunLen (fw.take (pos₂ + 1)) = tailRunLen (fw.take (pos₁ + 1)) + (pos₂ - pos₁) := by
    rw [htake_eq, ← hlast₁, tailRunLen_append_replicate hne₁]
  -- Part 2: `fw.drop (pos₁ + 1) = replicate (pos₂ - pos₁) c ++ fw.drop (pos₂ + 1)`
  have hdrop_eq : fw.drop (pos₁ + 1) = List.replicate (pos₂ - pos₁) c ++ fw.drop (pos₂ + 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi₁ hi₂
      simp only [List.getElem_drop]
      by_cases hi : i < pos₂ - pos₁
      · rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]
        simp only [List.length_drop] at hi₁
        exact hconst (pos₁ + 1 + i) (by omega) (by omega) (by omega)
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp; omega
  have hlead₁ : tailRunLenAux c (fw.drop (pos₁ + 1)) = (pos₂ - pos₁) + tailRunLenAux c (fw.drop (pos₂ + 1)) := by
    rw [hdrop_eq, tailRunLenAux_replicate_prepend]
  constructor
  · unfold runStart
    rw [htrl₂]
    have hle1 : tailRunLen (fw.take (pos₁ + 1)) ≤ pos₁ + 1 := by
      have := tailRunLen_le_length (fw.take (pos₁ + 1))
      simp [Nat.min_eq_left (Nat.succ_le_of_lt hpos₁)] at this
      exact this
    omega
  · unfold runEnd
    rw [hc₂]
    change (pos₁ + 1) + tailRunLenAux c (fw.drop (pos₁ + 1)) =
      (pos₂ + 1) + tailRunLenAux c (fw.drop (pos₂ + 1))
    rw [hlead₁]
    omega

/-- Weak-to-strict parent projection helper for `emitRankK`:
    if `h` has a strict right/left suffix in `w`, its level-`j` projection has a weak right/left suffix,
    so `emitRankK K (ageFilter u v (projList ...))` converts it to a strict right/left suffix. -/
lemma parent_emitRankK_weak_to_strict {a j m mQ : ℕ} (hj : j ≤ a) (u v K : ℕ) (hK : 1 ≤ K)
    (h : NeWord (2 ^ a) m) (w : Word (2 ^ a) m) (g : NeWord (2 ^ j) mQ)
    (hmQ : ∀ x : Word (2 ^ a) m, (emitRankK K (ageFilter u v (projList a j hj x.1))).length ≤ mQ)
    (hp : lastAgePair (projList a j hj h.1) = (u, v))
    (hrank : K ≤ tailRunLen (ageFilter u v (projList a j hj h.1)))
    (hg : emitRankK K (ageFilter u v (projList a j hj h.1)) = g.1) :
    (hasStrictRight h w →
      hasStrictRight g ⟨emitRankK K (ageFilter u v (projList a j hj w.1)), hmQ w⟩) ∧
    (hasStrictLeft h w →
      hasStrictLeft g ⟨emitRankK K (ageFilter u v (projList a j hj w.1)), hmQ w⟩) := by
  let hp_w : NeWord (2 ^ j) m := ⟨projList a j hj h.1, by simp [h.2.1], by simp [h.2.2]⟩
  let wp_w : Word (2 ^ j) m := ⟨projList a j hj w.1, by simp [w.2]⟩
  let gm : NeWord (2 ^ j) m := ⟨g.1, g.2.1, by
    rw [← hg]
    exact (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans (by simp [h.2.2]))⟩
  have hwt := emitRankK_weak_to_strict u v K hK hp_w wp_w gm hp hrank hg
  have hlast_p : lastSym hp_w = blockProj a j hj (lastSym h) := by
    change (projList a j hj h.1).getLast _ = blockProj a j hj (h.1.getLast _)
    exact projList_getLast hj _
  constructor
  · rintro ⟨s, hs, hgt⟩
    have hwr : hasWeakRight hp_w wp_w := by
      refine ⟨projList a j hj s, ?_, ?_⟩
      · simp [wp_w, hp_w, hs, projList_append]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        rw [hlast_p]
        exact blockProj_mono hj (le_of_lt (hgt c hc))
    rcases hwt.1 hwr with ⟨t, ht, hgt_t⟩
    exact ⟨t, ht, hgt_t⟩
  · rintro ⟨s, hs, hlt⟩
    have hwl : hasWeakLeft hp_w wp_w := by
      refine ⟨projList a j hj s, ?_, ?_⟩
      · simp [wp_w, hp_w, hs, projList_append]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        rw [hlast_p]
        exact blockProj_mono hj (le_of_lt (hlt c hc))
    rcases hwt.2 hwl with ⟨t, ht, hlt_t⟩
    exact ⟨t, ht, hlt_t⟩

/-- Helper: parent-map length bound `≤ X / (2 ^ j) ^ 2` for `K = X / (2 ^ (a - j)) ^ 2 + 1`. -/
private lemma parent_emitRankK_length_le {X a j m : ℕ} (hX : 1 ≤ X) (hj : j < a)
    (hbud : (2 ^ a) ^ 2 * m ≤ X ^ 2) (up vp : ℕ) (w : List (Fin (2 ^ a))) (hw : w.length ≤ m) :
    let K := X / (2 ^ (a - j)) ^ 2 + 1
    (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) w))).length ≤ X / (2 ^ j) ^ 2 := by
  intro K
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have h1 := emitRankK_length_bound hK1 (ageFilter up vp (projList a j (Nat.le_of_lt hj) w))
  have h2 := (ageFilter_length_le up vp (projList a j (Nat.le_of_lt hj) w)).trans (by simpa using hw)
  have hlen_le_m : K * (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) w))).length ≤ m :=
    h1.trans h2
  have hpow_n : 2 ^ a = 2 ^ j * 2 ^ (a - j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hj)]
  have hq2K : X < (2 ^ (a - j)) ^ 2 * K := by
    have := Nat.lt_mul_div_succ X (by positivity : 0 < (2 ^ (a - j)) ^ 2)
    simpa [K] using this
  have hmul_lt : (2 ^ (a - j)) ^ 2 * K * ((2 ^ j) ^ 2 *
      (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) w))).length) <
      (2 ^ (a - j)) ^ 2 * K * X := by
    have hleft : (2 ^ (a - j)) ^ 2 * K * ((2 ^ j) ^ 2 *
        (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) w))).length) ≤ X ^ 2 := by
      calc
        (2 ^ (a - j)) ^ 2 * K * ((2 ^ j) ^ 2 *
            (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) w))).length)
            = (2 ^ a) ^ 2 * (K * (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) w))).length) := by
              rw [hpow_n, mul_pow]; ring
        _ ≤ (2 ^ a) ^ 2 * m := Nat.mul_le_mul_left _ hlen_le_m
        _ ≤ X ^ 2 := hbud
    have hright : X ^ 2 < (2 ^ (a - j)) ^ 2 * K * X := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_right hq2K (by omega)
    exact lt_of_le_of_lt hleft hright
  have hle_X : (2 ^ j) ^ 2 *
      (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) w))).length ≤ X :=
    Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_lt)
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])

/-- General pushforward of a `WordLaw` along a map between arbitrary word spaces (allowing
    different alphabets `n, n'` and budgets `m, m'`). -/
noncomputable def mapWordLaw {n n' m m' : ℕ} (φ : Word n m → Word n' m')
    (P : WordLaw n m) : WordLaw n' m' where
  prob y := ∑ w ∈ Finset.univ.filter (fun w : Word n m => φ w = y), P.prob w
  nonneg _ := Finset.sum_nonneg fun w _ => P.nonneg w
  sum_eq_one := by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Word n m)))
      (t := (Finset.univ : Finset (Word n' m'))) (g := φ) (f := P.prob) (fun _ _ => Finset.mem_univ _)
    simpa [hsum] using P.sum_eq_one

lemma meanLen_mapWordLaw {n n' m m' : ℕ} (φ : Word n m → Word n' m') (P : WordLaw n m) :
    meanLen (mapWordLaw φ P) = ∑ w : Word n m, P.prob w * ((φ w).1.length : ℝ) := by
  unfold meanLen mapWordLaw
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Word n m)))
    (t := (Finset.univ : Finset (Word n' m'))) (g := φ)
    (f := fun w => P.prob w * ((φ w).1.length : ℝ)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.mp hw).2]

lemma rMass_mapWordLaw {n n' m m' : ℕ} (φ : Word n m → Word n' m') (P : WordLaw n m)
    (g : NeWord n' m') :
    rMass (mapWordLaw φ P) g =
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictRight g (φ w)), P.prob w := by
  unfold rMass mapWordLaw
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun w : Word n m => hasStrictRight g (φ w)))
    (t := Finset.univ.filter (fun y : Word n' m' => hasStrictRight g y))
    (g := φ) (f := P.prob)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hy).2, h⟩, fun h => h.2⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩

lemma lMass_mapWordLaw {n n' m m' : ℕ} (φ : Word n m → Word n' m') (P : WordLaw n m)
    (g : NeWord n' m') :
    lMass (mapWordLaw φ P) g =
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictLeft g (φ w)), P.prob w := by
  unfold lMass mapWordLaw
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun w : Word n m => hasStrictLeft g (φ w)))
    (t := Finset.univ.filter (fun y : Word n' m' => hasStrictLeft g y))
    (g := φ) (f := P.prob)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hy).2, h⟩, fun h => h.2⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩

/-- Helper: `getElem` congruence avoiding `whnf` unfolding of list definitions. -/
private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

/-- Helper: injective image sum bounded by total sum over a `Fintype`, avoiding `whnf` on `f`. -/
private lemma sum_le_univ_of_injOn {α β : Type*} [Fintype β] {s : Finset α}
    (e : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) (hinj : Set.InjOn e (s : Set α)) :
    ∑ a ∈ s, f (e a) ≤ ∑ b : β, f b := by
  rw [← Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h => hinj ha₁ ha₂ h)]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Shared helper for right and left child-run strict suffix decomposition in `one_split_gb_bound`. -/
private lemma child_run_slice_decomp {a j m M : ℕ} (hj : j < a) (uc vc : ℕ)
    (h : NeWord (2 ^ a) m) (w : Word (2 ^ a) m) (suf : List (Fin (2 ^ a)))
    (hw_eq : w.1 = h.1 ++ suf)
    (hp : lastAgePair (projList a (j + 1) hj h.1) = (uc, vc))
    (hrh_le_M : tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1)) ≤ M)
    (hpos : (ageFilter uc vc (projList a (j + 1) hj h.1)).length - 1 <
      (ageFilter uc vc (projList a (j + 1) hj w.1)).length) :
    let kw := projAgeKeep a (j + 1) hj uc vc w.1
    let kh := projAgeKeep a (j + 1) hj uc vc h.1
    let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
    let fh := ageFilter uc vc (projList a (j + 1) hj h.1)
    let pos := fh.length - 1
    let st := runStart fw pos
    let en := runEnd fw pos hpos
    ∃ suf_out : List (Fin (2 ^ a)),
      (kw.drop st).take (min (en - st) M) = kh.drop (kh.length - tailRunLen fh) ++ suf_out ∧
      ∀ d ∈ suf_out, d ∈ suf ∧ blockProj a (j + 1) hj d = blockProj a (j + 1) hj (lastSym h) := by
  intro kw kh fw fh pos st en
  have hpref : h.1 <+: w.1 := ⟨suf, hw_eq.symm⟩
  have hh_proj_ne : projList a (j + 1) hj h.1 ≠ [] := by
    simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)]
  have hfh_ne : fh ≠ [] :=
    prefFilter_ne_nil_of_pred_true _ hh_proj_ne (by simp [ageFilterPred, hp])
  have hlen_pos : 1 ≤ fh.length := List.length_pos_of_ne_nil hfh_ne
  have hpos1 : pos + 1 = fh.length := by change fh.length - 1 + 1 = fh.length; omega
  have hfw_take : fw.take (pos + 1) = fh := by
    have hpf : fh <+: fw := ageFilter_prefix_mono uc vc (projList_prefix hj hpref)
    rcases hpf with ⟨r, hr⟩
    rw [hpos1, ← hr, List.take_left]
  have hkh_len : kh.length = fh.length := projAgeKeep_length a (j + 1) hj uc vc h.1
  have hst_eq : st = kh.length - tailRunLen fh := by
    change (pos + 1) - tailRunLen (fw.take (pos + 1)) = kh.length - tailRunLen fh
    rw [hfw_take, hpos1, hkh_len]
  have hrh_le_len : tailRunLen fh ≤ kh.length := by rw [hkh_len]; exact tailRunLen_le_length fh
  have hrh_le_run : tailRunLen fh ≤ en - st := by
    have hen_ge : pos + 1 ≤ en := Nat.le_add_right _ _
    omega
  have hrh_le_M' : tailRunLen fh ≤ M := hrh_le_M
  have hmin_ge : tailRunLen fh ≤ min (en - st) M := le_min hrh_le_run hrh_le_M'
  let suf_k := prefFilterAux (projAgePred a (j + 1) hj uc vc) h.1 suf
  have hkw_eq : kw = kh ++ suf_k := by
    simp only [kw, kh, suf_k, projAgeKeep, hw_eq, prefFilter_append]
  let suf_take := suf_k.take (min (en - st) M - tailRunLen fh)
  refine ⟨suf_take, ?_, ?_⟩
  · have hlen_drop : (kh.drop st).length = tailRunLen fh := by
      rw [List.length_drop, hst_eq]; omega
    rw [hkw_eq, List.drop_append_of_le_length (by rw [hst_eq]; exact Nat.sub_le _ _),
      List.take_append, List.take_of_length_le (by rw [hlen_drop]; exact hmin_ge), hlen_drop]
    conv_lhs => arg 1; rw [hst_eq]
  · intro d hd
    refine ⟨prefFilterAux_mem_subset _ _ _ d (List.mem_of_mem_take hd), ?_⟩
    rcases List.mem_iff_getElem.mp hd with ⟨idx, hidx, rfl⟩
    have hidx_lt_k : idx < suf_k.length := lt_of_lt_of_le hidx (by simp [suf_take])
    have hidx_lt_run : idx < en - kh.length := by
      have h1 : idx < min (en - st) M - tailRunLen fh := by
        have hlen := hidx; simp only [suf_take, List.length_take] at hlen; omega
      omega
    let t := kh.length + idx
    have ht_lo : st ≤ t := by omega
    have ht_hi : t < en := by omega
    have ht_kw : t < kw.length := by rw [hkw_eq, List.length_append]; omega
    have hkw_t : kw[t]'ht_kw = suf_take[idx]'hidx := by
      have h1 : kw[t]'ht_kw = (kh ++ suf_k)[t]'(by rwa [← hkw_eq]) := list_getElem_congr hkw_eq _ _
      rw [h1, List.getElem_append_right (by omega)]
      have hsub : t - kh.length = idx := by omega
      simp [suf_take, hsub]
    have hfw_len : fw.length = kw.length := (projAgeKeep_length a (j + 1) hj uc vc w.1).symm
    have hproj_kw : kw.map (blockProj a (j + 1) hj) = fw := projList_projAgeKeep a (j + 1) hj uc vc w.1
    have hfw_t : fw[t]'(by omega) = blockProj a (j + 1) hj (suf_take[idx]'hidx) := by
      have h1 : fw[t]'(by omega) = (kw.map (blockProj a (j + 1) hj))[t]'(by simp [ht_kw]) :=
        list_getElem_congr hproj_kw.symm _ _
      rw [h1, List.getElem_map, hkw_t]
    have hfw_pos : fw[pos]'hpos = blockProj a (j + 1) hj (lastSym h) := by
      have h1 : fw[pos]'hpos = fh[pos]'(by omega) := by
        have h2 : fh[pos]'(by omega) = (fw.take (pos + 1))[pos]'(by simp; omega) :=
          list_getElem_congr hfw_take.symm _ _
        rw [h2, List.getElem_take]
      rw [h1, ← List.getLast_eq_getElem hfh_ne]
      have hlast : fh.getLast hfh_ne = (projList a (j + 1) hj h.1).getLast hh_proj_ne :=
        prefFilter_getLast_of_pred_true _ hh_proj_ne (by simp [ageFilterPred, hp])
      exact hlast.trans (projList_getLast hj _)
    rw [← hfw_t, ← hfw_pos]
    exact getElem_eq_of_mem_run fw hpos ht_lo ht_hi

/-- Parent map for level `j < a` and parent age pair `(up, vp)`. -/
def splitParentMap {X a j m : ℕ} (hX : 1 ≤ X) (hj : j < a)
    (hbud : (2 ^ a) ^ 2 * m ≤ X ^ 2) (up vp : ℕ) (w : Word (2 ^ a) m) :
    Word (2 ^ j) (X / (2 ^ j) ^ 2) :=
  ⟨emitRankK (X / (2 ^ (a - j)) ^ 2 + 1) (ageFilter up vp (projList a j (Nat.le_of_lt hj) w.1)),
   parent_emitRankK_length_le hX hj hbud up vp w.1 w.2⟩

/-- Helper: if `h₁, h₂` have the same child symbol `c` and `h₁` has a strict right (resp. left)
    suffix in `w` while `h₁.1 <+: h₂.1 <+: w.1`, then `h₁` and `h₂` lie in the same maximal
    constant run of `ageFilter uc vc (projList a (j + 1) hj w.1)`. -/
private lemma same_child_run_of_prefix_right {a j m : ℕ} (hj : j < a) (uc vc : ℕ)
    {h₁ h₂ : NeWord (2 ^ a) m} {w : Word (2 ^ a) m}
    (hp₁ : lastAgePair (projList a (j + 1) hj h₁.1) = (uc, vc))
    (hp₂ : lastAgePair (projList a (j + 1) hj h₂.1) = (uc, vc))
    (hsame : blockProj a (j + 1) hj (lastSym h₁) = blockProj a (j + 1) hj (lastSym h₂))
    (hr₁ : hasStrictRight h₁ w) (h₂w : h₂.1 <+: w.1) (hlen : h₁.1.length ≤ h₂.1.length) :
    let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
    let pos₁ := (ageFilter uc vc (projList a (j + 1) hj h₁.1)).length - 1
    let pos₂ := (ageFilter uc vc (projList a (j + 1) hj h₂.1)).length - 1
    ∃ (hpos₁ : pos₁ < fw.length) (hpos₂ : pos₂ < fw.length),
      runStart fw pos₁ = runStart fw pos₂ ∧ runEnd fw pos₁ hpos₁ = runEnd fw pos₂ hpos₂ := by
  intro fw pos₁ pos₂
  rcases hr₁ with ⟨suf₁, hw₁, hgt₁⟩
  have h₁w : h₁.1 <+: w.1 := ⟨suf₁, hw₁.symm⟩
  have h₁₂ : h₁.1 <+: h₂.1 := by
    rcases h₂w with ⟨suf₂, hw₂⟩
    have e1 : h₁.1 = w.1.take h₁.1.length := by rw [hw₁, List.take_left]
    have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hw₂, List.take_left]
    rw [e1, e2]
    exact List.take_prefix_take_left hlen
  let fw₁ := ageFilter uc vc (projList a (j + 1) hj h₁.1)
  let fw₂ := ageFilter uc vc (projList a (j + 1) hj h₂.1)
  have h₁_ne : projList a (j + 1) hj h₁.1 ≠ [] := by
    simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁.2.1)]
  have h₂_ne : projList a (j + 1) hj h₂.1 ≠ [] := by
    simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₂.2.1)]
  have hfw₁_ne : fw₁ ≠ [] :=
    prefFilter_ne_nil_of_pred_true _ h₁_ne (by simp [ageFilterPred, hp₁])
  have hfw₂_ne : fw₂ ≠ [] :=
    prefFilter_ne_nil_of_pred_true _ h₂_ne (by simp [ageFilterPred, hp₂])
  have hpref12 : fw₁ <+: fw₂ := ageFilter_prefix_mono uc vc (projList_prefix hj h₁₂)
  have hpref2w : fw₂ <+: fw := ageFilter_prefix_mono uc vc (projList_prefix hj h₂w)
  have hpref1w : fw₁ <+: fw := hpref12.trans hpref2w
  have hlen1_pos : 1 ≤ fw₁.length := List.length_pos_of_ne_nil hfw₁_ne
  have hlen2_pos : 1 ≤ fw₂.length := List.length_pos_of_ne_nil hfw₂_ne
  have hpos12 : pos₁ ≤ pos₂ := by
    have := hpref12.length_le
    change fw₁.length - 1 ≤ fw₂.length - 1; omega
  have hpos₂ : pos₂ < fw.length := by
    have := hpref2w.length_le
    change fw₂.length - 1 < fw.length; omega
  have hpos₁ : pos₁ < fw.length := lt_of_le_of_lt hpos12 hpos₂
  refine ⟨hpos₁, hpos₂, ?_⟩
  let c := blockProj a (j + 1) hj (lastSym h₁)
  have hlast₁ : (projList a (j + 1) hj h₁.1).getLast h₁_ne = c := projList_getLast hj _
  have hlast₂ : (projList a (j + 1) hj h₂.1).getLast h₂_ne = c :=
    (projList_getLast hj _).trans hsame.symm
  have hfw₁_last : fw₁.getLast hfw₁_ne = c :=
    (prefFilter_getLast_of_pred_true _ h₁_ne (by simp [ageFilterPred, hp₁])).trans hlast₁
  have hfw₂_last : fw₂.getLast hfw₂_ne = c :=
    (prefFilter_getLast_of_pred_true _ h₂_ne (by simp [ageFilterPred, hp₂])).trans hlast₂
  have hfw_pos₁ : fw[pos₁]'hpos₁ = c := by
    rcases hpref1w with ⟨r, hr⟩
    have hlt1 : pos₁ < fw₁.length := by change fw₁.length - 1 < fw₁.length; omega
    have h1 : fw[pos₁]'hpos₁ = fw₁[pos₁]'hlt1 := by
      have : fw[pos₁]'hpos₁ = (fw₁ ++ r)[pos₁]'(by rwa [hr]) := by congr 1; exact hr.symm
      rw [this, List.getElem_append_left hlt1]
    rw [h1, ← List.getLast_eq_getElem hfw₁_ne, hfw₁_last]
  have hfw_pos₂ : fw[pos₂]'hpos₂ = c := by
    rcases hpref2w with ⟨r, hr⟩
    have hlt2 : pos₂ < fw₂.length := by change fw₂.length - 1 < fw₂.length; omega
    have h1 : fw[pos₂]'hpos₂ = fw₂[pos₂]'hlt2 := by
      have : fw[pos₂]'hpos₂ = (fw₂ ++ r)[pos₂]'(by rwa [hr]) := by congr 1; exact hr.symm
      rw [this, List.getElem_append_left hlt2]
    rw [h1, ← List.getLast_eq_getElem hfw₂_ne, hfw₂_last]
  -- Apply `ageFilter_weakRight_decomp` to `h₁` in `w`
  have hwr : ∀ x ∈ projList a (j + 1) hj suf₁, (projList a (j + 1) hj h₁.1).getLast h₁_ne ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    rw [hlast₁]
    exact blockProj_mono hj (le_of_lt (hgt₁ d hd))
  rcases ageFilter_weakRight_decomp uc vc (projList a (j + 1) hj h₁.1) (projList a (j + 1) hj suf₁)
      h₁_ne hp₁ hwr with ⟨d, tail, hdecomp, htail⟩
  rw [hlast₁] at hdecomp htail
  have hfw_eq : fw = fw₁ ++ List.replicate d c ++ tail := by
    simpa [fw, fw₁, hw₁, projList_append] using hdecomp
  have hpos₂_lt : pos₂ < fw₁.length + d := by
    by_contra hge
    push Not at hge
    have hlt_tail : pos₂ - (fw₁.length + d) < tail.length := by
      have hlen_fw := congrArg List.length hfw_eq
      simp only [List.length_append, List.length_replicate] at hlen_fw
      omega
    have hval : fw[pos₂]'hpos₂ = tail[pos₂ - (fw₁.length + d)]'hlt_tail := by
      have h1 : fw[pos₂]'hpos₂ = ((fw₁ ++ List.replicate d c) ++ tail)[pos₂]'(by rwa [← hfw_eq]) := by
        congr 1
      rw [h1, List.getElem_append_right (by simp; omega)]
      simp
    have hmem : fw[pos₂]'hpos₂ ∈ tail := by rw [hval]; exact List.getElem_mem _
    have hlt_c := htail _ hmem
    rw [hfw_pos₂] at hlt_c
    exact lt_irrefl _ hlt_c
  apply runStart_eq_and_runEnd_eq_of_const_between fw hpos12 hpos₂
  intro t ht ht1 ht2
  rw [hfw_pos₁]
  by_cases hteq : t = pos₁
  · subst hteq; exact hfw_pos₁
  · have hge1 : fw₁.length ≤ t := by change fw₁.length - 1 ≤ t at ht1; change t ≠ fw₁.length - 1 at hteq; omega
    have hlt2 : t < fw₁.length + d := lt_of_le_of_lt ht2 hpos₂_lt
    have h1 : fw[t]'ht = ((fw₁ ++ List.replicate d c) ++ tail)[t]'(by rwa [← hfw_eq]) := by congr 1
    rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_right hge1,
      List.getElem_replicate]

private lemma same_child_run_of_prefix_left {a j m : ℕ} (hj : j < a) (uc vc : ℕ)
    {h₁ h₂ : NeWord (2 ^ a) m} {w : Word (2 ^ a) m}
    (hp₁ : lastAgePair (projList a (j + 1) hj h₁.1) = (uc, vc))
    (hp₂ : lastAgePair (projList a (j + 1) hj h₂.1) = (uc, vc))
    (hsame : blockProj a (j + 1) hj (lastSym h₁) = blockProj a (j + 1) hj (lastSym h₂))
    (hl₁ : hasStrictLeft h₁ w) (h₂w : h₂.1 <+: w.1) (hlen : h₁.1.length ≤ h₂.1.length) :
    let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
    let pos₁ := (ageFilter uc vc (projList a (j + 1) hj h₁.1)).length - 1
    let pos₂ := (ageFilter uc vc (projList a (j + 1) hj h₂.1)).length - 1
    ∃ (hpos₁ : pos₁ < fw.length) (hpos₂ : pos₂ < fw.length),
      runStart fw pos₁ = runStart fw pos₂ ∧ runEnd fw pos₁ hpos₁ = runEnd fw pos₂ hpos₂ := by
  intro fw pos₁ pos₂
  rcases hl₁ with ⟨suf₁, hw₁, hlt₁⟩
  have h₁w : h₁.1 <+: w.1 := ⟨suf₁, hw₁.symm⟩
  have h₁₂ : h₁.1 <+: h₂.1 := by
    rcases h₂w with ⟨suf₂, hw₂⟩
    have e1 : h₁.1 = w.1.take h₁.1.length := by rw [hw₁, List.take_left]
    have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hw₂, List.take_left]
    rw [e1, e2]
    exact List.take_prefix_take_left hlen
  let fw₁ := ageFilter uc vc (projList a (j + 1) hj h₁.1)
  let fw₂ := ageFilter uc vc (projList a (j + 1) hj h₂.1)
  have h₁_ne : projList a (j + 1) hj h₁.1 ≠ [] := by
    simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁.2.1)]
  have h₂_ne : projList a (j + 1) hj h₂.1 ≠ [] := by
    simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₂.2.1)]
  have hfw₁_ne : fw₁ ≠ [] :=
    prefFilter_ne_nil_of_pred_true _ h₁_ne (by simp [ageFilterPred, hp₁])
  have hfw₂_ne : fw₂ ≠ [] :=
    prefFilter_ne_nil_of_pred_true _ h₂_ne (by simp [ageFilterPred, hp₂])
  have hpref12 : fw₁ <+: fw₂ := ageFilter_prefix_mono uc vc (projList_prefix hj h₁₂)
  have hpref2w : fw₂ <+: fw := ageFilter_prefix_mono uc vc (projList_prefix hj h₂w)
  have hpref1w : fw₁ <+: fw := hpref12.trans hpref2w
  have hlen1_pos : 1 ≤ fw₁.length := List.length_pos_of_ne_nil hfw₁_ne
  have hlen2_pos : 1 ≤ fw₂.length := List.length_pos_of_ne_nil hfw₂_ne
  have hpos12 : pos₁ ≤ pos₂ := by
    have := hpref12.length_le
    change fw₁.length - 1 ≤ fw₂.length - 1; omega
  have hpos₂ : pos₂ < fw.length := by
    have := hpref2w.length_le
    change fw₂.length - 1 < fw.length; omega
  have hpos₁ : pos₁ < fw.length := lt_of_le_of_lt hpos12 hpos₂
  refine ⟨hpos₁, hpos₂, ?_⟩
  let c := blockProj a (j + 1) hj (lastSym h₁)
  have hlast₁ : (projList a (j + 1) hj h₁.1).getLast h₁_ne = c := projList_getLast hj _
  have hlast₂ : (projList a (j + 1) hj h₂.1).getLast h₂_ne = c :=
    (projList_getLast hj _).trans hsame.symm
  have hfw₁_last : fw₁.getLast hfw₁_ne = c :=
    (prefFilter_getLast_of_pred_true _ h₁_ne (by simp [ageFilterPred, hp₁])).trans hlast₁
  have hfw₂_last : fw₂.getLast hfw₂_ne = c :=
    (prefFilter_getLast_of_pred_true _ h₂_ne (by simp [ageFilterPred, hp₂])).trans hlast₂
  have hfw_pos₁ : fw[pos₁]'hpos₁ = c := by
    rcases hpref1w with ⟨r, hr⟩
    have hlt1 : pos₁ < fw₁.length := by change fw₁.length - 1 < fw₁.length; omega
    have h1 : fw[pos₁]'hpos₁ = fw₁[pos₁]'hlt1 := by
      have : fw[pos₁]'hpos₁ = (fw₁ ++ r)[pos₁]'(by rwa [hr]) := by congr 1; exact hr.symm
      rw [this, List.getElem_append_left hlt1]
    rw [h1, ← List.getLast_eq_getElem hfw₁_ne, hfw₁_last]
  have hfw_pos₂ : fw[pos₂]'hpos₂ = c := by
    rcases hpref2w with ⟨r, hr⟩
    have hlt2 : pos₂ < fw₂.length := by change fw₂.length - 1 < fw₂.length; omega
    have h1 : fw[pos₂]'hpos₂ = fw₂[pos₂]'hlt2 := by
      have : fw[pos₂]'hpos₂ = (fw₂ ++ r)[pos₂]'(by rwa [hr]) := by congr 1; exact hr.symm
      rw [this, List.getElem_append_left hlt2]
    rw [h1, ← List.getLast_eq_getElem hfw₂_ne, hfw₂_last]
  have hwl : ∀ x ∈ projList a (j + 1) hj suf₁, x ≤ (projList a (j + 1) hj h₁.1).getLast h₁_ne := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    rw [hlast₁]
    exact blockProj_mono hj (le_of_lt (hlt₁ d hd))
  rcases ageFilter_weakLeft_decomp uc vc (projList a (j + 1) hj h₁.1) (projList a (j + 1) hj suf₁)
      h₁_ne hp₁ hwl with ⟨d, tail, hdecomp, htail⟩
  rw [hlast₁] at hdecomp htail
  have hfw_eq : fw = fw₁ ++ List.replicate d c ++ tail := by
    simpa [fw, fw₁, hw₁, projList_append] using hdecomp
  have hpos₂_lt : pos₂ < fw₁.length + d := by
    by_contra hge
    push Not at hge
    have hlt_tail : pos₂ - (fw₁.length + d) < tail.length := by
      have hlen_fw := congrArg List.length hfw_eq
      simp only [List.length_append, List.length_replicate] at hlen_fw
      omega
    have hval : fw[pos₂]'hpos₂ = tail[pos₂ - (fw₁.length + d)]'hlt_tail := by
      have h1 : fw[pos₂]'hpos₂ = ((fw₁ ++ List.replicate d c) ++ tail)[pos₂]'(by rwa [← hfw_eq]) := by
        congr 1
      rw [h1, List.getElem_append_right (by simp; omega)]
      simp
    have hmem : fw[pos₂]'hpos₂ ∈ tail := by rw [hval]; exact List.getElem_mem _
    have hlt_c := htail _ hmem
    rw [hfw_pos₂] at hlt_c
    exact lt_irrefl _ hlt_c
  apply runStart_eq_and_runEnd_eq_of_const_between fw hpos12 hpos₂
  intro t ht ht1 ht2
  rw [hfw_pos₁]
  by_cases hteq : t = pos₁
  · subst hteq; exact hfw_pos₁
  · have hge1 : fw₁.length ≤ t := by change fw₁.length - 1 ≤ t at ht1; change t ≠ fw₁.length - 1 at hteq; omega
    have hlt2 : t < fw₁.length + d := lt_of_le_of_lt ht2 hpos₂_lt
    have h1 : fw[t]'ht = ((fw₁ ++ List.replicate d c) ++ tail)[t]'(by rwa [← hfw_eq]) := by congr 1
    rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_right hge1,
      List.getElem_replicate]

/-- Eq. (18): For a fixed split `(j, up, vp, uc, vc)` and fixed parent output prefix `g` and
    half-bit `b`, the sum of `√(r(h) l(h))` over selected prefixes `h ↦ (g, b)` is at most
    `2 * √(r_Q(g) l_Q(g)) * AVal X / s`. -/
private lemma one_split_gb_bound {X a j m M : ℕ} (hX : 1 ≤ X) (hj : j < a)
    (hbud : (2 ^ a) ^ 2 * m ≤ X ^ 2) (P : WordLaw (2 ^ a) m)
    (up vp uc vc : ℕ) (hM_eq : M = X / (2 ^ (a - (j + 1))) ^ 2) (hM1 : 1 ≤ M)
    (g : NeWord (2 ^ j) (X / (2 ^ j) ^ 2)) (b : Bool) :
    let K : ℕ := X / (2 ^ (a - j)) ^ 2 + 1
    let Q := mapWordLaw (splitParentMap hX hj hbud up vp) P
    let H_gb := Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
      lastAgePair (projList a j (Nat.le_of_lt hj) h.1) = (up, vp) ∧
      K ≤ tailRunLen (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)) ∧
      lastAgePair (projList a (j + 1) hj h.1) = (uc, vc) ∧
      tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1)) ≤ M ∧
      emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)) = g.1 ∧
      halfBit a j hj (lastSym h) = b)
    ∑ h ∈ H_gb, Real.sqrt (rMass P h * lMass P h) ≤
      2 * Real.sqrt (rMass Q g * lMass Q g) * (AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ)) := by
  intro K Q H_gb
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hs_pos : (0 : ℝ) < ((2 ^ (a - (j + 1)) : ℕ) : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
  -- Every `h ∈ H_gb` maps strict right/left successes into `g` under `splitParentMap`
  have hparent_imp : ∀ h ∈ H_gb, ∀ w : Word (2 ^ a) m,
      (hasStrictRight h w → hasStrictRight g (splitParentMap hX hj hbud up vp w)) ∧
      (hasStrictLeft h w → hasStrictLeft g (splitParentMap hX hj hbud up vp w)) := by
    intro h hh w
    have hm := (Finset.mem_filter.mp hh).2
    exact parent_emitRankK_weak_to_strict (Nat.le_of_lt hj) up vp K hK1 h w g
      (fun x => parent_emitRankK_length_le hX hj hbud up vp x.1 x.2)
      hm.1 hm.2.1 hm.2.2.2.2.1
  -- Handle `rMass Q g = 0` or `lMass Q g = 0`
  by_cases hr0 : rMass Q g = 0
  · have hzero : ∀ h ∈ H_gb, rMass P h = 0 := by
      intro h hh
      have hle : rMass P h ≤ rMass Q g := by
        rw [rMass_mapWordLaw]
        unfold rMass
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hparent_imp h hh w).1 (Finset.mem_filter.mp hw).2⟩
      exact le_antisymm (hle.trans (le_of_eq hr0)) (rMass_nonneg P h)
    have hlhs : ∑ h ∈ H_gb, Real.sqrt (rMass P h * lMass P h) = 0 :=
      Finset.sum_eq_zero fun h hh => by rw [hzero h hh, zero_mul, Real.sqrt_zero]
    rw [hlhs, hr0, zero_mul, Real.sqrt_zero, mul_zero, zero_mul]
  by_cases hl0 : lMass Q g = 0
  · have hzero : ∀ h ∈ H_gb, lMass P h = 0 := by
      intro h hh
      have hle : lMass P h ≤ lMass Q g := by
        rw [lMass_mapWordLaw]
        unfold lMass
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hparent_imp h hh w).2 (Finset.mem_filter.mp hw).2⟩
      exact le_antisymm (hle.trans (le_of_eq hl0)) (lMass_nonneg P h)
    have hlhs : ∑ h ∈ H_gb, Real.sqrt (rMass P h * lMass P h) = 0 :=
      Finset.sum_eq_zero fun h hh => by rw [hzero h hh, mul_zero, Real.sqrt_zero]
    rw [hlhs, hl0, mul_zero, Real.sqrt_zero, mul_zero, zero_mul]
  have hr_pos : 0 < rMass Q g := lt_of_le_of_ne (rMass_nonneg Q g) (Ne.symm hr0)
  have hl_pos : 0 < lMass Q g := lt_of_le_of_ne (lMass_nonneg Q g) (Ne.symm hl0)
  -- All `h ∈ H_gb` have the exact same level-`(j + 1)` child block symbol
  have hsame_child : ∀ h₁ ∈ H_gb, ∀ h₂ ∈ H_gb,
      blockProj a (j + 1) hj (lastSym h₁) = blockProj a (j + 1) hj (lastSym h₂) := by
    intro h₁ hh₁ h₂ hh₂
    have m₁ := (Finset.mem_filter.mp hh₁).2
    have m₂ := (Finset.mem_filter.mp hh₂).2
    have hpar : ∀ h ∈ H_gb, blockProj a j (Nat.le_of_lt hj) (lastSym h) = lastSym g := by
      intro h hh
      have m := (Finset.mem_filter.mp hh).2
      have hh_ne : projList a j (Nat.le_of_lt hj) h.1 ≠ [] := by
        simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)]
      have hap : ageFilterPred up vp (projList a j (Nat.le_of_lt hj) h.1) = true := by
        simp [ageFilterPred, m.1]
      have hfh_ne : ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1) ≠ [] :=
        prefFilter_ne_nil_of_pred_true _ hh_ne hap
      have hfh_last : (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)).getLast hfh_ne =
          (projList a j (Nat.le_of_lt hj) h.1).getLast hh_ne :=
        prefFilter_getLast_of_pred_true _ hh_ne hap
      rcases emitRankK_ne_nil_and_getLast hK1 _ hfh_ne m.2.1 with ⟨he_ne, he_last⟩
      have hgl : lastSym g = (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1))).getLast he_ne := by
        change g.1.getLast _ = _
        congr 1; exact m.2.2.2.2.1.symm
      rw [hgl, he_last, hfh_last, projList_getLast (Nat.le_of_lt hj)]
      rfl
    exact blockProj_child_eq_of_parent_and_half hj
      ((hpar h₁ hh₁).trans (hpar h₂ hh₂).symm)
      (m₁.2.2.2.2.2.trans m₂.2.2.2.2.2.symm)
  -- For each `h ∈ H_gb`, define `u(h) : NeWord (2 ^ (a - (j + 1))) M`
  have hu_valid : ∀ h ∈ H_gb,
      let kh := projAgeKeep a (j + 1) hj uc vc h.1
      let rh := tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1))
      1 ≤ ((kh.drop (kh.length - rh)).map (withinBlock a j hj)).length ∧
      ((kh.drop (kh.length - rh)).map (withinBlock a j hj)).length ≤ M := by
    intro h hh kh rh
    have m := (Finset.mem_filter.mp hh).2
    have hkh_len : kh.length = (ageFilter uc vc (projList a (j + 1) hj h.1)).length :=
      projAgeKeep_length a (j + 1) hj uc vc h.1
    have hh_ne : projList a (j + 1) hj h.1 ≠ [] := by
      simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)]
    have hfh_ne : ageFilter uc vc (projList a (j + 1) hj h.1) ≠ [] :=
      prefFilter_ne_nil_of_pred_true _ hh_ne (by simp [ageFilterPred, m.2.2.1])
    have hrh_pos : 1 ≤ rh := tailRunLen_pos hfh_ne
    have hrh_le_len : rh ≤ kh.length := by rw [hkh_len]; exact tailRunLen_le_length _
    have hrh_le_M : rh ≤ M := m.2.2.2.1
    simp only [List.length_map, List.length_drop]
    omega
  let mkU : NeWord (2 ^ a) m → NeWord (2 ^ (a - (j + 1))) M := fun h =>
    if hm : h ∈ H_gb then
      let kh := projAgeKeep a (j + 1) hj uc vc h.1
      let rh := tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1))
      ⟨(kh.drop (kh.length - rh)).map (withinBlock a j hj), hu_valid h hm⟩
    else ⟨[⟨0, Nat.one_le_two_pow⟩], le_rfl, hM1⟩
  -- Helper lemma: `lastSym (mkU h) = withinBlock a j hj (lastSym h)` for `h ∈ H_gb`
  have hlast_u : ∀ h ∈ H_gb, lastSym (mkU h) = withinBlock a j hj (lastSym h) := by
    intro h hh
    have m := (Finset.mem_filter.mp hh).2
    let kh := projAgeKeep a (j + 1) hj uc vc h.1
    let rh := tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1))
    have hh_orig_ne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
    have hpred : projAgePred a (j + 1) hj uc vc h.1 = true := by simp [projAgePred, ageFilterPred, m.2.2.1]
    have hkh_ne : kh ≠ [] := prefFilter_ne_nil_of_pred_true _ hh_orig_ne hpred
    have hkh_last : kh.getLast hkh_ne = lastSym h := prefFilter_getLast_of_pred_true _ hh_orig_ne hpred
    have hu_len_pos : 1 ≤ (kh.drop (kh.length - rh)).length := by
      have htmp := (hu_valid h hh).1
      simp only [List.length_map] at htmp
      exact htmp
    have hdrop_ne : kh.drop (kh.length - rh) ≠ [] := List.ne_nil_of_length_pos (by omega)
    change (mkU h).1.getLast _ = _
    have h1 : (mkU h).1 = (kh.drop (kh.length - rh)).map (withinBlock a j hj) := by simp [mkU, hh, kh, rh]
    have hmap_ne : (kh.drop (kh.length - rh)).map (withinBlock a j hj) ≠ [] := by
      intro hnil; exact hdrop_ne (List.map_eq_nil_iff.mp hnil)
    have h2 : (mkU h).1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (mkU h).2.1)) =
        ((kh.drop (kh.length - rh)).map (withinBlock a j hj)).getLast hmap_ne := by
      congr 1
    rw [h2, List.getLast_map, List.getLast_drop hdrop_ne, hkh_last]
  -- Define right and left child run extraction maps `φR, φL : Word (2 ^ a) m → Word (2 ^ (a - (j + 1))) M`
  let qualR : Word (2 ^ a) m → Finset (NeWord (2 ^ a) m) := fun w =>
    H_gb.filter (fun h => hasStrictRight h w)
  let qualL : Word (2 ^ a) m → Finset (NeWord (2 ^ a) m) := fun w =>
    H_gb.filter (fun h => hasStrictLeft h w)
  have hpos_of_mem : ∀ (w : Word (2 ^ a) m) (h : NeWord (2 ^ a) m),
      h ∈ H_gb → h.1 <+: w.1 →
      (ageFilter uc vc (projList a (j + 1) hj h.1)).length - 1 <
        (ageFilter uc vc (projList a (j + 1) hj w.1)).length := by
    intro w h hh hpref
    have m := (Finset.mem_filter.mp hh).2
    have hne : projList a (j + 1) hj h.1 ≠ [] := by
      simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)]
    have hfh_ne : ageFilter uc vc (projList a (j + 1) hj h.1) ≠ [] :=
      prefFilter_ne_nil_of_pred_true _ hne (by simp [ageFilterPred, m.2.2.1])
    have h1 : 1 ≤ (ageFilter uc vc (projList a (j + 1) hj h.1)).length := List.length_pos_of_ne_nil hfh_ne
    have h2 : (ageFilter uc vc (projList a (j + 1) hj h.1)).length ≤
        (ageFilter uc vc (projList a (j + 1) hj w.1)).length :=
      (ageFilter_prefix_mono uc vc (projList_prefix hj hpref)).length_le
    omega
  let φR : Word (2 ^ a) m → Word (2 ^ (a - (j + 1))) M := fun w =>
    if hne : (qualR w).Nonempty then
      let h₀ := hne.choose
      have hh₀ : h₀ ∈ H_gb := (Finset.mem_filter.mp hne.choose_spec).1
      have hpref₀ : h₀.1 <+: w.1 := by
        rcases (Finset.mem_filter.mp hne.choose_spec).2 with ⟨s, hs, _⟩
        exact ⟨s, hs.symm⟩
      let kw := projAgeKeep a (j + 1) hj uc vc w.1
      let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
      let pos := (ageFilter uc vc (projList a (j + 1) hj h₀.1)).length - 1
      let st := runStart fw pos
      let en := runEnd fw pos (hpos_of_mem w h₀ hh₀ hpref₀)
      ⟨((kw.drop st).take (min (en - st) M)).map (withinBlock a j hj), by simp⟩
    else ⟨[], Nat.zero_le M⟩
  let φL : Word (2 ^ a) m → Word (2 ^ (a - (j + 1))) M := fun w =>
    if hne : (qualL w).Nonempty then
      let h₀ := hne.choose
      have hh₀ : h₀ ∈ H_gb := (Finset.mem_filter.mp hne.choose_spec).1
      have hpref₀ : h₀.1 <+: w.1 := by
        rcases (Finset.mem_filter.mp hne.choose_spec).2 with ⟨s, hs, _⟩
        exact ⟨s, hs.symm⟩
      let kw := projAgeKeep a (j + 1) hj uc vc w.1
      let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
      let pos := (ageFilter uc vc (projList a (j + 1) hj h₀.1)).length - 1
      let st := runStart fw pos
      let en := runEnd fw pos (hpos_of_mem w h₀ hh₀ hpref₀)
      ⟨((kw.drop st).take (min (en - st) M)).map (withinBlock a j hj), by simp⟩
    else ⟨[], Nat.zero_le M⟩
  -- Key property 1 (Right): `h ∈ H_gb ∧ hasStrictRight h w → hasStrictRight (mkU h) (φR w)`
  have hR_strict : ∀ h ∈ H_gb, ∀ w : Word (2 ^ a) m,
      hasStrictRight h w → hasStrictRight (mkU h) (φR w) := by
    intro h hh w hsr
    have hmem_q : h ∈ qualR w := Finset.mem_filter.mpr ⟨hh, hsr⟩
    have hne : (qualR w).Nonempty := ⟨h, hmem_q⟩
    let h₀ := hne.choose
    have hh₀_q : h₀ ∈ qualR w := hne.choose_spec
    have hh₀ : h₀ ∈ H_gb := (Finset.mem_filter.mp hh₀_q).1
    have hsr₀ : hasStrictRight h₀ w := (Finset.mem_filter.mp hh₀_q).2
    rcases hsr with ⟨suf, hw_eq, hgt⟩
    have hpref : h.1 <+: w.1 := ⟨suf, hw_eq.symm⟩
    have hpref₀ : h₀.1 <+: w.1 := by rcases hsr₀ with ⟨s₀, hs₀, _⟩; exact ⟨s₀, hs₀.symm⟩
    let kw := projAgeKeep a (j + 1) hj uc vc w.1
    let kh := projAgeKeep a (j + 1) hj uc vc h.1
    let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
    let fh := ageFilter uc vc (projList a (j + 1) hj h.1)
    let pos := fh.length - 1
    let pos₀ := (ageFilter uc vc (projList a (j + 1) hj h₀.1)).length - 1
    have hpos : pos < fw.length := hpos_of_mem w h hh hpref
    have hpos₀ : pos₀ < fw.length := hpos_of_mem w h₀ hh₀ hpref₀
    have hrun_eq : runStart fw pos₀ = runStart fw pos ∧ runEnd fw pos₀ hpos₀ = runEnd fw pos hpos := by
      have m := (Finset.mem_filter.mp hh).2
      have m₀ := (Finset.mem_filter.mp hh₀).2
      by_cases hle : h₀.1.length ≤ h.1.length
      · rcases same_child_run_of_prefix_right hj uc vc m₀.2.2.1 m.2.2.1
            (hsame_child h₀ hh₀ h hh) hsr₀ hpref hle with ⟨_, _, hst, hen⟩
        exact ⟨hst, hen⟩
      · rcases same_child_run_of_prefix_right hj uc vc m.2.2.1 m₀.2.2.1
            (hsame_child h hh h₀ hh₀) ⟨suf, hw_eq, hgt⟩ hpref₀ (by omega) with ⟨_, _, hst, hen⟩
        exact ⟨hst.symm, hen.symm⟩
    have hφ_eq : (φR w).1 = ((kw.drop (runStart fw pos)).take (min (runEnd fw pos hpos - runStart fw pos) M)).map (withinBlock a j hj) := by
      have hdef : (φR w).1 = ((kw.drop (runStart fw pos₀)).take (min (runEnd fw pos₀ hpos₀ - runStart fw pos₀) M)).map (withinBlock a j hj) := by
        simp only [φR, hne, ↓reduceDIte]
        rfl
      rw [hdef, hrun_eq.1, hrun_eq.2]
    have hm_h := (Finset.mem_filter.mp hh).2
    rcases child_run_slice_decomp hj uc vc h w suf hw_eq hm_h.2.2.1 hm_h.2.2.2.1 hpos with
      ⟨suf_out, hslice, hsuf_prop⟩
    refine ⟨suf_out.map (withinBlock a j hj), ?_, ?_⟩
    · rw [hφ_eq, hslice, List.map_append]
      have hu_eq : (mkU h).1 = (kh.drop (kh.length - tailRunLen fh)).map (withinBlock a j hj) := by
        simp [mkU, hh, kh, fh]
      rw [hu_eq]
    · intro x hx
      rw [hlast_u h hh]
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      rcases hsuf_prop d hd with ⟨hd_suf, hsame_d⟩
      exact withinBlock_lt_of_same_child hj hsame_d.symm (hgt d hd_suf)
  -- Key property 1 (Left): symmetric
  have hL_strict : ∀ h ∈ H_gb, ∀ w : Word (2 ^ a) m,
      hasStrictLeft h w → hasStrictLeft (mkU h) (φL w) := by
    intro h hh w hsl
    have hmem_q : h ∈ qualL w := Finset.mem_filter.mpr ⟨hh, hsl⟩
    have hne : (qualL w).Nonempty := ⟨h, hmem_q⟩
    let h₀ := hne.choose
    have hh₀_q : h₀ ∈ qualL w := hne.choose_spec
    have hh₀ : h₀ ∈ H_gb := (Finset.mem_filter.mp hh₀_q).1
    have hsl₀ : hasStrictLeft h₀ w := (Finset.mem_filter.mp hh₀_q).2
    rcases hsl with ⟨suf, hw_eq, hlt⟩
    have hpref : h.1 <+: w.1 := ⟨suf, hw_eq.symm⟩
    have hpref₀ : h₀.1 <+: w.1 := by rcases hsl₀ with ⟨s₀, hs₀, _⟩; exact ⟨s₀, hs₀.symm⟩
    let kw := projAgeKeep a (j + 1) hj uc vc w.1
    let kh := projAgeKeep a (j + 1) hj uc vc h.1
    let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
    let fh := ageFilter uc vc (projList a (j + 1) hj h.1)
    let pos := fh.length - 1
    let pos₀ := (ageFilter uc vc (projList a (j + 1) hj h₀.1)).length - 1
    have hpos : pos < fw.length := hpos_of_mem w h hh hpref
    have hpos₀ : pos₀ < fw.length := hpos_of_mem w h₀ hh₀ hpref₀
    have hrun_eq : runStart fw pos₀ = runStart fw pos ∧ runEnd fw pos₀ hpos₀ = runEnd fw pos hpos := by
      have m := (Finset.mem_filter.mp hh).2
      have m₀ := (Finset.mem_filter.mp hh₀).2
      by_cases hle : h₀.1.length ≤ h.1.length
      · rcases same_child_run_of_prefix_left hj uc vc m₀.2.2.1 m.2.2.1
            (hsame_child h₀ hh₀ h hh) hsl₀ hpref hle with ⟨_, _, hst, hen⟩
        exact ⟨hst, hen⟩
      · rcases same_child_run_of_prefix_left hj uc vc m.2.2.1 m₀.2.2.1
            (hsame_child h hh h₀ hh₀) ⟨suf, hw_eq, hlt⟩ hpref₀ (by omega) with ⟨_, _, hst, hen⟩
        exact ⟨hst.symm, hen.symm⟩
    have hφ_eq : (φL w).1 = ((kw.drop (runStart fw pos)).take (min (runEnd fw pos hpos - runStart fw pos) M)).map (withinBlock a j hj) := by
      have hdef : (φL w).1 = ((kw.drop (runStart fw pos₀)).take (min (runEnd fw pos₀ hpos₀ - runStart fw pos₀) M)).map (withinBlock a j hj) := by
        simp only [φL, hne, ↓reduceDIte]
        rfl
      rw [hdef, hrun_eq.1, hrun_eq.2]
    have hm_h := (Finset.mem_filter.mp hh).2
    rcases child_run_slice_decomp hj uc vc h w suf hw_eq hm_h.2.2.1 hm_h.2.2.2.1 hpos with
      ⟨suf_out, hslice, hsuf_prop⟩
    refine ⟨suf_out.map (withinBlock a j hj), ?_, ?_⟩
    · rw [hφ_eq, hslice, List.map_append]
      have hu_eq : (mkU h).1 = (kh.drop (kh.length - tailRunLen fh)).map (withinBlock a j hj) := by
        simp [mkU, hh, kh, fh]
      rw [hu_eq]
    · intro x hx
      rw [hlast_u h hh]
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      rcases hsuf_prop d hd with ⟨hd_suf, hsame_d⟩
      exact withinBlock_lt_of_same_child hj hsame_d (hlt d hd_suf)
  -- Key property 2: Disjointness of strict right (resp. left) events across distinct `h ∈ H_gb` with equal `mkU h`
  have hR_disj : ∀ (u : NeWord (2 ^ (a - (j + 1))) M),
      ∀ h₁ ∈ H_gb.filter (fun h => mkU h = u), ∀ h₂ ∈ H_gb.filter (fun h => mkU h = u), h₁ ≠ h₂ →
        ∀ w : Word (2 ^ a) m, ¬ (hasStrictRight h₁ w ∧ hasStrictRight h₂ w) := by
    intro u h₁ hh₁ h₂ hh₂ hne w ⟨hr₁, hr₂⟩
    have hm₁ := Finset.mem_filter.mp hh₁
    have hm₂ := Finset.mem_filter.mp hh₂
    have m₁ := (Finset.mem_filter.mp hm₁.1).2
    have m₂ := (Finset.mem_filter.mp hm₂.1).2
    have hp₁ : h₁.1 <+: w.1 := by rcases hr₁ with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
    have hp₂ : h₂.1 <+: w.1 := by rcases hr₂ with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
    let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
    let fh₁ := ageFilter uc vc (projList a (j + 1) hj h₁.1)
    let fh₂ := ageFilter uc vc (projList a (j + 1) hj h₂.1)
    have hst_eq : runStart fw (fh₁.length - 1) = runStart fw (fh₂.length - 1) := by
      by_cases hle : h₁.1.length ≤ h₂.1.length
      · exact (same_child_run_of_prefix_right hj uc vc m₁.2.2.1 m₂.2.2.1
          (hsame_child h₁ hm₁.1 h₂ hm₂.1) hr₁ hp₂ hle).2.2.1
      · exact (same_child_run_of_prefix_right hj uc vc m₂.2.2.1 m₁.2.2.1
          (hsame_child h₂ hm₂.1 h₁ hm₁.1) hr₂ hp₁ (by omega)).2.2.1.symm
    -- Show `runStart fw (fhᵢ.length - 1) + u.1.length = fhᵢ.length`
    have hlen_u_eq : ∀ h ∈ H_gb.filter (fun h => mkU h = u), h.1 <+: w.1 →
        runStart fw ((ageFilter uc vc (projList a (j + 1) hj h.1)).length - 1) + u.1.length =
          (ageFilter uc vc (projList a (j + 1) hj h.1)).length := by
      intro h hh hpw
      have hm := Finset.mem_filter.mp hh
      have m := (Finset.mem_filter.mp hm.1).2
      let fh := ageFilter uc vc (projList a (j + 1) hj h.1)
      have hfh_ne : fh ≠ [] :=
        prefFilter_ne_nil_of_pred_true _
          (by simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)])
          (by simp [ageFilterPred, m.2.2.1])
      have hlen_pos : 1 ≤ fh.length := List.length_pos_of_ne_nil hfh_ne
      have htake : fw.take (fh.length - 1 + 1) = fh := by
        have hpf : fh <+: fw := ageFilter_prefix_mono uc vc (projList_prefix hj hpw)
        rcases hpf with ⟨r, hr⟩
        have hpos1 : fh.length - 1 + 1 = fh.length := by omega
        rw [hpos1, ← hr, List.take_left]
      have hkh_len : (projAgeKeep a (j + 1) hj uc vc h.1).length = fh.length :=
        projAgeKeep_length a (j + 1) hj uc vc h.1
      have htrl_le : tailRunLen fh ≤ fh.length := tailRunLen_le_length fh
      have hu_len : u.1.length = tailRunLen fh := by
        have htmp := congrArg (fun x : NeWord _ _ => x.1.length) hm.2
        dsimp only [mkU] at htmp
        simp only [hm.1, ↓reduceDIte, List.length_map, List.length_drop, hkh_len] at htmp
        change fh.length - (fh.length - tailRunLen fh) = u.1.length at htmp
        omega
      change (fh.length - 1 + 1) - tailRunLen (fw.take (fh.length - 1 + 1)) + u.1.length = fh.length
      rw [htake, hu_len]
      omega
    have hfh_len_eq : fh₁.length = fh₂.length := by
      have e1 : runStart fw (fh₁.length - 1) + u.1.length = fh₁.length := hlen_u_eq h₁ hh₁ hp₁
      have e2 : runStart fw (fh₂.length - 1) + u.1.length = fh₂.length := hlen_u_eq h₂ hh₂ hp₂
      omega
    have hkh_len_eq : (projAgeKeep a (j + 1) hj uc vc h₁.1).length =
        (projAgeKeep a (j + 1) hj uc vc h₂.1).length := by
      rw [projAgeKeep_length, projAgeKeep_length]; exact hfh_len_eq
    have h₁_ne : h₁.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁.2.1)
    have h₂_ne : h₂.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₂.2.1)
    have hpr₁ : projAgePred a (j + 1) hj uc vc h₁.1 = true := by simp [projAgePred, ageFilterPred, m₁.2.2.1]
    have hpr₂ : projAgePred a (j + 1) hj uc vc h₂.1 = true := by simp [projAgePred, ageFilterPred, m₂.2.2.1]
    have hne_l : h₁.1 ≠ h₂.1 := fun h => hne (Subtype.ext h)
    rcases hp₁ with ⟨s₁, hs₁⟩
    rcases hp₂ with ⟨s₂, hs₂⟩
    by_cases hle : h₁.1.length ≤ h₂.1.length
    · have hp12 : h₁.1 <+: h₂.1 := by
        have e1 : h₁.1 = w.1.take h₁.1.length := by rw [← hs₁, List.take_left]
        have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hs₂, List.take_left]
        rw [e1, e2]; exact List.take_prefix_take_left hle
      have hlt := prefFilter_length_lt_of_strict_prefix (projAgePred a (j + 1) hj uc vc) hp12 hne_l h₂_ne hpr₂
      change (projAgeKeep a (j + 1) hj uc vc h₁.1).length < (projAgeKeep a (j + 1) hj uc vc h₂.1).length at hlt
      omega
    · have hp21 : h₂.1 <+: h₁.1 := by
        have e1 : h₁.1 = w.1.take h₁.1.length := by rw [← hs₁, List.take_left]
        have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hs₂, List.take_left]
        rw [e1, e2]; exact List.take_prefix_take_left (by omega)
      have hlt := prefFilter_length_lt_of_strict_prefix (projAgePred a (j + 1) hj uc vc) hp21 (Ne.symm hne_l) h₁_ne hpr₁
      change (projAgeKeep a (j + 1) hj uc vc h₂.1).length < (projAgeKeep a (j + 1) hj uc vc h₁.1).length at hlt
      omega
  have hL_disj : ∀ (u : NeWord (2 ^ (a - (j + 1))) M),
      ∀ h₁ ∈ H_gb.filter (fun h => mkU h = u), ∀ h₂ ∈ H_gb.filter (fun h => mkU h = u), h₁ ≠ h₂ →
        ∀ w : Word (2 ^ a) m, ¬ (hasStrictLeft h₁ w ∧ hasStrictLeft h₂ w) := by
    intro u h₁ hh₁ h₂ hh₂ hne w ⟨hl₁, hl₂⟩
    have hm₁ := Finset.mem_filter.mp hh₁
    have hm₂ := Finset.mem_filter.mp hh₂
    have m₁ := (Finset.mem_filter.mp hm₁.1).2
    have m₂ := (Finset.mem_filter.mp hm₂.1).2
    have hp₁ : h₁.1 <+: w.1 := by rcases hl₁ with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
    have hp₂ : h₂.1 <+: w.1 := by rcases hl₂ with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
    let fw := ageFilter uc vc (projList a (j + 1) hj w.1)
    let fh₁ := ageFilter uc vc (projList a (j + 1) hj h₁.1)
    let fh₂ := ageFilter uc vc (projList a (j + 1) hj h₂.1)
    have hst_eq : runStart fw (fh₁.length - 1) = runStart fw (fh₂.length - 1) := by
      by_cases hle : h₁.1.length ≤ h₂.1.length
      · exact (same_child_run_of_prefix_left hj uc vc m₁.2.2.1 m₂.2.2.1
          (hsame_child h₁ hm₁.1 h₂ hm₂.1) hl₁ hp₂ hle).2.2.1
      · exact (same_child_run_of_prefix_left hj uc vc m₂.2.2.1 m₁.2.2.1
          (hsame_child h₂ hm₂.1 h₁ hm₁.1) hl₂ hp₁ (by omega)).2.2.1.symm
    have hlen_u_eq : ∀ h ∈ H_gb.filter (fun h => mkU h = u), h.1 <+: w.1 →
        runStart fw ((ageFilter uc vc (projList a (j + 1) hj h.1)).length - 1) + u.1.length =
          (ageFilter uc vc (projList a (j + 1) hj h.1)).length := by
      intro h hh hpw
      have hm := Finset.mem_filter.mp hh
      have m := (Finset.mem_filter.mp hm.1).2
      let fh := ageFilter uc vc (projList a (j + 1) hj h.1)
      have hfh_ne : fh ≠ [] :=
        prefFilter_ne_nil_of_pred_true _
          (by simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)])
          (by simp [ageFilterPred, m.2.2.1])
      have hlen_pos : 1 ≤ fh.length := List.length_pos_of_ne_nil hfh_ne
      have htake : fw.take (fh.length - 1 + 1) = fh := by
        have hpf : fh <+: fw := ageFilter_prefix_mono uc vc (projList_prefix hj hpw)
        rcases hpf with ⟨r, hr⟩
        have hpos1 : fh.length - 1 + 1 = fh.length := by omega
        rw [hpos1, ← hr, List.take_left]
      have hkh_len : (projAgeKeep a (j + 1) hj uc vc h.1).length = fh.length :=
        projAgeKeep_length a (j + 1) hj uc vc h.1
      have htrl_le : tailRunLen fh ≤ fh.length := tailRunLen_le_length fh
      have hu_len : u.1.length = tailRunLen fh := by
        have htmp := congrArg (fun x : NeWord _ _ => x.1.length) hm.2
        dsimp only [mkU] at htmp
        simp only [hm.1, ↓reduceDIte, List.length_map, List.length_drop, hkh_len] at htmp
        change fh.length - (fh.length - tailRunLen fh) = u.1.length at htmp
        omega
      change (fh.length - 1 + 1) - tailRunLen (fw.take (fh.length - 1 + 1)) + u.1.length = fh.length
      rw [htake, hu_len]
      omega
    have hfh_len_eq : fh₁.length = fh₂.length := by
      have e1 : runStart fw (fh₁.length - 1) + u.1.length = fh₁.length := hlen_u_eq h₁ hh₁ hp₁
      have e2 : runStart fw (fh₂.length - 1) + u.1.length = fh₂.length := hlen_u_eq h₂ hh₂ hp₂
      omega
    have hkh_len_eq : (projAgeKeep a (j + 1) hj uc vc h₁.1).length =
        (projAgeKeep a (j + 1) hj uc vc h₂.1).length := by
      rw [projAgeKeep_length, projAgeKeep_length]; exact hfh_len_eq
    have h₁_ne : h₁.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁.2.1)
    have h₂_ne : h₂.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₂.2.1)
    have hpr₁ : projAgePred a (j + 1) hj uc vc h₁.1 = true := by simp [projAgePred, ageFilterPred, m₁.2.2.1]
    have hpr₂ : projAgePred a (j + 1) hj uc vc h₂.1 = true := by simp [projAgePred, ageFilterPred, m₂.2.2.1]
    have hne_l : h₁.1 ≠ h₂.1 := fun h => hne (Subtype.ext h)
    rcases hp₁ with ⟨s₁, hs₁⟩
    rcases hp₂ with ⟨s₂, hs₂⟩
    by_cases hle : h₁.1.length ≤ h₂.1.length
    · have hp12 : h₁.1 <+: h₂.1 := by
        have e1 : h₁.1 = w.1.take h₁.1.length := by rw [← hs₁, List.take_left]
        have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hs₂, List.take_left]
        rw [e1, e2]; exact List.take_prefix_take_left hle
      have hlt := prefFilter_length_lt_of_strict_prefix (projAgePred a (j + 1) hj uc vc) hp12 hne_l h₂_ne hpr₂
      change (projAgeKeep a (j + 1) hj uc vc h₁.1).length < (projAgeKeep a (j + 1) hj uc vc h₂.1).length at hlt
      omega
    · have hp21 : h₂.1 <+: h₁.1 := by
        have e1 : h₁.1 = w.1.take h₁.1.length := by rw [← hs₁, List.take_left]
        have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hs₂, List.take_left]
        rw [e1, e2]; exact List.take_prefix_take_left (by omega)
      have hlt := prefFilter_length_lt_of_strict_prefix (projAgePred a (j + 1) hj uc vc) hp21 (Ne.symm hne_l) h₁_ne hpr₁
      change (projAgeKeep a (j + 1) hj uc vc h₂.1).length < (projAgeKeep a (j + 1) hj uc vc h₁.1).length at hlt
      omega
  -- Construct conditional laws `PcondR`, `PcondL` on `Word (2 ^ a) m`, pushforward via `φR, φL`, and mix
  let PcondR : WordLaw (2 ^ a) m :=
    { prob := fun w => if hasStrictRight g (splitParentMap hX hj hbud up vp w) then P.prob w / rMass Q g else 0
      nonneg := fun w => by split_ifs; exact div_nonneg (P.nonneg w) (le_of_lt hr_pos); exact le_rfl
      sum_eq_one := by
        rw [← Finset.sum_filter, ← Finset.sum_div, ← rMass_mapWordLaw]
        exact div_self (ne_of_gt hr_pos) }
  let PcondL : WordLaw (2 ^ a) m :=
    { prob := fun w => if hasStrictLeft g (splitParentMap hX hj hbud up vp w) then P.prob w / lMass Q g else 0
      nonneg := fun w => by split_ifs; exact div_nonneg (P.nonneg w) (le_of_lt hl_pos); exact le_rfl
      sum_eq_one := by
        rw [← Finset.sum_filter, ← Finset.sum_div, ← lMass_mapWordLaw]
        exact div_self (ne_of_gt hl_pos) }
  let QR : WordLaw (2 ^ (a - (j + 1))) M := mapWordLaw φR PcondR
  let QL : WordLaw (2 ^ (a - (j + 1))) M := mapWordLaw φL PcondL
  let Qmix : WordLaw (2 ^ (a - (j + 1))) M :=
    { prob := fun w => (QR.prob w + QL.prob w) / 2
      nonneg := fun w => div_nonneg (add_nonneg (QR.nonneg w) (QL.nonneg w)) (by norm_num)
      sum_eq_one := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, QR.sum_eq_one, QL.sum_eq_one]
        norm_num }
  -- Bound `∑_{h ∈ H_gb, mkU h = u} rMass P h ≤ 2 * rMass Q g * rMass Qmix u`
  have hR_mix : ∀ u : NeWord (2 ^ (a - (j + 1))) M,
      ∑ h ∈ H_gb.filter (fun h => mkU h = u), rMass P h ≤ 2 * rMass Q g * rMass Qmix u := by
    intro u
    have h1 : rMass QR u / 2 ≤ rMass Qmix u := by
      unfold rMass Qmix
      dsimp only
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun w _ => ?_
      have := QL.nonneg w; linarith
    have h2' : ∑ h ∈ H_gb.filter (fun h => mkU h = u), rMass P h ≤ rMass Q g * rMass QR u := by
      rw [rMass_mapWordLaw φR PcondR u, Finset.mul_sum]
      unfold rMass
      rw [← Finset.sum_biUnion]
      · calc
          ∑ w ∈ (H_gb.filter (fun h => mkU h = u)).biUnion
              (fun h => Finset.univ.filter (fun w : Word (2 ^ a) m => hasStrictRight h w)), P.prob w
              = ∑ w ∈ (H_gb.filter (fun h => mkU h = u)).biUnion
                  (fun h => Finset.univ.filter (fun w : Word (2 ^ a) m => hasStrictRight h w)),
                    rMass Q g * PcondR.prob w := by
                refine Finset.sum_congr rfl fun w hw => ?_
                rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwr⟩
                have hm := Finset.mem_filter.mp hh
                have hsr_g := (hparent_imp h hm.1 w).1 (Finset.mem_filter.mp hwr).2
                simp only [PcondR, hsr_g, ↓reduceIte, mul_div_cancel₀ _ (ne_of_gt hr_pos)]
          _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Word (2 ^ a) m => hasStrictRight u (φR w)),
                rMass Q g * PcondR.prob w := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                  (fun w _ _ => mul_nonneg (le_of_lt hr_pos) (PcondR.nonneg w))
                intro w hw
                rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwr⟩
                have hm := Finset.mem_filter.mp hh
                have hst := hR_strict h hm.1 w (Finset.mem_filter.mp hwr).2
                rw [hm.2] at hst
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩
      · intro h₁ hh₁ h₂ hh₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hR_disj u h₁ hh₁ h₂ hh₂ hne w ⟨(Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2⟩
    calc
      ∑ h ∈ H_gb.filter (fun h => mkU h = u), rMass P h ≤ rMass Q g * rMass QR u := h2'
      _ = 2 * rMass Q g * (rMass QR u / 2) := by ring
      _ ≤ 2 * rMass Q g * rMass Qmix u :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (le_of_lt hr_pos))
  have hL_mix : ∀ u : NeWord (2 ^ (a - (j + 1))) M,
      ∑ h ∈ H_gb.filter (fun h => mkU h = u), lMass P h ≤ 2 * lMass Q g * lMass Qmix u := by
    intro u
    have h1 : lMass QL u / 2 ≤ lMass Qmix u := by
      unfold lMass Qmix
      dsimp only
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun w _ => ?_
      have := QR.nonneg w; linarith
    have h2' : ∑ h ∈ H_gb.filter (fun h => mkU h = u), lMass P h ≤ lMass Q g * lMass QL u := by
      rw [lMass_mapWordLaw φL PcondL u, Finset.mul_sum]
      unfold lMass
      rw [← Finset.sum_biUnion]
      · calc
          ∑ w ∈ (H_gb.filter (fun h => mkU h = u)).biUnion
              (fun h => Finset.univ.filter (fun w : Word (2 ^ a) m => hasStrictLeft h w)), P.prob w
              = ∑ w ∈ (H_gb.filter (fun h => mkU h = u)).biUnion
                  (fun h => Finset.univ.filter (fun w : Word (2 ^ a) m => hasStrictLeft h w)),
                    lMass Q g * PcondL.prob w := by
                refine Finset.sum_congr rfl fun w hw => ?_
                rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwl⟩
                have hm := Finset.mem_filter.mp hh
                have hsl_g := (hparent_imp h hm.1 w).2 (Finset.mem_filter.mp hwl).2
                simp only [PcondL, hsl_g, ↓reduceIte, mul_div_cancel₀ _ (ne_of_gt hl_pos)]
          _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Word (2 ^ a) m => hasStrictLeft u (φL w)),
                lMass Q g * PcondL.prob w := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                  (fun w _ _ => mul_nonneg (le_of_lt hl_pos) (PcondL.nonneg w))
                intro w hw
                rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwl⟩
                have hm := Finset.mem_filter.mp hh
                have hst := hL_strict h hm.1 w (Finset.mem_filter.mp hwl).2
                rw [hm.2] at hst
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩
      · intro h₁ hh₁ h₂ hh₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hL_disj u h₁ hh₁ h₂ hh₂ hne w ⟨(Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2⟩
    calc
      ∑ h ∈ H_gb.filter (fun h => mkU h = u), lMass P h ≤ lMass Q g * lMass QL u := h2'
      _ = 2 * lMass Q g * (lMass QL u / 2) := by ring
      _ ≤ 2 * lMass Q g * lMass Qmix u :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (le_of_lt hl_pos))
  -- Group `H_gb` by `u = mkU h`, apply Cauchy-Schwarz, and bound `geomCount Qmix ≤ AVal X / s`
  have hQmix_le : geomCount Qmix ≤ AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ) := by
    rw [le_div_iff₀' hs_pos]
    have hbud_child : (2 ^ (a - (j + 1))) ^ 2 * M ≤ X := by rw [hM_eq]; exact Nat.mul_div_le X _
    exact le_AVal hM1 hbud_child Qmix
  calc
    ∑ h ∈ H_gb, Real.sqrt (rMass P h * lMass P h)
        = ∑ u : NeWord (2 ^ (a - (j + 1))) M,
            ∑ h ∈ H_gb.filter (fun h => mkU h = u), Real.sqrt (rMass P h * lMass P h) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := H_gb) (t := Finset.univ) (g := mkU)
            (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ u : NeWord (2 ^ (a - (j + 1))) M,
          2 * Real.sqrt (rMass Q g * lMass Q g) * Real.sqrt (rMass Qmix u * lMass Qmix u) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hcs := sum_sqrt_mul_le_sqrt_mul_sum (H_gb.filter (fun h => mkU h = u))
            (rMass P) (lMass P) (fun h _ => rMass_nonneg P h) (fun h _ => lMass_nonneg P h)
          have hprod : (∑ h ∈ H_gb.filter (fun h => mkU h = u), rMass P h) *
              (∑ h ∈ H_gb.filter (fun h => mkU h = u), lMass P h) ≤
              (2 * rMass Q g * rMass Qmix u) * (2 * lMass Q g * lMass Qmix u) :=
            mul_le_mul (hR_mix u) (hL_mix u)
              (Finset.sum_nonneg fun h _ => lMass_nonneg P h)
              (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hr_pos)) (rMass_nonneg Qmix u))
          have hsq_eq : Real.sqrt ((2 * rMass Q g * rMass Qmix u) * (2 * lMass Q g * lMass Qmix u)) =
              2 * Real.sqrt (rMass Q g * lMass Q g) * Real.sqrt (rMass Qmix u * lMass Qmix u) := by
            have hre : (2 * rMass Q g * rMass Qmix u) * (2 * lMass Q g * lMass Qmix u) =
                (2 ^ 2) * ((rMass Q g * lMass Q g) * (rMass Qmix u * lMass Qmix u)) := by ring
            rw [hre, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
              Real.sqrt_mul (mul_nonneg (le_of_lt hr_pos) (le_of_lt hl_pos)), mul_assoc]
          exact hcs.trans ((Real.sqrt_le_sqrt hprod).trans (le_of_eq hsq_eq))
    _ = 2 * Real.sqrt (rMass Q g * lMass Q g) * geomCount Qmix := by
          rw [← Finset.mul_sum]; rfl
    _ ≤ 2 * Real.sqrt (rMass Q g * lMass Q g) * (AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hQmix_le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- `S3` (Eqs. 18–19): Single-split bound for fixed level `j < a`, parent age pair `(up, vp)`,
    and child age pair `(uc, vc)`. -/
theorem one_split_bound {X a j m : ℕ} (hX : 1 ≤ X) (hj : j < a)
    (hbud : (2 ^ a) ^ 2 * m ≤ X ^ 2) (P : WordLaw (2 ^ a) m)
    (up vp uc vc : ℕ) :
    let K : ℕ := X / (2 ^ (a - j)) ^ 2 + 1
    let M : ℕ := X / (2 ^ (a - (j + 1))) ^ 2
    let Q := mapWordLaw (splitParentMap hX hj hbud up vp) P
    ((2 ^ a : ℕ) : ℝ) *
      ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
        lastAgePair (projList a j (Nat.le_of_lt hj) h.1) = (up, vp) ∧
        K ≤ tailRunLen (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)) ∧
        lastAgePair (projList a (j + 1) hj h.1) = (uc, vc) ∧
        tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1)) ≤ M),
        Real.sqrt (rMass P h * lMass P h) ≤
      8 * ((2 ^ j : ℕ) : ℝ) * geomCount Q * AVal X := by
  intro K M Q
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  let H_sel := Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
    lastAgePair (projList a j (Nat.le_of_lt hj) h.1) = (up, vp) ∧
    K ≤ tailRunLen (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)) ∧
    lastAgePair (projList a (j + 1) hj h.1) = (uc, vc) ∧
    tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1)) ≤ M)
  change ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ H_sel, Real.sqrt (rMass P h * lMass P h) ≤
    8 * ((2 ^ j : ℕ) : ℝ) * geomCount Q * AVal X
  by_cases hH_ne : H_sel.Nonempty
  · obtain ⟨h₀, hh₀⟩ := hH_ne
    have hm₀ := (Finset.mem_filter.mp hh₀).2
    have hM1 : 1 ≤ M := by
      have hne : projList a (j + 1) hj h₀.1 ≠ [] := by
        simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₀.2.1)]
      have hfh_ne : ageFilter uc vc (projList a (j + 1) hj h₀.1) ≠ [] :=
        prefFilter_ne_nil_of_pred_true _ hne (by simp [ageFilterPred, hm₀.2.2.1])
      have := tailRunLen_pos hfh_ne; omega
    have hg_valid : ∀ h ∈ H_sel,
        1 ≤ (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1))).length ∧
        (emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1))).length ≤ X / (2 ^ j) ^ 2 := by
      intro h hh
      have hm := (Finset.mem_filter.mp hh).2
      have hne : projList a j (Nat.le_of_lt hj) h.1 ≠ [] := by
        simp [projList, List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)]
      have hfh_ne : ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1) ≠ [] :=
        prefFilter_ne_nil_of_pred_true _ hne (by simp [ageFilterPred, hm.1])
      rcases emitRankK_ne_nil_and_getLast hK1 _ hfh_ne hm.2.1 with ⟨he_ne, _⟩
      exact ⟨List.length_pos_of_ne_nil he_ne, parent_emitRankK_length_le hX hj hbud up vp h.1 h.2.2⟩
    let g₀ : NeWord (2 ^ j) (X / (2 ^ j) ^ 2) :=
      ⟨emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) h₀.1)), hg_valid h₀ hh₀⟩
    let mkGB : NeWord (2 ^ a) m → NeWord (2 ^ j) (X / (2 ^ j) ^ 2) × Bool := fun h =>
      if hm : h ∈ H_sel then
        (⟨emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)), hg_valid h hm⟩,
         halfBit a j hj (lastSym h))
      else (g₀, false)
    have hpart :
        ∑ h ∈ H_sel, Real.sqrt (rMass P h * lMass P h) =
          ∑ gb : NeWord (2 ^ j) (X / (2 ^ j) ^ 2) × Bool,
            ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
              lastAgePair (projList a j (Nat.le_of_lt hj) h.1) = (up, vp) ∧
              K ≤ tailRunLen (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)) ∧
              lastAgePair (projList a (j + 1) hj h.1) = (uc, vc) ∧
              tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1)) ≤ M ∧
              emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)) = gb.1.1 ∧
              halfBit a j hj (lastSym h) = gb.2),
              Real.sqrt (rMass P h * lMass P h) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := H_sel) (t := Finset.univ) (g := mkGB)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ⟨g, b⟩ _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext h
      simp only [H_sel, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hh, heq⟩
        have hh' : h ∈ H_sel := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
        simp only [mkGB, hh', ↓reduceDIte, Prod.mk.injEq] at heq
        exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, congrArg Subtype.val heq.1, heq.2⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hh' : h ∈ H_sel := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4⟩
        refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
        simp only [mkGB, hh', ↓reduceDIte, Prod.mk.injEq]
        exact ⟨Subtype.ext h5, h6⟩
    have hsum_gb :
        ∑ h ∈ H_sel, Real.sqrt (rMass P h * lMass P h) ≤
          4 * geomCount Q * (AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ)) := by
      rw [hpart]
      calc
        ∑ gb : NeWord (2 ^ j) (X / (2 ^ j) ^ 2) × Bool,
            ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
              lastAgePair (projList a j (Nat.le_of_lt hj) h.1) = (up, vp) ∧
              K ≤ tailRunLen (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)) ∧
              lastAgePair (projList a (j + 1) hj h.1) = (uc, vc) ∧
              tailRunLen (ageFilter uc vc (projList a (j + 1) hj h.1)) ≤ M ∧
              emitRankK K (ageFilter up vp (projList a j (Nat.le_of_lt hj) h.1)) = gb.1.1 ∧
              halfBit a j hj (lastSym h) = gb.2),
              Real.sqrt (rMass P h * lMass P h)
            ≤ ∑ gb : NeWord (2 ^ j) (X / (2 ^ j) ^ 2) × Bool,
                2 * Real.sqrt (rMass Q gb.1 * lMass Q gb.1) * (AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun ⟨g, b⟩ _ => one_split_gb_bound hX hj hbud P up vp uc vc rfl hM1 g b
        _ = ∑ g : NeWord (2 ^ j) (X / (2 ^ j) ^ 2), ∑ _b : Bool,
              2 * Real.sqrt (rMass Q g * lMass Q g) * (AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ)) :=
              Fintype.sum_prod_type _
        _ = ∑ g : NeWord (2 ^ j) (X / (2 ^ j) ^ 2),
              4 * Real.sqrt (rMass Q g * lMass Q g) * (AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Fintype.sum_bool]; ring
        _ = 4 * geomCount Q * (AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ)) := by
              unfold geomCount
              rw [Finset.mul_sum, Finset.sum_mul]
    have hpow_ns : ((2 ^ a : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) * ((2 ^ (a - (j + 1)) : ℕ) : ℝ) := by
      have hnat : 2 ^ a = 2 * 2 ^ j * 2 ^ (a - (j + 1)) := by
        have : 2 ^ a = 2 ^ (j + 1) * 2 ^ (a - (j + 1)) := by rw [← pow_add, Nat.add_sub_of_le hj]
        rw [this, pow_succ']
      exact_mod_cast hnat
    have hs_ne : ((2 ^ (a - (j + 1)) : ℕ) : ℝ) ≠ 0 := by positivity
    calc
      ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ H_sel, Real.sqrt (rMass P h * lMass P h)
          ≤ ((2 ^ a : ℕ) : ℝ) * (4 * geomCount Q * (AVal X / ((2 ^ (a - (j + 1)) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_gb (Nat.cast_nonneg _)
      _ = 8 * ((2 ^ j : ℕ) : ℝ) * geomCount Q * AVal X := by
            rw [hpow_ns]; field_simp [hs_ne]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hH_ne, Finset.sum_empty, mul_zero]
    have := geomCount_nonneg Q
    have := AVal_nonneg hX
    positivity

/-! ## Section 4 (`S4`): Initial Segment, Final Level, and `split_reverse_growth` (Eq. 17) -/

/-- Level-0 projection of any word is constant `0`, so its `ageFilter 0 0` has `tailRunLen = length`. -/
private lemma level_zero_rank {a : ℕ} (w : List (Fin (2 ^ a))) :
    let w0 := projList a 0 (Nat.zero_le a) w
    w0 = List.replicate w.length (0 : Fin (2 ^ 0)) ∧
    lastAgePair w0 = (0, 0) ∧
    ageFilter 0 0 w0 = w0 ∧
    tailRunLen w0 = w.length := by
  have hrep : ∀ xs : List (Fin (2 ^ a)), projList a 0 (Nat.zero_le a) xs =
      List.replicate xs.length (0 : Fin (2 ^ 0)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons c rest ih =>
        simp only [projList, List.map_cons, List.length_cons, List.replicate_succ]
        exact congrArg₂ List.cons (blockProj_zero a c) ih
  have hlast_rep : ∀ k : ℕ, lastAgePair (List.replicate k (0 : Fin (2 ^ 0))) = (0, 0) := by
    intro k
    cases k with
    | zero => simp [lastAgePair, lastAgeA, lastAgeJ]
    | succ k' =>
        have hrh : ∀ t : ℕ, runHeads (List.replicate (t + 1) (0 : Fin (2 ^ 0))) = [(0 : Fin (2 ^ 0))] := by
          intro t
          induction t with
          | zero => rfl
          | succ t' ih =>
              rw [List.replicate_succ, List.replicate_succ]
              simp only [runHeads, ↓reduceIte]
              simpa [List.replicate_succ] using ih
        have hne : List.replicate (k' + 1) (0 : Fin (2 ^ 0)) ≠ [] := by simp
        simp only [lastAgePair, lastAgeA, lastAgeJ, hne, ↓reduceDIte, hrh k', List.length_singleton,
          Nat.sub_self, ageA, ageJ, List.take_zero, distToPred_nil, Nat.log_one_right]
  have hfilt_rep : ∀ k : ℕ, ageFilter 0 0 (List.replicate k (0 : Fin (2 ^ 0))) =
      List.replicate k (0 : Fin (2 ^ 0)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih =>
        rw [List.replicate_succ', ageFilter_append_singleton, ← List.replicate_succ', hlast_rep, ih]
        simp only [↓reduceIte, ← List.replicate_succ']
  have htrl_rep : ∀ k : ℕ, tailRunLen (List.replicate k (0 : Fin (2 ^ 0))) = k := by
    intro k
    cases k with
    | zero => rfl
    | succ k' =>
        simpa using tailRunLen_pre_append_replicate ([] : List (Fin (2 ^ 0))) (0 : Fin (2 ^ 0))
          (Nat.succ_le_succ (Nat.zero_le _)) (fun h => absurd rfl h)
  intro w0
  refine ⟨hrep w, ?_, ?_, ?_⟩
  · dsimp only [w0]; rw [hrep w]; exact hlast_rep w.length
  · dsimp only [w0]; rw [hrep w]; exact hfilt_rep w.length
  · dsimp only [w0]; rw [hrep w]; exact htrl_rep w.length

private lemma initial_segment_bound_aux {X a m m0 : ℕ} (hX : 1 ≤ X) (hm0_eq : m0 = X / (2 ^ a) ^ 2)
    (P : WordLaw (2 ^ a) m) :
    ((2 ^ a : ℕ) : ℝ) *
      ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m => (2 ^ a) ^ 2 * h.1.length ≤ X),
        Real.sqrt (rMass P h * lMass P h) ≤ AVal X := by
  by_cases hm0 : m0 = 0
  · have hemp : Finset.univ.filter (fun h : NeWord (2 ^ a) m => (2 ^ a) ^ 2 * h.1.length ≤ X) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro h hh
      have hle : (2 ^ a) ^ 2 * h.1.length ≤ X := (Finset.mem_filter.mp hh).2
      have hdiv : h.1.length ≤ m0 := by
        rw [hm0_eq]; exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
      have := h.2.1; omega
    rw [hemp, Finset.sum_empty, mul_zero]
    exact AVal_nonneg hX
  have hm0_pos : 1 ≤ m0 := Nat.one_le_iff_ne_zero.mpr hm0
  let φ0 : Word (2 ^ a) m → Word (2 ^ a) m0 := fun w => ⟨w.1.take m0, by simp⟩
  let Q0 : WordLaw (2 ^ a) m0 := pushforwardLaw φ0 P
  have hbud0 : (2 ^ a) ^ 2 * m0 ≤ X := by rw [hm0_eq]; exact Nat.mul_div_le X _
  have hQ0_le : ((2 ^ a : ℕ) : ℝ) * geomCount Q0 ≤ AVal X := le_AVal hm0_pos hbud0 Q0
  let H0 := Finset.univ.filter (fun h : NeWord (2 ^ a) m => (2 ^ a) ^ 2 * h.1.length ≤ X)
  have hlen0 : ∀ h ∈ H0, h.1.length ≤ m0 := fun h hh => by
    rw [hm0_eq]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact (Finset.mem_filter.mp hh).2)
  let emb : NeWord (2 ^ a) m → NeWord (2 ^ a) m0 := fun h =>
    if hm : h ∈ H0 then ⟨h.1, h.2.1, hlen0 h hm⟩
    else ⟨[⟨0, Nat.one_le_two_pow⟩], le_rfl, hm0_pos⟩
  have hinj : Set.InjOn emb (H0 : Set (NeWord (2 ^ a) m)) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have hh₁' : h₁ ∈ H0 := hh₁
    have hh₂' : h₂ ∈ H0 := hh₂
    simp only [emb, hh₁', hh₂', ↓reduceDIte] at heq
    exact Subtype.ext (congrArg (fun x : NeWord (2 ^ a) m0 => x.1) heq)
  have hsum_le : ∑ h ∈ H0, Real.sqrt (rMass P h * lMass P h) ≤ geomCount Q0 := by
    calc
      ∑ h ∈ H0, Real.sqrt (rMass P h * lMass P h)
          ≤ ∑ h ∈ H0, Real.sqrt (rMass Q0 (emb h) * lMass Q0 (emb h)) := by
            refine Finset.sum_le_sum fun h hh => Real.sqrt_le_sqrt ?_
            have hle_m0 : h.1.length ≤ m0 := hlen0 h hh
            have hemb_val : (emb h).1 = h.1 := by simp [emb, hh]
            have hlast_eq : lastSym (emb h) = lastSym h := by
              change (emb h).1.getLast _ = h.1.getLast _
              congr 1
            have hR : rMass P h ≤ rMass Q0 (emb h) := by
              rw [rMass_pushforwardLaw]
              unfold rMass
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
              intro w hw
              rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, hgt⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.take (m0 - h.1.length), ?_, ?_⟩
              · dsimp only [φ0]
                rw [hs, List.take_append, List.take_of_length_le hle_m0, hemb_val]
              · intro x hx; rw [hlast_eq]; exact hgt x (List.mem_of_mem_take hx)
            have hL : lMass P h ≤ lMass Q0 (emb h) := by
              rw [lMass_pushforwardLaw]
              unfold lMass
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
              intro w hw
              rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, hlt⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.take (m0 - h.1.length), ?_, ?_⟩
              · dsimp only [φ0]
                rw [hs, List.take_append, List.take_of_length_le hle_m0, hemb_val]
              · intro x hx; rw [hlast_eq]; exact hlt x (List.mem_of_mem_take hx)
            exact mul_le_mul hR hL (lMass_nonneg P h) (rMass_nonneg Q0 (emb h))
      _ ≤ geomCount Q0 :=
            sum_le_univ_of_injOn emb (fun g => Real.sqrt (rMass Q0 g * lMass Q0 g))
              (fun _ => Real.sqrt_nonneg _) hinj
  exact (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)).trans hQ0_le

/-- Initial-segment bound: prefixes with `(2 ^ a) ^ 2 * h.1.length ≤ X` contribute at most `AVal X`. -/
private lemma initial_segment_bound {X a m : ℕ} (hX : 1 ≤ X) (P : WordLaw (2 ^ a) m) :
    ((2 ^ a : ℕ) : ℝ) *
      ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m => (2 ^ a) ^ 2 * h.1.length ≤ X),
        Real.sqrt (rMass P h * lMass P h) ≤ AVal X :=
  initial_segment_bound_aux hX rfl P

/-- Final-level bound helper with free parameter `mf = m / (X + 1)`. -/
private lemma final_level_pair_bound_aux {X a m mf : ℕ} (hX : 1 ≤ X)
    (hbud : (2 ^ a) ^ 2 * m ≤ X ^ 2) (hmf_eq : mf = m / (X + 1))
    (P : WordLaw (2 ^ a) m) (u v : ℕ) :
    ((2 ^ a : ℕ) : ℝ) *
      ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
        lastAgePair h.1 = (u, v) ∧ X < tailRunLen (ageFilter u v h.1)),
        Real.sqrt (rMass P h * lMass P h) ≤ AVal X := by
  let Kf := X + 1
  have hKf1 : 1 ≤ Kf := Nat.succ_le_succ (Nat.zero_le _)
  let Hf := Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
    lastAgePair h.1 = (u, v) ∧ X < tailRunLen (ageFilter u v h.1))
  change ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ Hf, Real.sqrt (rMass P h * lMass P h) ≤ AVal X
  have hlen_f : ∀ w : Word (2 ^ a) m, (emitRankK Kf (ageFilter u v w.1)).length ≤ mf := by
    intro w
    have h1 := emitRankK_length_bound hKf1 (ageFilter u v w.1)
    have h2 := (ageFilter_length_le u v w.1).trans w.2
    rw [hmf_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1.trans h2)
  by_cases hmf : mf = 0
  · have hemp : Hf = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro h hh
      have hm := (Finset.mem_filter.mp hh).2
      have hne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
      have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hne (by simp [ageFilterPred, hm.1])
      rcases emitRankK_ne_nil_and_getLast hKf1 _ hfh_ne hm.2 with ⟨he_ne, _⟩
      have hpos := List.length_pos_of_ne_nil he_ne
      have hle : (emitRankK Kf (ageFilter u v h.1)).length ≤ mf := hlen_f ⟨h.1, h.2.2⟩
      rw [hmf] at hle
      omega
    rw [hemp, Finset.sum_empty, mul_zero]
    exact AVal_nonneg hX
  have hmf1 : 1 ≤ mf := Nat.one_le_iff_ne_zero.mpr hmf
  let φf : Word (2 ^ a) m → Word (2 ^ a) mf := fun w => ⟨emitRankK Kf (ageFilter u v w.1), hlen_f w⟩
  let Qf : WordLaw (2 ^ a) mf := pushforwardLaw φf P
  have hbud_f : (2 ^ a) ^ 2 * mf ≤ X := by
    have h1 : (X + 1) * ((2 ^ a) ^ 2 * mf) ≤ X ^ 2 := by
      rw [hmf_eq]
      calc
        (X + 1) * ((2 ^ a) ^ 2 * (m / (X + 1))) = (2 ^ a) ^ 2 * ((X + 1) * (m / (X + 1))) := by ring
        _ ≤ (2 ^ a) ^ 2 * m := Nat.mul_le_mul_left _ (Nat.mul_div_le m (X + 1))
        _ ≤ X ^ 2 := hbud
    have h2 : X ^ 2 < (X + 1) * (X + 1) := by nlinarith
    have h3 : (2 ^ a) ^ 2 * mf < X + 1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    omega
  have hQf_le : ((2 ^ a : ℕ) : ℝ) * geomCount Qf ≤ AVal X := le_AVal hmf1 hbud_f Qf
  have hg_valid : ∀ h ∈ Hf, 1 ≤ (emitRankK Kf (ageFilter u v h.1)).length ∧
      (emitRankK Kf (ageFilter u v h.1)).length ≤ mf := by
    intro h hh
    have hm := (Finset.mem_filter.mp hh).2
    have hne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
    have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hne (by simp [ageFilterPred, hm.1])
    rcases emitRankK_ne_nil_and_getLast hKf1 _ hfh_ne hm.2 with ⟨he_ne, _⟩
    exact ⟨List.length_pos_of_ne_nil he_ne, hlen_f ⟨h.1, h.2.2⟩⟩
  let mkG : NeWord (2 ^ a) m → NeWord (2 ^ a) mf := fun h =>
    if hm : h ∈ Hf then ⟨emitRankK Kf (ageFilter u v h.1), hg_valid h hm⟩
    else ⟨[⟨0, Nat.one_le_two_pow⟩], le_rfl, hmf1⟩
  have hsum_le : ∑ h ∈ Hf, Real.sqrt (rMass P h * lMass P h) ≤ geomCount Qf := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Hf) (t := Finset.univ) (g := mkG)
      (fun _ _ => Finset.mem_univ _)]
    unfold geomCount
    refine Finset.sum_le_sum fun g _ => ?_
    let Sg := Hf.filter (fun h => mkG h = g)
    -- Every `h ∈ Sg` has `lastSym h = lastSym g`
    have hlast_eq : ∀ h ∈ Sg, lastSym h = lastSym g := by
      intro h hh
      have hm := Finset.mem_filter.mp hh
      have hm' := (Finset.mem_filter.mp hm.1).2
      have hne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
      have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hne (by simp [ageFilterPred, hm'.1])
      have hfh_last : (ageFilter u v h.1).getLast hfh_ne = h.1.getLast hne :=
        prefFilter_getLast_of_pred_true (ageFilterPred u v) hne (by simp [ageFilterPred, hm'.1])
      rcases emitRankK_ne_nil_and_getLast hKf1 _ hfh_ne hm'.2 with ⟨he_ne, he_last⟩
      have hge : emitRankK Kf (ageFilter u v h.1) = g.1 := by
        have htmp := hm.2
        dsimp only [mkG] at htmp
        simp only [hm.1, ↓reduceDIte] at htmp
        exact congrArg (fun x : NeWord (2 ^ a) mf => x.1) htmp
      have hgl : lastSym g = (emitRankK Kf (ageFilter u v h.1)).getLast he_ne := by
        change g.1.getLast _ = _; congr 1; exact hge.symm
      rw [hgl, he_last, hfh_last]; rfl
    -- Strict right events for distinct `h₁, h₂ ∈ Sg` are disjoint (same `lastSym`!)
    have hR_disj : ∀ h₁ ∈ Sg, ∀ h₂ ∈ Sg, h₁ ≠ h₂ →
        ∀ w : Word (2 ^ a) m, ¬ (hasStrictRight h₁ w ∧ hasStrictRight h₂ w) := by
      intro h₁ hh₁ h₂ hh₂ hne w ⟨⟨s₁, hw₁, hgt₁⟩, ⟨s₂, hw₂, hgt₂⟩⟩
      have hls : lastSym h₁ = lastSym h₂ := (hlast_eq h₁ hh₁).trans (hlast_eq h₂ hh₂).symm
      have hne_l : h₁.1 ≠ h₂.1 := fun h => hne (Subtype.ext h)
      have hlen_ne : h₁.1.length ≠ h₂.1.length := by
        intro heq
        have e1 : h₁.1 = w.1.take h₁.1.length := by rw [hw₁, List.take_left]
        have e2 : h₂.1 = w.1.take h₂.1.length := by rw [hw₂, List.take_left]
        exact hne_l (by rw [e1, e2, heq])
      rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
      · have hpref : h₁.1 <+: h₂.1 := by
          have e1 : h₁.1 = w.1.take h₁.1.length := by rw [hw₁, List.take_left]
          have e2 : h₂.1 = w.1.take h₂.1.length := by rw [hw₂, List.take_left]
          rw [e1, e2]; exact List.take_prefix_take_left (Nat.le_of_lt hlt)
        rcases hpref with ⟨mid, hmid⟩
        have hmid_ne : mid ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at hmid; exact hne_l hmid
        have hlast_mem : lastSym h₂ ∈ mid := by
          have : lastSym h₂ = mid.getLast hmid_ne := by
            change h₂.1.getLast _ = _
            have h1 : h₂.1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₂.2.1)) =
                (h₁.1 ++ mid).getLast (by simp [hmid_ne]) := by congr 1; exact hmid.symm
            rw [h1, List.getLast_append_of_ne_nil _ hmid_ne]
          rw [this]; exact List.getLast_mem hmid_ne
        have hmid_sub : mid <+: s₁ := by
          have heq : h₁.1 ++ s₁ = h₁.1 ++ (mid ++ s₂) := by rw [← hw₁, hw₂, ← hmid, List.append_assoc]
          exact ⟨s₂, (List.append_cancel_left heq).symm⟩
        have hmem_s₁ : lastSym h₂ ∈ s₁ := hmid_sub.subset hlast_mem
        have := hgt₁ _ hmem_s₁
        rw [hls] at this
        exact lt_irrefl _ this
      · have hpref : h₂.1 <+: h₁.1 := by
          have e1 : h₁.1 = w.1.take h₁.1.length := by rw [hw₁, List.take_left]
          have e2 : h₂.1 = w.1.take h₂.1.length := by rw [hw₂, List.take_left]
          rw [e1, e2]; exact List.take_prefix_take_left (Nat.le_of_lt hgt)
        rcases hpref with ⟨mid, hmid⟩
        have hmid_ne : mid ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at hmid; exact hne_l hmid.symm
        have hlast_mem : lastSym h₁ ∈ mid := by
          have : lastSym h₁ = mid.getLast hmid_ne := by
            change h₁.1.getLast _ = _
            have h1 : h₁.1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁.2.1)) =
                (h₂.1 ++ mid).getLast (by simp [hmid_ne]) := by congr 1; exact hmid.symm
            rw [h1, List.getLast_append_of_ne_nil _ hmid_ne]
          rw [this]; exact List.getLast_mem hmid_ne
        have hmid_sub : mid <+: s₂ := by
          have heq : h₂.1 ++ s₂ = h₂.1 ++ (mid ++ s₁) := by rw [← hw₂, hw₁, ← hmid, List.append_assoc]
          exact ⟨s₁, (List.append_cancel_left heq).symm⟩
        have hmem_s₂ : lastSym h₁ ∈ s₂ := hmid_sub.subset hlast_mem
        have := hgt₂ _ hmem_s₂
        rw [hls] at this
        exact lt_irrefl _ this
    have hL_disj : ∀ h₁ ∈ Sg, ∀ h₂ ∈ Sg, h₁ ≠ h₂ →
        ∀ w : Word (2 ^ a) m, ¬ (hasStrictLeft h₁ w ∧ hasStrictLeft h₂ w) := by
      intro h₁ hh₁ h₂ hh₂ hne w ⟨⟨s₁, hw₁, hlt₁⟩, ⟨s₂, hw₂, hlt₂⟩⟩
      have hls : lastSym h₁ = lastSym h₂ := (hlast_eq h₁ hh₁).trans (hlast_eq h₂ hh₂).symm
      have hne_l : h₁.1 ≠ h₂.1 := fun h => hne (Subtype.ext h)
      have hlen_ne : h₁.1.length ≠ h₂.1.length := by
        intro heq
        have e1 : h₁.1 = w.1.take h₁.1.length := by rw [hw₁, List.take_left]
        have e2 : h₂.1 = w.1.take h₂.1.length := by rw [hw₂, List.take_left]
        exact hne_l (by rw [e1, e2, heq])
      rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
      · have hpref : h₁.1 <+: h₂.1 := by
          have e1 : h₁.1 = w.1.take h₁.1.length := by rw [hw₁, List.take_left]
          have e2 : h₂.1 = w.1.take h₂.1.length := by rw [hw₂, List.take_left]
          rw [e1, e2]; exact List.take_prefix_take_left (Nat.le_of_lt hlt)
        rcases hpref with ⟨mid, hmid⟩
        have hmid_ne : mid ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at hmid; exact hne_l hmid
        have hlast_mem : lastSym h₂ ∈ mid := by
          have : lastSym h₂ = mid.getLast hmid_ne := by
            change h₂.1.getLast _ = _
            have h1 : h₂.1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₂.2.1)) =
                (h₁.1 ++ mid).getLast (by simp [hmid_ne]) := by congr 1; exact hmid.symm
            rw [h1, List.getLast_append_of_ne_nil _ hmid_ne]
          rw [this]; exact List.getLast_mem hmid_ne
        have hmid_sub : mid <+: s₁ := by
          have heq : h₁.1 ++ s₁ = h₁.1 ++ (mid ++ s₂) := by rw [← hw₁, hw₂, ← hmid, List.append_assoc]
          exact ⟨s₂, (List.append_cancel_left heq).symm⟩
        have := hlt₁ _ (hmid_sub.subset hlast_mem)
        rw [hls] at this
        exact lt_irrefl _ this
      · have hpref : h₂.1 <+: h₁.1 := by
          have e1 : h₁.1 = w.1.take h₁.1.length := by rw [hw₁, List.take_left]
          have e2 : h₂.1 = w.1.take h₂.1.length := by rw [hw₂, List.take_left]
          rw [e1, e2]; exact List.take_prefix_take_left (Nat.le_of_lt hgt)
        rcases hpref with ⟨mid, hmid⟩
        have hmid_ne : mid ≠ [] := by
          intro hnil; rw [hnil, List.append_nil] at hmid; exact hne_l hmid.symm
        have hlast_mem : lastSym h₁ ∈ mid := by
          have : lastSym h₁ = mid.getLast hmid_ne := by
            change h₁.1.getLast _ = _
            have h1 : h₁.1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁.2.1)) =
                (h₂.1 ++ mid).getLast (by simp [hmid_ne]) := by congr 1; exact hmid.symm
            rw [h1, List.getLast_append_of_ne_nil _ hmid_ne]
          rw [this]; exact List.getLast_mem hmid_ne
        have hmid_sub : mid <+: s₂ := by
          have heq : h₂.1 ++ s₂ = h₂.1 ++ (mid ++ s₁) := by rw [← hw₂, hw₁, ← hmid, List.append_assoc]
          exact ⟨s₁, (List.append_cancel_left heq).symm⟩
        have := hlt₂ _ (hmid_sub.subset hlast_mem)
        rw [hls] at this
        exact lt_irrefl _ this
    have hR_le : ∑ h ∈ Sg, rMass P h ≤ rMass Qf g := by
      rw [rMass_pushforwardLaw]
      unfold rMass
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwr⟩
        have hm := Finset.mem_filter.mp hh
        have hm' := (Finset.mem_filter.mp hm.1).2
        have hge : emitRankK Kf (ageFilter u v h.1) = g.1 := by
          have htmp := hm.2
          simp only [mkG, hm.1, ↓reduceDIte] at htmp
          exact congrArg (fun x : NeWord (2 ^ a) mf => x.1) htmp
        let gm : NeWord (2 ^ a) m := ⟨g.1, g.2.1, by
          rw [← hge]
          exact (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans h.2.2)⟩
        have hwr_w : hasWeakRight h w := by
          rcases (Finset.mem_filter.mp hwr).2 with ⟨s, hs, hgt⟩
          exact ⟨s, hs, fun x hx => le_of_lt (hgt x hx)⟩
        rcases (emitRankK_weak_to_strict u v Kf hKf1 h w gm hm'.1 hm'.2 hge).1 hwr_w with ⟨t, ht, hgt_t⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, hgt_t⟩
      · intro h₁ hh₁ h₂ hh₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hR_disj h₁ hh₁ h₂ hh₂ hne w ⟨(Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2⟩
    have hL_le : ∑ h ∈ Sg, lMass P h ≤ lMass Qf g := by
      rw [lMass_pushforwardLaw]
      unfold lMass
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwl⟩
        have hm := Finset.mem_filter.mp hh
        have hm' := (Finset.mem_filter.mp hm.1).2
        have hge : emitRankK Kf (ageFilter u v h.1) = g.1 := by
          have htmp := hm.2
          simp only [mkG, hm.1, ↓reduceDIte] at htmp
          exact congrArg (fun x : NeWord (2 ^ a) mf => x.1) htmp
        let gm : NeWord (2 ^ a) m := ⟨g.1, g.2.1, by
          rw [← hge]
          exact (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans h.2.2)⟩
        have hwl_w : hasWeakLeft h w := by
          rcases (Finset.mem_filter.mp hwl).2 with ⟨s, hs, hlt⟩
          exact ⟨s, hs, fun x hx => le_of_lt (hlt x hx)⟩
        rcases (emitRankK_weak_to_strict u v Kf hKf1 h w gm hm'.1 hm'.2 hge).2 hwl_w with ⟨t, ht, hlt_t⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, hlt_t⟩
      · intro h₁ hh₁ h₂ hh₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hL_disj h₁ hh₁ h₂ hh₂ hne w ⟨(Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2⟩
    calc
      ∑ h ∈ Sg, Real.sqrt (rMass P h * lMass P h)
          ≤ Real.sqrt ((∑ h ∈ Sg, rMass P h) * (∑ h ∈ Sg, lMass P h)) :=
            sum_sqrt_mul_le_sqrt_mul_sum Sg (rMass P) (lMass P)
              (fun h _ => rMass_nonneg P h) (fun h _ => lMass_nonneg P h)
      _ ≤ Real.sqrt (rMass Qf g * lMass Qf g) :=
            Real.sqrt_le_sqrt (mul_le_mul hR_le hL_le
              (Finset.sum_nonneg fun h _ => lMass_nonneg P h) (rMass_nonneg Qf g))
  exact (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)).trans hQf_le

/-- Final-level bound for one fixed age pair `(u, v)`:
    prefixes with `lastAgePair h = (u, v)` and `X < tailRunLen (ageFilter u v h)` contribute at most `AVal X`. -/
private lemma final_level_pair_bound {X a m : ℕ} (hX : 1 ≤ X)
    (hbud : (2 ^ a) ^ 2 * m ≤ X ^ 2) (P : WordLaw (2 ^ a) m) (u v : ℕ) :
    ((2 ^ a : ℕ) : ℝ) *
      ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
        lastAgePair h.1 = (u, v) ∧ X < tailRunLen (ageFilter u v h.1)),
        Real.sqrt (rMass P h * lMass P h) ≤ AVal X :=
  final_level_pair_bound_aux hX hbud rfl P u v

/-- Helper: if `x 0 > X` and `x a ≤ X`, there exists `j < a` with `x j > X ∧ x (j + 1) ≤ X`. -/
private lemma exists_split_level (X : ℕ) :
    ∀ (a : ℕ) (x : ℕ → ℕ), X < x 0 → x a ≤ X → ∃ j < a, X < x j ∧ x (j + 1) ≤ X
  | 0, _, h0, ha => by omega
  | a + 1, x, h0, ha => by
      by_cases hmid : x a ≤ X
      · rcases exists_split_level X a x h0 hmid with ⟨j, hj, h1, h2⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · exact ⟨a, Nat.lt_succ_self a, Nat.lt_of_not_ge hmid, ha⟩

/-- `S4` (Eq. 17): Reverse growth inequality at the square root of the budget:
    `AVal (X ^ 2) ≤ 512 * (D X) ^ (5 / 2) * (AVal X) ^ 2` for every `X ≥ 1`. -/
theorem split_reverse_growth {X : ℕ} (hX : 1 ≤ X) :
    AVal (X ^ 2) ≤ 512 * (D X : ℝ) ^ ((5 : ℝ) / 2) * (AVal X) ^ 2 := by
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have : Nonempty (DyadicPair (X ^ 2)) := nonempty_DyadicPair hX2
  refine ciSup_le fun p_pair => ?_
  rcases p_pair with ⟨⟨n, m⟩, ⟨a, ha⟩, hm1, hbud⟩
  dsimp only at ha hm1 hbud
  subst ha
  refine ciSup_le fun P => ?_
  have ha_le : a ≤ D X := by
    have h2a_sq : (2 ^ a) ^ 2 ≤ X ^ 2 := (Nat.le_mul_of_pos_right _ hm1).trans hbud
    have h2a_le : 2 ^ a ≤ X := by nlinarith
    have hlog : a ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) h2a_le
    unfold D; omega
  have hDm_le : (agePairs m).card ≤ 4 * D X := by
    rw [card_agePairs]
    have hm_le : m ≤ X ^ 2 := by
      have h1 : 1 ≤ (2 ^ a) ^ 2 := Nat.one_le_pow 2 (2 ^ a) Nat.one_le_two_pow
      calc m = 1 * m := (one_mul m).symm
        _ ≤ (2 ^ a) ^ 2 * m := Nat.mul_le_mul_right m h1
        _ ≤ X ^ 2 := hbud
    have hD_m : D m ≤ 2 * D X := (D_mono hm_le).trans (D_pow_le hX (by decide))
    change 2 * D m - 1 ≤ 4 * D X
    omega
  -- Define `x_j(h)` at every level `j ≤ a`
  let xVal : (j : ℕ) → NeWord (2 ^ a) m → ℕ := fun j h =>
    if hj : j ≤ a then
      let pr := lastAgePair (projList a j hj h.1)
      (2 ^ (a - j)) ^ 2 * tailRunLen (ageFilter pr.1 pr.2 (projList a j hj h.1))
    else 0
  -- Cover `Finset.univ : Finset (NeWord (2 ^ a) m)` by init ∪ final ∪ splits
  let C_init := Finset.univ.filter (fun h : NeWord (2 ^ a) m => (2 ^ a) ^ 2 * h.1.length ≤ X)
  let C_final := Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
    X < tailRunLen (ageFilter (lastAgePair h.1).1 (lastAgePair h.1).2 h.1))
  let C_split : (j : ℕ) → (j < a) → Finset (NeWord (2 ^ a) m) := fun j hj =>
    Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
      X / (2 ^ (a - j)) ^ 2 + 1 ≤
        tailRunLen (ageFilter (lastAgePair (projList a j (Nat.le_of_lt hj) h.1)).1
          (lastAgePair (projList a j (Nat.le_of_lt hj) h.1)).2
          (projList a j (Nat.le_of_lt hj) h.1)) ∧
      tailRunLen (ageFilter (lastAgePair (projList a (j + 1) hj h.1)).1
          (lastAgePair (projList a (j + 1) hj h.1)).2
          (projList a (j + 1) hj h.1)) ≤
        X / (2 ^ (a - (j + 1))) ^ 2)
  -- Every `h : NeWord (2 ^ a) m` is covered by `C_init`, `C_final`, or some `C_split j hj`
  have hcover : ∀ h : NeWord (2 ^ a) m,
      h ∈ C_init ∨ h ∈ C_final ∨ ∃ j : Fin a, h ∈ C_split j.1 j.2 := by
    intro h
    by_cases h0 : (2 ^ a) ^ 2 * h.1.length ≤ X
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    · by_cases ha_hi : X < tailRunLen (ageFilter (lastAgePair h.1).1 (lastAgePair h.1).2 h.1)
      · right; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_hi⟩
      · right; right
        have hx0 : X < xVal 0 h := by
          have h0_info := level_zero_rank h.1
          simp only [xVal, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, h0_info.2.1, h0_info.2.2.1, h0_info.2.2.2]
          omega
        have hxa : xVal a h ≤ X := by
          have hproj_id : projList a a le_rfl h.1 = h.1 := by
            unfold projList
            conv_rhs => rw [← List.map_id h.1]
            exact List.map_congr_left fun c _ => blockProj_self a c
          simp only [xVal, le_rfl, ↓reduceDIte, Nat.sub_self, pow_zero, one_pow, one_mul, hproj_id]
          omega
        rcases exists_split_level X a (fun j => xVal j h) hx0 hxa with ⟨j, hj, hgt, hle⟩
        refine ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · dsimp only
          have hgt' : X < (2 ^ (a - j)) ^ 2 *
              tailRunLen (ageFilter (lastAgePair (projList a j (Nat.le_of_lt hj) h.1)).1
                (lastAgePair (projList a j (Nat.le_of_lt hj) h.1)).2
                (projList a j (Nat.le_of_lt hj) h.1)) := by
            dsimp only [xVal] at hgt
            have hj_le : j ≤ a := Nat.le_of_lt hj
            simpa only [hj_le, ↓reduceDIte] using hgt
          have hlt := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 ^ (a - j)) ^ 2)).mpr
            (by rwa [mul_comm])
          omega
        · dsimp only
          have hle' : (2 ^ (a - (j + 1))) ^ 2 *
              tailRunLen (ageFilter (lastAgePair (projList a (j + 1) hj h.1)).1
                (lastAgePair (projList a (j + 1) hj h.1)).2
                (projList a (j + 1) hj h.1)) ≤ X := by
            dsimp only [xVal] at hle
            have hj1_le : j + 1 ≤ a := Nat.succ_le_of_lt hj
            simpa only [hj1_le, ↓reduceDIte] using hle
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  -- Pointwise nonnegativity gives `geomCount P ≤ init + final + ∑ j : Fin a, split j`
  have hgeom_split :
      geomCount P ≤
        (∑ h ∈ C_init, Real.sqrt (rMass P h * lMass P h)) +
        (∑ h ∈ C_final, Real.sqrt (rMass P h * lMass P h)) +
        ∑ j : Fin a, ∑ h ∈ C_split j.1 j.2, Real.sqrt (rMass P h * lMass P h) := by
    unfold geomCount
    have h1 : ∀ h : NeWord (2 ^ a) m,
        Real.sqrt (rMass P h * lMass P h) ≤
          (if h ∈ C_init then Real.sqrt (rMass P h * lMass P h) else 0) +
          (if h ∈ C_final then Real.sqrt (rMass P h * lMass P h) else 0) +
          ∑ j : Fin a, (if h ∈ C_split j.1 j.2 then Real.sqrt (rMass P h * lMass P h) else 0) := by
      intro h
      have hnn : 0 ≤ Real.sqrt (rMass P h * lMass P h) := Real.sqrt_nonneg _
      have hsum_nn : 0 ≤ ∑ j : Fin a, (if h ∈ C_split j.1 j.2 then Real.sqrt (rMass P h * lMass P h) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs; exact hnn; exact le_rfl
      rcases hcover h with hc1 | hc2 | ⟨j₀, hc3⟩
      · have h2 : (0 : ℝ) ≤ if h ∈ C_final then Real.sqrt (rMass P h * lMass P h) else 0 := by
          split_ifs; exact hnn; exact le_rfl
        simp only [hc1, ↓reduceIte]; linarith
      · have h1 : (0 : ℝ) ≤ if h ∈ C_init then Real.sqrt (rMass P h * lMass P h) else 0 := by
          split_ifs; exact hnn; exact le_rfl
        simp only [hc2, ↓reduceIte]; linarith
      · have h1 : (0 : ℝ) ≤ if h ∈ C_init then Real.sqrt (rMass P h * lMass P h) else 0 := by
          split_ifs; exact hnn; exact le_rfl
        have h2 : (0 : ℝ) ≤ if h ∈ C_final then Real.sqrt (rMass P h * lMass P h) else 0 := by
          split_ifs; exact hnn; exact le_rfl
        have h3 : Real.sqrt (rMass P h * lMass P h) ≤
            ∑ j : Fin a, (if h ∈ C_split j.1 j.2 then Real.sqrt (rMass P h * lMass P h) else 0) := by
          have := Finset.single_le_sum (f := fun j : Fin a =>
              if h ∈ C_split j.1 j.2 then Real.sqrt (rMass P h * lMass P h) else 0)
            (fun _ _ => by split_ifs; exact hnn; exact le_rfl) (Finset.mem_univ j₀)
          simpa [hc3] using this
        linarith
    calc
      ∑ h : NeWord (2 ^ a) m, Real.sqrt (rMass P h * lMass P h)
          ≤ ∑ h : NeWord (2 ^ a) m,
              ((if h ∈ C_init then Real.sqrt (rMass P h * lMass P h) else 0) +
               (if h ∈ C_final then Real.sqrt (rMass P h * lMass P h) else 0) +
               ∑ j : Fin a, (if h ∈ C_split j.1 j.2 then Real.sqrt (rMass P h * lMass P h) else 0)) :=
            Finset.sum_le_sum fun h _ => h1 h
      _ = (∑ h ∈ C_init, Real.sqrt (rMass P h * lMass P h)) +
          (∑ h ∈ C_final, Real.sqrt (rMass P h * lMass P h)) +
          ∑ j : Fin a, ∑ h ∈ C_split j.1 j.2, Real.sqrt (rMass P h * lMass P h) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Bound 1: Initial segment `≤ AVal X`
  have hB_init : ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ C_init, Real.sqrt (rMass P h * lMass P h) ≤ AVal X :=
    initial_segment_bound hX P
  -- Bound 2: Final level `≤ 4 * D X * AVal X`
  have hB_final : ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ C_final, Real.sqrt (rMass P h * lMass P h) ≤
      4 * (D X : ℝ) * AVal X := by
    have hpart_f :
        ∑ h ∈ C_final, Real.sqrt (rMass P h * lMass P h) =
          ∑ uv ∈ agePairs m,
            ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
              lastAgePair h.1 = uv ∧ X < tailRunLen (ageFilter uv.1 uv.2 h.1)),
              Real.sqrt (rMass P h * lMass P h) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := C_final) (t := agePairs m)
        (g := fun h : NeWord (2 ^ a) m => lastAgePair h.1)]
      · refine Finset.sum_congr rfl fun uv _ => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext h
        simp only [C_final, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; rw [h1]; exact ⟨h2, rfl⟩
      · intro h _; exact lastAgePair_mem_agePairs h.1 h.2.2
    rw [hpart_f, Finset.mul_sum]
    calc
      ∑ uv ∈ agePairs m,
          ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
            lastAgePair h.1 = uv ∧ X < tailRunLen (ageFilter uv.1 uv.2 h.1)),
            Real.sqrt (rMass P h * lMass P h)
          ≤ ∑ _uv ∈ agePairs m, AVal X :=
            Finset.sum_le_sum fun uv _ => final_level_pair_bound hX hbud P uv.1 uv.2
      _ = ((agePairs m).card : ℝ) * AVal X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (D X : ℝ)) * AVal X :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hDm_le) (AVal_nonneg hX)
      _ = 4 * (D X : ℝ) * AVal X := by ring
  -- Bound 3: Each split level `j : Fin a` contributes at most `384 * (D X) ^ (3 / 2) * (AVal X) ^ 2`
  have hB_level : ∀ j : Fin a,
      ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ C_split j.1 j.2, Real.sqrt (rMass P h * lMass P h) ≤
        384 * (D X : ℝ) * Real.sqrt (D X : ℝ) * (AVal X) ^ 2 := by
    intro ⟨j, hj⟩
    let K : ℕ := X / (2 ^ (a - j)) ^ 2 + 1
    let M : ℕ := X / (2 ^ (a - (j + 1))) ^ 2
    have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    let Qp : ℕ × ℕ → WordLaw (2 ^ j) (X / (2 ^ j) ^ 2) := fun uv =>
      mapWordLaw (splitParentMap hX hj hbud uv.1 uv.2) P
    -- Partition `C_split j hj` by `(parent pair, child pair) ∈ agePairs m ×ˢ agePairs m`
    have hpart_s :
        ∑ h ∈ C_split j hj, Real.sqrt (rMass P h * lMass P h) =
          ∑ uv_p ∈ agePairs m, ∑ uv_c ∈ agePairs m,
            ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
              lastAgePair (projList a j (Nat.le_of_lt hj) h.1) = uv_p ∧
              K ≤ tailRunLen (ageFilter uv_p.1 uv_p.2 (projList a j (Nat.le_of_lt hj) h.1)) ∧
              lastAgePair (projList a (j + 1) hj h.1) = uv_c ∧
              tailRunLen (ageFilter uv_c.1 uv_c.2 (projList a (j + 1) hj h.1)) ≤ M),
              Real.sqrt (rMass P h * lMass P h) := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to (s := C_split j hj)
        (t := agePairs m ×ˢ agePairs m)
        (g := fun h : NeWord (2 ^ a) m =>
          (lastAgePair (projList a j (Nat.le_of_lt hj) h.1),
           lastAgePair (projList a (j + 1) hj h.1)))]
      · refine Finset.sum_congr rfl fun ⟨uv_p, uv_c⟩ _ => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext h
        simp only [C_split, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp, hc⟩; rw [hp] at h1; rw [hc] at h2; exact ⟨hp, h1, hc, h2⟩
        · rintro ⟨hp, h1, hc, h2⟩; rw [hp, hc]; exact ⟨⟨h1, h2⟩, rfl, rfl⟩
      · intro h _
        exact Finset.mem_product.mpr
          ⟨lastAgePair_mem_agePairs _ (by simpa using h.2.2),
           lastAgePair_mem_agePairs _ (by simpa using h.2.2)⟩
    -- Sum of mean lengths of parent output laws `Qp uv_p` is at most `(X : ℝ) / ((2 ^ j) ^ 2 : ℝ)`
    have hsum_mu :
        ∑ uv_p ∈ agePairs m, meanLen (Qp uv_p) / (X : ℝ) ≤ 1 / ((2 ^ j : ℕ) : ℝ) ^ 2 := by
      have hK_sum : (K : ℝ) * ∑ uv_p ∈ agePairs m, meanLen (Qp uv_p) ≤ (m : ℝ) := by
        rw [Finset.mul_sum]
        calc
          ∑ uv_p ∈ agePairs m, (K : ℝ) * meanLen (Qp uv_p)
              = ∑ uv_p ∈ agePairs m, ∑ w : Word (2 ^ a) m,
                  P.prob w * ((K * (emitRankK K (ageFilter uv_p.1 uv_p.2 (projList a j (Nat.le_of_lt hj) w.1))).length : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun uv_p _ => ?_
                rw [meanLen_mapWordLaw, Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                dsimp only [splitParentMap]
                push_cast; ring
          _ ≤ ∑ uv_p ∈ agePairs m, ∑ w : Word (2 ^ a) m,
                P.prob w * ((ageFilter uv_p.1 uv_p.2 (projList a j (Nat.le_of_lt hj) w.1)).length : ℝ) := by
                refine Finset.sum_le_sum fun uv_p _ => Finset.sum_le_sum fun w _ => ?_
                exact mul_le_mul_of_nonneg_left
                  (Nat.cast_le.mpr (emitRankK_length_bound hK1 _)) (P.nonneg w)
          _ = ∑ w : Word (2 ^ a) m, P.prob w *
                ∑ uv_p ∈ agePairs m, ((ageFilter uv_p.1 uv_p.2 (projList a j (Nat.le_of_lt hj) w.1)).length : ℝ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ w : Word (2 ^ a) m, P.prob w * (w.1.length : ℝ) := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [← Nat.cast_sum, sum_ageFilter_length _ (by simpa using w.2), projList_length]
          _ = meanLen P := rfl
          _ ≤ (m : ℝ) := meanLen_le_bound P
      have hpow_n : 2 ^ a = 2 ^ j * 2 ^ (a - j) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hj)]
      have hq2K : (X : ℝ) < ((2 ^ (a - j) : ℕ) : ℝ) ^ 2 * (K : ℝ) := by
        have hnat : X < (2 ^ (a - j)) ^ 2 * K := by
          have := Nat.lt_mul_div_succ X (by positivity : 0 < (2 ^ (a - j)) ^ 2)
          simpa [K] using this
        exact_mod_cast hnat
      have hm_bound : ((2 ^ j : ℕ) : ℝ) ^ 2 * (m : ℝ) ≤ (X : ℝ) * (K : ℝ) := by
        have h1 : ((2 ^ (a - j) : ℕ) : ℝ) ^ 2 * (((2 ^ j : ℕ) : ℝ) ^ 2 * (m : ℝ)) ≤ (X : ℝ) ^ 2 := by
          have hnat : (2 ^ (a - j)) ^ 2 * ((2 ^ j) ^ 2 * m) ≤ X ^ 2 := by
            calc
              (2 ^ (a - j)) ^ 2 * ((2 ^ j) ^ 2 * m) = (2 ^ a) ^ 2 * m := by rw [hpow_n, mul_pow]; ring
              _ ≤ X ^ 2 := hbud
          exact_mod_cast hnat
        have h2 : (X : ℝ) ^ 2 ≤ ((2 ^ (a - j) : ℕ) : ℝ) ^ 2 * ((X : ℝ) * (K : ℝ)) := by
          have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
          nlinarith
        have hq2_pos : (0 : ℝ) < ((2 ^ (a - j) : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have hp2_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ 2 := by positivity
      rw [← Finset.sum_div, div_le_div_iff₀ hX_pos hp2_pos, one_mul]
      have hmul : (K : ℝ) * (((∑ uv_p ∈ agePairs m, meanLen (Qp uv_p)) * ((2 ^ j : ℕ) : ℝ) ^ 2)) ≤
          (K : ℝ) * (X : ℝ) := by
        calc
          (K : ℝ) * ((∑ uv_p ∈ agePairs m, meanLen (Qp uv_p)) * ((2 ^ j : ℕ) : ℝ) ^ 2)
              = ((2 ^ j : ℕ) : ℝ) ^ 2 * ((K : ℝ) * ∑ uv_p ∈ agePairs m, meanLen (Qp uv_p)) := by ring
          _ ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hK_sum (le_of_lt hp2_pos)
          _ ≤ (X : ℝ) * (K : ℝ) := hm_bound
          _ = (K : ℝ) * (X : ℝ) := mul_comm _ _
      exact le_of_mul_le_mul_left hmul hK_pos
    -- Apply `S2` and Cauchy-Schwarz over parent pairs
    have hsum_parent :
        ∑ uv_p ∈ agePairs m, ((2 ^ j : ℕ) : ℝ) * geomCount (Qp uv_p) ≤
          12 * Real.sqrt (D X : ℝ) * AVal X := by
      have hp_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
      calc
        ∑ uv_p ∈ agePairs m, ((2 ^ j : ℕ) : ℝ) * geomCount (Qp uv_p)
            ≤ ∑ uv_p ∈ agePairs m,
                ((2 ^ j : ℕ) : ℝ) * (6 * AVal X * Real.sqrt (meanLen (Qp uv_p) / (X : ℝ))) :=
              Finset.sum_le_sum fun uv_p _ =>
                mul_le_mul_of_nonneg_left (parent_geom_mean_length_bound hX (Qp uv_p)) (le_of_lt hp_pos)
        _ = 6 * ((2 ^ j : ℕ) : ℝ) * AVal X *
              ∑ uv_p ∈ agePairs m, Real.sqrt (meanLen (Qp uv_p) / (X : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun uv_p _ => by ring
        _ ≤ 6 * ((2 ^ j : ℕ) : ℝ) * AVal X *
              Real.sqrt (((agePairs m).card : ℝ) * ∑ uv_p ∈ agePairs m, meanLen (Qp uv_p) / (X : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hp_pos)) (AVal_nonneg hX))
              exact sum_sqrt_le_sqrt_card_mul_sum (agePairs m) (fun uv_p => meanLen (Qp uv_p) / (X : ℝ))
                (fun uv_p _ => div_nonneg (meanLen_nonneg _) (Nat.cast_nonneg _))
        _ ≤ 6 * ((2 ^ j : ℕ) : ℝ) * AVal X *
              Real.sqrt ((4 * (D X : ℝ)) * (1 / ((2 ^ j : ℕ) : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
                (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hp_pos)) (AVal_nonneg hX))
              exact mul_le_mul (by exact_mod_cast hDm_le) hsum_mu
                (Finset.sum_nonneg fun _ _ => div_nonneg (meanLen_nonneg _) (Nat.cast_nonneg _))
                (by positivity)
        _ = 12 * Real.sqrt (D X : ℝ) * AVal X := by
              have hre : (4 * (D X : ℝ)) * (1 / ((2 ^ j : ℕ) : ℝ) ^ 2) =
                  (2 / ((2 ^ j : ℕ) : ℝ)) ^ 2 * (D X : ℝ) := by ring
              rw [hre, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / ((2 ^ j : ℕ) : ℝ))]
              field_simp [hp_pos.ne']; ring
    rw [hpart_s, Finset.mul_sum]
    calc
      ∑ uv_p ∈ agePairs m, ((2 ^ a : ℕ) : ℝ) * ∑ uv_c ∈ agePairs m,
          ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
            lastAgePair (projList a j (Nat.le_of_lt hj) h.1) = uv_p ∧
            K ≤ tailRunLen (ageFilter uv_p.1 uv_p.2 (projList a j (Nat.le_of_lt hj) h.1)) ∧
            lastAgePair (projList a (j + 1) hj h.1) = uv_c ∧
            tailRunLen (ageFilter uv_c.1 uv_c.2 (projList a (j + 1) hj h.1)) ≤ M),
            Real.sqrt (rMass P h * lMass P h)
          = ∑ uv_p ∈ agePairs m, ∑ uv_c ∈ agePairs m,
              ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ Finset.univ.filter (fun h : NeWord (2 ^ a) m =>
                lastAgePair (projList a j (Nat.le_of_lt hj) h.1) = uv_p ∧
                K ≤ tailRunLen (ageFilter uv_p.1 uv_p.2 (projList a j (Nat.le_of_lt hj) h.1)) ∧
                lastAgePair (projList a (j + 1) hj h.1) = uv_c ∧
                tailRunLen (ageFilter uv_c.1 uv_c.2 (projList a (j + 1) hj h.1)) ≤ M),
                Real.sqrt (rMass P h * lMass P h) :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ ≤ ∑ uv_p ∈ agePairs m, ∑ _uv_c ∈ agePairs m,
            8 * ((2 ^ j : ℕ) : ℝ) * geomCount (Qp uv_p) * AVal X :=
            Finset.sum_le_sum fun uv_p _ => Finset.sum_le_sum fun uv_c _ =>
              one_split_bound hX hj hbud P uv_p.1 uv_p.2 uv_c.1 uv_c.2
      _ = ((agePairs m).card : ℝ) * (8 * AVal X) *
            ∑ uv_p ∈ agePairs m, ((2 ^ j : ℕ) : ℝ) * geomCount (Qp uv_p) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun uv_p _ => by ring
      _ ≤ (4 * (D X : ℝ)) * (8 * AVal X) * (12 * Real.sqrt (D X : ℝ) * AVal X) := by
            have h1 : ((agePairs m).card : ℝ) * (8 * AVal X) ≤ (4 * (D X : ℝ)) * (8 * AVal X) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hDm_le) (mul_nonneg (by norm_num) (AVal_nonneg hX))
            exact mul_le_mul h1 hsum_parent
              (Finset.sum_nonneg fun uv_p _ => mul_nonneg (Nat.cast_nonneg _) (geomCount_nonneg _))
              (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (AVal_nonneg hX)))
      _ = 384 * (D X : ℝ) * Real.sqrt (D X : ℝ) * (AVal X) ^ 2 := by ring
  -- Combine initial, final, and all `a ≤ D X` split levels
  have hD_rpow : (D X : ℝ) * (D X : ℝ) * Real.sqrt (D X : ℝ) = (D X : ℝ) ^ ((5 : ℝ) / 2) := by
    have hD_pos : (0 : ℝ) < (D X : ℝ) := D_pos X
    rw [Real.sqrt_eq_rpow]
    conv_lhs =>
      arg 1; arg 1; rw [← Real.rpow_one (D X : ℝ)]
    conv_lhs =>
      arg 1; arg 2; rw [← Real.rpow_one (D X : ℝ)]
    rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
    congr 1; norm_num
  have hD_ge1 : (1 : ℝ) ≤ (D X : ℝ) := by exact_mod_cast one_le_D X
  have hsqrtD_ge1 : (1 : ℝ) ≤ Real.sqrt (D X : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD_ge1
  have hA_ge1 : 1 ≤ AVal X := one_le_AVal hX
  have hB_splits :
      ((2 ^ a : ℕ) : ℝ) * ∑ j : Fin a, ∑ h ∈ C_split j.1 j.2, Real.sqrt (rMass P h * lMass P h) ≤
        384 * (D X : ℝ) ^ ((5 : ℝ) / 2) * (AVal X) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ j : Fin a, ((2 ^ a : ℕ) : ℝ) * ∑ h ∈ C_split j.1 j.2, Real.sqrt (rMass P h * lMass P h)
          ≤ ∑ _j : Fin a, (384 * (D X : ℝ) * Real.sqrt (D X : ℝ) * (AVal X) ^ 2) :=
            Finset.sum_le_sum fun j _ => hB_level j
      _ = (a : ℝ) * (384 * (D X : ℝ) * Real.sqrt (D X : ℝ) * (AVal X) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D X : ℝ) * (384 * (D X : ℝ) * Real.sqrt (D X : ℝ) * (AVal X) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ha_le) (by positivity)
      _ = 384 * ((D X : ℝ) * (D X : ℝ) * Real.sqrt (D X : ℝ)) * (AVal X) ^ 2 := by ring
      _ = 384 * (D X : ℝ) ^ ((5 : ℝ) / 2) * (AVal X) ^ 2 := by rw [hD_rpow]
  have hA_le_A2 : AVal X ≤ (AVal X) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (AVal_nonneg hX) hA_ge1
  have hD_le_D52 : (D X : ℝ) ≤ (D X : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [← hD_rpow]
    have hmul1 : (D X : ℝ) ≤ (D X : ℝ) * (D X : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hD_ge1
    exact hmul1.trans (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsqrtD_ge1)
  have h1_le_D52 : (1 : ℝ) ≤ (D X : ℝ) ^ ((5 : ℝ) / 2) := le_trans hD_ge1 hD_le_D52
  calc
    ((2 ^ a : ℕ) : ℝ) * geomCount P
        ≤ ((2 ^ a : ℕ) : ℝ) *
            ((∑ h ∈ C_init, Real.sqrt (rMass P h * lMass P h)) +
             (∑ h ∈ C_final, Real.sqrt (rMass P h * lMass P h)) +
             ∑ j : Fin a, ∑ h ∈ C_split j.1 j.2, Real.sqrt (rMass P h * lMass P h)) :=
          mul_le_mul_of_nonneg_left hgeom_split (Nat.cast_nonneg _)
    _ = ((2 ^ a : ℕ) : ℝ) * (∑ h ∈ C_init, Real.sqrt (rMass P h * lMass P h)) +
        ((2 ^ a : ℕ) : ℝ) * (∑ h ∈ C_final, Real.sqrt (rMass P h * lMass P h)) +
        ((2 ^ a : ℕ) : ℝ) * (∑ j : Fin a, ∑ h ∈ C_split j.1 j.2, Real.sqrt (rMass P h * lMass P h)) := by
          ring
    _ ≤ AVal X + 4 * (D X : ℝ) * AVal X + 384 * (D X : ℝ) ^ ((5 : ℝ) / 2) * (AVal X) ^ 2 := by
          linarith
    _ ≤ 512 * (D X : ℝ) ^ ((5 : ℝ) / 2) * (AVal X) ^ 2 := by
          have h1 : AVal X ≤ (D X : ℝ) ^ ((5 : ℝ) / 2) * (AVal X) ^ 2 :=
            hA_le_A2.trans (le_mul_of_one_le_left (sq_nonneg _) h1_le_D52)
          have h2 : (D X : ℝ) * AVal X ≤ (D X : ℝ) ^ ((5 : ℝ) / 2) * (AVal X) ^ 2 :=
            mul_le_mul hD_le_D52 hA_le_A2 (AVal_nonneg hX) (by linarith)
          linarith

/-! ## Section 5 (`S5`): Dyadic Iteration Lower Bound on `AVal` (Eq. 20) -/

private lemma sum_half_pow_succ : ∀ j : ℕ,
    ∑ i ∈ Finset.range j, ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((1 : ℝ) / 2) ^ j
  | 0 => by simp
  | j + 1 => by
      rw [Finset.sum_range_succ, sum_half_pow_succ j]
      ring

private lemma sum_nat_mul_half_pow_succ : ∀ j : ℕ,
    ∑ i ∈ Finset.range j, (i : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((j : ℝ) + 1) * ((1 : ℝ) / 2) ^ j
  | 0 => by simp
  | j + 1 => by
      rw [Finset.sum_range_succ, sum_nat_mul_half_pow_succ j]
      push_cast
      ring

/-- `S5` (Eq. 20): Iterating `split_reverse_growth` and passing to the limit via `S1` yields
    `X ^ E / (4096 * (D X) ^ (5 / 2)) ≤ AVal X` for all `X ≥ 1`. -/
theorem iterate_split_lower {E : ℝ}
    (hE : (13 : ℝ) / 25 < E ∧ E ≤ 2 / 3)
    (hG : ∀ {n m : ℕ}, 1 ≤ n → ∀ P : WordLaw n m,
      geomCount P ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen P) ^ E)
    (hU_lim : ∀ ε > 0, ∃ n m : ℕ, 2 ≤ n ∧ 1 ≤ m ∧
      Real.log ((n : ℝ) * UVal n m) / Real.log ((n : ℝ) ^ 2 * m) > E - ε)
    (hU_supermult : ∀ n m n' m' : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ n' → 1 ≤ m' →
      UVal n m * UVal n' m' ≤ UVal (n * n') (m * m'))
    (hU_mono : ∀ {n n' m m' : ℕ}, n ≤ n' → m ≤ m' → UVal n m ≤ UVal n' m') :
    ∀ X : ℕ, 1 ≤ X → (X : ℝ) ^ E / (4096 * (D X : ℝ) ^ ((5 : ℝ) / 2)) ≤ AVal X := by
  have hS1 := AVal_bounds_and_limit hE hG hU_lim hU_supermult hU_mono
  intro X hX
  by_cases hX1 : X = 1
  · subst hX1
    have hD1 : (D 1 : ℝ) = 1 := by unfold D; norm_num
    rw [Nat.cast_one, Real.one_rpow, hD1, Real.one_rpow, mul_one]
    have h1 := one_le_AVal le_rfl
    linarith
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  let Xseq : ℕ → ℕ := fun i => X ^ (2 ^ i)
  have hXseq_ge2 : ∀ i, 2 ≤ Xseq i := fun i => by
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    calc 2 ≤ X := hX2
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (2 ^ i) := Nat.pow_le_pow_right (by omega) h1
  have hXseq_step : ∀ i, Xseq (i + 1) = (Xseq i) ^ 2 := fun i => by
    dsimp [Xseq]
    rw [pow_succ, pow_mul]
  -- One-step log inequality: `log (AVal (Xseq (i + 1))) / 2 ^ (i + 1) - log (AVal (Xseq i)) / 2 ^ i ≤ ...`
  let C1 : ℝ := Real.log (512 * (D X : ℝ) ^ ((5 : ℝ) / 2))
  let C2 : ℝ := Real.log ((2 : ℝ) ^ ((5 : ℝ) / 2))
  have hC1_nn : 0 ≤ C1 := by
    apply Real.log_nonneg
    have hD_ge1 : (1 : ℝ) ≤ (D X : ℝ) := by exact_mod_cast one_le_D X
    have h1 : (1 : ℝ) ≤ (D X : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hD_ge1 (by norm_num)
    linarith
  have hC2_nn : 0 ≤ C2 := Real.log_nonneg (Real.one_le_rpow (by norm_num) (by norm_num))
  have hstep : ∀ i : ℕ,
      Real.log (AVal (Xseq (i + 1))) / (2 : ℝ) ^ (i + 1) -
        Real.log (AVal (Xseq i)) / (2 : ℝ) ^ i ≤
        ((1 : ℝ) / 2) ^ (i + 1) * C1 + (i : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) * C2 := by
    intro i
    have hXi_pos : 1 ≤ Xseq i := by have := hXseq_ge2 i; omega
    have hXi1_pos : 1 ≤ Xseq (i + 1) := by have := hXseq_ge2 (i + 1); omega
    have hD_le : (D (Xseq i) : ℝ) ≤ (2 : ℝ) ^ i * (D X : ℝ) := by
      have hnat : D (X ^ (2 ^ i)) ≤ 2 ^ i * D X := D_pow_le hX Nat.one_le_two_pow
      exact_mod_cast hnat
    have hgrowth : AVal (Xseq (i + 1)) ≤
        (512 * (D X : ℝ) ^ ((5 : ℝ) / 2)) * ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ i * (AVal (Xseq i)) ^ 2 := by
      rw [hXseq_step i]
      calc
        AVal ((Xseq i) ^ 2)
            ≤ 512 * (D (Xseq i) : ℝ) ^ ((5 : ℝ) / 2) * (AVal (Xseq i)) ^ 2 :=
              split_reverse_growth hXi_pos
        _ ≤ 512 * ((2 : ℝ) ^ i * (D X : ℝ)) ^ ((5 : ℝ) / 2) * (AVal (Xseq i)) ^ 2 := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
              exact Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le (by norm_num)
        _ = (512 * (D X : ℝ) ^ ((5 : ℝ) / 2)) * ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ i * (AVal (Xseq i)) ^ 2 := by
              rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
              have hpow : ((2 : ℝ) ^ i) ^ ((5 : ℝ) / 2) = ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ i := by
                rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_mul (by norm_num), mul_comm]
              rw [hpow]; ring
    have hlog := Real.log_le_log (AVal_pos hXi1_pos) hgrowth
    have hA_pos := AVal_pos hXi_pos
    have hC1_arg : 0 < 512 * (D X : ℝ) ^ ((5 : ℝ) / 2) := by
      have := D_pos X; positivity
    have hC2_arg : 0 < ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ i := by positivity
    rw [Real.log_mul (mul_pos hC1_arg hC2_arg).ne' (sq_pos_of_pos hA_pos).ne',
      Real.log_mul hC1_arg.ne' hC2_arg.ne', Real.log_pow, Real.log_pow] at hlog
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt h2_pos)
    have hrhs_eq : (C1 + (i : ℝ) * C2 + (2 : ℝ) * Real.log (AVal (Xseq i))) / (2 : ℝ) ^ (i + 1) =
        ((1 : ℝ) / 2) ^ (i + 1) * C1 + (i : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) * C2 +
          Real.log (AVal (Xseq i)) / (2 : ℝ) ^ i := by
      rw [one_div, inv_pow, pow_succ]
      field_simp
    have hlog' : Real.log (AVal (Xseq (i + 1))) / (2 : ℝ) ^ (i + 1) ≤
        ((1 : ℝ) / 2) ^ (i + 1) * C1 + (i : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) * C2 +
          Real.log (AVal (Xseq i)) / (2 : ℝ) ^ i := by
      simpa [C1, C2, hrhs_eq] using hdiv
    linarith
  -- Telescope from `0` to `j`
  have htele : ∀ j : ℕ,
      Real.log (AVal (Xseq j)) / (2 : ℝ) ^ j ≤ Real.log (AVal X) + C1 + C2 := by
    intro j
    have hsum :
        Real.log (AVal (Xseq j)) / (2 : ℝ) ^ j - Real.log (AVal (Xseq 0)) / (2 : ℝ) ^ 0 ≤
          ∑ i ∈ Finset.range j,
            (((1 : ℝ) / 2) ^ (i + 1) * C1 + (i : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) * C2) := by
      have htel :
          ∑ i ∈ Finset.range j,
            (Real.log (AVal (Xseq (i + 1))) / (2 : ℝ) ^ (i + 1) -
              Real.log (AVal (Xseq i)) / (2 : ℝ) ^ i) =
          Real.log (AVal (Xseq j)) / (2 : ℝ) ^ j - Real.log (AVal (Xseq 0)) / (2 : ℝ) ^ 0 :=
        Finset.sum_range_sub (fun i => Real.log (AVal (Xseq i)) / (2 : ℝ) ^ i) j
      rw [← htel]
      exact Finset.sum_le_sum fun i _ => hstep i
    have hX0 : Xseq 0 = X := by simp [Xseq]
    rw [hX0, pow_zero, div_one] at hsum
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_half_pow_succ j, sum_nat_mul_half_pow_succ j] at hsum
    have h1 : (1 - ((1 : ℝ) / 2) ^ j) * C1 ≤ C1 := by
      have : 0 ≤ ((1 : ℝ) / 2) ^ j := by positivity
      nlinarith
    have h2 : (1 - ((j : ℝ) + 1) * ((1 : ℝ) / 2) ^ j) * C2 ≤ C2 := by
      have : 0 ≤ ((j : ℝ) + 1) * ((1 : ℝ) / 2) ^ j := by positivity
      nlinarith
    linarith
  -- Pass to `j → ∞` using `S1`
  have htend_seq : Filter.Tendsto Xseq Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun j hj => ?_⟩
    have h1 : j ≤ 2 ^ j := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ j ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by decide) h1
    have h3 : 2 ^ (2 ^ j) ≤ X ^ (2 ^ j) := Nat.pow_le_pow_left hX2 (2 ^ j)
    change N ≤ X ^ (2 ^ j)
    omega
  have htend_ratio : Filter.Tendsto (fun j : ℕ => Real.log (AVal (Xseq j)) / Real.log (Xseq j : ℝ))
      Filter.atTop (nhds E) := hS1.2.comp htend_seq
  have htend_lhs : Filter.Tendsto (fun j : ℕ => Real.log (AVal (Xseq j)) / (2 : ℝ) ^ j)
      Filter.atTop (nhds (E * Real.log (X : ℝ))) := by
    have heq : (fun j : ℕ => Real.log (AVal (Xseq j)) / (2 : ℝ) ^ j) =
        (fun j : ℕ => (Real.log (AVal (Xseq j)) / Real.log (Xseq j : ℝ)) * Real.log (X : ℝ)) := by
      ext j
      have hlog_Xj : Real.log (Xseq j : ℝ) = (2 : ℝ) ^ j * Real.log (X : ℝ) := by
        simp only [Xseq, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      rw [hlog_Xj]
      field_simp [hlogX_pos.ne']
    rw [heq]
    exact htend_ratio.mul_const (Real.log (X : ℝ))
  have hlim_le : E * Real.log (X : ℝ) ≤ Real.log (AVal X) + C1 + C2 :=
    le_of_tendsto htend_lhs (Filter.Eventually.of_forall htele)
  have hlog_rhs : Real.log (AVal X) + C1 + C2 ≤ Real.log (AVal X * (4096 * (D X : ℝ) ^ ((5 : ℝ) / 2))) := by
    have hA_pos := AVal_pos hX
    have hD_pos_r := Real.rpow_pos_of_pos (D_pos X) ((5 : ℝ) / 2)
    have hprod_eq : Real.log (AVal X) + C1 + C2 =
        Real.log (AVal X * (512 * (2 : ℝ) ^ ((5 : ℝ) / 2) * (D X : ℝ) ^ ((5 : ℝ) / 2))) := by
      dsimp only [C1, C2]
      rw [← Real.log_mul hA_pos.ne' (by positivity), ← Real.log_mul (by positivity) (by positivity)]
      congr 1; ring
    rw [hprod_eq]
    refine Real.log_le_log (by positivity) ?_
    have h4096 := split_const_lt_4096
    have h1 : 512 * (2 : ℝ) ^ ((5 : ℝ) / 2) * (D X : ℝ) ^ ((5 : ℝ) / 2) ≤
        4096 * (D X : ℝ) ^ ((5 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (le_of_lt h4096) (le_of_lt hD_pos_r)
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt hA_pos)
  have hlog_lhs : Real.log ((X : ℝ) ^ E) = E * Real.log (X : ℝ) :=
    Real.log_rpow (by exact_mod_cast (by omega : 0 < X)) E
  have hfinal_mul : (X : ℝ) ^ E ≤ AVal X * (4096 * (D X : ℝ) ^ ((5 : ℝ) / 2)) := by
    have h := (Real.log_le_log_iff (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < X)) E)
      (mul_pos (AVal_pos hX) (by have := D_pos X; positivity))).mp (hlog_lhs.trans_le (hlim_le.trans hlog_rhs))
    exact h
  exact (div_le_iff₀ (by have := D_pos X; positivity)).mpr hfinal_mul

/-! ## Section 6 (`S6`): Dyadic Ratio Bands from `geomCount` to `UVal` (Eq. 21) -/

/-- `S6` (Eq. 21): Reflected 2-level substitution turns `(geomCount P) ^ 2` into a lower bound
    on `UVal (n ^ 2) (m ^ 2)` up to a `128 * D X` loss. -/
theorem geom_to_strict_dyadic
    (hReflSub : ∀ {n m : ℕ} (P : WordLaw n m), ∃ Q : WordLaw (n * n) (m * m),
      ∑ h : NeWord n m, ∑ h' : NeWord n m,
        min (rMass P h * lMass P h') (lMass P h * rMass P h') ≤ strictCount Q)
    {X n m : ℕ} (hX : 1 ≤ X) (hn : 1 ≤ n) (hm : 1 ≤ m) (hbud : n ^ 2 * m ≤ X)
    (P : WordLaw n m) (hGP : 1 ≤ (n : ℝ) * geomCount P) :
    (geomCount P) ^ 2 / (128 * (D X : ℝ)) ≤ UVal (n ^ 2) (m ^ 2) := by
  let d : ℕ := D X
  have hd1 : 1 ≤ d := one_le_D X
  have hd_pos : (0 : ℝ) < (d : ℝ) := D_pos X
  -- Partition `NeWord n m` into good prefixes (`2 ^ (-4d) ≤ r / l < 2 ^ (4d)`) and bad prefixes
  let H_good : Finset (NeWord n m) := Finset.univ.filter (fun h : NeWord n m =>
    0 < rMass P h ∧ 0 < lMass P h ∧
    (2 : ℝ) ^ (-(4 * (d : ℤ))) ≤ rMass P h / lMass P h ∧
    rMass P h / lMass P h < (2 : ℝ) ^ (4 * (d : ℤ)))
  let H_bad : Finset (NeWord n m) := Finset.univ.filter (fun h : NeWord n m => h ∉ H_good)
  -- Bound the bad prefixes: each has `√(r * l) ≤ (r + l) * 2 ^ (-2d)`
  have hbad_pt : ∀ h ∈ H_bad,
      Real.sqrt (rMass P h * lMass P h) ≤ (rMass P h + lMass P h) * (2 : ℝ) ^ (-(2 * (d : ℤ))) := by
    intro h hh
    have hnot : h ∉ H_good := (Finset.mem_filter.mp hh).2
    have hr := rMass_nonneg P h
    have hl := lMass_nonneg P h
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * (d : ℤ))) := by positivity
    by_cases hr0 : rMass P h = 0
    · rw [hr0, zero_mul, Real.sqrt_zero]; positivity
    by_cases hl0 : lMass P h = 0
    · rw [hl0, mul_zero, Real.sqrt_zero]; positivity
    have hr_pos : 0 < rMass P h := lt_of_le_of_ne hr (Ne.symm hr0)
    have hl_pos : 0 < lMass P h := lt_of_le_of_ne hl (Ne.symm hl0)
    have hnot' : ¬ ((2 : ℝ) ^ (-(4 * (d : ℤ))) ≤ rMass P h / lMass P h ∧
        rMass P h / lMass P h < (2 : ℝ) ^ (4 * (d : ℤ))) := by
      intro hc
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_pos, hl_pos, hc.1, hc.2⟩)
    rw [not_and_or, not_le, not_lt] at hnot'
    have hpow_sq : ((2 : ℝ) ^ (-(2 * (d : ℤ)))) ^ 2 = (2 : ℝ) ^ (-(4 * (d : ℤ))) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    rcases hnot' with hlt | hge
    · -- `r / l < 2 ^ (-4d)` → `r * l ≤ (l * 2 ^ (-2d)) ^ 2`
      have hrl : rMass P h ≤ lMass P h * (2 : ℝ) ^ (-(4 * (d : ℤ))) := by
        have := le_of_lt ((div_lt_iff₀ hl_pos).mp hlt); linarith
      have hsq : rMass P h * lMass P h ≤ (lMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ)))) ^ 2 := by
        calc
          rMass P h * lMass P h ≤ (lMass P h * (2 : ℝ) ^ (-(4 * (d : ℤ)))) * lMass P h :=
            mul_le_mul_of_nonneg_right hrl hl
          _ = (lMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ)))) ^ 2 := by rw [mul_pow, hpow_sq]; ring
      have hsqrt : Real.sqrt (rMass P h * lMass P h) ≤ lMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ))) := by
        calc
          Real.sqrt (rMass P h * lMass P h) ≤ Real.sqrt ((lMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ)))) ^ 2) :=
            Real.sqrt_le_sqrt hsq
          _ = lMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ))) := Real.sqrt_sq (by positivity)
      nlinarith
    · -- `2 ^ (4d) ≤ r / l` → `l ≤ r * 2 ^ (-4d)` → `r * l ≤ (r * 2 ^ (-2d)) ^ 2`
      have hlr : lMass P h ≤ rMass P h * (2 : ℝ) ^ (-(4 * (d : ℤ))) := by
        have h1 : (2 : ℝ) ^ (4 * (d : ℤ)) * lMass P h ≤ rMass P h := (le_div_iff₀ hl_pos).mp hge
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(4 * (d : ℤ))))
        have hcancel : (2 : ℝ) ^ (4 * (d : ℤ)) * lMass P h * (2 : ℝ) ^ (-(4 * (d : ℤ))) = lMass P h := by
          rw [mul_right_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          simp
        rwa [hcancel] at h2
      have hsq : rMass P h * lMass P h ≤ (rMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ)))) ^ 2 := by
        calc
          rMass P h * lMass P h ≤ rMass P h * (rMass P h * (2 : ℝ) ^ (-(4 * (d : ℤ)))) :=
            mul_le_mul_of_nonneg_left hlr hr
          _ = (rMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ)))) ^ 2 := by rw [mul_pow, hpow_sq]; ring
      have hsqrt : Real.sqrt (rMass P h * lMass P h) ≤ rMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ))) := by
        calc
          Real.sqrt (rMass P h * lMass P h) ≤ Real.sqrt ((rMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ)))) ^ 2) :=
            Real.sqrt_le_sqrt hsq
          _ = rMass P h * (2 : ℝ) ^ (-(2 * (d : ℤ))) := Real.sqrt_sq (by positivity)
      nlinarith
  have hbad_sum : ∑ h ∈ H_bad, Real.sqrt (rMass P h * lMass P h) ≤ geomCount P / 2 := by
    have h1 : ∑ h ∈ H_bad, Real.sqrt (rMass P h * lMass P h) ≤
        2 * (m : ℝ) * (2 : ℝ) ^ (-(2 * (d : ℤ))) := by
      calc
        ∑ h ∈ H_bad, Real.sqrt (rMass P h * lMass P h)
            ≤ ∑ h ∈ H_bad, (rMass P h + lMass P h) * (2 : ℝ) ^ (-(2 * (d : ℤ))) :=
              Finset.sum_le_sum hbad_pt
        _ = (∑ h ∈ H_bad, (rMass P h + lMass P h)) * (2 : ℝ) ^ (-(2 * (d : ℤ))) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ h : NeWord n m, (prefMass P h + prefMass P h)) * (2 : ℝ) ^ (-(2 * (d : ℤ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc
                ∑ h ∈ H_bad, (rMass P h + lMass P h)
                    ≤ ∑ h ∈ H_bad, (prefMass P h + prefMass P h) :=
                      Finset.sum_le_sum fun h _ => add_le_add (rMass_le_prefMass P h) (lMass_le_prefMass P h)
                _ ≤ ∑ h : NeWord n m, (prefMass P h + prefMass P h) :=
                      Finset.sum_le_univ_sum_of_nonneg fun h => add_nonneg (prefMass_nonneg P h) (prefMass_nonneg P h)
        _ = (2 * meanLen P) * (2 : ℝ) ^ (-(2 * (d : ℤ))) := by
              rw [Finset.sum_add_distrib, sum_prefMass_eq_meanLen]; ring
        _ ≤ (2 * (m : ℝ)) * (2 : ℝ) ^ (-(2 * (d : ℤ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (meanLen_le_bound P) (by norm_num)) (by positivity)
    have h2 : 2 * (m : ℝ) * (2 : ℝ) ^ (-(2 * (d : ℤ))) ≤ geomCount P / 2 := by
      -- Since `X + 1 ≤ 2 ^ d`, `4 * n * m ≤ 4 * X ≤ (X + 1) ^ 2 ≤ 2 ^ (2 * d)`,
      -- and `1 ≤ n * geomCount P`, so `4 * m ≤ geomCount P * 2 ^ (2 * d)`.
      have hX_lt : X + 1 ≤ 2 ^ d := lt_two_pow_D X
      have h4X : 4 * X ≤ (2 ^ d) ^ 2 := by nlinarith
      have hnm : n * m ≤ X := by
        have hnsq : n ≤ n ^ 2 := by nlinarith
        exact (Nat.mul_le_mul_right m hnsq).trans hbud
      have h4nm : (4 : ℝ) * (n : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ (2 * (d : ℤ)) := by
        have hnat : 4 * n * m ≤ 2 ^ (2 * d) := by
          have h1 : 4 * n * m = 4 * (n * m) := by ring
          have h2 : 4 * (n * m) ≤ 4 * X := Nat.mul_le_mul_left 4 hnm
          have h3 : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
          omega
        have hr : ((4 * n * m : ℕ) : ℝ) ≤ ((2 ^ (2 * d) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [← zpow_natCast] using hr
      have h4m : 4 * (m : ℝ) ≤ geomCount P * (2 : ℝ) ^ (2 * (d : ℤ)) := by
        calc
          4 * (m : ℝ) ≤ 4 * (m : ℝ) * ((n : ℝ) * geomCount P) := by
                have hm_nn : (0 : ℝ) ≤ 4 * (m : ℝ) := by positivity
                nlinarith
          _ = (4 * (n : ℝ) * (m : ℝ)) * geomCount P := by ring
          _ ≤ (2 : ℝ) ^ (2 * (d : ℤ)) * geomCount P :=
                mul_le_mul_of_nonneg_right h4nm (geomCount_nonneg P)
          _ = geomCount P * (2 : ℝ) ^ (2 * (d : ℤ)) := mul_comm _ _
      have hmul := mul_le_mul_of_nonneg_right h4m (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (d : ℤ))))
      have hcancel : geomCount P * (2 : ℝ) ^ (2 * (d : ℤ)) * (2 : ℝ) ^ (-(2 * (d : ℤ))) = geomCount P := by
        rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        simp
      rw [hcancel] at hmul
      linarith
    exact h1.trans h2
  have hgood_sum : geomCount P / 2 ≤ ∑ h ∈ H_good, Real.sqrt (rMass P h * lMass P h) := by
    have hsplit : geomCount P =
        (∑ h ∈ H_good, Real.sqrt (rMass P h * lMass P h)) +
        (∑ h ∈ H_bad, Real.sqrt (rMass P h * lMass P h)) := by
      unfold geomCount
      have hH_good_eq : H_good = Finset.univ.filter (fun h : NeWord n m => h ∈ H_good) := by
        ext h; simp
      have hH_bad_eq : H_bad = Finset.univ.filter (fun h : NeWord n m => ¬ h ∈ H_good) := rfl
      rw [hH_good_eq, hH_bad_eq]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : NeWord n m => h ∈ H_good)
        (fun h => Real.sqrt (rMass P h * lMass P h))).symm
    linarith
  -- Partition `H_good` into `8 * d` dyadic ratio bands
  let band : NeWord n m → ℕ := fun h => Int.toNat (⌊Real.logb 2 (rMass P h / lMass P h)⌋ + 4 * (d : ℤ))
  have hband_mem : ∀ h ∈ H_good, band h ∈ Finset.range (8 * d) := by
    intro h hh
    have hm := (Finset.mem_filter.mp hh).2
    have hrat_pos : 0 < rMass P h / lMass P h := div_pos hm.1 hm.2.1
    have hlo : -(4 * (d : ℤ)) ≤ Real.logb 2 (rMass P h / lMass P h) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hm.2.2.1
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at h
      simpa using h
    have hhi : Real.logb 2 (rMass P h / lMass P h) < (4 * (d : ℤ) : ℝ) := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hrat_pos hm.2.2.2
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at h
      simpa using h
    have hfl_lo : -(4 * (d : ℤ)) ≤ ⌊Real.logb 2 (rMass P h / lMass P h)⌋ := Int.le_floor.mpr (by exact_mod_cast hlo)
    have hfl_hi : ⌊Real.logb 2 (rMass P h / lMass P h)⌋ < 4 * (d : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hhi)
    rw [Finset.mem_range]
    dsimp only [band]
    omega
  have hband_ratio : ∀ h ∈ H_good,
      let e : ℤ := (band h : ℤ) - 4 * (d : ℤ)
      (2 : ℝ) ^ e ≤ rMass P h / lMass P h ∧ rMass P h / lMass P h ≤ (2 : ℝ) ^ (e + 1) := by
    intro h hh e
    have hm := (Finset.mem_filter.mp hh).2
    have hrat_pos : 0 < rMass P h / lMass P h := div_pos hm.1 hm.2.1
    have hlo : -(4 * (d : ℤ)) ≤ Real.logb 2 (rMass P h / lMass P h) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hm.2.2.1
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at h
      simpa using h
    have hfl_lo : -(4 * (d : ℤ)) ≤ ⌊Real.logb 2 (rMass P h / lMass P h)⌋ := Int.le_floor.mpr (by exact_mod_cast hlo)
    have he_eq : e = ⌊Real.logb 2 (rMass P h / lMass P h)⌋ := by
      dsimp only [e, band]; omega
    rw [he_eq]
    have hfl1 : (⌊Real.logb 2 (rMass P h / lMass P h)⌋ : ℝ) ≤ Real.logb 2 (rMass P h / lMass P h) :=
      Int.floor_le _
    have hfl2 : Real.logb 2 (rMass P h / lMass P h) ≤ (⌊Real.logb 2 (rMass P h / lMass P h)⌋ : ℝ) + 1 :=
      le_of_lt (Int.lt_floor_add_one _)
    have hpow_eq : (2 : ℝ) ^ Real.logb 2 (rMass P h / lMass P h) = rMass P h / lMass P h :=
      Real.rpow_logb (by norm_num) (by norm_num) hrat_pos
    constructor
    · conv_rhs => rw [← hpow_eq]
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl1
    · conv_lhs => rw [← hpow_eq]
      rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl2
  -- Within a single band, `min (r h * l h') (l h * r h') ≥ (1 / √2) * √(r h * l h) * √(r h' * l h')`
  have hsame_band : ∀ k ∈ Finset.range (8 * d),
      ∀ h ∈ H_good.filter (fun h => band h = k), ∀ h' ∈ H_good.filter (fun h => band h = k),
        (1 / Real.sqrt 2) * (Real.sqrt (rMass P h * lMass P h) * Real.sqrt (rMass P h' * lMass P h')) ≤
          min (rMass P h * lMass P h') (lMass P h * rMass P h') := by
    intro k _ h hh h' hh'
    have hm := Finset.mem_filter.mp hh
    have hm' := Finset.mem_filter.mp hh'
    have h1 := hband_ratio h hm.1
    have h2 := hband_ratio h' hm'.1
    rw [hm.2] at h1
    rw [hm'.2] at h2
    have hl_pos := (Finset.mem_filter.mp hm.1).2.2.1
    have hl'_pos := (Finset.mem_filter.mp hm'.1).2.2.1
    let e : ℤ := (k : ℤ) - 4 * (d : ℤ)
    have hpow1 : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    have hr1_lo : (2 : ℝ) ^ e * lMass P h ≤ rMass P h := (le_div_iff₀ hl_pos).mp h1.1
    have hr1_hi : rMass P h ≤ 2 * (2 : ℝ) ^ e * lMass P h := by
      have := (div_le_iff₀ hl_pos).mp h1.2; rw [hpow1] at this; linarith
    have hr2_lo : (2 : ℝ) ^ e * lMass P h' ≤ rMass P h' := (le_div_iff₀ hl'_pos).mp h2.1
    have hr2_hi : rMass P h' ≤ 2 * (2 : ℝ) ^ e * lMass P h' := by
      have := (div_le_iff₀ hl'_pos).mp h2.2; rw [hpow1] at this; linarith
    have he_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    -- Show `A ≤ 2 * B` and `B ≤ 2 * A` for `A = r h * l h'`, `B = l h * r h'`
    have hAB : rMass P h * lMass P h' ≤ 2 * (lMass P h * rMass P h') := by
      have h_a : rMass P h * lMass P h' ≤ 2 * (2 : ℝ) ^ e * lMass P h * lMass P h' :=
        mul_le_mul_of_nonneg_right hr1_hi (le_of_lt hl'_pos)
      have h_b : 2 * (2 : ℝ) ^ e * lMass P h * lMass P h' ≤ 2 * (lMass P h * rMass P h') := by
        have := mul_le_mul_of_nonneg_left hr2_lo (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hl_pos))
        linarith
      exact h_a.trans h_b
    have hBA : lMass P h * rMass P h' ≤ 2 * (rMass P h * lMass P h') := by
      have h_a : lMass P h * rMass P h' ≤ 2 * (2 : ℝ) ^ e * lMass P h * lMass P h' := by
        have := mul_le_mul_of_nonneg_left hr2_hi (le_of_lt hl_pos)
        linarith
      have h_b : 2 * (2 : ℝ) ^ e * lMass P h * lMass P h' ≤ 2 * (rMass P h * lMass P h') := by
        have := mul_le_mul_of_nonneg_right hr1_lo (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hl'_pos))
        linarith
      exact h_a.trans h_b
    have hmin_nn : 0 ≤ min (rMass P h * lMass P h') (lMass P h * rMass P h') :=
      le_min (mul_nonneg (rMass_nonneg P h) (lMass_nonneg P h'))
        (mul_nonneg (lMass_nonneg P h) (rMass_nonneg P h'))
    have hprod_le : (rMass P h * lMass P h) * (rMass P h' * lMass P h') ≤
        2 * (min (rMass P h * lMass P h') (lMass P h * rMass P h')) ^ 2 := by
      have hre : (rMass P h * lMass P h) * (rMass P h' * lMass P h') =
          (rMass P h * lMass P h') * (lMass P h * rMass P h') := by ring
      rw [hre]
      by_cases hle : rMass P h * lMass P h' ≤ lMass P h * rMass P h'
      · rw [min_eq_left hle, sq]
        have := mul_le_mul_of_nonneg_left hBA (mul_nonneg (rMass_nonneg P h) (lMass_nonneg P h'))
        linarith
      · rw [min_eq_right (le_of_not_ge hle), sq]
        have := mul_le_mul_of_nonneg_right hAB (mul_nonneg (lMass_nonneg P h) (rMass_nonneg P h'))
        linarith
    have hsqrt_le : Real.sqrt (rMass P h * lMass P h) * Real.sqrt (rMass P h' * lMass P h') ≤
        Real.sqrt 2 * min (rMass P h * lMass P h') (lMass P h * rMass P h') := by
      rw [← Real.sqrt_mul (mul_nonneg (rMass_nonneg P h) (lMass_nonneg P h))]
      calc
        Real.sqrt ((rMass P h * lMass P h) * (rMass P h' * lMass P h'))
            ≤ Real.sqrt (2 * (min (rMass P h * lMass P h') (lMass P h * rMass P h')) ^ 2) :=
              Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt 2 * min (rMass P h * lMass P h') (lMass P h * rMass P h') := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hmin_nn]
    rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    exact hsqrt_le
  -- Sum over pairs `(h, h')` in the same band, apply Cauchy-Schwarz across the `8 * d` bands,
  -- and connect to `UVal (n ^ 2) (m ^ 2)` via `hReflSub P`
  obtain ⟨Q, hQ⟩ := hReflSub P
  have hQ_le_U : strictCount Q ≤ UVal (n ^ 2) (m ^ 2) := by
    rw [sq, sq]; exact le_UVal Q
  let S_band : ℕ → ℝ := fun k =>
    ∑ h ∈ H_good.filter (fun h => band h = k), Real.sqrt (rMass P h * lMass P h)
  have hsum_S : ∑ k ∈ Finset.range (8 * d), S_band k =
      ∑ h ∈ H_good, Real.sqrt (rMass P h * lMass P h) :=
    Finset.sum_fiberwise_of_maps_to hband_mem _
  have hdouble_ge :
      (1 / Real.sqrt 2) * ∑ k ∈ Finset.range (8 * d), (S_band k) ^ 2 ≤
        ∑ h : NeWord n m, ∑ h' : NeWord n m,
          min (rMass P h * lMass P h') (lMass P h * rMass P h') := by
    have hdisj_band : ∀ k₁ ∈ Finset.range (8 * d), ∀ k₂ ∈ Finset.range (8 * d), k₁ ≠ k₂ →
        Disjoint (H_good.filter (fun h => band h = k₁)) (H_good.filter (fun h => band h = k₂)) := by
      intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]
      intro h h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hinner : ∀ k ∈ Finset.range (8 * d),
        (1 / Real.sqrt 2) * (S_band k) ^ 2 ≤
          ∑ h ∈ H_good.filter (fun h => band h = k),
            ∑ h' ∈ H_good.filter (fun h => band h = k),
              min (rMass P h * lMass P h') (lMass P h * rMass P h') := by
      intro k hk
      calc
        (1 / Real.sqrt 2) * (S_band k) ^ 2
            = ∑ h ∈ H_good.filter (fun h => band h = k),
                ∑ h' ∈ H_good.filter (fun h => band h = k),
                  (1 / Real.sqrt 2) * (Real.sqrt (rMass P h * lMass P h) * Real.sqrt (rMass P h' * lMass P h')) := by
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ h ∈ H_good.filter (fun h => band h = k),
              ∑ h' ∈ H_good.filter (fun h => band h = k),
                min (rMass P h * lMass P h') (lMass P h * rMass P h') :=
              Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' => hsame_band k hk h hh h' hh'
    calc
      (1 / Real.sqrt 2) * ∑ k ∈ Finset.range (8 * d), (S_band k) ^ 2
          = ∑ k ∈ Finset.range (8 * d), (1 / Real.sqrt 2) * (S_band k) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range (8 * d),
            ∑ h ∈ H_good.filter (fun h => band h = k),
              ∑ h' ∈ H_good.filter (fun h => band h = k),
                min (rMass P h * lMass P h') (lMass P h * rMass P h') :=
            Finset.sum_le_sum hinner
      _ ≤ ∑ k ∈ Finset.range (8 * d),
            ∑ h ∈ H_good.filter (fun h => band h = k),
              ∑ h' : NeWord n m, min (rMass P h * lMass P h') (lMass P h * rMass P h') := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun h _ => ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun h' =>
              le_min (mul_nonneg (rMass_nonneg P h) (lMass_nonneg P h'))
                (mul_nonneg (lMass_nonneg P h) (rMass_nonneg P h'))
      _ = ∑ h ∈ H_good, ∑ h' : NeWord n m, min (rMass P h * lMass P h') (lMass P h * rMass P h') :=
            Finset.sum_fiberwise_of_maps_to hband_mem _
      _ ≤ ∑ h : NeWord n m, ∑ h' : NeWord n m, min (rMass P h * lMass P h') (lMass P h * rMass P h') :=
            Finset.sum_le_univ_sum_of_nonneg fun h => Finset.sum_nonneg fun h' _ =>
              le_min (mul_nonneg (rMass_nonneg P h) (lMass_nonneg P h'))
                (mul_nonneg (lMass_nonneg P h) (rMass_nonneg P h'))
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.range (8 * d)) S_band
  rw [Finset.card_range, hsum_S] at hcs
  have hsq_good : (geomCount P) ^ 2 / 4 ≤ (∑ h ∈ H_good, Real.sqrt (rMass P h * lMass P h)) ^ 2 := by
    have hnn : 0 ≤ geomCount P / 2 := div_nonneg (geomCount_nonneg P) (by norm_num)
    have hsq := mul_le_mul hgood_sum hgood_sum hnn (le_trans hnn hgood_sum)
    linarith
  have h8d_pos : (0 : ℝ) < (8 * (d : ℝ)) := by positivity
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hchain : (geomCount P) ^ 2 / (128 * (d : ℝ)) ≤
      (1 / Real.sqrt 2) * ∑ k ∈ Finset.range (8 * d), (S_band k) ^ 2 := by
    have h1 : (geomCount P) ^ 2 / (32 * (d : ℝ)) ≤ ∑ k ∈ Finset.range (8 * d), (S_band k) ^ 2 := by
      have hcs' : (∑ h ∈ H_good, Real.sqrt (rMass P h * lMass P h)) ^ 2 ≤
          (8 * (d : ℝ)) * ∑ k ∈ Finset.range (8 * d), (S_band k) ^ 2 := by
        simpa [Nat.cast_mul] using hcs
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (d : ℝ))]
      linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt2_le2
    calc
      (geomCount P) ^ 2 / (128 * (d : ℝ))
          ≤ (geomCount P) ^ 2 / (64 * (d : ℝ)) := by
            refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ = (1 / 2) * ((geomCount P) ^ 2 / (32 * (d : ℝ))) := by ring
      _ ≤ (1 / Real.sqrt 2) * ∑ k ∈ Finset.range (8 * d), (S_band k) ^ 2 :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
  exact hchain.trans (hdouble_ge.trans (hQ.trans hQ_le_U))

/-! ## Section 7 (`S7_core`): Quantitative Lower-Bound Witness at Every `T ≥ 16` -/

/-- `S7_core`: For every `T ≥ 16`, combines `S5` and `S6` at `X = Nat.sqrt T / 4` to produce
    `n', m' ≥ 1` with `16 * n' ^ 2 * m' ≤ T` and `Q : WordLaw n' m'` achieving
    `(2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ E * (D T : ℝ) ^ (-7 : ℤ) ≤
      (n' : ℝ) * strictCount Q / (2048 * Real.logb 2 (4 * m'))`. -/
theorem exists_dyadic_pair_for_lower {E : ℝ}
    (hE : (13 : ℝ) / 25 < E ∧ E ≤ 2 / 3)
    (hG : ∀ {n m : ℕ}, 1 ≤ n → ∀ P : WordLaw n m,
      geomCount P ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen P) ^ E)
    (hU_lim : ∀ ε > 0, ∃ n m : ℕ, 2 ≤ n ∧ 1 ≤ m ∧
      Real.log ((n : ℝ) * UVal n m) / Real.log ((n : ℝ) ^ 2 * m) > E - ε)
    (hU_supermult : ∀ n m n' m' : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ n' → 1 ≤ m' →
      UVal n m * UVal n' m' ≤ UVal (n * n') (m * m'))
    (hU_mono : ∀ {n n' m m' : ℕ}, n ≤ n' → m ≤ m' → UVal n m ≤ UVal n' m')
    (hReflSub : ∀ {n m : ℕ} (P : WordLaw n m), ∃ Q : WordLaw (n * n) (m * m),
      ∑ h : NeWord n m, ∑ h' : NeWord n m,
        min (rMass P h * lMass P h') (lMass P h * rMass P h') ≤ strictCount Q)
    {T : ℕ} (hT : 16 ≤ T) :
    ∃ (n' m' : ℕ), 1 ≤ n' ∧ 1 ≤ m' ∧ 16 * n' ^ 2 * m' ≤ T ∧
      ∃ Q : WordLaw n' m',
        (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ E * (D T : ℝ) ^ (-7 : ℤ) ≤
          (n' : ℝ) * strictCount Q / (2048 * Real.logb 2 (4 * (m' : ℝ))) := by
  have hE0 : 0 < E := by linarith [hE.1]
  let s : ℕ := Nat.sqrt T
  have hs4 : 4 ≤ s := Nat.le_sqrt.mpr (by omega)
  let X : ℕ := s / 4
  have hX1 : 1 ≤ X := by omega
  have h16X2 : 16 * X ^ 2 ≤ T := by
    have h4X : 4 * X ≤ s := by omega
    have hsq : (4 * X) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left h4X 2
    have hs2 : s ^ 2 ≤ T := by simpa [sq] using Nat.sqrt_le T
    linarith
  have hX_le_T : X ≤ T := by nlinarith
  have hDX_le_DT : (D X : ℝ) ≤ (D T : ℝ) := by exact_mod_cast D_mono hX_le_T
  -- Show `(T : ℝ) ^ E / 16 ≤ (X : ℝ) ^ (2 * E)`
  have hTE_le : (T : ℝ) ^ E / 16 ≤ (X : ℝ) ^ (2 * E) := by
    have hT_lt : T ≤ 64 * X ^ 2 := by
      have h1 : T < (s + 1) ^ 2 := Nat.lt_succ_sqrt' T
      have h2 : s + 1 ≤ 8 * X := by omega
      have h3 : (s + 1) ^ 2 ≤ (8 * X) ^ 2 := Nat.pow_le_pow_left h2 2
      linarith
    have hTr : (T : ℝ) ≤ (64 : ℝ) * (X : ℝ) ^ 2 := by exact_mod_cast hT_lt
    have h64E : (64 : ℝ) ^ E ≤ 16 := by
      have h1 : (64 : ℝ) ^ E ≤ (64 : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hE.2
      have h2 : (64 : ℝ) ^ ((2 : ℝ) / 3) = 16 := by
        rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      linarith
    have hrpow : (T : ℝ) ^ E ≤ 16 * (X : ℝ) ^ (2 * E) := by
      calc
        (T : ℝ) ^ E ≤ ((64 : ℝ) * (X : ℝ) ^ 2) ^ E :=
              Real.rpow_le_rpow (Nat.cast_nonneg T) hTr (le_of_lt hE0)
        _ = (64 : ℝ) ^ E * ((X : ℝ) ^ 2) ^ E :=
              Real.mul_rpow (by norm_num) (sq_nonneg _)
        _ = (64 : ℝ) ^ E * (X : ℝ) ^ (2 * E) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
              simp [mul_comm]
        _ ≤ 16 * (X : ℝ) ^ (2 * E) :=
              mul_le_mul_of_nonneg_right h64E (Real.rpow_nonneg (Nat.cast_nonneg X) _)
    linarith
  -- Pick a dyadic `(n, m)` and `P : WordLaw n m` attaining `≥ (9 / 10) * AVal X` and `≥ 1`
  have hex_P : ∃ (p : DyadicPair X) (P : WordLaw p.1.1 p.1.2),
      1 ≤ (p.1.1 : ℝ) * geomCount P ∧ (9 / 10 : ℝ) * AVal X ≤ (p.1.1 : ℝ) * geomCount P := by
    have hA1 : 1 ≤ AVal X := one_le_AVal hX1
    by_cases hAeq : AVal X = 1
    · refine ⟨⟨(1, 1), ⟨0, rfl⟩, le_rfl, by simpa using hX1⟩, singletonLaw 1 1 le_rfl le_rfl, ?_, ?_⟩
      · have := one_le_geomCount_singletonLaw (n := 1) (m := 1) le_rfl le_rfl
        simpa using this
      · have := one_le_geomCount_singletonLaw (n := 1) (m := 1) le_rfl le_rfl
        rw [hAeq]; simp; linarith
    · have hAgt : 1 < AVal X := lt_of_le_of_ne hA1 (Ne.symm hAeq)
      let c : ℝ := max 1 ((9 / 10 : ℝ) * AVal X)
      have hc_lt : c < AVal X := max_lt hAgt (by linarith)
      have : Nonempty (DyadicPair X) := nonempty_DyadicPair hX1
      obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup hc_lt
      obtain ⟨P, hP⟩ := exists_lt_of_lt_ciSup hp
      exact ⟨p, P, le_trans (le_max_left _ _) (le_of_lt hP),
        le_trans (le_max_right _ _) (le_of_lt hP)⟩
  obtain ⟨p, P, hGP1, hGP_near⟩ := hex_P
  revert P hGP1 hGP_near
  rcases p with ⟨⟨n, m⟩, ⟨a, ha⟩, hm1, hbud⟩
  dsimp only at ha hm1 hbud
  subst ha
  intro P hGP1 hGP_near
  have hn1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  -- Apply `S6`
  have hS6 := geom_to_strict_dyadic hReflSub hX1 hn1 hm1 hbud P hGP1
  -- Pick `Q : WordLaw ((2 ^ a) ^ 2) (m ^ 2)` attaining `≥ (9 / 10) * UVal ((2 ^ a) ^ 2) (m ^ 2)`
  have hGP_pos : 0 < geomCount P := by
    have hn_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hGP1) (le_of_lt hn_pos)
  have hU_pos : 0 < UVal ((2 ^ a) ^ 2) (m ^ 2) :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hGP_pos) (by have := D_pos X; positivity)) hS6
  obtain ⟨Q, hQ_near⟩ := exists_lt_of_lt_ciSup (show (9 / 10 : ℝ) * UVal ((2 ^ a) ^ 2) (m ^ 2) <
    UVal ((2 ^ a) ^ 2) (m ^ 2) by linarith)
  refine ⟨(2 ^ a) ^ 2, m ^ 2, Nat.one_le_pow 2 (2 ^ a) hn1, Nat.one_le_pow 2 m hm1, ?_, Q, ?_⟩
  · calc
      16 * ((2 ^ a) ^ 2) ^ 2 * m ^ 2 = 16 * ((2 ^ a) ^ 2 * m) ^ 2 := by ring
      _ ≤ 16 * X ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hbud 2)
      _ ≤ T := h16X2
  · -- Combine `S5`, `hGP_near`, `hS6`, `hQ_near`, and `0 < logb 2 (4 * m^2) ≤ D T`
    have hS5 := iterate_split_lower hE hG hU_lim hU_supermult hU_mono X hX1
    have hDT_pos : (0 : ℝ) < (D T : ℝ) := D_pos T
    have hDX_pos : (0 : ℝ) < (D X : ℝ) := D_pos X
    have hm2_ge1 : (1 : ℝ) ≤ (m ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow 2 m hm1
    have hlogb_pos : 0 < Real.logb 2 (4 * ((m ^ 2 : ℕ) : ℝ)) :=
      Real.logb_pos (by norm_num) (by linarith)
    have hlogb_le_DT : Real.logb 2 (4 * ((m ^ 2 : ℕ) : ℝ)) ≤ (D T : ℝ) := by
      have h4m2_le_T : 4 * m ^ 2 ≤ T := by
        have h1 : 4 * m ^ 2 ≤ 16 * ((2 ^ a) ^ 2) ^ 2 * m ^ 2 := by
          have hpow1 : 1 ≤ ((2 ^ a) ^ 2) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow 2 _ hn1)
          have h4_le : 4 ≤ 16 * ((2 ^ a) ^ 2) ^ 2 := by omega
          exact Nat.mul_le_mul_right (m ^ 2) h4_le
        have h2 : 16 * ((2 ^ a) ^ 2) ^ 2 * m ^ 2 ≤ T := by
          calc
            16 * ((2 ^ a) ^ 2) ^ 2 * m ^ 2 = 16 * ((2 ^ a) ^ 2 * m) ^ 2 := by ring
            _ ≤ 16 * X ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hbud 2)
            _ ≤ T := h16X2
        exact h1.trans h2
      have h4m2_lt : 4 * ((m ^ 2 : ℕ) : ℝ) < (2 : ℝ) ^ (D T : ℕ) := by
        have hnat : 4 * m ^ 2 < 2 ^ D T := lt_of_le_of_lt h4m2_le_T (lt_two_pow_D T)
        exact_mod_cast hnat
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (le_of_lt h4m2_lt)
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    -- Square `S5`: `(AVal X) ^ 2 ≥ X ^ (2E) / (4096 ^ 2 * (D X) ^ 5)`
    have hA2_ge : (T : ℝ) ^ E / (16 * 4096 ^ 2 * (D X : ℝ) ^ 5) ≤ (AVal X) ^ 2 := by
      have hsq := mul_le_mul hS5 hS5 (by positivity) (AVal_nonneg hX1)
      have hlhs_eq :
          ((X : ℝ) ^ E / (4096 * (D X : ℝ) ^ ((5 : ℝ) / 2))) *
            ((X : ℝ) ^ E / (4096 * (D X : ℝ) ^ ((5 : ℝ) / 2))) =
          (X : ℝ) ^ (2 * E) / (4096 ^ 2 * (D X : ℝ) ^ 5) := by
        have hXE : (X : ℝ) ^ E * (X : ℝ) ^ E = (X : ℝ) ^ (2 * E) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hX1)]; congr 1; ring
        have hD5 : (D X : ℝ) ^ ((5 : ℝ) / 2) * (D X : ℝ) ^ ((5 : ℝ) / 2) = (D X : ℝ) ^ 5 := by
          rw [← Real.rpow_add hDX_pos, ← Real.rpow_natCast]; congr 1; norm_num
        rw [div_mul_div_comm, hXE]
        congr 1
        calc
          4096 * (D X : ℝ) ^ ((5 : ℝ) / 2) * (4096 * (D X : ℝ) ^ ((5 : ℝ) / 2))
              = 4096 ^ 2 * ((D X : ℝ) ^ ((5 : ℝ) / 2) * (D X : ℝ) ^ ((5 : ℝ) / 2)) := by ring
          _ = 4096 ^ 2 * (D X : ℝ) ^ 5 := by rw [hD5]
      rw [hlhs_eq, ← sq] at hsq
      have hstep : (T : ℝ) ^ E / (16 * 4096 ^ 2 * (D X : ℝ) ^ 5) ≤
          (X : ℝ) ^ (2 * E) / (4096 ^ 2 * (D X : ℝ) ^ 5) := by
        rw [show (T : ℝ) ^ E / (16 * 4096 ^ 2 * (D X : ℝ) ^ 5) =
          ((T : ℝ) ^ E / 16) / (4096 ^ 2 * (D X : ℝ) ^ 5) by ring]
        exact div_le_div_of_nonneg_right hTE_le (by positivity)
      exact hstep.trans hsq
    -- Chain everything together
    have hnum_ge : (729 / 1000 : ℝ) * (T : ℝ) ^ E / (16 * 4096 ^ 2 * 128 * (D T : ℝ) ^ 6) ≤
        (((2 ^ a) ^ 2 : ℕ) : ℝ) * strictCount Q := by
      have hGP2 : (81 / 100 : ℝ) * (AVal X) ^ 2 ≤ (((2 ^ a) ^ 2 : ℕ) : ℝ) * (geomCount P) ^ 2 := by
        have hsq := mul_le_mul hGP_near hGP_near (by have := AVal_nonneg hX1; positivity)
          (mul_nonneg (Nat.cast_nonneg _) (geomCount_nonneg P))
        have hcast : (((2 ^ a) ^ 2 : ℕ) : ℝ) * (geomCount P) ^ 2 =
            (((2 ^ a : ℕ) : ℝ) * geomCount P) * (((2 ^ a : ℕ) : ℝ) * geomCount P) := by
          push_cast; ring
        rw [hcast]; linarith
      have hDX6 : (D X : ℝ) ^ 6 ≤ (D T : ℝ) ^ 6 := pow_le_pow_left₀ (le_of_lt hDX_pos) hDX_le_DT 6
      calc
        (729 / 1000 : ℝ) * (T : ℝ) ^ E / (16 * 4096 ^ 2 * 128 * (D T : ℝ) ^ 6)
            ≤ (729 / 1000 : ℝ) * (T : ℝ) ^ E / (16 * 4096 ^ 2 * 128 * (D X : ℝ) ^ 6) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hDX6 (by norm_num))
        _ = (9 / 10 : ℝ) * ((81 / 100 : ℝ) * ((T : ℝ) ^ E / (16 * 4096 ^ 2 * (D X : ℝ) ^ 5))) /
              (128 * (D X : ℝ)) := by ring
        _ ≤ (9 / 10 : ℝ) * ((81 / 100 : ℝ) * (AVal X) ^ 2) / (128 * (D X : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA2_ge (by norm_num)) (by norm_num)
        _ ≤ (9 / 10 : ℝ) * ((((2 ^ a) ^ 2 : ℕ) : ℝ) * (geomCount P) ^ 2) / (128 * (D X : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hGP2 (by norm_num)
        _ = (9 / 10 : ℝ) * (((2 ^ a) ^ 2 : ℕ) : ℝ) * ((geomCount P) ^ 2 / (128 * (D X : ℝ))) := by ring
        _ ≤ (9 / 10 : ℝ) * (((2 ^ a) ^ 2 : ℕ) : ℝ) * UVal ((2 ^ a) ^ 2) (m ^ 2) :=
              mul_le_mul_of_nonneg_left hS6 (by positivity)
        _ = (((2 ^ a) ^ 2 : ℕ) : ℝ) * ((9 / 10 : ℝ) * UVal ((2 ^ a) ^ 2) (m ^ 2)) := by ring
        _ ≤ (((2 ^ a) ^ 2 : ℕ) : ℝ) * strictCount Q :=
              mul_le_mul_of_nonneg_left (le_of_lt hQ_near) (Nat.cast_nonneg _)
    calc
      (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ E * (D T : ℝ) ^ (-7 : ℤ)
          = (1 / 2 : ℝ) * (T : ℝ) ^ E / (16 * 4096 ^ 2 * 128 * 2048 * (D T : ℝ) ^ 7) := by
            rw [zpow_neg, zpow_neg]
            norm_num
            field_simp [hDT_pos.ne']
            ring
      _ ≤ (729 / 1000 : ℝ) * (T : ℝ) ^ E / (16 * 4096 ^ 2 * 128 * 2048 * (D T : ℝ) ^ 7) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg T) E)
      _ = ((729 / 1000 : ℝ) * (T : ℝ) ^ E / (16 * 4096 ^ 2 * 128 * (D T : ℝ) ^ 6)) /
            (2048 * (D T : ℝ)) := by ring
      _ ≤ ((((2 ^ a) ^ 2 : ℕ) : ℝ) * strictCount Q) / (2048 * (D T : ℝ)) :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ ((((2 ^ a) ^ 2 : ℕ) : ℝ) * strictCount Q) / (2048 * Real.logb 2 (4 * ((m ^ 2 : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (strictCount_nonneg Q))
              (by positivity) (by linarith)

end CalibLean
