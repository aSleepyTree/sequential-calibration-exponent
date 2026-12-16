import CalibLean.Defs
import CalibLean.WordBase
import CalibLean.MinimaxFlow

/-!
# Strict Counts, Substitution, Exponent `b(a)` and `E`, Block Bound, and Geometric Count Bound

The word-count arguments of Section 3 are organized as follows:
- C1 (`spr_sandwich`): `1 ≤ UVal n m ≤ sprVal n m ≤ 2 * UVal n m - 1`
- C2 (`substitution_lower`): 2-level & `d`-level substitution, mean length multiplicativity,
  supermultiplicativity of `UVal`
- C3 (`bExp_exists_and_props`): existence, supremum formula, monotonicity, concavity, continuity
  of `bExp`
- C4 (`EExp_eq_sup_and_bounds`): attainment, `(n, m)`-supremum formula, `13/25 < EExp ≤ 2/3`,
  and `UVal n m ≤ n^(2E-1) * m^E`
- C5 (`block_strictCount_bound`): `strictCount P ≤ (1 + meanLen P / k) * UVal n k`
- C6 (`geom_count_bound`): `geomCount P ≤ n^(2E-1) * (meanLen P)^E`
-/

open scoped Classical BigOperators

namespace CalibLean

/-! ## Section 1: Simplex Compactness, `UVal` Maximizers, and Basic Properties -/

private lemma continuous_sum_finset' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : X => ∑ i ∈ (∅ : Finset ι), f i (by assumption)) = fun _ => 0 := by
      ext; simp
    simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h12 : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := h1.add h2
    simpa only [Finset.sum_insert ha] using h12

/-- The empty word always belongs to `Word n m`. -/
def emptyWord (n m : ℕ) : Word n m := ⟨[], Nat.zero_le m⟩

instance instNonemptyWord (n m : ℕ) : Nonempty (Word n m) := ⟨emptyWord n m⟩

/-- Point-mass word law on a single word `w₀`. -/
noncomputable def pointLaw {n m : ℕ} (w₀ : Word n m) : WordLaw n m where
  prob w := if w = w₀ then 1 else 0
  nonneg w := by split_ifs <;> norm_num
  sum_eq_one := by simp

instance instNonemptyWordLaw (n m : ℕ) : Nonempty (WordLaw n m) := ⟨pointLaw (emptyWord n m)⟩

/-- Helper: sum over `y ∈ t` of fiber sums `∑ x ∈ filter (f x = y), g x` equals `∑ x ∈ filter (f x ∈ t), g x`. -/
private lemma sum_filter_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (g : α → ℝ) (P : β → Prop) [DecidablePred P] [DecidableEq β] :
    ∑ y ∈ Finset.univ.filter P, ∑ x ∈ Finset.univ.filter (fun x => f x = y), g x =
    ∑ x ∈ Finset.univ.filter (fun x => P (f x)), g x := by
  have h1 : ∀ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), g x =
      ∑ x : α, if f x = y then g x else 0 := fun y => Finset.sum_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : P (f x)
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hmem; exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)).elim
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hPy : P y := (Finset.mem_filter.mp hy).2
    have hne : f x ≠ y := fun h => hx (h ▸ hPy)
    simp [hne]

/-- Pushforward of a `WordLaw` along an arbitrary map `f : Word n₁ m₁ → Word n₂ m₂`. -/
noncomputable def pushWordLaw {n₁ m₁ n₂ m₂ : ℕ} (f : Word n₁ m₁ → Word n₂ m₂)
    (P : WordLaw n₁ m₁) : WordLaw n₂ m₂ where
  prob w₂ := ∑ w₁ ∈ Finset.univ.filter (fun w₁ => f w₁ = w₂), P.prob w₁
  nonneg _ := Finset.sum_nonneg fun _ _ => P.nonneg _
  sum_eq_one := by
    have h := sum_filter_eq_sum_fiber f P.prob (fun _ => True)
    simp only [Finset.filter_true] at h
    convert h.trans P.sum_eq_one using 2

/-- `UVal n m` is attained by a maximizing `WordLaw n m` via compactness of the finite simplex. -/
theorem exists_wordLaw_maximizer (n m : ℕ) :
    ∃ P : WordLaw n m, strictCount P = UVal n m := by
  let S : Set (Word n m → ℝ) := { p | (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1 }
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { p : Word n m → ℝ | ∀ w, 0 ≤ p w } := by
      have : { p : Word n m → ℝ | ∀ w, 0 ≤ p w } = ⋂ w : Word n m, { p | 0 ≤ p w } := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)
    have h2 : IsClosed { p : Word n m → ℝ | ∑ w, p w = 1 } :=
      isClosed_eq (continuous_sum_finset' _ _ fun w _ => continuous_apply w) continuous_const
    exact h1.inter h2
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : Word n m => Set.Icc (0 : ℝ) 1 := by
    intro p ⟨hnn, hsum⟩ w _
    refine ⟨hnn w, ?_⟩
    calc p w ≤ ∑ w' : Word n m, p w' :=
          Finset.single_le_sum (fun w' _ => hnn w') (Finset.mem_univ w)
      _ = 1 := hsum
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ : Word n m => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := ⟨(pointLaw (emptyWord n m)).prob,
    (pointLaw (emptyWord n m)).nonneg, (pointLaw (emptyWord n m)).sum_eq_one⟩
  let obj : (Word n m → ℝ) → ℝ := fun p =>
    ∑ h : NeWord n m,
      min (∑ w ∈ Finset.univ.filter (fun w => hasStrictRight h w), p w)
          (∑ w ∈ Finset.univ.filter (fun w => hasStrictLeft h w), p w)
  have hobj_cont : Continuous obj := by
    apply continuous_sum_finset'
    intro h _
    apply Continuous.min
    · exact continuous_sum_finset' _ _ fun w _ => continuous_apply w
    · exact continuous_sum_finset' _ _ fun w _ => continuous_apply w
  obtain ⟨p, hpS, hpMax⟩ := hS_compact.exists_isMaxOn hS_nonempty hobj_cont.continuousOn
  let P : WordLaw n m := ⟨p, hpS.1, hpS.2⟩
  have hge : ∀ Q : WordLaw n m, strictCount Q ≤ strictCount P := fun Q =>
    hpMax ⟨Q.nonneg, Q.sum_eq_one⟩
  refine ⟨P, le_antisymm ?_ ?_⟩
  · exact le_ciSup ⟨strictCount P, Set.forall_mem_range.mpr hge⟩ P
  · exact ciSup_le hge

lemma strictCount_nonneg {n m : ℕ} (P : WordLaw n m) : 0 ≤ strictCount P :=
  Finset.sum_nonneg fun h _ => le_min (rMass_nonneg P h) (lMass_nonneg P h)

theorem strictCount_le_UVal {n m : ℕ} (P : WordLaw n m) : strictCount P ≤ UVal n m := by
  have hbdd : BddAbove (Set.range (strictCount (n := n) (m := m))) := by
    refine ⟨(Fintype.card (NeWord n m) : ℝ), ?_⟩
    rintro _ ⟨Q, rfl⟩
    calc strictCount Q
        ≤ ∑ _h : NeWord n m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => le_trans (min_le_left _ _) ?_
          calc rMass Q h ≤ ∑ w : Word n m, Q.prob w :=
                Finset.sum_le_univ_sum_of_nonneg Q.nonneg
            _ = 1 := Q.sum_eq_one
      _ = Fintype.card (NeWord n m) := by simp
  exact le_ciSup hbdd P

lemma UVal_nonneg (n m : ℕ) : 0 ≤ UVal n m :=
  le_trans (strictCount_nonneg (pointLaw (emptyWord n m))) (strictCount_le_UVal _)

/-- A singleton word `[0]` achieves `strictCount = 1`, giving `1 ≤ UVal n m` for `n, m ≥ 1`. -/
theorem one_le_UVal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : 1 ≤ UVal n m := by
  let c₀ : Fin n := ⟨0, hn⟩
  let w₀ : Word n m := ⟨[c₀], by simpa using hm⟩
  let h₀ : NeWord n m := ⟨[c₀], by simp, by simpa using hm⟩
  let P : WordLaw n m := pointLaw w₀
  have hr : rMass P h₀ = 1 := by
    simp only [rMass, P, pointLaw]
    have hmem : w₀ ∈ Finset.univ.filter (fun w : Word n m => hasStrictRight h₀ w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], by simp [w₀, h₀], by simp⟩⟩
    rw [Finset.sum_ite_eq' _ w₀ (fun _ => (1 : ℝ))]
    simp [hmem]
  have hl : lMass P h₀ = 1 := by
    simp only [lMass, P, pointLaw]
    have hmem : w₀ ∈ Finset.univ.filter (fun w : Word n m => hasStrictLeft h₀ w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], by simp [w₀, h₀], by simp⟩⟩
    rw [Finset.sum_ite_eq' _ w₀ (fun _ => (1 : ℝ))]
    simp [hmem]
  calc (1 : ℝ) = min (rMass P h₀) (lMass P h₀) := by rw [hr, hl, min_self]
    _ ≤ strictCount P :=
      Finset.single_le_sum (fun h _ => le_min (rMass_nonneg P h) (lMass_nonneg P h))
        (Finset.mem_univ h₀)
    _ ≤ UVal n m := strictCount_le_UVal P

/-- Pushing forward a `WordLaw` along an order-preserving alphabet embedding preserves `strictCount`. -/
theorem UVal_mono_left {n₁ n₂ m : ℕ} (hn : n₁ ≤ n₂) : UVal n₁ m ≤ UVal n₂ m := by
  obtain ⟨P, hP⟩ := exists_wordLaw_maximizer n₁ m
  rw [← hP]
  let f : Word n₁ m → Word n₂ m := fun w => ⟨w.1.map (Fin.castLE hn), by simpa using w.2⟩
  let Q : WordLaw n₂ m := pushWordLaw f P
  let g : NeWord n₁ m → NeWord n₂ m := fun h =>
    ⟨h.1.map (Fin.castLE hn), by simpa using h.2.1, by simpa using h.2.2⟩
  have hg_inj : Function.Injective g := by
    intro h₁ h₂ heq
    apply Subtype.ext
    have h1 : h₁.1.map (Fin.castLE hn) = h₂.1.map (Fin.castLE hn) := congrArg Subtype.val heq
    exact List.map_injective_iff.mpr (Fin.castLE_injective hn) h1
  have hlast : ∀ h : NeWord n₁ m, lastSym (g h) = Fin.castLE hn (lastSym h) := by
    intro h
    simp only [lastSym, g, List.getLast_map]
  have hR_iff : ∀ (h : NeWord n₁ m) (w : Word n₁ m), hasStrictRight (g h) (f w) ↔ hasStrictRight h w := by
    intro h w
    constructor
    · rintro ⟨s₂, hw, hgt⟩
      have hw' : w.1.map (Fin.castLE hn) = h.1.map (Fin.castLE hn) ++ s₂ := hw
      have htake : (w.1.take h.1.length).map (Fin.castLE hn) = h.1.map (Fin.castLE hn) := by
        rw [List.map_take, hw', List.take_left' (by simp)]
      have htake' : w.1.take h.1.length = h.1 :=
        List.map_injective_iff.mpr (Fin.castLE_injective hn) htake
      have hdrop : (w.1.drop h.1.length).map (Fin.castLE hn) = s₂ := by
        rw [List.map_drop, hw', List.drop_left' (by simp)]
      refine ⟨w.1.drop h.1.length, ?_, ?_⟩
      · conv_lhs => rw [← List.take_append_drop h.1.length w.1, htake']
      · intro x hx
        have hx' : Fin.castLE hn x ∈ s₂ := hdrop ▸ List.mem_map_of_mem hx
        have hlt := hgt _ hx'
        rw [hlast h] at hlt
        exact hlt
    · rintro ⟨s, hw, hgt⟩
      refine ⟨s.map (Fin.castLE hn), ?_, ?_⟩
      · simp [f, g, hw, List.map_append]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [hlast h]
        exact hgt y hy
  have hL_iff : ∀ (h : NeWord n₁ m) (w : Word n₁ m), hasStrictLeft (g h) (f w) ↔ hasStrictLeft h w := by
    intro h w
    constructor
    · rintro ⟨s₂, hw, hlt⟩
      have hw' : w.1.map (Fin.castLE hn) = h.1.map (Fin.castLE hn) ++ s₂ := hw
      have htake : (w.1.take h.1.length).map (Fin.castLE hn) = h.1.map (Fin.castLE hn) := by
        rw [List.map_take, hw', List.take_left' (by simp)]
      have htake' : w.1.take h.1.length = h.1 :=
        List.map_injective_iff.mpr (Fin.castLE_injective hn) htake
      have hdrop : (w.1.drop h.1.length).map (Fin.castLE hn) = s₂ := by
        rw [List.map_drop, hw', List.drop_left' (by simp)]
      refine ⟨w.1.drop h.1.length, ?_, ?_⟩
      · conv_lhs => rw [← List.take_append_drop h.1.length w.1, htake']
      · intro x hx
        have hx' : Fin.castLE hn x ∈ s₂ := hdrop ▸ List.mem_map_of_mem hx
        have hlt' := hlt _ hx'
        rw [hlast h] at hlt'
        exact hlt'
    · rintro ⟨s, hw, hlt⟩
      refine ⟨s.map (Fin.castLE hn), ?_, ?_⟩
      · simp [f, g, hw, List.map_append]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [hlast h]
        exact hlt y hy
  have hr_eq : ∀ h : NeWord n₁ m, rMass Q (g h) = rMass P h := by
    intro h
    simp only [rMass, Q, pushWordLaw]
    have h1 := sum_filter_eq_sum_fiber f P.prob (fun w₂ => hasStrictRight (g h) w₂)
    calc ∑ w₂ ∈ Finset.univ.filter (fun w₂ : Word n₂ m => hasStrictRight (g h) w₂),
          ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n₁ m => f w₁ = w₂), P.prob w₁
        = ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n₁ m => hasStrictRight (g h) (f w₁)), P.prob w₁ := by
          convert h1
      _ = ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n₁ m => hasStrictRight h w₁), P.prob w₁ := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext w₁; simp [hR_iff]
  have hl_eq : ∀ h : NeWord n₁ m, lMass Q (g h) = lMass P h := by
    intro h
    simp only [lMass, Q, pushWordLaw]
    have h1 := sum_filter_eq_sum_fiber f P.prob (fun w₂ => hasStrictLeft (g h) w₂)
    calc ∑ w₂ ∈ Finset.univ.filter (fun w₂ : Word n₂ m => hasStrictLeft (g h) w₂),
          ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n₁ m => f w₁ = w₂), P.prob w₁
        = ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n₁ m => hasStrictLeft (g h) (f w₁)), P.prob w₁ := by
          convert h1
      _ = ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n₁ m => hasStrictLeft h w₁), P.prob w₁ := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext w₁; simp [hL_iff]
  calc strictCount P
      = ∑ h : NeWord n₁ m, min (rMass Q (g h)) (lMass Q (g h)) :=
        Finset.sum_congr rfl fun h _ => by rw [hr_eq h, hl_eq h]
    _ = ∑ h₂ ∈ Finset.univ.image g, min (rMass Q h₂) (lMass Q h₂) := by
        rw [Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
    _ ≤ strictCount Q :=
        Finset.sum_le_univ_sum_of_nonneg fun h₂ => le_min (rMass_nonneg Q h₂) (lMass_nonneg Q h₂)
    _ ≤ UVal n₂ m := strictCount_le_UVal Q

/-- Increasing the length budget `m` cannot decrease `UVal n m`. -/
theorem UVal_mono_right {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : UVal n m₁ ≤ UVal n m₂ := by
  obtain ⟨P, hP⟩ := exists_wordLaw_maximizer n m₁
  rw [← hP]
  let f : Word n m₁ → Word n m₂ := fun w => ⟨w.1, le_trans w.2 hm⟩
  let Q : WordLaw n m₂ := pushWordLaw f P
  let g : NeWord n m₁ → NeWord n m₂ := fun h => ⟨h.1, h.2.1, le_trans h.2.2 hm⟩
  have hg_inj : Function.Injective g := fun h₁ h₂ heq =>
    Subtype.ext (congrArg (fun x : NeWord n m₂ => x.1) heq)
  have hr_eq : ∀ h : NeWord n m₁, rMass Q (g h) = rMass P h := by
    intro h
    simp only [rMass, Q, pushWordLaw]
    have h1 := sum_filter_eq_sum_fiber f P.prob (fun w₂ => hasStrictRight (g h) w₂)
    calc ∑ w₂ ∈ Finset.univ.filter (fun w₂ : Word n m₂ => hasStrictRight (g h) w₂),
          ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n m₁ => f w₁ = w₂), P.prob w₁
        = ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n m₁ => hasStrictRight (g h) (f w₁)), P.prob w₁ := by
          convert h1
      _ = ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n m₁ => hasStrictRight h w₁), P.prob w₁ := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext w₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
  have hl_eq : ∀ h : NeWord n m₁, lMass Q (g h) = lMass P h := by
    intro h
    simp only [lMass, Q, pushWordLaw]
    have h1 := sum_filter_eq_sum_fiber f P.prob (fun w₂ => hasStrictLeft (g h) w₂)
    calc ∑ w₂ ∈ Finset.univ.filter (fun w₂ : Word n m₂ => hasStrictLeft (g h) w₂),
          ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n m₁ => f w₁ = w₂), P.prob w₁
        = ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n m₁ => hasStrictLeft (g h) (f w₁)), P.prob w₁ := by
          convert h1
      _ = ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Word n m₁ => hasStrictLeft h w₁), P.prob w₁ := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext w₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
  calc strictCount P
      = ∑ h : NeWord n m₁, min (rMass Q (g h)) (lMass Q (g h)) :=
        Finset.sum_congr rfl fun h _ => by rw [hr_eq h, hl_eq h]
    _ = ∑ h₂ ∈ Finset.univ.image g, min (rMass Q h₂) (lMass Q h₂) := by
        rw [Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
    _ ≤ strictCount Q :=
        Finset.sum_le_univ_sum_of_nonneg fun h₂ => le_min (rMass_nonneg Q h₂) (lMass_nonneg Q h₂)
    _ ≤ UVal n m₂ := strictCount_le_UVal Q

/-- Sum of prefix masses equals expected word length. -/
theorem sum_prefMass_eq_meanLen {n m : ℕ} (P : WordLaw n m) :
    ∑ h : NeWord n m, prefMass P h = meanLen P := by
  simp only [prefMass, meanLen]
  have h1 : ∀ h : NeWord n m,
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => h.1 <+: w.1), P.prob w =
      ∑ w : Word n m, if h.1 <+: w.1 then P.prob w else 0 := fun h =>
    Finset.sum_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  let φ : Fin w.1.length → NeWord n m := fun i =>
    ⟨w.1.take (i.1 + 1), by
      have hlt : i.1 + 1 ≤ w.1.length := i.2
      rw [List.length_take, Nat.min_eq_left hlt]; omega,
      by
        have hlt : i.1 + 1 ≤ w.1.length := i.2
        rw [List.length_take, Nat.min_eq_left hlt]
        exact le_trans hlt w.2⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hlen := congrArg (fun h : NeWord n m => h.1.length) hij
    simp only [φ, List.length_take, Nat.min_eq_left i.2, Nat.min_eq_left j.2] at hlen
    exact Fin.ext (Nat.succ.inj hlen)
  have hEq : Finset.univ.filter (fun h : NeWord n m => h.1 <+: w.1) = Finset.univ.image φ := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hpref
      have hlen_le : h.1.length ≤ w.1.length := hpref.length_le
      have hpos : 1 ≤ h.1.length := h.2.1
      refine ⟨⟨h.1.length - 1, by omega⟩, ?_⟩
      apply Subtype.ext
      have h1' : h.1.length - 1 + 1 = h.1.length := by omega
      simp only [φ, h1']
      rcases hpref with ⟨t, ht⟩
      rw [← ht, List.take_left]
    · rintro ⟨i, rfl⟩
      exact List.take_prefix (i.1 + 1) w.1
  rw [hEq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]

lemma rMass_le_prefMass {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) :
    rMass P h ≤ prefMass P h := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with ⟨s, hs, _⟩
  exact ⟨s, hs.symm⟩

lemma lMass_le_prefMass {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) :
    lMass P h ≤ prefMass P h := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with ⟨s, hs, _⟩
  exact ⟨s, hs.symm⟩

theorem geomCount_le_meanLen {n m : ℕ} (P : WordLaw n m) : geomCount P ≤ meanLen P := by
  rw [← sum_prefMass_eq_meanLen P]
  refine Finset.sum_le_sum fun h _ => ?_
  have hr := rMass_nonneg P h
  have hl := lMass_nonneg P h
  have hp : 0 ≤ prefMass P h := le_trans hr (rMass_le_prefMass P h)
  rw [← Real.sqrt_sq hp]
  apply Real.sqrt_le_sqrt
  rw [sq]
  exact mul_le_mul (rMass_le_prefMass P h) (lMass_le_prefMass P h) hl hp

theorem strictCount_le_meanLen {n m : ℕ} (P : WordLaw n m) : strictCount P ≤ meanLen P :=
  le_trans (strictCount_le_geomCount P) (geomCount_le_meanLen P)

lemma meanLen_nonneg {n m : ℕ} (P : WordLaw n m) : 0 ≤ meanLen P :=
  Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (Nat.cast_nonneg _)

lemma meanLen_le_m {n m : ℕ} (P : WordLaw n m) : meanLen P ≤ (m : ℝ) := by
  calc meanLen P
      = ∑ w : Word n m, P.prob w * (w.1.length : ℝ) := rfl
    _ ≤ ∑ w : Word n m, P.prob w * (m : ℝ) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w.2) (P.nonneg w)
    _ = (∑ w : Word n m, P.prob w) * (m : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (m : ℝ) := by rw [P.sum_eq_one, one_mul]

theorem UVal_le_m (n m : ℕ) : UVal n m ≤ (m : ℝ) := by
  obtain ⟨P, hP⟩ := exists_wordLaw_maximizer n m
  rw [← hP]
  exact le_trans (strictCount_le_meanLen P) (meanLen_le_m P)

/-- On any word `w`, prefixes with a strict suffix have distinct last symbols. -/
private lemma injOn_lastSym_strict {n m : ℕ} (w : Word n m) :
    Set.InjOn (lastSym (n := n) (m := m))
      ((Finset.univ.filter (fun h : NeWord n m => hasStrictRight h w ∨ hasStrictLeft h w) : Finset (NeWord n m)) : Set (NeWord n m)) := by
  intro h₁ hh₁ h₂ hh₂ hlast
  have h1 : hasStrictRight h₁ w ∨ hasStrictLeft h₁ w := (Finset.mem_filter.mp hh₁).2
  have h2 : hasStrictRight h₂ w ∨ hasStrictLeft h₂ w := (Finset.mem_filter.mp hh₂).2
  have hp1 : h₁.1 <+: w.1 := by
    rcases h1 with ⟨s, hs, _⟩ | ⟨s, hs, _⟩ <;> exact ⟨s, hs.symm⟩
  have hp2 : h₂.1 <+: w.1 := by
    rcases h2 with ⟨s, hs, _⟩ | ⟨s, hs, _⟩ <;> exact ⟨s, hs.symm⟩
  have hcontra : ∀ (a b : NeWord n m), (hasStrictRight a w ∨ hasStrictLeft a w) →
      a.1 <+: w.1 → b.1 <+: w.1 → lastSym a = lastSym b → a.1.length < b.1.length → False := by
    intro a b ha hpa hpb hlab hlt
    have hab : a.1 <+: b.1 := by
      rcases hpa with ⟨sa, hsa⟩
      rcases hpb with ⟨sb, hsb⟩
      have htake : b.1.take a.1.length = a.1 := by
        have := congrArg (List.take a.1.length) (hsa.trans hsb.symm)
        rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at this
        exact this.symm
      exact ⟨b.1.drop a.1.length, by conv_rhs => rw [← List.take_append_drop a.1.length b.1, htake]⟩
    rcases hab with ⟨t, ht⟩
    have ht_ne : t ≠ [] := by
      intro hnil
      subst hnil
      simp only [List.append_nil] at ht
      have := congrArg List.length ht
      omega
    rcases hpb with ⟨sb, hsb⟩
    have hw_eq : w.1 = a.1 ++ (t ++ sb) := by
      rw [← hsb, ← ht, List.append_assoc]
    have hb_ne : b.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one b.2.1)
    have hmem_t : lastSym b ∈ t := by
      have hlast_b : b.1.getLast hb_ne = t.getLast ht_ne := by
        have h1' : (a.1 ++ t).getLast (List.append_ne_nil_of_right_ne_nil a.1 ht_ne) = t.getLast ht_ne :=
          List.getLast_append_of_ne_nil (l := a.1) (l' := t) (List.append_ne_nil_of_right_ne_nil a.1 ht_ne) ht_ne
        simpa [ht] using h1'
      rw [show lastSym b = b.1.getLast hb_ne from rfl, hlast_b]
      exact List.getLast_mem ht_ne
    have hmem : lastSym a ∈ t ++ sb := by
      rw [hlab]
      exact List.mem_append_left sb hmem_t
    rcases ha with ⟨sa, hsa, hgt⟩ | ⟨sa, hsa, hlt'⟩
    · have hsa_eq : sa = t ++ sb := List.append_cancel_left (hsa.symm.trans hw_eq)
      exact lt_irrefl _ (hgt (lastSym a) (hsa_eq ▸ hmem))
    · have hsa_eq : sa = t ++ sb := List.append_cancel_left (hsa.symm.trans hw_eq)
      exact lt_irrefl _ (hlt' (lastSym a) (hsa_eq ▸ hmem))
  rcases lt_trichotomy h₁.1.length h₂.1.length with hlt | heq | hgt
  · exact (hcontra h₁ h₂ h1 hp1 hp2 hlast hlt).elim
  · apply Subtype.ext
    rcases hp1 with ⟨s1, hs1⟩
    rcases hp2 with ⟨s2, hs2⟩
    have := congrArg (List.take h₁.1.length) (hs1.trans hs2.symm)
    rw [List.take_left, heq, List.take_left] at this
    exact this
  · exact (hcontra h₂ h₁ h2 hp2 hp1 hlast.symm hgt).elim

/-- Direct bound `UVal n m ≤ n`. -/
theorem UVal_le_n (n m : ℕ) : UVal n m ≤ (n : ℝ) := by
  obtain ⟨P, hP⟩ := exists_wordLaw_maximizer n m
  rw [← hP]
  have hstep : ∀ h : NeWord n m,
      min (rMass P h) (lMass P h) ≤
        ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictRight h w ∨ hasStrictLeft h w),
          P.prob w := by
    intro h
    refine le_trans (min_le_left _ _) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact Or.inl hw
  calc strictCount P
      ≤ ∑ h : NeWord n m,
          ∑ w : Word n m, if (hasStrictRight h w ∨ hasStrictLeft h w) then P.prob w else 0 := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [← Finset.sum_filter]
        exact hstep h
    _ = ∑ w : Word n m,
          P.prob w * ((Finset.univ.filter (fun h : NeWord n m => hasStrictRight h w ∨ hasStrictLeft h w)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ w : Word n m, P.prob w * (n : ℝ) := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg w)
        norm_cast
        let S := Finset.univ.filter (fun h : NeWord n m => hasStrictRight h w ∨ hasStrictLeft h w)
        calc S.card = (S.image lastSym).card := (Finset.card_image_of_injOn (injOn_lastSym_strict w)).symm
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
    _ = (∑ w : Word n m, P.prob w) * (n : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (n : ℝ) := by rw [P.sum_eq_one, one_mul]

theorem UVal_one_left {m : ℕ} (hm : 1 ≤ m) : UVal 1 m = 1 :=
  le_antisymm (by simpa using UVal_le_n 1 m) (one_le_UVal le_rfl hm)

/-! ## Section 2 (C1): SPR Sandwich (`1 ≤ UVal n m ≤ sprVal n m ≤ 2 * UVal n m - 1`) -/

private lemma sprValAux_mono_succ {n : ℕ} :
    ∀ (m : ℕ) (σ : Fin n → Option Bool), sprValAux m σ ≤ sprValAux (m + 1) σ
  | 0, σ => by simp only [sprValAux]; exact le_max_left _ _
  | m + 1, σ => by
    unfold sprValAux
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    refine Finset.sup_mono_fun fun c _ => ?_
    split_ifs with hc
    · refine Finset.le_inf' _ _ fun τ hτ => ?_
      refine le_trans (Finset.inf'_le _ hτ) ?_
      exact min_le_min (sprValAux_mono_succ m _) (sprValAux_mono_succ m _)
    · exact le_rfl

private lemma sprValAux_mono_m {n : ℕ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (σ : Fin n → Option Bool) :
    sprValAux m₁ σ ≤ sprValAux m₂ σ := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (sprValAux_mono_succ _ σ)

/-- Full legal erasure at requested cell `c`: erases all minuses left of `c` and pluses right of `c`. -/
private def fullErase {n : ℕ} (σ : Fin n → Option Bool) (c : Fin n) : Fin n → Option Bool :=
  fun i => if (i < c ∧ σ i = some false) ∨ (c < i ∧ σ i = some true) then none else σ i

private lemma legalErase_fullErase {n : ℕ} (σ : Fin n → Option Bool) (c : Fin n) (hc : σ c = none) :
    legalErase σ (fullErase σ c) c := by
  refine ⟨hc, fun i => ?_⟩
  dsimp only [fullErase]
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

/-- Optimal labeler step at remaining budget `k` (before decrementing from `k+1`), board `σ`, and request `c`. -/
private noncomputable def sprOptStep {n : ℕ} (k : ℕ) (σ : Fin n → Option Bool) (c : Fin n) :
    Bool × (Fin n → Option Bool) :=
  if hc : σ c = none then
    let E := Finset.univ.filter (fun τ => legalErase σ τ c)
    have hE : E.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, fun _ => Or.inl rfl⟩⟩
    let τ₀ := Classical.choose (Finset.exists_mem_eq_inf' hE
      (fun τ => min (sprValAux k (Function.update τ c (some false)))
                    (sprValAux k (Function.update τ c (some true)))))
    if sprValAux k (Function.update τ₀ c (some false)) ≤
       sprValAux k (Function.update τ₀ c (some true)) then
      (false, Function.update τ₀ c (some false))
    else
      (true, Function.update τ₀ c (some true))
  else
    ((σ c).getD false, σ)

private lemma sprOptStep_val_le {n : ℕ} (k : ℕ) (σ : Fin n → Option Bool) (c : Fin n) :
    sprValAux k (sprOptStep k σ c).2 ≤ sprValAux (k + 1) σ := by
  unfold sprOptStep
  by_cases hc : σ c = none
  · simp only [hc, ↓reduceDIte]
    set E := Finset.univ.filter (fun τ => legalErase σ τ c)
    have hE : E.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, fun _ => Or.inl rfl⟩⟩
    set f : (Fin n → Option Bool) → ℕ := fun τ =>
      min (sprValAux k (Function.update τ c (some false)))
          (sprValAux k (Function.update τ c (some true)))
    have hspec := Classical.choose_spec (Finset.exists_mem_eq_inf' hE f)
    set τ₀ := Classical.choose (Finset.exists_mem_eq_inf' hE f)
    have hle_f : sprValAux k (if sprValAux k (Function.update τ₀ c (some false)) ≤
        sprValAux k (Function.update τ₀ c (some true)) then
        (false, Function.update τ₀ c (some false)) else
        (true, Function.update τ₀ c (some true))).2 = f τ₀ := by
      dsimp only [f]
      split_ifs with hle
      · exact (min_eq_left hle).symm
      · exact (min_eq_right (le_of_not_ge hle)).symm
    rw [hle_f, ← hspec.2]
    calc E.inf' hE f
        = (if hc' : σ c = none then E.inf' hE f else 0) := by simp [hc]
      _ ≤ Finset.univ.sup (fun c' : Fin n =>
            if hc' : σ c' = none then
              (Finset.univ.filter (fun τ => legalErase σ τ c')).inf'
                ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc', fun _ => Or.inl rfl⟩⟩ fun τ =>
                  min (sprValAux k (Function.update τ c' (some false)))
                      (sprValAux k (Function.update τ c' (some true)))
            else 0) :=
          Finset.le_sup (f := fun c' : Fin n =>
            if hc' : σ c' = none then
              (Finset.univ.filter (fun τ => legalErase σ τ c')).inf'
                ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc', fun _ => Or.inl rfl⟩⟩ fun τ =>
                  min (sprValAux k (Function.update τ c' (some false)))
                      (sprValAux k (Function.update τ c' (some true)))
            else 0) (Finset.mem_univ c)
      _ ≤ sprValAux (k + 1) σ := by simp only [sprValAux]; exact le_max_right _ _
  · simp only [hc, ↓reduceDIte]
    exact sprValAux_mono_succ k σ

private lemma sprOptStep_cell {n : ℕ} (k : ℕ) (σ : Fin n → Option Bool) (c : Fin n) :
    (sprOptStep k σ c).2 c = some (sprOptStep k σ c).1 := by
  unfold sprOptStep
  by_cases hc : σ c = none
  · simp only [hc, ↓reduceDIte]
    split_ifs <;> simp
  · simp only [hc, ↓reduceDIte]
    cases hσ : σ c with
    | none => exact absurd hσ hc
    | some b => rfl

private lemma sprOptStep_preserve {n : ℕ} (k : ℕ) (σ : Fin n → Option Bool) (c i : Fin n) (bi : Bool)
    (hσi : σ i = some bi) (hsafe : if bi then i < c else c < i) :
    (sprOptStep k σ c).2 i = some bi := by
  have hne : i ≠ c := by
    cases bi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsafe
    · exact ne_of_gt hsafe
    · exact ne_of_lt hsafe
  unfold sprOptStep
  by_cases hc : σ c = none
  · simp only [hc, ↓reduceDIte]
    set E := Finset.univ.filter (fun τ => legalErase σ τ c)
    have hE : E.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, fun _ => Or.inl rfl⟩⟩
    set f : (Fin n → Option Bool) → ℕ := fun τ =>
      min (sprValAux k (Function.update τ c (some false)))
          (sprValAux k (Function.update τ c (some true)))
    have hmem := (Classical.choose_spec (Finset.exists_mem_eq_inf' hE f)).1
    set τ₀ := Classical.choose (Finset.exists_mem_eq_inf' hE f)
    have hleg : legalErase σ τ₀ c := (Finset.mem_filter.mp hmem).2
    have hτi : τ₀ i = some bi := by
      rcases hleg.2 i with hEq | ⟨_, hcond⟩
      · exact hEq.trans hσi
      · rcases hcond with ⟨hlt, hf⟩ | ⟨hgt, ht⟩
        · rw [hσi] at hf
          have hbi : bi = false := Option.some.inj hf
          subst hbi
          simp only [Bool.false_eq_true, ↓reduceIte] at hsafe
          exact (lt_asymm hlt hsafe).elim
        · rw [hσi] at ht
          have hbi : bi = true := Option.some.inj ht
          subst hbi
          simp only [↓reduceIte] at hsafe
          exact (lt_asymm hgt hsafe).elim
    split_ifs <;> simp [Function.update_of_ne hne, hτi]
  · simp only [hc, ↓reduceDIte]
    exact hσi

/-- Run the optimal SPR labeler along a list of cell requests from board `σ` with budget `m`. -/
private noncomputable def sprRun {n : ℕ} : ℕ → (Fin n → Option Bool) → List (Fin n) → (Fin n → Option Bool)
  | _, σ, [] => σ
  | 0, σ, _ :: _ => σ
  | k + 1, σ, c :: rest => sprRun k (sprOptStep k σ c).2 rest

private lemma sprRun_append {n : ℕ} :
    ∀ (m : ℕ) (σ : Fin n → Option Bool) (u v : List (Fin n)),
      u.length + v.length ≤ m →
      sprRun m σ (u ++ v) = sprRun (m - u.length) (sprRun m σ u) v
  | m, σ, [], v, _ => by simp [sprRun]
  | 0, σ, _ :: _, _, hlen => by simp at hlen
  | k + 1, σ, c :: u, v, hlen => by
    simp only [List.cons_append, sprRun, List.length_cons]
    have hlen' : u.length + v.length ≤ k := by simp only [List.length_cons] at hlen; omega
    have hsub : k + 1 - (u.length + 1) = k - u.length := by omega
    rw [hsub]
    exact sprRun_append k (sprOptStep k σ c).2 u v hlen'

private lemma sprRun_val_le {n : ℕ} :
    ∀ (m : ℕ) (σ : Fin n → Option Bool) (u : List (Fin n)),
      u.length ≤ m → sprValAux (m - u.length) (sprRun m σ u) ≤ sprValAux m σ
  | m, σ, [], _ => by simp [sprRun]
  | 0, σ, _ :: _, hlen => by simp at hlen
  | k + 1, σ, c :: u, hlen => by
    simp only [sprRun, List.length_cons]
    have hlen' : u.length ≤ k := by simp only [List.length_cons] at hlen; omega
    have hsub : k + 1 - (u.length + 1) = k - u.length := by omega
    rw [hsub]
    exact le_trans (sprRun_val_le k (sprOptStep k σ c).2 u hlen') (sprOptStep_val_le k σ c)

private lemma sprRun_preserve {n : ℕ} :
    ∀ (m : ℕ) (σ : Fin n → Option Bool) (s : List (Fin n)) (i : Fin n) (bi : Bool),
      s.length ≤ m → σ i = some bi → (∀ x ∈ s, if bi then i < x else x < i) →
      sprRun m σ s i = some bi
  | _, σ, [], _, _, _, hσi, _ => by simp only [sprRun]; exact hσi
  | 0, _, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | k + 1, σ, c :: s, i, bi, hlen, hσi, hsafe => by
    simp only [sprRun]
    have hlen' : s.length ≤ k := by simp only [List.length_cons] at hlen; omega
    have hc : if bi then i < c else c < i := hsafe c List.mem_cons_self
    have hσ' : (sprOptStep k σ c).2 i = some bi := sprOptStep_preserve k σ c i bi hσi hc
    exact sprRun_preserve k (sprOptStep k σ c).2 s i bi hlen' hσ' fun x hx =>
      hsafe x (List.mem_cons_of_mem c hx)

/-- Deterministic sign table induced by the optimal SPR labeler. -/
private noncomputable def sprOptSign {n m : ℕ} (h : NeWord n m) : Bool :=
  (sprOptStep (m - h.1.length) (sprRun m (fun _ => none) h.1.dropLast) (lastSym h)).1

/-- Middle inequality of C1: `UVal n m ≤ sprVal n m`. -/
theorem UVal_le_sprVal (n m : ℕ) : UVal n m ≤ (sprVal n m : ℝ) := by
  obtain ⟨P, hP⟩ := exists_wordLaw_maximizer n m
  rw [← hP]
  let β : NeWord n m → Bool := sprOptSign
  have hmin : ∀ h : NeWord n m,
      min (rMass P h) (lMass P h) ≤ if β h then rMass P h else lMass P h := by
    intro h; cases β h
    · simp
    · simp
  have hrewrite : ∑ h : NeWord n m, (if β h then rMass P h else lMass P h) =
      ∑ w : Word n m, P.prob w *
        ((Finset.univ.filter (fun h : NeWord n m =>
          if β h then hasStrictRight h w else hasStrictLeft h w)).card : ℝ) := by
    have h1 : ∀ h : NeWord n m,
        (if β h then rMass P h else lMass P h) =
        ∑ w : Word n m, if (if β h then hasStrictRight h w else hasStrictLeft h w) then P.prob w else 0 := by
      intro h
      cases hβ : β h <;> simp [rMass, lMass, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ∀ w : Word n m,
      (Finset.univ.filter (fun h : NeWord n m =>
        if β h then hasStrictRight h w else hasStrictLeft h w)).card ≤ sprVal n m := by
    intro w
    let S := Finset.univ.filter (fun h : NeWord n m =>
      if β h then hasStrictRight h w else hasStrictLeft h w)
    let σF := sprRun m (fun _ => none) w.1
    have hval : (Finset.univ.filter (fun i : Fin n => (σF i).isSome)).card ≤ sprVal n m := by
      calc (Finset.univ.filter (fun i : Fin n => (σF i).isSome)).card
          = sprValAux 0 σF := by simp only [sprValAux]
        _ ≤ sprValAux (m - w.1.length) σF := sprValAux_mono_m (Nat.zero_le _) σF
        _ ≤ sprValAux m (fun _ => none) := sprRun_val_le m (fun _ => none) w.1 w.2
        _ = sprVal n m := rfl
    have hsub : S.image lastSym ⊆ Finset.univ.filter (fun i : Fin n => (σF i).isSome) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨h, hh, rfl⟩
      have hcnt : if β h then hasStrictRight h w else hasStrictLeft h w := (Finset.mem_filter.mp hh).2
      have hne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
      have hdecomp : h.1 = h.1.dropLast ++ [lastSym h] := (List.dropLast_append_getLast hne).symm
      have hdl_len : h.1.dropLast.length + 1 = h.1.length := by
        have := congrArg List.length hdecomp
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hsafe_s : ∃ s : List (Fin n), w.1 = h.1 ++ s ∧ ∀ x ∈ s, if β h then lastSym h < x else x < lastSym h := by
        cases hβ : β h
        · simp only [hβ, Bool.false_eq_true, ↓reduceIte] at hcnt ⊢
          exact hcnt
        · simp only [hβ, ↓reduceIte] at hcnt ⊢
          exact hcnt
      rcases hsafe_s with ⟨s, hws, hs⟩
      have hlen_hs : h.1.length + s.length ≤ m := by
        have := congrArg List.length hws
        rw [List.length_append] at this
        have := w.2
        omega
      have hrun_h : sprRun m (fun _ => none) h.1 =
          (sprOptStep (m - h.1.length) (sprRun m (fun _ => none) h.1.dropLast) (lastSym h)).2 := by
        conv_lhs => rw [hdecomp]
        rw [sprRun_append m (fun _ => none) h.1.dropLast [lastSym h] (by simp; omega)]
        have hsub' : m - h.1.dropLast.length = (m - h.1.length) + 1 := by
          have := h.2.2; omega
        rw [hsub']
        simp only [sprRun]
      have hσh : sprRun m (fun _ => none) h.1 (lastSym h) = some (β h) := by
        rw [hrun_h]
        exact sprOptStep_cell (m - h.1.length) (sprRun m (fun _ => none) h.1.dropLast) (lastSym h)
      have hσF : σF (lastSym h) = some (β h) := by
        dsimp only [σF]
        rw [hws, sprRun_append m (fun _ => none) h.1 s hlen_hs]
        exact sprRun_preserve (m - h.1.length) (sprRun m (fun _ => none) h.1) s (lastSym h) (β h)
          (by omega) hσh hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσF]⟩
    have hinj : Set.InjOn (lastSym (n := n) (m := m)) (S : Set (NeWord n m)) := by
      refine (injOn_lastSym_strict w).mono ?_
      intro h hh
      have hcnt : if β h then hasStrictRight h w else hasStrictLeft h w := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hβ : β h
      · simp only [hβ, Bool.false_eq_true, ↓reduceIte] at hcnt; exact Or.inr hcnt
      · simp only [hβ, ↓reduceIte] at hcnt; exact Or.inl hcnt
    calc S.card = (S.image lastSym).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (fun i : Fin n => (σF i).isSome)).card := Finset.card_le_card hsub
      _ ≤ sprVal n m := hval
  calc strictCount P
      ≤ ∑ h : NeWord n m, (if β h then rMass P h else lMass P h) :=
        Finset.sum_le_sum fun h _ => hmin h
    _ = ∑ w : Word n m, P.prob w *
          ((Finset.univ.filter (fun h : NeWord n m =>
            if β h then hasStrictRight h w else hasStrictLeft h w)).card : ℝ) := hrewrite
    _ ≤ ∑ w : Word n m, P.prob w * (sprVal n m : ℝ) :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcard w)) (P.nonneg w)
    _ = (∑ w : Word n m, P.prob w) * (sprVal n m : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (sprVal n m : ℝ) := by rw [P.sum_eq_one, one_mul]

/-- Invariant for following the optimal SPR pointer against a majority table `maj` with full erasure. -/
private def BoardInv {n m : ℕ} (maj : NeWord n m → Bool) (u : List (Fin n)) (σ : Fin n → Option Bool) : Prop :=
  (∀ (i : Fin n) (b : Bool), σ i = some b →
    ∃ h : NeWord n m, lastSym h = i ∧ maj h = b ∧
      ∃ s : List (Fin n), u = h.1 ++ s ∧ ∀ x ∈ s, if b then i < x else x < i) ∧
  (1 ≤ sprValAux 0 σ → ∃ (hne : u ≠ []), (σ (u.getLast hne)).isSome = true)

private lemma exists_word_from_spr {n m : ℕ} (maj : NeWord n m → Bool) :
    ∀ (k : ℕ) (u : List (Fin n)) (σ : Fin n → Option Bool),
      u.length + k ≤ m → BoardInv maj u σ →
      ∃ (w : Word n m) (σF : Fin n → Option Bool),
        BoardInv maj w.1 σF ∧ sprValAux k σ ≤ sprValAux 0 σF
  | 0, u, σ, hlen, hinv => ⟨⟨u, by omega⟩, σ, hinv, le_rfl⟩
  | k + 1, u, σ, hlen, hinv => by
    by_cases hstop : sprValAux (k + 1) σ ≤ sprValAux 0 σ
    · exact ⟨⟨u, by omega⟩, σ, hinv, hstop⟩
    · have hgt : sprValAux 0 σ < sprValAux (k + 1) σ := lt_of_not_ge hstop
      let supF : ℕ := Finset.univ.sup (fun c : Fin n =>
        if hc : σ c = none then
          (Finset.univ.filter (fun τ => legalErase σ τ c)).inf'
            ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, fun _ => Or.inl rfl⟩⟩ fun τ =>
              min (sprValAux k (Function.update τ c (some false)))
                  (sprValAux k (Function.update τ c (some true)))
        else 0)
      have hstep_eq : sprValAux (k + 1) σ = max (sprValAux 0 σ) supF := by
        simp only [sprValAux, supF]
      have hsup_gt : sprValAux 0 σ < supF := by
        rw [hstep_eq] at hgt
        rcases max_choice (sprValAux 0 σ) supF with hm | hm
        · rw [hm] at hgt; exact (lt_irrefl _ hgt).elim
        · rw [hm] at hgt; exact hgt
      have hval_eq : sprValAux (k + 1) σ = supF := by
        rw [hstep_eq, max_eq_right (le_of_lt hsup_gt)]
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [supF, hemp] at hsup_gt
      obtain ⟨c, _, hc_max⟩ := Finset.exists_mem_eq_sup Finset.univ hne_fin (fun c : Fin n =>
        if hc : σ c = none then
          (Finset.univ.filter (fun τ => legalErase σ τ c)).inf'
            ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, fun _ => Or.inl rfl⟩⟩ fun τ =>
              min (sprValAux k (Function.update τ c (some false)))
                  (sprValAux k (Function.update τ c (some true)))
        else 0)
      have hc_none : σ c = none := by
        by_contra hne
        have hzero : supF = 0 := by simpa [supF, hne] using hc_max
        rw [hzero] at hsup_gt
        exact (Nat.not_lt_zero _ hsup_gt).elim
      let u' : List (Fin n) := u ++ [c]
      have hu'_len : u'.length = u.length + 1 := by simp [u']
      let h_new : NeWord n m := ⟨u', by omega, by omega⟩
      let b : Bool := maj h_new
      let τ : Fin n → Option Bool := fullErase σ c
      let σ' : Fin n → Option Bool := Function.update τ c (some b)
      have hτ_mem : τ ∈ Finset.univ.filter (fun τ' => legalErase σ τ' c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, legalErase_fullErase σ c hc_none⟩
      have hval_le : sprValAux (k + 1) σ ≤ sprValAux k σ' := by
        have hc_eq : supF = (Finset.univ.filter (fun τ' => legalErase σ τ' c)).inf'
            ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_none, fun _ => Or.inl rfl⟩⟩ fun τ' =>
              min (sprValAux k (Function.update τ' c (some false)))
                  (sprValAux k (Function.update τ' c (some true))) := by
          simpa [supF, hc_none] using hc_max
        rw [hval_eq, hc_eq]
        refine le_trans (Finset.inf'_le _ hτ_mem) ?_
        dsimp only [σ']
        cases hb : b
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hinv' : BoardInv maj u' σ' := by
        refine ⟨?_, ?_⟩
        · intro i bi hσ'i
          by_cases hic : i = c
          · rw [hic] at hσ'i ⊢
            simp only [σ', Function.update_self, Option.some.injEq] at hσ'i
            refine ⟨h_new, ?_, ?_, [], by simp [h_new], by simp⟩
            · have : h_new.1.getLast (List.ne_nil_of_length_pos (by omega)) = c := by
                simp [h_new, u']
              exact this
            · exact hσ'i
          · simp only [σ', Function.update_of_ne hic, τ, fullErase] at hσ'i
            by_cases herase : (i < c ∧ σ i = some false) ∨ (c < i ∧ σ i = some true)
            · simp [herase] at hσ'i
            · simp only [herase, ↓reduceIte] at hσ'i
              obtain ⟨h, hlast, hmaj, s, hus, hs⟩ := hinv.1 i bi hσ'i
              have hsafe_c : if bi then i < c else c < i := by
                cases bi
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rcases lt_or_gt_of_ne hic with hlt | hgt
                  · exact (herase (Or.inl ⟨hlt, hσ'i⟩)).elim
                  · exact hgt
                · simp only [↓reduceIte]
                  rcases lt_or_gt_of_ne hic with hlt | hgt
                  · exact hlt
                  · exact (herase (Or.inr ⟨hgt, hσ'i⟩)).elim
              refine ⟨h, hlast, hmaj, s ++ [c], ?_, ?_⟩
              · simp [u', hus, List.append_assoc]
              · intro x hx
                rcases List.mem_append.mp hx with hxs | hxc
                · exact hs x hxs
                · simp only [List.mem_singleton] at hxc
                  subst hxc
                  exact hsafe_c
        · intro _
          have hu'_ne : u' ≠ [] := by simp [u']
          refine ⟨hu'_ne, ?_⟩
          have hlast_u' : u'.getLast hu'_ne = c := by simp [u']
          rw [hlast_u']
          simp [σ']
      obtain ⟨w, σF, hinvF, hleF⟩ := exists_word_from_spr maj k u' σ' (by omega) hinv'
      exact ⟨w, σF, hinvF, le_trans hval_le hleF⟩

/-- Right inequality of C1: `(sprVal n m : ℝ) ≤ 2 * UVal n m - 1` for `1 ≤ n, 1 ≤ m`. -/
theorem sprVal_le_two_UVal_sub_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (sprVal n m : ℝ) ≤ 2 * UVal n m - 1 := by
  have hspr_pos : 1 ≤ sprVal n m := by
    have h1 : (1 : ℝ) ≤ (sprVal n m : ℝ) := le_trans (one_le_UVal hn hm) (UVal_le_sprVal n m)
    exact_mod_cast h1
  let α := NeWord n m → Bool
  let β := Word n m
  let A : α → β → ℝ := fun τ w =>
    ∑ h : NeWord n m, if (if τ h then hasStrictRight h w else hasStrictLeft h w) then (1 : ℝ) else 0
  let v : ℝ := ((sprVal n m : ℝ) + 1) / 2
  have hmaximin : ∀ p : α → ℝ, (∀ τ, 0 ≤ p τ) ∧ ∑ τ, p τ = 1 → ∃ w : β, v ≤ ∑ τ, p τ * A τ w := by
    intro p ⟨hp_nn, hp_sum⟩
    let maj : NeWord n m → Bool := fun h =>
      if (∑ τ ∈ Finset.univ.filter (fun τ : α => τ h = false), p τ) ≤
         (∑ τ ∈ Finset.univ.filter (fun τ : α => τ h = true), p τ) then true else false
    have hmaj_half : ∀ h : NeWord n m,
        (1 : ℝ) / 2 ≤ ∑ τ ∈ Finset.univ.filter (fun τ : α => τ h = maj h), p τ := by
      intro h
      have htot : (∑ τ ∈ Finset.univ.filter (fun τ : α => τ h = false), p τ) +
          (∑ τ ∈ Finset.univ.filter (fun τ : α => τ h = true), p τ) = 1 := by
        rw [← Finset.sum_union]
        · have hun : Finset.univ.filter (fun τ : α => τ h = false) ∪
              Finset.univ.filter (fun τ : α => τ h = true) = Finset.univ := by
            ext τ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases τ h <;> simp
          rw [hun, hp_sum]
        · rw [Finset.disjoint_left]
          intro τ h1 h2
          have hf := (Finset.mem_filter.mp h1).2
          have ht := (Finset.mem_filter.mp h2).2
          rw [hf] at ht; exact Bool.false_ne_true ht
      dsimp only [maj]
      split_ifs with hle <;> linarith
    have hinv0 : BoardInv (n := n) (m := m) maj [] (fun _ => none) := by
      refine ⟨fun i b h => by simp at h, fun h => ?_⟩
      simp [sprValAux] at h
    obtain ⟨w, σF, hinvF, hleF⟩ := exists_word_from_spr maj m [] (fun _ => none) (by simp) hinv0
    have hposF : 1 ≤ sprValAux 0 σF := le_trans hspr_pos hleF
    obtain ⟨hw_ne, hlast_some⟩ := hinvF.2 hposF
    let O : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (σF i).isSome)
    have hO_card : O.card = sprValAux 0 σF := by simp only [O, sprValAux]
    let c_last : Fin n := w.1.getLast hw_ne
    have hc_last_mem : c_last ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_some⟩
    have hw_pos : 1 ≤ w.1.length := Nat.pos_of_ne_zero (List.length_pos_of_ne_nil hw_ne).ne'
    let h_last : NeWord n m := ⟨w.1, hw_pos, w.2⟩
    have hex_i : ∀ i : Fin n, i ∈ O →
        ∃ h : NeWord n m, lastSym h = i ∧
          (i = c_last → h = h_last) ∧
          (i ≠ c_last → ∃ b : Bool, maj h = b ∧ (if b then hasStrictRight h w else hasStrictLeft h w)) := by
      intro i hi
      by_cases hic : i = c_last
      · refine ⟨h_last, ?_, fun _ => rfl, fun hne => absurd hic hne⟩
        rw [hic]; rfl
      · have his : (σF i).isSome = true := (Finset.mem_filter.mp hi).2
        cases hσi : σF i with
        | none => simp [hσi] at his
        | some b =>
          obtain ⟨h, hlast, hmaj, s, hws, hs⟩ := hinvF.1 i b hσi
          refine ⟨h, hlast, fun heq => absurd heq hic, fun _ => ⟨b, hmaj, ?_⟩⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
            exact ⟨s, hws, fun x hx => hlast.symm ▸ hs x hx⟩
          · simp only [↓reduceIte] at hs ⊢
            exact ⟨s, hws, fun x hx => hlast.symm ▸ hs x hx⟩
    let wit : Fin n → NeWord n m := fun i =>
      if hi : i ∈ O then Classical.choose (hex_i i hi) else h_last
    have hwit_last : ∀ i ∈ O, lastSym (wit i) = i := fun i hi => by
      simp only [wit, hi, ↓reduceDIte]
      exact (Classical.choose_spec (hex_i i hi)).1
    have hwit_inj : Set.InjOn wit (O : Set (Fin n)) := by
      intro i hi j hj heq
      rw [← hwit_last i hi, ← hwit_last j hj, heq]
    let scoreH : NeWord n m → ℝ := fun h =>
      ∑ τ : α, p τ * (if (if τ h then hasStrictRight h w else hasStrictLeft h w) then (1 : ℝ) else 0)
    have hscore_h : ∀ h : NeWord n m,
        scoreH h =
        ∑ τ ∈ Finset.univ.filter (fun τ : α => if τ h then hasStrictRight h w else hasStrictLeft h w), p τ := by
      intro h
      dsimp only [scoreH]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
    have hcontrib : ∀ i ∈ O,
        (if i = c_last then (1 : ℝ) else 1 / 2) ≤ scoreH (wit i) := by
      intro i hi
      rw [hscore_h (wit i)]
      have hspec := Classical.choose_spec (hex_i i hi)
      have hwit_eq : wit i = Classical.choose (hex_i i hi) := by
        simp only [wit, hi, ↓reduceDIte]
      rw [hwit_eq]
      split_ifs with hic
      · rw [hspec.2.1 hic]
        have hall : Finset.univ.filter (fun τ : α => if τ h_last then hasStrictRight h_last w else hasStrictLeft h_last w) = Finset.univ := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases τ h_last
          · exact ⟨[], by simp [h_last], by simp⟩
          · exact ⟨[], by simp [h_last], by simp⟩
        rw [hall, hp_sum]
      · obtain ⟨b, hmaj, hsafe⟩ := hspec.2.2 hic
        refine le_trans (hmaj_half (Classical.choose (hex_i i hi))) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun τ _ _ => hp_nn τ)
        intro τ hτ
        have hτb : τ (Classical.choose (hex_i i hi)) = b :=
          (Finset.mem_filter.mp hτ).2.trans hmaj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hτb]
        exact hsafe
    refine ⟨w, ?_⟩
    have hsum_A : ∑ τ : α, p τ * A τ w = ∑ h : NeWord n m, scoreH h := by
      simp only [A, scoreH, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_A]
    have hge_O : ∑ i ∈ O, (if i = c_last then (1 : ℝ) else 1 / 2) ≤ ∑ h : NeWord n m, scoreH h := by
      calc ∑ i ∈ O, (if i = c_last then (1 : ℝ) else 1 / 2)
          ≤ ∑ i ∈ O, scoreH (wit i) := Finset.sum_le_sum hcontrib
        _ = ∑ h ∈ O.image wit, scoreH h := (Finset.sum_image (f := scoreH) (g := wit) hwit_inj).symm
        _ ≤ ∑ h : NeWord n m, scoreH h :=
            Finset.sum_le_univ_sum_of_nonneg fun h =>
              Finset.sum_nonneg fun τ _ => mul_nonneg (hp_nn τ) (by split_ifs <;> norm_num)
    have hO_sum : ∑ i ∈ O, (if i = c_last then (1 : ℝ) else 1 / 2) = ((O.card : ℝ) + 1) / 2 := by
      have hrew : ∀ i ∈ O, (if i = c_last then (1 : ℝ) else 1 / 2) = (1 / 2 : ℝ) + (if i = c_last then 1 / 2 else 0) := by
        intro i _; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hsingle : ∑ i ∈ O, (if i = c_last then (1 / 2 : ℝ) else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single c_last]
        · simp
        · intro b _ hb; simp [hb]
        · intro hnot; exact (hnot hc_last_mem).elim
      rw [hsingle]
      ring
    have hspr_le_O : (sprVal n m : ℝ) ≤ (O.card : ℝ) := by
      rw [hO_card]
      exact_mod_cast hleF
    have hfinal : v ≤ ∑ i ∈ O, (if i = c_last then (1 : ℝ) else 1 / 2) := by
      rw [hO_sum]
      dsimp only [v]
      linarith
    exact le_trans hfinal hge_O
  obtain ⟨q, hq_nn, hq_sum, hq_bound⟩ := finite_maximin A v hmaximin
  let Q : WordLaw n m := ⟨q, hq_nn, hq_sum⟩
  let τ₀ : α := fun h => if rMass Q h ≤ lMass Q h then true else false
  have hQ_val : ∑ w : β, A τ₀ w * q w = strictCount Q := by
    have h1 : ∑ w : β, A τ₀ w * q w =
        ∑ h : NeWord n m, ∑ w : β, (if (if τ₀ h then hasStrictRight h w else hasStrictLeft h w) then (1 : ℝ) else 0) * Q.prob w := by
      simp only [A, Finset.sum_mul]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h2 : ∑ w : β, (if (if τ₀ h then hasStrictRight h w else hasStrictLeft h w) then (1 : ℝ) else 0) * Q.prob w =
        if τ₀ h then rMass Q h else lMass Q h := by
      cases hτ : τ₀ h
      · simp only [Bool.false_eq_true, ↓reduceIte, lMass, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      · simp only [↓reduceIte, rMass, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [h2]
    dsimp only [τ₀]
    by_cases hle : rMass Q h ≤ lMass Q h
    · simp only [hle, ↓reduceIte]
      exact (min_eq_left hle).symm
    · simp only [hle, ↓reduceIte, Bool.false_eq_true]
      exact (min_eq_right (le_of_not_ge hle)).symm
  have hle_U : v ≤ UVal n m := by
    calc v ≤ ∑ w : β, A τ₀ w * q w := hq_bound τ₀
      _ = strictCount Q := hQ_val
      _ ≤ UVal n m := strictCount_le_UVal Q
  dsimp only [v] at hle_U
  linarith

/-- **C1 (`spr_sandwich`, Eq. 1)**: `1 ≤ UVal n m ≤ sprVal n m ≤ 2 * UVal n m - 1`. -/
theorem spr_sandwich {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 ≤ UVal n m ∧ UVal n m ≤ (sprVal n m : ℝ) ∧ (sprVal n m : ℝ) ≤ 2 * UVal n m - 1 :=
  ⟨one_le_UVal hn hm, UVal_le_sprVal n m, sprVal_le_two_UVal_sub_one hn hm⟩

/-! ## Section 3 (C2): Independent Substitution and Supermultiplicativity -/

/-- Lexicographic encoding of `Fin n₁ × Fin n₂` into `Fin (n₁ * n₂)`. -/
def lexPair {n₁ n₂ : ℕ} (a : Fin n₁) (b : Fin n₂) : Fin (n₁ * n₂) :=
  ⟨a.1 * n₂ + b.1, by
    have h1 : a.1 + 1 ≤ n₁ := a.2
    calc a.1 * n₂ + b.1 < a.1 * n₂ + n₂ := Nat.add_lt_add_left b.2 _
      _ = (a.1 + 1) * n₂ := by ring
      _ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ h1⟩

private lemma lexPair_lt_of_lt_left {n₁ n₂ : ℕ} {a₁ a₂ : Fin n₁} (b₁ b₂ : Fin n₂)
    (h : a₁ < a₂) : lexPair a₁ b₁ < lexPair a₂ b₂ := by
  show a₁.1 * n₂ + b₁.1 < a₂.1 * n₂ + b₂.1
  have h1 : a₁.1 + 1 ≤ a₂.1 := h
  calc a₁.1 * n₂ + b₁.1 < a₁.1 * n₂ + n₂ := Nat.add_lt_add_left b₁.2 _
    _ = (a₁.1 + 1) * n₂ := by ring
    _ ≤ a₂.1 * n₂ := Nat.mul_le_mul_right n₂ h1
    _ ≤ a₂.1 * n₂ + b₂.1 := Nat.le_add_right _ _

private lemma lexPair_lt_of_lt_right {n₁ n₂ : ℕ} (a : Fin n₁) {b₁ b₂ : Fin n₂}
    (h : b₁ < b₂) : lexPair a b₁ < lexPair a b₂ := by
  show a.1 * n₂ + b₁.1 < a.1 * n₂ + b₂.1
  exact Nat.add_lt_add_left h _

private lemma list_sum_map_finRange :
    ∀ {k : ℕ} (g : Fin k → ℕ), ((List.finRange k).map g).sum = ∑ i : Fin k, g i
  | 0, _ => by simp
  | k + 1, g => by
    simp [List.finRange_succ, Fin.sum_univ_succ, list_sum_map_finRange]

private lemma list_finRange_split {L i₀ : ℕ} (hi₀ : i₀ < L) :
    List.finRange L =
      (List.finRange i₀).map (fun j => (⟨j.1, by omega⟩ : Fin L)) ++
      [⟨i₀, hi₀⟩] ++
      (List.finRange (L - (i₀ + 1))).map (fun j => (⟨i₀ + 1 + j.1, by omega⟩ : Fin L)) := by
  apply List.ext_getElem
  · simp; omega
  · intro t ht1 ht2
    rw [List.getElem_finRange]
    simp only [List.append_assoc]
    by_cases h1 : t < i₀
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      by_cases h2 : t = i₀
      · subst h2
        rw [List.getElem_append_left (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton, List.getElem_map, List.getElem_finRange]
        ext; simp only [Fin.val_cast]; omega

/-- Sample space of 2-level substitution realizations: an outer word `u` and independent inner words `v`. -/
abbrev SubstSample (n₁ m₁ n₂ m₂ : ℕ) : Type :=
  Σ u : Word n₁ m₁, (Fin u.1.length → Word n₂ m₂)

/-- Printed word over `Fin (n₁ * n₂)` produced by a 2-level substitution realization. -/
def substWord {n₁ m₁ n₂ m₂ : ℕ} (ω : SubstSample n₁ m₁ n₂ m₂) : Word (n₁ * n₂) (m₁ * m₂) :=
  ⟨(List.finRange ω.1.1.length).flatMap
      (fun i => (ω.2 i).1.map (fun b => lexPair (ω.1.1.get i) b)), by
    rw [List.length_flatMap]
    have hsum : ((List.finRange ω.1.1.length).map
        (fun i => ((ω.2 i).1.map (fun b => lexPair (ω.1.1.get i) b)).length)).sum =
        ∑ i : Fin ω.1.1.length, (ω.2 i).1.length := by
      rw [list_sum_map_finRange]
      refine Finset.sum_congr rfl fun i _ => List.length_map _
    rw [hsum]
    calc ∑ i : Fin ω.1.1.length, (ω.2 i).1.length
        ≤ ∑ _i : Fin ω.1.1.length, m₂ := Finset.sum_le_sum fun i _ => (ω.2 i).2
      _ = ω.1.1.length * m₂ := by simp
      _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ ω.1.2⟩

private lemma substWord_length {n₁ m₁ n₂ m₂ : ℕ} (ω : SubstSample n₁ m₁ n₂ m₂) :
    (substWord ω).1.length = ∑ i : Fin ω.1.1.length, (ω.2 i).1.length := by
  simp only [substWord, List.length_flatMap, list_sum_map_finRange]
  refine Finset.sum_congr rfl fun i _ => List.length_map _

/-- Joint probability of a 2-level substitution sample. -/
noncomputable def substSampleProb {n₁ m₁ n₂ m₂ : ℕ} (P : WordLaw n₁ m₁) (Q : WordLaw n₂ m₂)
    (ω : SubstSample n₁ m₁ n₂ m₂) : ℝ :=
  P.prob ω.1 * ∏ i : Fin ω.1.1.length, Q.prob (ω.2 i)

private lemma substSampleProb_nonneg {n₁ m₁ n₂ m₂ : ℕ} (P : WordLaw n₁ m₁) (Q : WordLaw n₂ m₂)
    (ω : SubstSample n₁ m₁ n₂ m₂) : 0 ≤ substSampleProb P Q ω :=
  mul_nonneg (P.nonneg ω.1) (Finset.prod_nonneg fun i _ => Q.nonneg (ω.2 i))

private lemma sum_substSampleProb {n₁ m₁ n₂ m₂ : ℕ} (P : WordLaw n₁ m₁) (Q : WordLaw n₂ m₂) :
    ∑ ω : SubstSample n₁ m₁ n₂ m₂, substSampleProb P Q ω = 1 := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ u : Word n₁ m₁,
      ∑ v : Fin u.1.length → Word n₂ m₂, substSampleProb P Q ⟨u, v⟩ = P.prob u := by
    intro u
    simp only [substSampleProb, ← Finset.mul_sum]
    have hprod : ∑ v : Fin u.1.length → Word n₂ m₂, ∏ i : Fin u.1.length, Q.prob (v i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin u.1.length) (w : Word n₂ m₂) => Q.prob w)]
      simp [Q.sum_eq_one]
    rw [hprod, mul_one]
  simp_rw [hinner]
  exact P.sum_eq_one

/-- 2-level independent substitution of word law `Q` into outer word law `P`. -/
noncomputable def substLaw2 {n₁ m₁ n₂ m₂ : ℕ} (P : WordLaw n₁ m₁) (Q : WordLaw n₂ m₂) :
    WordLaw (n₁ * n₂) (m₁ * m₂) where
  prob w := ∑ ω ∈ Finset.univ.filter (fun ω : SubstSample n₁ m₁ n₂ m₂ => substWord ω = w),
    substSampleProb P Q ω
  nonneg _ := Finset.sum_nonneg fun ω _ => substSampleProb_nonneg P Q ω
  sum_eq_one := by
    have h := sum_filter_eq_sum_fiber substWord (substSampleProb P Q) (fun _ => True)
    simp only [Finset.filter_true] at h
    convert h.trans (sum_substSampleProb P Q) using 2

/-- Multiplicativity of expected length under 2-level substitution. -/
theorem meanLen_substLaw2 {n₁ m₁ n₂ m₂ : ℕ} (P : WordLaw n₁ m₁) (Q : WordLaw n₂ m₂) :
    meanLen (substLaw2 P Q) = meanLen P * meanLen Q := by
  have h1 : meanLen (substLaw2 P Q) =
      ∑ ω : SubstSample n₁ m₁ n₂ m₂, substSampleProb P Q ω * ((substWord ω).1.length : ℝ) := by
    simp only [meanLen, substLaw2]
    have hmul : ∀ w : Word (n₁ * n₂) (m₁ * m₂),
        (∑ ω ∈ Finset.univ.filter (fun ω => substWord ω = w), substSampleProb P Q ω) * (w.1.length : ℝ) =
        ∑ ω ∈ Finset.univ.filter (fun ω => substWord ω = w),
          substSampleProb P Q ω * ((substWord ω).1.length : ℝ) := by
      intro w
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]
    simp_rw [hmul]
    have hf := sum_filter_eq_sum_fiber substWord
      (fun ω => substSampleProb P Q ω * ((substWord ω).1.length : ℝ)) (fun _ => True)
    simp only [Finset.filter_true] at hf
    convert hf using 2
  rw [h1, Fintype.sum_sigma]
  have hinner : ∀ u : Word n₁ m₁,
      ∑ v : Fin u.1.length → Word n₂ m₂,
        substSampleProb P Q ⟨u, v⟩ * ((substWord ⟨u, v⟩).1.length : ℝ) =
      P.prob u * (u.1.length : ℝ) * meanLen Q := by
    intro u
    have hlen : ∀ v : Fin u.1.length → Word n₂ m₂,
        ((substWord ⟨u, v⟩).1.length : ℝ) = ∑ j : Fin u.1.length, ((v j).1.length : ℝ) := by
      intro v
      rw [substWord_length]
      push_cast
      rfl
    simp_rw [hlen, substSampleProb, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hswap : ∑ v : Fin u.1.length → Word n₂ m₂,
        (∏ i : Fin u.1.length, Q.prob (v i)) * ∑ j : Fin u.1.length, ((v j).1.length : ℝ) =
        ∑ j : Fin u.1.length, ∑ v : Fin u.1.length → Word n₂ m₂,
          (∏ i : Fin u.1.length, Q.prob (v i)) * ((v j).1.length : ℝ) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hcoord : ∀ j : Fin u.1.length,
        ∑ v : Fin u.1.length → Word n₂ m₂,
          (∏ i : Fin u.1.length, Q.prob (v i)) * ((v j).1.length : ℝ) = meanLen Q := by
      intro j
      let g : Fin u.1.length → Word n₂ m₂ → ℝ := fun i w =>
        if i = j then Q.prob w * (w.1.length : ℝ) else Q.prob w
      have hterm : ∀ v : Fin u.1.length → Word n₂ m₂,
          (∏ i : Fin u.1.length, Q.prob (v i)) * ((v j).1.length : ℝ) =
          ∏ i : Fin u.1.length, g i (v i) := by
        intro v
        rw [← Finset.mul_prod_erase Finset.univ (fun i => Q.prob (v i)) (Finset.mem_univ j)]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (v i)) (Finset.mem_univ j)]
        have hrest : ∏ i ∈ Finset.univ.erase j, g i (v i) =
            ∏ i ∈ Finset.univ.erase j, Q.prob (v i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp [g, (Finset.mem_erase.mp hi).1]
        rw [hrest]
        simp only [g, ↓reduceIte]
        ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum g]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ w : Word n₂ m₂, g i w) (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j, ∑ w : Word n₂ m₂, g i w = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [g, hne, ↓reduceIte]
        exact Q.sum_eq_one
      rw [hrest, mul_one]
      simp only [g, ↓reduceIte]
      rfl
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.sum_mul]
  rfl

/-- Mass domination: a word law `P` dominates an indexed family `(r, l)` via a stochastic splitting
kernel `K : ι → NeWord n m → ℝ`. Composes cleanly across arbitrary substitution depth. -/
def MassDom {n m : ℕ} {ι : Type*} [Fintype ι] (P : WordLaw n m) (r l : ι → ℝ) : Prop :=
  ∃ K : ι → NeWord n m → ℝ,
    (∀ x H, 0 ≤ K x H) ∧
    (∀ x, ∑ H : NeWord n m, K x H = 1) ∧
    (∀ H, ∑ x : ι, K x H * r x ≤ rMass P H) ∧
    (∀ H, ∑ x : ι, K x H * l x ≤ lMass P H)

private lemma sum_min_le_min_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ x ∈ s, min (a x) (b x) ≤ min (∑ x ∈ s, a x) (∑ x ∈ s, b x) :=
  le_min (Finset.sum_le_sum fun _ _ => min_le_left _ _)
         (Finset.sum_le_sum fun _ _ => min_le_right _ _)

lemma MassDom.self {n m : ℕ} (P : WordLaw n m) : MassDom P (rMass P) (lMass P) := by
  refine ⟨fun h H => if h = H then 1 else 0, fun _ _ => by dsimp only; split_ifs <;> norm_num,
    fun h => by simp, fun H => ?_, fun H => ?_⟩
  · simp
  · simp

lemma MassDom.strictCount_ge {n m : ℕ} {ι : Type*} [Fintype ι] {P : WordLaw n m} {r l : ι → ℝ}
    (hdom : MassDom P r l) : ∑ x : ι, min (r x) (l x) ≤ strictCount P := by
  rcases hdom with ⟨K, hKnn, hKsum, hKr, hKl⟩
  calc ∑ x : ι, min (r x) (l x)
      = ∑ x : ι, (∑ H : NeWord n m, K x H) * min (r x) (l x) := by
        refine Finset.sum_congr rfl fun x _ => by rw [hKsum x, one_mul]
    _ = ∑ x : ι, ∑ H : NeWord n m, min (K x H * r x) (K x H * l x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun H _ => mul_min_of_nonneg _ _ (hKnn x H)
    _ = ∑ H : NeWord n m, ∑ x : ι, min (K x H * r x) (K x H * l x) := Finset.sum_comm
    _ ≤ ∑ H : NeWord n m, min (∑ x : ι, K x H * r x) (∑ x : ι, K x H * l x) :=
        Finset.sum_le_sum fun H _ => sum_min_le_min_sum _ _ _
    _ ≤ ∑ H : NeWord n m, min (rMass P H) (lMass P H) :=
        Finset.sum_le_sum fun H _ => min_le_min (hKr H) (hKl H)

lemma MassDom.reindex {n m : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {P : WordLaw n m} {r l : ι → ℝ} (e : ι' ≃ ι) (hdom : MassDom P r l) :
    MassDom P (fun x => r (e x)) (fun x => l (e x)) := by
  rcases hdom with ⟨K, hKnn, hKsum, hKr, hKl⟩
  refine ⟨fun x H => K (e x) H, fun x H => hKnn (e x) H, fun x => hKsum (e x), fun H => ?_, fun H => ?_⟩
  · simpa only [Equiv.sum_comp e (fun y => K y H * r y)] using hKr H
  · simpa only [Equiv.sum_comp e (fun y => K y H * l y)] using hKl H

/-- Generated printed prefix for outer prefix `h`, inner prefix `k`, and earlier inner words `vp`. -/
private def genPref {n₁ m₁ n₂ m₂ : ℕ} (h : NeWord n₁ m₁) (k : NeWord n₂ m₂)
    (vp : Fin (h.1.length - 1) → Word n₂ m₂) : NeWord (n₁ * n₂) (m₁ * m₂) :=
  ⟨(List.finRange (h.1.length - 1)).flatMap
      (fun j => (vp j).1.map (fun b => lexPair (h.1.get ⟨j.1, by have := h.2.1; omega⟩) b)) ++
    k.1.map (fun b => lexPair (lastSym h) b),
    by
      rw [List.length_append, List.length_map]
      have := k.2.1; omega,
    by
      rw [List.length_append, List.length_flatMap, List.length_map, list_sum_map_finRange]
      have hsum : ∑ j : Fin (h.1.length - 1),
          ((vp j).1.map (fun b => lexPair (h.1.get ⟨j.1, by have := h.2.1; omega⟩) b)).length ≤
          (h.1.length - 1) * m₂ := by
        calc ∑ j : Fin (h.1.length - 1),
              ((vp j).1.map (fun b => lexPair (h.1.get ⟨j.1, by have := h.2.1; omega⟩) b)).length
            = ∑ j : Fin (h.1.length - 1), (vp j).1.length :=
              Finset.sum_congr rfl fun j _ => List.length_map _
          _ ≤ ∑ _j : Fin (h.1.length - 1), m₂ := Finset.sum_le_sum fun j _ => (vp j).2
          _ = (h.1.length - 1) * m₂ := by simp
      have hlen1 : (h.1.length - 1) + 1 = h.1.length := by have := h.2.1; omega
      calc ((∑ j : Fin (h.1.length - 1),
              ((vp j).1.map (fun b => lexPair (h.1.get ⟨j.1, by have := h.2.1; omega⟩) b)).length) + k.1.length)
          ≤ (h.1.length - 1) * m₂ + m₂ := Nat.add_le_add hsum k.2.2
        _ = ((h.1.length - 1) + 1) * m₂ := by ring
        _ = h.1.length * m₂ := by rw [hlen1]
        _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ h.2.2⟩

private lemma genPref_length {n₁ m₁ n₂ m₂ : ℕ} (h : NeWord n₁ m₁) (k : NeWord n₂ m₂)
    (vp : Fin (h.1.length - 1) → Word n₂ m₂) :
    (genPref h k vp).1.length = (∑ j : Fin (h.1.length - 1), (vp j).1.length) + k.1.length := by
  simp only [genPref, List.length_append, List.length_flatMap, List.length_map, list_sum_map_finRange]

private lemma genPref_lastSym {n₁ m₁ n₂ m₂ : ℕ} (h : NeWord n₁ m₁) (k : NeWord n₂ m₂)
    (vp : Fin (h.1.length - 1) → Word n₂ m₂) :
    lastSym (genPref h k vp) = lexPair (lastSym h) (lastSym k) := by
  have hk_ne : k.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one k.2.1)
  have hmap_ne : k.1.map (fun b => lexPair (lastSym h) b) ≠ [] := by simp [hk_ne]
  unfold lastSym
  simp only [genPref]
  rw [List.getLast_append_of_ne_nil _ hmap_ne]
  rw [List.getLast_map]
  rfl

/-- Predicate that a 2-level realization `ω` matches prefix triple `(h, k, vp)` on its prefix. -/
private def substPrefMatch {n₁ m₁ n₂ m₂ : ℕ} (h : NeWord n₁ m₁) (k : NeWord n₂ m₂)
    (vp : Fin (h.1.length - 1) → Word n₂ m₂) (ω : SubstSample n₁ m₁ n₂ m₂) : Prop :=
  h.1 <+: ω.1.1 ∧
  ∃ hlen : h.1.length ≤ ω.1.1.length,
    (∀ j : Fin (h.1.length - 1), ω.2 ⟨j.1, by omega⟩ = vp j) ∧
    k.1 <+: (ω.2 ⟨h.1.length - 1, by have := h.2.1; omega⟩).1

/-- Core uniqueness lemma: for a fixed realization `ω` and printed prefix `H`, at most one
`(h, k, vp)` can match `ω` and generate `H`. -/
private lemma substPrefMatch_unique {n₁ m₁ n₂ m₂ : ℕ} {ω : SubstSample n₁ m₁ n₂ m₂}
    {H : NeWord (n₁ * n₂) (m₁ * m₂)}
    {h₁ h₂ : NeWord n₁ m₁} {k₁ k₂ : NeWord n₂ m₂}
    {vp₁ : Fin (h₁.1.length - 1) → Word n₂ m₂}
    {vp₂ : Fin (h₂.1.length - 1) → Word n₂ m₂}
    (hm1 : substPrefMatch h₁ k₁ vp₁ ω) (hH1 : genPref h₁ k₁ vp₁ = H)
    (hm2 : substPrefMatch h₂ k₂ vp₂ ω) (hH2 : genPref h₂ k₂ vp₂ = H) :
    h₁ = h₂ ∧ k₁ = k₂ ∧ HEq vp₁ vp₂ := by
  rcases hm1 with ⟨hp1, hlen1, hvp1, hk1⟩
  rcases hm2 with ⟨hp2, hlen2, hvp2, hk2⟩
  let i₁ : ℕ := h₁.1.length - 1
  let i₂ : ℕ := h₂.1.length - 1
  have hi₁_lt : i₁ < ω.1.1.length := by have := h₁.2.1; omega
  have hi₂_lt : i₂ < ω.1.1.length := by have := h₂.2.1; omega
  have hlenH1 : H.1.length = (∑ j : Fin i₁, (ω.2 ⟨j.1, by omega⟩).1.length) + k₁.1.length := by
    rw [← hH1, genPref_length]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvp1 j]
  have hlenH2 : H.1.length = (∑ j : Fin i₂, (ω.2 ⟨j.1, by omega⟩).1.length) + k₂.1.length := by
    rw [← hH2, genPref_length]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvp2 j]
  -- Rewrite sums as sums over `Finset.range` for easy order comparison
  let blkLen : ℕ → ℕ := fun t => if ht : t < ω.1.1.length then (ω.2 ⟨t, ht⟩).1.length else 0
  have hsum_range : ∀ r (hr : r ≤ ω.1.1.length),
      ∑ j : Fin r, (ω.2 ⟨j.1, by omega⟩).1.length = ∑ t ∈ Finset.range r, blkLen t := by
    intro r hr
    rw [← Fin.sum_univ_eq_sum_range blkLen r]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [blkLen, (by omega : j.1 < ω.1.1.length)]
  have hbound1_lo : ∑ t ∈ Finset.range i₁, blkLen t < H.1.length := by
    rw [hlenH1, hsum_range i₁ (by omega)]
    have := k₁.2.1; omega
  have hbound1_hi : H.1.length ≤ ∑ t ∈ Finset.range (i₁ + 1), blkLen t := by
    rw [Finset.sum_range_succ, hlenH1, hsum_range i₁ (by omega)]
    have hle : k₁.1.length ≤ blkLen i₁ := by
      simp only [blkLen, hi₁_lt, ↓reduceDIte]
      exact hk1.length_le
    omega
  have hbound2_lo : ∑ t ∈ Finset.range i₂, blkLen t < H.1.length := by
    rw [hlenH2, hsum_range i₂ (by omega)]
    have := k₂.2.1; omega
  have hbound2_hi : H.1.length ≤ ∑ t ∈ Finset.range (i₂ + 1), blkLen t := by
    rw [Finset.sum_range_succ, hlenH2, hsum_range i₂ (by omega)]
    have hle : k₂.1.length ≤ blkLen i₂ := by
      simp only [blkLen, hi₂_lt, ↓reduceDIte]
      exact hk2.length_le
    omega
  have hi_eq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · have hmono : ∑ t ∈ Finset.range (i₁ + 1), blkLen t ≤ ∑ t ∈ Finset.range i₂, blkLen t :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
    · exact heq
    · have hmono : ∑ t ∈ Finset.range (i₂ + 1), blkLen t ≤ ∑ t ∈ Finset.range i₁, blkLen t :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
  have hh_len : h₁.1.length = h₂.1.length := by have := h₁.2.1; have := h₂.2.1; omega
  have hh_eq : h₁ = h₂ := by
    apply Subtype.ext
    rcases hp1 with ⟨s1, hs1⟩
    rcases hp2 with ⟨s2, hs2⟩
    have := congrArg (List.take h₁.1.length) (hs1.trans hs2.symm)
    rw [List.take_left, hh_len, List.take_left] at this
    exact this
  subst hh_eq
  have hvp_eq : vp₁ = vp₂ := by
    funext j
    rw [← hvp1 j, ← hvp2 j]
  have hk_len : k₁.1.length = k₂.1.length := by
    dsimp only [i₁, i₂] at hlenH1 hlenH2
    rw [hlenH1] at hlenH2
    omega
  have hk_eq : k₁ = k₂ := by
    apply Subtype.ext
    rcases hk1 with ⟨t1, ht1⟩
    rcases hk2 with ⟨t2, ht2⟩
    have := congrArg (List.take k₁.1.length) (ht1.trans ht2.symm)
    rw [List.take_left, hk_len, List.take_left] at this
    exact this
  exact ⟨rfl, hk_eq, hvp_eq ▸ HEq.rfl⟩

/-- Core 2-level mass domination lemma for `substLaw2 P Q`. -/
theorem MassDom.subst2 {n₁ m₁ n₂ m₂ : ℕ} (P : WordLaw n₁ m₁) (Q : WordLaw n₂ m₂) :
    MassDom (substLaw2 P Q)
      (fun p : NeWord n₁ m₁ × NeWord n₂ m₂ => rMass P p.1 * rMass Q p.2)
      (fun p : NeWord n₁ m₁ × NeWord n₂ m₂ => lMass P p.1 * lMass Q p.2) := by
  let K : (NeWord n₁ m₁ × NeWord n₂ m₂) → NeWord (n₁ * n₂) (m₁ * m₂) → ℝ := fun p H =>
    ∑ vp ∈ Finset.univ.filter (fun vp : Fin (p.1.1.length - 1) → Word n₂ m₂ => genPref p.1 p.2 vp = H),
      ∏ j : Fin (p.1.1.length - 1), Q.prob (vp j)
  have hKnn : ∀ p H, 0 ≤ K p H := fun p H =>
    Finset.sum_nonneg fun vp _ => Finset.prod_nonneg fun j _ => Q.nonneg (vp j)
  have hKsum : ∀ p : NeWord n₁ m₁ × NeWord n₂ m₂, ∑ H : NeWord (n₁ * n₂) (m₁ * m₂), K p H = 1 := by
    intro p
    have h := sum_filter_eq_sum_fiber (genPref p.1 p.2)
      (fun vp => ∏ j : Fin (p.1.1.length - 1), Q.prob (vp j)) (fun _ => True)
    simp only [Finset.filter_true] at h
    have hprod : ∑ vp : Fin (p.1.1.length - 1) → Word n₂ m₂,
        ∏ j : Fin (p.1.1.length - 1), Q.prob (vp j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin (p.1.1.length - 1)) (w : Word n₂ m₂) => Q.prob w)]
      simp [Q.sum_eq_one]
    convert h.trans hprod using 2
  -- Generic inner-factorization identity for any condition `C_out` on `u` and `C_in` on `v i₀`
  have hfactor : ∀ (h : NeWord n₁ m₁) (k : NeWord n₂ m₂)
      (vp : Fin (h.1.length - 1) → Word n₂ m₂)
      (C_out : Word n₁ m₁ → Prop) (C_in : Word n₂ m₂ → Prop),
      (∀ u, C_out u → h.1.length ≤ u.1.length) →
      (∏ j : Fin (h.1.length - 1), Q.prob (vp j)) *
        (∑ u ∈ Finset.univ.filter C_out, P.prob u) *
        (∑ w ∈ Finset.univ.filter C_in, Q.prob w) =
      ∑ ω ∈ Finset.univ.filter (fun ω : SubstSample n₁ m₁ n₂ m₂ =>
        C_out ω.1 ∧ ∃ hlen : h.1.length ≤ ω.1.1.length,
          (∀ j : Fin (h.1.length - 1), ω.2 ⟨j.1, by omega⟩ = vp j) ∧
          C_in (ω.2 ⟨h.1.length - 1, by have := h.2.1; omega⟩)),
        substSampleProb P Q ω := by
    intro h k vp C_out C_in hlen_out
    let i₀ : ℕ := h.1.length - 1
    have hi₀_succ : i₀ + 1 = h.1.length := by have := h.2.1; omega
    -- Compute RHS by splitting `Σ u, v`
    conv_rhs => rw [Finset.sum_filter, Fintype.sum_sigma]
    have hper_u : ∀ u : Word n₁ m₁,
        ∑ v : Fin u.1.length → Word n₂ m₂,
          (if C_out u ∧ ∃ hlen : h.1.length ≤ u.1.length,
              (∀ j : Fin i₀, v ⟨j.1, by omega⟩ = vp j) ∧
              C_in (v ⟨i₀, by omega⟩)
           then substSampleProb P Q ⟨u, v⟩ else 0) =
        if C_out u then
          P.prob u * (∏ j : Fin i₀, Q.prob (vp j)) * (∑ w ∈ Finset.univ.filter C_in, Q.prob w)
        else 0 := by
      intro u
      by_cases hu : C_out u
      · simp only [hu, true_and, ↓reduceIte]
        have hlen : h.1.length ≤ u.1.length := hlen_out u hu
        have hi₀_lt : i₀ < u.1.length := by omega
        let f : Fin u.1.length → Word n₂ m₂ → ℝ := fun i w =>
          if hi : i.1 < i₀ then (if w = vp ⟨i.1, hi⟩ then Q.prob w else 0)
          else if i.1 = i₀ then (if C_in w then Q.prob w else 0)
          else Q.prob w
        have hterm : ∀ v : Fin u.1.length → Word n₂ m₂,
            (if ∃ _hlen : h.1.length ≤ u.1.length,
                (∀ j : Fin i₀, v ⟨j.1, by omega⟩ = vp j) ∧ C_in (v ⟨i₀, hi₀_lt⟩)
             then substSampleProb P Q ⟨u, v⟩ else 0) =
            P.prob u * ∏ i : Fin u.1.length, f i (v i) := by
          intro v
          by_cases hcond : (∀ j : Fin i₀, v ⟨j.1, by omega⟩ = vp j) ∧ C_in (v ⟨i₀, hi₀_lt⟩)
          · have hex : ∃ _hlen : h.1.length ≤ u.1.length,
                (∀ j : Fin i₀, v ⟨j.1, by omega⟩ = vp j) ∧ C_in (v ⟨i₀, hi₀_lt⟩) := ⟨hlen, hcond⟩
            simp only [hex, ↓reduceIte]
            dsimp only [substSampleProb]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [f]
            by_cases h1 : i.1 < i₀
            · simp only [h1, ↓reduceDIte, hcond.1 ⟨i.1, h1⟩, ↓reduceIte]
            · simp only [h1, ↓reduceDIte]
              by_cases h2 : i.1 = i₀
              · have hi_eq : i = ⟨i₀, hi₀_lt⟩ := Fin.ext h2
                simp only [↓reduceIte, hi_eq, hcond.2]
              · simp only [h2, ↓reduceIte]
          · have hnex : ¬ ∃ _hlen : h.1.length ≤ u.1.length,
                (∀ j : Fin i₀, v ⟨j.1, by omega⟩ = vp j) ∧ C_in (v ⟨i₀, hi₀_lt⟩) := by
              rintro ⟨_, h1, h2⟩; exact hcond ⟨h1, h2⟩
            simp only [hnex, ↓reduceIte]
            symm
            rw [mul_eq_zero]
            right
            refine Finset.prod_eq_zero_iff.mpr ?_
            by_cases hall : ∀ j : Fin i₀, v ⟨j.1, by omega⟩ = vp j
            · have hnc : ¬ C_in (v ⟨i₀, hi₀_lt⟩) := fun hc => hcond ⟨hall, hc⟩
              refine ⟨⟨i₀, hi₀_lt⟩, Finset.mem_univ _, ?_⟩
              simp [f, hnc]
            · push Not at hall
              obtain ⟨j, hj⟩ := hall
              refine ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
              simp [f, j.2, hj]
        simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum f]
        rw [mul_assoc]
        congr 1
        -- Evaluate `∏ i : Fin u.1.length, ∑ w, f i w`
        let S1 : Finset (Fin u.1.length) := Finset.univ.filter (fun i => i.1 < i₀)
        let S2 : Finset (Fin u.1.length) := {⟨i₀, hi₀_lt⟩}
        let S3 : Finset (Fin u.1.length) := Finset.univ.filter (fun i => i₀ < i.1)
        have hpart : (Finset.univ : Finset (Fin u.1.length)) = S1 ∪ (S2 ∪ S3) := by
          ext i
          simp only [S1, S2, S3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton, true_and, true_iff]
          rcases lt_trichotomy i.1 i₀ with hlt | heq | hgt
          · exact Or.inl hlt
          · exact Or.inr (Or.inl (Fin.ext heq))
          · exact Or.inr (Or.inr hgt)
        have hd1 : Disjoint S1 (S2 ∪ S3) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi23
          have h1 : i.1 < i₀ := (Finset.mem_filter.mp hi1).2
          rcases Finset.mem_union.mp hi23 with hi2 | hi3
          · have h2 : i = ⟨i₀, hi₀_lt⟩ := Finset.mem_singleton.mp hi2
            rw [h2] at h1; exact lt_irrefl _ h1
          · have h3 : i₀ < i.1 := (Finset.mem_filter.mp hi3).2
            exact lt_asymm h1 h3
        have hd2 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]
          intro i hi2 hi3
          have h2 : i = ⟨i₀, hi₀_lt⟩ := Finset.mem_singleton.mp hi2
          have h3 : i₀ < i.1 := (Finset.mem_filter.mp hi3).2
          rw [h2] at h3; exact lt_irrefl _ h3
        rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2]
        have hP3 : ∏ i ∈ S3, ∑ w : Word n₂ m₂, f i w = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hgt : i₀ < i.1 := (Finset.mem_filter.mp hi).2
          have h1 : ¬ i.1 < i₀ := by omega
          have h2 : i.1 ≠ i₀ := by omega
          simp only [f, h1, h2, ↓reduceDIte, ↓reduceIte]
          exact Q.sum_eq_one
        have hP2 : ∏ i ∈ S2, ∑ w : Word n₂ m₂, f i w = ∑ w ∈ Finset.univ.filter C_in, Q.prob w := by
          simp only [S2, Finset.prod_singleton, f, lt_irrefl, ↓reduceDIte, ↓reduceIte, Finset.sum_filter]
        have hP1 : ∏ i ∈ S1, ∑ w : Word n₂ m₂, f i w = ∏ j : Fin i₀, Q.prob (vp j) := by
          let emb : Fin i₀ ↪ Fin u.1.length :=
            ⟨fun j => ⟨j.1, by omega⟩, fun a b hab => Fin.ext (congrArg (fun x : Fin u.1.length => x.1) hab)⟩
          have hS1_eq : S1 = Finset.univ.map emb := by
            ext i
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
            constructor
            · intro hlt; exact ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩
            · rintro ⟨j, hj⟩
              have hjv : j.1 = i.1 := congrArg (fun x : Fin u.1.length => x.1) hj
              rw [← hjv]; exact j.2
          rw [hS1_eq, Finset.prod_map]
          refine Finset.prod_congr rfl fun j _ => ?_
          change ∑ w : Word n₂ m₂, f ⟨j.1, by omega⟩ w = Q.prob (vp j)
          simp only [f, j.2, ↓reduceDIte]
          rw [Finset.sum_eq_single (vp j)]
          · simp
          · intro w _ hw; simp [hw]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hP1, hP2, hP3, mul_one]
      · simp [hu]
    have hrhs_eq : ∑ x : Word n₁ m₁, ∑ y : Fin x.1.length → Word n₂ m₂,
        (if C_out (⟨x, y⟩ : SubstSample n₁ m₁ n₂ m₂).1 ∧
            ∃ hlen : h.1.length ≤ (⟨x, y⟩ : SubstSample n₁ m₁ n₂ m₂).1.1.length,
              (∀ j : Fin (h.1.length - 1), (⟨x, y⟩ : SubstSample n₁ m₁ n₂ m₂).2 ⟨j.1, by omega⟩ = vp j) ∧
              C_in ((⟨x, y⟩ : SubstSample n₁ m₁ n₂ m₂).2 ⟨h.1.length - 1, by have := h.2.1; omega⟩)
         then substSampleProb P Q ⟨x, y⟩ else 0) =
        ∑ u ∈ Finset.univ.filter C_out,
          (P.prob u * ∏ j : Fin i₀, Q.prob (vp j)) * ∑ w ∈ Finset.univ.filter C_in, Q.prob w := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => hper_u u
    rw [hrhs_eq, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  -- Now prove both `hKr` and `hKl` using a unified helper over `side : Bool` (`true` = right, `false` = left)
  have hside : ∀ (isRight : Bool) (H : NeWord (n₁ * n₂) (m₁ * m₂)),
      ∑ p : NeWord n₁ m₁ × NeWord n₂ m₂,
        K p H * ((if isRight then rMass P p.1 else lMass P p.1) *
                 (if isRight then rMass Q p.2 else lMass Q p.2)) ≤
      if isRight then rMass (substLaw2 P Q) H else lMass (substLaw2 P Q) H := by
    intro isRight H
    let cond₁ : NeWord n₁ m₁ → Word n₁ m₁ → Prop := fun h u =>
      if isRight then hasStrictRight h u else hasStrictLeft h u
    let cond₂ : NeWord n₂ m₂ → Word n₂ m₂ → Prop := fun k w =>
      if isRight then hasStrictRight k w else hasStrictLeft k w
    let condH : Word (n₁ * n₂) (m₁ * m₂) → Prop := fun w =>
      if isRight then hasStrictRight H w else hasStrictLeft H w
    have hRHS : (if isRight then rMass (substLaw2 P Q) H else lMass (substLaw2 P Q) H) =
        ∑ ω ∈ Finset.univ.filter (fun ω : SubstSample n₁ m₁ n₂ m₂ => condH (substWord ω)),
          substSampleProb P Q ω := by
      cases isRight
      · simp only [Bool.false_eq_true, ↓reduceIte, lMass, substLaw2, condH]
        convert sum_filter_eq_sum_fiber substWord (substSampleProb P Q) (fun w => hasStrictLeft H w)
      · simp only [↓reduceIte, rMass, substLaw2, condH]
        convert sum_filter_eq_sum_fiber substWord (substSampleProb P Q) (fun w => hasStrictRight H w)
    rw [hRHS]
    -- Expand LHS into a sum over the sigma type `Idx := Σ p : NeWord × NeWord, (Fin (p.1.1.length - 1) → Word n₂ m₂)`
    let Idx := Σ p : NeWord n₁ m₁ × NeWord n₂ m₂, (Fin (p.1.1.length - 1) → Word n₂ m₂)
    let good : Idx → SubstSample n₁ m₁ n₂ m₂ → Prop := fun idx ω =>
      genPref idx.1.1 idx.1.2 idx.2 = H ∧
      cond₁ idx.1.1 ω.1 ∧
      ∃ hlen : idx.1.1.1.length ≤ ω.1.1.length,
        (∀ j : Fin (idx.1.1.1.length - 1), ω.2 ⟨j.1, by omega⟩ = idx.2 j) ∧
        cond₂ idx.1.2 (ω.2 ⟨idx.1.1.1.length - 1, by have := idx.1.1.2.1; omega⟩)
    have hLHS : ∑ p : NeWord n₁ m₁ × NeWord n₂ m₂,
        K p H * ((if isRight then rMass P p.1 else lMass P p.1) *
                 (if isRight then rMass Q p.2 else lMass Q p.2)) =
        ∑ idx : Idx, ∑ ω ∈ Finset.univ.filter (fun ω => good idx ω), substSampleProb P Q ω := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [K]
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun vp _ => ?_
      by_cases hgen : genPref p.1 p.2 vp = H
      · simp only [hgen, ↓reduceIte]
        have hmass₁ : (if isRight then rMass P p.1 else lMass P p.1) =
            ∑ u ∈ Finset.univ.filter (cond₁ p.1), P.prob u := by
          cases isRight <;> simp [cond₁, rMass, lMass]
        have hmass₂ : (if isRight then rMass Q p.2 else lMass Q p.2) =
            ∑ w ∈ Finset.univ.filter (cond₂ p.2), Q.prob w := by
          cases isRight <;> simp [cond₂, rMass, lMass]
        rw [hmass₁, hmass₂, ← mul_assoc]
        have hlen_out : ∀ u, cond₁ p.1 u → p.1.1.length ≤ u.1.length := by
          intro u hu
          cases isRight <;> simp only [cond₁, Bool.false_eq_true, ↓reduceIte] at hu
          · rcases hu with ⟨s, hs, _⟩; have := congrArg List.length hs; rw [List.length_append] at this; omega
          · rcases hu with ⟨s, hs, _⟩; have := congrArg List.length hs; rw [List.length_append] at this; omega
        have hfac := hfactor p.1 p.2 vp (cond₁ p.1) (cond₂ p.2) hlen_out
        calc ((∏ j : Fin (p.1.1.length - 1), Q.prob (vp j)) *
                ∑ u ∈ Finset.univ.filter (cond₁ p.1), P.prob u) *
              ∑ w ∈ Finset.univ.filter (cond₂ p.2), Q.prob w
            = ∑ ω ∈ Finset.univ.filter (fun ω : SubstSample n₁ m₁ n₂ m₂ =>
                cond₁ p.1 ω.1 ∧ ∃ hlen : p.1.1.length ≤ ω.1.1.length,
                  (∀ j : Fin (p.1.1.length - 1), ω.2 ⟨j.1, by omega⟩ = vp j) ∧
                  cond₂ p.2 (ω.2 ⟨p.1.1.length - 1, by have := p.1.2.1; omega⟩)),
                substSampleProb P Q ω := by convert hfac
          _ = ∑ ω ∈ Finset.univ.filter (fun ω => good ⟨p, vp⟩ ω), substSampleProb P Q ω := by
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext ω
              simp [good, hgen]
      · simp only [hgen, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun ω hω => ?_
        exact (hgen (Finset.mem_filter.mp hω).2.1).elim
    rw [hLHS]
    -- Swap sums over `idx` and `ω`
    have hswap : ∑ idx : Idx, ∑ ω ∈ Finset.univ.filter (fun ω => good idx ω), substSampleProb P Q ω =
        ∑ ω : SubstSample n₁ m₁ n₂ m₂,
          substSampleProb P Q ω * ((Finset.univ.filter (fun idx : Idx => good idx ω)).card : ℝ) := by
      have h1 : ∀ idx : Idx,
          ∑ ω ∈ Finset.univ.filter (fun ω => good idx ω), substSampleProb P Q ω =
          ∑ ω : SubstSample n₁ m₁ n₂ m₂, if good idx ω then substSampleProb P Q ω else 0 := fun idx =>
        Finset.sum_filter _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap, Finset.sum_filter]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hvalid : (Finset.univ.filter (fun idx : Idx => good idx ω)).Nonempty
    · obtain ⟨idx₀, hidx₀⟩ := hvalid
      have hg₀ : good idx₀ ω := (Finset.mem_filter.mp hidx₀).2
      -- (1) `good idx₀ ω → condH (substWord ω)`
      have hcondH_true : condH (substWord ω) := by
        rcases idx₀ with ⟨⟨h, k⟩, vp⟩
        rcases hg₀ with ⟨hgen, hco1, hlen, hvp, hco2⟩
        dsimp only at hgen hco1 hlen hvp hco2
        let i₀ : ℕ := h.1.length - 1
        have hi₀_lt : i₀ < ω.1.1.length := by have := h.2.1; omega
        have hi₀_succ : i₀ + 1 = h.1.length := by have := h.2.1; omega
        have hdecomp_u : ∃ s₁ : List (Fin n₁), ω.1.1 = h.1 ++ s₁ ∧
            ∀ x ∈ s₁, if isRight then lastSym h < x else x < lastSym h := by
          cases isRight
          · simp only [cond₁, Bool.false_eq_true, ↓reduceIte] at hco1 ⊢
            exact hco1
          · simp only [cond₁, ↓reduceIte] at hco1 ⊢
            exact hco1
        have hdecomp_v : ∃ s₂ : List (Fin n₂), (ω.2 ⟨i₀, hi₀_lt⟩).1 = k.1 ++ s₂ ∧
            ∀ y ∈ s₂, if isRight then lastSym k < y else y < lastSym k := by
          cases isRight
          · simp only [cond₂, Bool.false_eq_true, ↓reduceIte] at hco2 ⊢
            exact hco2
          · simp only [cond₂, ↓reduceIte] at hco2 ⊢
            exact hco2
        rcases hdecomp_u with ⟨s₁, hs₁_eq, hs₁_ord⟩
        rcases hdecomp_v with ⟨s₂, hs₂_eq, hs₂_ord⟩
        have hsplit : (substWord ω).1 =
            H.1 ++
            (s₂.map (fun b => lexPair (lastSym h) b) ++
             (List.finRange (ω.1.1.length - (i₀ + 1))).flatMap
               (fun j => (ω.2 ⟨i₀ + 1 + j.1, by omega⟩).1.map
                 (fun b => lexPair (ω.1.1.get ⟨i₀ + 1 + j.1, by omega⟩) b))) := by
          dsimp only [substWord]
          rw [list_finRange_split hi₀_lt]
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.flatMap_map]
          rw [← hgen]
          dsimp only [genPref]
          have hpart1 : (List.finRange i₀).flatMap
              (fun j => (ω.2 ⟨j.1, by omega⟩).1.map (fun b => lexPair (ω.1.1.get ⟨j.1, by omega⟩) b)) =
              (List.finRange i₀).flatMap
                (fun j => (vp j).1.map (fun b => lexPair (h.1.get ⟨j.1, by have := j.2; have := h.2.1; dsimp only [i₀] at *; omega⟩) b)) := by
            congr 1; funext j
            rw [hvp j]
            have hget : ω.1.1.get ⟨j.1, by omega⟩ = h.1.get ⟨j.1, by have := h.2.1; omega⟩ := by
              simp only [List.get_eq_getElem, hs₁_eq]
              have hjlt : j.1 < h.1.length := by have := j.2; have := h.2.1; dsimp only [i₀] at *; omega
              rw [List.getElem_append_left hjlt]
            rw [hget]
          have hget_last : ω.1.1.get ⟨i₀, hi₀_lt⟩ = lastSym h := by
            have hne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
            have h1 : ω.1.1.get ⟨i₀, hi₀_lt⟩ = h.1.get ⟨i₀, by have := h.2.1; omega⟩ := by
              simp only [List.get_eq_getElem, hs₁_eq]
              rw [List.getElem_append_left (by omega)]
            rw [h1, List.get_eq_getElem]
            exact (List.getLast_eq_getElem hne).symm
          rw [hpart1, hget_last, hs₂_eq, List.map_append]
          simp only [List.append_assoc]
          rfl
        have hlastH : lastSym H = lexPair (lastSym h) (lastSym k) := by
          rw [← hgen, genPref_lastSym]
        have hsuf_ord : ∀ z ∈ s₂.map (fun b => lexPair (lastSym h) b) ++
            (List.finRange (ω.1.1.length - (i₀ + 1))).flatMap
              (fun j => (ω.2 ⟨i₀ + 1 + j.1, by omega⟩).1.map
                (fun b => lexPair (ω.1.1.get ⟨i₀ + 1 + j.1, by omega⟩) b)),
            if isRight then lastSym H < z else z < lastSym H := by
          intro z hz
          rw [hlastH]
          rcases List.mem_append.mp hz with hz1 | hz2
          · rcases List.mem_map.mp hz1 with ⟨b, hb, rfl⟩
            have hord := hs₂_ord b hb
            cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢
            · exact lexPair_lt_of_lt_right _ hord
            · exact lexPair_lt_of_lt_right _ hord
          · rcases List.mem_flatMap.mp hz2 with ⟨j, _, hzj⟩
            rcases List.mem_map.mp hzj with ⟨b, _, rfl⟩
            have hmem_s1 : ω.1.1.get ⟨i₀ + 1 + j.1, by omega⟩ ∈ s₁ := by
              have hidx : ω.1.1[i₀ + 1 + j.1]'(by omega) = s₁[j.1]'(by
                have := congrArg List.length hs₁_eq
                rw [List.length_append] at this
                omega) := by
                simp only [hs₁_eq]
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              rw [List.get_eq_getElem, hidx]
              exact List.getElem_mem _
            have hord := hs₁_ord _ hmem_s1
            cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢
            · exact lexPair_lt_of_lt_left _ _ hord
            · exact lexPair_lt_of_lt_left _ _ hord
        cases isRight <;> simp only [condH, Bool.false_eq_true, ↓reduceIte] at hsuf_ord ⊢
        · exact ⟨_, hsplit, hsuf_ord⟩
        · exact ⟨_, hsplit, hsuf_ord⟩
      -- (2) Card of `{idx | good idx ω}` is at most 1 by `substPrefMatch_unique`
      have hcard_le : (Finset.univ.filter (fun idx : Idx => good idx ω)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have hga : good a ω := (Finset.mem_filter.mp ha).2
        have hgb : good b ω := (Finset.mem_filter.mp hb).2
        have hma : substPrefMatch a.1.1 a.1.2 a.2 ω := by
          rcases hga with ⟨_, hco1, hlen, hvp, hco2⟩
          refine ⟨?_, hlen, hvp, ?_⟩
          · cases isRight <;> simp only [cond₁, Bool.false_eq_true, ↓reduceIte] at hco1
            · rcases hco1 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
            · rcases hco1 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
          · cases isRight <;> simp only [cond₂, Bool.false_eq_true, ↓reduceIte] at hco2
            · rcases hco2 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
            · rcases hco2 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
        have hmb : substPrefMatch b.1.1 b.1.2 b.2 ω := by
          rcases hgb with ⟨_, hco1, hlen, hvp, hco2⟩
          refine ⟨?_, hlen, hvp, ?_⟩
          · cases isRight <;> simp only [cond₁, Bool.false_eq_true, ↓reduceIte] at hco1
            · rcases hco1 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
            · rcases hco1 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
          · cases isRight <;> simp only [cond₂, Bool.false_eq_true, ↓reduceIte] at hco2
            · rcases hco2 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
            · rcases hco2 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
        rcases a with ⟨⟨h₁, k₁⟩, vp₁⟩
        rcases b with ⟨⟨h₂, k₂⟩, vp₂⟩
        obtain ⟨hh, hk, hvp⟩ := substPrefMatch_unique hma hga.1 hmb hgb.1
        subst hh; subst hk
        have hvp' : vp₁ = vp₂ := eq_of_heq hvp
        subst hvp'
        rfl
      simp only [hcondH_true, ↓reduceIte]
      have hcard_le' : ((Finset.univ.filter (fun idx : Idx => good idx ω)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard_le
      calc substSampleProb P Q ω * ((Finset.univ.filter (fun idx : Idx => good idx ω)).card : ℝ)
          ≤ substSampleProb P Q ω * 1 := mul_le_mul_of_nonneg_left hcard_le' (substSampleProb_nonneg P Q ω)
        _ = substSampleProb P Q ω := mul_one _
    · rw [Finset.not_nonempty_iff_eq_empty] at hvalid
      rw [hvalid, Finset.card_empty, Nat.cast_zero, mul_zero]
      split_ifs
      · exact substSampleProb_nonneg P Q ω
      · exact le_rfl
  exact ⟨K, hKnn, hKsum, fun H => by simpa using hside true H, fun H => by simpa using hside false H⟩

private lemma sum_four_factor {ι₁ ι₂ α β : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype α] [Fintype β]
    (K₁ : ι₁ → α → ℝ) (K₂ : ι₂ → β → ℝ) (K : α × β → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ) :
    ∑ p : ι₁ × ι₂, (∑ h : α, ∑ k : β, K₁ p.1 h * K₂ p.2 k * K (h, k)) * (r₁ p.1 * r₂ p.2) =
    ∑ h : α, ∑ k : β, K (h, k) * ((∑ x : ι₁, K₁ x h * r₁ x) * (∑ y : ι₂, K₂ y k * r₂ y)) := by
  rw [Fintype.sum_prod_type]
  have hL : ∀ x : ι₁, ∀ y : ι₂,
      (∑ h : α, ∑ k : β, K₁ x h * K₂ y k * K (h, k)) * (r₁ x * r₂ y) =
      ∑ h : α, ∑ k : β, K₁ x h * K₂ y k * K (h, k) * (r₁ x * r₂ y) := fun x y => by
    simp_rw [Finset.sum_mul]
  simp_rw [hL]
  calc ∑ x : ι₁, ∑ y : ι₂, ∑ h : α, ∑ k : β, K₁ x h * K₂ y k * K (h, k) * (r₁ x * r₂ y)
      = ∑ x : ι₁, ∑ h : α, ∑ y : ι₂, ∑ k : β, K₁ x h * K₂ y k * K (h, k) * (r₁ x * r₂ y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ h : α, ∑ x : ι₁, ∑ y : ι₂, ∑ k : β, K₁ x h * K₂ y k * K (h, k) * (r₁ x * r₂ y) :=
        Finset.sum_comm
    _ = ∑ h : α, ∑ x : ι₁, ∑ k : β, ∑ y : ι₂, K₁ x h * K₂ y k * K (h, k) * (r₁ x * r₂ y) :=
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ h : α, ∑ k : β, ∑ x : ι₁, ∑ y : ι₂, K₁ x h * K₂ y k * K (h, k) * (r₁ x * r₂ y) :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ h : α, ∑ k : β, K (h, k) * ((∑ x : ι₁, K₁ x h * r₁ x) * (∑ y : ι₂, K₂ y k * r₂ y)) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring

/-- Composition of `MassDom` under 2-level substitution. -/
theorem MassDom.comp_subst2 {n₁ m₁ n₂ m₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P : WordLaw n₁ m₁} {Q : WordLaw n₂ m₂}
    {r₁ l₁ : ι₁ → ℝ} {r₂ l₂ : ι₂ → ℝ}
    (_hr₁ : ∀ x, 0 ≤ r₁ x) (_hl₁ : ∀ x, 0 ≤ l₁ x)
    (hr₂ : ∀ y, 0 ≤ r₂ y) (hl₂ : ∀ y, 0 ≤ l₂ y)
    (hP : MassDom P r₁ l₁) (hQ : MassDom Q r₂ l₂) :
    MassDom (substLaw2 P Q) (fun p : ι₁ × ι₂ => r₁ p.1 * r₂ p.2) (fun p : ι₁ × ι₂ => l₁ p.1 * l₂ p.2) := by
  rcases hP with ⟨K₁, hK₁nn, hK₁sum, hK₁r, hK₁l⟩
  rcases hQ with ⟨K₂, hK₂nn, hK₂sum, hK₂r, hK₂l⟩
  rcases MassDom.subst2 P Q with ⟨K, hKnn, hKsum, hKr, hKl⟩
  refine ⟨fun p H => ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂, K₁ p.1 h * K₂ p.2 k * K (h, k) H,
    fun p H => Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hK₁nn p.1 h) (hK₂nn p.2 k)) (hKnn (h, k) H),
    fun p => ?_, fun H => ?_, fun H => ?_⟩
  · calc ∑ H : NeWord (n₁ * n₂) (m₁ * m₂),
            ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂, K₁ p.1 h * K₂ p.2 k * K (h, k) H
        = ∑ h : NeWord n₁ m₁, ∑ H : NeWord (n₁ * n₂) (m₁ * m₂),
            ∑ k : NeWord n₂ m₂, K₁ p.1 h * K₂ p.2 k * K (h, k) H := Finset.sum_comm
      _ = ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂,
            ∑ H : NeWord (n₁ * n₂) (m₁ * m₂), K₁ p.1 h * K₂ p.2 k * K (h, k) H :=
          Finset.sum_congr rfl fun h _ => Finset.sum_comm
      _ = ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂, K₁ p.1 h * K₂ p.2 k := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, hKsum (h, k), mul_one]
      _ = (∑ h : NeWord n₁ m₁, K₁ p.1 h) * (∑ k : NeWord n₂ m₂, K₂ p.2 k) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 := by rw [hK₁sum p.1, hK₂sum p.2, mul_one]
  · rw [sum_four_factor K₁ K₂ (fun q => K q H) r₁ r₂]
    calc ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂,
            K (h, k) H * ((∑ x : ι₁, K₁ x h * r₁ x) * (∑ y : ι₂, K₂ y k * r₂ y))
        ≤ ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂, K (h, k) H * (rMass P h * rMass Q k) := by
          refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hKnn (h, k) H)
          exact mul_le_mul (hK₁r h) (hK₂r k)
            (Finset.sum_nonneg fun y _ => mul_nonneg (hK₂nn y k) (hr₂ y))
            (rMass_nonneg P h)
      _ = ∑ q : NeWord n₁ m₁ × NeWord n₂ m₂, K q H * (rMass P q.1 * rMass Q q.2) :=
          (Fintype.sum_prod_type (fun q : NeWord n₁ m₁ × NeWord n₂ m₂ => K q H * (rMass P q.1 * rMass Q q.2))).symm
      _ ≤ rMass (substLaw2 P Q) H := hKr H
  · rw [sum_four_factor K₁ K₂ (fun q => K q H) l₁ l₂]
    calc ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂,
            K (h, k) H * ((∑ x : ι₁, K₁ x h * l₁ x) * (∑ y : ι₂, K₂ y k * l₂ y))
        ≤ ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂, K (h, k) H * (lMass P h * lMass Q k) := by
          refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hKnn (h, k) H)
          exact mul_le_mul (hK₁l h) (hK₂l k)
            (Finset.sum_nonneg fun y _ => mul_nonneg (hK₂nn y k) (hl₂ y))
            (lMass_nonneg P h)
      _ = ∑ q : NeWord n₁ m₁ × NeWord n₂ m₂, K q H * (lMass P q.1 * lMass Q q.2) :=
          (Fintype.sum_prod_type (fun q : NeWord n₁ m₁ × NeWord n₂ m₂ => K q H * (lMass P q.1 * lMass Q q.2))).symm
      _ ≤ lMass (substLaw2 P Q) H := hKl H

/-- 2-level substitution lower bound on `strictCount`. -/
theorem strictCount_substLaw2_ge {n₁ m₁ n₂ m₂ : ℕ} (P : WordLaw n₁ m₁) (Q : WordLaw n₂ m₂) :
    ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂,
      min (rMass P h * rMass Q k) (lMass P h * lMass Q k) ≤ strictCount (substLaw2 P Q) := by
  have h := (MassDom.subst2 P Q).strictCount_ge
  rwa [Fintype.sum_prod_type] at h

/-- Supermultiplicativity of `strictCount` under 2-level substitution. -/
theorem strictCount_mul_le_substLaw2 {n₁ m₁ n₂ m₂ : ℕ} (P : WordLaw n₁ m₁) (Q : WordLaw n₂ m₂) :
    strictCount P * strictCount Q ≤ strictCount (substLaw2 P Q) := by
  refine le_trans ?_ (strictCount_substLaw2_ge P Q)
  have hexp : strictCount P * strictCount Q =
      ∑ h : NeWord n₁ m₁, ∑ k : NeWord n₂ m₂,
        min (rMass P h) (lMass P h) * min (rMass Q k) (lMass Q k) := by
    simp only [strictCount, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hexp]
  refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => ?_
  have hr₁ := rMass_nonneg P h
  have hl₁ := lMass_nonneg P h
  have hr₂ := rMass_nonneg Q k
  have hl₂ := lMass_nonneg Q k
  have hm₂ : 0 ≤ min (rMass Q k) (lMass Q k) := le_min hr₂ hl₂
  exact le_min
    (mul_le_mul (min_le_left _ _) (min_le_left _ _) hm₂ hr₁)
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) hm₂ hl₁)

/-- Supermultiplicativity of `UVal`: `UVal n m * UVal n' m' ≤ UVal (n * n') (m * m')`. -/
theorem UVal_supermul (n m n' m' : ℕ) :
    UVal n m * UVal n' m' ≤ UVal (n * n') (m * m') := by
  obtain ⟨P, hP⟩ := exists_wordLaw_maximizer n m
  obtain ⟨Q, hQ⟩ := exists_wordLaw_maximizer n' m'
  rw [← hP, ← hQ]
  exact le_trans (strictCount_mul_le_substLaw2 P Q) (strictCount_le_UVal (substLaw2 P Q))

theorem UVal_pow_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∀ d : ℕ, (UVal n m) ^ d ≤ UVal (n ^ d) (m ^ d)
  | 0 => by simpa using one_le_UVal le_rfl le_rfl
  | d + 1 => by
    rw [pow_succ, pow_succ, pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right (UVal_pow_le hn hm d) (UVal_nonneg n m))
      (UVal_supermul (n ^ d) (m ^ d) n m)

/-- The unit singleton law on `Word 1 1` (identity element for substitution). -/
noncomputable def unitWordLaw : WordLaw 1 1 :=
  pointLaw ⟨[⟨0, zero_lt_one⟩], le_rfl⟩

private lemma meanLen_unitWordLaw : meanLen unitWordLaw = 1 := by
  simp [meanLen, unitWordLaw, pointLaw]

private lemma MassDom_unitWordLaw :
    MassDom unitWordLaw (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) := by
  let h₀ : NeWord 1 1 := ⟨[⟨0, zero_lt_one⟩], le_rfl, le_rfl⟩
  let w₀ : Word 1 1 := ⟨[⟨0, zero_lt_one⟩], le_rfl⟩
  have hr : rMass unitWordLaw h₀ = 1 := by
    simp only [rMass, unitWordLaw, pointLaw]
    have hmem : w₀ ∈ Finset.univ.filter (fun w : Word 1 1 => hasStrictRight h₀ w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], by simp [w₀, h₀], by simp⟩⟩
    rw [Finset.sum_ite_eq' _ w₀ (fun _ => (1 : ℝ))]
    simp [hmem]
  have hl : lMass unitWordLaw h₀ = 1 := by
    simp only [lMass, unitWordLaw, pointLaw]
    have hmem : w₀ ∈ Finset.univ.filter (fun w : Word 1 1 => hasStrictLeft h₀ w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], by simp [w₀, h₀], by simp⟩⟩
    rw [Finset.sum_ite_eq' _ w₀ (fun _ => (1 : ℝ))]
    simp [hmem]
  refine ⟨fun _ H => if H = h₀ then 1 else 0, fun _ _ => by dsimp only; split_ifs <;> norm_num,
    fun _ => by simp, fun H => ?_, fun H => ?_⟩
  · simp only [Fintype.sum_unique, mul_one]
    split_ifs with heq
    · rw [heq, hr]
    · exact rMass_nonneg _ _
  · simp only [Fintype.sum_unique, mul_one]
    split_ifs with heq
    · rw [heq, hl]
    · exact lMass_nonneg _ _

/-- Cast a `WordLaw` across equal alphabet/length parameters. -/
def castWordLaw {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (P : WordLaw n₁ m₁) :
    WordLaw n₂ m₂ :=
  hn ▸ hm ▸ P

private lemma strictCount_castWordLaw {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (P : WordLaw n₁ m₁) : strictCount (castWordLaw hn hm P) = strictCount P := by
  subst hn; subst hm; rfl

private lemma meanLen_castWordLaw {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (P : WordLaw n₁ m₁) : meanLen (castWordLaw hn hm P) = meanLen P := by
  subst hn; subst hm; rfl

private lemma MassDom_castWordLaw {n₁ m₁ n₂ m₂ : ℕ} {ι : Type*} [Fintype ι]
    (hn : n₁ = n₂) (hm : m₁ = m₂) {P : WordLaw n₁ m₁} {r l : ι → ℝ}
    (h : MassDom P r l) : MassDom (castWordLaw hn hm P) r l := by
  subst hn; subst hm; exact h

/-- `d`-level independent substitution of `P i : WordLaw (n i) (m i)` onto `Fin (∏ i, n i)`. -/
noncomputable def substLawFin :
    ∀ {d : ℕ} {n m : Fin d → ℕ}, (∀ i : Fin d, WordLaw (n i) (m i)) →
      WordLaw (∏ i, n i) (∏ i, m i)
  | 0, _, _, _ => castWordLaw (by simp) (by simp) unitWordLaw
  | _ + 1, n, m, P =>
    castWordLaw (Fin.prod_univ_succ n).symm (Fin.prod_univ_succ m).symm
      (substLaw2 (P 0) (substLawFin fun i => P i.succ))

theorem meanLen_substLawFin :
    ∀ {d : ℕ} {n m : Fin d → ℕ} (P : ∀ i : Fin d, WordLaw (n i) (m i)),
      meanLen (substLawFin P) = ∏ i : Fin d, meanLen (P i)
  | 0, _, _, _ => by simp [substLawFin, meanLen_castWordLaw, meanLen_unitWordLaw]
  | _ + 1, n, m, P => by
    simp only [substLawFin, meanLen_castWordLaw, meanLen_substLaw2, Fin.prod_univ_succ]
    rw [meanLen_substLawFin (fun i => P i.succ)]

theorem MassDom_substLawFin :
    ∀ {d : ℕ} {n m : Fin d → ℕ} (P : ∀ i : Fin d, WordLaw (n i) (m i)),
      MassDom (substLawFin P)
        (fun hs : ∀ i : Fin d, NeWord (n i) (m i) => ∏ i : Fin d, rMass (P i) (hs i))
        (fun hs : ∀ i : Fin d, NeWord (n i) (m i) => ∏ i : Fin d, lMass (P i) (hs i))
  | 0, n, m, P => by
    simp only [substLawFin]
    refine MassDom_castWordLaw _ _ ?_
    let e : (∀ i : Fin 0, NeWord (n i) (m i)) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun _ => rfl }
    simpa [e] using MassDom_unitWordLaw.reindex e
  | d + 1, n, m, P => by
    simp only [substLawFin]
    refine MassDom_castWordLaw _ _ ?_
    have ih := MassDom_substLawFin (fun i : Fin d => P i.succ)
    have hcomp := MassDom.comp_subst2
      (fun h => rMass_nonneg (P 0) h)
      (fun h => lMass_nonneg (P 0) h)
      (fun hs => Finset.prod_nonneg fun i _ => rMass_nonneg (P i.succ) (hs i))
      (fun hs => Finset.prod_nonneg fun i _ => lMass_nonneg (P i.succ) (hs i))
      (MassDom.self (P 0)) ih
    let e : (∀ i : Fin (d + 1), NeWord (n i) (m i)) ≃
        NeWord (n 0) (m 0) × (∀ i : Fin d, NeWord (n i.succ) (m i.succ)) :=
      { toFun := fun hs => (hs 0, fun i => hs i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun hs => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨h, hs⟩ => by
          refine Prod.ext (by simp) ?_
          funext i; simp }
    have hre := hcomp.reindex e
    have hr_eq : (fun hs : ∀ i : Fin (d + 1), NeWord (n i) (m i) => ∏ i : Fin (d + 1), rMass (P i) (hs i)) =
        (fun hs => rMass (P 0) (e hs).1 * ∏ i : Fin d, rMass (P i.succ) ((e hs).2 i)) := by
      funext hs; simp [e, Fin.prod_univ_succ]
    have hl_eq : (fun hs : ∀ i : Fin (d + 1), NeWord (n i) (m i) => ∏ i : Fin (d + 1), lMass (P i) (hs i)) =
        (fun hs => lMass (P 0) (e hs).1 * ∏ i : Fin d, lMass (P i.succ) ((e hs).2 i)) := by
      funext hs; simp [e, Fin.prod_univ_succ]
    rw [hr_eq, hl_eq]
    exact hre

/-- **C2 (`substitution_lower`, Eq. 2)**: `d`-level substitution lower bound, mean length
multiplicativity, and supermultiplicativity of `UVal`. -/
theorem substitution_lower {d : ℕ} {n m : Fin d → ℕ} (P : ∀ i : Fin d, WordLaw (n i) (m i)) :
    (∑ hs : (∀ i : Fin d, NeWord (n i) (m i)),
        min (∏ i : Fin d, rMass (P i) (hs i)) (∏ i : Fin d, lMass (P i) (hs i))) ≤
      strictCount (substLawFin P) ∧
    meanLen (substLawFin P) = ∏ i : Fin d, meanLen (P i) :=
  ⟨(MassDom_substLawFin P).strictCount_ge, meanLen_substLawFin P⟩

/-- `d`-fold self-substitution `P^{⊗ d} : WordLaw (n ^ d) (m ^ d)`. -/
noncomputable def substLawPow {n m : ℕ} (P : WordLaw n m) : (d : ℕ) → WordLaw (n ^ d) (m ^ d)
  | 0 => unitWordLaw
  | d + 1 => substLaw2 (substLawPow P d) P

theorem meanLen_substLawPow {n m : ℕ} (P : WordLaw n m) :
    ∀ d : ℕ, meanLen (substLawPow P d) = (meanLen P) ^ d
  | 0 => by simp [substLawPow, meanLen_unitWordLaw]
  | d + 1 => by
    change meanLen (substLaw2 (substLawPow P d) P) = (meanLen P) ^ (d + 1)
    rw [meanLen_substLaw2, meanLen_substLawPow P d, pow_succ]

theorem MassDom_substLawPow {n m : ℕ} (P : WordLaw n m) :
    ∀ d : ℕ, MassDom (substLawPow P d)
      (fun ts : Fin d → NeWord n m => ∏ i : Fin d, rMass P (ts i))
      (fun ts : Fin d → NeWord n m => ∏ i : Fin d, lMass P (ts i))
  | 0 => by
    let e : (Fin 0 → NeWord n m) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun _ => rfl }
    simpa [substLawPow, e] using MassDom_unitWordLaw.reindex e
  | d + 1 => by
    change MassDom (substLaw2 (substLawPow P d) P)
      (fun ts : Fin (d + 1) → NeWord n m => ∏ i : Fin (d + 1), rMass P (ts i))
      (fun ts : Fin (d + 1) → NeWord n m => ∏ i : Fin (d + 1), lMass P (ts i))
    have ih := MassDom_substLawPow P d
    have hcomp := MassDom.comp_subst2
      (fun ts => Finset.prod_nonneg fun i _ => rMass_nonneg P (ts i))
      (fun ts => Finset.prod_nonneg fun i _ => lMass_nonneg P (ts i))
      (fun h => rMass_nonneg P h)
      (fun h => lMass_nonneg P h)
      ih (MassDom.self P)
    let e : (Fin (d + 1) → NeWord n m) ≃ (Fin d → NeWord n m) × NeWord n m :=
      { toFun := fun ts => (fun i => ts i.castSucc, ts (Fin.last d))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ts => by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨ts, h⟩ => by
          refine Prod.ext ?_ (by simp)
          funext i; simp }
    have hre := hcomp.reindex e
    have hr_eq : (fun ts : Fin (d + 1) → NeWord n m => ∏ i : Fin (d + 1), rMass P (ts i)) =
        (fun ts => (∏ i : Fin d, rMass P ((e ts).1 i)) * rMass P (e ts).2) := by
      funext ts; simp [e, Fin.prod_univ_castSucc]
    have hl_eq : (fun ts : Fin (d + 1) → NeWord n m => ∏ i : Fin (d + 1), lMass P (ts i)) =
        (fun ts => (∏ i : Fin d, lMass P ((e ts).1 i)) * lMass P (e ts).2) := by
      funext ts; simp [e, Fin.prod_univ_castSucc]
    rw [hr_eq, hl_eq]
    exact hre

/-! ## Section 4 (C3): Existence and Properties of the Exponent `bExp` -/

private instance instNonemptyGeTwo : Nonempty { n : ℕ // 2 ≤ n } := ⟨⟨2, le_rfl⟩⟩
private instance instNonemptyGeTwoGeOne : Nonempty { p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2 } :=
  ⟨⟨(2, 1), le_rfl, le_rfl⟩⟩

/-- Auxiliary supremum definition `bU(a) = sup_{n ≥ 2} log(UVal n ⌊n^a⌋) / log n`. -/
noncomputable def bU (a : ℝ) : ℝ :=
  ⨆ n : {n : ℕ // 2 ≤ n}, Real.log (UVal n.1 ⌊(n.1 : ℝ) ^ a⌋₊) / Real.log n.1

private lemma one_le_floor_rpow {n : ℕ} {a : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) :
    1 ≤ ⌊(n : ℝ) ^ a⌋₊ := by
  refine Nat.le_floor ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.one_le_rpow hn1 ha

private lemma log_UVal_div_log_bounds {n : ℕ} {a : ℝ} (hn : 2 ≤ n) (ha : 0 ≤ a) :
    0 ≤ Real.log (UVal n ⌊(n : ℝ) ^ a⌋₊) / Real.log n ∧
    Real.log (UVal n ⌊(n : ℝ) ^ a⌋₊) / Real.log n ≤ min 1 a := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hm1 : 1 ≤ ⌊(n : ℝ) ^ a⌋₊ := one_le_floor_rpow (by omega) ha
  have hU_ge1 : 1 ≤ UVal n ⌊(n : ℝ) ^ a⌋₊ := one_le_UVal (by omega) hm1
  have hU_pos : 0 < UVal n ⌊(n : ℝ) ^ a⌋₊ := lt_of_lt_of_le zero_lt_one hU_ge1
  refine ⟨div_nonneg (Real.log_nonneg hU_ge1) hlogn_pos.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hlogn_pos, one_mul]
    exact Real.log_le_log hU_pos (UVal_le_n n _)
  · rw [div_le_iff₀ hlogn_pos]
    have hU_le_pow : UVal n ⌊(n : ℝ) ^ a⌋₊ ≤ (n : ℝ) ^ a :=
      le_trans (UVal_le_m n _) (Nat.floor_le (Real.rpow_nonneg (by positivity) a))
    have hlog_le : Real.log (UVal n ⌊(n : ℝ) ^ a⌋₊) ≤ Real.log ((n : ℝ) ^ a) :=
      Real.log_le_log hU_pos hU_le_pow
    rwa [Real.log_rpow (by positivity : (0 : ℝ) < (n : ℝ))] at hlog_le

private lemma bddAbove_bU_range {a : ℝ} (ha : 0 ≤ a) :
    BddAbove (Set.range (fun n : {n : ℕ // 2 ≤ n} =>
      Real.log (UVal n.1 ⌊(n.1 : ℝ) ^ a⌋₊) / Real.log n.1)) := by
  refine ⟨min 1 a, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (log_UVal_div_log_bounds n.2 ha).2

private lemma bU_bounds {a : ℝ} (ha : 0 ≤ a) : 0 ≤ bU a ∧ bU a ≤ min 1 a := by
  have h2 : (⟨2, le_rfl⟩ : {n : ℕ // 2 ≤ n}) = ⟨2, le_rfl⟩ := rfl
  refine ⟨?_, ciSup_le fun n => (log_UVal_div_log_bounds n.2 ha).2⟩
  exact le_trans (log_UVal_div_log_bounds (n := 2) le_rfl ha).1
    (le_ciSup (bddAbove_bU_range ha) ⟨2, le_rfl⟩)

private lemma tendsto_const_div_log_nat (c : ℝ) :
    Filter.Tendsto (fun N : ℕ => c / Real.log (N : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog
  simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul c

/-- Convergence of `log (UVal N ⌊N^a⌋) / log N` to `bU a`. -/
theorem tendsto_log_UVal_bU {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun N : ℕ => Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log N)
      Filter.atTop (nhds (bU a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Find `n ≥ 2` with `bU a - ε / 2 < f n`
  have hlt : bU a - ε / 2 < bU a := by linarith
  have hex : ∃ n : {n : ℕ // 2 ≤ n}, bU a - ε / 2 < Real.log (UVal n.1 ⌊(n.1 : ℝ) ^ a⌋₊) / Real.log n.1 := by
    by_contra hnot
    push Not at hnot
    have hle : bU a ≤ bU a - ε / 2 := ciSup_le hnot
    linarith
  obtain ⟨⟨n, hn⟩, hfn_gt⟩ := hex
  let m : ℕ := ⌊(n : ℝ) ^ a⌋₊
  have hm1 : 1 ≤ m := one_le_floor_rpow (by omega) ha
  have hfn_nn : 0 ≤ Real.log (UVal n m) / Real.log n := (log_UVal_div_log_bounds hn ha).1
  have hfn_le1 : Real.log (UVal n m) / Real.log n ≤ 1 :=
    le_trans (log_UVal_div_log_bounds hn ha).2 (min_le_left _ _)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- Choose `N₀ ≥ n` so that `(Real.log n / Real.log N) < ε / 2` for `N ≥ N₀`
  have hlim0 := (Metric.tendsto_atTop.mp (tendsto_const_div_log_nat (Real.log (n : ℝ)))) (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hlim0
  refine ⟨max (max n 2) N₁, fun N hN => ?_⟩
  have hN_ge_n : n ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hupper : Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log N ≤ bU a :=
    le_ciSup (bddAbove_bU_range ha) ⟨N, hN_ge_2⟩
  -- Lower bound via `d = Nat.log n N`
  let d : ℕ := Nat.log n N
  have hpow_le : n ^ d ≤ N := Nat.pow_log_le_self n (by omega)
  have hlt_pow : N < n ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < n) N
  have hmd_le : m ^ d ≤ ⌊(N : ℝ) ^ a⌋₊ := by
    refine Nat.le_floor ?_
    have hm_le : (m : ℝ) ≤ (n : ℝ) ^ a := Nat.floor_le (Real.rpow_nonneg (by positivity) a)
    calc ((m ^ d : ℕ) : ℝ) = (m : ℝ) ^ d := by push_cast; rfl
      _ ≤ ((n : ℝ) ^ a) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le d
      _ = ((n : ℝ) ^ d) ^ a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
              Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ = ((n ^ d : ℕ) : ℝ) ^ a := by push_cast; rfl
      _ ≤ (N : ℝ) ^ a := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow_le) ha
  have hU_ge : (UVal n m) ^ d ≤ UVal N ⌊(N : ℝ) ^ a⌋₊ :=
    le_trans (UVal_pow_le (by omega) hm1 d)
      (le_trans (UVal_mono_left hpow_le) (UVal_mono_right hmd_le))
  have hU_pos : 0 < UVal n m := lt_of_lt_of_le zero_lt_one (one_le_UVal (by omega) hm1)
  have hlogU_ge : (d : ℝ) * Real.log (UVal n m) ≤ Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) := by
    have h1 := Real.log_le_log (pow_pos hU_pos d) hU_ge
    rwa [Real.log_pow] at h1
  have hd_log : Real.log (N : ℝ) - Real.log (n : ℝ) < (d : ℝ) * Real.log (n : ℝ) := by
    have h1 : Real.log (N : ℝ) < Real.log ((n ^ (d + 1) : ℕ) : ℝ) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hlt_pow)
    rw [Nat.cast_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hratio_ge : 1 - Real.log (n : ℝ) / Real.log (N : ℝ) ≤ ((d : ℝ) * Real.log (n : ℝ)) / Real.log (N : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, one_le_div hlogN_pos]
    linarith
  have hfn_bound : Real.log (UVal n m) / Real.log (n : ℝ) - Real.log (n : ℝ) / Real.log (N : ℝ) ≤
      Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log (N : ℝ) := by
    have hstep1 : ((d : ℝ) * Real.log (n : ℝ) / Real.log (N : ℝ)) * (Real.log (UVal n m) / Real.log (n : ℝ)) ≤
        Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log (N : ℝ) := by
      have heq : ((d : ℝ) * Real.log (n : ℝ) / Real.log (N : ℝ)) * (Real.log (UVal n m) / Real.log (n : ℝ)) =
          ((d : ℝ) * Real.log (UVal n m)) / Real.log (N : ℝ) := by
        field_simp [hlogn_pos.ne', hlogN_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hlogU_ge hlogN_pos.le
    have hstep2 : (1 - Real.log (n : ℝ) / Real.log (N : ℝ)) * (Real.log (UVal n m) / Real.log (n : ℝ)) ≤
        ((d : ℝ) * Real.log (n : ℝ) / Real.log (N : ℝ)) * (Real.log (UVal n m) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio_ge hfn_nn
    have hstep3 : Real.log (UVal n m) / Real.log (n : ℝ) - Real.log (n : ℝ) / Real.log (N : ℝ) ≤
        (1 - Real.log (n : ℝ) / Real.log (N : ℝ)) * (Real.log (UVal n m) / Real.log (n : ℝ)) := by
      have hdiv_nn : 0 ≤ Real.log (n : ℝ) / Real.log (N : ℝ) := div_nonneg hlogn_pos.le hlogN_pos.le
      nlinarith
    linarith
  have hsmall : Real.log (n : ℝ) / Real.log (N : ℝ) < ε / 2 := by
    have hdist := hN₁ N hN_ge_N₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlogn_pos.le hlogN_pos.le)] at hdist
    exact hdist
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Convergence of `log (sprVal N ⌊N^a⌋) / log N` to `bU a`, hence `bExp a = bU a`. -/
theorem tendsto_log_sprVal_bU {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun N : ℕ => Real.log (sprVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log N)
      Filter.atTop (nhds (bU a)) := by
  have hU := tendsto_log_UVal_bU ha
  have hhi : Filter.Tendsto (fun N : ℕ => Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log N +
      Real.log 2 / Real.log N) Filter.atTop (nhds (bU a)) := by
    simpa only [add_zero] using hU.add (tendsto_const_div_log_nat (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hU hhi ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    have hm1 : 1 ≤ ⌊(N : ℝ) ^ a⌋₊ := one_le_floor_rpow (by omega) ha
    have hsand := spr_sandwich (by omega : 1 ≤ N) hm1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one hsand.1) hsand.2.1) hlogN_pos.le
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    have hm1 : 1 ≤ ⌊(N : ℝ) ^ a⌋₊ := one_le_floor_rpow (by omega) ha
    have hsand := spr_sandwich (by omega : 1 ≤ N) hm1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hU_pos : 0 < UVal N ⌊(N : ℝ) ^ a⌋₊ := lt_of_lt_of_le zero_lt_one hsand.1
    have hspr_pos : 0 < (sprVal N ⌊(N : ℝ) ^ a⌋₊ : ℝ) := lt_of_lt_of_le hU_pos hsand.2.1
    have hle2 : (sprVal N ⌊(N : ℝ) ^ a⌋₊ : ℝ) ≤ 2 * UVal N ⌊(N : ℝ) ^ a⌋₊ := by linarith
    have hlog_le : Real.log (sprVal N ⌊(N : ℝ) ^ a⌋₊) ≤ Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) + Real.log 2 := by
      calc Real.log (sprVal N ⌊(N : ℝ) ^ a⌋₊)
          ≤ Real.log (2 * UVal N ⌊(N : ℝ) ^ a⌋₊) := Real.log_le_log hspr_pos hle2
        _ = Real.log 2 + Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) := Real.log_mul (by norm_num) hU_pos.ne'
        _ = Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) + Real.log 2 := add_comm _ _
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_le hlogN_pos.le

theorem bExp_eq_bU {a : ℝ} (ha : 0 ≤ a) : bExp a = bU a :=
  (tendsto_log_sprVal_bU ha).limUnder_eq

private lemma tendsto_floor_rpow_atTop {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ t⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ t) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp hrpow) (M : ℝ)
  exact ⟨N₀, fun N hN => Nat.le_floor (hN₀ N hN)⟩

private lemma tendsto_log_floor_rpow_div_log {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun N : ℕ => Real.log ((⌊(N : ℝ) ^ t⌋₊ : ℕ) : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds t) := by
  have hlo : Filter.Tendsto (fun N : ℕ => t - Real.log 2 / Real.log (N : ℝ)) Filter.atTop (nhds t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub (tendsto_const_div_log_nat (Real.log 2))
  have hhi : Filter.Tendsto (fun _ : ℕ => t) Filter.atTop (nhds t) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · have hfloor := tendsto_floor_rpow_atTop ht
    obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop_atTop.mp hfloor) 2
    rw [Filter.eventually_atTop]
    refine ⟨max N₁ 2, fun N hN => ?_⟩
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hf2 : 2 ≤ ⌊(N : ℝ) ^ t⌋₊ := hN₁ N (le_trans (le_max_left _ _) hN)
    have hf_ge_half : (N : ℝ) ^ t / 2 ≤ (⌊(N : ℝ) ^ t⌋₊ : ℝ) := by
      have h1 : (N : ℝ) ^ t < (⌊(N : ℝ) ^ t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (2 : ℝ) ≤ (⌊(N : ℝ) ^ t⌋₊ : ℝ) := by exact_mod_cast hf2
      linarith
    have hpow_pos : 0 < (N : ℝ) ^ t := Real.rpow_pos_of_pos (by positivity) t
    have hlog_ge : t * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (⌊(N : ℝ) ^ t⌋₊ : ℝ) := by
      have h1 : Real.log ((N : ℝ) ^ t / 2) ≤ Real.log (⌊(N : ℝ) ^ t⌋₊ : ℝ) :=
        Real.log_le_log (by positivity) hf_ge_half
      rw [Real.log_div hpow_pos.ne' (by norm_num), Real.log_rpow (by positivity)] at h1
      exact h1
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hlogN_pos]
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hf_pos : (0 : ℝ) < (⌊(N : ℝ) ^ t⌋₊ : ℝ) := by
      have : 1 ≤ ⌊(N : ℝ) ^ t⌋₊ := one_le_floor_rpow (by omega) ht.le
      exact_mod_cast (by omega : 0 < ⌊(N : ℝ) ^ t⌋₊)
    have hf_le : (⌊(N : ℝ) ^ t⌋₊ : ℝ) ≤ (N : ℝ) ^ t := Nat.floor_le (Real.rpow_nonneg (by positivity) t)
    rw [div_le_iff₀ hlogN_pos]
    calc Real.log (⌊(N : ℝ) ^ t⌋₊ : ℝ)
        ≤ Real.log ((N : ℝ) ^ t) := Real.log_le_log hf_pos hf_le
      _ = t * Real.log (N : ℝ) := Real.log_rpow (by positivity) t

theorem bExp_monotoneOn : MonotoneOn bExp (Set.Ici (0 : ℝ)) := by
  intro a₁ ha₁ a₂ ha₂ hle
  rw [bExp_eq_bU ha₁, bExp_eq_bU ha₂]
  refine ciSup_le fun n => ?_
  have hlogn_pos : 0 < Real.log (n.1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n.1))
  have hm1 : 1 ≤ ⌊(n.1 : ℝ) ^ a₁⌋₊ := one_le_floor_rpow (by omega) ha₁
  have hU_pos : 0 < UVal n.1 ⌊(n.1 : ℝ) ^ a₁⌋₊ := lt_of_lt_of_le zero_lt_one (one_le_UVal (by omega) hm1)
  have hpow_le : (n.1 : ℝ) ^ a₁ ≤ (n.1 : ℝ) ^ a₂ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n.1)) hle
  have hfl_le : ⌊(n.1 : ℝ) ^ a₁⌋₊ ≤ ⌊(n.1 : ℝ) ^ a₂⌋₊ := Nat.floor_mono hpow_le
  have hdiv_le : Real.log (UVal n.1 ⌊(n.1 : ℝ) ^ a₁⌋₊) / Real.log (n.1 : ℝ) ≤
      Real.log (UVal n.1 ⌊(n.1 : ℝ) ^ a₂⌋₊) / Real.log (n.1 : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log hU_pos (UVal_mono_right hfl_le)) hlogn_pos.le
  exact le_trans hdiv_le (le_ciSup (bddAbove_bU_range ha₂) n)

theorem bExp_concaveOn : ConcaveOn ℝ (Set.Ici (0 : ℝ)) bExp := by
  refine ⟨convex_Ici 0, fun a ha c hc t s ht hs hts => ?_⟩
  simp only [smul_eq_mul]
  have hac : 0 ≤ t * a + s * c := add_nonneg (mul_nonneg ht ha) (mul_nonneg hs hc)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hs1 : s = 1 := by linarith
    subst hs1; simp
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    subst ht1; simp
  rw [bExp_eq_bU ha, bExp_eq_bU hc, bExp_eq_bU hac]
  let f : ℝ → ℕ → ℝ := fun x N => Real.log (UVal N ⌊(N : ℝ) ^ x⌋₊) / Real.log (N : ℝ)
  let N₁ : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ t⌋₊
  let N₂ : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ s⌋₊
  have hlim_L : Filter.Tendsto (fun N : ℕ =>
      (Real.log (N₁ N : ℝ) / Real.log (N : ℝ)) * f a (N₁ N) +
      (Real.log (N₂ N : ℝ) / Real.log (N : ℝ)) * f c (N₂ N))
      Filter.atTop (nhds (t * bU a + s * bU c)) := by
    have h1 := (tendsto_log_floor_rpow_div_log ht_pos).mul
      ((tendsto_log_UVal_bU ha).comp (tendsto_floor_rpow_atTop ht_pos))
    have h2 := (tendsto_log_floor_rpow_div_log hs_pos).mul
      ((tendsto_log_UVal_bU hc).comp (tendsto_floor_rpow_atTop hs_pos))
    exact h1.add h2
  have hlim_R : Filter.Tendsto (f (t * a + s * c)) Filter.atTop (nhds (bU (t * a + s * c))) :=
    tendsto_log_UVal_bU hac
  refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
  obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_floor_rpow_atTop ht_pos)) 2
  obtain ⟨K₂, hK₂⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_floor_rpow_atTop hs_pos)) 2
  show ∀ᶠ N in Filter.atTop, _
  rw [Filter.eventually_atTop]
  refine ⟨max (max K₁ K₂) 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN₁2 : 2 ≤ N₁ N := hK₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hN₂2 : 2 ≤ N₂ N := hK₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN₁_pos : 0 < Real.log (N₁ N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁ N))
  have hlogN₂_pos : 0 < Real.log (N₂ N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₂ N))
  have hN₁_le : (N₁ N : ℝ) ≤ (N : ℝ) ^ t := Nat.floor_le (Real.rpow_nonneg hN_pos.le t)
  have hN₂_le : (N₂ N : ℝ) ≤ (N : ℝ) ^ s := Nat.floor_le (Real.rpow_nonneg hN_pos.le s)
  have hprod_N : N₁ N * N₂ N ≤ N := by
    have hreal : ((N₁ N * N₂ N : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc (N₁ N : ℝ) * (N₂ N : ℝ)
          ≤ (N : ℝ) ^ t * (N : ℝ) ^ s :=
            mul_le_mul hN₁_le hN₂_le (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le t)
        _ = (N : ℝ) ^ (t + s) := (Real.rpow_add hN_pos t s).symm
        _ = (N : ℝ) := by rw [hts, Real.rpow_one]
    exact_mod_cast hreal
  have hprod_m : ⌊(N₁ N : ℝ) ^ a⌋₊ * ⌊(N₂ N : ℝ) ^ c⌋₊ ≤ ⌊(N : ℝ) ^ (t * a + s * c)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    have h1 : (⌊(N₁ N : ℝ) ^ a⌋₊ : ℝ) ≤ (N : ℝ) ^ (t * a) := by
      calc (⌊(N₁ N : ℝ) ^ a⌋₊ : ℝ) ≤ (N₁ N : ℝ) ^ a := Nat.floor_le (Real.rpow_nonneg (by positivity) a)
        _ ≤ ((N : ℝ) ^ t) ^ a := Real.rpow_le_rpow (Nat.cast_nonneg _) hN₁_le ha
        _ = (N : ℝ) ^ (t * a) := (Real.rpow_mul hN_pos.le t a).symm
    have h2 : (⌊(N₂ N : ℝ) ^ c⌋₊ : ℝ) ≤ (N : ℝ) ^ (s * c) := by
      calc (⌊(N₂ N : ℝ) ^ c⌋₊ : ℝ) ≤ (N₂ N : ℝ) ^ c := Nat.floor_le (Real.rpow_nonneg (by positivity) c)
        _ ≤ ((N : ℝ) ^ s) ^ c := Real.rpow_le_rpow (Nat.cast_nonneg _) hN₂_le hc
        _ = (N : ℝ) ^ (s * c) := (Real.rpow_mul hN_pos.le s c).symm
    calc (⌊(N₁ N : ℝ) ^ a⌋₊ : ℝ) * (⌊(N₂ N : ℝ) ^ c⌋₊ : ℝ)
        ≤ (N : ℝ) ^ (t * a) * (N : ℝ) ^ (s * c) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (t * a + s * c) := (Real.rpow_add hN_pos _ _).symm
  have hU_mul : UVal (N₁ N) ⌊(N₁ N : ℝ) ^ a⌋₊ * UVal (N₂ N) ⌊(N₂ N : ℝ) ^ c⌋₊ ≤
      UVal N ⌊(N : ℝ) ^ (t * a + s * c)⌋₊ :=
    le_trans (UVal_supermul _ _ _ _) (le_trans (UVal_mono_left hprod_N) (UVal_mono_right hprod_m))
  have hU₁_pos : 0 < UVal (N₁ N) ⌊(N₁ N : ℝ) ^ a⌋₊ :=
    lt_of_lt_of_le zero_lt_one (one_le_UVal (by omega) (one_le_floor_rpow (by omega) ha))
  have hU₂_pos : 0 < UVal (N₂ N) ⌊(N₂ N : ℝ) ^ c⌋₊ :=
    lt_of_lt_of_le zero_lt_one (one_le_UVal (by omega) (one_le_floor_rpow (by omega) hc))
  have hlog_le : Real.log (UVal (N₁ N) ⌊(N₁ N : ℝ) ^ a⌋₊) + Real.log (UVal (N₂ N) ⌊(N₂ N : ℝ) ^ c⌋₊) ≤
      Real.log (UVal N ⌊(N : ℝ) ^ (t * a + s * c)⌋₊) := by
    rw [← Real.log_mul hU₁_pos.ne' hU₂_pos.ne']
    exact Real.log_le_log (mul_pos hU₁_pos hU₂_pos) hU_mul
  have hLHS_eq : (Real.log (N₁ N : ℝ) / Real.log (N : ℝ)) * f a (N₁ N) +
      (Real.log (N₂ N : ℝ) / Real.log (N : ℝ)) * f c (N₂ N) =
      (Real.log (UVal (N₁ N) ⌊(N₁ N : ℝ) ^ a⌋₊) + Real.log (UVal (N₂ N) ⌊(N₂ N : ℝ) ^ c⌋₊)) / Real.log (N : ℝ) := by
    dsimp only [f]
    field_simp [hlogN₁_pos.ne', hlogN₂_pos.ne', hlogN_pos.ne']
  dsimp only
  rw [hLHS_eq]
  exact div_le_div_of_nonneg_right hlog_le hlogN_pos.le

theorem bExp_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |bExp y - bExp x| ≤ |y - x| := by
  have hb0 : bExp 0 = 0 := by
    rw [bExp_eq_bU le_rfl]
    have hb := bU_bounds (a := 0) le_rfl
    linarith [min_le_right (1 : ℝ) 0]
  have hone : ∀ u v : ℝ, 0 ≤ u → u ≤ v → bExp v - bExp u ≤ v - u := by
    intro u v hu huv
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [hb0, sub_zero, sub_zero, bExp_eq_bU huv]
      exact le_trans (bU_bounds huv).2 (min_le_right 1 v)
    · have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
      have hconc := bExp_concaveOn.2 (by simp : (0 : ℝ) ∈ Set.Ici 0)
        (show v ∈ Set.Ici 0 from hv_pos.le)
        (show 0 ≤ 1 - u / v by rw [sub_nonneg, div_le_one hv_pos]; exact huv)
        (show 0 ≤ u / v from div_nonneg hu_pos.le hv_pos.le)
        (by ring)
      simp only [smul_eq_mul, hb0, mul_zero, zero_add] at hconc
      have hcomb : (u / v) * v = u := div_mul_cancel₀ u hv_pos.ne'
      rw [hcomb] at hconc
      have hbv_le_v : bExp v ≤ v := by
        rw [bExp_eq_bU hv_pos.le]
        exact le_trans (bU_bounds hv_pos.le).2 (min_le_right 1 v)
      have hdiff : bExp v - bExp u ≤ (1 - u / v) * bExp v := by linarith
      have hscale : (1 - u / v) * bExp v ≤ (1 - u / v) * v :=
        mul_le_mul_of_nonneg_left hbv_le_v (by rw [sub_nonneg, div_le_one hv_pos]; exact huv)
      have hprod : (1 - u / v) * v = v - u := by field_simp [hv_pos.ne']
      linarith
  rcases le_total x y with hxy | hyx
  · have hmono : 0 ≤ bExp y - bExp x := sub_nonneg.mpr (bExp_monotoneOn hx hy hxy)
    rw [abs_of_nonneg hmono, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hone x y hx hxy
  · have hmono : 0 ≤ bExp x - bExp y := sub_nonneg.mpr (bExp_monotoneOn hy hx hyx)
    rw [abs_sub_comm, abs_of_nonneg hmono, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hone y x hy hyx

theorem bExp_continuousOn : ContinuousOn bExp (Set.Ici (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε, hε, fun y hy hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact lt_of_le_of_lt (bExp_lipschitz hx hy) hdist

/-- **C3 (`bExp_exists_and_props`)**: limits, supremum characterization, monotonicity, bounds,
concavity, and continuity of `bExp` on `[0, ∞)`. -/
theorem bExp_exists_and_props {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun N : ℕ => Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log N)
      Filter.atTop (nhds (bExp a)) ∧
    Filter.Tendsto (fun N : ℕ => Real.log (sprVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log N)
      Filter.atTop (nhds (bExp a)) ∧
    bExp a = ⨆ n : {n : ℕ // 2 ≤ n}, Real.log (UVal n.1 ⌊(n.1 : ℝ) ^ a⌋₊) / Real.log n.1 ∧
    MonotoneOn bExp (Set.Ici (0 : ℝ)) ∧
    0 ≤ bExp a ∧
    bExp a ≤ min 1 a ∧
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) bExp ∧
    ContinuousOn bExp (Set.Ici (0 : ℝ)) := by
  refine ⟨?_, ?_, bExp_eq_bU ha, bExp_monotoneOn, ?_, ?_, bExp_concaveOn, bExp_continuousOn⟩
  · rw [bExp_eq_bU ha]; exact tendsto_log_UVal_bU ha
  · rw [bExp_eq_bU ha]; exact tendsto_log_sprVal_bU ha
  · rw [bExp_eq_bU ha]; exact (bU_bounds ha).1
  · rw [bExp_eq_bU ha]; exact (bU_bounds ha).2

/-! ## Section 5 (C4): Characterization and Bounds for `EExp` -/

private lemma EExp_term_le_two_thirds {a : ℝ} (ha : 0 ≤ a) :
    (1 + bExp a) / (2 + a) ≤ 2 / 3 := by
  have hden : (0 : ℝ) < 2 + a := by linarith
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
  have hb : bExp a ≤ min 1 a := (bExp_exists_and_props ha).2.2.2.2.2.1
  have hb1 : bExp a ≤ 1 := le_trans hb (min_le_left _ _)
  have hba : bExp a ≤ a := le_trans hb (min_le_right _ _)
  rcases le_total a 1 with h | h <;> linarith

private lemma bddAbove_EExp_range :
    BddAbove (Set.range (fun a : Set.Ici (0 : ℝ) => (1 + bExp a.1) / (2 + a.1))) := by
  refine ⟨2 / 3, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact EExp_term_le_two_thirds a.2

/-- Attainment of `EExp` on `[0, ∞)` (in fact on `[0, 2]`). -/
theorem EExp_attained :
    ∃ a ∈ Set.Ici (0 : ℝ), (1 + bExp a) / (2 + a) = EExp := by
  have hcont : ContinuousOn (fun a : ℝ => (1 + bExp a) / (2 + a)) (Set.Icc (0 : ℝ) 2) := by
    refine ContinuousOn.div (continuousOn_const.add (bExp_continuousOn.mono (fun x hx => hx.1)))
      (continuousOn_const.add continuousOn_id) fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := hx.1
    change (2 : ℝ) + x ≠ 0
    linarith
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hcont
  have hb0 : bExp 0 = 0 := by
    have h := (bExp_exists_and_props (a := 0) le_rfl)
    linarith [h.2.2.2.2.1, le_trans h.2.2.2.2.2.1 (min_le_right (1 : ℝ) 0)]
  have hmax_all : ∀ a : Set.Ici (0 : ℝ), (1 + bExp a.1) / (2 + a.1) ≤ (1 + bExp a₀) / (2 + a₀) := by
    intro ⟨a, ha⟩
    by_cases hle2 : a ≤ 2
    · exact ha₀_max ⟨ha, hle2⟩
    · have hgt2 : 2 < a := lt_of_not_ge hle2
      have hb1 : bExp a ≤ 1 := le_trans (bExp_exists_and_props ha).2.2.2.2.2.1 (min_le_left _ _)
      have hle_half : (1 + bExp a) / (2 + a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have h0_eq : (1 + bExp 0) / (2 + (0 : ℝ)) = 1 / 2 := by rw [hb0]; norm_num
      have h0_le : (1 + bExp 0) / (2 + (0 : ℝ)) ≤ (1 + bExp a₀) / (2 + a₀) :=
        ha₀_max ⟨le_rfl, by norm_num⟩
      linarith
  refine ⟨a₀, ha₀_mem.1, le_antisymm ?_ ?_⟩
  · exact le_ciSup bddAbove_EExp_range ⟨a₀, ha₀_mem.1⟩
  · exact ciSup_le hmax_all

/-- Explicit 3-cell, 2-step example: `UVal 3 2 ≥ 3 / 2`. -/
theorem three_halves_le_UVal_three_two : (3 : ℝ) / 2 ≤ UVal 3 2 := by
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  let w1 : Word 3 2 := ⟨[c1, c0], by simp⟩
  let w2 : Word 3 2 := ⟨[c1, c2], by simp⟩
  have hw12 : w1 ≠ w2 := by
    intro h
    have := congrArg (fun w : Word 3 2 => w.1) h
    simp [w1, w2, c0, c2] at this
  let P : WordLaw 3 2 :=
    { prob := fun w => if w = w1 then 1 / 2 else if w = w2 then 1 / 2 else 0
      nonneg := fun w => by split_ifs <;> norm_num
      sum_eq_one := by
        have h1 : ∑ w : Word 3 2, (if w = w1 then (1 / 2 : ℝ) else if w = w2 then 1 / 2 else 0) =
            ∑ w : Word 3 2, ((if w = w1 then (1 / 2 : ℝ) else 0) + (if w = w2 then 1 / 2 else 0)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h1 : w = w1
          · subst h1; simp [hw12]
          · simp [h1]
        rw [h1, Finset.sum_add_distrib]
        simp; norm_num }
  let h0 : NeWord 3 2 := ⟨[c1], by simp, by simp⟩
  let h1 : NeWord 3 2 := ⟨[c1, c0], by simp, by simp⟩
  let h2 : NeWord 3 2 := ⟨[c1, c2], by simp, by simp⟩
  have h01 : h0 ≠ h1 := by intro h; have := congrArg (fun x : NeWord 3 2 => x.1.length) h; simp [h0, h1] at this
  have h02 : h0 ≠ h2 := by intro h; have := congrArg (fun x : NeWord 3 2 => x.1.length) h; simp [h0, h2] at this
  have h12 : h1 ≠ h2 := by intro h; have := congrArg (fun x : NeWord 3 2 => x.1) h; simp [h1, h2, c0, c2] at this
  have hr0 : (1 / 2 : ℝ) ≤ rMass P h0 := by
    have hmem : w2 ∈ Finset.univ.filter (fun w : Word 3 2 => hasStrictRight h0 w) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[c2], by simp [w2, h0], ?_⟩⟩
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      show (1 : ℕ) < 2; omega
    calc (1 / 2 : ℝ) = P.prob w2 := by simp [P, hw12.symm]
      _ ≤ rMass P h0 := Finset.single_le_sum (fun w _ => P.nonneg w) hmem
  have hl0 : (1 / 2 : ℝ) ≤ lMass P h0 := by
    have hmem : w1 ∈ Finset.univ.filter (fun w : Word 3 2 => hasStrictLeft h0 w) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[c0], by simp [w1, h0], ?_⟩⟩
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      show (0 : ℕ) < 1; omega
    calc (1 / 2 : ℝ) = P.prob w1 := by simp [P]
      _ ≤ lMass P h0 := Finset.single_le_sum (fun w _ => P.nonneg w) hmem
  have hr1 : (1 / 2 : ℝ) ≤ rMass P h1 := by
    have hmem : w1 ∈ Finset.univ.filter (fun w : Word 3 2 => hasStrictRight h1 w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], by simp [w1, h1], by simp⟩⟩
    calc (1 / 2 : ℝ) = P.prob w1 := by simp [P]
      _ ≤ rMass P h1 := Finset.single_le_sum (fun w _ => P.nonneg w) hmem
  have hl1 : (1 / 2 : ℝ) ≤ lMass P h1 := by
    have hmem : w1 ∈ Finset.univ.filter (fun w : Word 3 2 => hasStrictLeft h1 w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], by simp [w1, h1], by simp⟩⟩
    calc (1 / 2 : ℝ) = P.prob w1 := by simp [P]
      _ ≤ lMass P h1 := Finset.single_le_sum (fun w _ => P.nonneg w) hmem
  have hr2 : (1 / 2 : ℝ) ≤ rMass P h2 := by
    have hmem : w2 ∈ Finset.univ.filter (fun w : Word 3 2 => hasStrictRight h2 w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], by simp [w2, h2], by simp⟩⟩
    calc (1 / 2 : ℝ) = P.prob w2 := by simp [P, hw12.symm]
      _ ≤ rMass P h2 := Finset.single_le_sum (fun w _ => P.nonneg w) hmem
  have hl2 : (1 / 2 : ℝ) ≤ lMass P h2 := by
    have hmem : w2 ∈ Finset.univ.filter (fun w : Word 3 2 => hasStrictLeft h2 w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], by simp [w2, h2], by simp⟩⟩
    calc (1 / 2 : ℝ) = P.prob w2 := by simp [P, hw12.symm]
      _ ≤ lMass P h2 := Finset.single_le_sum (fun w _ => P.nonneg w) hmem
  let S : Finset (NeWord 3 2) := {h0, h1, h2}
  have hS : (3 : ℝ) / 2 ≤ ∑ h ∈ S, min (rMass P h) (lMass P h) := by
    have hsum : ∑ h ∈ S, min (rMass P h) (lMass P h) =
        min (rMass P h0) (lMass P h0) + min (rMass P h1) (lMass P h1) + min (rMass P h2) (lMass P h2) := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      ring
    rw [hsum]
    have m0 : (1 / 2 : ℝ) ≤ min (rMass P h0) (lMass P h0) := le_min hr0 hl0
    have m1 : (1 / 2 : ℝ) ≤ min (rMass P h1) (lMass P h1) := le_min hr1 hl1
    have m2 : (1 / 2 : ℝ) ≤ min (rMass P h2) (lMass P h2) := le_min hr2 hl2
    linarith
  calc (3 : ℝ) / 2 ≤ ∑ h ∈ S, min (rMass P h) (lMass P h) := hS
    _ ≤ strictCount P :=
        Finset.sum_le_univ_sum_of_nonneg fun h => le_min (rMass_nonneg P h) (lMass_nonneg P h)
    _ ≤ UVal 3 2 := strictCount_le_UVal P

/-- **C4 (`EExp_eq_sup_and_bounds`, Eq. 3)**: attainment, `(n, m)`-supremum formula,
`13/25 < EExp ≤ 2/3`, and `UVal n m ≤ n^(2E-1) * m^E`. -/
theorem EExp_eq_sup_and_bounds :
    (∃ a ∈ Set.Ici (0 : ℝ), (1 + bExp a) / (2 + a) = EExp) ∧
    (EExp = ⨆ nm : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2},
      Real.log ((nm.1.1 : ℝ) * UVal nm.1.1 nm.1.2) / Real.log ((nm.1.1 : ℝ) ^ 2 * (nm.1.2 : ℝ))) ∧
    ((13 : ℝ) / 25 < EExp ∧ EExp ≤ 2 / 3) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → UVal n m ≤ (n : ℝ) ^ (2 * EExp - 1) * (m : ℝ) ^ EExp) := by
  let S_nm : ℝ := ⨆ nm : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2},
    Real.log ((nm.1.1 : ℝ) * UVal nm.1.1 nm.1.2) / Real.log ((nm.1.1 : ℝ) ^ 2 * (nm.1.2 : ℝ))
  have hterm_le_E : ∀ nm : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2},
      Real.log ((nm.1.1 : ℝ) * UVal nm.1.1 nm.1.2) / Real.log ((nm.1.1 : ℝ) ^ 2 * (nm.1.2 : ℝ)) ≤ EExp := by
    rintro ⟨⟨n, m⟩, hn, hm⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    let a : ℝ := Real.log (m : ℝ) / Real.log (n : ℝ)
    have ha : 0 ≤ a := div_nonneg hlogm_nn hlogn_pos.le
    have hrpow_m : (n : ℝ) ^ a = (m : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ hlogn_pos.ne', Real.exp_log hm_pos]
    have hfl_m : ⌊(n : ℝ) ^ a⌋₊ = m := by rw [hrpow_m]; exact Nat.floor_natCast m
    have hb_ge : Real.log (UVal n m) / Real.log (n : ℝ) ≤ bExp a := by
      rw [bExp_eq_bU ha]
      have h1 := le_ciSup (bddAbove_bU_range ha) ⟨n, hn⟩
      rwa [hfl_m] at h1
    have hU_pos : 0 < UVal n m := lt_of_lt_of_le zero_lt_one (one_le_UVal (by omega) hm)
    have hnum : Real.log ((n : ℝ) * UVal n m) = Real.log (n : ℝ) * (1 + Real.log (UVal n m) / Real.log (n : ℝ)) := by
      rw [Real.log_mul hn_pos.ne' hU_pos.ne']
      field_simp [hlogn_pos.ne']
    have hden : Real.log ((n : ℝ) ^ 2 * (m : ℝ)) = Real.log (n : ℝ) * (2 + a) := by
      rw [Real.log_mul (pow_ne_zero 2 hn_pos.ne') hm_pos.ne', Real.log_pow]
      push_cast
      dsimp only [a]
      field_simp [hlogn_pos.ne']
    rw [hnum, hden, mul_div_mul_left _ _ hlogn_pos.ne']
    calc (1 + Real.log (UVal n m) / Real.log (n : ℝ)) / (2 + a)
        ≤ (1 + bExp a) / (2 + a) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ EExp := le_ciSup bddAbove_EExp_range ⟨a, ha⟩
  have hbdd_nm : BddAbove (Set.range (fun nm : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2} =>
      Real.log ((nm.1.1 : ℝ) * UVal nm.1.1 nm.1.2) / Real.log ((nm.1.1 : ℝ) ^ 2 * (nm.1.2 : ℝ)))) := by
    refine ⟨EExp, ?_⟩
    rintro _ ⟨nm, rfl⟩
    exact hterm_le_E nm
  have hS_le_E : S_nm ≤ EExp := ciSup_le hterm_le_E
  have hE_le_S : EExp ≤ S_nm := by
    refine ciSup_le fun ⟨a, ha⟩ => ?_
    have hlim : Filter.Tendsto (fun N : ℕ => (1 + Real.log (UVal N ⌊(N : ℝ) ^ a⌋₊) / Real.log (N : ℝ)) / (2 + a))
        Filter.atTop (nhds ((1 + bExp a) / (2 + a))) := by
      have hU := (bExp_exists_and_props ha).1
      exact ((tendsto_const_nhds.add hU).div_const (2 + a))
    refine le_of_tendsto hlim ?_
    rw [Filter.eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    let m : ℕ := ⌊(N : ℝ) ^ a⌋₊
    have hm1 : 1 ≤ m := one_le_floor_rpow (by omega) ha
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hU_ge1 : 1 ≤ UVal N m := one_le_UVal (by omega) hm1
    have hU_pos : 0 < UVal N m := lt_of_lt_of_le zero_lt_one hU_ge1
    have ha0 : (0 : ℝ) ≤ a := ha
    have hnum_eq : (1 + Real.log (UVal N m) / Real.log (N : ℝ)) / (2 + a) =
        Real.log ((N : ℝ) * UVal N m) / ((2 + a) * Real.log (N : ℝ)) := by
      rw [Real.log_mul hN_pos.ne' hU_pos.ne']
      field_simp [hlogN_pos.ne', (by linarith : (2 : ℝ) + a ≠ 0)]
    have hden_pos : 0 < Real.log ((N : ℝ) ^ 2 * (m : ℝ)) := by
      refine Real.log_pos ?_
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    have hden_le : Real.log ((N : ℝ) ^ 2 * (m : ℝ)) ≤ (2 + a) * Real.log (N : ℝ) := by
      rw [Real.log_mul (pow_ne_zero 2 hN_pos.ne') hm_pos.ne', Real.log_pow]
      push_cast
      have hmlog : Real.log (m : ℝ) ≤ a * Real.log (N : ℝ) := by
        have h1 : Real.log (m : ℝ) ≤ Real.log ((N : ℝ) ^ a) :=
          Real.log_le_log hm_pos (Nat.floor_le (Real.rpow_nonneg hN_pos.le a))
        rwa [Real.log_rpow hN_pos] at h1
      linarith
    have hnum_nn : 0 ≤ Real.log ((N : ℝ) * UVal N m) := by
      refine Real.log_nonneg ?_
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    rw [hnum_eq]
    calc Real.log ((N : ℝ) * UVal N m) / ((2 + a) * Real.log (N : ℝ))
        ≤ Real.log ((N : ℝ) * UVal N m) / Real.log ((N : ℝ) ^ 2 * (m : ℝ)) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
      _ ≤ S_nm := le_ciSup hbdd_nm ⟨(N, m), hN, hm1⟩
  have hE_eq_S : EExp = S_nm := le_antisymm hE_le_S hS_le_E
  have hE_upper : EExp ≤ 2 / 3 := ciSup_le fun a => EExp_term_le_two_thirds a.2
  have hE_lower : (13 : ℝ) / 25 < EExp := by
    have h32 : Real.log ((3 : ℝ) * UVal 3 2) / Real.log ((3 : ℝ) ^ 2 * (2 : ℝ)) ≤ S_nm :=
      le_ciSup hbdd_nm ⟨(3, 2), by omega, by omega⟩
    rw [← hE_eq_S] at h32
    have hU32 := three_halves_le_UVal_three_two
    have hlog18_pos : 0 < Real.log (18 : ℝ) := Real.log_pos (by norm_num)
    have hratio : Real.log (9 / 2) / Real.log 18 ≤
        Real.log ((3 : ℝ) * UVal 3 2) / Real.log ((3 : ℝ) ^ 2 * (2 : ℝ)) := by
      have h18 : (3 : ℝ) ^ 2 * (2 : ℝ) = 18 := by norm_num
      rw [h18]
      refine div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by linarith)) hlog18_pos.le
    exact lt_of_lt_of_le thirteen_25_lt_log_ratio (le_trans hratio h32)
  have hpow_bound : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → UVal n m ≤ (n : ℝ) ^ (2 * EExp - 1) * (m : ℝ) ^ EExp := by
    intro n m hn hm
    by_cases hn1 : n = 1
    · subst hn1
      rw [UVal_one_left hm, Nat.cast_one, Real.one_rpow, one_mul]
      exact Real.one_le_rpow (by exact_mod_cast hm) (by linarith)
    · have hn2 : 2 ≤ n := by omega
      have hle := hterm_le_E ⟨(n, m), hn2, hm⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hU_pos : 0 < UVal n m := lt_of_lt_of_le zero_lt_one (one_le_UVal hn hm)
      have hden_pos : 0 < Real.log ((n : ℝ) ^ 2 * (m : ℝ)) := by
        refine Real.log_pos ?_
        have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hlog_le : Real.log ((n : ℝ) * UVal n m) ≤ EExp * Real.log ((n : ℝ) ^ 2 * (m : ℝ)) :=
        (div_le_iff₀ hden_pos).mp hle
      have hexp_le : (n : ℝ) * UVal n m ≤ ((n : ℝ) ^ 2 * (m : ℝ)) ^ EExp := by
        have h1 := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log (mul_pos hn_pos hU_pos)] at h1
        rw [Real.rpow_def_of_pos (mul_pos (pow_pos hn_pos 2) hm_pos)]
        simpa [mul_comm] using h1
      have hrhs : ((n : ℝ) ^ 2 * (m : ℝ)) ^ EExp = (n : ℝ) * ((n : ℝ) ^ (2 * EExp - 1) * (m : ℝ) ^ EExp) := by
        rw [Real.mul_rpow (pow_nonneg hn_pos.le 2) hm_pos.le]
        have hn2E : ((n : ℝ) ^ (2 : ℕ)) ^ EExp = (n : ℝ) * (n : ℝ) ^ (2 * EExp - 1) := by
          calc ((n : ℝ) ^ (2 : ℕ)) ^ EExp
              = (n : ℝ) ^ ((2 : ℝ) * EExp) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            _ = (n : ℝ) ^ (1 + (2 * EExp - 1)) := by congr 1; ring
            _ = (n : ℝ) * (n : ℝ) ^ (2 * EExp - 1) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
        rw [hn2E, mul_assoc]
      rw [hrhs] at hexp_le
      exact le_of_mul_le_mul_left hexp_le hn_pos
  exact ⟨EExp_attained, hE_eq_S, ⟨hE_lower, hE_upper⟩, hpow_bound⟩

/-! ## Section 6 (C5): Block Decomposition Bound on `strictCount` -/

/-- The `j`-th consecutive block of length at most `k` extracted from a word `w`. -/
private def blockWord {n m : ℕ} (k j : ℕ) (w : Word n m) : Word n k :=
  ⟨(w.1.drop (j * k)).take k, by simp [List.length_take]⟩

/-- Block index containing the last symbol of a nonempty prefix `h`. -/
private def blockIdx {n m : ℕ} (k : ℕ) (h : NeWord n m) : ℕ :=
  (h.1.length - 1) / k

/-- Nonempty remainder of `h` inside block `blockIdx k h`. -/
private def blockRem {n m : ℕ} (k : ℕ) (hk : 1 ≤ k) (h : NeWord n m) : NeWord n k :=
  ⟨h.1.drop (blockIdx k h * k),
    by
      rw [List.length_drop]
      have hdiv : k * ((h.1.length - 1) / k) + (h.1.length - 1) % k = h.1.length - 1 :=
        Nat.div_add_mod (h.1.length - 1) k
      have h1 : 1 ≤ h.1.length := h.2.1
      dsimp only [blockIdx]
      have hmul : ((h.1.length - 1) / k) * k ≤ h.1.length - 1 := by
        rw [Nat.mul_comm]; omega
      omega,
    by
      rw [List.length_drop]
      have hdiv : k * ((h.1.length - 1) / k) + (h.1.length - 1) % k = h.1.length - 1 :=
        Nat.div_add_mod (h.1.length - 1) k
      have hmod : (h.1.length - 1) % k < k := Nat.mod_lt _ (by omega)
      have h1 : 1 ≤ h.1.length := h.2.1
      dsimp only [blockIdx]
      have hmul : ((h.1.length - 1) / k) * k = k * ((h.1.length - 1) / k) := Nat.mul_comm _ _
      omega⟩

private lemma blockRem_lastSym {n m k : ℕ} (hk : 1 ≤ k) (h : NeWord n m) :
    lastSym (blockRem k hk h) = lastSym h := by
  have hne_rem : (blockRem k hk h).1 ≠ [] :=
    List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (blockRem k hk h).2.1)
  have hne_h : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
  have hsplit : h.1.take (blockIdx k h * k) ++ (blockRem k hk h).1 = h.1 :=
    List.take_append_drop _ h.1
  unfold lastSym
  have h1 : (h.1.take (blockIdx k h * k) ++ (blockRem k hk h).1).getLast
      (List.append_ne_nil_of_right_ne_nil _ hne_rem) = (blockRem k hk h).1.getLast hne_rem :=
    List.getLast_append_of_ne_nil _ hne_rem
  simpa [hsplit] using h1.symm

/-- **C5 (`block_strictCount_bound`)**: For `1 ≤ n`, `1 ≤ k`, and any `P : WordLaw n m`,
`strictCount P ≤ (1 + meanLen P / k) * UVal n k`. -/
theorem block_strictCount_bound {n m k : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k) (P : WordLaw n m) :
    strictCount P ≤ (1 + meanLen P / (k : ℝ)) * UVal n k := by
  let pBlk : ℕ → ℝ := fun j =>
    ∑ w ∈ Finset.univ.filter (fun w : Word n m => j * k < w.1.length), P.prob w
  have hpBlk_nn : ∀ j, 0 ≤ pBlk j := fun j => Finset.sum_nonneg fun w _ => P.nonneg w
  -- Step 1: Bound the contribution of prefixes in block `j` by `pBlk j * UVal n k`
  have hblk_bound : ∀ j ∈ Finset.range m,
      ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j),
        min (rMass P h) (lMass P h) ≤ pBlk j * UVal n k := by
    intro j hj
    rcases eq_or_lt_of_le (hpBlk_nn j) with hp0 | hp_pos
    · have hp0' : pBlk j = 0 := hp0.symm
      rw [hp0', zero_mul]
      have hall0 : ∀ w : Word n m, j * k < w.1.length → P.prob w = 0 := by
        intro w hw
        have hmem : w ∈ Finset.univ.filter (fun w : Word n m => j * k < w.1.length) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        have hle : P.prob w ≤ pBlk j := Finset.single_le_sum (fun w' _ => P.nonneg w') hmem
        linarith [P.nonneg w]
      have hzero : ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j),
          min (rMass P h) (lMass P h) = 0 := by
        refine Finset.sum_eq_zero fun h hh => ?_
        have hidx : blockIdx k h = j := (Finset.mem_filter.mp hh).2
        have hlen_gt : j * k < h.1.length := by
          have hdiv : k * ((h.1.length - 1) / k) + (h.1.length - 1) % k = h.1.length - 1 :=
            Nat.div_add_mod (h.1.length - 1) k
          have h1 : 1 ≤ h.1.length := h.2.1
          dsimp only [blockIdx] at hidx
          rw [← hidx, Nat.mul_comm]
          omega
        have hr0 : rMass P h = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, _⟩
          have hw_gt : j * k < w.1.length := by
            have := congrArg List.length hs; rw [List.length_append] at this; omega
          exact hall0 w hw_gt
        have hl0 : lMass P h = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, _⟩
          have hw_gt : j * k < w.1.length := by
            have := congrArg List.length hs; rw [List.length_append] at this; omega
          exact hall0 w hw_gt
        rw [hr0, hl0, min_self]
      rw [hzero]
    · -- Positive probability block: build conditional law `Q : WordLaw n k`
      let Q : WordLaw n k :=
        { prob := fun b =>
            (∑ w ∈ Finset.univ.filter (fun w : Word n m => j * k < w.1.length ∧ blockWord k j w = b),
              P.prob w) / pBlk j
          nonneg := fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => P.nonneg _) hp_pos.le
          sum_eq_one := by
            rw [← Finset.sum_div]
            have htot : ∑ b : Word n k,
                ∑ w ∈ Finset.univ.filter (fun w : Word n m => j * k < w.1.length ∧ blockWord k j w = b),
                  P.prob w = pBlk j := by
              have h1 : ∀ b : Word n k,
                  ∑ w ∈ Finset.univ.filter (fun w : Word n m => j * k < w.1.length ∧ blockWord k j w = b), P.prob w =
                  ∑ w ∈ Finset.univ.filter (fun w : Word n m => blockWord k j w = b),
                    (if j * k < w.1.length then P.prob w else 0) := by
                intro b
                rw [Finset.sum_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun w _ => by
                  by_cases h1 : j * k < w.1.length <;> by_cases h2 : blockWord k j w = b <;> simp [h1, h2]
              simp_rw [h1]
              have hf := sum_filter_eq_sum_fiber (blockWord k j)
                (fun w : Word n m => if j * k < w.1.length then P.prob w else 0) (fun _ => True)
              simp only [Finset.filter_true] at hf
              have h2 : ∑ b : Word n k, ∑ w ∈ Finset.univ.filter (fun w : Word n m => blockWord k j w = b),
                  (if j * k < w.1.length then P.prob w else 0) =
                  ∑ w : Word n m, if j * k < w.1.length then P.prob w else 0 := by
                convert hf
              rw [h2, ← Finset.sum_filter]
            rw [htot, div_self hp_pos.ne'] }
      -- Unified directional mass bound for fixed block remainder `b_pref : NeWord n k`
      have hdir : ∀ (isRight : Bool) (b_pref : NeWord n k),
          ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j ∧ blockRem k hk h = b_pref),
            (if isRight then rMass P h else lMass P h) ≤
          pBlk j * (if isRight then rMass Q b_pref else lMass Q b_pref) := by
        intro isRight b_pref
        let condW : NeWord n m → Word n m → Prop := fun h w =>
          if isRight then hasStrictRight h w else hasStrictLeft h w
        let condB : Word n k → Prop := fun b =>
          if isRight then hasStrictRight b_pref b else hasStrictLeft b_pref b
        have hRHS : pBlk j * (if isRight then rMass Q b_pref else lMass Q b_pref) =
            ∑ w ∈ Finset.univ.filter (fun w : Word n m => j * k < w.1.length ∧ condB (blockWord k j w)),
              P.prob w := by
          have hQ_eq : (if isRight then rMass Q b_pref else lMass Q b_pref) =
              ∑ b ∈ Finset.univ.filter condB, Q.prob b := by
            cases isRight <;> simp [condB, rMass, lMass]
          rw [hQ_eq]
          simp only [Q, ← Finset.sum_div, mul_div_cancel₀ _ hp_pos.ne']
          have h1 : ∀ b : Word n k,
              ∑ w ∈ Finset.univ.filter (fun w : Word n m => j * k < w.1.length ∧ blockWord k j w = b), P.prob w =
              ∑ w ∈ Finset.univ.filter (fun w : Word n m => blockWord k j w = b),
                (if j * k < w.1.length then P.prob w else 0) := by
            intro b
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => by
              by_cases h1 : j * k < w.1.length <;> by_cases h2 : blockWord k j w = b <;> simp [h1, h2]
          simp_rw [h1]
          have hf := sum_filter_eq_sum_fiber (blockWord k j)
            (fun w : Word n m => if j * k < w.1.length then P.prob w else 0) condB
          have h2 : ∑ b ∈ Finset.univ.filter condB,
              ∑ w ∈ Finset.univ.filter (fun w : Word n m => blockWord k j w = b),
                (if j * k < w.1.length then P.prob w else 0) =
              ∑ w ∈ Finset.univ.filter (fun w : Word n m => condB (blockWord k j w)),
                (if j * k < w.1.length then P.prob w else 0) := by
            convert hf
          rw [h2, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => by
            by_cases h1 : j * k < w.1.length <;> by_cases h2 : condB (blockWord k j w) <;> simp [h1, h2]
        rw [hRHS]
        -- Swap sums on LHS
        have hLHS : ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j ∧ blockRem k hk h = b_pref),
            (if isRight then rMass P h else lMass P h) =
            ∑ w : Word n m, P.prob w *
              ((Finset.univ.filter (fun h : NeWord n m =>
                blockIdx k h = j ∧ blockRem k hk h = b_pref ∧ condW h w)).card : ℝ) := by
          have h1 : ∀ h : NeWord n m,
              (if isRight then rMass P h else lMass P h) =
              ∑ w : Word n m, if condW h w then P.prob w else 0 := by
            intro h; cases isRight <;> simp [condW, rMass, lMass, Finset.sum_filter]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_filter]
          have hflt : (Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j ∧ blockRem k hk h = b_pref)).filter
              (fun h => condW h w) =
              Finset.univ.filter (fun h : NeWord n m =>
                blockIdx k h = j ∧ blockRem k hk h = b_pref ∧ condW h w) := by
            ext h; simp [and_assoc]
          rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hLHS, Finset.sum_filter]
        refine Finset.sum_le_sum fun w _ => ?_
        let Sw := Finset.univ.filter (fun h : NeWord n m =>
          blockIdx k h = j ∧ blockRem k hk h = b_pref ∧ condW h w)
        by_cases hne : Sw.Nonempty
        · obtain ⟨h₀, hh₀⟩ := hne
          rcases (Finset.mem_filter.mp hh₀).2 with ⟨hidx₀, hrem₀, hcond₀⟩
          have hdecomp : ∃ s : List (Fin n), w.1 = h₀.1 ++ s ∧
              ∀ x ∈ s, if isRight then lastSym h₀ < x else x < lastSym h₀ := by
            cases isRight
            · simp only [condW, Bool.false_eq_true, ↓reduceIte] at hcond₀ ⊢; exact hcond₀
            · simp only [condW, ↓reduceIte] at hcond₀ ⊢; exact hcond₀
          rcases hdecomp with ⟨s, hws, hs_ord⟩
          have hjk_lt_h₀ : j * k < h₀.1.length := by
            have hdiv : k * ((h₀.1.length - 1) / k) + (h₀.1.length - 1) % k = h₀.1.length - 1 :=
              Nat.div_add_mod (h₀.1.length - 1) k
            have h1 : 1 ≤ h₀.1.length := h₀.2.1
            dsimp only [blockIdx] at hidx₀
            rw [← hidx₀, Nat.mul_comm]; omega
          have hjk_lt_w : j * k < w.1.length := by
            have := congrArg List.length hws; rw [List.length_append] at this; omega
          have hblock_cond : condB (blockWord k j w) := by
            have hdrop_w : w.1.drop (j * k) = b_pref.1 ++ s := by
              have hdrop_h : h₀.1.drop (j * k) = b_pref.1 := by
                rw [← hrem₀]; simp [blockRem, hidx₀]
              rw [hws, List.drop_append_of_le_length (le_of_lt hjk_lt_h₀), hdrop_h]
            have htake_w : (blockWord k j w).1 = b_pref.1 ++ s.take (k - b_pref.1.length) := by
              dsimp only [blockWord]
              rw [hdrop_w, List.take_append, List.take_of_length_le b_pref.2.2]
            have hlast_eq : lastSym b_pref = lastSym h₀ := by
              rw [← hrem₀]; exact blockRem_lastSym hk h₀
            have hs_take : ∀ x ∈ s.take (k - b_pref.1.length),
                if isRight then lastSym b_pref < x else x < lastSym b_pref := by
              intro x hx
              rw [hlast_eq]
              exact hs_ord x (List.mem_of_mem_take hx)
            cases isRight <;> simp only [condB, Bool.false_eq_true, ↓reduceIte] at hs_take ⊢
            · exact ⟨s.take (k - b_pref.1.length), htake_w, hs_take⟩
            · exact ⟨s.take (k - b_pref.1.length), htake_w, hs_take⟩
          have hcard_le : Sw.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ => ?_
            have h_eq_w : ∀ h ∈ Sw, h.1 = w.1.take (j * k) ++ b_pref.1 := by
              intro h hh
              rcases (Finset.mem_filter.mp hh).2 with ⟨hidx, hrem, hcond⟩
              have hpref : h.1 <+: w.1 := by
                cases isRight <;> simp only [condW, Bool.false_eq_true, ↓reduceIte] at hcond
                · rcases hcond with ⟨t, ht, _⟩; exact ⟨t, ht.symm⟩
                · rcases hcond with ⟨t, ht, _⟩; exact ⟨t, ht.symm⟩
              have hjk_le : j * k ≤ h.1.length := by
                have hdiv : k * ((h.1.length - 1) / k) + (h.1.length - 1) % k = h.1.length - 1 :=
                  Nat.div_add_mod (h.1.length - 1) k
                have h1 : 1 ≤ h.1.length := h.2.1
                dsimp only [blockIdx] at hidx
                rw [← hidx, Nat.mul_comm]; omega
              have htake_eq : h.1.take (j * k) = w.1.take (j * k) := by
                rcases hpref with ⟨t, ht⟩
                rw [← ht, List.take_append_of_le_length hjk_le]
              have hdrop_eq : h.1.drop (j * k) = b_pref.1 := by
                rw [← hrem]; simp [blockRem, hidx]
              rw [← List.take_append_drop (j * k) h.1, htake_eq, hdrop_eq]
            exact Subtype.ext ((h_eq_w h₁ hh₁).trans (h_eq_w h₂ hh₂).symm)
          have hboth : j * k < w.1.length ∧ condB (blockWord k j w) := ⟨hjk_lt_w, hblock_cond⟩
          simp only [hboth]
          have hcard_r : (Sw.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
          calc P.prob w * (Sw.card : ℝ) ≤ P.prob w * 1 := mul_le_mul_of_nonneg_left hcard_r (P.nonneg w)
            _ = P.prob w := mul_one _
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          change P.prob w * (Sw.card : ℝ) ≤ _
          rw [hne, Finset.card_empty, Nat.cast_zero, mul_zero]
          split_ifs
          · exact P.nonneg w
          · exact le_rfl
      -- Group block-`j` prefixes by `blockRem k hk h : NeWord n k`
      have hgroup : ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j),
          min (rMass P h) (lMass P h) =
          ∑ b_pref : NeWord n k,
            ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j ∧ blockRem k hk h = b_pref),
              min (rMass P h) (lMass P h) := by
        have h1 : ∀ b_pref : NeWord n k,
            ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j ∧ blockRem k hk h = b_pref),
              min (rMass P h) (lMass P h) =
            ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockRem k hk h = b_pref),
              (if blockIdx k h = j then min (rMass P h) (lMass P h) else 0) := by
          intro b_pref
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => by
            by_cases h1 : blockIdx k h = j <;> by_cases h2 : blockRem k hk h = b_pref <;> simp [h1, h2]
        simp_rw [h1]
        have hf := sum_filter_eq_sum_fiber (blockRem k hk)
          (fun h : NeWord n m => if blockIdx k h = j then min (rMass P h) (lMass P h) else 0) (fun _ => True)
        simp only [Finset.filter_true] at hf
        have h2 : ∑ b_pref : NeWord n k,
            ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockRem k hk h = b_pref),
              (if blockIdx k h = j then min (rMass P h) (lMass P h) else 0) =
            ∑ h : NeWord n m, if blockIdx k h = j then min (rMass P h) (lMass P h) else 0 := by
          convert hf
        rw [h2, ← Finset.sum_filter]
      rw [hgroup]
      calc ∑ b_pref : NeWord n k,
            ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j ∧ blockRem k hk h = b_pref),
              min (rMass P h) (lMass P h)
          ≤ ∑ b_pref : NeWord n k,
              min (∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j ∧ blockRem k hk h = b_pref), rMass P h)
                  (∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j ∧ blockRem k hk h = b_pref), lMass P h) :=
            Finset.sum_le_sum fun b_pref _ => sum_min_le_min_sum _ _ _
        _ ≤ ∑ b_pref : NeWord n k, min (pBlk j * rMass Q b_pref) (pBlk j * lMass Q b_pref) :=
            Finset.sum_le_sum fun b_pref _ =>
              min_le_min (by simpa using hdir true b_pref) (by simpa using hdir false b_pref)
        _ = pBlk j * strictCount Q := by
            simp only [strictCount, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b_pref _ => (mul_min_of_nonneg _ _ hp_pos.le).symm
        _ ≤ pBlk j * UVal n k := mul_le_mul_of_nonneg_left (strictCount_le_UVal Q) hp_pos.le
  -- Step 2: Partition all `h : NeWord n m` across `j ∈ Finset.range m`
  have hpart_h : strictCount P =
      ∑ j ∈ Finset.range m,
        ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j),
          min (rMass P h) (lMass P h) := by
    have hlt_m : ∀ h : NeWord n m, blockIdx k h ∈ Finset.range m := fun h => by
      rw [Finset.mem_range]
      dsimp only [blockIdx]
      have h1 : (h.1.length - 1) / k ≤ h.1.length - 1 := Nat.div_le_self _ _
      have h2 : 1 ≤ h.1.length := h.2.1
      have h3 : h.1.length ≤ m := h.2.2
      omega
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range m)
      (g := blockIdx k) (fun h _ => hlt_m h) (fun h => min (rMass P h) (lMass P h))).symm
  -- Step 3: Bound `∑ j ∈ Finset.range m, pBlk j ≤ 1 + meanLen P / k`
  have hsum_pBlk : ∑ j ∈ Finset.range m, pBlk j ≤ 1 + meanLen P / (k : ℝ) := by
    have hswap : ∑ j ∈ Finset.range m, pBlk j =
        ∑ w : Word n m, P.prob w * (((Finset.range m).filter (fun j => j * k < w.1.length)).card : ℝ) := by
      have h1 : ∀ j ∈ Finset.range m,
          pBlk j = ∑ w : Word n m, if j * k < w.1.length then P.prob w else 0 := fun j _ =>
        Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap]
    have hcard_w : ∀ w : Word n m,
        (((Finset.range m).filter (fun j => j * k < w.1.length)).card : ℝ) ≤ 1 + (w.1.length : ℝ) / (k : ℝ) := by
      intro w
      by_cases hw0 : w.1.length = 0
      · have hemp : (Finset.range m).filter (fun j => j * k < w.1.length) = ∅ := by
          ext j; simp [hw0]
        rw [hemp, Finset.card_empty, Nat.cast_zero, hw0, Nat.cast_zero, zero_div, add_zero]
        norm_num
      · have hsub : (Finset.range m).filter (fun j => j * k < w.1.length) ⊆
            Finset.range ((w.1.length - 1) / k + 1) := by
          intro j hj
          have hlt : j * k < w.1.length := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_range]
          have hle1 : j * k ≤ w.1.length - 1 := by omega
          have hdiv_le : j ≤ (w.1.length - 1) / k := (Nat.le_div_iff_mul_le (by omega)).mpr hle1
          omega
        have hcle : ((Finset.range m).filter (fun j => j * k < w.1.length)).card ≤ (w.1.length - 1) / k + 1 :=
          le_trans (Finset.card_le_card hsub) (by simp)
        have hcle_r : (((Finset.range m).filter (fun j => j * k < w.1.length)).card : ℝ) ≤
            (((w.1.length - 1) / k : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hdiv_r : (((w.1.length - 1) / k : ℕ) : ℝ) ≤ (w.1.length : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          have hnat : ((w.1.length - 1) / k) * k ≤ w.1.length := by
            have := Nat.div_mul_le_self (w.1.length - 1) k; omega
          exact_mod_cast hnat
        linarith
    calc ∑ w : Word n m, P.prob w * (((Finset.range m).filter (fun j => j * k < w.1.length)).card : ℝ)
        ≤ ∑ w : Word n m, P.prob w * (1 + (w.1.length : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hcard_w w) (P.nonneg w)
      _ = (∑ w : Word n m, P.prob w) + (∑ w : Word n m, P.prob w * (w.1.length : ℝ)) / (k : ℝ) := by
          have hrew : ∀ w : Word n m, P.prob w * (1 + (w.1.length : ℝ) / (k : ℝ)) =
              P.prob w + (P.prob w * (w.1.length : ℝ)) / (k : ℝ) := fun w => by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_div]
      _ = 1 + meanLen P / (k : ℝ) := by rw [P.sum_eq_one]; rfl
  calc strictCount P
      = ∑ j ∈ Finset.range m,
          ∑ h ∈ Finset.univ.filter (fun h : NeWord n m => blockIdx k h = j),
            min (rMass P h) (lMass P h) := hpart_h
    _ ≤ ∑ j ∈ Finset.range m, pBlk j * UVal n k := Finset.sum_le_sum hblk_bound
    _ = (∑ j ∈ Finset.range m, pBlk j) * UVal n k := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + meanLen P / (k : ℝ)) * UVal n k :=
        mul_le_mul_of_nonneg_right hsum_pBlk (UVal_nonneg n k)

/-! ## Section 7 (C6): Geometric Count Bound (`geomCount P ≤ n^(2E-1) * (meanLen P)^E`) -/

/-- Reflection of a nonempty word under `Fin.rev`. -/
private def reflectNeWord {n m : ℕ} (h : NeWord n m) : NeWord n m :=
  ⟨h.1.map Fin.rev, by simpa using h.2.1, by simpa using h.2.2⟩

private lemma reflectNeWord_inv {n m : ℕ} (h : NeWord n m) :
    reflectNeWord (reflectNeWord h) = h := by
  apply Subtype.ext
  have hcomp : (Fin.rev (n := n) ∘ Fin.rev) = id := funext Fin.rev_rev
  simp [reflectNeWord, List.map_map, hcomp]

private lemma reflectWord_inv {n m : ℕ} (w : Word n m) :
    reflectWord (reflectWord w) = w := by
  apply Subtype.ext
  have hcomp : (Fin.rev (n := n) ∘ Fin.rev) = id := funext Fin.rev_rev
  simp [reflectWord, List.map_map, hcomp]

private def reflectWordEquiv (n m : ℕ) : Word n m ≃ Word n m where
  toFun := reflectWord
  invFun := reflectWord
  left_inv := reflectWord_inv
  right_inv := reflectWord_inv

private def reflectNeWordEquiv (n m : ℕ) : NeWord n m ≃ NeWord n m where
  toFun := reflectNeWord
  invFun := reflectNeWord
  left_inv := reflectNeWord_inv
  right_inv := reflectNeWord_inv

private lemma reflectNeWord_lastSym {n m : ℕ} (h : NeWord n m) :
    lastSym (reflectNeWord h) = (lastSym h).rev := by
  simp only [lastSym, reflectNeWord, List.getLast_map]

private lemma hasStrictRight_reflect_iff {n m : ℕ} (h : NeWord n m) (w : Word n m) :
    hasStrictRight (reflectNeWord h) (reflectWord w) ↔ hasStrictLeft h w := by
  constructor
  · rintro ⟨s, hw, hgt⟩
    refine ⟨s.map Fin.rev, ?_, ?_⟩
    · have h1 := congrArg (List.map Fin.rev) hw
      have hcomp : (Fin.rev (n := n) ∘ Fin.rev) = id := funext Fin.rev_rev
      simp only [reflectWord, reflectNeWord, List.map_append, List.map_map, hcomp, List.map_id] at h1
      exact h1
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hlt := hgt y hy
      rw [reflectNeWord_lastSym] at hlt
      exact Fin.rev_lt_rev.mp (by simpa using hlt)
  · rintro ⟨s, hw, hlt⟩
    refine ⟨s.map Fin.rev, ?_, ?_⟩
    · simp [reflectWord, reflectNeWord, hw, List.map_append]
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [reflectNeWord_lastSym]
      exact Fin.rev_lt_rev.mpr (hlt y hy)

private lemma hasStrictLeft_reflect_iff {n m : ℕ} (h : NeWord n m) (w : Word n m) :
    hasStrictLeft (reflectNeWord h) (reflectWord w) ↔ hasStrictRight h w := by
  have h1 := hasStrictRight_reflect_iff (reflectNeWord h) (reflectWord w)
  rw [reflectNeWord_inv, reflectWord_inv] at h1
  exact h1.symm

private lemma rMass_reflectLaw {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) :
    rMass (reflectLaw P) (reflectNeWord h) = lMass P h := by
  simp only [rMass, lMass, reflectLaw, Finset.sum_filter]
  rw [← Equiv.sum_comp (reflectWordEquiv n m)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [reflectWordEquiv, Equiv.coe_fn_mk, reflectWord_inv, hasStrictRight_reflect_iff]

private lemma lMass_reflectLaw {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) :
    lMass (reflectLaw P) (reflectNeWord h) = rMass P h := by
  simp only [rMass, lMass, reflectLaw, Finset.sum_filter]
  rw [← Equiv.sum_comp (reflectWordEquiv n m)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [reflectWordEquiv, Equiv.coe_fn_mk, reflectWord_inv, hasStrictLeft_reflect_iff]

private lemma meanLen_reflectLaw {n m : ℕ} (P : WordLaw n m) :
    meanLen (reflectLaw P) = meanLen P := by
  simp only [meanLen, reflectLaw]
  rw [← Equiv.sum_comp (reflectWordEquiv n m)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change P.prob (reflectWord (reflectWord w)) * ((reflectWord w).1.length : ℝ) = P.prob w * (w.1.length : ℝ)
  rw [reflectWord_inv]
  simp [reflectWord]

/-- Self-contained finite Cauchy–Schwarz inequality `(∑ f)^2 ≤ |s| * ∑ f^2`. -/
private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsq : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [hmid]; ring
  linarith

/-- Empirical type (multiplicity vector) of a `d`-tuple over `ι`. -/
private noncomputable def tupleType {ι : Type*} [Fintype ι] {d : ℕ} (t : Fin d → ι) : ι → Fin (d + 1) :=
  fun x => ⟨(Finset.univ.filter (fun i : Fin d => t i = x)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin d => t i = x)))⟩

private lemma prod_eq_prod_pow_tupleType {ι : Type*} [Fintype ι] {d : ℕ}
    (t : Fin d → ι) (f : ι → ℝ) :
    ∏ i : Fin d, f (t i) = ∏ x : ι, (f x) ^ (tupleType t x).1 := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := t) (fun _ _ => Finset.mem_univ _) (fun i => f (t i))]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin d => t i = x), f (t i) = f x := fun i hi => by
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  rfl

/-- **C6 (`geom_count_bound`, Eq. 4)**: For `1 ≤ n` and any `P : WordLaw n m`,
`geomCount P ≤ n ^ (2 * EExp - 1) * (meanLen P) ^ EExp`. -/
theorem geom_count_bound {n m : ℕ} (hn : 1 ≤ n) (P : WordLaw n m) :
    geomCount P ≤ (n : ℝ) ^ (2 * EExp - 1) * (meanLen P) ^ EExp := by
  have hE_bounds := EExp_eq_sup_and_bounds.2.2.1
  have hE_pos : 0 < EExp := by linarith
  have hE_le1 : EExp ≤ 1 := by linarith
  have h2E_ge0 : 0 ≤ 2 * EExp - 1 := by linarith
  have hpow_U := EExp_eq_sup_and_bounds.2.2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let μ : ℝ := meanLen P
  have hμ_nn : 0 ≤ μ := meanLen_nonneg P
  by_cases hμ1 : μ ≤ 1
  · -- Case 1: `μ ≤ 1`
    have hμ_le_pow : μ ≤ μ ^ EExp := by
      rcases eq_or_lt_of_le hμ_nn with h0 | hpos
      · rw [← h0, Real.zero_rpow hE_pos.ne']
      · calc μ = μ ^ (1 : ℝ) := (Real.rpow_one μ).symm
          _ ≤ μ ^ EExp := Real.rpow_le_rpow_of_exponent_ge hpos hμ1 hE_le1
    have hn_rpow_ge1 : 1 ≤ (n : ℝ) ^ (2 * EExp - 1) := Real.one_le_rpow hn_ge1 h2E_ge0
    calc geomCount P ≤ μ := geomCount_le_meanLen P
      _ ≤ μ ^ EExp := hμ_le_pow
      _ = 1 * μ ^ EExp := (one_mul _).symm
      _ ≤ (n : ℝ) ^ (2 * EExp - 1) * μ ^ EExp :=
          mul_le_mul_of_nonneg_right hn_rpow_ge1 (Real.rpow_nonneg hμ_nn EExp)
  · -- Case 2: `μ > 1`
    have hμ_gt1 : 1 < μ := lt_of_not_ge hμ1
    have hμ_pos : 0 < μ := lt_trans zero_lt_one hμ_gt1
    let B : ℝ := (n : ℝ) ^ (2 * EExp - 1) * μ ^ EExp
    have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hμ_pos _)
    let H : ℕ := Fintype.card (NeWord n m)
    -- For every `d ≥ 1`, establish `(geomCount P)^(2*d) ≤ (2 * 2^EExp * (d+1)^H) * B^(2*d)`
    have hbound_d : ∀ d : ℕ, 1 ≤ d →
        (geomCount P) ^ (2 * d) ≤ (2 * (2 : ℝ) ^ EExp * ((d + 1 : ℝ) ^ H)) * B ^ (2 * d) := by
      intro d hd
      let P_pow : WordLaw (n ^ d) (m ^ d) := substLawPow P d
      let R_pow : WordLaw (n ^ d) (m ^ d) := substLawPow (reflectLaw P) d
      let Q : WordLaw (n ^ d * n ^ d) (m ^ d * m ^ d) := substLaw2 P_pow R_pow
      -- Mean length of `Q` is `μ ^ (2 * d)`
      have hmeanQ : meanLen Q = μ ^ (2 * d) := by
        dsimp only [Q, P_pow, R_pow]
        rw [meanLen_substLaw2, meanLen_substLawPow, meanLen_substLawPow, meanLen_reflectLaw]
        rw [← pow_add, two_mul]
      -- MassDom of `R_pow` indexed by original `NeWord n m` tuples via `reflectNeWordEquiv`
      let refTuple : (Fin d → NeWord n m) ≃ (Fin d → NeWord n m) :=
        { toFun := fun s i => reflectNeWord (s i)
          invFun := fun s i => reflectNeWord (s i)
          left_inv := fun s => funext fun i => reflectNeWord_inv (s i)
          right_inv := fun s => funext fun i => reflectNeWord_inv (s i) }
      have hdomR : MassDom R_pow
          (fun s : Fin d → NeWord n m => ∏ i : Fin d, lMass P (s i))
          (fun s : Fin d → NeWord n m => ∏ i : Fin d, rMass P (s i)) := by
        have hre := (MassDom_substLawPow (reflectLaw P) d).reindex refTuple
        have hr_eq : (fun s : Fin d → NeWord n m => ∏ i : Fin d, rMass (reflectLaw P) (refTuple s i)) =
            (fun s => ∏ i : Fin d, lMass P (s i)) := by
          funext s
          exact Finset.prod_congr rfl fun i _ => rMass_reflectLaw P (s i)
        have hl_eq : (fun s : Fin d → NeWord n m => ∏ i : Fin d, lMass (reflectLaw P) (refTuple s i)) =
            (fun s => ∏ i : Fin d, rMass P (s i)) := by
          funext s
          exact Finset.prod_congr rfl fun i _ => lMass_reflectLaw P (s i)
        rwa [hr_eq, hl_eq] at hre
      have hdomQ := MassDom.comp_subst2
        (fun t => Finset.prod_nonneg fun i _ => rMass_nonneg P (t i))
        (fun t => Finset.prod_nonneg fun i _ => lMass_nonneg P (t i))
        (fun s => Finset.prod_nonneg fun i _ => lMass_nonneg P (s i))
        (fun s => Finset.prod_nonneg fun i _ => rMass_nonneg P (s i))
        (MassDom_substLawPow P d) hdomR
      have hQ_ge : ∑ t : Fin d → NeWord n m, ∑ s : Fin d → NeWord n m,
          min ((∏ i : Fin d, rMass P (t i)) * (∏ i : Fin d, lMass P (s i)))
              ((∏ i : Fin d, lMass P (t i)) * (∏ i : Fin d, rMass P (s i))) ≤ strictCount Q := by
        have h := hdomQ.strictCount_ge
        rwa [Fintype.sum_prod_type] at h
      -- Retain only pairs `(t, s)` with `tupleType t = tupleType s`
      let V := NeWord n m → Fin (d + 1)
      let gProd : (Fin d → NeWord n m) → ℝ := fun t => ∏ i : Fin d, Real.sqrt (rMass P (t i) * lMass P (t i))
      let z : V → ℝ := fun v => ∑ t ∈ Finset.univ.filter (fun t : Fin d → NeWord n m => tupleType t = v), gProd t
      have hsame_type : ∀ t s : Fin d → NeWord n m, tupleType t = tupleType s →
          min ((∏ i : Fin d, rMass P (t i)) * (∏ i : Fin d, lMass P (s i)))
              ((∏ i : Fin d, lMass P (t i)) * (∏ i : Fin d, rMass P (s i))) =
          gProd t * gProd s := by
        intro t s hts
        have hreq : ∏ i : Fin d, rMass P (t i) = ∏ i : Fin d, rMass P (s i) := by
          rw [prod_eq_prod_pow_tupleType t (rMass P), prod_eq_prod_pow_tupleType s (rMass P), hts]
        have hleq : ∏ i : Fin d, lMass P (t i) = ∏ i : Fin d, lMass P (s i) := by
          rw [prod_eq_prod_pow_tupleType t (lMass P), prod_eq_prod_pow_tupleType s (lMass P), hts]
        rw [hreq, hleq, mul_comm (∏ i, lMass P (s i)), min_self]
        have hg_sq : ∀ u : Fin d → NeWord n m, (gProd u) ^ 2 = (∏ i : Fin d, rMass P (u i)) * (∏ i : Fin d, lMass P (u i)) := by
          intro u
          dsimp only [gProd]
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact Real.sq_sqrt (mul_nonneg (rMass_nonneg P (u i)) (lMass_nonneg P (u i)))
        have hgt_eq : gProd t = gProd s := by
          dsimp only [gProd]
          rw [prod_eq_prod_pow_tupleType t (fun h => Real.sqrt (rMass P h * lMass P h)),
              prod_eq_prod_pow_tupleType s (fun h => Real.sqrt (rMass P h * lMass P h)), hts]
        rw [hgt_eq, ← sq, hg_sq s]
      have hsum_z_sq : ∑ v : V, (z v) ^ 2 ≤ strictCount Q := by
        refine le_trans ?_ hQ_ge
        have hdiag : ∑ v : V, (z v) ^ 2 =
            ∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin d → NeWord n m => tupleType t = v),
              ∑ s ∈ Finset.univ.filter (fun s : Fin d → NeWord n m => tupleType s = v),
                min ((∏ i : Fin d, rMass P (t i)) * (∏ i : Fin d, lMass P (s i)))
                    ((∏ i : Fin d, lMass P (t i)) * (∏ i : Fin d, rMass P (s i))) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hts : tupleType t = tupleType s :=
            (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hs).2.symm
          exact (hsame_type t s hts).symm
        rw [hdiag]
        have hle_t : ∀ v : V,
            ∑ t ∈ Finset.univ.filter (fun t : Fin d → NeWord n m => tupleType t = v),
              ∑ s ∈ Finset.univ.filter (fun s : Fin d → NeWord n m => tupleType s = v),
                min ((∏ i : Fin d, rMass P (t i)) * (∏ i : Fin d, lMass P (s i)))
                    ((∏ i : Fin d, lMass P (t i)) * (∏ i : Fin d, rMass P (s i))) ≤
            ∑ t ∈ Finset.univ.filter (fun t : Fin d → NeWord n m => tupleType t = v),
              ∑ s : Fin d → NeWord n m,
                min ((∏ i : Fin d, rMass P (t i)) * (∏ i : Fin d, lMass P (s i)))
                    ((∏ i : Fin d, lMass P (t i)) * (∏ i : Fin d, rMass P (s i))) := by
          intro v
          refine Finset.sum_le_sum fun t _ => Finset.sum_le_univ_sum_of_nonneg fun s => ?_
          exact le_min
            (mul_nonneg (Finset.prod_nonneg fun i _ => rMass_nonneg P _) (Finset.prod_nonneg fun i _ => lMass_nonneg P _))
            (mul_nonneg (Finset.prod_nonneg fun i _ => lMass_nonneg P _) (Finset.prod_nonneg fun i _ => rMass_nonneg P _))
        calc ∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin d → NeWord n m => tupleType t = v),
                ∑ s ∈ Finset.univ.filter (fun s : Fin d → NeWord n m => tupleType s = v),
                  min ((∏ i : Fin d, rMass P (t i)) * (∏ i : Fin d, lMass P (s i)))
                      ((∏ i : Fin d, lMass P (t i)) * (∏ i : Fin d, rMass P (s i)))
            ≤ ∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin d → NeWord n m => tupleType t = v),
                ∑ s : Fin d → NeWord n m,
                  min ((∏ i : Fin d, rMass P (t i)) * (∏ i : Fin d, lMass P (s i)))
                      ((∏ i : Fin d, lMass P (t i)) * (∏ i : Fin d, rMass P (s i))) :=
              Finset.sum_le_sum fun v _ => hle_t v
          _ = ∑ t : Fin d → NeWord n m, ∑ s : Fin d → NeWord n m,
                min ((∏ i : Fin d, rMass P (t i)) * (∏ i : Fin d, lMass P (s i)))
                    ((∏ i : Fin d, lMass P (t i)) * (∏ i : Fin d, rMass P (s i))) :=
              Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := tupleType) (fun _ _ => Finset.mem_univ _) _
      -- Compute `∑ v : V, z v = (geomCount P) ^ d`
      have hsum_z : ∑ v : V, z v = (geomCount P) ^ d := by
        have h1 : ∑ v : V, z v = ∑ t : Fin d → NeWord n m, gProd t :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := tupleType) (fun _ _ => Finset.mem_univ _) gProd
        rw [h1]
        dsimp only [gProd, geomCount]
        rw [← Fintype.prod_sum (fun (_ : Fin d) (h : NeWord n m) => Real.sqrt (rMass P h * lMass P h))]
        simp
      -- Cauchy-Schwarz
      have hcs : (geomCount P) ^ (2 * d) ≤ ((d + 1 : ℝ) ^ H) * strictCount Q := by
        have hsq := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset V) z
        rw [hsum_z, ← pow_mul, mul_comm d 2] at hsq
        have hcardV : ((Finset.univ : Finset V).card : ℝ) = (d + 1 : ℝ) ^ H := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast; rfl
        rw [hcardV] at hsq
        exact le_trans hsq (mul_le_mul_of_nonneg_left hsum_z_sq (by positivity))
      -- Upper bound `strictCount Q` via C5 with `k = ⌈μ ^ (2 * d)⌉₊` and C4
      let k : ℕ := ⌈μ ^ (2 * d)⌉₊
      have hμ2d_gt1 : 1 < μ ^ (2 * d) := one_lt_pow₀ hμ_gt1 (by omega)
      have hk_ge1 : 1 ≤ k := by
        have h1 : (1 : ℝ) < (k : ℝ) := lt_of_lt_of_le hμ2d_gt1 (Nat.le_ceil _)
        exact_mod_cast le_of_lt h1
      have hk_ge_μ : μ ^ (2 * d) ≤ (k : ℝ) := Nat.le_ceil _
      have hk_le_2μ : (k : ℝ) ≤ 2 * μ ^ (2 * d) := by
        have h1 : (k : ℝ) < μ ^ (2 * d) + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hnd_ge1 : 1 ≤ n ^ d * n ^ d := by
        have h1 : 1 ≤ n ^ d := Nat.one_le_pow d n hn
        exact Nat.mul_pos h1 h1
      have hQ_blk := block_strictCount_bound hnd_ge1 hk_ge1 Q
      have hfactor_le2 : 1 + meanLen Q / (k : ℝ) ≤ 2 := by
        rw [hmeanQ]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hdiv : μ ^ (2 * d) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge_μ
        linarith
      have hU_le := hpow_U (n ^ d * n ^ d) k hnd_ge1 hk_ge1
      have hQ_upper : strictCount Q ≤ 2 * (2 : ℝ) ^ EExp * B ^ (2 * d) := by
        have hnd_eq : ((n ^ d * n ^ d : ℕ) : ℝ) = (n : ℝ) ^ (2 * d) := by
          push_cast; rw [← pow_add, two_mul]
        have hn_rpow : ((n ^ d * n ^ d : ℕ) : ℝ) ^ (2 * EExp - 1) = ((n : ℝ) ^ (2 * EExp - 1)) ^ (2 * d) := by
          rw [hnd_eq, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm,
            Real.rpow_mul hn_pos.le, Real.rpow_natCast]
        have hk_rpow : (k : ℝ) ^ EExp ≤ (2 : ℝ) ^ EExp * (μ ^ EExp) ^ (2 * d) := by
          calc (k : ℝ) ^ EExp ≤ (2 * μ ^ (2 * d)) ^ EExp :=
                Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le_2μ hE_pos.le
            _ = (2 : ℝ) ^ EExp * (μ ^ (2 * d)) ^ EExp :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ = (2 : ℝ) ^ EExp * (μ ^ EExp) ^ (2 * d) := by
                congr 1
                rw [← Real.rpow_natCast, ← Real.rpow_mul hμ_pos.le, mul_comm,
                  Real.rpow_mul hμ_pos.le, Real.rpow_natCast]
        calc strictCount Q
            ≤ (1 + meanLen Q / (k : ℝ)) * UVal (n ^ d * n ^ d) k := hQ_blk
          _ ≤ 2 * UVal (n ^ d * n ^ d) k := mul_le_mul_of_nonneg_right hfactor_le2 (UVal_nonneg _ _)
          _ ≤ 2 * (((n ^ d * n ^ d : ℕ) : ℝ) ^ (2 * EExp - 1) * (k : ℝ) ^ EExp) :=
              mul_le_mul_of_nonneg_left hU_le (by norm_num)
          _ ≤ 2 * (((n : ℝ) ^ (2 * EExp - 1)) ^ (2 * d) * ((2 : ℝ) ^ EExp * (μ ^ EExp) ^ (2 * d))) := by
              rw [hn_rpow]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hk_rpow (by positivity)) (by norm_num)
          _ = 2 * (2 : ℝ) ^ EExp * B ^ (2 * d) := by
              dsimp only [B]
              rw [mul_pow]; ring
      calc (geomCount P) ^ (2 * d)
          ≤ ((d + 1 : ℝ) ^ H) * strictCount Q := hcs
        _ ≤ ((d + 1 : ℝ) ^ H) * (2 * (2 : ℝ) ^ EExp * B ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left hQ_upper (by positivity)
        _ = (2 * (2 : ℝ) ^ EExp * ((d + 1 : ℝ) ^ H)) * B ^ (2 * d) := by ring
    -- Conclude `geomCount P ≤ B` by taking logs as `d → ∞`
    by_contra hgt
    push Not at hgt
    let r : ℝ := geomCount P / B
    have hr_gt1 : 1 < r := (one_lt_div hB_pos).mpr hgt
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
    let C : ℝ := 2 * (2 : ℝ) ^ EExp
    have hC_pos : 0 < C := by positivity
    let M : ℝ := ((H : ℝ) + 1) / Real.log r
    have hM_pos : 0 < M := div_pos (by positivity) hlogr_pos
    have hHM : (H : ℝ) / M < Real.log r := by
      dsimp only [M]
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (H : ℝ) + 1)]
      nlinarith
    have hfor_d : ∀ d : ℕ, 1 ≤ d →
        (d : ℝ) * Real.log r ≤ Real.log C + (H : ℝ) * (1 / M + Real.log M) := by
      intro d hd
      have hbd := hbound_d d hd
      have hr_pow : r ^ (2 * d) ≤ C * ((d + 1 : ℝ) ^ H) := by
        dsimp only [r, C]
        rw [div_pow, div_le_iff₀ (pow_pos hB_pos (2 * d))]
        exact hbd
      have hlog_ineq : Real.log (r ^ (2 * d)) ≤ Real.log (C * ((d + 1 : ℝ) ^ H)) :=
        Real.log_le_log (pow_pos (lt_trans zero_lt_one hr_gt1) (2 * d)) hr_pow
      rw [Real.log_pow, Real.log_mul hC_pos.ne' (by positivity), Real.log_pow] at hlog_ineq
      push_cast at hlog_ineq
      have hlog_d1 : Real.log ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) / M + Real.log M := by
        have hpos : 0 < ((d : ℝ) + 1) / M := div_pos (by positivity) hM_pos
        have h1 := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) hM_pos.ne'] at h1
        linarith
      have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      have hstep1 : 2 * (d : ℝ) * Real.log r ≤ Real.log C + (H : ℝ) * (((d : ℝ) + 1) / M + Real.log M) := by
        have := mul_le_mul_of_nonneg_left hlog_d1 hH_nn
        linarith
      have hstep2 : (H : ℝ) * ((d : ℝ) / M) ≤ (d : ℝ) * Real.log r := by
        have : (H : ℝ) * ((d : ℝ) / M) = (d : ℝ) * ((H : ℝ) / M) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hHM.le (Nat.cast_nonneg d)
      have hsplit : (H : ℝ) * (((d : ℝ) + 1) / M + Real.log M) =
          (H : ℝ) * ((d : ℝ) / M) + (H : ℝ) * (1 / M + Real.log M) := by ring
      linarith
    let K : ℝ := Real.log C + (H : ℝ) * (1 / M + Real.log M)
    let d₀ : ℕ := max 1 (⌈K / Real.log r⌉₊ + 1)
    have hd₀_ge1 : 1 ≤ d₀ := le_max_left _ _
    have hd₀_gt : K / Real.log r < (d₀ : ℝ) := by
      have h1 : K / Real.log r ≤ (⌈K / Real.log r⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈K / Real.log r⌉₊ + 1 : ℕ) ≤ d₀ := le_max_right _ _
      have h2' : (⌈K / Real.log r⌉₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast h2
      linarith
    have hmul_gt : K < (d₀ : ℝ) * Real.log r := (div_lt_iff₀ hlogr_pos).mp hd₀_gt
    linarith [hfor_d d₀ hd₀_ge1]

end CalibLean
