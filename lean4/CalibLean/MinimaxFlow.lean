import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite Minimax, Bipartite Max-Flow = Min-Cut, and Numerical Constants

Purely finite combinatorial and real-analytic infrastructure with ZERO `MeasureTheory` imports:
1. `finite_minimax` and `finite_maximin` via quadratic excess minimization on the compact simplex.
2. `bipartite_flow_le_cut` and `bipartite_max_flow_min_cut` via compactness + residual reachability.
3. Exact numerical inequalities for the calibration exponent and explicit constants.
-/

open scoped Classical BigOperators

namespace CalibLean

/-! ## 1. Simplex and Finite Minimax -/

private lemma max_zero_add_sq_le (x d : ℝ) :
    (max 0 (x + d)) ^ 2 ≤ (max 0 x + d) ^ 2 := by
  by_cases h : 0 ≤ x + d
  · rw [max_eq_right h]
    have hle : x + d ≤ max 0 x + d := by linarith [le_max_right 0 x]
    nlinarith
  · rw [max_eq_left (le_of_not_ge h)]
    nlinarith

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h12 : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := Continuous.add h1 h2
    simpa only [Finset.sum_insert ha] using h12

private lemma max_zero_mul_self (x : ℝ) :
    max 0 x * x = (max 0 x) ^ 2 := by
  by_cases h : 0 ≤ x
  · rw [max_eq_right h, sq]
  · rw [max_eq_left (le_of_not_ge h)]; ring

/-- Finite zero-sum minimax theorem (loss form).
If for every probability distribution `q` on `β`, some pure action `i : α` achieves
expected loss at most `v`, then there is a mixed strategy `p` on `α` achieving
loss at most `v` against every `j : β`. -/
theorem finite_minimax {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (A : α → β → ℝ) (v : ℝ)
    (h : ∀ q : β → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 → ∃ i : α, ∑ j, A i j * q j ≤ v) :
    ∃ p : α → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ∀ j : β, ∑ i, p i * A i j ≤ v := by
  let S : Set (α → ℝ) := { p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 }
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { p : α → ℝ | ∀ i, 0 ≤ p i } := by
      have : { p : α → ℝ | ∀ i, 0 ≤ p i } = ⋂ i : α, { p : α → ℝ | 0 ≤ p i } := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { p : α → ℝ | ∑ i, p i = 1 } :=
      isClosed_eq (continuous_sum_finset _ _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : α => Set.Icc (0 : ℝ) 1 := by
    intro p ⟨hnn, hsum⟩ i _
    refine ⟨hnn i, ?_⟩
    calc p i ≤ ∑ k : α, p k := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
      _ = 1 := hsum
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ : α => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    let i₀ : α := Classical.arbitrary α
    refine ⟨fun i => if i = i₀ then 1 else 0, fun i => ?_, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · simp
  let Φ : (α → ℝ) → ℝ := fun p => ∑ j : β, (max 0 ((∑ i : α, p i * A i j) - v)) ^ 2
  have hΦ_cont : Continuous Φ := by
    apply continuous_sum_finset
    intro j _
    apply Continuous.pow
    apply Continuous.max continuous_const
    apply Continuous.sub _ continuous_const
    apply continuous_sum_finset
    intro i _
    exact (continuous_apply i).mul continuous_const
  obtain ⟨p, hpS, hpMin⟩ := hS_compact.exists_isMinOn hS_nonempty hΦ_cont.continuousOn
  refine ⟨p, hpS.1, hpS.2, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  let x : β → ℝ := fun j => (∑ i : α, p i * A i j) - v
  let e : β → ℝ := fun j => max 0 (x j)
  have he_nn : ∀ j, 0 ≤ e j := fun j => le_max_left 0 (x j)
  have he_j₀ : 0 < e j₀ := lt_max_of_lt_right (sub_pos.mpr hj₀)
  have hZ_pos : 0 < ∑ j : β, e j :=
    lt_of_lt_of_le he_j₀ (Finset.single_le_sum (fun j _ => he_nn j) (Finset.mem_univ j₀))
  have hΦ_pos : 0 < Φ p := by
    have h0 : 0 < (e j₀) ^ 2 := sq_pos_of_pos he_j₀
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (Finset.mem_univ j₀))
  let Z : ℝ := ∑ j : β, e j
  let q : β → ℝ := fun j => e j / Z
  have hq : (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 := by
    refine ⟨fun j => div_nonneg (he_nn j) hZ_pos.le, ?_⟩
    simp only [q, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ_pos.ne'
  obtain ⟨i₀, hi₀⟩ := h q hq
  have hi₀' : ∑ j : β, e j * (A i₀ j - v) ≤ 0 := by
    have hmul : (∑ j : β, A i₀ j * q j) * Z ≤ v * Z :=
      mul_le_mul_of_nonneg_right hi₀ hZ_pos.le
    have h1 : (∑ j : β, A i₀ j * q j) * Z = ∑ j : β, e j * A i₀ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [q]
      rw [mul_div_assoc', div_mul_cancel₀ _ hZ_pos.ne', mul_comm]
    have h2 : v * Z = ∑ j : β, e j * v := by
      rw [mul_comm, Finset.sum_mul]
    have hsub : ∑ j : β, e j * (A i₀ j - v) = (∑ j : β, e j * A i₀ j) - ∑ j : β, e j * v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  let d : β → ℝ := fun j => A i₀ j - ∑ i : α, p i * A i j
  have hD1_le : ∑ j : β, e j * d j ≤ -Φ p := by
    have hdecomp : ∑ j : β, e j * d j =
        (∑ j : β, e j * (A i₀ j - v)) - ∑ j : β, (e j) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : e j * x j = (e j) ^ 2 := max_zero_mul_self (x j)
      have hdx : d j = (A i₀ j - v) - x j := by dsimp only [d, x]; ring
      rw [hdx, mul_sub, hsq]
    have hΦ_eq : Φ p = ∑ j : β, (e j) ^ 2 := rfl
    linarith
  let D1 : ℝ := ∑ j : β, e j * d j
  let D2 : ℝ := ∑ j : β, (d j) ^ 2
  have hD1_neg : D1 < 0 := lt_of_le_of_lt hD1_le (neg_lt_zero.mpr hΦ_pos)
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg fun j _ => sq_nonneg (d j)
  let t : ℝ := min 1 ((-D1) / (D2 + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hD1_neg) (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  let pt : α → ℝ := fun i => (1 - t) * p i + t * (if i = i₀ then 1 else 0)
  have hptS : pt ∈ S := by
    refine ⟨fun i => ?_, ?_⟩
    · have h1 : 0 ≤ (1 - t) * p i := mul_nonneg (by linarith) (hpS.1 i)
      have h2 : 0 ≤ t * (if i = i₀ then (1 : ℝ) else 0) := by
        split_ifs <;> nlinarith
      linarith
    · simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hpS.2, mul_one]
      have : ∑ i : α, (if i = i₀ then (1 : ℝ) else 0) = 1 := by simp
      rw [this]; ring
  have hmin : Φ p ≤ Φ pt := hpMin hptS
  have hpt_val : ∀ j : β, (∑ i : α, pt i * A i j) - v = x j + t * d j := by
    intro j
    have hsum : ∑ i : α, pt i * A i j = (1 - t) * (∑ i : α, p i * A i j) + t * A i₀ j := by
      calc ∑ i : α, pt i * A i j
          = ∑ i : α, ((1 - t) * (p i * A i j) + t * ((if i = i₀ then (1 : ℝ) else 0) * A i j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [pt]; ring
        _ = (1 - t) * (∑ i : α, p i * A i j) +
            t * (∑ i : α, (if i = i₀ then (1 : ℝ) else 0) * A i j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 - t) * (∑ i : α, p i * A i j) + t * A i₀ j := by
            simp
    rw [hsum]
    dsimp only [x, d]
    ring
  have hΦ_pt_le : Φ pt ≤ Φ p + 2 * t * D1 + t ^ 2 * D2 := by
    calc Φ pt
        = ∑ j : β, (max 0 (x j + t * d j)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => by rw [hpt_val j]
      _ ≤ ∑ j : β, (e j + t * d j) ^ 2 :=
          Finset.sum_le_sum fun j _ => max_zero_add_sq_le (x j) (t * d j)
      _ = ∑ j : β, ((e j) ^ 2 + 2 * t * (e j * d j) + t ^ 2 * (d j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = Φ p + 2 * t * D1 + t ^ 2 * D2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Φ, e, x, D1, D2]
  have ht_D2 : t * D2 ≤ -D1 := by
    have ht_le : t ≤ (-D1) / (D2 + 1) := min_le_right _ _
    have hmul : t * (D2 + 1) ≤ -D1 := (le_div_iff₀ (by linarith : 0 < D2 + 1)).mp ht_le
    nlinarith
  have hquad_neg : 2 * t * D1 + t ^ 2 * D2 < 0 := by
    have : 2 * t * D1 + t ^ 2 * D2 = t * (2 * D1 + t * D2) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg ht_pos (by linarith)
  linarith

/-- Finite zero-sum maximin theorem (reward dual of `finite_minimax`).
If for every mixed strategy `p` on `α`, some `j : β` achieves payoff at least `v`,
then there is a mixed strategy `q` on `β` achieving payoff at least `v` against every `i : α`. -/
theorem finite_maximin {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (A : α → β → ℝ) (v : ℝ)
    (h : ∀ p : α → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 → ∃ j : β, v ≤ ∑ i, p i * A i j) :
    ∃ q : β → ℝ, (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧ ∀ i : α, v ≤ ∑ j, A i j * q j := by
  have h' : ∀ p : α → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 →
      ∃ j : β, ∑ i, (-A i j) * p i ≤ -v := by
    intro p hp
    obtain ⟨j, hj⟩ := h p hp
    refine ⟨j, ?_⟩
    have : ∑ i : α, (-A i j) * p i = -(∑ i : α, p i * A i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  obtain ⟨q, hq_nn, hq_sum, hq_bound⟩ := finite_minimax (fun j i => -A i j) (-v) h'
  refine ⟨q, hq_nn, hq_sum, fun i => ?_⟩
  have hi := hq_bound i
  have : ∑ j : β, q j * (-A i j) = -(∑ j : β, A i j * q j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-! ## 2. Finite Bipartite Max-Flow = Min-Cut -/

/-- A valid flow on a finite bipartite graph `(U, V, E)` with vertex capacities `cU, cV`. -/
structure IsBipartiteFlow {U V : Type*} [Fintype U] [Fintype V]
    (E : U → V → Prop) (cU : U → ℝ) (cV : V → ℝ) (a : U → V → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ a u v
  support : ∀ u v, ¬ E u v → a u v = 0
  capU : ∀ u, ∑ v, a u v ≤ cU u
  capV : ∀ v, ∑ u, a u v ≤ cV v

/-- An edge-covering bipartite vertex cut `(CU, CV)` covering every edge `E u v`. -/
def IsBipartiteCut {U V : Type*} (E : U → V → Prop) (CU : Finset U) (CV : Finset V) : Prop :=
  ∀ u v, E u v → u ∈ CU ∨ v ∈ CV

/-- Weak duality for bipartite flow and edge-covering vertex cut. -/
theorem bipartite_flow_le_cut {U V : Type*} [Fintype U] [Fintype V]
    {E : U → V → Prop} {cU : U → ℝ} {cV : V → ℝ}
    {a : U → V → ℝ} (ha : IsBipartiteFlow E cU cV a)
    {CU : Finset U} {CV : Finset V} (hC : IsBipartiteCut E CU CV) :
    ∑ u : U, ∑ v : V, a u v ≤ ∑ u ∈ CU, cU u + ∑ v ∈ CV, cV v := by
  have hsplit : ∑ u : U, ∑ v : V, a u v =
      ∑ u ∈ CU, ∑ v : V, a u v + ∑ u ∈ CUᶜ, ∑ v : V, a u v := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have h1 : ∑ u ∈ CU, ∑ v : V, a u v ≤ ∑ u ∈ CU, cU u :=
    Finset.sum_le_sum fun u _ => ha.capU u
  have h2 : ∑ u ∈ CUᶜ, ∑ v : V, a u v ≤ ∑ v ∈ CV, cV v := by
    have hrestrict : ∑ u ∈ CUᶜ, ∑ v : V, a u v = ∑ u ∈ CUᶜ, ∑ v ∈ CV, a u v := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_compl] at hu
      symm
      refine Finset.sum_subset (Finset.subset_univ CV) fun v _ hv => ?_
      have hne : ¬ E u v := fun he => (hC u v he).elim hu hv
      exact ha.support u v hne
    rw [hrestrict, Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ u ∈ CUᶜ, a u v
        ≤ ∑ u : U, a u v :=
          Finset.sum_le_univ_sum_of_nonneg fun u => ha.nonneg u v
      _ ≤ cV v := ha.capV v
  linarith

/-- Alternating residual reachability from unsaturated `U`-vertices in a bipartite flow network. -/
private inductive ResidualReach {U V : Type*} [Fintype U] [Fintype V]
    (E : U → V → Prop) (cU : U → ℝ) (a : U → V → ℝ) : U ⊕ V → Prop
  | start (u : U) (hu : ∑ v, a u v < cU u) : ResidualReach E cU a (Sum.inl u)
  | fwd (u : U) (v : V) (h : ResidualReach E cU a (Sum.inl u)) (he : E u v) :
      ResidualReach E cU a (Sum.inr v)
  | bwd (u : U) (v : V) (h : ResidualReach E cU a (Sum.inr v)) (ha : 0 < a u v) :
      ResidualReach E cU a (Sum.inl u)

/-- Every node reachable in the residual graph admits a unit augmenting perturbation `δ`. -/
private lemma residualReach_exists_aug {U V : Type*} [Fintype U] [Fintype V]
    {E : U → V → Prop} {cU : U → ℝ} {cV : V → ℝ} {a : U → V → ℝ}
    (ha : IsBipartiteFlow E cU cV a) {x : U ⊕ V} (hx : ResidualReach E cU a x) :
    ∃ (u₀ : U) (δ : U → V → ℝ),
      (∑ v, a u₀ v < cU u₀) ∧
      (∀ u' v', ¬ E u' v' → δ u' v' = 0) ∧
      (∀ u' v', δ u' v' < 0 → 0 < a u' v') ∧
      match x with
      | Sum.inl u =>
          (∀ u', ∑ v', δ u' v' = (if u' = u₀ then 1 else 0) - (if u' = u then 1 else 0)) ∧
          (∀ v', ∑ u', δ u' v' = 0)
      | Sum.inr v =>
          (∀ u', ∑ v', δ u' v' = (if u' = u₀ then 1 else 0)) ∧
          (∀ v', ∑ u', δ u' v' = (if v' = v then 1 else 0)) := by
  induction hx with
  | start u hu =>
    refine ⟨u, fun _ _ => 0, hu, fun _ _ _ => rfl, fun _ _ h => (lt_irrefl _ h).elim, ?_, ?_⟩
    · intro u'; simp
    · intro v'; simp
  | fwd u v _ he ih =>
    obtain ⟨u₀, δ, hu₀, hsupp, hneg, hrow, hcol⟩ := ih
    refine ⟨u₀, fun u' v' => δ u' v' + if u' = u ∧ v' = v then 1 else 0, hu₀, ?_, ?_, ?_, ?_⟩
    · intro u' v' hne
      have hpair : ¬ (u' = u ∧ v' = v) := by
        rintro ⟨rfl, rfl⟩; exact hne he
      simp [hsupp u' v' hne, hpair]
    · intro u' v' hlt
      have hadd : (0 : ℝ) ≤ if u' = u ∧ v' = v then 1 else 0 := by split_ifs <;> norm_num
      exact hneg u' v' (by linarith)
    · intro u'
      rw [Finset.sum_add_distrib, hrow u']
      have hsum : ∑ v' : V, (if u' = u ∧ v' = v then (1 : ℝ) else 0) = if u' = u then 1 else 0 := by
        by_cases h : u' = u <;> simp [h]
      rw [hsum]; ring
    · intro v'
      rw [Finset.sum_add_distrib, hcol v']
      have hsum : ∑ u' : U, (if u' = u ∧ v' = v then (1 : ℝ) else 0) = if v' = v then 1 else 0 := by
        by_cases h : v' = v <;> simp [h]
      rw [hsum, zero_add]
  | bwd u v _ hauv ih =>
    obtain ⟨u₀, δ, hu₀, hsupp, hneg, hrow, hcol⟩ := ih
    refine ⟨u₀, fun u' v' => δ u' v' - if u' = u ∧ v' = v then 1 else 0, hu₀, ?_, ?_, ?_, ?_⟩
    · intro u' v' hne
      have hpair : ¬ (u' = u ∧ v' = v) := by
        rintro ⟨rfl, rfl⟩
        linarith [ha.support u' v' hne]
      simp [hsupp u' v' hne, hpair]
    · intro u' v' hlt
      by_cases hpair : u' = u ∧ v' = v
      · rcases hpair with ⟨rfl, rfl⟩; exact hauv
      · simp only [hpair, ↓reduceIte, sub_zero] at hlt
        exact hneg u' v' hlt
    · intro u'
      rw [Finset.sum_sub_distrib, hrow u']
      have hsum : ∑ v' : V, (if u' = u ∧ v' = v then (1 : ℝ) else 0) = if u' = u then 1 else 0 := by
        by_cases h : u' = u <;> simp [h]
      rw [hsum]
    · intro v'
      rw [Finset.sum_sub_distrib, hcol v']
      have hsum : ∑ u' : U, (if u' = u ∧ v' = v then (1 : ℝ) else 0) = if v' = v then 1 else 0 := by
        by_cases h : v' = v <;> simp [h]
      rw [hsum, sub_self]

private lemma exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε ≤ f x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ε, hε, hle⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min ε (f a), lt_min hε hfa, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hle x hxs)

/-- Strong duality: finite bipartite max-flow equals min-cut for arbitrary nonnegative real
capacities. -/
theorem bipartite_max_flow_min_cut {U V : Type*} [Fintype U] [Fintype V]
    (E : U → V → Prop) [DecidableRel E]
    (cU : U → ℝ) (cV : V → ℝ)
    (hcU : ∀ u, 0 ≤ cU u) (hcV : ∀ v, 0 ≤ cV v) :
    ∃ (a : U → V → ℝ) (CU : Finset U) (CV : Finset V),
      IsBipartiteFlow E cU cV a ∧
      IsBipartiteCut E CU CV ∧
      ∑ u : U, ∑ v : V, a u v = ∑ u ∈ CU, cU u + ∑ v ∈ CV, cV v := by
  let F : Set (U → V → ℝ) := { a | IsBipartiteFlow E cU cV a }
  have hF_closed : IsClosed F := by
    have h1 : IsClosed { a : U → V → ℝ | ∀ u v, 0 ≤ a u v } := by
      have : { a : U → V → ℝ | ∀ u v, 0 ≤ a u v } =
          ⋂ u : U, ⋂ v : V, { a : U → V → ℝ | 0 ≤ a u v } := by
        ext a; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le continuous_const ((continuous_apply v).comp (continuous_apply u))
    have h2 : IsClosed { a : U → V → ℝ | ∀ u v, ¬ E u v → a u v = 0 } := by
      have : { a : U → V → ℝ | ∀ u v, ¬ E u v → a u v = 0 } =
          ⋂ u : U, ⋂ v : V, ⋂ _ : ¬ E u v, { a : U → V → ℝ | a u v = 0 } := by
        ext a; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply v).comp (continuous_apply u)) continuous_const
    have h3 : IsClosed { a : U → V → ℝ | ∀ u, ∑ v, a u v ≤ cU u } := by
      have : { a : U → V → ℝ | ∀ u, ∑ v, a u v ≤ cU u } =
          ⋂ u : U, { a : U → V → ℝ | ∑ v, a u v ≤ cU u } := by
        ext a; simp
      rw [this]
      exact isClosed_iInter fun u =>
        isClosed_le (continuous_sum_finset _ _ fun v _ =>
          (continuous_apply v).comp (continuous_apply u)) continuous_const
    have h4 : IsClosed { a : U → V → ℝ | ∀ v, ∑ u, a u v ≤ cV v } := by
      have : { a : U → V → ℝ | ∀ v, ∑ u, a u v ≤ cV v } =
          ⋂ v : V, { a : U → V → ℝ | ∑ u, a u v ≤ cV v } := by
        ext a; simp
      rw [this]
      exact isClosed_iInter fun v =>
        isClosed_le (continuous_sum_finset _ _ fun u _ =>
          (continuous_apply v).comp (continuous_apply u)) continuous_const
    have hEq : F = { a | ∀ u v, 0 ≤ a u v } ∩ { a | ∀ u v, ¬ E u v → a u v = 0 } ∩
        { a | ∀ u, ∑ v, a u v ≤ cU u } ∩ { a | ∀ v, ∑ u, a u v ≤ cV v } := by
      ext a
      constructor
      · intro ha; exact ⟨⟨⟨ha.nonneg, ha.support⟩, ha.capU⟩, ha.capV⟩
      · rintro ⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩; exact ⟨h1', h2', h3', h4'⟩
    rw [hEq]
    exact ((h1.inter h2).inter h3).inter h4
  have hF_sub : F ⊆ Set.pi Set.univ fun u : U => Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) (cU u) := by
    intro a ha u _ v _
    refine ⟨ha.nonneg u v, ?_⟩
    calc a u v ≤ ∑ v' : V, a u v' :=
          Finset.single_le_sum (fun v' _ => ha.nonneg u v') (Finset.mem_univ v)
      _ ≤ cU u := ha.capU u
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ : U => isCompact_univ_pi fun _ : V => isCompact_Icc).of_isClosed_subset
      hF_closed hF_sub
  have hF_nonempty : F.Nonempty := by
    refine ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, ?_⟩⟩
    · intro u; simpa using hcU u
    · intro v; simpa using hcV v
  let val : (U → V → ℝ) → ℝ := fun a => ∑ u : U, ∑ v : V, a u v
  have hval_cont : Continuous val :=
    continuous_sum_finset _ _ fun u _ =>
      continuous_sum_finset _ _ fun v _ =>
        (continuous_apply v).comp (continuous_apply u)
  obtain ⟨a, haF, haMax⟩ := hF_compact.exists_isMaxOn hF_nonempty hval_cont.continuousOn
  have ha : IsBipartiteFlow E cU cV a := haF
  -- No reachable `v : V` can be unsaturated
  have hV_sat : ∀ v : V, ResidualReach E cU a (Sum.inr v) → ∑ u : U, a u v = cV v := by
    intro v hv
    by_contra hne
    have hv_lt : ∑ u : U, a u v < cV v := lt_of_le_of_ne (ha.capV v) hne
    obtain ⟨u₀, δ, hu₀, hsupp, hneg, hrow, hcol⟩ := residualReach_exists_aug ha hv
    let f : U × V → ℝ := fun p => if δ p.1 p.2 < 0 then a p.1 p.2 / (-δ p.1 p.2) else 1
    have hf_pos : ∀ p ∈ (Finset.univ : Finset (U × V)), 0 < f p := by
      intro p _
      dsimp only [f]
      split_ifs with hlt
      · exact div_pos (hneg p.1 p.2 hlt) (neg_pos.mpr hlt)
      · exact zero_lt_one
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := exists_pos_le_finset Finset.univ f hf_pos
    let ε : ℝ := min ε₀ (min (cU u₀ - ∑ v', a u₀ v') (cV v - ∑ u', a u' v))
    have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min (sub_pos.mpr hu₀) (sub_pos.mpr hv_lt))
    let a' : U → V → ℝ := fun u' v' => a u' v' + ε * δ u' v'
    have ha' : IsBipartiteFlow E cU cV a' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u' v'
        by_cases hlt : δ u' v' < 0
        · have hle : ε ≤ a u' v' / (-δ u' v') := by
            have h1 : ε ≤ ε₀ := min_le_left _ _
            have h2 : ε₀ ≤ f (u', v') := hε₀_le (u', v') (Finset.mem_univ _)
            have h3 : f (u', v') = a u' v' / (-δ u' v') := by simp [f, hlt]
            linarith
          have hmul : ε * (-δ u' v') ≤ a u' v' := (le_div_iff₀ (neg_pos.mpr hlt)).mp hle
          dsimp only [a']; linarith
        · have hge : 0 ≤ δ u' v' := le_of_not_gt hlt
          have := ha.nonneg u' v'
          dsimp only [a']; nlinarith
      · intro u' v' hne'
        simp [a', ha.support u' v' hne', hsupp u' v' hne']
      · intro u'
        have hsum : ∑ v', a' u' v' = (∑ v', a u' v') + ε * (if u' = u₀ then 1 else 0) := by
          simp only [a', Finset.sum_add_distrib, ← Finset.mul_sum, hrow u']
        rw [hsum]
        by_cases hu' : u' = u₀
        · rw [hu']
          have hle : ε ≤ cU u₀ - ∑ v', a u₀ v' :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          simp only [↓reduceIte, mul_one]; linarith
        · simp only [hu', ↓reduceIte, mul_zero, add_zero]; exact ha.capU u'
      · intro v'
        have hsum : ∑ u', a' u' v' = (∑ u', a u' v') + ε * (if v' = v then 1 else 0) := by
          simp only [a', Finset.sum_add_distrib, ← Finset.mul_sum, hcol v']
        rw [hsum]
        by_cases hv' : v' = v
        · rw [hv']
          have hle : ε ≤ cV v - ∑ u', a u' v :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          simp only [↓reduceIte, mul_one]; linarith
        · simp only [hv', ↓reduceIte, mul_zero, add_zero]; exact ha.capV v'
    have hval' : val a' = val a + ε := by
      dsimp only [val, a']
      have : ∑ u', ∑ v', (a u' v' + ε * δ u' v') =
          (∑ u', ∑ v', a u' v') + ε * ∑ u', ∑ v', δ u' v' := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [this]
      have hδsum : ∑ u' : U, ∑ v' : V, δ u' v' = 1 := by
        simp only [hrow]
        simp
      rw [hδsum, mul_one]
    have hmax : val a' ≤ val a := haMax ha'
    linarith
  -- Define the minimum cut from residual reachability
  let CU : Finset U := Finset.univ.filter fun u => ¬ ResidualReach E cU a (Sum.inl u)
  let CV : Finset V := Finset.univ.filter fun v => ResidualReach E cU a (Sum.inr v)
  have hCut : IsBipartiteCut E CU CV := by
    intro u v he
    by_cases hu : ResidualReach E cU a (Sum.inl u)
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, ResidualReach.fwd u v hu he⟩
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hCU_sat : ∀ u ∈ CU, ∑ v : V, a u v = cU u := by
    intro u hu
    have hnr : ¬ ResidualReach E cU a (Sum.inl u) := (Finset.mem_filter.mp hu).2
    have hge : cU u ≤ ∑ v : V, a u v := by
      by_contra hlt
      exact hnr (ResidualReach.start u (lt_of_not_ge hlt))
    exact le_antisymm (ha.capU u) hge
  have hCV_sat : ∀ v ∈ CV, ∑ u : U, a u v = cV v := by
    intro v hv
    exact hV_sat v (Finset.mem_filter.mp hv).2
  have hzero_cross : ∀ u ∈ CU, ∀ v ∈ CV, a u v = 0 := by
    intro u hu v hv
    have hnr : ¬ ResidualReach E cU a (Sum.inl u) := (Finset.mem_filter.mp hu).2
    have hr : ResidualReach E cU a (Sum.inr v) := (Finset.mem_filter.mp hv).2
    have hle : a u v ≤ 0 := by
      by_contra hpos
      exact hnr (ResidualReach.bwd u v hr (lt_of_not_ge hpos))
    exact le_antisymm hle (ha.nonneg u v)
  refine ⟨a, CU, CV, ha, hCut, ?_⟩
  have hsplit : ∑ u : U, ∑ v : V, a u v =
      ∑ u ∈ CU, ∑ v : V, a u v + ∑ u ∈ CUᶜ, ∑ v : V, a u v := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have hpart1 : ∑ u ∈ CU, ∑ v : V, a u v = ∑ u ∈ CU, cU u :=
    Finset.sum_congr rfl fun u hu => hCU_sat u hu
  have hpart2 : ∑ u ∈ CUᶜ, ∑ v : V, a u v = ∑ v ∈ CV, cV v := by
    have hrestrict : ∑ u ∈ CUᶜ, ∑ v : V, a u v = ∑ u ∈ CUᶜ, ∑ v ∈ CV, a u v := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_compl] at hu
      symm
      refine Finset.sum_subset (Finset.subset_univ CV) fun v _ hv => ?_
      exact ha.support u v fun he => (hCut u v he).elim hu hv
    rw [hrestrict, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hsplit_v : ∑ u : U, a u v = ∑ u ∈ CU, a u v + ∑ u ∈ CUᶜ, a u v := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hCU_zero : ∑ u ∈ CU, a u v = 0 :=
      Finset.sum_eq_zero fun u hu => hzero_cross u hu v hv
    linarith [hCV_sat v hv]
  rw [hpart1, hpart2]

/-! ## 3. Exact Rational / Real Constant Lemmas -/

/-- `(13 : ℝ) / 25 < log (9 / 2) / log 18`, following from `18^13 < (9/2)^25` (i.e. `2^38 < 3^24`). -/
theorem thirteen_25_lt_log_ratio : (13 : ℝ) / 25 < Real.log (9 / 2) / Real.log 18 := by
  have hlog18_pos : 0 < Real.log 18 := Real.log_pos (by norm_num)
  have hpow : (18 : ℝ) ^ (13 : ℕ) < (9 / 2 : ℝ) ^ (25 : ℕ) := by norm_num
  have hlog : Real.log ((18 : ℝ) ^ (13 : ℕ)) < Real.log ((9 / 2 : ℝ) ^ (25 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 25) hlog18_pos]
  linarith

/-- Whenever `13 / 25 < E`, the flow constant `C_* = 1 + (1 - 2^{-(E - 1/2)})⁻¹` is at most `101`. -/
theorem C_star_le_101 {E : ℝ} (hE : (13 : ℝ) / 25 < E) :
    1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹ ≤ 101 := by
  have hexp : -(E - 1 / 2) < -(1 / 50 : ℝ) := by linarith
  have h1 : (2 : ℝ) ^ (-(E - 1 / 2)) < (2 : ℝ) ^ (-(1 / 50 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have h2 : (2 : ℝ) ^ (-(1 / 50 : ℝ)) ≤ 99 / 100 := by
    have hpow_eq : ((2 : ℝ) ^ (-(1 / 50 : ℝ))) ^ (50 : ℕ) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hpow_le : ((2 : ℝ) ^ (-(1 / 50 : ℝ))) ^ (50 : ℕ) ≤ (99 / 100 : ℝ) ^ (50 : ℕ) := by
      rw [hpow_eq]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (50 : ℕ) ≠ 0) (by norm_num) hpow_le
  have hlt : (2 : ℝ) ^ (-(E - 1 / 2)) < 99 / 100 := lt_of_lt_of_le h1 h2
  have hden : (1 : ℝ) / 100 ≤ 1 - (2 : ℝ) ^ (-(E - 1 / 2)) := by linarith
  have hinv : (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹ ≤ 100 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- `512 * 2^(5/2) < 4096`. -/
theorem split_const_lt_4096 : (512 : ℝ) * (2 : ℝ) ^ ((5 : ℝ) / 2) < 4096 := by
  have h : (2 : ℝ) ^ ((5 : ℝ) / 2) < (2 : ℝ) ^ (3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  linarith

/-- `9938918 < 2^24`. -/
theorem upper_const_lt_two_pow_24 : (9938918 : ℝ) < (2 : ℝ) ^ 24 := by
  norm_num

end CalibLean
