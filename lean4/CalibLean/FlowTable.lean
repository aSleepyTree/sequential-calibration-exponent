import CalibLean.WordBase
import CalibLean.MinimaxFlow
import CalibLean.FlowCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Deterministic Prefix Table via Bipartite Min-Cut and Finite Minimax (Lemma 8)

The prefix-table argument of Section 4 has three steps:
1. `FlowTableAction` (`plus`, `minus`, `down`), `SuffixDir` (`right`, `left`), and exact prefix-table
   loss `tableLoss`.
2. `expected_tableLoss_le_two_H`: fixed-law bipartite max-flow = min-cut dual combined with
   Lemma 7 (`flow_bound_from_geom`, `flow_bound_from_geom_right`) giving expected loss `≤ 2 * H_B`.
3. `deterministic_prefix_table`: finite zero-sum minimax (`finite_minimax`) followed by
   plurality rounding (`≥ 1/3` marginal probability) yielding a single deterministic table
   `τ* : NeWord n T → FlowTableAction` with `tableLoss B τ* s ≤ 6 * H_B` for every `s : Word n T`.

Uses no direct `MeasureTheory` imports.
-/

open scoped Classical BigOperators

namespace CalibLean

/-! ## 1. Table Actions, Suffix Directions, and Prefix-Table Loss -/

/-- Three actions available at each nonempty prefix in Lemma 8: `+`, `-`, and `↓`. -/
inductive FlowTableAction
  | plus   -- '+'
  | minus  -- '-'
  | down   -- '↓'
  deriving DecidableEq

instance : Fintype FlowTableAction where
  elems := {.plus, .minus, .down}
  complete a := by cases a <;> simp

instance : Nonempty FlowTableAction := ⟨.plus⟩

/-- Weak suffix direction `d ∈ {R, L}`. -/
inductive SuffixDir
  | right  -- R (weak right suffix)
  | left   -- L (weak left suffix)
  deriving DecidableEq

instance : Fintype SuffixDir where
  elems := {.right, .left}
  complete d := by cases d <;> simp

/-- Weak suffix predicate indexed by direction `d ∈ {R, L}`. -/
def hasWeakDir {n m : ℕ} (d : SuffixDir) (h : NeWord n m) (s : Word n m) : Prop :=
  match d with
  | .right => hasWeakRight h s
  | .left => hasWeakLeft h s

/-- Exact prefix-table loss `W(τ, s)` from Section 4:
- `1 / n` for each nonempty prefix `h` with `τ h = .plus` and `hasWeakRight h s`,
- `1 / n` for each nonempty prefix `h` with `τ h = .minus` and `hasWeakLeft h s`,
- `B * n` for each `(c, d) ∈ Fin n × {R, L}` for which some nonempty prefix `h` ending at `c`
  has `τ h = .down` and weak suffix `d` in `s`. -/
noncomputable def tableLoss {n T : ℕ} (B : ℕ) (τ : NeWord n T → FlowTableAction) (s : Word n T) : ℝ :=
  (((Finset.univ.filter fun h : NeWord n T => τ h = .plus ∧ hasWeakRight h s).card : ℝ) +
   ((Finset.univ.filter fun h : NeWord n T => τ h = .minus ∧ hasWeakLeft h s).card : ℝ)) / (n : ℝ) +
  (B : ℝ) * (n : ℝ) *
    ∑ c : Fin n,
      ((if ∃ h : NeWord n T, lastSym h = c ∧ τ h = .down ∧ hasWeakRight h s then (1 : ℝ) else 0) +
       (if ∃ h : NeWord n T, lastSym h = c ∧ τ h = .down ∧ hasWeakLeft h s then (1 : ℝ) else 0))

/-- Per-prefix sign cost term for `+` / `-` actions in `tableLoss`. -/
noncomputable def signCost {n T : ℕ} (τ : NeWord n T → FlowTableAction) (s : Word n T)
    (h : NeWord n T) : ℝ :=
  (if τ h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0) +
  (if τ h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0)

/-- Per-`(c, d)` descent cost term for `↓` actions in `tableLoss`. -/
noncomputable def downCost {n T : ℕ} (B : ℕ) (τ : NeWord n T → FlowTableAction) (s : Word n T)
    (c : Fin n) (d : SuffixDir) : ℝ :=
  if ∃ h : NeWord n T, lastSym h = c ∧ τ h = .down ∧ hasWeakDir d h s
  then (B : ℝ) * (n : ℝ) else 0

lemma signCost_nonneg {n T : ℕ} (τ : NeWord n T → FlowTableAction) (s : Word n T) (h : NeWord n T) :
    0 ≤ signCost τ s h := by
  unfold signCost
  have h1 : (0 : ℝ) ≤ if τ h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0 := by
    split_ifs <;> positivity
  have h2 : (0 : ℝ) ≤ if τ h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0 := by
    split_ifs <;> positivity
  linarith

lemma downCost_nonneg {n T : ℕ} (B : ℕ) (τ : NeWord n T → FlowTableAction) (s : Word n T)
    (c : Fin n) (d : SuffixDir) :
    0 ≤ downCost B τ s c d := by
  unfold downCost
  split_ifs <;> positivity

private lemma card_filter_div_eq_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (x : ℝ) :
    ((Finset.univ.filter P).card : ℝ) / x =
      ∑ a : α, if P a then (1 : ℝ) / x else 0 := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : P a
  · simp only [ha, ↓reduceIte, Nat.cast_one]
  · simp only [ha, ↓reduceIte, Nat.cast_zero, zero_div]

private lemma mul_ite_one_zero {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (x : ℝ) :
    x * (if P then (1 : ℝ) else 0) = if Q then x else 0 := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp only [hp, hq, ↓reduceIte, mul_one]
  · have hq : ¬ Q := mt h.mpr hp
    simp only [hp, hq, ↓reduceIte, mul_zero]

private lemma ite_eq_ite_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp only [hp, hq, ↓reduceIte]
  · have hq : ¬ Q := mt h.mpr hp
    simp only [hp, hq, ↓reduceIte]

private lemma le_three_mul_of_third_le {m x : ℝ} (hm : (1 : ℝ) / 3 ≤ m) (hx : 0 ≤ x) :
    x ≤ 3 * (m * x) := by
  have h3 : (1 : ℝ) ≤ 3 * m := by linarith
  calc x = 1 * x := (one_mul x).symm
    _ ≤ (3 * m) * x := mul_le_mul_of_nonneg_right h3 hx
    _ = 3 * (m * x) := by ring

/-- Sum decomposition of `tableLoss` into per-prefix sign terms and per-`(c, d)` descent terms. -/
lemma tableLoss_eq_sum {n T : ℕ} (B : ℕ) (τ : NeWord n T → FlowTableAction) (s : Word n T) :
    tableLoss B τ s =
      (∑ h : NeWord n T, signCost τ s h) +
      (∑ c : Fin n, ∑ d : SuffixDir, downCost B τ s c d) := by
  unfold tableLoss
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [add_div, card_filter_div_eq_sum, card_filter_div_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold signCost
    exact congrArg₂ (· + ·) (ite_eq_ite_of_iff Iff.rfl _ _) (ite_eq_ite_of_iff Iff.rfl _ _)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have huniv : (Finset.univ : Finset SuffixDir) = {.right, .left} := rfl
    rw [huniv, Finset.sum_pair (by decide : SuffixDir.right ≠ SuffixDir.left), mul_add]
    unfold downCost
    exact congrArg₂ (· + ·) (mul_ite_one_zero Iff.rfl _) (mul_ite_one_zero Iff.rfl _)

lemma tableLoss_nonneg {n T : ℕ} (B : ℕ) (τ : NeWord n T → FlowTableAction) (s : Word n T) :
    0 ≤ tableLoss B τ s := by
  rw [tableLoss_eq_sum]
  exact add_nonneg
    (Finset.sum_nonneg fun h _ => signCost_nonneg τ s h)
    (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => downCost_nonneg B τ s c d)

/-! ## 2. Fixed-Law Min-Cut Dual (`expected_tableLoss_le_two_H`) -/

/-- **Fixed-Law Min-Cut Dual** (Section 4):
For any fixed word law `P` of length at most `T`, there exists a deterministic prefix table `τ`
whose expected loss under `P` is at most `2 * H_B`. -/
theorem expected_tableLoss_le_two_H {n T B : ℕ} {E : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hB : 1 ≤ B)
    (hE : (13 : ℝ) / 25 < E ∧ E ≤ 2 / 3)
    (hG : ∀ {m' : ℕ} (Q : WordLaw n m'),
      geomCount Q ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen Q) ^ E)
    (P : WordLaw n T) :
    ∃ τ : NeWord n T → FlowTableAction,
      ∑ s : Word n T, P.prob s * tableLoss B τ s ≤
        2 * ((1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
          ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E) := by
  let U := NeWord n T
  let V := Word n T × Fin n × SuffixDir
  let E_bip : U → V → Prop := fun h v => lastSym h = v.2.1 ∧ hasWeakDir v.2.2 h v.1
  let cU : U → ℝ := fun h => min (rMassWeak P h) (lMassWeak P h) / (n : ℝ)
  let cV : V → ℝ := fun v => (B : ℝ) * (n : ℝ) * P.prob v.1
  have hcU : ∀ u : U, 0 ≤ cU u := fun u =>
    div_nonneg (le_min (rMassWeak_nonneg P u) (lMassWeak_nonneg P u)) (Nat.cast_nonneg _)
  have hcV : ∀ v : V, 0 ≤ cV v := fun v =>
    mul_nonneg (by positivity) (P.nonneg v.1)
  obtain ⟨a, CU, CV, ha, hCut, hFlowCut⟩ := bipartite_max_flow_min_cut E_bip cU cV hcU hcV
  -- Construct the prefix table from the minimum cut `(CU, CV)`:
  -- vertices in `CU` take the cheaper sign under `P`; vertices outside `CU` take `.down`.
  let τ : NeWord n T → FlowTableAction := fun h =>
    if h ∈ CU then
      if rMassWeak P h ≤ lMassWeak P h then .plus else .minus
    else
      .down
  refine ⟨τ, ?_⟩
  -- Step 1: Bound the expected table loss by the min-cut capacity.
  have hexp_le_cut :
      ∑ s : Word n T, P.prob s * tableLoss B τ s ≤
        ∑ h ∈ CU, cU h + ∑ v ∈ CV, cV v := by
    have hsplit_exp :
        ∑ s : Word n T, P.prob s * tableLoss B τ s =
          (∑ h : NeWord n T, ∑ s : Word n T, P.prob s * signCost τ s h) +
          (∑ s : Word n T, ∑ c : Fin n, ∑ d : SuffixDir, P.prob s * downCost B τ s c d) := by
      have hrewrite :
          ∑ s : Word n T, P.prob s * tableLoss B τ s =
            (∑ s : Word n T, ∑ h : NeWord n T, P.prob s * signCost τ s h) +
            (∑ s : Word n T, ∑ c : Fin n, ∑ d : SuffixDir, P.prob s * downCost B τ s c d) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [tableLoss_eq_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
        refine congrArg₂ (· + ·) rfl ?_
        refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
      rw [hrewrite]
      exact congrArg₂ (· + ·) Finset.sum_comm rfl
    rw [hsplit_exp]
    -- Part A: Sign cost equals `∑ h ∈ CU, cU h`.
    have hsign_eq :
        ∑ h : NeWord n T, ∑ s : Word n T, P.prob s * signCost τ s h = ∑ h ∈ CU, cU h := by
      have hterm : ∀ h : NeWord n T,
          (∑ s : Word n T, P.prob s * signCost τ s h) = if h ∈ CU then cU h else 0 := by
        intro h
        by_cases hmem : h ∈ CU
        · simp only [hmem, ↓reduceIte]
          by_cases hrl : rMassWeak P h ≤ lMassWeak P h
          · have hτ : τ h = .plus := by simp [τ, hmem, hrl]
            have hsum :
                ∑ s : Word n T, P.prob s * signCost τ s h = rMassWeak P h / (n : ℝ) := by
              unfold rMassWeak signCost
              rw [Finset.sum_filter, Finset.sum_div]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [hτ]
              have hfalse : ¬ (FlowTableAction.plus = .minus ∧ hasWeakLeft h s) := by
                rintro ⟨hc, _⟩; exact FlowTableAction.noConfusion hc
              simp only [hfalse, ↓reduceIte, add_zero]
              by_cases hwr : hasWeakRight h s
              · simp only [hwr, and_self, ↓reduceIte]; ring
              · simp only [hwr, and_false, ↓reduceIte, mul_zero, zero_div]
            rw [hsum]
            simp [cU, min_eq_left hrl]
          · have hτ : τ h = .minus := by simp [τ, hmem, hrl]
            have hlr : lMassWeak P h ≤ rMassWeak P h := le_of_not_ge hrl
            have hsum :
                ∑ s : Word n T, P.prob s * signCost τ s h = lMassWeak P h / (n : ℝ) := by
              unfold lMassWeak signCost
              rw [Finset.sum_filter, Finset.sum_div]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [hτ]
              have hfalse : ¬ (FlowTableAction.minus = .plus ∧ hasWeakRight h s) := by
                rintro ⟨hc, _⟩; exact FlowTableAction.noConfusion hc
              simp only [hfalse, ↓reduceIte, zero_add]
              by_cases hwl : hasWeakLeft h s
              · simp only [hwl, and_self, ↓reduceIte]; ring
              · simp only [hwl, and_false, ↓reduceIte, mul_zero, zero_div]
            rw [hsum]
            simp [cU, min_eq_right hlr]
        · simp only [hmem, ↓reduceIte]
          have hτ : τ h = .down := by simp [τ, hmem]
          refine Finset.sum_eq_zero fun s _ => ?_
          unfold signCost
          rw [hτ]
          have h1 : ¬ (FlowTableAction.down = .plus ∧ hasWeakRight h s) := by
            rintro ⟨hc, _⟩; exact FlowTableAction.noConfusion hc
          have h2 : ¬ (FlowTableAction.down = .minus ∧ hasWeakLeft h s) := by
            rintro ⟨hc, _⟩; exact FlowTableAction.noConfusion hc
          simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    -- Part B: Descent cost is bounded by `∑ v ∈ CV, cV v`.
    have hdown_le :
        ∑ s : Word n T, ∑ c : Fin n, ∑ d : SuffixDir, P.prob s * downCost B τ s c d ≤
          ∑ v ∈ CV, cV v := by
      have hprod :
          ∑ s : Word n T, ∑ c : Fin n, ∑ d : SuffixDir, P.prob s * downCost B τ s c d =
          ∑ v : V, P.prob v.1 * downCost B τ v.1 v.2.1 v.2.2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hprod]
      calc
        ∑ v : V, P.prob v.1 * downCost B τ v.1 v.2.1 v.2.2
            ≤ ∑ v : V, if v ∈ CV then cV v else 0 := by
              refine Finset.sum_le_sum fun v _ => ?_
              unfold downCost
              by_cases hex : ∃ h : NeWord n T,
                  lastSym h = v.2.1 ∧ τ h = .down ∧ hasWeakDir v.2.2 h v.1
              · simp only [hex, ↓reduceIte]
                have hcv : v ∈ CV := by
                  rcases hex with ⟨h, hlast, hdown, hweak⟩
                  have hnotCU : h ∉ CU := by
                    intro hmem
                    have hne : τ h ≠ .down := by
                      dsimp only [τ]
                      simp only [hmem, ↓reduceIte]
                      split_ifs <;> simp
                    exact hne hdown
                  exact (hCut h v ⟨hlast, hweak⟩).resolve_left hnotCU
                simp only [hcv, ↓reduceIte]
                dsimp only [cV]
                linarith
              · simp only [hex, ↓reduceIte, mul_zero]
                by_cases hcv : v ∈ CV
                · simp only [hcv, ↓reduceIte]; exact hcV v
                · simp only [hcv, ↓reduceIte, le_rfl]
        _ = ∑ v ∈ CV, cV v := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact add_le_add (le_of_eq hsign_eq) hdown_le
  -- Step 2: Split the optimal flow `a` into left and right halves and apply Lemma 7 to each.
  let aL : NeWord n T → Word n T → ℝ := fun h s => a h (s, lastSym h, .left)
  let aR : NeWord n T → Word n T → ℝ := fun h s => a h (s, lastSym h, .right)
  let fL : NeWord n T → ℝ := fun h => ∑ s : Word n T, aL h s
  let fR : NeWord n T → ℝ := fun h => ∑ s : Word n T, aR h s
  have hflow_row : ∀ h : NeWord n T, ∑ v : V, a h v = fR h + fL h := by
    intro h
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : Word n T,
        ∑ p : Fin n × SuffixDir, a h (s, p.1, p.2) = aR h s + aL h s := by
      intro s
      rw [Fintype.sum_prod_type]
      have hsingle :
          ∑ c : Fin n, ∑ d : SuffixDir, a h (s, c, d) =
            ∑ d : SuffixDir, a h (s, lastSym h, d) := by
        refine Finset.sum_eq_single (lastSym h) ?_ (fun hne => (hne (Finset.mem_univ _)).elim)
        intro c _ hne
        refine Finset.sum_eq_zero fun d _ => ?_
        exact ha.support h (s, c, d) (fun he => hne he.1.symm)
      rw [hsingle]
      have huniv : (Finset.univ : Finset SuffixDir) = {.right, .left} := rfl
      rw [huniv, Finset.sum_pair (by decide : SuffixDir.right ≠ SuffixDir.left)]
    simp_rw [hinner, Finset.sum_add_distrib]
    rfl
  have hfL_nonneg : ∀ h : NeWord n T, 0 ≤ fL h := fun h =>
    Finset.sum_nonneg fun s _ => ha.nonneg h (s, lastSym h, .left)
  have hfR_nonneg : ∀ h : NeWord n T, 0 ≤ fR h := fun h =>
    Finset.sum_nonneg fun s _ => ha.nonneg h (s, lastSym h, .right)
  have hfL_le : ∀ h : NeWord n T, fL h ≤ min (rMassWeak P h) (lMassWeak P h) / (n : ℝ) := by
    intro h
    have hcap := ha.capU h
    rw [hflow_row h] at hcap
    have hR := hfR_nonneg h
    linarith
  have hfR_le : ∀ h : NeWord n T, fR h ≤ min (rMassWeak P h) (lMassWeak P h) / (n : ℝ) := by
    intro h
    have hcap := ha.capU h
    rw [hflow_row h] at hcap
    have hL := hfL_nonneg h
    linarith
  have hL_bound :
      ∑ h : NeWord n T, fL h ≤
        (1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
          ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E := by
    refine flow_bound_from_geom hn hT hB hE hG P fL hfL_nonneg hfL_le aL
      (fun h s => ha.nonneg h (s, lastSym h, .left)) ?_ (fun _ => rfl) ?_
    · intro h s hnot
      exact ha.support h (s, lastSym h, .left) (fun he => hnot he.2)
    · intro s c
      calc
        ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c), aL h s
            = ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c),
                a h (s, c, .left) := by
              refine Finset.sum_congr rfl fun h hh => ?_
              simp [aL, (Finset.mem_filter.mp hh).2]
        _ ≤ ∑ h : NeWord n T, a h (s, c, .left) :=
              Finset.sum_le_univ_sum_of_nonneg fun h => ha.nonneg h (s, c, .left)
        _ ≤ (B : ℝ) * (n : ℝ) * P.prob s := ha.capV (s, c, .left)
  have hR_bound :
      ∑ h : NeWord n T, fR h ≤
        (1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
          ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E := by
    refine flow_bound_from_geom_right hn hT hB hE hG P fR hfR_nonneg hfR_le aR
      (fun h s => ha.nonneg h (s, lastSym h, .right)) ?_ (fun _ => rfl) ?_
    · intro h s hnot
      exact ha.support h (s, lastSym h, .right) (fun he => hnot he.2)
    · intro s c
      calc
        ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c), aR h s
            = ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c),
                a h (s, c, .right) := by
              refine Finset.sum_congr rfl fun h hh => ?_
              simp [aR, (Finset.mem_filter.mp hh).2]
        _ ≤ ∑ h : NeWord n T, a h (s, c, .right) :=
              Finset.sum_le_univ_sum_of_nonneg fun h => ha.nonneg h (s, c, .right)
        _ ≤ (B : ℝ) * (n : ℝ) * P.prob s := ha.capV (s, c, .right)
  have hflow_eq : ∑ h : U, ∑ v : V, a h v = ∑ h : NeWord n T, fR h + ∑ h : NeWord n T, fL h := by
    simp_rw [hflow_row, Finset.sum_add_distrib]
    rfl
  calc
    ∑ s : Word n T, P.prob s * tableLoss B τ s
        ≤ ∑ h ∈ CU, cU h + ∑ v ∈ CV, cV v := hexp_le_cut
    _ = ∑ h : U, ∑ v : V, a h v := hFlowCut.symm
    _ = ∑ h : NeWord n T, fR h + ∑ h : NeWord n T, fL h := hflow_eq
    _ ≤ 2 * ((1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
          ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E) := by
        linarith [hR_bound, hL_bound]

/-! ## 3. Lemma 8: Deterministic Prefix Table (`deterministic_prefix_table`, Eq. 10) -/

/-- **Lemma 8 (`deterministic_prefix_table`)** (Section 4):
There exists a single deterministic prefix table `τ* : NeWord n T → FlowTableAction` whose loss
on every word `s` of length at most `T` is at most `6 * H_B`. -/
theorem deterministic_prefix_table {n T B : ℕ} {E : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hB : 1 ≤ B)
    (hE : (13 : ℝ) / 25 < E ∧ E ≤ 2 / 3)
    (hG : ∀ {m' : ℕ} (Q : WordLaw n m'),
      geomCount Q ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen Q) ^ E) :
    ∃ τ : NeWord n T → FlowTableAction,
      ∀ s : Word n T,
        tableLoss B τ s ≤
          6 * ((1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
            ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E) := by
  let H_B : ℝ :=
    (1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
      ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E
  have : Nonempty (Word n T) := ⟨⟨[], Nat.zero_le T⟩⟩
  have : Nonempty (NeWord n T → FlowTableAction) := ⟨fun _ => .plus⟩
  -- Step 1: Apply finite zero-sum minimax to get a mixture `p` over tables with expected loss ≤ 2 H_B
  -- on every fixed word `s`.
  have hminimax_hyp :
      ∀ q : Word n T → ℝ, (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 →
        ∃ τ : NeWord n T → FlowTableAction, ∑ s : Word n T, tableLoss B τ s * q s ≤ 2 * H_B := by
    intro q ⟨hq_nn, hq_sum⟩
    let P : WordLaw n T := ⟨q, hq_nn, hq_sum⟩
    obtain ⟨τ, hτ⟩ := expected_tableLoss_le_two_H hn hT hB hE hG P
    refine ⟨τ, ?_⟩
    have hcomm : ∑ s : Word n T, tableLoss B τ s * q s =
        ∑ s : Word n T, P.prob s * tableLoss B τ s :=
      Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [hcomm]
    exact hτ
  obtain ⟨p, hp_nn, hp_sum, hp_bound⟩ :=
    finite_minimax (fun (τ : NeWord n T → FlowTableAction) (s : Word n T) => tableLoss B τ s)
      (2 * H_B) hminimax_hyp
  -- Step 2: Plurality rounding — pick at each prefix `h` an action with marginal probability ≥ 1/3.
  let marg : NeWord n T → FlowTableAction → ℝ := fun h act =>
    ∑ τ ∈ Finset.univ.filter (fun τ : NeWord n T → FlowTableAction => τ h = act), p τ
  have hmarg_sum : ∀ h : NeWord n T, marg h .plus + marg h .minus + marg h .down = 1 := by
    intro h
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (NeWord n T → FlowTableAction)))
      (t := (Finset.univ : Finset FlowTableAction))
      (g := fun τ => τ h) (f := p) (fun _ _ => Finset.mem_univ _)
    have huniv : (Finset.univ : Finset FlowTableAction) = {.plus, .minus, .down} := rfl
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hfib
    linarith [hfib, hp_sum]
  let τStar : NeWord n T → FlowTableAction := fun h =>
    if (1 : ℝ) / 3 ≤ marg h .plus then .plus
    else if (1 : ℝ) / 3 ≤ marg h .minus then .minus
    else .down
  have hτStar_marg : ∀ h : NeWord n T, (1 : ℝ) / 3 ≤ marg h (τStar h) := by
    intro h
    dsimp only [τStar]
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · linarith [hmarg_sum h]
  -- Step 3: Termwise comparison `tableLoss B τStar s ≤ 3 * ∑ τ, p τ * tableLoss B τ s ≤ 6 * H_B`.
  refine ⟨τStar, fun s => ?_⟩
  have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
  have hBn_nn : (0 : ℝ) ≤ (B : ℝ) * (n : ℝ) := by positivity
  have hsign_le : ∀ h : NeWord n T,
      signCost τStar s h ≤ 3 * ∑ τ : NeWord n T → FlowTableAction, p τ * signCost τ s h := by
    intro h
    have hplus :
        (if τStar h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0) ≤
          3 * ∑ τ : NeWord n T → FlowTableAction, p τ *
            (if τ h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0) := by
      by_cases hcond : τStar h = .plus ∧ hasWeakRight h s
      · have hlhs : (if τStar h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0) =
            (1 : ℝ) / (n : ℝ) := by simp only [hcond, and_self, ↓reduceIte]
        rw [hlhs]
        rcases hcond with ⟨hact, hwr⟩
        have hsum_eq :
            ∑ τ : NeWord n T → FlowTableAction, p τ *
              (if τ h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0) =
            marg h .plus * ((1 : ℝ) / (n : ℝ)) := by
          dsimp only [marg]
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          by_cases hτ : τ h = .plus
          · simp only [hτ, hwr, and_self, ↓reduceIte]
          · simp only [hτ, false_and, ↓reduceIte, mul_zero, zero_mul]
        rw [hsum_eq]
        have hge : (1 : ℝ) / 3 ≤ marg h .plus := by simpa [hact] using hτStar_marg h
        exact le_three_mul_of_third_le hge hinv_nn
      · have hlhs : (if τStar h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0) = 0 := by
          simp only [hcond, ↓reduceIte]
        rw [hlhs]
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun τ _ => ?_)
        refine mul_nonneg (hp_nn τ) ?_
        split_ifs <;> linarith
    have hminus :
        (if τStar h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0) ≤
          3 * ∑ τ : NeWord n T → FlowTableAction, p τ *
            (if τ h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0) := by
      by_cases hcond : τStar h = .minus ∧ hasWeakLeft h s
      · have hlhs : (if τStar h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0) =
            (1 : ℝ) / (n : ℝ) := by simp only [hcond, and_self, ↓reduceIte]
        rw [hlhs]
        rcases hcond with ⟨hact, hwl⟩
        have hsum_eq :
            ∑ τ : NeWord n T → FlowTableAction, p τ *
              (if τ h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0) =
            marg h .minus * ((1 : ℝ) / (n : ℝ)) := by
          dsimp only [marg]
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          by_cases hτ : τ h = .minus
          · simp only [hτ, hwl, and_self, ↓reduceIte]
          · simp only [hτ, false_and, ↓reduceIte, mul_zero, zero_mul]
        rw [hsum_eq]
        have hge : (1 : ℝ) / 3 ≤ marg h .minus := by simpa [hact] using hτStar_marg h
        exact le_three_mul_of_third_le hge hinv_nn
      · have hlhs : (if τStar h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0) = 0 := by
          simp only [hcond, ↓reduceIte]
        rw [hlhs]
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun τ _ => ?_)
        refine mul_nonneg (hp_nn τ) ?_
        split_ifs <;> linarith
    unfold signCost
    have hadd :
        3 * ∑ τ : NeWord n T → FlowTableAction, p τ *
            ((if τ h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0) +
             (if τ h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0)) =
        3 * ∑ τ : NeWord n T → FlowTableAction, p τ *
            (if τ h = .plus ∧ hasWeakRight h s then (1 : ℝ) / (n : ℝ) else 0) +
        3 * ∑ τ : NeWord n T → FlowTableAction, p τ *
            (if τ h = .minus ∧ hasWeakLeft h s then (1 : ℝ) / (n : ℝ) else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg (3 * ·) ?_
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [hadd]
    exact add_le_add hplus hminus
  have hdown_le : ∀ (c : Fin n) (d : SuffixDir),
      downCost B τStar s c d ≤
        3 * ∑ τ : NeWord n T → FlowTableAction, p τ * downCost B τ s c d := by
    intro c d
    by_cases hex : ∃ h : NeWord n T, lastSym h = c ∧ τStar h = .down ∧ hasWeakDir d h s
    · have hval : downCost B τStar s c d = (B : ℝ) * (n : ℝ) := by
        unfold downCost; simp only [hex, ↓reduceIte]
      rw [hval]
      rcases hex with ⟨h₀, hlast, hact, hweak⟩
      have hge : (1 : ℝ) / 3 ≤ marg h₀ .down := by simpa [hact] using hτStar_marg h₀
      have hsum_ge :
          marg h₀ .down * ((B : ℝ) * (n : ℝ)) ≤
            ∑ τ : NeWord n T → FlowTableAction, p τ * downCost B τ s c d := by
        calc
          marg h₀ .down * ((B : ℝ) * (n : ℝ))
              = ∑ τ ∈ Finset.univ.filter (fun τ : NeWord n T → FlowTableAction => τ h₀ = .down),
                  p τ * ((B : ℝ) * (n : ℝ)) := by
                dsimp only [marg]; rw [Finset.sum_mul]
          _ = ∑ τ ∈ Finset.univ.filter (fun τ : NeWord n T → FlowTableAction => τ h₀ = .down),
                p τ * downCost B τ s c d := by
                refine Finset.sum_congr rfl fun τ hτ => ?_
                have hτ' : τ h₀ = .down := (Finset.mem_filter.mp hτ).2
                have hex' : ∃ h : NeWord n T, lastSym h = c ∧ τ h = .down ∧ hasWeakDir d h s :=
                  ⟨h₀, hlast, hτ', hweak⟩
                unfold downCost
                simp only [hex', ↓reduceIte]
          _ ≤ ∑ τ : NeWord n T → FlowTableAction, p τ * downCost B τ s c d :=
                Finset.sum_le_univ_sum_of_nonneg fun τ =>
                  mul_nonneg (hp_nn τ) (downCost_nonneg B τ s c d)
      exact (le_three_mul_of_third_le hge hBn_nn).trans (mul_le_mul_of_nonneg_left hsum_ge (by norm_num))
    · have hval : downCost B τStar s c d = 0 := by
        unfold downCost; simp only [hex, ↓reduceIte]
      rw [hval]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun τ _ =>
        mul_nonneg (hp_nn τ) (downCost_nonneg B τ s c d))
  have hround : tableLoss B τStar s ≤ 3 * ∑ τ : NeWord n T → FlowTableAction, p τ * tableLoss B τ s := by
    have hsign_sum :
        (∑ h : NeWord n T, signCost τStar s h) ≤
        3 * ∑ τ : NeWord n T → FlowTableAction, p τ * (∑ h : NeWord n T, signCost τ s h) := by
      calc
        ∑ h : NeWord n T, signCost τStar s h
            ≤ ∑ h : NeWord n T, 3 * ∑ τ : NeWord n T → FlowTableAction, p τ * signCost τ s h :=
              Finset.sum_le_sum fun h _ => hsign_le h
        _ = 3 * ∑ h : NeWord n T, ∑ τ : NeWord n T → FlowTableAction, p τ * signCost τ s h :=
              (Finset.mul_sum _ _ _).symm
        _ = 3 * ∑ τ : NeWord n T → FlowTableAction, p τ * (∑ h : NeWord n T, signCost τ s h) := by
              refine congrArg (3 * ·) ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
    have hdown_sum :
        (∑ c : Fin n, ∑ d : SuffixDir, downCost B τStar s c d) ≤
        3 * ∑ τ : NeWord n T → FlowTableAction, p τ *
          (∑ c : Fin n, ∑ d : SuffixDir, downCost B τ s c d) := by
      calc
        ∑ c : Fin n, ∑ d : SuffixDir, downCost B τStar s c d
            ≤ ∑ c : Fin n, ∑ d : SuffixDir,
                3 * ∑ τ : NeWord n T → FlowTableAction, p τ * downCost B τ s c d :=
              Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hdown_le c d
        _ = 3 * ∑ c : Fin n, ∑ d : SuffixDir,
              ∑ τ : NeWord n T → FlowTableAction, p τ * downCost B τ s c d := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
        _ = 3 * ∑ τ : NeWord n T → FlowTableAction, p τ *
              (∑ c : Fin n, ∑ d : SuffixDir, downCost B τ s c d) := by
              refine congrArg (3 * ·) ?_
              calc
                ∑ c : Fin n, ∑ d : SuffixDir,
                    ∑ τ : NeWord n T → FlowTableAction, p τ * downCost B τ s c d
                    = ∑ c : Fin n, ∑ τ : NeWord n T → FlowTableAction,
                        ∑ d : SuffixDir, p τ * downCost B τ s c d :=
                      Finset.sum_congr rfl fun c _ => Finset.sum_comm
                _ = ∑ τ : NeWord n T → FlowTableAction, ∑ c : Fin n,
                      ∑ d : SuffixDir, p τ * downCost B τ s c d := Finset.sum_comm
                _ = ∑ τ : NeWord n T → FlowTableAction, p τ *
                      (∑ c : Fin n, ∑ d : SuffixDir, downCost B τ s c d) := by
                      refine Finset.sum_congr rfl fun τ _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    have htotal :
        ∑ τ : NeWord n T → FlowTableAction, p τ * tableLoss B τ s =
          (∑ τ : NeWord n T → FlowTableAction, p τ * (∑ h : NeWord n T, signCost τ s h)) +
          (∑ τ : NeWord n T → FlowTableAction, p τ *
            (∑ c : Fin n, ∑ d : SuffixDir, downCost B τ s c d)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [tableLoss_eq_sum, mul_add]
    rw [tableLoss_eq_sum, htotal, mul_add]
    exact add_le_add hsign_sum hdown_sum
  calc
    tableLoss B τStar s
        ≤ 3 * ∑ τ : NeWord n T → FlowTableAction, p τ * tableLoss B τ s := hround
    _ ≤ 3 * (2 * H_B) := mul_le_mul_of_nonneg_left (hp_bound s) (by norm_num)
    _ = 6 * H_B := by ring

end CalibLean
