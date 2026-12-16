import CalibLean.Defs
import CalibLean.WordBase
import CalibLean.MinimaxFlow
import CalibLean.FlowCore
import CalibLean.FlowTable
import CalibLean.Counts
import CalibLean.UpperCore

/-!
# Unconditional Adaptive Upper Bound

Instantiates `UpperCore.adaptive_upper_bound_from_tables` with
`FlowTable.deterministic_prefix_table`, `Counts.geom_count_bound`,
`Counts.EExp_eq_sup_and_bounds`, and `MinimaxFlow.C_star_le_101`.
-/

open scoped Classical BigOperators

namespace CalibLean

private def flowToUpperAction : FlowTableAction → TableAction
  | .plus => .pos
  | .minus => .neg
  | .down => .down

private lemma isWeakRight_iff_hasWeakRight {n m : ℕ} (h : NeWord n m) (w : Word n m) :
    isWeakRight h w ↔ hasWeakRight h w := Iff.rfl

private lemma isWeakLeft_iff_hasWeakLeft {n m : ℕ} (h : NeWord n m) (w : Word n m) :
    isWeakLeft h w ↔ hasWeakLeft h w := Iff.rfl

private lemma tableCost_eq_tableLoss {n T : ℕ} (B : ℕ)
    (τ : NeWord n T → FlowTableAction) (s : Word n T) :
    tableCost B (fun h => flowToUpperAction (τ h)) s = tableLoss B τ s := by
  unfold tableCost tableLoss
  have hplus : ∀ h : NeWord n T, flowToUpperAction (τ h) = .pos ↔ τ h = .plus := by
    intro h; cases τ h <;> simp [flowToUpperAction]
  have hminus : ∀ h : NeWord n T, flowToUpperAction (τ h) = .neg ↔ τ h = .minus := by
    intro h; cases τ h <;> simp [flowToUpperAction]
  have hdown : ∀ h : NeWord n T, flowToUpperAction (τ h) = .down ↔ τ h = .down := by
    intro h; cases τ h <;> simp [flowToUpperAction]
  simp only [hplus, hminus, hdown, isWeakRight_iff_hasWeakRight, isWeakLeft_iff_hasWeakLeft]
  ring

/-- Unconditional adaptive upper bound: for every `T ≥ 1`, there exists a randomized
forecaster `F` supported on a finite dyadic grid achieving both the `2^24 T^E D^(3 - 2E)`
expected calibration bound and the `T^(-2)` high-probability tail bound against every
adaptive adversary `G`, hence `V_a T ≤ 2^24 T^E D^(3 - 2E)`. -/
theorem adaptive_upper_bound {T : ℕ} (hT : 1 ≤ T) :
    ∃ F : RandForecaster T,
      (∀ G : RandAdaptive T,
        (F.μ.prod G.μ) {p | (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * (D T : ℝ) ^ (3 - 2 * EExp) <
          calScore (play (F.f p.1) (G.g p.2))} ≤ ENNReal.ofReal ((T : ℝ) ^ (-2 : ℤ))) ∧
      (∀ G : RandAdaptive T,
        expScoreAda F G ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * (D T : ℝ) ^ (3 - 2 * EExp)) ∧
      V_a T ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * (D T : ℝ) ^ (3 - 2 * EExp) := by
  have hE := EExp_eq_sup_and_bounds.2.2.1
  refine adaptive_upper_bound_from_tables hT hE.1 hE.2 ?_
  intro n hn
  have hD : 1 ≤ D T := by unfold D; omega
  obtain ⟨τ, hτ⟩ := deterministic_prefix_table (n := n) (T := T) (B := D T) (E := EExp)
    hn hT hD hE (fun {m'} Q => geom_count_bound hn Q)
  refine ⟨fun h => flowToUpperAction (τ h), fun s => ?_⟩
  rw [tableCost_eq_tableLoss]
  have hC : 1 + (1 - (2 : ℝ) ^ (-(EExp - 1 / 2)))⁻¹ ≤ 101 := C_star_le_101 hE.1
  have hcast : (2 * (1 + (Nat.log 2 T : ℝ)) - 1) = 2 * (D T : ℝ) - 1 := by
    unfold D
    push_cast
    ring
  have hnonneg :
      0 ≤ ((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - EExp) * (T : ℝ) ^ EExp := by
    apply mul_nonneg
    · apply Real.rpow_nonneg
      apply mul_nonneg (Nat.cast_nonneg _)
      have : (1 : ℝ) ≤ (D T : ℝ) := by exact_mod_cast hD
      linarith
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc tableLoss (D T) τ s
      ≤ 6 * ((1 + (1 - (2 : ℝ) ^ (-(EExp - 1 / 2)))⁻¹) *
          ((D T : ℝ) * (2 * (1 + (Nat.log 2 T : ℝ)) - 1)) ^ (1 - EExp) * (T : ℝ) ^ EExp) := hτ s
    _ = 6 * ((1 + (1 - (2 : ℝ) ^ (-(EExp - 1 / 2)))⁻¹) *
          (((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - EExp) * (T : ℝ) ^ EExp)) := by
        rw [hcast]; ring
    _ ≤ 6 * (101 * (((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - EExp) * (T : ℝ) ^ EExp)) := by
        gcongr
    _ = 6 * (101 * ((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - EExp) * (T : ℝ) ^ EExp) := by
        ring

end CalibLean
