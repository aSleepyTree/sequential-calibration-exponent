import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Definitions for sequential calibration

Exact binary calibration groups forecasts only when their real values agree.
Players move simultaneously with independent seeds and observe the public history.
The score sums the absolute terminal residuals.

The core games are defined here. The combinatorial,
flow and potential arguments operate on finite sums.
-/

open scoped Classical BigOperators
open MeasureTheory

namespace CalibLean

abbrev UnitI : Type := Set.Icc (0 : ℝ) 1
abbrev PureForecaster (T : ℕ) := ∀ t : Fin T, (Fin t → UnitI × Bool) → UnitI
abbrev PureAdaptive (T : ℕ) := ∀ t : Fin T, (Fin t → UnitI × Bool) → Bool

def playPrefix {T : ℕ} (f : PureForecaster T) (g : PureAdaptive T) :
    ∀ k (_ : k ≤ T), Fin k → UnitI × Bool
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i =>
    let h := playPrefix f g k (Nat.le_of_succ_le hk)
    Fin.snoc (α := fun _ => UnitI × Bool) h (f ⟨k, hk⟩ h, g ⟨k, hk⟩ h) i

def play {T : ℕ} (f : PureForecaster T) (g : PureAdaptive T) : Fin T → UnitI × Bool :=
  playPrefix f g T le_rfl

noncomputable def calScore {T : ℕ} (traj : Fin T → UnitI × Bool) : ℝ :=
  ∑ v ∈ Finset.univ.image (fun t => (traj t).1),
    |∑ t ∈ Finset.univ.filter (fun t => (traj t).1 = v),
      ((if (traj t).2 then (1 : ℝ) else 0) - (v : ℝ))|

structure RandForecaster (T : ℕ) where
  μ : Measure ℝ
  isProb : IsProbabilityMeasure μ
  f : ℝ → PureForecaster T
  meas : ∀ t : Fin T, Measurable (fun p : ℝ × (Fin t.val → UnitI × Bool) => f p.1 t p.2)

structure RandAdaptive (T : ℕ) where
  μ : Measure ℝ
  isProb : IsProbabilityMeasure μ
  g : ℝ → PureAdaptive T
  meas : ∀ t : Fin T, Measurable (fun p : ℝ × (Fin t.val → UnitI × Bool) => g p.1 t p.2)

attribute [instance] RandForecaster.isProb RandAdaptive.isProb

abbrev OblivLaw (T : ℕ) := PMF (Fin T → Bool)

noncomputable def expScoreAda {T : ℕ} (F : RandForecaster T) (G : RandAdaptive T) : ℝ :=
  ∫ p, calScore (play (F.f p.1) (G.g p.2)) ∂(F.μ.prod G.μ)

noncomputable def expScoreObliv {T : ℕ} (F : RandForecaster T) (ν : OblivLaw T) : ℝ :=
  ∑ y : Fin T → Bool, (ν y).toReal * ∫ ω, calScore (play (F.f ω) (fun t _ => y t)) ∂F.μ

noncomputable def V_o (T : ℕ) : ℝ := ⨅ F : RandForecaster T, ⨆ ν : OblivLaw T, expScoreObliv F ν
noncomputable def V_a (T : ℕ) : ℝ := ⨅ F : RandForecaster T, ⨆ G : RandAdaptive T, expScoreAda F G

def legalErase {n : ℕ} (σ τ : Fin n → Option Bool) (c : Fin n) : Prop :=
  σ c = none ∧ ∀ i, τ i = σ i ∨ (τ i = none ∧ ((i < c ∧ σ i = some false) ∨ (c < i ∧ σ i = some true)))

noncomputable def sprValAux {n : ℕ} : ℕ → (Fin n → Option Bool) → ℕ
  | 0, σ => (Finset.univ.filter (fun i => (σ i).isSome)).card
  | m + 1, σ => max (sprValAux 0 σ) <| Finset.univ.sup fun c : Fin n =>
      if hc : σ c = none then
        (Finset.univ.filter (fun τ => legalErase σ τ c)).inf'
          ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, fun _ => Or.inl rfl⟩⟩ fun τ =>
            min (sprValAux m (Function.update τ c (some false)))
                (sprValAux m (Function.update τ c (some true)))
      else 0

noncomputable def sprVal (n m : ℕ) : ℕ := sprValAux m (fun _ : Fin n => none)

noncomputable def bExp (a : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => Real.log (sprVal n ⌊(n : ℝ) ^ a⌋₊) / Real.log n)

noncomputable def EExp : ℝ := ⨆ a : Set.Ici (0 : ℝ), (1 + bExp a.1) / (2 + a.1)

def D (T : ℕ) : ℕ := 1 + Nat.log 2 T

end CalibLean
