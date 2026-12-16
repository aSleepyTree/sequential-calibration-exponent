import CalibLean.Defs
import CalibLean.DefsBridge
import CalibLean.MinimaxFlow
import CalibLean.WordBase

/-!
# Adaptive Upper Bound Core (`U1`–`U4`)

Formalizes the finite dyadic grid minimax reduction (`U1`), finite-tree exponential supermartingale
concentration (`U2`, Eq. 12), deterministic response rule with excursion charging (`U3`, Eq. 13),
and the parameterized adaptive upper bound (`U4`) from deterministic prefix tables.

Uses no direct `MeasureTheory` imports (all measure lifting goes through `CalibLean.DefsBridge`).
-/

open scoped Classical BigOperators ENNReal

namespace CalibLean

/-! ## Section 1: Finite Dyadic Grid `Grid(T)` and `U1` (`finite_grid_minimax_reduction`) -/

/-- Highest dyadic level `K_max(T) = ⌊log₂ ⌊√T⌋⌋`. -/
def K_max (T : ℕ) : ℕ := Nat.log 2 (Nat.sqrt T)

/-- Finest resolution `N(T) = 2 ^ K_max(T)`, the largest power of two at most `√T`. -/
def dyadicN (T : ℕ) : ℕ := 2 ^ K_max T

lemma dyadicN_pos (T : ℕ) : 0 < dyadicN T :=
  Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))

lemma dyadicN_le_sqrt {T : ℕ} (hT : 1 ≤ T) : dyadicN T ≤ Nat.sqrt T := by
  unfold dyadicN K_max
  exact Nat.pow_log_le_self 2 (Nat.sqrt_pos.mpr hT).ne'

lemma sqrt_lt_two_mul_dyadicN (T : ℕ) : Nat.sqrt T < 2 * dyadicN T := by
  unfold dyadicN K_max
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.sqrt T)
  simpa [pow_succ, mul_comm] using h

lemma dyadicN_le_T {T : ℕ} (hT : 1 ≤ T) : dyadicN T ≤ T :=
  le_trans (dyadicN_le_sqrt hT) (Nat.sqrt_le_self T)

lemma dyadicN_real_le_sqrt {T : ℕ} (hT : 1 ≤ T) : (dyadicN T : ℝ) ≤ Real.sqrt (T : ℝ) := by
  have h1 : (dyadicN T : ℝ) ≤ (Nat.sqrt T : ℝ) := Nat.cast_le.mpr (dyadicN_le_sqrt hT)
  have h2 : (Nat.sqrt T : ℝ) ≤ Real.sqrt (T : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    simpa [sq] using (show (Nat.sqrt T : ℝ) * (Nat.sqrt T : ℝ) ≤ (T : ℝ) by
      exact_mod_cast Nat.sqrt_le T)
  exact le_trans h1 h2

lemma T_div_dyadicN_le_two_sqrt {T : ℕ} :
    (T : ℝ) / (dyadicN T : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
  have hNpos : (0 : ℝ) < (dyadicN T : ℝ) := Nat.cast_pos.mpr (dyadicN_pos T)
  rw [div_le_iff₀ hNpos]
  have hlt : Nat.sqrt T + 1 ≤ 2 * dyadicN T := sqrt_lt_two_mul_dyadicN T
  have hsq : T ≤ (2 * dyadicN T) ^ 2 := by
    have h1 : T < (Nat.sqrt T + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt T
    have h2 : (Nat.sqrt T + 1) ^ 2 ≤ (2 * dyadicN T) ^ 2 := Nat.pow_le_pow_left hlt 2
    exact le_trans (le_of_lt h1) h2
  have hsqR : (T : ℝ) ≤ (2 * (dyadicN T : ℝ)) ^ 2 := by exact_mod_cast hsq
  have hsqrt : Real.sqrt (T : ℝ) ≤ 2 * (dyadicN T : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hsqR
  have hT_eq : (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg T)).symm
  calc (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) := hT_eq
    _ ≤ Real.sqrt (T : ℝ) * (2 * (dyadicN T : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (T : ℝ) * (dyadicN T : ℝ) := by ring

lemma K_max_le_D {T : ℕ} : K_max T ≤ D T := by
  unfold K_max D
  have h1 : Nat.log 2 (Nat.sqrt T) ≤ Nat.log 2 T := Nat.log_mono_right (Nat.sqrt_le_self T)
  omega

/-- Sign label for interior grid accounts (`+1` or `-1`). -/
inductive AcctSign : Type
  | pos
  | neg
  deriving DecidableEq

/-- Real sign value `+1` or `-1`. -/
def AcctSign.val : AcctSign → ℝ
  | .pos => 1
  | .neg => -1

instance : Fintype AcctSign where
  elems := {.pos, .neg}
  complete := by intro s; cases s <;> simp

lemma card_acctSign : Fintype.card AcctSign = 2 := by decide

/-- Accounts on the finite dyadic grid: two signed accounts per cell at interior levels `n < N`,
and one midpoint account per cell at the finest level `n = N`. -/
inductive GridAcct (T : ℕ) : Type
  | interior (k : Fin (K_max T)) (i : Fin (2 ^ k.1)) (σ : AcctSign)
  | final (i : Fin (dyadicN T))
  deriving DecidableEq

/-- Equivalence unpacking `GridAcct T` into a standard finite sum type. -/
def gridAcctEquiv (T : ℕ) :
    GridAcct T ≃ (Σ k : Fin (K_max T), Fin (2 ^ k.1) × AcctSign) ⊕ Fin (dyadicN T) where
  toFun
    | .interior k i σ => Sum.inl ⟨k, (i, σ)⟩
    | .final i => Sum.inr i
  invFun
    | Sum.inl ⟨k, (i, σ)⟩ => .interior k i σ
    | Sum.inr i => .final i
  left_inv := by intro a; cases a <;> rfl
  right_inv := by rintro (⟨k, ⟨i, σ⟩⟩ | i) <;> rfl

noncomputable instance instFintypeGridAcct (T : ℕ) : Fintype (GridAcct T) :=
  Fintype.ofEquiv _ (gridAcctEquiv T).symm

instance instNonemptyGridAcct (T : ℕ) : Nonempty (GridAcct T) :=
  ⟨.final ⟨0, dyadicN_pos T⟩⟩

private lemma sum_pow_two_range (K : ℕ) :
    ∑ k ∈ Finset.range K, 2 ^ k = 2 ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
      omega

theorem card_gridAcct_eq (T : ℕ) :
    Fintype.card (GridAcct T) = 3 * dyadicN T - 2 := by
  rw [Fintype.card_congr (gridAcctEquiv T), Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, card_acctSign]
  have hsum : ∑ k : Fin (K_max T), 2 ^ k.1 * 2 = 2 * (2 ^ K_max T - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k * 2)]
    rw [← Finset.sum_mul, sum_pow_two_range, mul_comm]
  rw [hsum]
  unfold dyadicN
  have h1 : 1 ≤ 2 ^ K_max T := Nat.one_le_pow _ 2 (by decide)
  omega

theorem card_gridAcct_lt (T : ℕ) : Fintype.card (GridAcct T) < 3 * dyadicN T := by
  rw [card_gridAcct_eq]
  have h1 : 1 ≤ dyadicN T := dyadicN_pos T
  omega

/-- Resolution `n = 2^k` of a grid account. -/
def acctRes {T : ℕ} : GridAcct T → ℕ
  | .interior k _ _ => 2 ^ k.1
  | .final _ => dyadicN T

lemma acctRes_pos {T : ℕ} (a : GridAcct T) : 0 < acctRes a := by
  cases a with
  | interior k _ _ => exact Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  | final _ => exact dyadicN_pos T

lemma acctRes_le_dyadicN {T : ℕ} (a : GridAcct T) : acctRes a ≤ dyadicN T := by
  cases a with
  | interior k _ _ =>
      exact Nat.pow_le_pow_right (by decide) (le_of_lt k.2)
  | final _ => exact le_rfl

/-- Report value in `[0, 1]` associated with each grid account. -/
noncomputable def acctReport {T : ℕ} : GridAcct T → UnitI
  | .interior k i .pos =>
      ⟨max 0 (((i.1 : ℝ) - 1 / 2) / (2 ^ k.1 : ℝ)), by
        have hn : (0 : ℝ) < (2 ^ k.1 : ℝ) := by positivity
        refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
        rw [div_le_one hn]
        have hi : (i.1 : ℝ) + 1 ≤ (2 ^ k.1 : ℝ) := by exact_mod_cast i.2
        linarith⟩
  | .interior k i .neg =>
      ⟨min 1 (((i.1 : ℝ) + 3 / 2) / (2 ^ k.1 : ℝ)), by
        have hn : (0 : ℝ) < (2 ^ k.1 : ℝ) := by positivity
        refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
        exact div_nonneg (by positivity) hn.le⟩
  | .final i =>
      ⟨((i.1 : ℝ) + 1 / 2) / (dyadicN T : ℝ), by
        have hn : (0 : ℝ) < (dyadicN T : ℝ) := Nat.cast_pos.mpr (dyadicN_pos T)
        refine ⟨div_nonneg (by positivity) hn.le, ?_⟩
        rw [div_le_one hn]
        have hi : (i.1 : ℝ) + 1 ≤ (dyadicN T : ℝ) := by exact_mod_cast i.2
        linarith⟩

/-- The finite dyadic grid `G(T) ⊆ [0, 1]` of all account reports. -/
noncomputable def dyadicGrid (T : ℕ) : Finset UnitI :=
  Finset.univ.image (@acctReport T)

lemma acctReport_mem_dyadicGrid {T : ℕ} (a : GridAcct T) :
    acctReport a ∈ dyadicGrid T :=
  Finset.mem_image_of_mem _ (Finset.mem_univ a)

lemma dyadicGrid_nonempty (T : ℕ) : (dyadicGrid T).Nonempty :=
  ⟨acctReport (Classical.arbitrary _), acctReport_mem_dyadicGrid _⟩

instance instNonemptyDyadicGrid (T : ℕ) : Nonempty (dyadicGrid T) :=
  ⟨⟨acctReport (Classical.arbitrary _), acctReport_mem_dyadicGrid _⟩⟩

theorem card_dyadicGrid_lt (T : ℕ) : (dyadicGrid T).card < 3 * dyadicN T :=
  lt_of_le_of_lt Finset.card_image_le (by simpa using card_gridAcct_lt T)

/-- Report of an account viewed as an element of `dyadicGrid T`. -/
noncomputable def acctReportGrid {T : ℕ} (a : GridAcct T) : dyadicGrid T :=
  ⟨acctReport a, acctReport_mem_dyadicGrid a⟩

/-- Cell index `i ∈ Fin n` containing `q ∈ [0, 1]` at resolution `n ≥ 1`. -/
noncomputable def cellIdx (n : ℕ) (hn : 0 < n) (q : UnitI) : Fin n :=
  ⟨min (n - 1) ⌊(n : ℝ) * (q : ℝ)⌋₊, by omega⟩

lemma cellIdx_bounds (n : ℕ) (hn : 0 < n) (q : UnitI) :
    ((cellIdx n hn q).1 : ℝ) / (n : ℝ) ≤ (q : ℝ) ∧
    (q : ℝ) ≤ (((cellIdx n hn q).1 : ℝ) + 1) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  rw [div_le_iff₀ hnR, le_div_iff₀ hnR]
  by_cases hlt : (q : ℝ) < 1
  · have hmul : (n : ℝ) * (q : ℝ) < (n : ℝ) := by nlinarith
    have hfl : ⌊(n : ℝ) * (q : ℝ)⌋₊ < n := (Nat.floor_lt (by positivity)).mpr hmul
    have hmin : min (n - 1) ⌊(n : ℝ) * (q : ℝ)⌋₊ = ⌊(n : ℝ) * (q : ℝ)⌋₊ :=
      min_eq_right (by omega)
    simp only [cellIdx, hmin]
    constructor
    · linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) * (q : ℝ))]
    · linarith [Nat.lt_floor_add_one ((n : ℝ) * (q : ℝ))]
  · have hqeq : (q : ℝ) = 1 := le_antisymm hq1 (le_of_not_gt hlt)
    have hfl : ⌊(n : ℝ) * (q : ℝ)⌋₊ = n := by rw [hqeq, mul_one, Nat.floor_natCast]
    have hmin : min (n - 1) ⌊(n : ℝ) * (q : ℝ)⌋₊ = n - 1 := by rw [hfl]; omega
    simp only [cellIdx]
    rw [hmin, hqeq, one_mul]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
    rw [hcast]
    constructor <;> linarith

lemma cellIdx_parent (m : ℕ) (hm : 0 < m) (q : UnitI) :
    (cellIdx (2 * m) (by omega) q).1 / 2 = (cellIdx m hm q).1 := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  by_cases hlt : (q : ℝ) < 1
  · have h1 : ⌊(m : ℝ) * (q : ℝ)⌋₊ < m :=
      (Nat.floor_lt (by positivity)).mpr (by nlinarith [Nat.cast_pos (α := ℝ).mpr hm])
    have h2 : ⌊((2 * m : ℕ) : ℝ) * (q : ℝ)⌋₊ < 2 * m :=
      (Nat.floor_lt (by positivity)).mpr (by
        have hm2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith)
    have hmin1 : min (m - 1) ⌊(m : ℝ) * (q : ℝ)⌋₊ = ⌊(m : ℝ) * (q : ℝ)⌋₊ :=
      min_eq_right (by omega)
    have hmin2 : min (2 * m - 1) ⌊((2 * m : ℕ) : ℝ) * (q : ℝ)⌋₊ =
        ⌊((2 * m : ℕ) : ℝ) * (q : ℝ)⌋₊ := min_eq_right (by omega)
    simp only [cellIdx, hmin1, hmin2]
    set a := ⌊(m : ℝ) * (q : ℝ)⌋₊
    have ha_le : (a : ℝ) ≤ (m : ℝ) * (q : ℝ) := Nat.floor_le (by positivity)
    have ha_lt : (m : ℝ) * (q : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast : ((2 * m : ℕ) : ℝ) * (q : ℝ) = 2 * ((m : ℝ) * (q : ℝ)) := by push_cast; ring
    rw [hcast]
    have hlo : 2 * a ≤ ⌊2 * ((m : ℝ) * (q : ℝ))⌋₊ :=
      Nat.le_floor (by push_cast; linarith)
    have hhi : ⌊2 * ((m : ℝ) * (q : ℝ))⌋₊ < 2 * a + 2 :=
      (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
    omega
  · have hqeq : (q : ℝ) = 1 := le_antisymm hq1 (le_of_not_gt hlt)
    have hfl1 : ⌊(m : ℝ) * (q : ℝ)⌋₊ = m := by rw [hqeq, mul_one, Nat.floor_natCast]
    have hfl2 : ⌊((2 * m : ℕ) : ℝ) * (q : ℝ)⌋₊ = 2 * m := by rw [hqeq, mul_one, Nat.floor_natCast]
    simp only [cellIdx, hfl1, hfl2]
    omega

/-! ### Finite-grid pure strategies and `U1` (`finite_grid_minimax_reduction`) -/

/-- Pure public-history forecaster restricted to a finite report grid `G`. -/
abbrev PureGridForecaster (G : Finset UnitI) (T : ℕ) :=
  ∀ t : Fin T, (Fin t → G × Bool) → G

/-- Pure public-history adaptive adversary on histories supported on `G`. -/
abbrev PureGridAdaptive (G : Finset UnitI) (T : ℕ) :=
  ∀ t : Fin T, (Fin t → G × Bool) → Bool

/-- Prefix trajectory on a finite grid `G`. -/
def playGridPrefix {G : Finset UnitI} {T : ℕ}
    (f : PureGridForecaster G T) (g : PureGridAdaptive G T) :
    ∀ k (_ : k ≤ T), Fin k → G × Bool
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i =>
      let h := playGridPrefix f g k (Nat.le_of_succ_le hk)
      Fin.snoc (α := fun _ => G × Bool) h (f ⟨k, hk⟩ h, g ⟨k, hk⟩ h) i

/-- Full trajectory in `UnitI × Bool` induced by finite-grid pure strategies. -/
def playGrid {G : Finset UnitI} {T : ℕ}
    (f : PureGridForecaster G T) (g : PureGridAdaptive G T) : Fin T → UnitI × Bool :=
  fun t =>
    let p := playGridPrefix f g T le_rfl t
    (p.1.1, p.2)

/-- Lift a finite-grid pure forecaster to a full `PureForecaster T` by snapping off-grid
reports to a default grid point `g0`. -/
noncomputable def liftGridForecaster {G : Finset UnitI} (g0 : G) {T : ℕ}
    (f : PureGridForecaster G T) : PureForecaster T :=
  fun t h => (f t (fun s => ((toGridOpt G (h s).1).getD g0, (h s).2))).1

/-- Restrict any `PureAdaptive T` to histories supported on `G`. -/
def restrictGridAdaptive {G : Finset UnitI} {T : ℕ}
    (g : PureAdaptive T) : PureGridAdaptive G T :=
  fun t h => g t (fun s => ((h s).1.1, (h s).2))

lemma measurable_liftGridForecaster {G : Finset UnitI} (g0 : G) {T : ℕ}
    (f : PureGridForecaster G T) (t : Fin T) :
    Measurable (liftGridForecaster g0 f t) :=
  measurable_history_of_grid G (fun h => (f t (fun s => ((h s).1.getD g0, (h s).2))).1)

lemma playPrefix_liftGridForecaster {G : Finset UnitI} (g0 : G) {T : ℕ}
    (f : PureGridForecaster G T) (g : PureAdaptive T) :
    ∀ (k : ℕ) (hk : k ≤ T),
      playPrefix (liftGridForecaster g0 f) g k hk =
        fun i => let p := playGridPrefix f (restrictGridAdaptive g) k hk i; (p.1.1, p.2)
  | 0, _ => by
      funext i
      exact Fin.elim0 i
  | k + 1, hk => by
      have ih := playPrefix_liftGridForecaster g0 f g k (Nat.le_of_succ_le hk)
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [playPrefix, playGridPrefix, Fin.snoc_last, ih]
        have hproj : (fun s : Fin k =>
            ((toGridOpt G (playGridPrefix f (restrictGridAdaptive g) k (Nat.le_of_succ_le hk) s).1.1).getD g0,
              (playGridPrefix f (restrictGridAdaptive g) k (Nat.le_of_succ_le hk) s).2)) =
            playGridPrefix f (restrictGridAdaptive g) k (Nat.le_of_succ_le hk) := by
          funext s
          have hmem := (playGridPrefix f (restrictGridAdaptive g) k (Nat.le_of_succ_le hk) s).1.2
          simp [toGridOpt, hmem]
        simp [liftGridForecaster, restrictGridAdaptive, hproj]
      · intro j
        simp only [playPrefix, playGridPrefix, Fin.snoc_castSucc, ih]

theorem play_liftGridForecaster {G : Finset UnitI} (g0 : G) {T : ℕ}
    (f : PureGridForecaster G T) (g : PureAdaptive T) :
    play (liftGridForecaster g0 f) g = playGrid f (restrictGridAdaptive g) :=
  playPrefix_liftGridForecaster g0 f g T le_rfl

/-- **U1 (`finite_grid_minimax_reduction`)**:
Finite minimax reduction on any nonempty finite report grid `G`: if against every finite
distribution `q` over pure grid adaptive adversaries there is a pure grid forecaster whose
probability of exceeding `Θ` is at most `T^(-2)`, then there is a randomized forecaster `F*`
(supported on `G`) achieving tail probability `≤ T^(-2)` and expected score `≤ Θ + T^(-1)`
against every `G_ada : RandAdaptive T`, hence `V_a T ≤ Θ + T^(-1)`. -/
theorem finite_grid_minimax_reduction {G : Finset UnitI} (hG : G.Nonempty)
    {T : ℕ} (hT : 1 ≤ T) {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hminimax : ∀ q : PureGridAdaptive G T → ℝ,
      (∀ g, 0 ≤ q g) ∧ (∑ g, q g = 1) →
      ∃ f : PureGridForecaster G T,
        ∑ g : PureGridAdaptive G T,
          (if Θ < calScore (playGrid f g) then (1 : ℝ) else 0) * q g ≤ (T : ℝ) ^ (-2 : ℤ)) :
    ∃ F : RandForecaster T,
      (∀ G_ada : RandAdaptive T,
        (F.μ.prod G_ada.μ) {p | Θ < calScore (play (F.f p.1) (G_ada.g p.2))} ≤
          ENNReal.ofReal ((T : ℝ) ^ (-2 : ℤ))) ∧
      (∀ G_ada : RandAdaptive T,
        expScoreAda F G_ada ≤ Θ + (T : ℝ) ^ (-1 : ℤ)) ∧
      V_a T ≤ Θ + (T : ℝ) ^ (-1 : ℤ) := by
  let g0 : G := ⟨hG.choose, hG.choose_spec⟩
  have : Nonempty G := ⟨g0⟩
  let A : PureGridForecaster G T → PureGridAdaptive G T → ℝ :=
    fun f g => if Θ < calScore (playGrid f g) then 1 else 0
  obtain ⟨w, hw_nn, hw_sum, hw_bound⟩ := finite_minimax A ((T : ℝ) ^ (-2 : ℤ)) hminimax
  let fs : PureGridForecaster G T → PureForecaster T := fun f => liftGridForecaster g0 f
  have hmeas : ∀ f : PureGridForecaster G T, ∀ t : Fin T, Measurable (fs f t) :=
    fun f t => measurable_liftGridForecaster g0 f t
  have htail : ∀ g : PureAdaptive T,
      (∑ f : PureGridForecaster G T, if Θ < calScore (play (fs f) g) then w f else 0) ≤
        (T : ℝ) ^ (-2 : ℤ) := by
    intro g
    have heq :
        (∑ f : PureGridForecaster G T, if Θ < calScore (play (fs f) g) then w f else 0) =
          ∑ f : PureGridForecaster G T, w f * A f (restrictGridAdaptive g) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [fs, A]
      rw [play_liftGridForecaster g0 f g]
      by_cases h : Θ < calScore (playGrid f (restrictGridAdaptive g)) <;> simp [h]
    rw [heq]
    exact hw_bound (restrictGridAdaptive g)
  have hexp : ∀ g : PureAdaptive T,
      ∑ f : PureGridForecaster G T, w f * calScore (play (fs f) g) ≤ Θ + (T : ℝ) ^ (-1 : ℤ) := by
    intro g
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hstep : ∀ f : PureGridForecaster G T,
        w f * calScore (play (fs f) g) ≤
          w f * Θ + (T : ℝ) * (if Θ < calScore (play (fs f) g) then w f else 0) := by
      intro f
      by_cases hlt : Θ < calScore (play (fs f) g)
      · simp only [hlt, ↓reduceIte]
        have hleT : calScore (play (fs f) g) ≤ (T : ℝ) := calScore_le_T _
        have h1 : 0 ≤ w f * Θ := mul_nonneg (hw_nn f) hΘ
        have h2 : w f * calScore (play (fs f) g) ≤ w f * (T : ℝ) :=
          mul_le_mul_of_nonneg_left hleT (hw_nn f)
        linarith
      · simp only [hlt, ↓reduceIte, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt hlt) (hw_nn f)
    have hmul : (T : ℝ) * (T : ℝ) ^ (-2 : ℤ) = (T : ℝ) ^ (-1 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_two, zpow_one]
      field_simp [hTpos.ne']
    calc ∑ f : PureGridForecaster G T, w f * calScore (play (fs f) g)
        ≤ ∑ f : PureGridForecaster G T,
            (w f * Θ + (T : ℝ) * (if Θ < calScore (play (fs f) g) then w f else 0)) :=
          Finset.sum_le_sum fun f _ => hstep f
      _ = (∑ f : PureGridForecaster G T, w f) * Θ +
            (T : ℝ) * (∑ f : PureGridForecaster G T,
              if Θ < calScore (play (fs f) g) then w f else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 1 * Θ + (T : ℝ) * (T : ℝ) ^ (-2 : ℤ) := by
          rw [hw_sum]
          gcongr
          exact htail g
      _ = Θ + (T : ℝ) ^ (-1 : ℤ) := by rw [one_mul, hmul]
  refine ⟨finite_randForecaster_of_pmf w hw_nn hw_sum fs hmeas, ?_, ?_, ?_⟩
  · intro G_ada
    exact ada_finite_tail_upper_lift_ennreal w hw_nn hw_sum fs hmeas Θ ((T : ℝ) ^ (-2 : ℤ)) htail G_ada
  · intro G_ada
    exact expScoreAda_finite_le w hw_nn hw_sum fs hmeas (Θ + (T : ℝ) ^ (-1 : ℤ)) hexp G_ada
  · exact ada_finite_upper_lift w hw_nn hw_sum fs hmeas (Θ + (T : ℝ) ^ (-1 : ℤ)) hexp

/-! ## Section 2: Finite-Tree Supermartingale Concentration `U2` (Eq. 12) -/

/-- Elementary exponential quadratic upper bound on `[-1, 1]`: `exp x ≤ 1 + x + x^2`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 3) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hle : Real.exp x - (1 + x + x ^ 2 / 2) ≤ |x| ^ 3 * ((4 : ℝ) / (6 * 3)) := by
    have h1 := (abs_le.mp hb).2
    simpa [Nat.factorial] using h1
  have hcube : |x| ^ 3 ≤ x ^ 2 := by
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ ≤ 1 * |x| ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = x ^ 2 := by rw [one_mul, hsq]
  have hpos : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  nlinarith

/-- Prefix agreement between a full bit string `y : Fin T → Bool` and a length-`k` prefix `h`. -/
def prefEq {T k : ℕ} (hk : k ≤ T) (h : Fin k → Bool) (y : Fin T → Bool) : Prop :=
  ∀ i : Fin k, y ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = h i

/-- Total `P`-mass of all bit strings extending prefix `h`. -/
noncomputable def bitMass {T k : ℕ} (hk : k ≤ T) (P : (Fin T → Bool) → ℝ)
    (h : Fin k → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (prefEq hk h), P y

/-- Total `P`-mass of all bit strings extending `h` with `y t = true`. -/
noncomputable def bitMassTrue {T : ℕ} (P : (Fin T → Bool) → ℝ)
    (t : Fin T) (h : Fin t.1 → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => prefEq (Nat.le_of_lt t.2) h y ∧ y t = true), P y

/-- Conditional probability of `y t = true` given prefix `h` under bit law `P`. -/
noncomputable def bitCondProb {T : ℕ} (P : (Fin T → Bool) → ℝ)
    (t : Fin T) (h : Fin t.1 → Bool) : ℝ :=
  if bitMass (Nat.le_of_lt t.2) P h = 0 then 0
  else bitMassTrue P t h / bitMass (Nat.le_of_lt t.2) P h

lemma bitMass_nonneg {T k : ℕ} (hk : k ≤ T) {P : (Fin T → Bool) → ℝ}
    (hP_nn : ∀ y, 0 ≤ P y) (h : Fin k → Bool) :
    0 ≤ bitMass hk P h :=
  Finset.sum_nonneg fun y _ => hP_nn y

lemma bitMassTrue_nonneg {T : ℕ} {P : (Fin T → Bool) → ℝ}
    (hP_nn : ∀ y, 0 ≤ P y) (t : Fin T) (h : Fin t.1 → Bool) :
    0 ≤ bitMassTrue P t h :=
  Finset.sum_nonneg fun y _ => hP_nn y

lemma bitMassTrue_le_bitMass {T : ℕ} {P : (Fin T → Bool) → ℝ}
    (hP_nn : ∀ y, 0 ≤ P y) (t : Fin T) (h : Fin t.1 → Bool) :
    bitMassTrue P t h ≤ bitMass (Nat.le_of_lt t.2) P h := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hP_nn y)
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.1

lemma bitCondProb_bounds {T : ℕ} {P : (Fin T → Bool) → ℝ}
    (hP_nn : ∀ y, 0 ≤ P y) (t : Fin T) (h : Fin t.1 → Bool) :
    0 ≤ bitCondProb P t h ∧ bitCondProb P t h ≤ 1 := by
  unfold bitCondProb
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < bitMass (Nat.le_of_lt t.2) P h :=
      lt_of_le_of_ne (bitMass_nonneg _ hP_nn h) (Ne.symm h0)
    exact ⟨div_nonneg (bitMassTrue_nonneg hP_nn t h) hpos.le,
      (div_le_one hpos).mpr (bitMassTrue_le_bitMass hP_nn t h)⟩

/-- Exponential supermartingale value up to time `k` for a predictable indicator `ind`. -/
noncomputable def martVal {T : ℕ} (P : (Fin T → Bool) → ℝ)
    (ind : ∀ t : Fin T, (Fin t.1 → Bool) → Bool) (s : AcctSign) (lam : ℝ)
    (k : ℕ) (hk : k ≤ T) (y : Fin T → Bool) : ℝ :=
  Real.exp (∑ t : Fin k,
    let tT : Fin T := ⟨t.1, lt_of_lt_of_le t.2 hk⟩
    let h : Fin t.1 → Bool := fun i => y ⟨i.1, lt_trans i.2 tT.2⟩
    if ind tT h then
      s.val * lam * ((if y tT then (1 : ℝ) else 0) - bitCondProb P tT h) - lam ^ 2
    else 0)

private lemma martVal_congr_pref {T k : ℕ} (hk : k ≤ T) (P : (Fin T → Bool) → ℝ)
    (ind : ∀ t : Fin T, (Fin t.1 → Bool) → Bool) (s : AcctSign) (lam : ℝ)
    {y₁ y₂ : Fin T → Bool}
    (hpre : ∀ i : Fin k, y₁ ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = y₂ ⟨i.1, lt_of_lt_of_le i.2 hk⟩) :
    martVal P ind s lam k hk y₁ = martVal P ind s lam k hk y₂ := by
  unfold martVal
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : (fun i : Fin t.1 => y₁ ⟨i.1, lt_trans i.2 (lt_of_lt_of_le t.2 hk)⟩) =
      (fun i : Fin t.1 => y₂ ⟨i.1, lt_trans i.2 (lt_of_lt_of_le t.2 hk)⟩) := by
    funext i
    exact hpre ⟨i.1, lt_trans i.2 t.2⟩
  have h2 : y₁ ⟨t.1, lt_of_lt_of_le t.2 hk⟩ = y₂ ⟨t.1, lt_of_lt_of_le t.2 hk⟩ := hpre t
  simp only [h1, h2]

private lemma exp_step_cond_le_one {q lam : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (s : AcctSign) :
    Real.exp (-lam ^ 2) *
      (q * Real.exp (s.val * lam * (1 - q)) + (1 - q) * Real.exp (s.val * lam * (-q))) ≤ 1 := by
  have hs_abs : |s.val| = 1 := by cases s <;> norm_num [AcctSign.val]
  have hs_sq : s.val ^ 2 = 1 := by cases s <;> norm_num [AcctSign.val]
  have hx1 : |s.val * lam * (1 - q)| ≤ 1 := by
    rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_nonneg hlam0, abs_of_nonneg (by linarith)]
    nlinarith
  have hx0 : |s.val * lam * (-q)| ≤ 1 := by
    rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_nonneg hlam0, abs_neg, abs_of_nonneg hq0]
    nlinarith
  have he1 := exp_le_one_add_add_sq hx1
  have he0 := exp_le_one_add_add_sq hx0
  have hcomb :
      q * Real.exp (s.val * lam * (1 - q)) + (1 - q) * Real.exp (s.val * lam * (-q)) ≤
        1 + lam ^ 2 := by
    have hlin :
        q * (1 + s.val * lam * (1 - q) + (s.val * lam * (1 - q)) ^ 2) +
          (1 - q) * (1 + s.val * lam * (-q) + (s.val * lam * (-q)) ^ 2) =
          1 + lam ^ 2 * (q * (1 - q)) := by
      have : s.val ^ 2 = 1 := hs_sq
      calc q * (1 + s.val * lam * (1 - q) + (s.val * lam * (1 - q)) ^ 2) +
            (1 - q) * (1 + s.val * lam * (-q) + (s.val * lam * (-q)) ^ 2)
          = 1 + s.val ^ 2 * lam ^ 2 * (q * (1 - q)) := by ring
        _ = 1 + lam ^ 2 * (q * (1 - q)) := by rw [this, one_mul]
    have hqprod : q * (1 - q) ≤ 1 := by nlinarith
    have hbound1 :
        q * Real.exp (s.val * lam * (1 - q)) + (1 - q) * Real.exp (s.val * lam * (-q)) ≤
          q * (1 + s.val * lam * (1 - q) + (s.val * lam * (1 - q)) ^ 2) +
            (1 - q) * (1 + s.val * lam * (-q) + (s.val * lam * (-q)) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left he1 hq0) (mul_le_mul_of_nonneg_left he0 (by linarith))
    nlinarith [sq_nonneg lam]
  have hexp : 1 + lam ^ 2 ≤ Real.exp (lam ^ 2) := by
    linarith [Real.add_one_le_exp (lam ^ 2)]
  calc Real.exp (-lam ^ 2) *
        (q * Real.exp (s.val * lam * (1 - q)) + (1 - q) * Real.exp (s.val * lam * (-q)))
      ≤ Real.exp (-lam ^ 2) * Real.exp (lam ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans hcomb hexp) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma exp_supermartingale_fiber_step {T k : ℕ} (hk : k + 1 ≤ T)
    (P : (Fin T → Bool) → ℝ) (hP_nn : ∀ y, 0 ≤ P y)
    (ind : ∀ t : Fin T, (Fin t.1 → Bool) → Bool) (s : AcctSign)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (h : Fin k → Bool) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool =>
        (fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) = h),
        P y * martVal P ind s lam (k + 1) hk y ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin T → Bool =>
        (fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) = h),
        P y * martVal P ind s lam k (Nat.le_of_succ_le hk) y := by
  have hk' : k ≤ T := Nat.le_of_succ_le hk
  let proj : (Fin T → Bool) → (Fin k → Bool) := fun y i => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩
  let S : Finset (Fin T → Bool) := Finset.univ.filter (fun y => proj y = h)
  let tK : Fin T := ⟨k, hk⟩
  have hstep_eq : ∀ y ∈ S,
      martVal P ind s lam (k + 1) hk y =
        martVal P ind s lam k hk' y *
          Real.exp (if ind tK h then
            s.val * lam * ((if y tK then (1 : ℝ) else 0) - bitCondProb P tK h) - lam ^ 2
          else 0) := by
    intro y hy
    have hpy : proj y = h := (Finset.mem_filter.mp hy).2
    unfold martVal
    rw [Fin.sum_univ_castSucc, Real.exp_add]
    congr 2
    have hpref_y : (fun i : Fin k => y ⟨i.1, lt_trans i.2 hk⟩) = h := hpy
    simp only [Fin.val_last, hpref_y, tK]
  change ∑ y ∈ S, P y * martVal P ind s lam (k + 1) hk y ≤
    ∑ y ∈ S, P y * martVal P ind s lam k hk' y
  rw [Finset.sum_congr rfl fun y hy => by rw [hstep_eq y hy]]
  by_cases hind : ind tK h = true
  · simp only [hind, ↓reduceIte]
    by_cases hfib_ne : S.Nonempty
    · obtain ⟨y0, hy0⟩ := hfib_ne
      have hy0_eq : proj y0 = h := (Finset.mem_filter.mp hy0).2
      let mH : ℝ := martVal P ind s lam k hk' y0
      have hmH_nn : 0 ≤ mH := (Real.exp_pos _).le
      have hconst : ∀ y ∈ S, martVal P ind s lam k hk' y = mH := by
        intro y hy
        have hpy : proj y = h := (Finset.mem_filter.mp hy).2
        exact martVal_congr_pref hk' P ind s lam fun i =>
          (congrFun hpy i).trans (congrFun hy0_eq i).symm
      have hS_eq_pref : S = Finset.univ.filter (prefEq hk' h) := by
        ext y
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, prefEq, proj]
        exact ⟨fun h1 i => congrFun h1 i, fun h1 => funext h1⟩
      have hS_mass : ∑ y ∈ S, P y = bitMass hk' P h := by
        rw [hS_eq_pref]; rfl
      have hrhs : ∑ y ∈ S, P y * martVal P ind s lam k hk' y = bitMass hk' P h * mH := by
        rw [Finset.sum_congr rfl fun y hy => by rw [hconst y hy], ← Finset.sum_mul, hS_mass]
      rw [hrhs]
      by_cases hmass0 : bitMass hk' P h = 0
      · have hall0 : ∀ y ∈ S, P y = 0 := by
          intro y hy
          have hle : P y ≤ ∑ z ∈ S, P z := Finset.single_le_sum (fun z _ => hP_nn z) hy
          linarith [hP_nn y, hS_mass]
        rw [hmass0, zero_mul]
        exact le_of_eq (Finset.sum_eq_zero fun y hy => by rw [hall0 y hy, zero_mul])
      · have hmass_pos : 0 < bitMass hk' P h :=
          lt_of_le_of_ne (bitMass_nonneg hk' hP_nn h) (Ne.symm hmass0)
        let qH : ℝ := bitCondProb P tK h
        have hq_b := bitCondProb_bounds hP_nn tK h
        have hq_def : bitMassTrue P tK h = qH * bitMass hk' P h := by
          dsimp only [qH, bitCondProb]
          simp only [hmass0, ↓reduceIte]
          exact (div_mul_cancel₀ _ hmass0).symm
        let S1 := S.filter (fun y => y tK = true)
        let S0 := S.filter (fun y => y tK = false)
        have hS_disj : Disjoint S1 S0 := by
          rw [Finset.disjoint_filter]
          intro y _ h1 h0; rw [h1] at h0; exact Bool.noConfusion h0
        have hS_union : S1 ∪ S0 = S := by
          ext y
          simp only [S1, S0, Finset.mem_union, Finset.mem_filter]
          cases y tK <;> simp
        have hS1_mass : ∑ y ∈ S1, P y = qH * bitMass hk' P h := by
          have hS1_eq : S1 = Finset.univ.filter (fun y => prefEq hk' h y ∧ y tK = true) := by
            ext y
            simp only [S1, hS_eq_pref, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hS1_eq]
          exact hq_def
        have hS0_mass : ∑ y ∈ S0, P y = (1 - qH) * bitMass hk' P h := by
          have hsum_add : ∑ y ∈ S1, P y + ∑ y ∈ S0, P y = ∑ y ∈ S, P y := by
            rw [← Finset.sum_union hS_disj, hS_union]
          linarith [hS1_mass, hS_mass]
        have hsplit :
            ∑ y ∈ S, P y * (martVal P ind s lam k hk' y *
                Real.exp (s.val * lam * ((if y tK then (1 : ℝ) else 0) - qH) - lam ^ 2)) =
              (∑ y ∈ S1, P y) * (mH * Real.exp (s.val * lam * (1 - qH) - lam ^ 2)) +
              (∑ y ∈ S0, P y) * (mH * Real.exp (s.val * lam * (-qH) - lam ^ 2)) := by
          rw [← hS_union, Finset.sum_union hS_disj, Finset.sum_mul, Finset.sum_mul]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun y hy => ?_
            have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
            have hyt : y tK = true := (Finset.mem_filter.mp hy).2
            rw [hconst y hyS, hyt]; simp
          · refine Finset.sum_congr rfl fun y hy => ?_
            have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
            have hyf : y tK = false := (Finset.mem_filter.mp hy).2
            rw [hconst y hyS, hyf]; simp
        have h1 :
            ∑ y ∈ S, P y * (martVal P ind s lam k hk' y *
                Real.exp (s.val * lam * ((if y tK then (1 : ℝ) else 0) - bitCondProb P tK h) - lam ^ 2)) =
              qH * bitMass hk' P h * (mH * Real.exp (s.val * lam * (1 - qH) - lam ^ 2)) +
              (1 - qH) * bitMass hk' P h * (mH * Real.exp (s.val * lam * (-qH) - lam ^ 2)) := by
          rw [hsplit, hS1_mass, hS0_mass]
        rw [h1]
        have hexp1 : Real.exp (s.val * lam * (1 - qH) - lam ^ 2) =
            Real.exp (-lam ^ 2) * Real.exp (s.val * lam * (1 - qH)) := by
          rw [← Real.exp_add]; ring_nf
        have hexp0 : Real.exp (s.val * lam * (-qH) - lam ^ 2) =
            Real.exp (-lam ^ 2) * Real.exp (s.val * lam * (-qH)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp1, hexp0]
        have hfactor :
            qH * bitMass hk' P h * (mH * (Real.exp (-lam ^ 2) * Real.exp (s.val * lam * (1 - qH)))) +
              (1 - qH) * bitMass hk' P h * (mH * (Real.exp (-lam ^ 2) * Real.exp (s.val * lam * (-qH)))) =
            (bitMass hk' P h * mH) *
              (Real.exp (-lam ^ 2) *
                (qH * Real.exp (s.val * lam * (1 - qH)) + (1 - qH) * Real.exp (s.val * lam * (-qH)))) := by
          ring
        rw [hfactor]
        have hstep_le := exp_step_cond_le_one hq_b.1 hq_b.2 hlam0 hlam1 s
        calc (bitMass hk' P h * mH) *
              (Real.exp (-lam ^ 2) *
                (qH * Real.exp (s.val * lam * (1 - qH)) + (1 - qH) * Real.exp (s.val * lam * (-qH))))
            ≤ (bitMass hk' P h * mH) * 1 :=
              mul_le_mul_of_nonneg_left hstep_le (mul_nonneg hmass_pos.le hmH_nn)
          _ = bitMass hk' P h * mH := mul_one _
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hfib_ne
      simp [hempty]
  · simp [hind]

/-- Finite-tree exponential supermartingale expectation bound: `E_P[M_k] ≤ 1` for every `k ≤ T`. -/
theorem exp_supermartingale_le_one {T : ℕ} (P : (Fin T → Bool) → ℝ)
    (hP_nn : ∀ y, 0 ≤ P y) (hP_sum : ∑ y : Fin T → Bool, P y = 1)
    (ind : ∀ t : Fin T, (Fin t.1 → Bool) → Bool) (s : AcctSign)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ T), ∑ y : Fin T → Bool, P y * martVal P ind s lam k hk y ≤ 1
  | 0, _ => by
      simp [martVal, hP_sum]
  | k + 1, hk => by
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      have ih := exp_supermartingale_le_one P hP_nn hP_sum ind s hlam0 hlam1 k hk'
      let proj : (Fin T → Bool) → (Fin k → Bool) :=
        fun y i => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩
      calc ∑ y : Fin T → Bool, P y * martVal P ind s lam (k + 1) hk y
          = ∑ h : Fin k → Bool, ∑ y ∈ Finset.univ.filter (fun y => proj y = h),
              P y * martVal P ind s lam (k + 1) hk y := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        _ ≤ ∑ h : Fin k → Bool, ∑ y ∈ Finset.univ.filter (fun y => proj y = h),
              P y * martVal P ind s lam k hk' y :=
            Finset.sum_le_sum fun h _ => exp_supermartingale_fiber_step hk P hP_nn ind s hlam0 hlam1 h
        _ = ∑ y : Fin T → Bool, P y * martVal P ind s lam k hk' y :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        _ ≤ 1 := ih

/-- Good concentration event (Eq. 12) on a bit string `y : Fin T → Bool`. -/
def GoodConcEvent {T : ℕ} (qFun : ∀ t : Fin T, (Fin t.1 → Bool) → ℝ)
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T) (y : Fin T → Bool) : Prop :=
  ∀ (a : GridAcct T) (t1 t2 : Fin T), t1 ≤ t2 →
    let S := Finset.univ.filter fun t : Fin T =>
      t1 ≤ t ∧ t ≤ t2 ∧ act t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) = a
    |∑ t ∈ S, ((if y t then (1 : ℝ) else 0) - qFun t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩))| ≤
      (S.card : ℝ) / (8 * (acctRes a : ℝ)) + 128 * (acctRes a : ℝ) * Real.log (2 * (T : ℝ))

/-- Single-account, single-interval, single-sign failure bound `(2T)^(-16)` via Markov. -/
private lemma single_interval_tail_bound {T : ℕ} (hT : 1 ≤ T)
    (P : (Fin T → Bool) → ℝ) (hP_nn : ∀ y, 0 ≤ P y) (hP_sum : ∑ y : Fin T → Bool, P y = 1)
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    (a : GridAcct T) (t1 t2 : Fin T) (s : AcctSign) :
    ∑ y : Fin T → Bool,
      (if (let S := Finset.univ.filter fun t : Fin T =>
            t1 ≤ t ∧ t ≤ t2 ∧ act t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) = a
          (S.card : ℝ) / (8 * (acctRes a : ℝ)) + 128 * (acctRes a : ℝ) * Real.log (2 * (T : ℝ)) <
            s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) -
              bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)))
       then P y else 0) ≤
      ((2 * (T : ℝ)) ^ (16 : ℕ))⁻¹ := by
  let n : ℝ := (acctRes a : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (acctRes_pos a)
  have hn_ge1 : 1 ≤ n := by
    dsimp only [n]
    have h1 : 1 ≤ acctRes a := acctRes_pos a
    exact_mod_cast h1
  let lam : ℝ := 1 / (8 * n)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    rw [div_le_one (by positivity)]
    linarith
  let ind : ∀ t : Fin T, (Fin t.1 → Bool) → Bool :=
    fun t h => decide (t1 ≤ t ∧ t ≤ t2 ∧ act t h = a)
  have hE := exp_supermartingale_le_one P hP_nn hP_sum ind s hlam0 hlam1 T le_rfl
  have h2T_pos : (0 : ℝ) < 2 * (T : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (2 * (T : ℝ)) ^ (16 : ℕ) := by positivity
  suffices hmul :
      ((2 * (T : ℝ)) ^ (16 : ℕ)) *
        (∑ y : Fin T → Bool,
          if (let S := Finset.univ.filter fun t : Fin T =>
                t1 ≤ t ∧ t ≤ t2 ∧ act t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) = a
              (S.card : ℝ) / (8 * n) + 128 * n * Real.log (2 * (T : ℝ)) <
                s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) -
                  bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)))
          then P y else 0) ≤ 1 by
    calc ∑ y : Fin T → Bool,
          (if (let S := Finset.univ.filter fun t : Fin T =>
                t1 ≤ t ∧ t ≤ t2 ∧ act t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) = a
              (S.card : ℝ) / (8 * n) + 128 * n * Real.log (2 * (T : ℝ)) <
                s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) -
                  bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)))
           then P y else 0)
        = ((2 * (T : ℝ)) ^ (16 : ℕ))⁻¹ *
            (((2 * (T : ℝ)) ^ (16 : ℕ)) *
              (∑ y : Fin T → Bool,
                if (let S := Finset.univ.filter fun t : Fin T =>
                      t1 ≤ t ∧ t ≤ t2 ∧ act t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) = a
                    (S.card : ℝ) / (8 * n) + 128 * n * Real.log (2 * (T : ℝ)) <
                      s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) -
                        bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)))
                then P y else 0)) := by
          rw [inv_mul_cancel_left₀ hpow_pos.ne']
      _ ≤ ((2 * (T : ℝ)) ^ (16 : ℕ))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpow_pos.le)
      _ = ((2 * (T : ℝ)) ^ (16 : ℕ))⁻¹ := mul_one _
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) hE
  dsimp only
  split_ifs with hbad
  · set S := Finset.univ.filter fun t : Fin T =>
      t1 ≤ t ∧ t ≤ t2 ∧ act t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) = a
    have hmart_eq :
        martVal P ind s lam T le_rfl y =
          Real.exp (lam * (s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) -
              bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩))) - lam ^ 2 * (S.card : ℝ)) := by
      unfold martVal
      congr 1
      have h1 :
          (∑ t : Fin T,
            if ind t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) then
              s.val * lam * ((if y t then (1 : ℝ) else 0) -
                bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)) - lam ^ 2
            else 0) =
          ∑ t ∈ S, (s.val * lam * ((if y t then (1 : ℝ) else 0) -
              bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)) - lam ^ 2) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t; simp [S, ind]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h2 :
          ∑ t ∈ S, s.val * lam * ((if y t then (1 : ℝ) else 0) -
              bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)) =
            lam * (s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) -
              bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [h2]; ring
    have hexp_ge : (2 * (T : ℝ)) ^ (16 : ℕ) ≤ martVal P ind s lam T le_rfl y := by
      rw [hmart_eq]
      have hpow_exp : (2 * (T : ℝ)) ^ (16 : ℕ) = Real.exp (16 * Real.log (2 * (T : ℝ))) := by
        rw [← Real.exp_log hpow_pos, Real.log_pow]
        norm_num
      rw [hpow_exp]
      apply Real.exp_le_exp.mpr
      have hlam_pos : 0 < lam := by positivity
      have hmul_bad :
          lam * ((S.card : ℝ) / (8 * n) + 128 * n * Real.log (2 * (T : ℝ))) <
            lam * (s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) -
              bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩))) :=
        mul_lt_mul_of_pos_left hbad hlam_pos
      have hlhs :
          lam * ((S.card : ℝ) / (8 * n) + 128 * n * Real.log (2 * (T : ℝ))) -
            lam ^ 2 * (S.card : ℝ) = 16 * Real.log (2 * (T : ℝ)) := by
        dsimp only [lam]
        field_simp [hn_pos.ne']
        ring
      linarith
    calc (2 * (T : ℝ)) ^ (16 : ℕ) * P y = P y * (2 * (T : ℝ)) ^ (16 : ℕ) := mul_comm _ _
      _ ≤ P y * martVal P ind s lam T le_rfl y :=
          mul_le_mul_of_nonneg_left hexp_ge (hP_nn y)
  · rw [mul_zero]
    exact mul_nonneg (hP_nn y) (Real.exp_pos _).le

/-- **U2 (Bit-law form)**: Union bound over all `< 3N` accounts, `2` signs, and `T^2` intervals. -/
theorem supermartingale_concentration_bits {T : ℕ} (hT : 1 ≤ T)
    (P : (Fin T → Bool) → ℝ) (hP_nn : ∀ y, 0 ≤ P y) (hP_sum : ∑ y : Fin T → Bool, P y = 1)
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T) :
    ∑ y : Fin T → Bool,
      (if ¬ GoodConcEvent (bitCondProb P) act y then (1 : ℝ) else 0) * P y ≤
        (T : ℝ) ^ (-2 : ℤ) := by
  let badAt (a : GridAcct T) (t1 t2 : Fin T) (s : AcctSign) (y : Fin T → Bool) : Prop :=
    let S := Finset.univ.filter fun t : Fin T =>
      t1 ≤ t ∧ t ≤ t2 ∧ act t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) = a
    (S.card : ℝ) / (8 * (acctRes a : ℝ)) + 128 * (acctRes a : ℝ) * Real.log (2 * (T : ℝ)) <
      s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) -
        bitCondProb P t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩))
  have hpoint : ∀ y : Fin T → Bool,
      (if ¬ GoodConcEvent (bitCondProb P) act y then (1 : ℝ) else 0) * P y ≤
        ∑ a : GridAcct T, ∑ t1 : Fin T, ∑ t2 : Fin T, ∑ s : AcctSign,
          if badAt a t1 t2 s y then P y else 0 := by
    intro y
    by_cases hgood : GoodConcEvent (bitCondProb P) act y
    · simp only [hgood, not_true_eq_false, ↓reduceIte, zero_mul]
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      split_ifs <;> [exact hP_nn y; exact le_rfl]
    · simp only [hgood, not_false_eq_true, ↓reduceIte, one_mul]
      unfold GoodConcEvent at hgood
      push Not at hgood
      obtain ⟨a, t1, t2, _, hlt⟩ := hgood
      have hlt' := not_le.mp hlt
      have hsign : ∃ s : AcctSign, badAt a t1 t2 s y := by
        dsimp only [badAt]
        rcases lt_abs.mp hlt' with hpos | hneg
        · exact ⟨.pos, by simpa [AcctSign.val] using hpos⟩
        · exact ⟨.neg, by simpa [AcctSign.val] using hneg⟩
      obtain ⟨s, hs⟩ := hsign
      have hterm_nn : ∀ a' t1' t2' s', (0 : ℝ) ≤ if badAt a' t1' t2' s' y then P y else 0 :=
        fun _ _ _ _ => by split_ifs <;> [exact hP_nn y; exact le_rfl]
      have h1 : P y ≤ ∑ s' : AcctSign, if badAt a t1 t2 s' y then P y else 0 := by
        have hle := Finset.single_le_sum
          (f := fun s' : AcctSign => if badAt a t1 t2 s' y then P y else 0)
          (fun s' _ => hterm_nn a t1 t2 s') (Finset.mem_univ s)
        simpa [hs] using hle
      have h2 : (∑ s' : AcctSign, if badAt a t1 t2 s' y then P y else 0) ≤
          ∑ t2' : Fin T, ∑ s' : AcctSign, if badAt a t1 t2' s' y then P y else 0 :=
        Finset.single_le_sum
          (f := fun t2' : Fin T => ∑ s' : AcctSign, if badAt a t1 t2' s' y then P y else 0)
          (fun t2' _ => Finset.sum_nonneg fun s' _ => hterm_nn a t1 t2' s')
          (Finset.mem_univ t2)
      have h3 : (∑ t2' : Fin T, ∑ s' : AcctSign, if badAt a t1 t2' s' y then P y else 0) ≤
          ∑ t1' : Fin T, ∑ t2' : Fin T, ∑ s' : AcctSign, if badAt a t1' t2' s' y then P y else 0 :=
        Finset.single_le_sum
          (f := fun t1' : Fin T => ∑ t2' : Fin T, ∑ s' : AcctSign, if badAt a t1' t2' s' y then P y else 0)
          (fun t1' _ => Finset.sum_nonneg fun t2' _ => Finset.sum_nonneg fun s' _ => hterm_nn a t1' t2' s')
          (Finset.mem_univ t1)
      have h4 : (∑ t1' : Fin T, ∑ t2' : Fin T, ∑ s' : AcctSign,
            if badAt a t1' t2' s' y then P y else 0) ≤
          ∑ a' : GridAcct T, ∑ t1' : Fin T, ∑ t2' : Fin T, ∑ s' : AcctSign,
            if badAt a' t1' t2' s' y then P y else 0 :=
        Finset.single_le_sum
          (f := fun a' : GridAcct T => ∑ t1' : Fin T, ∑ t2' : Fin T, ∑ s' : AcctSign,
            if badAt a' t1' t2' s' y then P y else 0)
          (fun a' _ => Finset.sum_nonneg fun t1' _ => Finset.sum_nonneg fun t2' _ =>
            Finset.sum_nonneg fun s' _ => hterm_nn a' t1' t2' s')
          (Finset.mem_univ a)
      linarith
  calc ∑ y : Fin T → Bool,
        (if ¬ GoodConcEvent (bitCondProb P) act y then (1 : ℝ) else 0) * P y
      ≤ ∑ y : Fin T → Bool, ∑ a : GridAcct T, ∑ t1 : Fin T, ∑ t2 : Fin T, ∑ s : AcctSign,
          if badAt a t1 t2 s y then P y else 0 :=
        Finset.sum_le_sum fun y _ => hpoint y
    _ = ∑ a : GridAcct T, ∑ t1 : Fin T, ∑ t2 : Fin T, ∑ s : AcctSign,
          ∑ y : Fin T → Bool, if badAt a t1 t2 s y then P y else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t2 _ => ?_
        exact Finset.sum_comm
    _ ≤ ∑ _a : GridAcct T, ∑ _t1 : Fin T, ∑ _t2 : Fin T, ∑ _s : AcctSign,
          ((2 * (T : ℝ)) ^ (16 : ℕ))⁻¹ := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t1 _ =>
          Finset.sum_le_sum fun t2 _ => Finset.sum_le_sum fun s _ => ?_
        exact single_interval_tail_bound hT P hP_nn hP_sum act a t1 t2 s
    _ = (Fintype.card (GridAcct T) : ℝ) * (T : ℝ) * (T : ℝ) * 2 * ((2 * (T : ℝ)) ^ (16 : ℕ))⁻¹ := by
        simp [card_acctSign]
        ring
    _ ≤ (T : ℝ) ^ (-2 : ℤ) := by
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        have hcard : (Fintype.card (GridAcct T) : ℝ) ≤ 3 * (T : ℝ) := by
          have h1 : Fintype.card (GridAcct T) ≤ 3 * dyadicN T := le_of_lt (card_gridAcct_lt T)
          have h2 : 3 * dyadicN T ≤ 3 * T := Nat.mul_le_mul_left 3 (dyadicN_le_T hT)
          exact_mod_cast le_trans h1 h2
        have hpow_pos : (0 : ℝ) < (2 * (T : ℝ)) ^ (16 : ℕ) := by positivity
        rw [zpow_neg, zpow_two, ← div_eq_mul_inv, ← one_div]
        rw [div_le_div_iff₀ hpow_pos (by positivity)]
        have hTpow : (T : ℝ) ^ (5 : ℕ) ≤ (T : ℝ) ^ (16 : ℕ) :=
          pow_le_pow_right₀ hTge1 (by decide)
        have h1 : (Fintype.card (GridAcct T) : ℝ) * (T : ℝ) * (T : ℝ) * 2 * ((T : ℝ) * (T : ℝ)) ≤
            6 * (T : ℝ) ^ (5 : ℕ) := by
          have hnn : 0 ≤ (T : ℝ) * (T : ℝ) * 2 * ((T : ℝ) * (T : ℝ)) := by positivity
          calc (Fintype.card (GridAcct T) : ℝ) * (T : ℝ) * (T : ℝ) * 2 * ((T : ℝ) * (T : ℝ))
              = (Fintype.card (GridAcct T) : ℝ) * ((T : ℝ) * (T : ℝ) * 2 * ((T : ℝ) * (T : ℝ))) := by ring
            _ ≤ (3 * (T : ℝ)) * ((T : ℝ) * (T : ℝ) * 2 * ((T : ℝ) * (T : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard hnn
            _ = 6 * (T : ℝ) ^ (5 : ℕ) := by ring
        have h2 : (2 * (T : ℝ)) ^ (16 : ℕ) = 65536 * (T : ℝ) ^ (16 : ℕ) := by
          rw [mul_pow]; norm_num
        rw [one_mul, h2]
        nlinarith [pow_nonneg hTpos.le (5 : ℕ)]

/-! ### Conditional probability on `PureGridAdaptive` and `U2` (`supermartingale_concentration`) -/

/-- Set of pure grid adaptive adversaries consistent with a partial grid trajectory `hist`. -/
noncomputable def compatSet {G : Finset UnitI} {T k : ℕ} (hk : k ≤ T) (hist : Fin k → G × Bool) :
    Finset (PureGridAdaptive G T) :=
  Finset.univ.filter fun g =>
    ∀ s : Fin k, g ⟨s.1, lt_of_lt_of_le s.2 hk⟩ (fun r : Fin s.1 => hist ⟨r.1, lt_trans r.2 s.2⟩) =
      (hist s).2

/-- Real-valued conditional probability of bit `true` at step `k` given partial trajectory `hist`. -/
noncomputable def condProbVal {G : Finset UnitI} {T k : ℕ}
    (q : PureGridAdaptive G T → ℝ) (hk : k < T) (hist : Fin k → G × Bool) : ℝ :=
  let S := compatSet (Nat.le_of_lt hk) hist
  let denom := ∑ g ∈ S, q g
  let numer := ∑ g ∈ S.filter (fun g => g ⟨k, hk⟩ hist = true), q g
  if denom = 0 then 0 else numer / denom

lemma condProbVal_bounds {G : Finset UnitI} {T k : ℕ}
    {q : PureGridAdaptive G T → ℝ} (hq_nn : ∀ g, 0 ≤ q g)
    (hk : k < T) (hist : Fin k → G × Bool) :
    0 ≤ condProbVal q hk hist ∧ condProbVal q hk hist ≤ 1 := by
  unfold condProbVal
  dsimp only
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hden_nn : 0 ≤ ∑ g ∈ compatSet (Nat.le_of_lt hk) hist, q g :=
      Finset.sum_nonneg fun g _ => hq_nn g
    have hden_pos : 0 < ∑ g ∈ compatSet (Nat.le_of_lt hk) hist, q g :=
      lt_of_le_of_ne hden_nn (Ne.symm h0)
    have hnum_nn : 0 ≤ ∑ g ∈ (compatSet (Nat.le_of_lt hk) hist).filter (fun g => g ⟨k, hk⟩ hist = true), q g :=
      Finset.sum_nonneg fun g _ => hq_nn g
    have hnum_le : ∑ g ∈ (compatSet (Nat.le_of_lt hk) hist).filter (fun g => g ⟨k, hk⟩ hist = true), q g ≤
        ∑ g ∈ compatSet (Nat.le_of_lt hk) hist, q g :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun g _ _ => hq_nn g)
    exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).mpr hnum_le⟩

/-- `UnitI`-valued conditional probability of bit `true` at step `k` given partial trajectory `hist`. -/
noncomputable def condProb {G : Finset UnitI} {T k : ℕ}
    (q : PureGridAdaptive G T → ℝ) (hq_nn : ∀ g, 0 ≤ q g)
    (hk : k < T) (hist : Fin k → G × Bool) : UnitI :=
  ⟨condProbVal q hk hist, condProbVal_bounds hq_nn hk hist⟩

/-- Pure grid forecaster induced by a predictable account-selection rule `act`. -/
noncomputable def forecasterOfAct {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T) :
    PureGridForecaster (dyadicGrid T) T :=
  fun t h => acctReportGrid (act t (fun i => (h i).2))

/-- Partial grid trajectory determined by a predictable account rule `act` and past bits `y`. -/
noncomputable def histOfAct {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    (k : ℕ) (hk : k ≤ T) (y : Fin k → Bool) : Fin k → dyadicGrid T × Bool :=
  fun s =>
    (acctReportGrid (act ⟨s.1, lt_of_lt_of_le s.2 hk⟩ (fun i => y ⟨i.1, lt_trans i.2 s.2⟩)), y s)

/-- Realized bit string from playing `forecasterOfAct act` against `g`. -/
noncomputable def bitsOfPlay {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    (g : PureGridAdaptive (dyadicGrid T) T) : Fin T → Bool :=
  fun t => (playGrid (forecasterOfAct act) g t).2

lemma playGridPrefix_forecasterOfAct {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    (g : PureGridAdaptive (dyadicGrid T) T) :
    ∀ (k : ℕ) (hk : k ≤ T),
      playGridPrefix (forecasterOfAct act) g k hk =
        histOfAct act k hk (fun i => (playGridPrefix (forecasterOfAct act) g k hk i).2)
  | 0, _ => by
      funext i; exact Fin.elim0 i
  | k + 1, hk => by
      have ih := playGridPrefix_forecasterOfAct act g k (Nat.le_of_succ_le hk)
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [playGridPrefix, Fin.snoc_last, histOfAct, forecasterOfAct, Fin.val_last]
        have hbits : (fun j : Fin k => (playGridPrefix (forecasterOfAct act) g k (Nat.le_of_succ_le hk) j).2) =
            (fun j : Fin k =>
              (Fin.snoc (α := fun _ => dyadicGrid T × Bool)
                (playGridPrefix (forecasterOfAct act) g k (Nat.le_of_succ_le hk))
                (acctReportGrid (act ⟨k, hk⟩ fun r => (playGridPrefix (forecasterOfAct act) g k (Nat.le_of_succ_le hk) r).2),
                  g ⟨k, hk⟩ (playGridPrefix (forecasterOfAct act) g k (Nat.le_of_succ_le hk)))
                ⟨j.1, lt_trans j.2 (Nat.lt_succ_self k)⟩).2) := by
          funext j
          have hfin : (⟨j.1, lt_trans j.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = j.castSucc := rfl
          rw [hfin, Fin.snoc_castSucc]
        rw [← hbits]
      · intro j
        simp only [playGridPrefix, Fin.snoc_castSucc, histOfAct, Fin.val_castSucc]
        have hj := congrFun ih j
        simp only [histOfAct] at hj
        have hbits : (fun r : Fin j.1 =>
            (Fin.snoc (α := fun _ => dyadicGrid T × Bool)
              (playGridPrefix (forecasterOfAct act) g k (Nat.le_of_succ_le hk))
              (forecasterOfAct act ⟨k, hk⟩ (playGridPrefix (forecasterOfAct act) g k (Nat.le_of_succ_le hk)),
                g ⟨k, hk⟩ (playGridPrefix (forecasterOfAct act) g k (Nat.le_of_succ_le hk)))
              ⟨r.1, lt_trans r.2 (lt_trans j.2 (Nat.lt_succ_self k))⟩).2) =
            (fun r : Fin j.1 =>
              (playGridPrefix (forecasterOfAct act) g k (Nat.le_of_succ_le hk) ⟨r.1, lt_trans r.2 j.2⟩).2) := by
          funext r
          have hfin : (⟨r.1, lt_trans r.2 (lt_trans j.2 (Nat.lt_succ_self k))⟩ : Fin (k + 1)) =
              (⟨r.1, lt_trans r.2 j.2⟩ : Fin k).castSucc := rfl
          rw [hfin, Fin.snoc_castSucc]
        rw [hbits]
        exact hj

private lemma playGridPrefix_mono {G : Finset UnitI} {T : ℕ}
    (f : PureGridForecaster G T) (g : PureGridAdaptive G T) :
    ∀ (m' : ℕ) (hm' : m' ≤ T) (m : ℕ) (hm : m ≤ m') (i : Fin m),
      playGridPrefix f g m (le_trans hm hm') i =
        playGridPrefix f g m' hm' ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  | 0, _, m, hm, i => by
      have : m = 0 := Nat.eq_zero_of_le_zero hm
      subst this; exact Fin.elim0 i
  | m' + 1, hm', m, hm, i => by
      by_cases hmeq : m = m' + 1
      · subst hmeq; rfl
      · have hle : m ≤ m' := Nat.le_of_lt_succ (lt_of_le_of_ne hm hmeq)
        have hprev := playGridPrefix_mono f g m' (Nat.le_of_succ_le hm') m hle i
        rw [hprev]
        have hfin : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin (m' + 1)) =
            (⟨i.1, lt_of_lt_of_le i.2 hle⟩ : Fin m').castSucc := rfl
        dsimp only [playGridPrefix]
        rw [hfin, Fin.snoc_castSucc]

lemma playGridPrefix_ext_le {G : Finset UnitI} {T : ℕ}
    (f : PureGridForecaster G T) (g : PureGridAdaptive G T)
    (k : ℕ) (hk : k ≤ T) (j : Fin k) :
    playGridPrefix f g k hk j = playGridPrefix f g T le_rfl ⟨j.1, lt_of_lt_of_le j.2 hk⟩ :=
  playGridPrefix_mono f g T le_rfl k hk j

lemma playGrid_snd_eq {G : Finset UnitI} {T : ℕ}
    (f : PureGridForecaster G T) (g : PureGridAdaptive G T) (t : Fin T) :
    (playGrid f g t).2 = g t (playGridPrefix f g t.1 (Nat.le_of_lt t.2)) := by
  have hstep := playGridPrefix_ext_le f g (t.1 + 1) t.2 (Fin.last t.1)
  have hfin : (⟨(Fin.last t.1).1, lt_of_lt_of_le (Fin.last t.1).2 t.2⟩ : Fin T) = t := by
    ext; simp
  rw [hfin] at hstep
  unfold playGrid
  dsimp only
  rw [← hstep]
  simp [playGridPrefix, Fin.snoc_last]

lemma compatSet_iff_bitsOfPlay {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    (g : PureGridAdaptive (dyadicGrid T) T) :
    ∀ (k : ℕ) (hk : k ≤ T) (h : Fin k → Bool),
      g ∈ compatSet hk (histOfAct act k hk h) ↔ prefEq hk h (bitsOfPlay act g)
  | 0, _, _ => by
      simp [compatSet, prefEq]
  | k + 1, hk, h => by
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      let h' : Fin k → Bool := fun i => h (Fin.castSucc i)
      have ih := compatSet_iff_bitsOfPlay act g k hk' h'
      have hhist_sub :
          (fun r : Fin k => histOfAct act (k + 1) hk h ⟨r.1, lt_trans r.2 (Nat.lt_succ_self k)⟩) =
            histOfAct act k hk' h' := rfl
      constructor
      · intro hg
        simp only [compatSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        have hg' : g ∈ compatSet hk' (histOfAct act k hk' h') := by
          simp only [compatSet, Finset.mem_filter, Finset.mem_univ, true_and]
          intro s
          simpa [histOfAct, h'] using hg (Fin.castSucc s)
        have hpref' : prefEq hk' h' (bitsOfPlay act g) := ih.mp hg'
        have hplay_eq : playGridPrefix (forecasterOfAct act) g k hk' = histOfAct act k hk' h' := by
          rw [playGridPrefix_forecasterOfAct act g k hk']
          congr 1
          funext i
          have h1 := playGridPrefix_ext_le (forecasterOfAct act) g k hk' i
          have h2 : (playGridPrefix (forecasterOfAct act) g k hk' i).2 =
              bitsOfPlay act g ⟨i.1, lt_of_lt_of_le i.2 hk'⟩ := by
            simp [bitsOfPlay, playGrid, h1]
          rw [h2]
          exact hpref' i
        have hlast : bitsOfPlay act g ⟨k, hk⟩ = h (Fin.last k) := by
          have hb : bitsOfPlay act g ⟨k, hk⟩ =
              g ⟨k, hk⟩ (playGridPrefix (forecasterOfAct act) g k hk') :=
            playGrid_snd_eq (forecasterOfAct act) g ⟨k, hk⟩
          rw [hb, hplay_eq, ← hhist_sub]
          exact hg (Fin.last k)
        intro i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast
        · intro j; exact hpref' j
      · intro hpref
        have hpref' : prefEq hk' h' (bitsOfPlay act g) := fun i => hpref (Fin.castSucc i)
        have hg' : g ∈ compatSet hk' (histOfAct act k hk' h') := ih.mpr hpref'
        simp only [compatSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
        have hplay_eq : playGridPrefix (forecasterOfAct act) g k hk' = histOfAct act k hk' h' := by
          rw [playGridPrefix_forecasterOfAct act g k hk']
          congr 1
          funext i
          have h1 := playGridPrefix_ext_le (forecasterOfAct act) g k hk' i
          have h2 : (playGridPrefix (forecasterOfAct act) g k hk' i).2 =
              bitsOfPlay act g ⟨i.1, lt_of_lt_of_le i.2 hk'⟩ := by
            simp [bitsOfPlay, playGrid, h1]
          rw [h2]
          exact hpref' i
        intro s
        refine Fin.lastCases ?_ ?_ s
        · have hlast : bitsOfPlay act g ⟨k, hk⟩ = h (Fin.last k) := hpref (Fin.last k)
          have hb : bitsOfPlay act g ⟨k, hk⟩ =
              g ⟨k, hk⟩ (playGridPrefix (forecasterOfAct act) g k hk') :=
            playGrid_snd_eq (forecasterOfAct act) g ⟨k, hk⟩
          rw [hplay_eq, ← hhist_sub] at hb
          exact hb.symm.trans hlast
        · intro j
          simpa [histOfAct, h'] using hg' j

/-- Pushforward of an adversary law `q` to a distribution on bit strings `Fin T → Bool`. -/
noncomputable def pushforwardBits {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    (q : PureGridAdaptive (dyadicGrid T) T → ℝ) (y : Fin T → Bool) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g => bitsOfPlay act g = y), q g

lemma pushforwardBits_nonneg {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    {q : PureGridAdaptive (dyadicGrid T) T → ℝ} (hq_nn : ∀ g, 0 ≤ q g) (y : Fin T → Bool) :
    0 ≤ pushforwardBits act q y :=
  Finset.sum_nonneg fun g _ => hq_nn g

lemma pushforwardBits_sum {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    {q : PureGridAdaptive (dyadicGrid T) T → ℝ} (hq_sum : ∑ g, q g = 1) :
    ∑ y : Fin T → Bool, pushforwardBits act q y = 1 := by
  unfold pushforwardBits
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  exact hq_sum

lemma condProbVal_eq_bitCondProb {T : ℕ}
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T)
    (q : PureGridAdaptive (dyadicGrid T) T → ℝ)
    (t : Fin T) (h : Fin t.1 → Bool) :
    condProbVal q t.2 (histOfAct act t.1 (Nat.le_of_lt t.2) h) =
      bitCondProb (pushforwardBits act q) t h := by
  unfold condProbVal bitCondProb bitMass bitMassTrue pushforwardBits
  have hden :
      ∑ g ∈ compatSet (Nat.le_of_lt t.2) (histOfAct act t.1 (Nat.le_of_lt t.2) h), q g =
        ∑ y ∈ Finset.univ.filter (prefEq (Nat.le_of_lt t.2) h),
          ∑ g ∈ Finset.univ.filter (fun g => bitsOfPlay act g = y), q g := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        compatSet_iff_bitsOfPlay]
      constructor
      · intro hp; exact ⟨bitsOfPlay act g, hp, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro g _ h1 h2; exact hne (h1.symm.trans h2)
  have hnum :
      ∑ g ∈ (compatSet (Nat.le_of_lt t.2) (histOfAct act t.1 (Nat.le_of_lt t.2) h)).filter
            (fun g => g t (histOfAct act t.1 (Nat.le_of_lt t.2) h) = true), q g =
        ∑ y ∈ Finset.univ.filter (fun y => prefEq (Nat.le_of_lt t.2) h y ∧ y t = true),
          ∑ g ∈ Finset.univ.filter (fun g => bitsOfPlay act g = y), q g := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        compatSet_iff_bitsOfPlay]
      constructor
      · rintro ⟨hp, hgt⟩
        refine ⟨bitsOfPlay act g, ⟨hp, ?_⟩, rfl⟩
        have hplay_eq : playGridPrefix (forecasterOfAct act) g t.1 (Nat.le_of_lt t.2) =
            histOfAct act t.1 (Nat.le_of_lt t.2) h := by
          rw [playGridPrefix_forecasterOfAct act g t.1 (Nat.le_of_lt t.2)]
          congr 1
          funext i
          have h1 := playGridPrefix_ext_le (forecasterOfAct act) g t.1 (Nat.le_of_lt t.2) i
          have h2 : (playGridPrefix (forecasterOfAct act) g t.1 (Nat.le_of_lt t.2) i).2 =
              bitsOfPlay act g ⟨i.1, lt_trans i.2 t.2⟩ := by
            simp [bitsOfPlay, playGrid, h1]
          rw [h2]; exact hp i
        have hb : bitsOfPlay act g t =
            g t (playGridPrefix (forecasterOfAct act) g t.1 (Nat.le_of_lt t.2)) :=
          playGrid_snd_eq (forecasterOfAct act) g t
        rw [hb, hplay_eq]
        exact hgt
      · rintro ⟨y, ⟨hp, hyt⟩, rfl⟩
        refine ⟨hp, ?_⟩
        have hplay_eq : playGridPrefix (forecasterOfAct act) g t.1 (Nat.le_of_lt t.2) =
            histOfAct act t.1 (Nat.le_of_lt t.2) h := by
          rw [playGridPrefix_forecasterOfAct act g t.1 (Nat.le_of_lt t.2)]
          congr 1
          funext i
          have h1 := playGridPrefix_ext_le (forecasterOfAct act) g t.1 (Nat.le_of_lt t.2) i
          have h2 : (playGridPrefix (forecasterOfAct act) g t.1 (Nat.le_of_lt t.2) i).2 =
              bitsOfPlay act g ⟨i.1, lt_trans i.2 t.2⟩ := by
            simp [bitsOfPlay, playGrid, h1]
          rw [h2]; exact hp i
        have hb : bitsOfPlay act g t =
            g t (playGridPrefix (forecasterOfAct act) g t.1 (Nat.le_of_lt t.2)) :=
          playGrid_snd_eq (forecasterOfAct act) g t
        rw [← hplay_eq, ← hb]
        exact hyt
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro g _ h1 h2; exact hne (h1.symm.trans h2)
  dsimp only
  rw [hden, hnum]

/-- **U2 (`supermartingale_concentration`, Eq. 12)**:
Against any finite distribution `q` over `PureGridAdaptive (dyadicGrid T) T` and any predictable
account-selection rule `act`, except on an event of `q`-probability at most `T^(-2)`, for every
account `a : GridAcct T` (at resolution `n = acctRes a`) and every interval `[t1, t2]` with `u`
updates of `a`, `|∑ (y_t - q_t)| ≤ u / (8n) + 128 n log(2T)`. -/
theorem supermartingale_concentration {T : ℕ} (hT : 1 ≤ T)
    (q : PureGridAdaptive (dyadicGrid T) T → ℝ)
    (hq_nn : ∀ g, 0 ≤ q g) (hq_sum : ∑ g, q g = 1)
    (act : ∀ t : Fin T, (Fin t.1 → Bool) → GridAcct T) :
    ∑ g : PureGridAdaptive (dyadicGrid T) T,
      (if ¬ GoodConcEvent
          (fun t h => condProbVal q t.2 (histOfAct act t.1 (Nat.le_of_lt t.2) h))
          act (bitsOfPlay act g)
       then (1 : ℝ) else 0) * q g ≤ (T : ℝ) ^ (-2 : ℤ) := by
  have hfun : (fun t h => condProbVal q t.2 (histOfAct act t.1 (Nat.le_of_lt t.2) h)) =
      bitCondProb (pushforwardBits act q) := by
    funext t h
    exact condProbVal_eq_bitCondProb act q t h
  rw [hfun]
  have hpush :
      ∑ g : PureGridAdaptive (dyadicGrid T) T,
        (if ¬ GoodConcEvent (bitCondProb (pushforwardBits act q)) act (bitsOfPlay act g)
         then (1 : ℝ) else 0) * q g =
      ∑ y : Fin T → Bool,
        (if ¬ GoodConcEvent (bitCondProb (pushforwardBits act q)) act y then (1 : ℝ) else 0) *
          pushforwardBits act q y := by
    unfold pushforwardBits
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := bitsOfPlay act) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun g hg => ?_
    have hgy : bitsOfPlay act g = y := (Finset.mem_filter.mp hg).2
    rw [hgy]
  rw [hpush]
  exact supermartingale_concentration_bits hT (pushforwardBits act q)
    (pushforwardBits_nonneg act hq_nn) (pushforwardBits_sum act hq_sum) act

/-! ## Section 3: Deterministic Response Rule, Excursion Cost, and Charging `U3` (Eq. 13) -/

/-- Actions of a deterministic prefix table at an interior resolution (`+`, `-`, `↓`). -/
inductive TableAction : Type
  | pos
  | neg
  | down
  deriving DecidableEq

/-- `h` is a prefix of `w` and every subsequent symbol in `w` is weakly greater than `lastSym h`. -/
def isWeakRight {n m : ℕ} (h : NeWord n m) (w : Word n m) : Prop :=
  ∃ s : List (Fin n), w.1 = h.1 ++ s ∧ ∀ x ∈ s, lastSym h ≤ x

/-- `h` is a prefix of `w` and every subsequent symbol in `w` is weakly smaller than `lastSym h`. -/
def isWeakLeft {n m : ℕ} (h : NeWord n m) (w : Word n m) : Prop :=
  ∃ s : List (Fin n), w.1 = h.1 ++ s ∧ ∀ x ∈ s, x ≤ lastSym h

/-- Deterministic prefix-table cost `W(τ, s)` from Section 4. -/
noncomputable def tableCost {n T : ℕ} (B : ℕ) (τ : NeWord n T → TableAction) (s : Word n T) : ℝ :=
  ((Finset.univ.filter (fun h : NeWord n T => τ h = .pos ∧ isWeakRight h s)).card : ℝ) / (n : ℝ) +
  ((Finset.univ.filter (fun h : NeWord n T => τ h = .neg ∧ isWeakLeft h s)).card : ℝ) / (n : ℝ) +
  (B : ℝ) * (n : ℝ) *
    ∑ c : Fin n,
      ((if ∃ h : NeWord n T, lastSym h = c ∧ τ h = .down ∧ isWeakRight h s then (1 : ℝ) else 0) +
       (if ∃ h : NeWord n T, lastSym h = c ∧ τ h = .down ∧ isWeakLeft h s then (1 : ℝ) else 0))

lemma tableCost_nonneg {n T : ℕ} (B : ℕ) (τ : NeWord n T → TableAction) (s : Word n T) :
    0 ≤ tableCost B τ s := by
  unfold tableCost
  refine add_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonneg fun _ _ => add_nonneg ?_ ?_ <;> split_ifs <;> norm_num

/-- Residue modulo 4 of a cell index. -/
def res4 {n : ℕ} (i : Fin n) : Fin 4 :=
  ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩

/-- Total evaluation of a prefix table on any `List (Fin n)` (defaulting to `.down` out of range). -/
def evalTable {n T : ℕ} (τ : NeWord n T → TableAction) (w : List (Fin n)) : TableAction :=
  if h : 1 ≤ w.length ∧ w.length ≤ T then τ ⟨w, h⟩ else .down

/-- Internal state of the deterministic response rule: account residuals and mod-4 residue words. -/
structure RespState (T : ℕ) where
  Z : GridAcct T → ℝ
  words : ∀ k : Fin (K_max T), Fin 4 → List (Fin (2 ^ k.1))

/-- Initial state with all residuals `0` and all residue words empty. -/
def initRespState (T : ℕ) : RespState T where
  Z := fun _ => 0
  words := fun _ _ => []

/-- Correction eligibility condition from Section 5. -/
def isEligible {T : ℕ} (Z : GridAcct T → ℝ) (q : UnitI) (a : GridAcct T) : Prop :=
  ∃ s : AcctSign,
    1 < s.val * Z a ∧
    s.val * ((q : ℝ) - (acctReport a : ℝ)) ≤ -1 / (4 * (acctRes a : ℝ))

/-- Deterministically select one eligible correction account, if any exists. -/
noncomputable def pickEligible {T : ℕ} (Z : GridAcct T → ℝ) (q : UnitI) : Option (GridAcct T) :=
  if h : ∃ a : GridAcct T, isEligible Z q a then some h.choose else none

lemma pickEligible_some_spec {T : ℕ} {Z : GridAcct T → ℝ} {q : UnitI} {a : GridAcct T}
    (h : pickEligible Z q = some a) : isEligible Z q a := by
  unfold pickEligible at h
  split_ifs at h with hex
  · injection h with ha
    rw [← ha]
    exact hex.choose_spec

lemma pickEligible_none_spec {T : ℕ} {Z : GridAcct T → ℝ} {q : UnitI}
    (h : pickEligible Z q = none) (a : GridAcct T) : ¬ isEligible Z q a := by
  unfold pickEligible at h
  split_ifs at h with hex
  intro ha; exact hex ⟨a, ha⟩

/-- Output of one step of the deterministic response rule before observing Nature's bit. -/
structure StepDecision (T : ℕ) where
  acct : GridAcct T
  isPlacement : Bool
  nextWords : ∀ k : Fin (K_max T), Fin 4 → List (Fin (2 ^ k.1))

private lemma pow_two_pos (k : ℕ) : 0 < 2 ^ k :=
  Nat.pos_of_ne_zero (pow_ne_zero k (by decide))

/-- One step of the deterministic response rule (priority corrections, else mod-4 table placements). -/
noncomputable def decideStep {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (st : RespState T) (q : UnitI) : StepDecision T :=
  match pickEligible st.Z q with
  | some a =>
      { acct := a
        isPlacement := false
        nextWords := st.words }
  | none =>
      let cellAt (k : Fin (K_max T)) : Fin (2 ^ k.1) := cellIdx (2 ^ k.1) (pow_two_pos k.1) q
      let nextW : ∀ k : Fin (K_max T), Fin 4 → List (Fin (2 ^ k.1)) :=
        fun k r => if r = res4 (cellAt k) then st.words k r ++ [cellAt k] else st.words k r
      let tblAct (k : Fin (K_max T)) : TableAction :=
        evalTable (τ k (res4 (cellAt k))) (st.words k (res4 (cellAt k)) ++ [cellAt k])
      let chosen : GridAcct T :=
        if h : ∃ k : Fin (K_max T), tblAct k ≠ .down then
          let S := Finset.univ.filter (fun k : Fin (K_max T) => tblAct k ≠ .down)
          let k0 := S.min' (by
            rcases h with ⟨k, hk⟩
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
          let σ : AcctSign := if tblAct k0 = .pos then .pos else .neg
          GridAcct.interior k0 (cellAt k0) σ
        else
          GridAcct.final (cellIdx (dyadicN T) (dyadicN_pos T) q)
      { acct := chosen
        isPlacement := true
        nextWords := nextW }

/-- Update the response state after observing Nature's bit `b`. -/
noncomputable def applyStep {T : ℕ} (dec : StepDecision T) (st : RespState T) (b : Bool) :
    RespState T where
  Z := fun a =>
    if a = dec.acct then
      st.Z a + ((if b then (1 : ℝ) else 0) - (acctReport dec.acct : ℝ))
    else st.Z a
  words := dec.nextWords

/-- Replay the response rule along a fixed sequence of conditional means `qSeq` and bits `y`. -/
noncomputable def runSeq {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) :
    ∀ k (_ : k ≤ T), RespState T
  | 0, _ => initRespState T
  | k + 1, hk =>
      let st := runSeq τ qSeq y k (Nat.le_of_succ_le hk)
      let dec := decideStep τ st (qSeq ⟨k, hk⟩)
      applyStep dec st (y ⟨k, hk⟩)

/-- Step decision at date `t` along `(qSeq, y)`. -/
noncomputable def decAt {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (t : Fin T) : StepDecision T :=
  decideStep τ (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)) (qSeq t)

/-- Trajectory in `UnitI × Bool` generated by `runSeq`. -/
noncomputable def trajOfSeq {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) : Fin T → UnitI × Bool :=
  fun t => (acctReport (decAt τ qSeq y t).acct, y t)

/-! ### Basic invariants of `runSeq` -/

lemma runSeq_Z_eq {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (a : GridAcct T) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (runSeq τ qSeq y k hk).Z a =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.1 < k ∧ (decAt τ qSeq y t).acct = a),
          ((if y t then (1 : ℝ) else 0) - (acctReport a : ℝ))
  | 0, _ => by
      simp [runSeq, initRespState]
  | k + 1, hk => by
      have ih := runSeq_Z_eq τ qSeq y a k (Nat.le_of_succ_le hk)
      let tK : Fin T := ⟨k, hk⟩
      have hset :
          Finset.univ.filter (fun t : Fin T => t.1 < k + 1 ∧ (decAt τ qSeq y t).acct = a) =
            (Finset.univ.filter (fun t : Fin T => t.1 < k ∧ (decAt τ qSeq y t).acct = a)) ∪
              (if (decAt τ qSeq y tK).acct = a then {tK} else ∅) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hact : (decAt τ qSeq y tK).acct = a
        · simp only [hact, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, ha⟩
            by_cases htk : t.1 < k
            · exact Or.inl ⟨htk, ha⟩
            · right; ext; dsimp only [tK]; omega
          · rintro (⟨hlt, ha⟩ | rfl)
            · exact ⟨Nat.lt_succ_of_lt hlt, ha⟩
            · exact ⟨Nat.lt_succ_self k, hact⟩
        · simp only [hact, ↓reduceIte, Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨hlt, ha⟩
            refine ⟨?_, ha⟩
            by_contra hge
            have heq : t = tK := by ext; dsimp only [tK]; omega
            subst heq
            exact hact ha
          · rintro ⟨hlt, ha⟩; exact ⟨Nat.lt_succ_of_lt hlt, ha⟩
      have hdisj : Disjoint
          (Finset.univ.filter (fun t : Fin T => t.1 < k ∧ (decAt τ qSeq y t).acct = a))
          (if (decAt τ qSeq y tK).acct = a then {tK} else ∅) := by
        split_ifs
        · simp [Finset.disjoint_singleton_right, tK]
        · exact Finset.disjoint_empty_right _
      rw [hset, Finset.sum_union hdisj]
      simp only [runSeq, applyStep, decAt] at ih ⊢
      rw [ih]
      by_cases hact : (decideStep τ (runSeq τ qSeq y k (Nat.le_of_succ_le hk)) (qSeq tK)).acct = a
      · simp only [hact, ↓reduceIte, Finset.sum_singleton, tK]
      · have hne : a ≠ (decideStep τ (runSeq τ qSeq y k (Nat.le_of_succ_le hk)) (qSeq tK)).acct :=
          Ne.symm hact
        simp only [hact, hne, ↓reduceIte, Finset.sum_empty, add_zero, tK]

lemma runSeq_Z_sub {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (a : GridAcct T) (t0 : Fin T) :
    (runSeq τ qSeq y T le_rfl).Z a - (runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).Z a =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => t0 ≤ t ∧ (decAt τ qSeq y t).acct = a),
        ((if y t then (1 : ℝ) else 0) - (acctReport a : ℝ)) := by
  rw [runSeq_Z_eq τ qSeq y a T le_rfl, runSeq_Z_eq τ qSeq y a t0.1 (Nat.le_of_lt t0.2)]
  have hpart :
      Finset.univ.filter (fun t : Fin T => t.1 < T ∧ (decAt τ qSeq y t).acct = a) =
        Finset.univ.filter (fun t : Fin T => t.1 < t0.1 ∧ (decAt τ qSeq y t).acct = a) ∪
        Finset.univ.filter (fun t : Fin T => t0 ≤ t ∧ (decAt τ qSeq y t).acct = a) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.le_def]
    constructor
    · rintro ⟨_, ha⟩
      by_cases hlt : t.1 < t0.1
      · exact Or.inl ⟨hlt, ha⟩
      · exact Or.inr ⟨by omega, ha⟩
    · rintro (⟨_, ha⟩ | ⟨_, ha⟩) <;> exact ⟨t.2, ha⟩
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : Fin T => t.1 < t0.1 ∧ (decAt τ qSeq y t).acct = a))
      (Finset.univ.filter (fun t : Fin T => t0 ≤ t ∧ (decAt τ qSeq y t).acct = a)) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    have : t0.1 ≤ t.1 := h2.1
    omega
  rw [hpart, Finset.sum_union hdisj]
  ring

lemma runSeq_words_length_le {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    (lev : Fin (K_max T)) (r : Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ T), ((runSeq τ qSeq y k hk).words lev r).length ≤ k
  | 0, _ => by simp [runSeq, initRespState]
  | k + 1, hk => by
      have ih := runSeq_words_length_le τ qSeq y lev r k (Nat.le_of_succ_le hk)
      simp only [runSeq, applyStep, decideStep]
      cases pickEligible (runSeq τ qSeq y k (Nat.le_of_succ_le hk)).Z (qSeq ⟨k, hk⟩) with
      | some _ => exact Nat.le_succ_of_le ih
      | none =>
          dsimp only
          split_ifs
          · simp only [List.length_append, List.length_singleton]
            exact Nat.add_le_add_right ih 1
          · exact Nat.le_succ_of_le ih

/-- Final realized word at interior level `lev` and residue `r`. -/
noncomputable def finalWord {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    (lev : Fin (K_max T)) (r : Fin 4) : Word (2 ^ lev.1) T :=
  ⟨(runSeq τ qSeq y T le_rfl).words lev r, runSeq_words_length_le τ qSeq y lev r T le_rfl⟩

lemma runSeq_words_suffix {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    (lev : Fin (K_max T)) (r : Fin 4)
    (t1 : ℕ) (ht1 : t1 ≤ T) :
    ∀ (k : ℕ) (hk : k ≤ T), t1 ≤ k →
      ∃ suf : List (Fin (2 ^ lev.1)),
        (runSeq τ qSeq y k hk).words lev r = (runSeq τ qSeq y t1 ht1).words lev r ++ suf ∧
        ∀ x ∈ suf, ∃ t' : Fin T, t1 ≤ t'.1 ∧ t'.1 < k ∧
          (decAt τ qSeq y t').isPlacement = true ∧
          x = cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq t') ∧
          res4 x = r
  | 0, hk, hle => by
      have : t1 = 0 := Nat.eq_zero_of_le_zero hle
      subst this
      exact ⟨[], by simp, by simp⟩
  | k + 1, hk, hle => by
      by_cases heq : t1 = k + 1
      · subst heq
        exact ⟨[], by simp, by simp⟩
      · have hle' : t1 ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hle heq)
        obtain ⟨suf, hsuf_eq, hsuf_prop⟩ :=
          runSeq_words_suffix τ qSeq y lev r t1 ht1 k (Nat.le_of_succ_le hk) hle'
        let tK : Fin T := ⟨k, hk⟩
        have hstep_dec :
            (runSeq τ qSeq y (k + 1) hk).words lev r =
              (decideStep τ (runSeq τ qSeq y k (Nat.le_of_succ_le hk)) (qSeq tK)).nextWords lev r := rfl
        rw [hstep_dec]
        unfold decideStep
        cases hpick : pickEligible (runSeq τ qSeq y k (Nat.le_of_succ_le hk)).Z (qSeq tK) with
        | some a =>
            dsimp only
            refine ⟨suf, hsuf_eq, fun x hx => ?_⟩
            obtain ⟨t', ht'1, ht'2, hpl, hxe, hxr⟩ := hsuf_prop x hx
            exact ⟨t', ht'1, Nat.lt_succ_of_lt ht'2, hpl, hxe, hxr⟩
        | none =>
            dsimp only
            let cellK := cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq tK)
            split_ifs with hr
            · refine ⟨suf ++ [cellK], ?_, ?_⟩
              · rw [hsuf_eq, List.append_assoc]
              · intro x hx
                rcases List.mem_append.mp hx with hx1 | hx2
                · obtain ⟨t', ht'1, ht'2, hpl, hxe, hxr⟩ := hsuf_prop x hx1
                  exact ⟨t', ht'1, Nat.lt_succ_of_lt ht'2, hpl, hxe, hxr⟩
                · have hxeq : x = cellK := List.mem_singleton.mp hx2
                  refine ⟨tK, hle', Nat.lt_succ_self k, ?_, hxeq, ?_⟩
                  · simp [decAt, decideStep, hpick, tK]
                  · rw [hxeq, hr]
            · refine ⟨suf, hsuf_eq, fun x hx => ?_⟩
              obtain ⟨t', ht'1, ht'2, hpl, hxe, hxr⟩ := hsuf_prop x hx
              exact ⟨t', ht'1, Nat.lt_succ_of_lt ht'2, hpl, hxe, hxr⟩

lemma cellIdx_val_congr {n1 n2 : ℕ} (h : n1 = n2) (h1 : 0 < n1) (h2 : 0 < n2) (q : UnitI) :
    (cellIdx n1 h1 q).1 = (cellIdx n2 h2 q).1 := by
  subst h; rfl

/-! ### Report cell bounds, correction eligibility, and placement drift -/

lemma acctReport_cell_bounds_interior {T : ℕ} (k : Fin (K_max T)) (i : Fin (2 ^ k.1)) (σ : AcctSign) :
    ((i.1 : ℝ) - 1 / 2) / (2 ^ k.1 : ℝ) ≤ (acctReport (GridAcct.interior k i σ) : ℝ) ∧
    (acctReport (GridAcct.interior k i σ) : ℝ) ≤ ((i.1 : ℝ) + 3 / 2) / (2 ^ k.1 : ℝ) := by
  have hn : (0 : ℝ) < (2 ^ k.1 : ℝ) := by positivity
  cases σ with
  | pos =>
      simp only [acctReport]
      refine ⟨le_max_right _ _, max_le ?_ ?_⟩
      · exact div_nonneg (by positivity) hn.le
      · rw [div_le_div_iff_of_pos_right hn]; linarith
  | neg =>
      simp only [acctReport]
      refine ⟨le_min ?_ ?_, min_le_right _ _⟩
      · rw [div_le_one hn]
        have hi : (i.1 : ℝ) + 1 ≤ (2 ^ k.1 : ℝ) := by exact_mod_cast i.2
        linarith
      · rw [div_le_div_iff_of_pos_right hn]; linarith

lemma acctReport_cell_bounds_final {T : ℕ} (i : Fin (dyadicN T)) :
    ((i.1 : ℝ) - 1 / 2) / (dyadicN T : ℝ) ≤ (acctReport (GridAcct.final i) : ℝ) ∧
    (acctReport (GridAcct.final i) : ℝ) ≤ ((i.1 : ℝ) + 3 / 2) / (dyadicN T : ℝ) := by
  have hn : (0 : ℝ) < (dyadicN T : ℝ) := Nat.cast_pos.mpr (dyadicN_pos T)
  simp only [acctReport]
  constructor <;> rw [div_le_div_iff_of_pos_right hn] <;> linarith

lemma cell_bounds_to_parent {p : ℝ} {m i : ℕ} (hm : 0 < m)
    (hlo : ((i : ℝ) - 1 / 2) / ((2 * m : ℕ) : ℝ) ≤ p)
    (hhi : p ≤ ((i : ℝ) + 3 / 2) / ((2 * m : ℕ) : ℝ)) :
    (((i / 2 : ℕ) : ℝ) - 1 / 2) / (m : ℝ) ≤ p ∧
    p ≤ (((i / 2 : ℕ) : ℝ) + 3 / 2) / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2mR : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [h2mR] at hlo hhi
  have hdiv_lo : 2 * (i / 2) ≤ i := Nat.mul_div_le i 2
  have hdiv_hi : i ≤ 2 * (i / 2) + 1 := by omega
  have hdiv_loR : 2 * ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hdiv_lo
  have hdiv_hiR : (i : ℝ) ≤ 2 * ((i / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv_hi
  constructor
  · refine le_trans ?_ hlo
    rw [div_le_div_iff₀ hmR (by positivity)]
    nlinarith
  · refine le_trans hhi ?_
    rw [div_le_div_iff₀ (by positivity) hmR]
    nlinarith

lemma not_eligible_gives_weak_order {T m : ℕ} (hm : 0 < m) {a : GridAcct T} (hma : m ≤ acctRes a)
    {j : ℕ} {Z : GridAcct T → ℝ} {q' : UnitI} {s : AcctSign}
    (hlo : ((j : ℝ) - 1 / 2) / (m : ℝ) ≤ (acctReport a : ℝ))
    (hhi : (acctReport a : ℝ) ≤ ((j : ℝ) + 3 / 2) / (m : ℝ))
    (hZ : 1 < s.val * Z a)
    (hnel : ¬ isEligible Z q' a)
    (hmod : (cellIdx m hm q').1 % 4 = j % 4) :
    match s with
    | .pos => j ≤ (cellIdx m hm q').1
    | .neg => (cellIdx m hm q').1 ≤ j := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < (acctRes a : ℝ) := Nat.cast_pos.mpr (acctRes_pos a)
  have hmaR : (m : ℝ) ≤ (acctRes a : ℝ) := Nat.cast_le.mpr hma
  have hqB := cellIdx_bounds m hm q'
  have hmargin : -5 / (2 * (m : ℝ)) ≤ -1 / (4 * (acctRes a : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  cases s with
  | pos =>
      by_contra hlt
      have hj_lt : (cellIdx m hm q').1 < j := Nat.lt_of_not_ge hlt
      have hgap : (cellIdx m hm q').1 + 4 ≤ j := by omega
      have hgapR : ((cellIdx m hm q').1 : ℝ) + 1 ≤ (j : ℝ) - 3 := by
        have : ((cellIdx m hm q').1 : ℝ) + 4 ≤ (j : ℝ) := by exact_mod_cast hgap
        linarith
      have hq_le : (q' : ℝ) ≤ ((j : ℝ) - 3) / (m : ℝ) :=
        le_trans hqB.2 ((div_le_div_iff_of_pos_right hmR).mpr hgapR)
      have hdiff : (1 : ℝ) * ((q' : ℝ) - (acctReport a : ℝ)) ≤ -1 / (4 * (acctRes a : ℝ)) := by
        have h1 : (q' : ℝ) - (acctReport a : ℝ) ≤ -5 / (2 * (m : ℝ)) := by
          have hsub : ((j : ℝ) - 3) / (m : ℝ) - ((j : ℝ) - 1 / 2) / (m : ℝ) = -5 / (2 * (m : ℝ)) := by
            field_simp [hmR.ne']; ring
          linarith
        linarith
      exact hnel ⟨.pos, hZ, hdiff⟩
  | neg =>
      by_contra hlt
      have hj_gt : j < (cellIdx m hm q').1 := Nat.lt_of_not_ge hlt
      have hgap : j + 4 ≤ (cellIdx m hm q').1 := by omega
      have hgapR : (j : ℝ) + 4 ≤ ((cellIdx m hm q').1 : ℝ) := by exact_mod_cast hgap
      have hq_ge : ((j : ℝ) + 4) / (m : ℝ) ≤ (q' : ℝ) :=
        le_trans ((div_le_div_iff_of_pos_right hmR).mpr hgapR) hqB.1
      have hdiff : (-1 : ℝ) * ((q' : ℝ) - (acctReport a : ℝ)) ≤ -1 / (4 * (acctRes a : ℝ)) := by
        have h1 : (-1 : ℝ) * ((q' : ℝ) - (acctReport a : ℝ)) ≤ -5 / (2 * (m : ℝ)) := by
          have hsub : ((j : ℝ) + 3 / 2) / (m : ℝ) - ((j : ℝ) + 4) / (m : ℝ) = -5 / (2 * (m : ℝ)) := by
            field_simp [hmR.ne']; ring
          linarith
        linarith
      exact hnel ⟨.neg, hZ, hdiff⟩

lemma Z_nonneg_of_report_zero {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) {a : GridAcct T}
    (hp0 : (acctReport a : ℝ) = 0) (k : ℕ) (hk : k ≤ T) :
    0 ≤ (runSeq τ qSeq y k hk).Z a := by
  rw [runSeq_Z_eq]
  refine Finset.sum_nonneg fun t _ => ?_
  rw [hp0, sub_zero]
  cases y t <;> norm_num

lemma Z_nonpos_of_report_one {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) {a : GridAcct T}
    (hp1 : (acctReport a : ℝ) = 1) (k : ℕ) (hk : k ≤ T) :
    (runSeq τ qSeq y k hk).Z a ≤ 0 := by
  rw [runSeq_Z_eq]
  refine Finset.sum_nonpos fun t _ => ?_
  rw [hp1]
  cases y t <;> norm_num

/-- Properties of a placement decision at step `t`. -/
lemma decAt_placement_props {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) {t : Fin T}
    (hpl : (decAt τ qSeq y t).isPlacement = true) :
    (∀ a : GridAcct T, ¬ isEligible (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).Z (qSeq t) a) ∧
    (∀ k : Fin (K_max T),
      let i := cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t)
      (runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 i) =
        (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k (res4 i) ++ [i]) ∧
    (match (decAt τ qSeq y t).acct with
     | .interior k0 i0 σ =>
         i0 = cellIdx (2 ^ k0.1) (pow_two_pos k0.1) (qSeq t) ∧
         evalTable (τ k0 (res4 i0))
           ((runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k0 (res4 i0) ++ [i0]) =
           (match σ with | .pos => .pos | .neg => .neg) ∧
         ∀ k : Fin (K_max T), k < k0 →
           let ik := cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t)
           evalTable (τ k (res4 ik))
             ((runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k (res4 ik) ++ [ik]) = .down
     | .final i0 =>
         i0 = cellIdx (dyadicN T) (dyadicN_pos T) (qSeq t) ∧
         ∀ k : Fin (K_max T),
           let ik := cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t)
           evalTable (τ k (res4 ik))
             ((runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k (res4 ik) ++ [ik]) = .down) := by
  have hpick : pickEligible (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).Z (qSeq t) = none := by
    by_contra hne
    rcases Option.ne_none_iff_exists'.mp hne with ⟨a, ha⟩
    simp [decAt, decideStep, ha] at hpl
  refine ⟨pickEligible_none_spec hpick, ?_, ?_⟩
  · intro k
    simp [runSeq, applyStep, decideStep, hpick]
  · simp only [decAt, decideStep, hpick]
    split_ifs with hex hpos
    · refine ⟨rfl, hpos, fun k hklt => ?_⟩
      by_contra hne
      exact not_lt_of_ge (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)) hklt
    · refine ⟨rfl, ?_, fun k hklt => ?_⟩
      · have hk0_mem := Finset.min'_mem
          (Finset.univ.filter fun k : Fin (K_max T) =>
            evalTable (τ k (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t))))
              ((runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k
                (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t))) ++
                [cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t)]) ≠ .down)
          (by rcases hex with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
        have hk0_ne := (Finset.mem_filter.mp hk0_mem).2
        cases h : evalTable (τ _ _) _ <;> simp_all
      · by_contra hne
        exact not_lt_of_ge (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)) hklt
    · refine ⟨rfl, fun k => ?_⟩
      by_contra hne
      exact hex ⟨k, hne⟩

/-- Per-placement variable cost rate for account `a` in excursion direction `s`. -/
noncomputable def varRate {T : ℕ} (s : AcctSign) : GridAcct T → ℝ
  | .interior k _ σ => if s = σ then 2 / (2 ^ k.1 : ℝ) else 0
  | .final _ => 1 / (dyadicN T : ℝ)

/-- Directional weak suffix predicate (`isWeakRight` for `.pos`, `isWeakLeft` for `.neg`). -/
def isWeakDir {n m : ℕ} (s : AcctSign) (h : NeWord n m) (w : Word n m) : Prop :=
  match s with
  | .pos => isWeakRight h w
  | .neg => isWeakLeft h w

/-- Placement drift + `1/(8n)` concentration allowance bound (Eq. 13). -/
lemma placement_drift_bound {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    {a : GridAcct T} {s : AcctSign}
    (hZT : 1 < s.val * (runSeq τ qSeq y T le_rfl).Z a)
    {t : Fin T} (hpl : (decAt τ qSeq y t).isPlacement = true)
    (hact : (decAt τ qSeq y t).acct = a) :
    s.val * ((qSeq t : ℝ) - (acctReport a : ℝ)) + 1 / (8 * (acctRes a : ℝ)) ≤ varRate s a := by
  have hprops := (decAt_placement_props τ qSeq y hpl).2.2
  rw [hact] at hprops
  cases a with
  | interior k i σ =>
      have hi_eq : i = cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t) := hprops.1
      have hqB := cellIdx_bounds (2 ^ k.1) (pow_two_pos k.1) (qSeq t)
      rw [← hi_eq] at hqB
      have hcast2 : ((2 ^ k.1 : ℕ) : ℝ) = (2 : ℝ) ^ k.1 := by push_cast; rfl
      rw [hcast2] at hqB
      have hn : (0 : ℝ) < (2 : ℝ) ^ k.1 := by positivity
      simp only [acctRes, varRate, hcast2]
      cases σ with
      | pos =>
          by_cases hi0 : i.1 = 0
          · have hp0 : (acctReport (GridAcct.interior k i .pos) : ℝ) = 0 := by
              simp only [acctReport, hi0, Nat.cast_zero, zero_sub]
              exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn.le)
            have hZnn : 0 ≤ (runSeq τ qSeq y T le_rfl).Z (GridAcct.interior k i .pos) :=
              Z_nonneg_of_report_zero τ qSeq y hp0 T le_rfl
            have hs_pos : s = .pos := by
              cases s with
              | pos => rfl
              | neg => simp [AcctSign.val] at hZT; linarith
            subst hs_pos
            simp only [AcctSign.val, one_mul, ↓reduceIte, hp0, sub_zero]
            have hq_le : (qSeq t : ℝ) ≤ 1 / (2 : ℝ) ^ k.1 := by
              simpa [hi0] using hqB.2
            have h18 : 1 / (8 * (2 : ℝ) ^ k.1) ≤ 1 / (2 : ℝ) ^ k.1 := by
              rw [div_le_div_iff₀ (by positivity) hn]; linarith
            have h2eq : 1 / (2 : ℝ) ^ k.1 + 1 / (2 : ℝ) ^ k.1 = 2 / (2 : ℝ) ^ k.1 := by ring
            linarith
          · have hi_ge1 : (1 : ℝ) ≤ (i.1 : ℝ) := by
              have : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
              exact_mod_cast this
            have hp_eq : (acctReport (GridAcct.interior k i .pos) : ℝ) =
                ((i.1 : ℝ) - 1 / 2) / (2 : ℝ) ^ k.1 := by
              simp only [acctReport]
              exact max_eq_right (div_nonneg (by linarith) hn.le)
            rw [hp_eq]
            have hdiff_lo : 1 / (2 * (2 : ℝ) ^ k.1) ≤
                (qSeq t : ℝ) - ((i.1 : ℝ) - 1 / 2) / (2 : ℝ) ^ k.1 := by
              have : ((i.1 : ℝ) / (2 : ℝ) ^ k.1) - ((i.1 : ℝ) - 1 / 2) / (2 : ℝ) ^ k.1 =
                  1 / (2 * (2 : ℝ) ^ k.1) := by field_simp [hn.ne']; ring
              linarith [hqB.1]
            have hdiff_hi : (qSeq t : ℝ) - ((i.1 : ℝ) - 1 / 2) / (2 : ℝ) ^ k.1 ≤
                3 / (2 * (2 : ℝ) ^ k.1) := by
              have : (((i.1 : ℝ) + 1) / (2 : ℝ) ^ k.1) - ((i.1 : ℝ) - 1 / 2) / (2 : ℝ) ^ k.1 =
                  3 / (2 * (2 : ℝ) ^ k.1) := by field_simp [hn.ne']; ring
              linarith [hqB.2]
            cases s with
            | pos =>
                simp only [AcctSign.val, one_mul, ↓reduceIte]
                have hcalc : 3 / (2 * (2 : ℝ) ^ k.1) + 1 / (8 * (2 : ℝ) ^ k.1) ≤
                    2 / (2 : ℝ) ^ k.1 := by
                  have h1 : 3 / (2 * (2 : ℝ) ^ k.1) + 1 / (8 * (2 : ℝ) ^ k.1) =
                      13 / (8 * (2 : ℝ) ^ k.1) := by field_simp [hn.ne']; ring
                  have h2 : 2 / (2 : ℝ) ^ k.1 = 16 / (8 * (2 : ℝ) ^ k.1) := by
                    field_simp [hn.ne']; ring
                  rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)]
                  norm_num
                linarith
            | neg =>
                simp only [AcctSign.val, reduceCtorEq, ↓reduceIte]
                have hcalc : -(1 / (2 * (2 : ℝ) ^ k.1)) + 1 / (8 * (2 : ℝ) ^ k.1) ≤ 0 := by
                  have : -(1 / (2 * (2 : ℝ) ^ k.1)) + 1 / (8 * (2 : ℝ) ^ k.1) =
                      -3 / (8 * (2 : ℝ) ^ k.1) := by field_simp [hn.ne']; ring
                  rw [this]
                  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
                linarith
      | neg =>
          by_cases hilast : i.1 + 1 = 2 ^ k.1
          · have hp1 : (acctReport (GridAcct.interior k i .neg) : ℝ) = 1 := by
              simp only [acctReport]
              refine min_eq_left ?_
              rw [one_le_div hn]
              have : (i.1 : ℝ) + 1 = (2 : ℝ) ^ k.1 := by exact_mod_cast hilast
              linarith
            have hZnp : (runSeq τ qSeq y T le_rfl).Z (GridAcct.interior k i .neg) ≤ 0 :=
              Z_nonpos_of_report_one τ qSeq y hp1 T le_rfl
            have hs_neg : s = .neg := by
              cases s with
              | pos => simp [AcctSign.val] at hZT; linarith
              | neg => rfl
            subst hs_neg
            simp only [AcctSign.val, ↓reduceIte, hp1]
            have hi_eqR : (i.1 : ℝ) = (2 : ℝ) ^ k.1 - 1 := by
              have : (i.1 : ℝ) + 1 = (2 : ℝ) ^ k.1 := by exact_mod_cast hilast
              linarith
            have hq_ge : 1 - 1 / (2 : ℝ) ^ k.1 ≤ (qSeq t : ℝ) := by
              have h1 := hqB.1
              rw [hi_eqR] at h1
              have : ((2 : ℝ) ^ k.1 - 1) / (2 : ℝ) ^ k.1 = 1 - 1 / (2 : ℝ) ^ k.1 := by
                field_simp [hn.ne']
              linarith
            have h18 : 1 / (8 * (2 : ℝ) ^ k.1) ≤ 1 / (2 : ℝ) ^ k.1 := by
              rw [div_le_div_iff₀ (by positivity) hn]; linarith
            have h2eq : 1 / (2 : ℝ) ^ k.1 + 1 / (2 : ℝ) ^ k.1 = 2 / (2 : ℝ) ^ k.1 := by ring
            linarith
          · have hi_lt : (i.1 : ℝ) + 2 ≤ (2 : ℝ) ^ k.1 := by
              have : i.1 + 2 ≤ 2 ^ k.1 := by omega
              exact_mod_cast this
            have hp_eq : (acctReport (GridAcct.interior k i .neg) : ℝ) =
                ((i.1 : ℝ) + 3 / 2) / (2 : ℝ) ^ k.1 := by
              simp only [acctReport]
              refine min_eq_right ?_
              rw [div_le_one hn]
              linarith
            rw [hp_eq]
            have hdiff_lo : 1 / (2 * (2 : ℝ) ^ k.1) ≤
                ((i.1 : ℝ) + 3 / 2) / (2 : ℝ) ^ k.1 - (qSeq t : ℝ) := by
              have : ((i.1 : ℝ) + 3 / 2) / (2 : ℝ) ^ k.1 - (((i.1 : ℝ) + 1) / (2 : ℝ) ^ k.1) =
                  1 / (2 * (2 : ℝ) ^ k.1) := by field_simp [hn.ne']; ring
              linarith [hqB.2]
            have hdiff_hi : ((i.1 : ℝ) + 3 / 2) / (2 : ℝ) ^ k.1 - (qSeq t : ℝ) ≤
                3 / (2 * (2 : ℝ) ^ k.1) := by
              have : ((i.1 : ℝ) + 3 / 2) / (2 : ℝ) ^ k.1 - ((i.1 : ℝ) / (2 : ℝ) ^ k.1) =
                  3 / (2 * (2 : ℝ) ^ k.1) := by field_simp [hn.ne']; ring
              linarith [hqB.1]
            cases s with
            | neg =>
                simp only [AcctSign.val, ↓reduceIte]
                have hcalc : 3 / (2 * (2 : ℝ) ^ k.1) + 1 / (8 * (2 : ℝ) ^ k.1) ≤
                    2 / (2 : ℝ) ^ k.1 := by
                  have h1 : 3 / (2 * (2 : ℝ) ^ k.1) + 1 / (8 * (2 : ℝ) ^ k.1) =
                      13 / (8 * (2 : ℝ) ^ k.1) := by field_simp [hn.ne']; ring
                  have h2 : 2 / (2 : ℝ) ^ k.1 = 16 / (8 * (2 : ℝ) ^ k.1) := by
                    field_simp [hn.ne']; ring
                  rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)]
                  norm_num
                linarith
            | pos =>
                simp only [AcctSign.val, reduceCtorEq, ↓reduceIte]
                have hcalc : -(1 / (2 * (2 : ℝ) ^ k.1)) + 1 / (8 * (2 : ℝ) ^ k.1) ≤ 0 := by
                  have : -(1 / (2 * (2 : ℝ) ^ k.1)) + 1 / (8 * (2 : ℝ) ^ k.1) =
                      -3 / (8 * (2 : ℝ) ^ k.1) := by field_simp [hn.ne']; ring
                  rw [this]
                  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
                linarith
  | final i =>
      have hi_eq : i = cellIdx (dyadicN T) (dyadicN_pos T) (qSeq t) := hprops.1
      have hqB := cellIdx_bounds (dyadicN T) (dyadicN_pos T) (qSeq t)
      rw [← hi_eq] at hqB
      have hN : (0 : ℝ) < (dyadicN T : ℝ) := Nat.cast_pos.mpr (dyadicN_pos T)
      simp only [acctRes, acctReport, varRate]
      have hlo : -1 / (2 * (dyadicN T : ℝ)) ≤
          (qSeq t : ℝ) - ((i.1 : ℝ) + 1 / 2) / (dyadicN T : ℝ) := by
        have : ((i.1 : ℝ) / (dyadicN T : ℝ)) - ((i.1 : ℝ) + 1 / 2) / (dyadicN T : ℝ) =
            -1 / (2 * (dyadicN T : ℝ)) := by field_simp [hN.ne']; ring
        linarith [hqB.1]
      have hhi : (qSeq t : ℝ) - ((i.1 : ℝ) + 1 / 2) / (dyadicN T : ℝ) ≤
          1 / (2 * (dyadicN T : ℝ)) := by
        have : (((i.1 : ℝ) + 1) / (dyadicN T : ℝ)) - ((i.1 : ℝ) + 1 / 2) / (dyadicN T : ℝ) =
            1 / (2 * (dyadicN T : ℝ)) := by field_simp [hN.ne']; ring
        linarith [hqB.2]
      have hcalc : 1 / (2 * (dyadicN T : ℝ)) + 1 / (8 * (dyadicN T : ℝ)) ≤ 1 / (dyadicN T : ℝ) := by
        have h1 : 1 / (2 * (dyadicN T : ℝ)) + 1 / (8 * (dyadicN T : ℝ)) =
            5 / (8 * (dyadicN T : ℝ)) := by field_simp [hN.ne']; ring
        have h2 : 1 / (dyadicN T : ℝ) = 8 / (8 * (dyadicN T : ℝ)) := by
          field_simp [hN.ne']
        rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)]
        norm_num
      have hneg_lo : -1 / (2 * (dyadicN T : ℝ)) = -(1 / (2 * (dyadicN T : ℝ))) := by ring
      cases s with
      | pos => simp only [AcctSign.val]; linarith
      | neg => simp only [AcctSign.val]; linarith

/-- Sequence-level good concentration event for `(qSeq, y)`. -/
def GoodConcSeq {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) : Prop :=
  ∀ (a : GridAcct T) (t1 t2 : Fin T), t1 ≤ t2 →
    let S := Finset.univ.filter fun t : Fin T => t1 ≤ t ∧ t ≤ t2 ∧ (decAt τ qSeq y t).acct = a
    |∑ t ∈ S, ((if y t then (1 : ℝ) else 0) - (qSeq t : ℝ))| ≤
      (S.card : ℝ) / (8 * (acctRes a : ℝ)) + 128 * (acctRes a : ℝ) * Real.log (2 * (T : ℝ))

/-- Final excursion decomposition (Eq. 13) for an account `a` ending with `s * Z_T(a) > 1`. -/
lemma final_excursion_bound {T : ℕ} (hT : 1 ≤ T)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    (hGood : GoodConcSeq τ qSeq y)
    {a : GridAcct T} {s : AcctSign}
    (hZT : 1 < s.val * (runSeq τ qSeq y T le_rfl).Z a) :
    ∃ t0 : Fin T,
      (decAt τ qSeq y t0).acct = a ∧
      (decAt τ qSeq y t0).isPlacement = true ∧
      (∀ t : Fin T, t0 < t → 1 < s.val * (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).Z a) ∧
      s.val * (runSeq τ qSeq y T le_rfl).Z a ≤
        1 + 128 * (acctRes a : ℝ) * Real.log (2 * (T : ℝ)) +
          varRate s a *
            ((Finset.univ.filter fun t : Fin T =>
              t0 ≤ t ∧ (decAt τ qSeq y t).acct = a ∧ (decAt τ qSeq y t).isPlacement = true).card : ℝ) := by
  let Eset : Finset (Fin T) := Finset.univ.filter fun t : Fin T =>
    s.val * (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).Z a ≤ 1
  have hEne : Eset.Nonempty := by
    refine ⟨⟨0, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [runSeq, initRespState]
  let t0 : Fin T := Eset.max' hEne
  have ht0_le : s.val * (runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).Z a ≤ 1 :=
    (Finset.mem_filter.mp (Finset.max'_mem Eset hEne)).2
  have hafter : ∀ t : Fin T, t0 < t → 1 < s.val * (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).Z a := by
    intro t ht
    by_contra hle
    have hmem : t ∈ Eset := Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_of_not_gt hle⟩
    exact not_lt_of_ge (Finset.le_max' Eset t hmem) ht
  have hsucc_gt : 1 < s.val * (runSeq τ qSeq y (t0.1 + 1) t0.2).Z a := by
    by_cases hlt : t0.1 + 1 < T
    · exact hafter ⟨t0.1 + 1, hlt⟩ (Nat.lt_succ_self t0.1)
    · have heq : t0.1 + 1 = T := by omega
      have hZeq : (runSeq τ qSeq y (t0.1 + 1) t0.2).Z a = (runSeq τ qSeq y T le_rfl).Z a := by
        rw [runSeq_Z_eq, runSeq_Z_eq, heq]
      rw [hZeq]
      exact hZT
  have ht0_acct : (decAt τ qSeq y t0).acct = a := by
    by_contra hne
    have hZsame : (runSeq τ qSeq y (t0.1 + 1) t0.2).Z a =
        (runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).Z a := by
      change (if a = (decAt τ qSeq y t0).acct then _ else _) = _
      simp only [Ne.symm hne, ↓reduceIte]
    rw [hZsame] at hsucc_gt
    linarith
  have ht0_pl : (decAt τ qSeq y t0).isPlacement = true := by
    by_contra hnot
    have hfls : (decAt τ qSeq y t0).isPlacement = false := Bool.eq_false_iff.mpr hnot
    have hpick : pickEligible (runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).Z (qSeq t0) = some a := by
      cases hp : pickEligible (runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).Z (qSeq t0) with
      | none => simp [decAt, decideStep, hp] at hfls
      | some a' =>
          have ha' : a' = a := by simpa [decAt, decideStep, hp] using ht0_acct
          rw [ha']
    obtain ⟨s', hs'Z, _⟩ := pickEligible_some_spec hpick
    have hZstep : (runSeq τ qSeq y (t0.1 + 1) t0.2).Z a =
        (runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).Z a +
          ((if y t0 then (1 : ℝ) else 0) - (acctReport a : ℝ)) := by
      change (if a = (decAt τ qSeq y t0).acct then
        (runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).Z a +
          ((if y t0 then (1 : ℝ) else 0) - (acctReport (decAt τ qSeq y t0).acct : ℝ))
        else _) = _
      rw [ht0_acct]; simp only [↓reduceIte]
    have habs : |(if y t0 then (1 : ℝ) else 0) - (acctReport a : ℝ)| ≤ 1 :=
      abs_bool_sub_unitI_le_one (y t0) (acctReport a)
    cases s <;> cases s' <;> simp only [AcctSign.val] at ht0_le hsucc_gt hs'Z ⊢
    · linarith
    · have h1 := (abs_le.mp habs).2; linarith
    · have h1 := (abs_le.mp habs).1; linarith
    · linarith
  refine ⟨t0, ht0_acct, ht0_pl, hafter, ?_⟩
  let tEnd : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
  have ht0_le_end : t0 ≤ tEnd := by
    change t0.1 ≤ T - 1; omega
  let S := Finset.univ.filter fun t : Fin T =>
    t0 ≤ t ∧ t ≤ tEnd ∧ (decAt τ qSeq y t).acct = a
  have hS_eq : S = Finset.univ.filter fun t : Fin T => t0 ≤ t ∧ (decAt τ qSeq y t).acct = a := by
    ext t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have ht_le : t ≤ tEnd := by change t.1 ≤ T - 1; omega
    simp [ht_le]
  have hconc := hGood a t0 tEnd ht0_le_end
  have hnoise : s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) - (qSeq t : ℝ)) ≤
      (S.card : ℝ) / (8 * (acctRes a : ℝ)) + 128 * (acctRes a : ℝ) * Real.log (2 * (T : ℝ)) := by
    have h1 : s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) - (qSeq t : ℝ)) ≤
        |∑ t ∈ S, ((if y t then (1 : ℝ) else 0) - (qSeq t : ℝ))| := by
      cases s with
      | pos => simp only [AcctSign.val, one_mul]; exact le_abs_self _
      | neg => simp only [AcctSign.val, neg_mul, one_mul]; exact neg_le_abs _
    exact le_trans h1 hconc
  have hdiff_eq :
      s.val * ((runSeq τ qSeq y T le_rfl).Z a - (runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).Z a) =
        s.val * ∑ t ∈ S, ((if y t then (1 : ℝ) else 0) - (qSeq t : ℝ)) +
        ∑ t ∈ S, s.val * ((qSeq t : ℝ) - (acctReport a : ℝ)) := by
    rw [runSeq_Z_sub τ qSeq y a t0, ← hS_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hcard_eq : (S.card : ℝ) / (8 * (acctRes a : ℝ)) =
      ∑ _t ∈ S, (1 / (8 * (acctRes a : ℝ))) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  let Pset := Finset.univ.filter fun t : Fin T =>
    t0 ≤ t ∧ (decAt τ qSeq y t).acct = a ∧ (decAt τ qSeq y t).isPlacement = true
  let Cset := Finset.univ.filter fun t : Fin T =>
    t0 ≤ t ∧ (decAt τ qSeq y t).acct = a ∧ (decAt τ qSeq y t).isPlacement = false
  have hPC_union : Pset ∪ Cset = S := by
    rw [hS_eq]
    ext t
    simp only [Pset, Cset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (decAt τ qSeq y t).isPlacement <;> simp
  have hPC_disj : Disjoint Pset Cset := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2; rw [h1.2.2] at h2; exact Bool.noConfusion h2.2.2
  have hC_nonpos : ∀ t ∈ Cset,
      s.val * ((qSeq t : ℝ) - (acctReport a : ℝ)) + 1 / (8 * (acctRes a : ℝ)) ≤ 0 := by
    intro t ht
    obtain ⟨ht0_le_t, hta, htfls⟩ := (Finset.mem_filter.mp ht).2
    have hgt : t0 < t := by
      rcases lt_or_eq_of_le ht0_le_t with hlt | rfl
      · exact hlt
      · rw [ht0_pl] at htfls; exact Bool.noConfusion htfls
    have hZt_gt : 1 < s.val * (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).Z a := hafter t hgt
    have hpick : pickEligible (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).Z (qSeq t) = some a := by
      cases hp : pickEligible (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).Z (qSeq t) with
      | none => simp [decAt, decideStep, hp] at htfls
      | some a' =>
          have ha' : a' = a := by simpa [decAt, decideStep, hp] using hta
          rw [ha']
    obtain ⟨s', hs'Z, hs'drift⟩ := pickEligible_some_spec hpick
    have hs'_eq : s' = s := by
      cases s <;> cases s'
      · rfl
      · simp only [AcctSign.val] at hZt_gt hs'Z; linarith
      · simp only [AcctSign.val] at hZt_gt hs'Z; linarith
      · rfl
    subst hs'_eq
    have hn : (0 : ℝ) < (acctRes a : ℝ) := Nat.cast_pos.mpr (acctRes_pos a)
    have hcalc : -1 / (4 * (acctRes a : ℝ)) + 1 / (8 * (acctRes a : ℝ)) ≤ 0 := by
      have : -1 / (4 * (acctRes a : ℝ)) + 1 / (8 * (acctRes a : ℝ)) =
          -1 / (8 * (acctRes a : ℝ)) := by field_simp [hn.ne']; ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith
  have hsum_S :
      ∑ t ∈ S, (s.val * ((qSeq t : ℝ) - (acctReport a : ℝ)) + 1 / (8 * (acctRes a : ℝ))) ≤
        varRate s a * (Pset.card : ℝ) := by
    rw [← hPC_union, Finset.sum_union hPC_disj]
    have hCsum : ∑ t ∈ Cset,
        (s.val * ((qSeq t : ℝ) - (acctReport a : ℝ)) + 1 / (8 * (acctRes a : ℝ))) ≤ 0 :=
      Finset.sum_nonpos hC_nonpos
    have hPsum : ∑ t ∈ Pset,
        (s.val * ((qSeq t : ℝ) - (acctReport a : ℝ)) + 1 / (8 * (acctRes a : ℝ))) ≤
        varRate s a * (Pset.card : ℝ) := by
      calc ∑ t ∈ Pset, (s.val * ((qSeq t : ℝ) - (acctReport a : ℝ)) + 1 / (8 * (acctRes a : ℝ)))
          ≤ ∑ _t ∈ Pset, varRate s a := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨_, hta, htpl⟩ := (Finset.mem_filter.mp ht).2
            exact placement_drift_bound τ qSeq y hZT htpl hta
        _ = varRate s a * (Pset.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hS_split :
      ∑ t ∈ S, (s.val * ((qSeq t : ℝ) - (acctReport a : ℝ)) + 1 / (8 * (acctRes a : ℝ))) =
        (∑ t ∈ S, s.val * ((qSeq t : ℝ) - (acctReport a : ℝ))) +
          (S.card : ℝ) / (8 * (acctRes a : ℝ)) := by
    rw [Finset.sum_add_distrib, ← hcard_eq]
  linarith

/-! ### Triangle inequality `calScore ≤ ∑ |Z|` and Charging `U3` -/

lemma calScore_le_sum_abs_Z {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) :
    calScore (trajOfSeq τ qSeq y) ≤ ∑ a : GridAcct T, |(runSeq τ qSeq y T le_rfl).Z a| := by
  unfold calScore
  have hfib : ∀ v : UnitI,
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => (trajOfSeq τ qSeq y t).1 = v),
        ((if (trajOfSeq τ qSeq y t).2 then (1 : ℝ) else 0) - (v : ℝ)) =
      ∑ a ∈ Finset.univ.filter (fun a : GridAcct T => acctReport a = v),
        (runSeq τ qSeq y T le_rfl).Z a := by
    intro v
    have h1 :
        ∑ a ∈ Finset.univ.filter (fun a : GridAcct T => acctReport a = v),
          ∑ t ∈ (Finset.univ.filter (fun t : Fin T => (trajOfSeq τ qSeq y t).1 = v)).filter
              (fun t => (decAt τ qSeq y t).acct = a),
            ((if (trajOfSeq τ qSeq y t).2 then (1 : ℝ) else 0) - (v : ℝ)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => (trajOfSeq τ qSeq y t).1 = v),
          ((if (trajOfSeq τ qSeq y t).2 then (1 : ℝ) else 0) - (v : ℝ)) :=
      Finset.sum_fiberwise_of_maps_to
        (g := fun t => (decAt τ qSeq y t).acct)
        (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩) _
    rw [← h1]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hav : acctReport a = v := (Finset.mem_filter.mp ha).2
    rw [runSeq_Z_eq τ qSeq y a T le_rfl]
    refine Finset.sum_congr ?_ (fun t _ => by simp only [trajOfSeq, hav]; rfl)
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hta⟩; exact ⟨t.2, hta⟩
    · rintro ⟨_, hta⟩
      refine ⟨?_, hta⟩
      change acctReport (decAt τ qSeq y t).acct = v
      rw [hta, hav]
  calc ∑ v ∈ Finset.univ.image (fun t => (trajOfSeq τ qSeq y t).1),
          |∑ t ∈ Finset.univ.filter (fun t => (trajOfSeq τ qSeq y t).1 = v),
            ((if (trajOfSeq τ qSeq y t).2 then (1 : ℝ) else 0) - (v : ℝ))|
      = ∑ v ∈ Finset.univ.image (fun t => (trajOfSeq τ qSeq y t).1),
          |∑ a ∈ Finset.univ.filter (fun a : GridAcct T => acctReport a = v),
            (runSeq τ qSeq y T le_rfl).Z a| :=
        Finset.sum_congr rfl fun v _ => by rw [hfib v]
    _ ≤ ∑ v ∈ Finset.univ.image (fun t => (trajOfSeq τ qSeq y t).1),
          ∑ a ∈ Finset.univ.filter (fun a : GridAcct T => acctReport a = v),
            |(runSeq τ qSeq y T le_rfl).Z a| :=
        Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ dyadicGrid T,
          ∑ a ∈ Finset.univ.filter (fun a : GridAcct T => acctReport a = v),
            |(runSeq τ qSeq y T le_rfl).Z a| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
        exact acctReport_mem_dyadicGrid _
    _ = ∑ a : GridAcct T, |(runSeq τ qSeq y T le_rfl).Z a| :=
        Finset.sum_fiberwise_of_maps_to (fun a _ => acctReport_mem_dyadicGrid a) _

/-- Level-`k` total table cost summed over the 4 residue-mod-4 words. -/
noncomputable def levelTableCost {T : ℕ} (B : ℕ)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (k : Fin (K_max T)) : ℝ :=
  ∑ r : Fin 4, tableCost B (τ k r) (finalWord τ qSeq y k r)

/-- Helper: a placement at `t` inside a final excursion of `a` (with sign `s`) induces a weak suffix
at any applicable level `lev` (either `a`'s own level or `a`'s parent level). -/
private lemma placement_weak_suffix {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    {a : GridAcct T} {s : AcctSign} {t : Fin T}
    (hpl : (decAt τ qSeq y t).isPlacement = true)
    (hafter : ∀ t' : Fin T, t < t' → 1 < s.val * (runSeq τ qSeq y t'.1 (Nat.le_of_lt t'.2)).Z a)
    (lev : Fin (K_max T)) (hres : 2 ^ lev.1 ≤ acctRes a)
    (hlo : (((cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq t)).1 : ℝ) - 1 / 2) / (2 ^ lev.1 : ℝ) ≤
      (acctReport a : ℝ))
    (hhi : (acctReport a : ℝ) ≤
      (((cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq t)).1 : ℝ) + 3 / 2) / (2 ^ lev.1 : ℝ)) :
    let j := cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq t)
    let r := res4 j
    let hne : NeWord (2 ^ lev.1) T :=
      ⟨(runSeq τ qSeq y (t.1 + 1) t.2).words lev r, by
        have happ := (decAt_placement_props τ qSeq y hpl).2.1 lev
        have hlen := runSeq_words_length_le τ qSeq y lev r (t.1 + 1) t.2
        refine ⟨?_, le_trans hlen t.2⟩
        rw [happ]; simp⟩
    lastSym hne = j ∧ isWeakDir s hne (finalWord τ qSeq y lev r) := by
  intro j r hne
  have hcast2 : ((2 ^ lev.1 : ℕ) : ℝ) = (2 : ℝ) ^ lev.1 := by push_cast; rfl
  have hlo' : ((j.1 : ℝ) - 1 / 2) / ((2 ^ lev.1 : ℕ) : ℝ) ≤ (acctReport a : ℝ) := by
    rw [hcast2]; exact hlo
  have hhi' : (acctReport a : ℝ) ≤ ((j.1 : ℝ) + 3 / 2) / ((2 ^ lev.1 : ℕ) : ℝ) := by
    rw [hcast2]; exact hhi
  have happ : (runSeq τ qSeq y (t.1 + 1) t.2).words lev r =
      (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words lev r ++ [j] :=
    (decAt_placement_props τ qSeq y hpl).2.1 lev
  have hlast : lastSym hne = j := by
    unfold lastSym
    simp only [hne, happ, List.getLast_append_singleton]
  obtain ⟨suf, hsuf_eq, hsuf_prop⟩ :=
    runSeq_words_suffix τ qSeq y lev r (t.1 + 1) t.2 T le_rfl t.2
  refine ⟨hlast, ?_⟩
  cases s with
  | pos =>
      refine ⟨suf, hsuf_eq, fun x hx => ?_⟩
      obtain ⟨t', ht'1, _, ht'pl, hxeq, hxr⟩ := hsuf_prop x hx
      have ht_lt : t < t' := ht'1
      have hZt' := hafter t' ht_lt
      have hnel := (decAt_placement_props τ qSeq y ht'pl).1 a
      have hmod : (cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq t')).1 % 4 = j.1 % 4 := by
        have : res4 (cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq t')) = res4 j := by
          rw [← hxeq, hxr]
        exact congrArg Fin.val this
      have hord := not_eligible_gives_weak_order (pow_two_pos lev.1) hres hlo' hhi' hZt' hnel hmod
      rw [hlast, hxeq]
      exact hord
  | neg =>
      refine ⟨suf, hsuf_eq, fun x hx => ?_⟩
      obtain ⟨t', ht'1, _, ht'pl, hxeq, hxr⟩ := hsuf_prop x hx
      have ht_lt : t < t' := ht'1
      have hZt' := hafter t' ht_lt
      have hnel := (decAt_placement_props τ qSeq y ht'pl).1 a
      have hmod : (cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq t')).1 % 4 = j.1 % 4 := by
        have : res4 (cellIdx (2 ^ lev.1) (pow_two_pos lev.1) (qSeq t')) = res4 j := by
          rw [← hxeq, hxr]
        exact congrArg Fin.val this
      have hord := not_eligible_gives_weak_order (pow_two_pos lev.1) hres hlo' hhi' hZt' hnel hmod
      rw [hlast, hxeq]
      exact hord

/-- Sign of an account's final residual (`+1` if `Z_T > 1`, else `-1`). -/
noncomputable def excSign {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (a : GridAcct T) : AcctSign :=
  if 1 < (runSeq τ qSeq y T le_rfl).Z a then .pos else .neg

/-- Predicate that account `a` ends with `|Z_T(a)| > 1`. -/
def hasExc {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (a : GridAcct T) : Prop :=
  1 < |(runSeq τ qSeq y T le_rfl).Z a|

private lemma excSign_gt {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) {a : GridAcct T}
    (h : hasExc τ qSeq y a) :
    1 < (excSign τ qSeq y a).val * (runSeq τ qSeq y T le_rfl).Z a := by
  by_cases hpos : 1 < (runSeq τ qSeq y T le_rfl).Z a
  · simp [excSign, hpos, AcctSign.val]
  · have hneg : 1 < -(runSeq τ qSeq y T le_rfl).Z a := by
      rcases lt_abs.mp h with h1 | h2
      · exact absurd h1 hpos
      · exact h2
    simp [excSign, hpos, AcctSign.val, hneg]

private lemma excSign_abs {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) {a : GridAcct T}
    (h : hasExc τ qSeq y a) :
    |(runSeq τ qSeq y T le_rfl).Z a| =
      (excSign τ qSeq y a).val * (runSeq τ qSeq y T le_rfl).Z a := by
  have hgt := excSign_gt τ qSeq y h
  cases hs : excSign τ qSeq y a with
  | pos =>
      rw [hs] at hgt; simp only [AcctSign.val, one_mul] at hgt ⊢
      exact abs_of_pos (by linarith)
  | neg =>
      rw [hs] at hgt; simp only [AcctSign.val, neg_mul, one_mul] at hgt ⊢
      exact abs_of_neg (by linarith)

/-- First placement date `t0` of account `a`'s final excursion (default `0` if `|Z_T(a)| ≤ 1`). -/
noncomputable def excStart {T : ℕ} (hT : 1 ≤ T)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (hGood : GoodConcSeq τ qSeq y)
    (a : GridAcct T) : Fin T :=
  if h : hasExc τ qSeq y a then
    (final_excursion_bound hT τ qSeq y hGood (excSign_gt τ qSeq y h)).choose
  else ⟨0, hT⟩

/-- Placement dates of account `a` within its final excursion `[excStart a, T - 1]`. -/
noncomputable def excPset {T : ℕ} (hT : 1 ≤ T)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (hGood : GoodConcSeq τ qSeq y)
    (a : GridAcct T) : Finset (Fin T) :=
  Finset.univ.filter fun t : Fin T =>
    excStart hT τ qSeq y hGood a ≤ t ∧ (decAt τ qSeq y t).acct = a ∧ (decAt τ qSeq y t).isPlacement = true

/-- Table action corresponding to an `AcctSign`. -/
def AcctSign.toTableAction : AcctSign → TableAction
  | .pos => .pos
  | .neg => .neg

/-- Unified interior-level placement counting bound for sign `σ ∈ {.pos, .neg}`. -/
private lemma interior_sign_card_le {T : ℕ} (hT : 1 ≤ T)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (hGood : GoodConcSeq τ qSeq y)
    (k : Fin (K_max T)) (σ : AcctSign) :
    (∑ i : Fin (2 ^ k.1),
      if hasExc τ qSeq y (GridAcct.interior k i σ) ∧
          excSign τ qSeq y (GridAcct.interior k i σ) = σ
      then (excPset hT τ qSeq y hGood (GridAcct.interior k i σ)).card else 0) ≤
    ∑ r : Fin 4,
      (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
        τ k r h = σ.toTableAction ∧ isWeakDir σ h (finalWord τ qSeq y k r)).card := by
  let fSet (i : Fin (2 ^ k.1)) : Finset (Fin T) :=
    if hasExc τ qSeq y (GridAcct.interior k i σ) ∧
        excSign τ qSeq y (GridAcct.interior k i σ) = σ
    then excPset hT τ qSeq y hGood (GridAcct.interior k i σ) else ∅
  let sigSet : Finset (Fin T) := Finset.univ.biUnion fSet
  have hsum_eq :
      (∑ i : Fin (2 ^ k.1),
        if hasExc τ qSeq y (GridAcct.interior k i σ) ∧
            excSign τ qSeq y (GridAcct.interior k i σ) = σ
        then (excPset hT τ qSeq y hGood (GridAcct.interior k i σ)).card else 0) = sigSet.card := by
    have hcard : sigSet.card = ∑ i : Fin (2 ^ k.1), (fSet i).card := by
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      dsimp only [Function.onFun, fSet, excPset]
      split_ifs
      · rw [Finset.disjoint_filter]
        intro t _ h1 h2
        rw [h1.2.1] at h2
        have : i = j := by injection h2.2.1
        exact hij this
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    rw [hcard]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [fSet]; split_ifs <;> simp
  rw [hsum_eq]
  let target := Finset.univ.biUnion fun r : Fin 4 =>
    (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
      τ k r h = σ.toTableAction ∧ isWeakDir σ h (finalWord τ qSeq y k r)).map
      ⟨fun h => (r, h), fun _ _ hh => (Prod.mk.inj hh).2⟩
  have htarget_card : target.card =
      ∑ r : Fin 4,
        (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
          τ k r h = σ.toTableAction ∧ isWeakDir σ h (finalWord τ qSeq y k r)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => Finset.card_map _
    · intro r1 _ r2 _ hr
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨h1, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨h2, _, heq⟩
      exact hr (Prod.mk.inj heq).1.symm
  rw [← htarget_card]
  let φ (t : Fin T) : Fin 4 × NeWord (2 ^ k.1) T :=
    let i := cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t)
    let r := res4 i
    let w := (runSeq τ qSeq y (t.1 + 1) t.2).words k r
    if hw : 1 ≤ w.length ∧ w.length ≤ T then (r, ⟨w, hw⟩)
    else (r, ⟨[i], by simp [hT]⟩)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨i, _, hti⟩
    dsimp only [fSet] at hti
    split_ifs at hti with hcond
    · obtain ⟨hexc, hsign⟩ := hcond
      obtain ⟨ht0_le, hta, htpl⟩ := (Finset.mem_filter.mp hti).2
      have hspec := (final_excursion_bound hT τ qSeq y hGood (excSign_gt τ qSeq y hexc)).choose_spec
      have ht0_eq : excStart hT τ qSeq y hGood (GridAcct.interior k i σ) =
          (final_excursion_bound hT τ qSeq y hGood (excSign_gt τ qSeq y hexc)).choose := by
        simp only [excStart, hexc, ↓reduceDIte]
      have hprops := (decAt_placement_props τ qSeq y htpl).2.2
      rw [hta] at hprops
      have hi_eq : i = cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t) := hprops.1
      have happ := (decAt_placement_props τ qSeq y htpl).2.1 k
      let cellT := cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t)
      have hlen_le : ((runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 cellT)).length ≤ T :=
        le_trans (runSeq_words_length_le τ qSeq y k _ (t.1 + 1) t.2) t.2
      have hlen_ge : 1 ≤ ((runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 cellT)).length := by
        rw [happ]; simp
      have hφ : φ t = (res4 cellT, ⟨(runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 cellT), hlen_ge, hlen_le⟩) := by
        dsimp only [φ, cellT]
        split_ifs with hw
        · rfl
        · exact absurd ⟨hlen_ge, hlen_le⟩ hw
      have hweak : isWeakDir σ
          ⟨(runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 cellT), hlen_ge, hlen_le⟩
          (finalWord τ qSeq y k (res4 cellT)) := by
        have hb := acctReport_cell_bounds_interior k i σ
        have hlo' : ((cellT.1 : ℝ) - 1 / 2) / (2 ^ k.1 : ℝ) ≤ (acctReport (GridAcct.interior k i σ) : ℝ) := by
          dsimp only [cellT]; rw [← hi_eq]; exact hb.1
        have hhi' : (acctReport (GridAcct.interior k i σ) : ℝ) ≤ ((cellT.1 : ℝ) + 3 / 2) / (2 ^ k.1 : ℝ) := by
          dsimp only [cellT]; rw [← hi_eq]; exact hb.2
        have hafter_t : ∀ t' : Fin T, t < t' →
            1 < σ.val * (runSeq τ qSeq y t'.1 (Nat.le_of_lt t'.2)).Z (GridAcct.interior k i σ) := by
          intro t' ht'
          have := hspec.2.2.1 t' (lt_of_le_of_lt (by rwa [← ht0_eq]) ht')
          rwa [hsign] at this
        exact (placement_weak_suffix τ qSeq y htpl hafter_t k le_rfl hlo' hhi').2
      have hτ : τ k (res4 cellT)
          ⟨(runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 cellT), hlen_ge, hlen_le⟩ = σ.toTableAction := by
        have hev := hprops.2.1
        have happ_i : (runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 cellT) =
            (runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k (res4 cellT) ++ [cellT] := happ
        rw [hi_eq] at hev
        have hlen_app : 1 ≤ ((runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k (res4 cellT) ++ [cellT]).length ∧
            ((runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k (res4 cellT) ++ [cellT]).length ≤ T := by
          rw [← happ_i]; exact ⟨hlen_ge, hlen_le⟩
        unfold evalTable at hev
        split_ifs at hev with hw
        · have hne_eq' :
              (⟨(runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words k (res4 cellT) ++ [cellT], hw⟩ :
                NeWord (2 ^ k.1) T) =
              ⟨(runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 cellT), hlen_ge, hlen_le⟩ :=
            Subtype.ext happ_i.symm
          rw [hne_eq'] at hev
          cases σ <;> exact hev
        · exact absurd hlen_app hw
      simp only [Finset.mem_coe, target, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, Finset.mem_filter]
      exact ⟨res4 cellT, ⟨(runSeq τ qSeq y (t.1 + 1) t.2).words k (res4 cellT), hlen_ge, hlen_le⟩,
        ⟨hτ, hweak⟩, hφ.symm⟩
    · exact False.elim (Finset.notMem_empty t hti)
  · intro t1 ht1 t2 ht2 heq
    by_contra hne
    rcases Finset.mem_biUnion.mp ht1 with ⟨i1, _, ht1i⟩
    rcases Finset.mem_biUnion.mp ht2 with ⟨i2, _, ht2i⟩
    dsimp only [fSet] at ht1i ht2i
    split_ifs at ht1i with hc1
    · split_ifs at ht2i with hc2
      · have ht1pl := (Finset.mem_filter.mp ht1i).2.2.2
        have ht2pl := (Finset.mem_filter.mp ht2i).2.2.2
        have happ1 := (decAt_placement_props τ qSeq y ht1pl).2.1 k
        have happ2 := (decAt_placement_props τ qSeq y ht2pl).2.1 k
        have hlen1_le := le_trans (runSeq_words_length_le τ qSeq y k
            (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t1))) (t1.1 + 1) t1.2) t1.2
        have hlen2_le := le_trans (runSeq_words_length_le τ qSeq y k
            (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t2))) (t2.1 + 1) t2.2) t2.2
        have hlen1_ge : 1 ≤ ((runSeq τ qSeq y (t1.1 + 1) t1.2).words k
            (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t1)))).length := by rw [happ1]; simp
        have hlen2_ge : 1 ≤ ((runSeq τ qSeq y (t2.1 + 1) t2.2).words k
            (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t2)))).length := by rw [happ2]; simp
        have hφ1 : φ t1 = (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t1)),
            ⟨(runSeq τ qSeq y (t1.1 + 1) t1.2).words k _, hlen1_ge, hlen1_le⟩) := by
          dsimp only [φ]; simp [hlen1_ge, hlen1_le]
        have hφ2 : φ t2 = (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t2)),
            ⟨(runSeq τ qSeq y (t2.1 + 1) t2.2).words k _, hlen2_ge, hlen2_le⟩) := by
          dsimp only [φ]; simp [hlen2_ge, hlen2_le]
        rw [hφ1, hφ2] at heq
        have hr_eq : res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t1)) =
            res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t2)) := (Prod.mk.inj heq).1
        have hw_eq : (runSeq τ qSeq y (t1.1 + 1) t1.2).words k
            (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t1))) =
            (runSeq τ qSeq y (t2.1 + 1) t2.2).words k
            (res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t2))) :=
          congrArg Subtype.val (Prod.mk.inj heq).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let r2 := res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t2))
          obtain ⟨suf, hsuf, _⟩ := runSeq_words_suffix τ qSeq y k r2 (t1.1 + 1) t1.2 t2.1 (Nat.le_of_lt t2.2) hlt
          rw [hr_eq] at hw_eq
          have hlen_lt : ((runSeq τ qSeq y (t1.1 + 1) t1.2).words k r2).length <
              ((runSeq τ qSeq y (t2.1 + 1) t2.2).words k r2).length := by
            rw [happ2, hsuf]; simp
          rw [hw_eq] at hlen_lt; exact lt_irrefl _ hlen_lt
        · let r1 := res4 (cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t1))
          obtain ⟨suf, hsuf, _⟩ := runSeq_words_suffix τ qSeq y k r1 (t2.1 + 1) t2.2 t1.1 (Nat.le_of_lt t1.2) hgt
          rw [← hr_eq] at hw_eq
          have hlen_lt : ((runSeq τ qSeq y (t2.1 + 1) t2.2).words k r1).length <
              ((runSeq τ qSeq y (t1.1 + 1) t1.2).words k r1).length := by
            rw [happ1, hsuf]; simp
          rw [hw_eq] at hlen_lt; exact lt_irrefl _ hlen_lt
      · exact False.elim (Finset.notMem_empty t2 ht2i)
    · exact False.elim (Finset.notMem_empty t1 ht1i)

/-- Parent `↓`-charge indicator at interior level `m` and cell `j`. -/
noncomputable def parentDownInd {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    (m : Fin (K_max T)) (j : Fin (2 ^ m.1)) : ℝ :=
  (if ∃ h : NeWord (2 ^ m.1) T, lastSym h = j ∧ τ m (res4 j) h = .down ∧
      isWeakRight h (finalWord τ qSeq y m (res4 j)) then (1 : ℝ) else 0) +
  (if ∃ h : NeWord (2 ^ m.1) T, lastSym h = j ∧ τ m (res4 j) h = .down ∧
      isWeakLeft h (finalWord τ qSeq y m (res4 j)) then (1 : ℝ) else 0)

private lemma parentDownInd_nonneg {T : ℕ}
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    (m : Fin (K_max T)) (j : Fin (2 ^ m.1)) :
    0 ≤ parentDownInd τ qSeq y m j := by
  unfold parentDownInd
  refine add_nonneg ?_ ?_ <;> split_ifs <;> norm_num

private lemma parent_witness_ge_one {T : ℕ} (hT : 1 ≤ T)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (hGood : GoodConcSeq τ qSeq y)
    {a : GridAcct T} (m : Fin (K_max T)) (j : Fin (2 ^ m.1))
    (hexc : hasExc τ qSeq y a) (hres : acctRes a = 2 * 2 ^ m.1)
    (hpar : ∀ t : Fin T, (decAt τ qSeq y t).isPlacement = true → (decAt τ qSeq y t).acct = a →
      cellIdx (2 ^ m.1) (pow_two_pos m.1) (qSeq t) = j ∧
      evalTable (τ m (res4 j))
        ((runSeq τ qSeq y t.1 (Nat.le_of_lt t.2)).words m (res4 j) ++ [j]) = .down)
    (hbounds : ((j.1 : ℝ) - 1 / 2) / (2 ^ m.1 : ℝ) ≤ (acctReport a : ℝ) ∧
      (acctReport a : ℝ) ≤ ((j.1 : ℝ) + 3 / 2) / (2 ^ m.1 : ℝ)) :
    1 ≤ parentDownInd τ qSeq y m j := by
  have hspec := (final_excursion_bound hT τ qSeq y hGood (excSign_gt τ qSeq y hexc)).choose_spec
  set t0 := (final_excursion_bound hT τ qSeq y hGood (excSign_gt τ qSeq y hexc)).choose
  obtain ⟨ht0_acct, ht0_pl, hafter, _⟩ := hspec
  obtain ⟨hj_eq, hev_down⟩ := hpar t0 ht0_pl ht0_acct
  have happ := (decAt_placement_props τ qSeq y ht0_pl).2.1 m
  rw [hj_eq] at happ
  have hlen_le : ((runSeq τ qSeq y (t0.1 + 1) t0.2).words m (res4 j)).length ≤ T :=
    le_trans (runSeq_words_length_le τ qSeq y m (res4 j) (t0.1 + 1) t0.2) t0.2
  have hlen_ge : 1 ≤ ((runSeq τ qSeq y (t0.1 + 1) t0.2).words m (res4 j)).length := by
    rw [happ]; simp
  let hne : NeWord (2 ^ m.1) T :=
    ⟨(runSeq τ qSeq y (t0.1 + 1) t0.2).words m (res4 j), hlen_ge, hlen_le⟩
  have hτ_down : τ m (res4 j) hne = .down := by
    have hlen_app : 1 ≤ ((runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).words m (res4 j) ++ [j]).length ∧
        ((runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).words m (res4 j) ++ [j]).length ≤ T := by
      rw [← happ]; exact ⟨hlen_ge, hlen_le⟩
    have heq_ne :
        (⟨(runSeq τ qSeq y t0.1 (Nat.le_of_lt t0.2)).words m (res4 j) ++ [j], hlen_app⟩ :
          NeWord (2 ^ m.1) T) = hne := Subtype.ext happ.symm
    unfold evalTable at hev_down
    simp only [hlen_app, and_self, ↓reduceDIte] at hev_down
    rw [heq_ne] at hev_down
    exact hev_down
  have hpw := placement_weak_suffix τ qSeq y ht0_pl hafter m
    (by omega : 2 ^ m.1 ≤ acctRes a) (by rw [hj_eq]; exact hbounds.1) (by rw [hj_eq]; exact hbounds.2)
  have hlast : lastSym hne = j := by
    unfold lastSym; simp only [hne, happ, List.getLast_append_singleton]
  have hweak_dir : isWeakDir (excSign τ qSeq y a) hne (finalWord τ qSeq y m (res4 j)) := by
    simpa only [hj_eq, hne] using hpw.2
  unfold parentDownInd
  cases hs : excSign τ qSeq y a with
  | pos =>
      rw [hs] at hweak_dir
      have hex1 : ∃ h : NeWord (2 ^ m.1) T, lastSym h = j ∧ τ m (res4 j) h = .down ∧
          isWeakRight h (finalWord τ qSeq y m (res4 j)) := ⟨hne, hlast, hτ_down, hweak_dir⟩
      have hnn2 : (0 : ℝ) ≤ if ∃ h : NeWord (2 ^ m.1) T, lastSym h = j ∧ τ m (res4 j) h = .down ∧
          isWeakLeft h (finalWord τ qSeq y m (res4 j)) then 1 else 0 := by split_ifs <;> norm_num
      simp only [hex1, ↓reduceIte]; linarith
  | neg =>
      rw [hs] at hweak_dir
      have hex2 : ∃ h : NeWord (2 ^ m.1) T, lastSym h = j ∧ τ m (res4 j) h = .down ∧
          isWeakLeft h (finalWord τ qSeq y m (res4 j)) := ⟨hne, hlast, hτ_down, hweak_dir⟩
      have hnn1 : (0 : ℝ) ≤ if ∃ h : NeWord (2 ^ m.1) T, lastSym h = j ∧ τ m (res4 j) h = .down ∧
          isWeakRight h (finalWord τ qSeq y m (res4 j)) then 1 else 0 := by split_ifs <;> norm_num
      simp only [hex2, ↓reduceIte]; linarith

private lemma parent_fib_card_le_two {n m : ℕ} (h : n = 2 * m) (j : Fin m) :
    (Finset.univ.filter fun i : Fin n => (⟨i.1 / 2, by omega⟩ : Fin m) = j).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun i : Fin n => (⟨i.1 / 2, by omega⟩ : Fin m) = j).image Fin.val ⊆
      ({2 * j.1, 2 * j.1 + 1} : Finset ℕ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hpar : i.1 / 2 = j.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 : (Finset.univ.filter fun i : Fin n => (⟨i.1 / 2, by omega⟩ : Fin m) = j).card =
      ((Finset.univ.filter fun i : Fin n => (⟨i.1 / 2, by omega⟩ : Fin m) = j).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [h1]
  exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

private lemma resCost_interior_ge1_le {T : ℕ} (hT : 1 ≤ T)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (hGood : GoodConcSeq τ qSeq y)
    (k : Fin (K_max T)) (hk1 : 1 ≤ k.1) :
    let m : Fin (K_max T) := ⟨k.1 - 1, by omega⟩
    ∑ i : Fin (2 ^ k.1), ∑ σ : AcctSign,
        (if hasExc τ qSeq y (GridAcct.interior k i σ) then (acctRes (GridAcct.interior k i σ) : ℝ) else 0) ≤
      ∑ j : Fin (2 ^ m.1), 8 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j := by
  intro m
  have hpow : 2 ^ k.1 = 2 * 2 ^ m.1 := by
    have hk_eq : k.1 = m.1 + 1 := by dsimp only [m]; omega
    rw [hk_eq, pow_succ, mul_comm]
  let par (i : Fin (2 ^ k.1)) : Fin (2 ^ m.1) := ⟨i.1 / 2, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (2 ^ m.1))))
    (g := par) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun j _ => ?_
  have hfib_card : (Finset.univ.filter fun i : Fin (2 ^ k.1) => par i = j).card ≤ 2 :=
    parent_fib_card_le_two hpow j
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k.1) => par i = j), ∀ σ : AcctSign,
      (if hasExc τ qSeq y (GridAcct.interior k i σ) then (acctRes (GridAcct.interior k i σ) : ℝ) else 0) ≤
        2 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j := by
    intro i hi σ
    have hpar : i.1 / 2 = j.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
    split_ifs with hexc
    · have h1 : 1 ≤ parentDownInd τ qSeq y m j := by
        refine parent_witness_ge_one hT τ qSeq y hGood m j hexc hpow ?_ ?_
        · intro t hpl hact
          have hprops := (decAt_placement_props τ qSeq y hpl).2.2
          rw [hact] at hprops
          have hi_eq : i = cellIdx (2 ^ k.1) (pow_two_pos k.1) (qSeq t) := hprops.1
          have hj_eq : cellIdx (2 ^ m.1) (pow_two_pos m.1) (qSeq t) = j := by
            ext
            have hcp := cellIdx_parent (2 ^ m.1) (pow_two_pos m.1) (qSeq t)
            have hi_val : i.1 = (cellIdx (2 * 2 ^ m.1) (by omega) (qSeq t)).1 :=
              (congrArg Fin.val hi_eq).trans (cellIdx_val_congr hpow _ _ (qSeq t))
            rw [← hpar, hi_val, hcp]
          have hmlt : m < k := by change m.1 < k.1; dsimp only [m]; omega
          have hdown := hprops.2.2 m hmlt
          rw [hj_eq] at hdown
          exact ⟨hj_eq, hdown⟩
        · have hb := acctReport_cell_bounds_interior k i σ
          have hcast : (2 : ℝ) ^ k.1 = ((2 * 2 ^ m.1 : ℕ) : ℝ) := by
            rw [← hpow]; push_cast; rfl
          rw [hcast] at hb
          have hpb := cell_bounds_to_parent (pow_two_pos m.1) hb.1 hb.2
          have hcast_m : ((2 ^ m.1 : ℕ) : ℝ) = (2 : ℝ) ^ m.1 := by push_cast; rfl
          rw [hcast_m, hpar] at hpb
          exact hpb
      simp only [acctRes]
      have hpowR : ((2 ^ k.1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m.1 := by rw [hpow]; push_cast; rfl
      rw [hpowR]
      calc 2 * (2 : ℝ) ^ m.1 = 2 * (2 : ℝ) ^ m.1 * 1 := (mul_one _).symm
        _ ≤ 2 * (2 : ℝ) ^ m.1 * parentDownInd τ qSeq y m j :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    · exact mul_nonneg (by positivity) (parentDownInd_nonneg τ qSeq y m j)
  have hfib_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k.1) => par i = j),
          ∑ σ : AcctSign,
            (if hasExc τ qSeq y (GridAcct.interior k i σ) then (acctRes (GridAcct.interior k i σ) : ℝ) else 0) ≤
        ((Finset.univ.filter fun i : Fin (2 ^ k.1) => par i = j).card : ℝ) *
          (2 * (2 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j)) := by
    let C : ℝ := 2 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k.1) => par i = j),
            ∑ σ : AcctSign,
              (if hasExc τ qSeq y (GridAcct.interior k i σ) then (acctRes (GridAcct.interior k i σ) : ℝ) else 0)
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 ^ k.1) => par i = j),
            ∑ _σ : AcctSign, C :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun σ _ => hterm i hi σ
      _ = ((Finset.univ.filter fun i : Fin (2 ^ k.1) => par i = j).card : ℝ) * (2 * C) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, card_acctSign,
            nsmul_eq_mul]
          norm_num
  have hnn : 0 ≤ 2 * (2 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j) :=
    mul_nonneg (by norm_num) (mul_nonneg (by positivity) (parentDownInd_nonneg τ qSeq y m j))
  have hle2 : ((Finset.univ.filter fun i : Fin (2 ^ k.1) => par i = j).card : ℝ) *
      (2 * (2 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j)) ≤
      2 * (2 * (2 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card) hnn
  linarith

private lemma resCost_final_ge1_le {T : ℕ} (hT : 1 ≤ T)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (hGood : GoodConcSeq τ qSeq y)
    (hK1 : 1 ≤ K_max T) :
    let m : Fin (K_max T) := ⟨K_max T - 1, by omega⟩
    ∑ i : Fin (dyadicN T),
        (if hasExc τ qSeq y (GridAcct.final i) then (acctRes (GridAcct.final i) : ℝ) else 0) ≤
      ∑ j : Fin (2 ^ m.1), 8 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j := by
  intro m
  have hpow : dyadicN T = 2 * 2 ^ m.1 := by
    have hK_eq : K_max T = (K_max T - 1) + 1 := by omega
    unfold dyadicN
    conv_lhs => rw [hK_eq]
    rw [pow_succ, mul_comm]
  let par (i : Fin (dyadicN T)) : Fin (2 ^ m.1) := ⟨i.1 / 2, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (2 ^ m.1))))
    (g := par) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun j _ => ?_
  have hfib_card : (Finset.univ.filter fun i : Fin (dyadicN T) => par i = j).card ≤ 2 :=
    parent_fib_card_le_two hpow j
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (dyadicN T) => par i = j),
      (if hasExc τ qSeq y (GridAcct.final i) then (acctRes (GridAcct.final i) : ℝ) else 0) ≤
        2 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j := by
    intro i hi
    have hpar : i.1 / 2 = j.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
    split_ifs with hexc
    · have h1 : 1 ≤ parentDownInd τ qSeq y m j := by
        refine parent_witness_ge_one hT τ qSeq y hGood m j hexc hpow ?_ ?_
        · intro t hpl hact
          have hprops := (decAt_placement_props τ qSeq y hpl).2.2
          rw [hact] at hprops
          have hi_eq : i = cellIdx (dyadicN T) (dyadicN_pos T) (qSeq t) := hprops.1
          have hj_eq : cellIdx (2 ^ m.1) (pow_two_pos m.1) (qSeq t) = j := by
            ext
            have hcp := cellIdx_parent (2 ^ m.1) (pow_two_pos m.1) (qSeq t)
            have hi_val : i.1 = (cellIdx (2 * 2 ^ m.1) (by omega) (qSeq t)).1 :=
              (congrArg Fin.val hi_eq).trans (cellIdx_val_congr hpow _ _ (qSeq t))
            rw [← hpar, hi_val, hcp]
          have hdown := hprops.2 m
          rw [hj_eq] at hdown
          exact ⟨hj_eq, hdown⟩
        · have hb := acctReport_cell_bounds_final i
          have hcast : (dyadicN T : ℝ) = ((2 * 2 ^ m.1 : ℕ) : ℝ) := by exact_mod_cast hpow
          rw [hcast] at hb
          have hpb := cell_bounds_to_parent (pow_two_pos m.1) hb.1 hb.2
          have hcast_m : ((2 ^ m.1 : ℕ) : ℝ) = (2 : ℝ) ^ m.1 := by push_cast; rfl
          rw [hcast_m, hpar] at hpb
          exact hpb
      simp only [acctRes]
      have hpowR : (dyadicN T : ℝ) = 2 * (2 : ℝ) ^ m.1 := by rw [hpow]; push_cast; rfl
      rw [hpowR]
      calc 2 * (2 : ℝ) ^ m.1 = 2 * (2 : ℝ) ^ m.1 * 1 := (mul_one _).symm
        _ ≤ 2 * (2 : ℝ) ^ m.1 * parentDownInd τ qSeq y m j :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    · exact mul_nonneg (by positivity) (parentDownInd_nonneg τ qSeq y m j)
  let C : ℝ := 2 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j
  have hfib_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (dyadicN T) => par i = j),
          (if hasExc τ qSeq y (GridAcct.final i) then (acctRes (GridAcct.final i) : ℝ) else 0) ≤
        ((Finset.univ.filter fun i : Fin (dyadicN T) => par i = j).card : ℝ) * C := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin (dyadicN T) => par i = j),
            (if hasExc τ qSeq y (GridAcct.final i) then (acctRes (GridAcct.final i) : ℝ) else 0)
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (dyadicN T) => par i = j), C :=
          Finset.sum_le_sum fun i hi => hterm i hi
      _ = ((Finset.univ.filter fun i : Fin (dyadicN T) => par i = j).card : ℝ) * C := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ C := mul_nonneg (by positivity) (parentDownInd_nonneg τ qSeq y m j)
  have hle2 : ((Finset.univ.filter fun i : Fin (dyadicN T) => par i = j).card : ℝ) * C ≤ 2 * C :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card) hnn
  have hC_le : 2 * C ≤ 8 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j := by
    dsimp only [C]
    have hnn' : 0 ≤ (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j :=
      mul_nonneg (by positivity) (parentDownInd_nonneg τ qSeq y m j)
    linarith
  linarith

private lemma parentDownInd_sum_le_W {T B : ℕ} (hB : 1 ≤ B)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool) (m : Fin (K_max T)) :
    ∑ j : Fin (2 ^ m.1), 8 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j ≤
      (8 / (B : ℝ)) * levelTableCost B τ qSeq y m := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hW_ge :
      (B : ℝ) * (2 ^ m.1 : ℝ) * (∑ j : Fin (2 ^ m.1), parentDownInd τ qSeq y m j) ≤
        levelTableCost B τ qSeq y m := by
    unfold levelTableCost
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 4)))
      (g := @res4 (2 ^ m.1)) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    unfold tableCost
    have hnonneg12 : 0 ≤
        ((Finset.univ.filter (fun h : NeWord (2 ^ m.1) T =>
          τ m r h = .pos ∧ isWeakRight h (finalWord τ qSeq y m r))).card : ℝ) / ((2 ^ m.1 : ℕ) : ℝ) +
        ((Finset.univ.filter (fun h : NeWord (2 ^ m.1) T =>
          τ m r h = .neg ∧ isWeakLeft h (finalWord τ qSeq y m r))).card : ℝ) / ((2 ^ m.1 : ℕ) : ℝ) :=
      add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hsub_sum :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m.1) => res4 j = r), parentDownInd τ qSeq y m j ≤
        ∑ c : Fin (2 ^ m.1),
          ((if ∃ h : NeWord (2 ^ m.1) T, lastSym h = c ∧ τ m r h = .down ∧
              isWeakRight h (finalWord τ qSeq y m r) then (1 : ℝ) else 0) +
           (if ∃ h : NeWord (2 ^ m.1) T, lastSym h = c ∧ τ m r h = .down ∧
              isWeakLeft h (finalWord τ qSeq y m r) then (1 : ℝ) else 0)) := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m.1) => res4 j = r), parentDownInd τ qSeq y m j
          = ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m.1) => res4 j = r),
              ((if ∃ h : NeWord (2 ^ m.1) T, lastSym h = j ∧ τ m r h = .down ∧
                  isWeakRight h (finalWord τ qSeq y m r) then (1 : ℝ) else 0) +
               (if ∃ h : NeWord (2 ^ m.1) T, lastSym h = j ∧ τ m r h = .down ∧
                  isWeakLeft h (finalWord τ qSeq y m r) then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hrj : res4 j = r := (Finset.mem_filter.mp hj).2
            simp [parentDownInd, hrj]
        _ ≤ _ :=
            Finset.sum_le_univ_sum_of_nonneg fun c => by
              refine add_nonneg ?_ ?_ <;> split_ifs <;> norm_num
    have hcast2 : ((2 ^ m.1 : ℕ) : ℝ) = (2 : ℝ) ^ m.1 := by push_cast; rfl
    rw [hcast2] at hnonneg12 ⊢
    have hmul := mul_le_mul_of_nonneg_left hsub_sum (by positivity : (0 : ℝ) ≤ (B : ℝ) * (2 ^ m.1 : ℝ))
    linarith
  have hlhs : ∑ j : Fin (2 ^ m.1), 8 * (2 ^ m.1 : ℝ) * parentDownInd τ qSeq y m j =
      (8 / (B : ℝ)) * ((B : ℝ) * (2 ^ m.1 : ℝ) * (∑ j : Fin (2 ^ m.1), parentDownInd τ qSeq y m j)) := by
    rw [← Finset.mul_sum]
    field_simp [hBpos.ne']
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left hW_ge (by positivity)

/-- **U3 (`deterministic_excursion_charging_bound`)**:
On any realization `(qSeq, y)` satisfying the Eq. (12) concentration event `GoodConcSeq`,
for any integer weight `B ≥ 1`, the exact calibration score obeys
`calScore ≤ 3 N + T / N + 2 ∑_{k < K_max} W_k + 128 log(2T) (2 + (8 / B) ∑_{k < K_max} W_k)`. -/
theorem deterministic_excursion_charging_bound {T B : ℕ} (hT : 1 ≤ T) (hB : 1 ≤ B)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (qSeq : Fin T → UnitI) (y : Fin T → Bool)
    (hGood : GoodConcSeq τ qSeq y) :
    calScore (trajOfSeq τ qSeq y) ≤
      3 * (dyadicN T : ℝ) + (T : ℝ) / (dyadicN T : ℝ) +
      2 * (∑ k : Fin (K_max T), levelTableCost B τ qSeq y k) +
      128 * Real.log (2 * (T : ℝ)) *
        (2 + (8 / (B : ℝ)) * (∑ k : Fin (K_max T), levelTableCost B τ qSeq y k)) := by
  let varCost (a : GridAcct T) : ℝ :=
    if hasExc τ qSeq y a then
      varRate (excSign τ qSeq y a) a * ((excPset hT τ qSeq y hGood a).card : ℝ)
    else 0
  let resCost (a : GridAcct T) : ℝ :=
    if hasExc τ qSeq y a then (acctRes a : ℝ) else 0
  have hper_acct : ∀ a : GridAcct T,
      |(runSeq τ qSeq y T le_rfl).Z a| ≤
        1 + 128 * Real.log (2 * (T : ℝ)) * resCost a + varCost a := by
    intro a
    by_cases h : hasExc τ qSeq y a
    · have hspec := (final_excursion_bound hT τ qSeq y hGood (excSign_gt τ qSeq y h)).choose_spec
      have ht0_eq : excStart hT τ qSeq y hGood a =
          (final_excursion_bound hT τ qSeq y hGood (excSign_gt τ qSeq y h)).choose := by
        simp [excStart, h]
      rw [excSign_abs τ qSeq y h]
      simp only [resCost, varCost, h, ↓reduceIte, excPset, ht0_eq]
      linarith [hspec.2.2.2]
    · have hle1 : |(runSeq τ qSeq y T le_rfl).Z a| ≤ 1 := le_of_not_gt h
      simp only [resCost, varCost, h, ↓reduceIte, mul_zero, add_zero]
      exact hle1
  -- Step 1: Sum of `1` over all accounts ≤ 3 N
  have hconst_sum : (∑ _a : GridAcct T, (1 : ℝ)) ≤ 3 * (dyadicN T : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast le_of_lt (card_gridAcct_lt T)
  -- Step 2: Variable cost bound ≤ T / N + 2 ∑ W_k
  have hvar_final :
      ∑ i : Fin (dyadicN T), varCost (GridAcct.final i) ≤ (T : ℝ) / (dyadicN T : ℝ) := by
    have hsum_le : ∑ i : Fin (dyadicN T), varCost (GridAcct.final i) ≤
        ∑ i : Fin (dyadicN T),
          ((Finset.univ.filter fun t : Fin T => (decAt τ qSeq y t).acct = GridAcct.final i).card : ℝ) /
            (dyadicN T : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [varCost, varRate]
      split_ifs
      · rw [one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Finset.card_le_card (fun t ht => by
          simp only [excPset, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht.2.1)
      · positivity
    have hcard_sum :
        (∑ i : Fin (dyadicN T),
          (Finset.univ.filter fun t : Fin T => (decAt τ qSeq y t).acct = GridAcct.final i).card) ≤ T := by
      have hbi :
          (Finset.univ.biUnion fun i : Fin (dyadicN T) =>
            Finset.univ.filter fun t : Fin T => (decAt τ qSeq y t).acct = GridAcct.final i).card =
          ∑ i : Fin (dyadicN T),
            (Finset.univ.filter fun t : Fin T => (decAt τ qSeq y t).acct = GridAcct.final i).card := by
        rw [Finset.card_biUnion]
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro t _ h1 h2
        rw [h1] at h2
        exact hij (GridAcct.final.inj h2)
      rw [← hbi]
      exact le_trans (Finset.card_le_univ _) (by simp)
    calc ∑ i : Fin (dyadicN T), varCost (GridAcct.final i)
        ≤ ∑ i : Fin (dyadicN T),
            ((Finset.univ.filter fun t : Fin T => (decAt τ qSeq y t).acct = GridAcct.final i).card : ℝ) /
              (dyadicN T : ℝ) := hsum_le
      _ = ((∑ i : Fin (dyadicN T),
            (Finset.univ.filter fun t : Fin T => (decAt τ qSeq y t).acct = GridAcct.final i).card : ℕ) : ℝ) /
              (dyadicN T : ℝ) := by
          rw [← Finset.sum_div]; push_cast; rfl
      _ ≤ (T : ℝ) / (dyadicN T : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_sum) (Nat.cast_nonneg _)
  have hvar_interior : ∀ k : Fin (K_max T),
      ∑ i : Fin (2 ^ k.1), ∑ σ : AcctSign, varCost (GridAcct.interior k i σ) ≤
        2 * levelTableCost B τ qSeq y k := by
    intro k
    have hpos_le := interior_sign_card_le hT τ qSeq y hGood k .pos
    have hneg_le := interior_sign_card_le hT τ qSeq y hGood k .neg
    have hcast2 : ((2 ^ k.1 : ℕ) : ℝ) = (2 : ℝ) ^ k.1 := by push_cast; rfl
    have hsig_split :
        ∑ i : Fin (2 ^ k.1), ∑ σ : AcctSign, varCost (GridAcct.interior k i σ) =
          (2 / (2 : ℝ) ^ k.1) *
            ((∑ i : Fin (2 ^ k.1),
              if hasExc τ qSeq y (GridAcct.interior k i .pos) ∧
                  excSign τ qSeq y (GridAcct.interior k i .pos) = .pos
              then (excPset hT τ qSeq y hGood (GridAcct.interior k i .pos)).card else 0 : ℕ) : ℝ) +
          (2 / (2 : ℝ) ^ k.1) *
            ((∑ i : Fin (2 ^ k.1),
              if hasExc τ qSeq y (GridAcct.interior k i .neg) ∧
                  excSign τ qSeq y (GridAcct.interior k i .neg) = .neg
              then (excPset hT τ qSeq y hGood (GridAcct.interior k i .neg)).card else 0 : ℕ) : ℝ) := by
      have h1 : ∀ i : Fin (2 ^ k.1),
          ∑ σ : AcctSign, varCost (GridAcct.interior k i σ) =
            (2 / (2 : ℝ) ^ k.1) *
              ((if hasExc τ qSeq y (GridAcct.interior k i .pos) ∧
                    excSign τ qSeq y (GridAcct.interior k i .pos) = .pos
                then (excPset hT τ qSeq y hGood (GridAcct.interior k i .pos)).card else 0 : ℕ) : ℝ) +
            (2 / (2 : ℝ) ^ k.1) *
              ((if hasExc τ qSeq y (GridAcct.interior k i .neg) ∧
                    excSign τ qSeq y (GridAcct.interior k i .neg) = .neg
                then (excPset hT τ qSeq y hGood (GridAcct.interior k i .neg)).card else 0 : ℕ) : ℝ) := by
        intro i
        have hsig_univ : (Finset.univ : Finset AcctSign) = {.pos, .neg} := rfl
        rw [hsig_univ, Finset.sum_pair (by decide : AcctSign.pos ≠ AcctSign.neg)]
        dsimp only [varCost, varRate]
        refine congrArg₂ (· + ·) ?_ ?_
        · by_cases h1 : hasExc τ qSeq y (GridAcct.interior k i .pos) <;>
          by_cases h2 : excSign τ qSeq y (GridAcct.interior k i .pos) = .pos <;>
          simp [h1, h2]
        · by_cases h1 : hasExc τ qSeq y (GridAcct.interior k i .neg) <;>
          by_cases h2 : excSign τ qSeq y (GridAcct.interior k i .neg) = .neg <;>
          simp [h1, h2]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    rw [hsig_split]
    have hW_ge :
        ((∑ r : Fin 4,
            (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
              τ k r h = .pos ∧ isWeakRight h (finalWord τ qSeq y k r)).card : ℕ) : ℝ) / (2 : ℝ) ^ k.1 +
        ((∑ r : Fin 4,
            (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
              τ k r h = .neg ∧ isWeakLeft h (finalWord τ qSeq y k r)).card : ℕ) : ℝ) / (2 : ℝ) ^ k.1 ≤
          levelTableCost B τ qSeq y k := by
      unfold levelTableCost tableCost
      push_cast
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      have h3 : (0 : ℝ) ≤ (B : ℝ) * (2 ^ k.1 : ℝ) *
          ∑ c : Fin (2 ^ k.1),
            ((if ∃ h : NeWord (2 ^ k.1) T, lastSym h = c ∧ τ k r h = .down ∧
                isWeakRight h (finalWord τ qSeq y k r) then (1 : ℝ) else 0) +
             (if ∃ h : NeWord (2 ^ k.1) T, lastSym h = c ∧ τ k r h = .down ∧
                isWeakLeft h (finalWord τ qSeq y k r) then (1 : ℝ) else 0)) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => add_nonneg ?_ ?_) <;>
          split_ifs <;> norm_num
      linarith
    have hposR : ((∑ i : Fin (2 ^ k.1),
          if hasExc τ qSeq y (GridAcct.interior k i .pos) ∧
              excSign τ qSeq y (GridAcct.interior k i .pos) = .pos
          then (excPset hT τ qSeq y hGood (GridAcct.interior k i .pos)).card else 0 : ℕ) : ℝ) ≤
        ((∑ r : Fin 4,
            (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
              τ k r h = .pos ∧ isWeakRight h (finalWord τ qSeq y k r)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hpos_le
    have hnegR : ((∑ i : Fin (2 ^ k.1),
          if hasExc τ qSeq y (GridAcct.interior k i .neg) ∧
              excSign τ qSeq y (GridAcct.interior k i .neg) = .neg
          then (excPset hT τ qSeq y hGood (GridAcct.interior k i .neg)).card else 0 : ℕ) : ℝ) ≤
        ((∑ r : Fin 4,
            (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
              τ k r h = .neg ∧ isWeakLeft h (finalWord τ qSeq y k r)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hneg_le
    have h1 : (2 / (2 : ℝ) ^ k.1) * ((∑ i : Fin (2 ^ k.1),
          if hasExc τ qSeq y (GridAcct.interior k i .pos) ∧
              excSign τ qSeq y (GridAcct.interior k i .pos) = .pos
          then (excPset hT τ qSeq y hGood (GridAcct.interior k i .pos)).card else 0 : ℕ) : ℝ) ≤
        2 * (((∑ r : Fin 4,
            (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
              τ k r h = .pos ∧ isWeakRight h (finalWord τ qSeq y k r)).card : ℕ) : ℝ) / (2 : ℝ) ^ k.1) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; gcongr
    have h2 : (2 / (2 : ℝ) ^ k.1) * ((∑ i : Fin (2 ^ k.1),
          if hasExc τ qSeq y (GridAcct.interior k i .neg) ∧
              excSign τ qSeq y (GridAcct.interior k i .neg) = .neg
          then (excPset hT τ qSeq y hGood (GridAcct.interior k i .neg)).card else 0 : ℕ) : ℝ) ≤
        2 * (((∑ r : Fin 4,
            (Finset.univ.filter fun h : NeWord (2 ^ k.1) T =>
              τ k r h = .neg ∧ isWeakLeft h (finalWord τ qSeq y k r)).card : ℕ) : ℝ) / (2 : ℝ) ^ k.1) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; gcongr
    linarith
  have hvar_total :
      ∑ a : GridAcct T, varCost a ≤
        (T : ℝ) / (dyadicN T : ℝ) + 2 * ∑ k : Fin (K_max T), levelTableCost B τ qSeq y k := by
    rw [Fintype.sum_equiv (gridAcctEquiv T) varCost (fun x => varCost ((gridAcctEquiv T).symm x))
      (fun a => by simp)]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hint : ∑ k : Fin (K_max T), ∑ p : Fin (2 ^ k.1) × AcctSign,
        varCost ((gridAcctEquiv T).symm (Sum.inl ⟨k, p⟩)) ≤
        2 * ∑ k : Fin (K_max T), levelTableCost B τ qSeq y k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Fintype.sum_prod_type]
      exact hvar_interior k
    have hfin : ∑ i : Fin (dyadicN T), varCost ((gridAcctEquiv T).symm (Sum.inr i)) ≤
        (T : ℝ) / (dyadicN T : ℝ) := hvar_final
    linarith
  -- Step 3: Noise resolution sum `∑ resCost a ≤ 2 + (8 / B) * ∑ W_k`
  have hres_total :
      ∑ a : GridAcct T, resCost a ≤
        2 + (8 / (B : ℝ)) * ∑ k : Fin (K_max T), levelTableCost B τ qSeq y k := by
    rw [Fintype.sum_equiv (gridAcctEquiv T) resCost (fun x => resCost ((gridAcctEquiv T).symm x))
      (fun a => by simp)]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    by_cases hK0 : K_max T = 0
    · have hN1 : dyadicN T = 1 := by simp [dyadicN, hK0]
      have h1 : (∑ k : Fin (K_max T), ∑ p : Fin (2 ^ k.1) × AcctSign,
          resCost ((gridAcctEquiv T).symm (Sum.inl ⟨k, p⟩))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_; have := k.2; omega
      have h2 : ∑ i : Fin (dyadicN T), resCost ((gridAcctEquiv T).symm (Sum.inr i)) ≤ 2 := by
        calc ∑ i : Fin (dyadicN T), resCost (GridAcct.final i)
            ≤ ∑ _i : Fin (dyadicN T), (dyadicN T : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              dsimp only [resCost, acctRes]
              split_ifs
              · exact le_rfl
              · exact Nat.cast_nonneg _
          _ = (dyadicN T : ℝ) * (dyadicN T : ℝ) := by simp
          _ ≤ 2 := by rw [hN1]; norm_num
      have h3 : (∑ k : Fin (K_max T), levelTableCost B τ qSeq y k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_; have := k.2; omega
      rw [h1, h3, mul_zero, zero_add, add_zero]
      exact h2
    · have hK1 : 1 ≤ K_max T := Nat.pos_of_ne_zero hK0
      let kZero : Fin (K_max T) := ⟨0, hK1⟩
      let mLast : Fin (K_max T) := ⟨K_max T - 1, by omega⟩
      have hsplit_int :
          (∑ k : Fin (K_max T), ∑ p : Fin (2 ^ k.1) × AcctSign,
              resCost ((gridAcctEquiv T).symm (Sum.inl ⟨k, p⟩))) =
            (∑ p : Fin (2 ^ kZero.1) × AcctSign, resCost (GridAcct.interior kZero p.1 p.2)) +
            (∑ k ∈ Finset.univ.erase kZero, ∑ i : Fin (2 ^ k.1), ∑ σ : AcctSign,
              resCost (GridAcct.interior k i σ)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kZero)]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _)
      have hk0_le :
          ∑ p : Fin (2 ^ kZero.1) × AcctSign, resCost (GridAcct.interior kZero p.1 p.2) ≤ 2 := by
        calc ∑ p : Fin (2 ^ kZero.1) × AcctSign, resCost (GridAcct.interior kZero p.1 p.2)
            ≤ ∑ _p : Fin (2 ^ kZero.1) × AcctSign, (1 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              dsimp only [resCost, acctRes, kZero]
              split_ifs <;> norm_num
          _ = 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, card_acctSign]
              simp [kZero]
      have hge1_le :
          ∑ k ∈ Finset.univ.erase kZero, ∑ i : Fin (2 ^ k.1), ∑ σ : AcctSign,
              resCost (GridAcct.interior k i σ) ≤
            ∑ m ∈ Finset.univ.erase mLast, (8 / (B : ℝ)) * levelTableCost B τ qSeq y m := by
        have hstep1 :
            ∑ k ∈ Finset.univ.erase kZero, ∑ i : Fin (2 ^ k.1), ∑ σ : AcctSign,
                resCost (GridAcct.interior k i σ) ≤
              ∑ k ∈ Finset.univ.erase kZero,
                (8 / (B : ℝ)) * levelTableCost B τ qSeq y ⟨k.1 - 1, by omega⟩ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_ne : k ≠ kZero := (Finset.mem_erase.mp hk).1
          have hk1 : 1 ≤ k.1 := by
            by_contra h0; apply hk_ne; ext; dsimp only [kZero]; omega
          exact le_trans (resCost_interior_ge1_le hT τ qSeq y hGood k hk1)
            (parentDownInd_sum_le_W hB τ qSeq y ⟨k.1 - 1, by omega⟩)
        refine le_trans hstep1 (le_of_eq ?_)
        refine Finset.sum_bij (fun k _ => (⟨k.1 - 1, by omega⟩ : Fin (K_max T))) ?_ ?_ ?_ ?_
        · intro k hk
          have hk_ne : k ≠ kZero := (Finset.mem_erase.mp hk).1
          have hk1 : 1 ≤ k.1 := by by_contra h0; apply hk_ne; ext; dsimp only [kZero]; omega
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq; have : k.1 - 1 = K_max T - 1 := congrArg Fin.val heq; omega
        · intro k1 hk1 k2 hk2 heq
          have h1 : 1 ≤ k1.1 := by
            by_contra h0; apply (Finset.mem_erase.mp hk1).1; ext; dsimp only [kZero]; omega
          have h2 : 1 ≤ k2.1 := by
            by_contra h0; apply (Finset.mem_erase.mp hk2).1; ext; dsimp only [kZero]; omega
          have hv : k1.1 - 1 = k2.1 - 1 := congrArg Fin.val heq
          ext; omega
        · intro m hm
          have hm_ne : m ≠ mLast := (Finset.mem_erase.mp hm).1
          have hmlt : m.1 + 1 < K_max T := by
            by_contra hge; apply hm_ne; ext; dsimp only [mLast]; omega
          refine ⟨⟨m.1 + 1, hmlt⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by ext; simp⟩
          intro heq; have : m.1 + 1 = 0 := congrArg Fin.val heq; omega
        · intro _ _; rfl
      have hfin_le :
          ∑ i : Fin (dyadicN T), resCost ((gridAcctEquiv T).symm (Sum.inr i)) ≤
            (8 / (B : ℝ)) * levelTableCost B τ qSeq y mLast :=
        le_trans (resCost_final_ge1_le hT τ qSeq y hGood hK1) (parentDownInd_sum_le_W hB τ qSeq y mLast)
      have hsum_all :
          (8 / (B : ℝ)) * levelTableCost B τ qSeq y mLast +
            ∑ m ∈ Finset.univ.erase mLast, (8 / (B : ℝ)) * levelTableCost B τ qSeq y m =
          (8 / (B : ℝ)) * ∑ m : Fin (K_max T), levelTableCost B τ qSeq y m := by
        rw [Finset.add_sum_erase Finset.univ (fun m => (8 / (B : ℝ)) * levelTableCost B τ qSeq y m)
          (Finset.mem_univ mLast), ← Finset.mul_sum]
      rw [hsplit_int]
      linarith
  -- Final assembly of `U3`
  have hlog_nn : 0 ≤ Real.log (2 * (T : ℝ)) := by
    apply Real.log_nonneg
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  calc calScore (trajOfSeq τ qSeq y)
      ≤ ∑ a : GridAcct T, |(runSeq τ qSeq y T le_rfl).Z a| := calScore_le_sum_abs_Z τ qSeq y
    _ ≤ ∑ a : GridAcct T, (1 + 128 * Real.log (2 * (T : ℝ)) * resCost a + varCost a) :=
        Finset.sum_le_sum fun a _ => hper_acct a
    _ = (∑ _a : GridAcct T, (1 : ℝ)) +
        128 * Real.log (2 * (T : ℝ)) * (∑ a : GridAcct T, resCost a) +
        (∑ a : GridAcct T, varCost a) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 3 * (dyadicN T : ℝ) +
        128 * Real.log (2 * (T : ℝ)) *
          (2 + (8 / (B : ℝ)) * ∑ k : Fin (K_max T), levelTableCost B τ qSeq y k) +
        ((T : ℝ) / (dyadicN T : ℝ) + 2 * ∑ k : Fin (K_max T), levelTableCost B τ qSeq y k) := by
        have h128 : 0 ≤ 128 * Real.log (2 * (T : ℝ)) := by positivity
        linarith [hconst_sum, hvar_total, mul_le_mul_of_nonneg_left hres_total h128]
    _ = 3 * (dyadicN T : ℝ) + (T : ℝ) / (dyadicN T : ℝ) +
        2 * (∑ k : Fin (K_max T), levelTableCost B τ qSeq y k) +
        128 * Real.log (2 * (T : ℝ)) *
          (2 + (8 / (B : ℝ)) * (∑ k : Fin (K_max T), levelTableCost B τ qSeq y k)) := by ring

/-! ## Section 4: Linking Response Rule to `PureGridForecaster` and `U4` (`adaptive_upper_bound_from_tables`) -/

/-- Replay the response rule using conditional means from an adversary law `q`. -/
noncomputable def runResp {T : ℕ}
    (q : PureGridAdaptive (dyadicGrid T) T → ℝ) (hq_nn : ∀ g, 0 ≤ q g)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction) :
    ∀ k (_ : k ≤ T), (Fin k → Bool) → (Fin k → dyadicGrid T × Bool) × RespState T
  | 0, _, _ => (fun i => Fin.elim0 i, initRespState T)
  | k + 1, hk, y =>
      let prev := runResp q hq_nn τ k (Nat.le_of_succ_le hk) (fun i => y (Fin.castSucc i))
      let qk := condProb q hq_nn hk prev.1
      let dec := decideStep τ prev.2 qk
      let b := y (Fin.last k)
      (Fin.snoc (α := fun _ => dyadicGrid T × Bool) prev.1 (acctReportGrid dec.acct, b),
        applyStep dec prev.2 b)

/-- Predictable account-selection rule induced by `(q, τ)`. -/
noncomputable def respAct {T : ℕ}
    (q : PureGridAdaptive (dyadicGrid T) T → ℝ) (hq_nn : ∀ g, 0 ≤ q g)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (t : Fin T) (h : Fin t.1 → Bool) : GridAcct T :=
  let prev := runResp q hq_nn τ t.1 (Nat.le_of_lt t.2) h
  (decideStep τ prev.2 (condProb q hq_nn t.2 prev.1)).acct

lemma runResp_fst_eq_histOfAct {T : ℕ}
    (q : PureGridAdaptive (dyadicGrid T) T → ℝ) (hq_nn : ∀ g, 0 ≤ q g)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction) :
    ∀ (k : ℕ) (hk : k ≤ T) (h : Fin k → Bool),
      (runResp q hq_nn τ k hk h).1 = histOfAct (respAct q hq_nn τ) k hk h
  | 0, _, _ => by funext i; exact Fin.elim0 i
  | k + 1, hk, h => by
      have ih := runResp_fst_eq_histOfAct q hq_nn τ k (Nat.le_of_succ_le hk) (fun i => h (Fin.castSucc i))
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [runResp, Fin.snoc_last, histOfAct, respAct, Fin.val_last]
        rfl
      · intro j
        simp only [runResp, Fin.snoc_castSucc, ih, histOfAct, Fin.val_castSucc]
        rfl

lemma runResp_snd_eq_runSeq {T : ℕ}
    (q : PureGridAdaptive (dyadicGrid T) T → ℝ) (hq_nn : ∀ g, 0 ≤ q g)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (y : Fin T → Bool) :
    let qSeq : Fin T → UnitI := fun t =>
      condProb q hq_nn t.2 (histOfAct (respAct q hq_nn τ) t.1 (Nat.le_of_lt t.2)
        (fun i => y ⟨i.1, lt_trans i.2 t.2⟩))
    ∀ (k : ℕ) (hk : k ≤ T),
      (runResp q hq_nn τ k hk (fun i => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).2 =
        runSeq τ qSeq y k hk := by
  intro qSeq k hk
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [runResp, runSeq]
      have hprev := ih (Nat.le_of_succ_le hk)
      have hfst := runResp_fst_eq_histOfAct q hq_nn τ k (Nat.le_of_succ_le hk)
        (fun i => y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)
      have hfun : (fun i : Fin k => y ⟨(i.castSucc).1, lt_of_lt_of_le (i.castSucc).2 hk⟩) =
          (fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) := rfl
      rw [hfun]
      simp only [hprev, hfst, qSeq, Fin.val_last]

lemma playGrid_respAct_eq_trajOfSeq {T : ℕ}
    (q : PureGridAdaptive (dyadicGrid T) T → ℝ) (hq_nn : ∀ g, 0 ≤ q g)
    (τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction)
    (g : PureGridAdaptive (dyadicGrid T) T) :
    let y := bitsOfPlay (respAct q hq_nn τ) g
    let qSeq : Fin T → UnitI := fun t =>
      condProb q hq_nn t.2 (histOfAct (respAct q hq_nn τ) t.1 (Nat.le_of_lt t.2)
        (fun i => y ⟨i.1, lt_trans i.2 t.2⟩))
    playGrid (forecasterOfAct (respAct q hq_nn τ)) g = trajOfSeq τ qSeq y := by
  intro y qSeq
  funext t
  have hplay := playGridPrefix_forecasterOfAct (respAct q hq_nn τ) g T le_rfl
  have hbits : (fun i : Fin T => (playGridPrefix (forecasterOfAct (respAct q hq_nn τ)) g T le_rfl i).2) = y := rfl
  rw [hbits] at hplay
  unfold playGrid trajOfSeq
  dsimp only
  rw [congrFun hplay t]
  simp only [histOfAct, acctReportGrid, decAt, respAct]
  have hsnd := runResp_snd_eq_runSeq q hq_nn τ y t.1 (Nat.le_of_lt t.2)
  have hfst := runResp_fst_eq_histOfAct q hq_nn τ t.1 (Nat.le_of_lt t.2)
    (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)
  rw [hsnd, hfst]

/-! ### Numerical constant inequalities for `U4` -/

private lemma log_two_T_le_two_D {T : ℕ} (hT : 1 ≤ T) :
    Real.log (2 * (T : ℝ)) ≤ 2 * (D T : ℝ) := by
  have hTlt : T < 2 ^ (D T) := by
    unfold D
    simpa [Nat.add_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
  have hDge1 : 1 ≤ D T := by unfold D; omega
  have h2T : 2 * T ≤ 2 ^ (2 * D T) := by
    have h1 : 2 * T ≤ 2 * 2 ^ (D T) := Nat.mul_le_mul_left 2 (le_of_lt hTlt)
    have h2 : 2 * 2 ^ (D T) = 2 ^ (D T + 1) := by rw [pow_succ, mul_comm]
    have h3 : 2 ^ (D T + 1) ≤ 2 ^ (2 * D T) := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans h1 (h2 ▸ h3)
  have h2TR : 2 * (T : ℝ) ≤ (2 : ℝ) ^ (2 * D T) := by exact_mod_cast h2T
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log (2 * (T : ℝ))
      ≤ Real.log ((2 : ℝ) ^ (2 * D T)) := Real.log_le_log (by positivity) h2TR
    _ = ((2 * D T : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * D T)
    _ ≤ ((2 * D T : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = 2 * (D T : ℝ) := by push_cast; ring

/-- **U4 (`adaptive_upper_bound_from_tables`)**:
Given deterministic prefix tables achieving worst-case cost `≤ 6 H_D` at every resolution `n ≥ 1`
(matching Lemma 8 of Section 4 with `C_* ≤ 101`), there exists a randomized forecaster `F*`
supported on `dyadicGrid T` achieving both high-probability (`1 - T^(-2)`) and expected calibration
error at most `2^24 * T^E * (D T)^(3 - 2E)` against every randomized adaptive adversary `G`,
hence `V_a T ≤ 2^24 * T^E * (D T)^(3 - 2E)`. -/
theorem adaptive_upper_bound_from_tables {T : ℕ} (hT : 1 ≤ T) {E : ℝ}
    (hE_lo : (13 : ℝ) / 25 < E) (hE_hi : E ≤ 2 / 3)
    (hTable : ∀ n : ℕ, 1 ≤ n →
      ∃ τ : NeWord n T → TableAction, ∀ s : Word n T,
        tableCost (D T) τ s ≤
          6 * (101 * ((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - E) * (T : ℝ) ^ E)) :
    ∃ F : RandForecaster T,
      (∀ G : RandAdaptive T,
        (F.μ.prod G.μ)
          {p | (2 : ℝ) ^ 24 * (T : ℝ) ^ E * (D T : ℝ) ^ (3 - 2 * E) <
            calScore (play (F.f p.1) (G.g p.2))} ≤ ENNReal.ofReal ((T : ℝ) ^ (-2 : ℤ))) ∧
      (∀ G : RandAdaptive T,
        expScoreAda F G ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ E * (D T : ℝ) ^ (3 - 2 * E)) ∧
      V_a T ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ E * (D T : ℝ) ^ (3 - 2 * E) := by
  let H_D : ℝ := 101 * ((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - E) * (T : ℝ) ^ E
  let X : ℝ := (T : ℝ) ^ E * (D T : ℝ) ^ (3 - 2 * E)
  let Θ : ℝ := 9938917 * X
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D T : ℝ) := by
    have : 1 ≤ D T := by unfold D; omega
    exact_mod_cast this
  have hDpos : (0 : ℝ) < (D T : ℝ) := by linarith
  have hE_half : (1 : ℝ) / 2 ≤ E := by linarith
  have h1mE_nn : (0 : ℝ) ≤ 1 - E := by linarith
  have h1mE_le1 : (1 - E) ≤ 1 := by linarith
  have h3m2E_ge1 : (1 : ℝ) ≤ 3 - 2 * E := by linarith
  have hTE_ge1 : 1 ≤ (T : ℝ) ^ E := Real.one_le_rpow hT1 (by linarith)
  have hDE_ge1 : 1 ≤ (D T : ℝ) ^ (3 - 2 * E) := Real.one_le_rpow hD1 (by linarith)
  have hX_ge1 : 1 ≤ X := by dsimp only [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hΘ_nn : 0 ≤ Θ := by positivity
  -- Bound elementary terms by `X = T^E * D^(3 - 2E)`
  have hsqrt_le_X : Real.sqrt (T : ℝ) ≤ X := by
    have hsqrt_eq : Real.sqrt (T : ℝ) = (T : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (T : ℝ)
    have h1 : (T : ℝ) ^ ((1 : ℝ) / 2) ≤ (T : ℝ) ^ E :=
      Real.rpow_le_rpow_of_exponent_le hT1 hE_half
    have h2 : (T : ℝ) ^ E ≤ X := by dsimp only [X]; nlinarith
    linarith
  have hD_le_X : (D T : ℝ) ≤ X := by
    have h1 : (D T : ℝ) ≤ (D T : ℝ) ^ (3 - 2 * E) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hD1 h3m2E_ge1
    dsimp only [X]
    nlinarith
  have hHD_le : H_D ≤ 202 * (D T : ℝ) ^ (2 - 2 * E) * (T : ℝ) ^ E := by
    have hbase : (D T : ℝ) * (2 * (D T : ℝ) - 1) ≤ 2 * (D T : ℝ) ^ (2 : ℕ) := by nlinarith
    have hpow1 : ((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - E) ≤
        (2 * (D T : ℝ) ^ (2 : ℕ)) ^ (1 - E) :=
      Real.rpow_le_rpow (by nlinarith) hbase h1mE_nn
    have hpow2 : (2 * (D T : ℝ) ^ (2 : ℕ)) ^ (1 - E) =
        (2 : ℝ) ^ (1 - E) * (D T : ℝ) ^ (2 - 2 * E) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hDpos.le]
      congr 2; ring
    have h2pow : (2 : ℝ) ^ (1 - E) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1mE_le1
    have h3 : ((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - E) ≤ 2 * (D T : ℝ) ^ (2 - 2 * E) := by
      have hDpow_nn : 0 ≤ (D T : ℝ) ^ (2 - 2 * E) := Real.rpow_nonneg hDpos.le _
      calc ((D T : ℝ) * (2 * (D T : ℝ) - 1)) ^ (1 - E)
          ≤ (2 : ℝ) ^ (1 - E) * (D T : ℝ) ^ (2 - 2 * E) := by rwa [← hpow2]
        _ ≤ 2 * (D T : ℝ) ^ (2 - 2 * E) := mul_le_mul_of_nonneg_right h2pow hDpow_nn
    dsimp only [H_D]
    have hTE_nn : 0 ≤ (T : ℝ) ^ E := Real.rpow_nonneg hTpos.le _
    nlinarith
  have hD_HD_le : (D T : ℝ) * H_D ≤ 202 * X := by
    have hmul : (D T : ℝ) * (D T : ℝ) ^ (2 - 2 * E) = (D T : ℝ) ^ (3 - 2 * E) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (D T : ℝ)]
      rw [← Real.rpow_add hDpos]
      congr 1; ring
    calc (D T : ℝ) * H_D
        ≤ (D T : ℝ) * (202 * (D T : ℝ) ^ (2 - 2 * E) * (T : ℝ) ^ E) :=
          mul_le_mul_of_nonneg_left hHD_le hDpos.le
      _ = 202 * ((T : ℝ) ^ E * ((D T : ℝ) * (D T : ℝ) ^ (2 - 2 * E))) := by ring
      _ = 202 * X := by rw [hmul]
  -- Pick one deterministic table per interior level from `hTable`
  let τ : ∀ k : Fin (K_max T), Fin 4 → NeWord (2 ^ k.1) T → TableAction :=
    fun k _ => (hTable (2 ^ k.1) (pow_two_pos k.1)).choose
  have hτ_bound : ∀ (k : Fin (K_max T)) (r : Fin 4) (s : Word (2 ^ k.1) T),
      tableCost (D T) (τ k r) s ≤ 6 * H_D :=
    fun k _ s => (hTable (2 ^ k.1) (pow_two_pos k.1)).choose_spec s
  -- Verify minimax hypothesis at threshold `Θ = 9938917 * X`
  have hminimax : ∀ q : PureGridAdaptive (dyadicGrid T) T → ℝ,
      (∀ g, 0 ≤ q g) ∧ (∑ g, q g = 1) →
      ∃ f : PureGridForecaster (dyadicGrid T) T,
        ∑ g : PureGridAdaptive (dyadicGrid T) T,
          (if Θ < calScore (playGrid f g) then (1 : ℝ) else 0) * q g ≤ (T : ℝ) ^ (-2 : ℤ) := by
    intro q ⟨hq_nn, hq_sum⟩
    refine ⟨forecasterOfAct (respAct q hq_nn τ), ?_⟩
    have hconc := supermartingale_concentration hT q hq_nn hq_sum (respAct q hq_nn τ)
    refine le_trans (Finset.sum_le_sum fun g _ => ?_) hconc
    refine mul_le_mul_of_nonneg_right ?_ (hq_nn g)
    by_cases hG : GoodConcEvent
        (fun t h => condProbVal q t.2 (histOfAct (respAct q hq_nn τ) t.1 (Nat.le_of_lt t.2) h))
        (respAct q hq_nn τ) (bitsOfPlay (respAct q hq_nn τ) g)
    · -- On the good concentration event, `calScore ≤ Θ`
      let y := bitsOfPlay (respAct q hq_nn τ) g
      let qSeq : Fin T → UnitI := fun t =>
        condProb q hq_nn t.2 (histOfAct (respAct q hq_nn τ) t.1 (Nat.le_of_lt t.2)
          (fun i => y ⟨i.1, lt_trans i.2 t.2⟩))
      have hGoodSeq : GoodConcSeq τ qSeq y := by
        intro a t1 t2 ht12
        have hstep := hG a t1 t2 ht12
        have hact_eq : ∀ t : Fin T,
            (decAt τ qSeq y t).acct =
              respAct q hq_nn τ t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) := by
          intro t
          simp only [decAt, respAct]
          have hsnd := runResp_snd_eq_runSeq q hq_nn τ y t.1 (Nat.le_of_lt t.2)
          have hfst := runResp_fst_eq_histOfAct q hq_nn τ t.1 (Nat.le_of_lt t.2)
            (fun i => y ⟨i.1, lt_trans i.2 t.2⟩)
          rw [hsnd, hfst]
        have hset_eq :
            (Finset.univ.filter fun t : Fin T => t1 ≤ t ∧ t ≤ t2 ∧ (decAt τ qSeq y t).acct = a) =
            (Finset.univ.filter fun t : Fin T =>
              t1 ≤ t ∧ t ≤ t2 ∧ respAct q hq_nn τ t (fun i => y ⟨i.1, lt_trans i.2 t.2⟩) = a) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hact_eq]
        change |∑ t ∈ Finset.univ.filter (fun t : Fin T => t1 ≤ t ∧ t ≤ t2 ∧ (decAt τ qSeq y t).acct = a),
            ((if y t then (1 : ℝ) else 0) - (qSeq t : ℝ))| ≤
          ((Finset.univ.filter (fun t : Fin T => t1 ≤ t ∧ t ≤ t2 ∧ (decAt τ qSeq y t).acct = a)).card : ℝ) /
            (8 * (acctRes a : ℝ)) + 128 * (acctRes a : ℝ) * Real.log (2 * (T : ℝ))
        rw [hset_eq]
        exact hstep
      have hU3 := deterministic_excursion_charging_bound hT (by unfold D; omega : 1 ≤ D T) τ qSeq y hGoodSeq
      rw [← playGrid_respAct_eq_trajOfSeq q hq_nn τ g] at hU3
      let S := ∑ k : Fin (K_max T), levelTableCost (D T) τ qSeq y k
      have hS_nn : 0 ≤ S :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ => tableCost_nonneg _ _ _
      have hS_le : S ≤ 4848 * X := by
        have hW_le : ∀ k : Fin (K_max T), levelTableCost (D T) τ qSeq y k ≤ 24 * H_D := by
          intro k
          calc levelTableCost (D T) τ qSeq y k
              = ∑ r : Fin 4, tableCost (D T) (τ k r) (finalWord τ qSeq y k r) := rfl
            _ ≤ ∑ _r : Fin 4, (6 * H_D) := Finset.sum_le_sum fun r _ => hτ_bound k r _
            _ = 24 * H_D := by simp; ring
        have hHD_nn : 0 ≤ H_D := by
          dsimp only [H_D]
          exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by nlinarith) _))
            (Real.rpow_nonneg hTpos.le _)
        calc S ≤ ∑ _k : Fin (K_max T), (24 * H_D) := Finset.sum_le_sum fun k _ => hW_le k
          _ = (K_max T : ℝ) * (24 * H_D) := by simp
          _ ≤ (D T : ℝ) * (24 * H_D) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr K_max_le_D) (by linarith)
          _ = 24 * ((D T : ℝ) * H_D) := by ring
          _ ≤ 24 * (202 * X) := by linarith
          _ = 4848 * X := by ring
      have hL_le : Real.log (2 * (T : ℝ)) ≤ 2 * (D T : ℝ) := log_two_T_le_two_D hT
      have hL_nn : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by linarith)
      have hN_le : (dyadicN T : ℝ) ≤ X := le_trans (dyadicN_real_le_sqrt hT) hsqrt_le_X
      have hTN_le : (T : ℝ) / (dyadicN T : ℝ) ≤ 2 * X :=
        le_trans T_div_dyadicN_le_two_sqrt (by linarith)
      have hnoise_le : 128 * Real.log (2 * (T : ℝ)) * (2 + (8 / (D T : ℝ)) * S) ≤
          512 * X + 2048 * S := by
        have h1 : 128 * Real.log (2 * (T : ℝ)) * (2 + (8 / (D T : ℝ)) * S) ≤
            128 * (2 * (D T : ℝ)) * (2 + (8 / (D T : ℝ)) * S) := by
          gcongr
        have h2 : 128 * (2 * (D T : ℝ)) * (2 + (8 / (D T : ℝ)) * S) =
            512 * (D T : ℝ) + 2048 * S := by
          field_simp [hDpos.ne']; ring
        linarith
      have hscore_le : calScore (playGrid (forecasterOfAct (respAct q hq_nn τ)) g) ≤ Θ := by
        dsimp only [Θ]
        linarith
      have hnot_lt : ¬ (Θ < calScore (playGrid (forecasterOfAct (respAct q hq_nn τ)) g)) :=
        not_lt.mpr hscore_le
      simp [hnot_lt, hG]
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
  -- Apply `U1` (`finite_grid_minimax_reduction`) at threshold `Θ = 9938917 * X`
  obtain ⟨F, hF_tail, hF_exp, hVa⟩ :=
    finite_grid_minimax_reduction (dyadicGrid_nonempty T) hT hΘ_nn hminimax
  have hTinv_le1 : (T : ℝ) ^ (-1 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_one]
    exact inv_le_one_of_one_le₀ hT1
  have hX_assoc : (2 : ℝ) ^ 24 * X = (2 : ℝ) ^ 24 * (T : ℝ) ^ E * (D T : ℝ) ^ (3 - 2 * E) := by
    dsimp only [X]; ring
  have hΘ_plus_le : Θ + (T : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ E * (D T : ℝ) ^ (3 - 2 * E) := by
    rw [← hX_assoc]
    have hconst : (9938918 : ℝ) < (2 : ℝ) ^ 24 := upper_const_lt_two_pow_24
    dsimp only [Θ]
    nlinarith
  have hΘ_le_big : Θ ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ E * (D T : ℝ) ^ (3 - 2 * E) := by
    have : (0 : ℝ) ≤ (T : ℝ) ^ (-1 : ℤ) := by positivity
    linarith
  refine ⟨F, ?_, ?_, ?_⟩
  · intro G
    refine le_trans ?_ (hF_tail G)
    exact MeasureTheory.measure_mono fun p hp => lt_of_le_of_lt hΘ_le_big hp
  · intro G
    exact le_trans (hF_exp G) hΘ_plus_le
  · exact le_trans hVa hΘ_plus_le

end CalibLean

