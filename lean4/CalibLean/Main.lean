import CalibLean.Defs
import CalibLean.DefsBridge
import CalibLean.WordBase
import CalibLean.MinimaxFlow
import CalibLean.Counts
import CalibLean.FlowCore
import CalibLean.FlowTable
import CalibLean.Lower
import CalibLean.UpperCore
import CalibLean.UpperBound
import CalibLean.Split

/-!
# Main results for Adaptive vs. Oblivious Sequential Calibration

The core equivalence proof yields the following results
for simultaneous binary play:
1. `main_sandwich` (and `main_sandwich_with_witnesses`):
   `2^(-47) T^E D^(-7) ≤ V_o(T) ≤ V_a(T) ≤ 2^24 T^E D^(3 - 2E)` for all `T ≥ 1`.
2. `equal_exponents`:
   `lim_{T → ∞} log V_o(T) / log T = lim_{T → ∞} log V_a(T) / log T = E`.
3. `ratio_polylog`:
   `1 ≤ V_a(T) / V_o(T) ≤ 2^71 D(T)^9` for all `T ≥ 1`.
-/

open scoped Classical BigOperators

namespace CalibLean

/-! ## 1. Reflected Substitution Helper & `UVal` Limit Witness -/

private def reflectNeWord {n m : ℕ} (h : NeWord n m) : NeWord n m :=
  ⟨h.1.map Fin.rev, by simpa using h.2.1, by simpa using h.2.2⟩

private def reflectNeWordEquiv (n m : ℕ) : NeWord n m ≃ NeWord n m where
  toFun := reflectNeWord
  invFun := reflectNeWord
  left_inv h := by ext; simp [reflectNeWord, List.map_map]
  right_inv h := by ext; simp [reflectNeWord, List.map_map]

private def reflectWordEquiv (n m : ℕ) : Word n m ≃ Word n m where
  toFun := reflectWord
  invFun := reflectWord
  left_inv w := by ext; simp [reflectWord, List.map_map]
  right_inv w := by ext; simp [reflectWord, List.map_map]

private lemma lastSym_reflectNeWord {n m : ℕ} (h : NeWord n m) :
    lastSym (reflectNeWord h) = Fin.rev (lastSym h) := by
  unfold lastSym reflectNeWord
  exact List.getLast_map (f := Fin.rev) _

private lemma hasStrictRight_reflect_iff {n m : ℕ} (h : NeWord n m) (w : Word n m) :
    hasStrictRight (reflectNeWord h) (reflectWord w) ↔ hasStrictLeft h w := by
  constructor
  · rintro ⟨s, hw, hs⟩
    refine ⟨s.map Fin.rev, ?_, ?_⟩
    · have h1 : (w.1.map Fin.rev).map Fin.rev = (h.1.map Fin.rev ++ s).map Fin.rev :=
        congrArg (List.map Fin.rev) hw
      have hrev : (Fin.rev (n := n)) ∘ Fin.rev = id := funext Fin.rev_rev
      simpa [List.map_map, List.map_append, hrev] using h1
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hlt : Fin.rev (lastSym h) < y := by
        simpa [lastSym_reflectNeWord] using hs y hy
      simpa using Fin.rev_lt_rev.mpr hlt
  · rintro ⟨s, hw, hs⟩
    refine ⟨s.map Fin.rev, ?_, ?_⟩
    · simpa [reflectWord, reflectNeWord, List.map_append] using congrArg (List.map Fin.rev) hw
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [lastSym_reflectNeWord]
      exact Fin.rev_lt_rev.mpr (hs y hy)

private lemma hasStrictLeft_reflect_iff {n m : ℕ} (h : NeWord n m) (w : Word n m) :
    hasStrictLeft (reflectNeWord h) (reflectWord w) ↔ hasStrictRight h w := by
  have h1 := hasStrictRight_reflect_iff (reflectNeWord h) (reflectWord w)
  have hhh : reflectNeWord (reflectNeWord h) = h := (reflectNeWordEquiv n m).left_inv h
  have hww : reflectWord (reflectWord w) = w := (reflectWordEquiv n m).left_inv w
  rw [hhh, hww] at h1
  exact h1.symm

private lemma rMass_reflectLaw {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) :
    rMass (reflectLaw P) (reflectNeWord h) = lMass P h := by
  unfold rMass lMass reflectLaw
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (reflectWordEquiv n m) _ _ ?_
  intro w
  have hww : reflectWord (reflectWord w) = w := (reflectWordEquiv n m).left_inv w
  have hiff : hasStrictRight (reflectNeWord h) w ↔ hasStrictLeft h (reflectWord w) := by
    have h1 := hasStrictRight_reflect_iff h (reflectWord w)
    rwa [hww] at h1
  exact if_congr hiff rfl rfl

private lemma lMass_reflectLaw {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) :
    lMass (reflectLaw P) (reflectNeWord h) = rMass P h := by
  unfold rMass lMass reflectLaw
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (reflectWordEquiv n m) _ _ ?_
  intro w
  have hww : reflectWord (reflectWord w) = w := (reflectWordEquiv n m).left_inv w
  have hiff : hasStrictLeft (reflectNeWord h) w ↔ hasStrictRight h (reflectWord w) := by
    have h1 := hasStrictLeft_reflect_iff h (reflectWord w)
    rwa [hww] at h1
  exact if_congr hiff rfl rfl

private lemma refl_subst_lower {n m : ℕ} (P : WordLaw n m) :
    ∃ Q : WordLaw (n * n) (m * m),
      ∑ h : NeWord n m, ∑ h' : NeWord n m,
        min (rMass P h * lMass P h') (lMass P h * rMass P h') ≤ strictCount Q := by
  refine ⟨substLaw2 P (reflectLaw P), ?_⟩
  have hsub := strictCount_substLaw2_ge P (reflectLaw P)
  refine le_trans (le_of_eq ?_) hsub
  refine Finset.sum_congr rfl fun h _ => ?_
  refine (Fintype.sum_equiv (reflectNeWordEquiv n m) _ _ fun h' => ?_)
  simp only [reflectNeWordEquiv, Equiv.coe_fn_mk, rMass_reflectLaw, lMass_reflectLaw]

private lemma EExp_approached_by_UVal :
    ∀ ε > 0, ∃ n m : ℕ, 2 ≤ n ∧ 1 ≤ m ∧
      Real.log ((n : ℝ) * UVal n m) / Real.log ((n : ℝ) ^ 2 * m) > EExp - ε := by
  intro ε hε
  have hEq := EExp_eq_sup_and_bounds.2.1
  let f : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2} → ℝ :=
    fun nm => Real.log ((nm.1.1 : ℝ) * UVal nm.1.1 nm.1.2) /
      Real.log ((nm.1.1 : ℝ) ^ 2 * (nm.1.2 : ℝ))
  have hne : Nonempty {p : ℕ × ℕ // 2 ≤ p.1 ∧ 1 ≤ p.2} := ⟨⟨(2, 1), by omega, by omega⟩⟩
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨EExp, ?_⟩
    rintro _ ⟨⟨⟨n, m⟩, hn, hm⟩, rfl⟩
    have hn1 : 1 ≤ n := by omega
    have hU := EExp_eq_sup_and_bounds.2.2.2 n m hn1 hm
    have hUpos : 0 < (n : ℝ) * UVal n m := by
      have h1 : (1 : ℝ) ≤ UVal n m := one_le_UVal hn1 hm
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      positivity
    have hden_gt : (1 : ℝ) < (n : ℝ) ^ 2 * (m : ℝ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hlog_pos : 0 < Real.log ((n : ℝ) ^ 2 * (m : ℝ)) := Real.log_pos hden_gt
    rw [div_le_iff₀ hlog_pos]
    have hmul : (n : ℝ) * UVal n m ≤ ((n : ℝ) ^ 2 * (m : ℝ)) ^ EExp := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      calc (n : ℝ) * UVal n m
          ≤ (n : ℝ) * ((n : ℝ) ^ (2 * EExp - 1) * (m : ℝ) ^ EExp) := by gcongr
        _ = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * EExp - 1)) * (m : ℝ) ^ EExp := by
            rw [Real.rpow_one]; ring
        _ = (n : ℝ) ^ (2 * EExp) * (m : ℝ) ^ EExp := by
            rw [← Real.rpow_add hnpos]; ring_nf
        _ = ((n : ℝ) ^ (2 : ℝ)) ^ EExp * (m : ℝ) ^ EExp := by
            rw [← Real.rpow_mul hnpos.le]
        _ = ((n : ℝ) ^ 2) ^ EExp * (m : ℝ) ^ EExp := by
            rw [Real.rpow_two]
        _ = ((n : ℝ) ^ 2 * (m : ℝ)) ^ EExp := by
            rw [← Real.mul_rpow (sq_nonneg _) hmpos.le]
    calc Real.log ((n : ℝ) * UVal n m)
        ≤ Real.log (((n : ℝ) ^ 2 * (m : ℝ)) ^ EExp) := Real.log_le_log hUpos hmul
      _ = EExp * Real.log ((n : ℝ) ^ 2 * (m : ℝ)) := Real.log_rpow (by linarith) _
  have hlt : EExp - ε < ⨆ nm, f nm := by
    rw [← hEq]; linarith
  rcases (lt_ciSup_iff hbdd).mp hlt with ⟨⟨⟨n, m⟩, hn, hm⟩, hgt⟩
  exact ⟨n, m, hn, hm, hgt⟩

/-! ## 2. Small-Horizon Oblivious Lower Bound (`1 ≤ T < 16`) -/

private lemma calScore_const_false_ge {T : ℕ} (hT : 1 ≤ T) (f : PureForecaster T) :
    ((play f (fun _ _ => false) ⟨0, hT⟩).1 : ℝ) ≤ calScore (play f (fun _ _ => false)) := by
  set traj := play f (fun _ _ => false)
  have hbits : ∀ t : Fin T, (traj t).2 = false := by
    have haux : ∀ (k : ℕ) (hk : k ≤ T) (i : Fin k),
        (playPrefix f (fun _ _ => false) k hk i).2 = false := by
      intro k
      induction k with
      | zero => intro _ i; exact Fin.elim0 i
      | succ k ih =>
        intro hk i
        simp only [playPrefix]
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simpa [Fin.snoc_castSucc] using ih (Nat.le_of_succ_le hk) j
    intro t
    exact haux T le_rfl t
  set v0 : UnitI := (traj ⟨0, hT⟩).1
  have hv0_mem : v0 ∈ Finset.univ.image (fun t : Fin T => (traj t).1) :=
    Finset.mem_image.mpr ⟨⟨0, hT⟩, Finset.mem_univ _, rfl⟩
  have hterm_le :
      |∑ t ∈ Finset.univ.filter (fun t : Fin T => (traj t).1 = v0),
        ((if (traj t).2 then (1 : ℝ) else 0) - (v0 : ℝ))| ≤ calScore traj := by
    unfold calScore
    exact Finset.single_le_sum
      (f := fun v : UnitI => |∑ t ∈ Finset.univ.filter (fun t : Fin T => (traj t).1 = v),
        ((if (traj t).2 then (1 : ℝ) else 0) - (v : ℝ))|)
      (fun v _ => abs_nonneg _) hv0_mem
  refine le_trans ?_ hterm_le
  have hsum :
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => (traj t).1 = v0),
        ((if (traj t).2 then (1 : ℝ) else 0) - (v0 : ℝ)) =
      -((Finset.univ.filter (fun t : Fin T => (traj t).1 = v0)).card : ℝ) * (v0 : ℝ) := by
    have h1 : ∀ t ∈ Finset.univ.filter (fun t : Fin T => (traj t).1 = v0),
        ((if (traj t).2 then (1 : ℝ) else 0) - (v0 : ℝ)) = -(v0 : ℝ) := by
      intro t _; simp [hbits t]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum, neg_mul, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg v0.2.1]
  have hcard : 1 ≤ (Finset.univ.filter (fun t : Fin T => (traj t).1 = v0)).card :=
    Finset.card_pos.mpr ⟨⟨0, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcardR : (1 : ℝ) ≤ ((Finset.univ.filter (fun t : Fin T => (traj t).1 = v0)).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith [v0.2.1]

private lemma calScore_const_true_ge {T : ℕ} (hT : 1 ≤ T) (f : PureForecaster T) :
    1 - ((play f (fun _ _ => true) ⟨0, hT⟩).1 : ℝ) ≤ calScore (play f (fun _ _ => true)) := by
  set traj := play f (fun _ _ => true)
  have hbits : ∀ t : Fin T, (traj t).2 = true := by
    have haux : ∀ (k : ℕ) (hk : k ≤ T) (i : Fin k),
        (playPrefix f (fun _ _ => true) k hk i).2 = true := by
      intro k
      induction k with
      | zero => intro _ i; exact Fin.elim0 i
      | succ k ih =>
        intro hk i
        simp only [playPrefix]
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simpa [Fin.snoc_castSucc] using ih (Nat.le_of_succ_le hk) j
    intro t
    exact haux T le_rfl t
  set v0 : UnitI := (traj ⟨0, hT⟩).1
  have hv0_mem : v0 ∈ Finset.univ.image (fun t : Fin T => (traj t).1) :=
    Finset.mem_image.mpr ⟨⟨0, hT⟩, Finset.mem_univ _, rfl⟩
  have hterm_le :
      |∑ t ∈ Finset.univ.filter (fun t : Fin T => (traj t).1 = v0),
        ((if (traj t).2 then (1 : ℝ) else 0) - (v0 : ℝ))| ≤ calScore traj := by
    unfold calScore
    exact Finset.single_le_sum
      (f := fun v : UnitI => |∑ t ∈ Finset.univ.filter (fun t : Fin T => (traj t).1 = v),
        ((if (traj t).2 then (1 : ℝ) else 0) - (v : ℝ))|)
      (fun v _ => abs_nonneg _) hv0_mem
  refine le_trans ?_ hterm_le
  have hsum :
      ∑ t ∈ Finset.univ.filter (fun t : Fin T => (traj t).1 = v0),
        ((if (traj t).2 then (1 : ℝ) else 0) - (v0 : ℝ)) =
      ((Finset.univ.filter (fun t : Fin T => (traj t).1 = v0)).card : ℝ) * (1 - (v0 : ℝ)) := by
    have h1 : ∀ t ∈ Finset.univ.filter (fun t : Fin T => (traj t).1 = v0),
        ((if (traj t).2 then (1 : ℝ) else 0) - (v0 : ℝ)) = 1 - (v0 : ℝ) := by
      intro t _; simp [hbits t]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sub_nonneg.mpr v0.2.2)]
  have hcard : 1 ≤ (Finset.univ.filter (fun t : Fin T => (traj t).1 = v0)).card :=
    Finset.card_pos.mpr ⟨⟨0, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcardR : (1 : ℝ) ≤ ((Finset.univ.filter (fun t : Fin T => (traj t).1 = v0)).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith [v0.2.2]

private lemma play_zero_report_eq {T : ℕ} (hT : 1 ≤ T) (f : PureForecaster T)
    (g₁ g₂ : PureAdaptive T) :
    (play f g₁ ⟨0, hT⟩).1 = (play f g₂ ⟨0, hT⟩).1 := by
  have haux : ∀ (k : ℕ) (hk : k ≤ T) (h0 : 0 < k),
      (playPrefix f g₁ k hk ⟨0, h0⟩).1 = (playPrefix f g₂ k hk ⟨0, h0⟩).1 := by
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk h0
      cases k with
      | zero =>
        change (Fin.snoc (α := fun _ => UnitI × Bool) (playPrefix f g₁ 0 _ ) _ (Fin.last 0)).1 =
               (Fin.snoc (α := fun _ => UnitI × Bool) (playPrefix f g₂ 0 _ ) _ (Fin.last 0)).1
        simp only [Fin.snoc_last]
        exact congrArg (f ⟨0, hk⟩) (funext fun i => Fin.elim0 i)
      | succ k' =>
        have hlt : 0 < k' + 1 := Nat.succ_pos _
        change (Fin.snoc (α := fun _ => UnitI × Bool)
                  (playPrefix f g₁ (k' + 1) (Nat.le_of_succ_le hk)) _ (Fin.castSucc ⟨0, hlt⟩)).1 =
               (Fin.snoc (α := fun _ => UnitI × Bool)
                  (playPrefix f g₂ (k' + 1) (Nat.le_of_succ_le hk)) _ (Fin.castSucc ⟨0, hlt⟩)).1
        simp only [Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hk) hlt
  exact haux T le_rfl hT

private lemma small_horizon_obliv_lower {T : ℕ} (hT : 1 ≤ T) :
    ∃ ν : OblivLaw T, ∀ f : PureForecaster T,
      (1 / 2 : ℝ) ≤ ∑ y : Fin T → Bool, (ν y).toReal * calScore (play f (fun t _ => y t)) := by
  let y0 : Fin T → Bool := fun _ => false
  let y1 : Fin T → Bool := fun _ => true
  have hne : y0 ≠ y1 := by
    intro h
    have := congrFun h ⟨0, hT⟩
    simp [y0, y1] at this
  let q : (Fin T → Bool) → ℝ := fun y =>
    if y = y0 then (1 / 2 : ℝ) else if y = y1 then (1 / 2 : ℝ) else 0
  have hq_nn : ∀ y, 0 ≤ q y := by
    intro y; dsimp [q]; split_ifs <;> norm_num
  have hq_sum : ∑ y : Fin T → Bool, q y = 1 := by
    have hsplit : ∑ y : Fin T → Bool, q y = q y0 + q y1 := by
      rw [← Finset.sum_subset (s₁ := {y0, y1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp [q, hy.1, hy.2]
    rw [hsplit]
    simp [q, hne.symm]
    norm_num
  refine ⟨oblivLaw_of_weights q hq_nn hq_sum, fun f => ?_⟩
  have hsum :
      ∑ y : Fin T → Bool, (oblivLaw_of_weights q hq_nn hq_sum y).toReal *
        calScore (play f (fun t _ => y t)) =
      (1 / 2 : ℝ) * calScore (play f (fun _ _ => false)) +
      (1 / 2 : ℝ) * calScore (play f (fun _ _ => true)) := by
    have heq : ∀ y, (oblivLaw_of_weights q hq_nn hq_sum y).toReal = q y :=
      fun y => oblivLaw_of_weights_toReal q hq_nn hq_sum y
    simp_rw [heq]
    rw [← Finset.sum_subset (s₁ := {y0, y1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      simp [q, y0, y1, hne.symm]
    · intro y _ hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [q, hy.1, hy.2]
  rw [hsum]
  have h0 := calScore_const_false_ge hT f
  have h1 := calScore_const_true_ge hT f
  have hrep := play_zero_report_eq hT f (fun _ _ => false) (fun _ _ => true)
  rw [hrep] at h0
  linarith

/-! ## 3. Same-Horizon Oblivious Lower Bound (`∀ T ≥ 1`) -/

/-- For every `T ≥ 1`, there exists an oblivious law `ν` forcing expected calibration error
at least `2^(-47) T^E D(T)^(-7)` against every randomized forecaster `F`, hence
`2^(-47) T^E D(T)^(-7) ≤ V_o T`. -/
theorem same_horizon_lower_bound {T : ℕ} (hT : 1 ≤ T) :
    ∃ ν : OblivLaw T,
      (∀ F : RandForecaster T,
        (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) ≤ expScoreObliv F ν) ∧
      (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) ≤ V_o T := by
  by_cases h16 : 16 ≤ T
  · have hE := EExp_eq_sup_and_bounds.2.2.1
    obtain ⟨n', m', hn', hm', hbud, Q, hQ⟩ :=
      exists_dyadic_pair_for_lower (E := EExp) hE
        (fun hn P => geom_count_bound hn P)
        EExp_approached_by_UVal
        (fun n m n' m' _ _ _ _ => UVal_supermul n m n' m')
        (fun {n n' m m'} hnn hmm => le_trans (UVal_mono_left hnn) (UVal_mono_right hmm))
        (fun P => refl_subst_lower P)
        h16
    have hDpos : (0 : ℝ) < (D T : ℝ) := by unfold D; positivity
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hLHS_pos : 0 < (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (-47 : ℤ) := by positivity
      have h2 : (0 : ℝ) < (T : ℝ) ^ EExp := Real.rpow_pos_of_pos hTpos _
      have h3 : (0 : ℝ) < (D T : ℝ) ^ (-7 : ℤ) := zpow_pos hDpos _
      positivity
    have hlog_pos : 0 < Real.logb 2 (4 * (m' : ℝ)) := by
      apply Real.logb_pos (by norm_num)
      have : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
      linarith
    have hQpos : 0 < strictCount Q := by
      have hfrac_pos : 0 < (n' : ℝ) * strictCount Q / (2048 * Real.logb 2 (4 * (m' : ℝ))) :=
        lt_of_lt_of_le hLHS_pos hQ
      have hden_pos : 0 < 2048 * Real.logb 2 (4 * (m' : ℝ)) := by positivity
      have hnum_pos : 0 < (n' : ℝ) * strictCount Q := (div_pos_iff_of_pos_right hden_pos).mp hfrac_pos
      have hn'pos : (0 : ℝ) < (n' : ℝ) := by positivity
      exact pos_of_mul_pos_right hnum_pos hn'pos.le
    obtain ⟨ν, hν⟩ := oblivious_lower_transfer_pure hn' hm' hbud Q hQpos
    refine ⟨ν, ?_, ?_⟩
    · intro F
      exact expScoreObliv_ge_of_pure ν _ (fun f => le_trans hQ (hν f)) F
    · exact obliv_pure_lower_lift ν _ (fun f => le_trans hQ (hν f))
  · have hTlt : T < 16 := by omega
    obtain ⟨ν, hν⟩ := small_horizon_obliv_lower hT
    have hbound : (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) ≤ 1 / 2 := by
      have hE := EExp_eq_sup_and_bounds.2.2.1
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hT16 : (T : ℝ) ≤ 16 := by exact_mod_cast Nat.le_of_lt hTlt
      have hTE : (T : ℝ) ^ EExp ≤ 16 := by
        calc (T : ℝ) ^ EExp
            ≤ (16 : ℝ) ^ EExp := Real.rpow_le_rpow (by linarith) hT16 (by linarith)
          _ ≤ (16 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 16 := Real.rpow_one 16
      have hD1 : (1 : ℝ) ≤ (D T : ℝ) := by unfold D; exact_mod_cast (by omega : 1 ≤ 1 + Nat.log 2 T)
      have hDm7 : (D T : ℝ) ^ (-7 : ℤ) ≤ 1 := by
        rw [zpow_neg, inv_le_one_iff₀]
        right
        exact one_le_pow₀ hD1
      have h2m47 : (0 : ℝ) ≤ (2 : ℝ) ^ (-47 : ℤ) := by positivity
      have hTE0 : (0 : ℝ) ≤ (T : ℝ) ^ EExp := Real.rpow_nonneg (by linarith) _
      calc (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ)
          ≤ (2 : ℝ) ^ (-47 : ℤ) * 16 * 1 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    refine ⟨ν, ?_, ?_⟩
    · intro F
      exact expScoreObliv_ge_of_pure ν _ (fun f => le_trans hbound (hν f)) F
    · exact obliv_pure_lower_lift ν _ (fun f => le_trans hbound (hν f))

/-! ## 4. Main theorems -/

/-- **Same-Horizon Sandwich with Explicit Witnesses**:
For every horizon `T ≥ 1`, there exist an oblivious bit-string law `ν` and a randomized
finite-grid forecaster `F` witnessing
`2^(-47) T^E D(T)^(-7) ≤ V_o(T) ≤ V_a(T) ≤ 2^24 T^E D(T)^(3 - 2E)`,
with `F` also satisfying the `T^(-2)` high-probability tail bound against every adaptive `G`. -/
theorem main_sandwich_with_witnesses {T : ℕ} (hT : 1 ≤ T) :
    (∃ ν : OblivLaw T, ∀ F : RandForecaster T,
      (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) ≤ expScoreObliv F ν) ∧
    (∃ F : RandForecaster T,
      (∀ G : RandAdaptive T,
        (F.μ.prod G.μ) {p | (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * (D T : ℝ) ^ (3 - 2 * EExp) <
          calScore (play (F.f p.1) (G.g p.2))} ≤ ENNReal.ofReal ((T : ℝ) ^ (-2 : ℤ))) ∧
      (∀ G : RandAdaptive T,
        expScoreAda F G ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * (D T : ℝ) ^ (3 - 2 * EExp))) ∧
    ((2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) ≤ V_o T ∧
     V_o T ≤ V_a T ∧
     V_a T ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * (D T : ℝ) ^ (3 - 2 * EExp)) := by
  obtain ⟨ν, hνF, hVo⟩ := same_horizon_lower_bound hT
  obtain ⟨F, hFtail, hFG, hVa⟩ := adaptive_upper_bound hT
  exact ⟨⟨ν, hνF⟩, ⟨F, hFtail, hFG⟩, ⟨hVo, V_o_le_V_a T, hVa⟩⟩

/-- **Compact Sandwich Statement**. -/
theorem main_sandwich {T : ℕ} (hT : 1 ≤ T) :
    (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) ≤ V_o T ∧
    V_o T ≤ V_a T ∧
    V_a T ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * (D T : ℝ) ^ (3 - 2 * EExp) :=
  (main_sandwich_with_witnesses hT).2.2

/-- **Polylogarithmic Adaptive-to-Oblivious Ratio**:
For every horizon `T ≥ 1`, `1 ≤ V_a(T) / V_o(T) ≤ 2^71 D(T)^9`. -/
theorem ratio_polylog {T : ℕ} (hT : 1 ≤ T) :
    1 ≤ V_a T / V_o T ∧ V_a T / V_o T ≤ (2 : ℝ) ^ 71 * (D T : ℝ) ^ 9 := by
  obtain ⟨hlo, hmid, hhi⟩ := main_sandwich hT
  have hE := EExp_eq_sup_and_bounds.2.2.1
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hDpos : (0 : ℝ) < (D T : ℝ) := by unfold D; positivity
  have hD1 : (1 : ℝ) ≤ (D T : ℝ) := by unfold D; exact_mod_cast (by omega : 1 ≤ 1 + Nat.log 2 T)
  have hlo_pos : 0 < (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (-47 : ℤ) := by positivity
    have h2 : (0 : ℝ) < (T : ℝ) ^ EExp := Real.rpow_pos_of_pos hTpos _
    have h3 : (0 : ℝ) < (D T : ℝ) ^ (-7 : ℤ) := zpow_pos hDpos _
    positivity
  have hVo_pos : 0 < V_o T := lt_of_lt_of_le hlo_pos hlo
  constructor
  · exact (one_le_div hVo_pos).mpr hmid
  · rw [div_le_iff₀ hVo_pos]
    have hDexp : (D T : ℝ) ^ (3 - 2 * EExp) ≤ (D T : ℝ) ^ (9 : ℝ) * (D T : ℝ) ^ (-7 : ℤ) := by
      have h1 : (D T : ℝ) ^ (9 : ℝ) * (D T : ℝ) ^ (-7 : ℤ) = (D T : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_intCast (D T : ℝ) (-7 : ℤ), ← Real.rpow_add hDpos]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
    have hDpow : (D T : ℝ) ^ (9 : ℝ) = (D T : ℝ) ^ 9 := by
      exact_mod_cast Real.rpow_natCast (D T : ℝ) 9
    rw [hDpow] at hDexp
    have hTE_nn : 0 ≤ (T : ℝ) ^ EExp := Real.rpow_nonneg hTpos.le _
    calc V_a T
        ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * (D T : ℝ) ^ (3 - 2 * EExp) := hhi
      _ ≤ (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * ((D T : ℝ) ^ 9 * (D T : ℝ) ^ (-7 : ℤ)) := by gcongr
      _ = ((2 : ℝ) ^ 71 * (D T : ℝ) ^ 9) *
            ((2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ)) := by
          have h2 : (2 : ℝ) ^ 71 * (2 : ℝ) ^ (-47 : ℤ) = (2 : ℝ) ^ 24 := by norm_num
          calc (2 : ℝ) ^ 24 * (T : ℝ) ^ EExp * ((D T : ℝ) ^ 9 * (D T : ℝ) ^ (-7 : ℤ))
              = ((2 : ℝ) ^ 71 * (2 : ℝ) ^ (-47 : ℤ)) * (T : ℝ) ^ EExp *
                  ((D T : ℝ) ^ 9 * (D T : ℝ) ^ (-7 : ℤ)) := by rw [h2]
            _ = ((2 : ℝ) ^ 71 * (D T : ℝ) ^ 9) *
                  ((2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ)) := by ring
      _ ≤ ((2 : ℝ) ^ 71 * (D T : ℝ) ^ 9) * V_o T := by
          gcongr

private lemma tendsto_log_D_div_log :
    Filter.Tendsto (fun T : ℕ => Real.log (D T : ℝ) / Real.log (T : ℝ)) Filter.atTop (nhds 0) := by
  have hlogT : Filter.Tendsto (fun T : ℕ => Real.log (T : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div :
      Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_neg_one, div_eq_mul_inv] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hcomp :
      Filter.Tendsto (fun T : ℕ => Real.log (3 * Real.log (T : ℝ) + 1) / Real.log (T : ℝ))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log (3 * x + 1) / x) Filter.atTop (nhds 0) := by
      have h3x : Filter.Tendsto (fun x : ℝ => 3 * x + 1) Filter.atTop Filter.atTop :=
        (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds
      have hsub : Filter.Tendsto (fun x : ℝ => Real.log (3 * x + 1) / (3 * x + 1)) Filter.atTop (nhds 0) :=
        hlog_div.comp h3x
      have hmul : Filter.Tendsto (fun x : ℝ => (Real.log (3 * x + 1) / (3 * x + 1)) * ((3 * x + 1) / x))
          Filter.atTop (nhds (0 * 3)) := by
        refine hsub.mul ?_
        have hinv : Filter.Tendsto (fun x : ℝ => 3 + 1 / x) Filter.atTop (nhds (3 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
        rw [add_zero] at hinv
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have h3 : (0 : ℝ) < 3 * x + 1 := by linarith
      field_simp [h3.ne']
    exact h1.comp hlogT
  refine squeeze_zero' ?_ ?_ hcomp
  · filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    have hD1 : (1 : ℝ) ≤ (D T : ℝ) := by unfold D; exact_mod_cast (by omega : 1 ≤ 1 + Nat.log 2 T)
    have hT1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 1 < T)
    exact div_nonneg (Real.log_nonneg hD1) (Real.log_pos hT1).le
  · filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    have hT1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 1 < T)
    have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos hT1
    have hDpos : (0 : ℝ) < (D T : ℝ) := by unfold D; positivity
    have hDle : (D T : ℝ) ≤ 3 * Real.log (T : ℝ) + 1 := by
      unfold D
      have h2pow : (2 : ℝ) ^ (Nat.log 2 T) ≤ (T : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : T ≠ 0)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_le : (Nat.log 2 T : ℝ) * Real.log 2 ≤ Real.log (T : ℝ) := by
        have := Real.log_le_log (by positivity) h2pow
        simpa [Real.log_pow] using this
      have hlog2_ge : (1 / 3 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hnat_le : (Nat.log 2 T : ℝ) ≤ 3 * Real.log (T : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 T)]
      push_cast
      linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log hDpos hDle) hlogT_pos.le

/-- **Exact Asymptotic Equivalence of Adaptive and Oblivious Exponents**:
`lim_{T → ∞} log V_o(T) / log T = lim_{T → ∞} log V_a(T) / log T = E`. -/
theorem equal_exponents :
    Filter.Tendsto (fun T : ℕ => Real.log (V_o T) / Real.log (T : ℝ)) Filter.atTop (nhds EExp) ∧
    Filter.Tendsto (fun T : ℕ => Real.log (V_a T) / Real.log (T : ℝ)) Filter.atTop (nhds EExp) := by
  have hlogT : Filter.Tendsto (fun T : ℕ => Real.log (T : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hD0 := tendsto_log_D_div_log
  have hlo_lim :
      Filter.Tendsto
        (fun T : ℕ => EExp + Real.log ((2 : ℝ) ^ (-47 : ℤ)) / Real.log (T : ℝ) +
          (-7 : ℝ) * (Real.log (D T : ℝ) / Real.log (T : ℝ)))
        Filter.atTop (nhds EExp) := by
    have h1 : Filter.Tendsto (fun T : ℕ => Real.log ((2 : ℝ) ^ (-47 : ℤ)) / Real.log (T : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogT
    have h2 : Filter.Tendsto (fun T : ℕ => (-7 : ℝ) * (Real.log (D T : ℝ) / Real.log (T : ℝ)))
        Filter.atTop (nhds 0) := by simpa using hD0.const_mul (-7 : ℝ)
    simpa using (tendsto_const_nhds.add h1).add h2
  have hhi_lim :
      Filter.Tendsto
        (fun T : ℕ => EExp + Real.log ((2 : ℝ) ^ 24) / Real.log (T : ℝ) +
          (3 - 2 * EExp) * (Real.log (D T : ℝ) / Real.log (T : ℝ)))
        Filter.atTop (nhds EExp) := by
    have h1 : Filter.Tendsto (fun T : ℕ => Real.log ((2 : ℝ) ^ 24) / Real.log (T : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogT
    have h2 : Filter.Tendsto (fun T : ℕ => (3 - 2 * EExp) * (Real.log (D T : ℝ) / Real.log (T : ℝ)))
        Filter.atTop (nhds 0) := by simpa using hD0.const_mul (3 - 2 * EExp)
    simpa using (tendsto_const_nhds.add h1).add h2
  have hsand_log :
      ∀ᶠ T : ℕ in Filter.atTop,
        EExp + Real.log ((2 : ℝ) ^ (-47 : ℤ)) / Real.log (T : ℝ) +
            (-7 : ℝ) * (Real.log (D T : ℝ) / Real.log (T : ℝ)) ≤
          Real.log (V_o T) / Real.log (T : ℝ) ∧
        Real.log (V_o T) / Real.log (T : ℝ) ≤ Real.log (V_a T) / Real.log (T : ℝ) ∧
        Real.log (V_a T) / Real.log (T : ℝ) ≤
          EExp + Real.log ((2 : ℝ) ^ 24) / Real.log (T : ℝ) +
            (3 - 2 * EExp) * (Real.log (D T : ℝ) / Real.log (T : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    have hT1 : 1 ≤ T := by omega
    obtain ⟨hlo, hmid, hhi⟩ := main_sandwich hT1
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hTgt1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 1 < T)
    have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos hTgt1
    have hDpos : (0 : ℝ) < (D T : ℝ) := by unfold D; positivity
    have hlo_pos : 0 < (2 : ℝ) ^ (-47 : ℤ) * (T : ℝ) ^ EExp * (D T : ℝ) ^ (-7 : ℤ) := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (-47 : ℤ) := by positivity
      have h2 : (0 : ℝ) < (T : ℝ) ^ EExp := Real.rpow_pos_of_pos hTpos _
      have h3 : (0 : ℝ) < (D T : ℝ) ^ (-7 : ℤ) := zpow_pos hDpos _
      positivity
    have hVo_pos : 0 < V_o T := lt_of_lt_of_le hlo_pos hlo
    have hVa_pos : 0 < V_a T := lt_of_lt_of_le hVo_pos hmid
    refine ⟨?_, ?_, ?_⟩
    · have hlog_lo := Real.log_le_log hlo_pos hlo
      rw [Real.log_mul (by positivity) (zpow_pos hDpos _).ne',
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hTpos _).ne',
          Real.log_rpow hTpos, Real.log_zpow, Real.log_zpow] at hlog_lo
      have hdiv := div_le_div_of_nonneg_right hlog_lo hlogT_pos.le
      calc EExp + Real.log ((2 : ℝ) ^ (-47 : ℤ)) / Real.log (T : ℝ) +
            (-7 : ℝ) * (Real.log (D T : ℝ) / Real.log (T : ℝ))
          = ((-47 : ℤ) * Real.log 2 + EExp * Real.log (T : ℝ) +
              (-7 : ℤ) * Real.log (D T : ℝ)) / Real.log (T : ℝ) := by
            rw [Real.log_zpow]; push_cast; field_simp [hlogT_pos.ne']; ring
        _ ≤ Real.log (V_o T) / Real.log (T : ℝ) := hdiv
    · exact div_le_div_of_nonneg_right (Real.log_le_log hVo_pos hmid) hlogT_pos.le
    · have hlog_hi := Real.log_le_log hVa_pos hhi
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hDpos _).ne',
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hTpos _).ne',
          Real.log_rpow hTpos, Real.log_rpow hDpos] at hlog_hi
      have hdiv := div_le_div_of_nonneg_right hlog_hi hlogT_pos.le
      calc Real.log (V_a T) / Real.log (T : ℝ)
          ≤ (Real.log ((2 : ℝ) ^ 24) + EExp * Real.log (T : ℝ) +
              (3 - 2 * EExp) * Real.log (D T : ℝ)) / Real.log (T : ℝ) := hdiv
        _ = EExp + Real.log ((2 : ℝ) ^ 24) / Real.log (T : ℝ) +
              (3 - 2 * EExp) * (Real.log (D T : ℝ) / Real.log (T : ℝ)) := by
            field_simp [hlogT_pos.ne']; ring
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hsand_log.mono fun _ h => h.1) (hsand_log.mono fun _ h => le_trans h.2.1 h.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hsand_log.mono fun _ h => le_trans h.1 h.2.1) (hsand_log.mono fun _ h => h.2.2)

end CalibLean
