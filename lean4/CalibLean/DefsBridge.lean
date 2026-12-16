import CalibLean.Defs

/-!
# Measure-Theoretic Bridge for Online Sequential Calibration

Connects the measure-theoretic top-level definitions in `CalibLean.Defs`
(`calScore`, `play`, `expScoreAda`, `expScoreObliv`, `V_o`, `V_a`)
to purely finite sums over strategies and trajectories.
-/

open scoped Classical BigOperators ENNReal
open MeasureTheory

namespace CalibLean

/-! ## 1. Basic bounds on `calScore` -/

theorem calScore_nonneg {T : ℕ} (traj : Fin T → UnitI × Bool) : 0 ≤ calScore traj := by
  unfold calScore
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_bool_sub_unitI_le_one (b : Bool) (v : UnitI) :
    |(if b then (1 : ℝ) else 0) - (v : ℝ)| ≤ 1 := by
  have hv0 : (0 : ℝ) ≤ v := v.2.1
  have hv1 : (v : ℝ) ≤ 1 := v.2.2
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
    rw [abs_of_nonneg hv0]
    exact hv1
  · simp only [↓reduceIte]
    rw [abs_of_nonneg (sub_nonneg.mpr hv1)]
    linarith

theorem calScore_le_T {T : ℕ} (traj : Fin T → UnitI × Bool) : calScore traj ≤ (T : ℝ) := by
  unfold calScore
  calc
    ∑ v ∈ Finset.univ.image (fun t => (traj t).1),
        |∑ t ∈ Finset.univ.filter (fun t => (traj t).1 = v),
          ((if (traj t).2 then (1 : ℝ) else 0) - (v : ℝ))|
      ≤ ∑ v ∈ Finset.univ.image (fun t => (traj t).1),
          ∑ t ∈ Finset.univ.filter (fun t => (traj t).1 = v),
            |(if (traj t).2 then (1 : ℝ) else 0) - (v : ℝ)| := by
          refine Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Finset.univ.image (fun t => (traj t).1),
          ∑ t ∈ Finset.univ.filter (fun t => (traj t).1 = v), (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun t _ => ?_
          exact abs_bool_sub_unitI_le_one (traj t).2 v
    _ = ∑ t : Fin T, (1 : ℝ) := by
          exact Finset.sum_fiberwise_of_maps_to
            (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t))
            (fun _ => (1 : ℝ))
    _ = (T : ℝ) := by simp

/-! ## 2. Measurability of `calScore`, `play`, and `play` against oblivious Nature -/

lemma calScore_eq_sum_first {T : ℕ} (traj : Fin T → UnitI × Bool) :
    calScore traj =
      ∑ t : Fin T,
        if (∀ s : Fin T, s < t → (traj s).1 ≠ (traj t).1) then
          |∑ s : Fin T, if (traj s).1 = (traj t).1 then
            ((if (traj s).2 then (1 : ℝ) else 0) - ((traj t).1 : ℝ)) else 0|
        else 0 := by
  unfold calScore
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun t => (traj t).1) ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq (ht₂ t₁ hlt)
    · rfl
    · exact absurd heq.symm (ht₁ t₂ hgt)
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hv
    let fib : Finset (Fin T) := Finset.univ.filter (fun s => (traj s).1 = v)
    have hne : fib.Nonempty := by
      rcases hv with ⟨t, ht⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let t₀ := fib.min' hne
    have ht₀_mem : t₀ ∈ fib := Finset.min'_mem fib hne
    have ht₀_val : (traj t₀).1 = v := (Finset.mem_filter.mp ht₀_mem).2
    refine ⟨t₀, ?_, ht₀_val⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    intro s hs hseq
    have hs_mem : s ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hseq.trans ht₀_val⟩
    exact not_lt_of_ge (Finset.min'_le fib s hs_mem) hs
  · intro t _
    congr 1
    rw [Finset.sum_filter]

lemma measurableSet_eq_unitI {α : Type*} [MeasurableSpace α]
    {a b : α → UnitI} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x | a x = b x} := by
  have hdiag : MeasurableSet (Set.diagonal UnitI) := (isClosed_diagonal).measurableSet
  exact hdiag.preimage (ha.prodMk hb)

theorem calScore_measurable {T : ℕ} : Measurable (@calScore T) := by
  have heq : (@calScore T) = fun traj : Fin T → UnitI × Bool =>
      ∑ t : Fin T,
        if (∀ s : Fin T, s < t → (traj s).1 ≠ (traj t).1) then
          |∑ s : Fin T, if (traj s).1 = (traj t).1 then
            ((if (traj s).2 then (1 : ℝ) else 0) - ((traj t).1 : ℝ)) else 0|
        else 0 := by
    funext traj
    exact calScore_eq_sum_first traj
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun t _ => ?_
  have hfirst_set : MeasurableSet {traj : Fin T → UnitI × Bool |
      ∀ s : Fin T, s < t → (traj s).1 ≠ (traj t).1} := by
    have : {traj : Fin T → UnitI × Bool | ∀ s : Fin T, s < t → (traj s).1 ≠ (traj t).1} =
        ⋂ s : Fin T, ⋂ (_ : s < t), {traj : Fin T → UnitI × Bool | (traj s).1 = (traj t).1}ᶜ := by
      ext traj
      simp
    rw [this]
    refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_eq_unitI
      (measurable_fst.comp (measurable_pi_apply s))
      (measurable_fst.comp (measurable_pi_apply t))).compl
  refine Measurable.ite hfirst_set ?_ measurable_const
  refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun s _ => ?_)
  have hsame : MeasurableSet {traj : Fin T → UnitI × Bool | (traj s).1 = (traj t).1} :=
    measurableSet_eq_unitI
      (measurable_fst.comp (measurable_pi_apply s))
      (measurable_fst.comp (measurable_pi_apply t))
  refine Measurable.ite hsame ?_ measurable_const
  have hb : Measurable (fun traj : Fin T → UnitI × Bool => if (traj s).2 then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (measurable_snd.comp (measurable_pi_apply s))
  have hv : Measurable (fun traj : Fin T → UnitI × Bool => ((traj t).1 : ℝ)) :=
    measurable_subtypeVal.comp (measurable_fst.comp (measurable_pi_apply t))
  exact hb.sub hv

lemma playPrefix_measurable {T : ℕ} (F : RandForecaster T) (G : RandAdaptive T) :
    ∀ (k : ℕ) (hk : k ≤ T),
      Measurable (fun p : ℝ × ℝ => playPrefix (F.f p.1) (G.g p.2) k hk)
  | 0, _ => by
      refine Measurable.of_eval fun i => Fin.elim0 i
  | k + 1, hk => by
      have hH := playPrefix_measurable F G k (Nat.le_of_succ_le hk)
      have hF : Measurable (fun p : ℝ × ℝ =>
          F.f p.1 ⟨k, hk⟩ (playPrefix (F.f p.1) (G.g p.2) k (Nat.le_of_succ_le hk))) :=
        (F.meas ⟨k, hk⟩).comp (measurable_fst.prodMk hH)
      have hG : Measurable (fun p : ℝ × ℝ =>
          G.g p.2 ⟨k, hk⟩ (playPrefix (F.f p.1) (G.g p.2) k (Nat.le_of_succ_le hk))) :=
        (G.meas ⟨k, hk⟩).comp (measurable_snd.prodMk hH)
      have hstep := hF.prodMk hG
      refine Measurable.of_eval fun i => ?_
      refine Fin.lastCases ?_ ?_ i
      · simpa [playPrefix, Fin.snoc_last] using hstep
      · intro j
        simpa [playPrefix, Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply j).comp hH

theorem play_measurable {T : ℕ} (F : RandForecaster T) (G : RandAdaptive T) :
    Measurable (fun p : ℝ × ℝ => play (F.f p.1) (G.g p.2)) :=
  playPrefix_measurable F G T le_rfl

/-- Constant adaptive strategy that always plays the fixed bit string `y`. -/
noncomputable def constRandAdaptive {T : ℕ} (y : Fin T → Bool) : RandAdaptive T where
  μ := Measure.dirac 0
  isProb := Measure.dirac.isProbabilityMeasure
  g := fun _ t _ => y t
  meas := fun _ => measurable_const

theorem play_obliv_measurable {T : ℕ} (F : RandForecaster T) (y : Fin T → Bool) :
    Measurable (fun ω : ℝ => play (F.f ω) (fun t _ => y t)) := by
  have h := play_measurable F (constRandAdaptive y)
  exact h.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

/-! ## 3. Nonemptiness, integrability, and bounds for `expScoreAda`, `expScoreObliv`, `V_o`, `V_a` -/

/-- Default constant pure forecaster always predicting `0`. -/
def zeroPureForecaster (T : ℕ) : PureForecaster T :=
  fun _ _ => ⟨0, le_rfl, zero_le_one⟩

/-- Default constant randomized forecaster always predicting `0`. -/
noncomputable def zeroRandForecaster (T : ℕ) : RandForecaster T where
  μ := Measure.dirac 0
  isProb := Measure.dirac.isProbabilityMeasure
  f := fun _ => zeroPureForecaster T
  meas := fun _ => measurable_const

/-- Default point-mass oblivious law on the all-false string. -/
noncomputable def defaultOblivLaw (T : ℕ) : OblivLaw T :=
  ⟨fun y => if y = (fun _ : Fin T => false) then 1 else 0, by
    simpa using hasSum_ite_eq (fun _ : Fin T => false) (1 : ℝ≥0∞)⟩

instance instNonemptyRandForecaster (T : ℕ) : Nonempty (RandForecaster T) :=
  ⟨zeroRandForecaster T⟩

instance instNonemptyRandAdaptive (T : ℕ) : Nonempty (RandAdaptive T) :=
  ⟨constRandAdaptive (fun _ => false)⟩

instance instNonemptyOblivLaw (T : ℕ) : Nonempty (OblivLaw T) :=
  ⟨defaultOblivLaw T⟩

lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_aux s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (ν : PMF α) :
    ∑ a : α, (ν a).toReal = 1 := by
  have htsum : ∑ a : α, ν a = 1 := by
    simpa [tsum_fintype] using ν.tsum_coe
  have hne : ∀ a ∈ (Finset.univ : Finset α), ν a ≠ ⊤ := fun a _ => ν.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

lemma integrable_calScore_play_ada {T : ℕ} (F : RandForecaster T) (G : RandAdaptive T) :
    Integrable (fun p : ℝ × ℝ => calScore (play (F.f p.1) (G.g p.2))) (F.μ.prod G.μ) := by
  refine Integrable.of_bound
    (calScore_measurable.comp (play_measurable F G)).aestronglyMeasurable (T : ℝ) ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (calScore_nonneg _)]
  exact calScore_le_T _

lemma integrable_calScore_play_obliv {T : ℕ} (F : RandForecaster T) (y : Fin T → Bool) :
    Integrable (fun ω : ℝ => calScore (play (F.f ω) (fun t _ => y t))) F.μ := by
  refine Integrable.of_bound
    (calScore_measurable.comp (play_obliv_measurable F y)).aestronglyMeasurable (T : ℝ) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (calScore_nonneg _)]
  exact calScore_le_T _

theorem expScoreAda_nonneg {T : ℕ} (F : RandForecaster T) (G : RandAdaptive T) :
    0 ≤ expScoreAda F G := by
  unfold expScoreAda
  exact integral_nonneg fun _ => calScore_nonneg _

theorem expScoreAda_le_T {T : ℕ} (F : RandForecaster T) (G : RandAdaptive T) :
    expScoreAda F G ≤ (T : ℝ) := by
  unfold expScoreAda
  have hle :
      ∫ p, calScore (play (F.f p.1) (G.g p.2)) ∂(F.μ.prod G.μ) ≤
        ∫ _p, (T : ℝ) ∂(F.μ.prod G.μ) :=
    integral_mono (integrable_calScore_play_ada F G) (integrable_const (T : ℝ))
      fun _ => calScore_le_T _
  simpa using hle

theorem expScoreAda_bounds {T : ℕ} (F : RandForecaster T) (G : RandAdaptive T) :
    0 ≤ expScoreAda F G ∧ expScoreAda F G ≤ (T : ℝ) :=
  ⟨expScoreAda_nonneg F G, expScoreAda_le_T F G⟩

theorem expScoreObliv_nonneg {T : ℕ} (F : RandForecaster T) (ν : OblivLaw T) :
    0 ≤ expScoreObliv F ν := by
  unfold expScoreObliv
  refine Finset.sum_nonneg fun y _ => ?_
  exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => calScore_nonneg _)

theorem expScoreObliv_le_T {T : ℕ} (F : RandForecaster T) (ν : OblivLaw T) :
    expScoreObliv F ν ≤ (T : ℝ) := by
  unfold expScoreObliv
  calc
    ∑ y : Fin T → Bool, (ν y).toReal * ∫ ω, calScore (play (F.f ω) (fun t _ => y t)) ∂F.μ
      ≤ ∑ y : Fin T → Bool, (ν y).toReal * (T : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hle :
              ∫ ω, calScore (play (F.f ω) (fun t _ => y t)) ∂F.μ ≤
                ∫ _ω, (T : ℝ) ∂F.μ :=
            integral_mono (integrable_calScore_play_obliv F y) (integrable_const (T : ℝ))
              fun _ => calScore_le_T _
          simpa using hle
    _ = (∑ y : Fin T → Bool, (ν y).toReal) * (T : ℝ) := by rw [Finset.sum_mul]
    _ = (T : ℝ) := by rw [pmf_sum_toReal_eq_one ν, one_mul]

theorem expScoreObliv_bounds {T : ℕ} (F : RandForecaster T) (ν : OblivLaw T) :
    0 ≤ expScoreObliv F ν ∧ expScoreObliv F ν ≤ (T : ℝ) :=
  ⟨expScoreObliv_nonneg F ν, expScoreObliv_le_T F ν⟩

theorem bddAbove_expScoreObliv {T : ℕ} (F : RandForecaster T) :
    BddAbove (Set.range fun ν : OblivLaw T => expScoreObliv F ν) :=
  ⟨(T : ℝ), by rintro _ ⟨ν, rfl⟩; exact expScoreObliv_le_T F ν⟩

theorem bddAbove_expScoreAda {T : ℕ} (F : RandForecaster T) :
    BddAbove (Set.range fun G : RandAdaptive T => expScoreAda F G) :=
  ⟨(T : ℝ), by rintro _ ⟨G, rfl⟩; exact expScoreAda_le_T F G⟩

theorem bddBelow_sup_expScoreObliv (T : ℕ) :
    BddBelow (Set.range fun F : RandForecaster T => ⨆ ν : OblivLaw T, expScoreObliv F ν) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨F, rfl⟩
  exact le_trans (expScoreObliv_nonneg F (Classical.arbitrary _))
    (le_ciSup (bddAbove_expScoreObliv F) (Classical.arbitrary _))

theorem bddBelow_sup_expScoreAda (T : ℕ) :
    BddBelow (Set.range fun F : RandForecaster T => ⨆ G : RandAdaptive T, expScoreAda F G) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨F, rfl⟩
  exact le_trans (expScoreAda_nonneg F (Classical.arbitrary _))
    (le_ciSup (bddAbove_expScoreAda F) (Classical.arbitrary _))

theorem V_o_nonneg (T : ℕ) : 0 ≤ V_o T := by
  unfold V_o
  refine le_ciInf fun F => ?_
  exact le_trans (expScoreObliv_nonneg F (Classical.arbitrary _))
    (le_ciSup (bddAbove_expScoreObliv F) (Classical.arbitrary _))

theorem V_o_le_T (T : ℕ) : V_o T ≤ (T : ℝ) := by
  unfold V_o
  refine le_trans (ciInf_le (bddBelow_sup_expScoreObliv T) (zeroRandForecaster T)) ?_
  exact ciSup_le fun ν => expScoreObliv_le_T _ ν

theorem V_a_nonneg (T : ℕ) : 0 ≤ V_a T := by
  unfold V_a
  refine le_ciInf fun F => ?_
  exact le_trans (expScoreAda_nonneg F (Classical.arbitrary _))
    (le_ciSup (bddAbove_expScoreAda F) (Classical.arbitrary _))

theorem V_a_le_T (T : ℕ) : V_a T ≤ (T : ℝ) := by
  unfold V_a
  refine le_trans (ciInf_le (bddBelow_sup_expScoreAda T) (zeroRandForecaster T)) ?_
  exact ciSup_le fun G => expScoreAda_le_T _ G

/-! ## 4. Finite atomic measures on `ℝ` and `V_o T ≤ V_a T` -/

/-- Canonical injective encoding of any finite type into `ℝ`. -/
noncomputable def finCode {α : Type*} [Fintype α] (a : α) : ℝ :=
  ((Fintype.equivFin α a).val : ℝ)

lemma finCode_injective {α : Type*} [Fintype α] : Function.Injective (@finCode α _) := by
  intro a₁ a₂ h
  unfold finCode at h
  have hnat : (Fintype.equivFin α a₁).val = (Fintype.equivFin α a₂).val := Nat.cast_injective h
  exact (Fintype.equivFin α).injective (Fin.ext hnat)

/-- Decoding from `ℝ` back to a nonempty finite type, inverse to `finCode`. -/
noncomputable def finDecode {α : Type*} [Fintype α] [Nonempty α] (ω : ℝ) : α :=
  if h : ∃ a : α, finCode a = ω then h.choose else Classical.arbitrary α

lemma finDecode_finCode {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    finDecode (finCode a) = a := by
  unfold finDecode
  split_ifs with h
  · exact finCode_injective h.choose_spec
  · exact absurd ⟨a, rfl⟩ h

lemma finDecode_eq_of_not_mem_range {α : Type*} [Fintype α] [Nonempty α] {ω : ℝ}
    (h : ω ∉ Set.range (@finCode α _)) :
    finDecode ω = Classical.arbitrary α := by
  unfold finDecode
  split_ifs with h'
  · exact absurd h' (by simpa [Set.mem_range] using h)
  · rfl

lemma measurable_prod_finDecode {α β γ : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace γ]
    (fn : α → β → γ) (hmeas : ∀ a : α, Measurable (fn a)) :
    Measurable (fun p : ℝ × β => fn (finDecode p.1) p.2) := by
  intro s hs
  have hpre :
      (fun p : ℝ × β => fn (finDecode p.1) p.2) ⁻¹' s =
        (⋃ a : α, ({finCode a} : Set ℝ) ×ˢ (fn a ⁻¹' s)) ∪
          ((Set.range (@finCode α _))ᶜ ×ˢ (fn (Classical.arbitrary α) ⁻¹' s)) := by
    ext ⟨ω, b⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_range]
    constructor
    · intro hmem
      by_cases h : ∃ a : α, finCode a = ω
      · rcases h with ⟨a, rfl⟩
        left
        refine ⟨a, rfl, ?_⟩
        simpa [finDecode_finCode] using hmem
      · right
        refine ⟨h, ?_⟩
        have hnot : ω ∉ Set.range (@finCode α _) := by simpa [Set.mem_range] using h
        simpa [finDecode_eq_of_not_mem_range hnot] using hmem
    · rintro (⟨a, rfl, hmem⟩ | ⟨hnot, hmem⟩)
      · simpa [finDecode_finCode] using hmem
      · have hnot' : ω ∉ Set.range (@finCode α _) := by simpa [Set.mem_range] using hnot
        simpa [finDecode_eq_of_not_mem_range hnot'] using hmem
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.iUnion fun a => ?_
    exact (MeasurableSet.singleton (finCode a)).prod (hmeas a hs)
  · have hrange : MeasurableSet (Set.range (@finCode α _)) := by
      have : Set.range (@finCode α _) = ⋃ a : α, ({finCode a} : Set ℝ) := by
        ext x; simp [eq_comm]
      rw [this]
      exact MeasurableSet.iUnion fun a => MeasurableSet.singleton (finCode a)
    exact hrange.compl.prod (hmeas (Classical.arbitrary α) hs)

lemma finset_sum_dirac_apply_univ {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞) (a : ι → ℝ) :
    (∑ i ∈ s, c i • Measure.dirac (a i)) Set.univ = ∑ i ∈ s, c i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]
      simp [Measure.dirac_apply' _ MeasurableSet.univ]

lemma integrable_finset_sum_dirac {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞)
    (hc : ∀ i ∈ s, c i ≠ ⊤) (a : ι → ℝ) (h : ℝ → ℝ) :
    Integrable h (∑ i ∈ s, c i • Measure.dirac (a i)) := by
  induction s using Finset.induction_on with
  | empty =>
      simp [integrable_zero_measure]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hci : c i ≠ ⊤ := hc i (Finset.mem_insert_self i s)
      have hcs : ∀ j ∈ s, c j ≠ ⊤ := fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have hi_int : Integrable h (c i • Measure.dirac (a i)) :=
        (integrable_dirac (by simp)).smul_measure hci
      exact hi_int.add_measure (ih hcs)

lemma integral_finset_sum_dirac {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞)
    (hc : ∀ i ∈ s, c i ≠ ⊤) (a : ι → ℝ) (h : ℝ → ℝ) :
    ∫ x, h x ∂(∑ i ∈ s, c i • Measure.dirac (a i)) = ∑ i ∈ s, (c i).toReal * h (a i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hci : c i ≠ ⊤ := hc i (Finset.mem_insert_self i s)
      have hcs : ∀ j ∈ s, c j ≠ ⊤ := fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have hi_int : Integrable h (c i • Measure.dirac (a i)) :=
        (integrable_dirac (by simp)).smul_measure hci
      have hs_int : Integrable h (∑ j ∈ s, c j • Measure.dirac (a j)) :=
        integrable_finset_sum_dirac s c hcs a h
      rw [integral_add_measure hi_int hs_int, ih hcs, integral_smul_measure, integral_dirac]
      simp [smul_eq_mul]

/-- Construct a randomized adaptive strategy from a finite PMF over measurable pure adaptive
strategies. -/
noncomputable def atomicRandAdaptive {T : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (ν : PMF α) (gs : α → PureAdaptive T)
    (hmeas : ∀ a : α, ∀ t : Fin T, Measurable (gs a t)) : RandAdaptive T where
  μ := ∑ a : α, ν a • Measure.dirac (finCode a)
  isProb := by
    refine ⟨?_⟩
    rw [finset_sum_dirac_apply_univ]
    simpa [tsum_fintype] using ν.tsum_coe
  g := fun ω => gs (finDecode ω)
  meas := fun t => measurable_prod_finDecode (fun a h => gs a t h) (fun a => hmeas a t)

theorem expScoreAda_atomicRandAdaptive {T : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (F : RandForecaster T) (ν : PMF α) (gs : α → PureAdaptive T)
    (hmeas : ∀ a : α, ∀ t : Fin T, Measurable (gs a t)) :
    expScoreAda F (atomicRandAdaptive ν gs hmeas) =
      ∑ a : α, (ν a).toReal * ∫ ω_f, calScore (play (F.f ω_f) (gs a)) ∂F.μ := by
  unfold expScoreAda
  rw [integral_prod_symm _ (integrable_calScore_play_ada F (atomicRandAdaptive ν gs hmeas))]
  simp only [atomicRandAdaptive]
  rw [integral_finset_sum_dirac Finset.univ (fun a => ν a) (fun a _ => ν.apply_ne_top a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finDecode_finCode]

/-- Embed an oblivious law `ν : OblivLaw T` as a randomized adaptive strategy. -/
noncomputable def oblivToRandAdaptive {T : ℕ} (ν : OblivLaw T) : RandAdaptive T :=
  atomicRandAdaptive ν (fun y t _ => y t) (fun _ _ => measurable_const)

theorem expScoreAda_oblivToRandAdaptive {T : ℕ} (F : RandForecaster T) (ν : OblivLaw T) :
    expScoreAda F (oblivToRandAdaptive ν) = expScoreObliv F ν :=
  expScoreAda_atomicRandAdaptive F ν (fun y t _ => y t) (fun _ _ => measurable_const)

theorem V_o_le_V_a (T : ℕ) : V_o T ≤ V_a T := by
  unfold V_o V_a
  refine ciInf_mono (bddBelow_sup_expScoreObliv T) fun F => ?_
  refine ciSup_le fun ν => ?_
  rw [← expScoreAda_oblivToRandAdaptive F ν]
  exact le_ciSup (bddAbove_expScoreAda F) (oblivToRandAdaptive ν)

/-! ## 5. Oblivious lower-bound lifting from pure forecasters -/

theorem expScoreObliv_ge_of_pure {T : ℕ} (ν : OblivLaw T) (c : ℝ)
    (h : ∀ f : PureForecaster T,
      c ≤ ∑ y : Fin T → Bool, (ν y).toReal * calScore (play f (fun t _ => y t)))
    (F : RandForecaster T) :
    c ≤ expScoreObliv F ν := by
  unfold expScoreObliv
  have hsum :
      ∑ y : Fin T → Bool, (ν y).toReal * ∫ ω, calScore (play (F.f ω) (fun t _ => y t)) ∂F.μ =
        ∫ ω, (∑ y : Fin T → Bool, (ν y).toReal * calScore (play (F.f ω) (fun t _ => y t))) ∂F.μ := by
    have h1 :
        ∑ y : Fin T → Bool, (ν y).toReal * ∫ ω, calScore (play (F.f ω) (fun t _ => y t)) ∂F.μ =
          ∑ y : Fin T → Bool, ∫ ω, (ν y).toReal * calScore (play (F.f ω) (fun t _ => y t)) ∂F.μ := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul]
    rw [h1, integral_finset_sum_aux Finset.univ
      (fun y ω => (ν y).toReal * calScore (play (F.f ω) (fun t _ => y t)))
      (fun y _ => (integrable_calScore_play_obliv F y).const_mul (ν y).toReal)]
  rw [hsum]
  have hint :
      Integrable (fun ω => ∑ y : Fin T → Bool,
        (ν y).toReal * calScore (play (F.f ω) (fun t _ => y t))) F.μ := by
    refine integrable_finset_sum_aux Finset.univ
      (fun y ω => (ν y).toReal * calScore (play (F.f ω) (fun t _ => y t)))
      fun y _ => (integrable_calScore_play_obliv F y).const_mul (ν y).toReal
  have hmono :
      ∫ _ω, c ∂F.μ ≤
        ∫ ω, (∑ y : Fin T → Bool, (ν y).toReal * calScore (play (F.f ω) (fun t _ => y t))) ∂F.μ :=
    integral_mono (integrable_const c) hint fun ω => h (F.f ω)
  simpa using hmono

theorem obliv_pure_lower_lift {T : ℕ} (ν : OblivLaw T) (c : ℝ)
    (h : ∀ f : PureForecaster T,
      c ≤ ∑ y : Fin T → Bool, (ν y).toReal * calScore (play f (fun t _ => y t))) :
    c ≤ V_o T := by
  unfold V_o
  refine le_ciInf fun F => ?_
  exact le_trans (expScoreObliv_ge_of_pure ν c h F) (le_ciSup (bddAbove_expScoreObliv F) ν)

/-- Construct an `OblivLaw T` from real simplex weights on `Fin T → Bool`. -/
noncomputable def oblivLaw_of_weights {T : ℕ} (q : (Fin T → Bool) → ℝ)
    (hq : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : Fin T → Bool, q y = 1) : OblivLaw T :=
  ⟨fun y => ENNReal.ofReal (q y), by
    have hsum : ∑ y : Fin T → Bool, ENNReal.ofReal (q y) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hq y), hq_sum, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

lemma oblivLaw_of_weights_toReal {T : ℕ} (q : (Fin T → Bool) → ℝ)
    (hq : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : Fin T → Bool, q y = 1) (y : Fin T → Bool) :
    (oblivLaw_of_weights q hq hq_sum y).toReal = q y :=
  ENNReal.toReal_ofReal (hq y)

/-! ## 6. Measurability helpers for finite-grid pure forecasters -/

/-- A function of history that factors through a finite-valued measurable projection on `UnitI`
is measurable. -/
theorem measurable_history_of_factors_finite {k : ℕ} {α : Type*} [Fintype α]
    (proj : UnitI → α) (hproj : ∀ a : α, MeasurableSet (proj ⁻¹' {a}))
    (g : (Fin k → α × Bool) → UnitI) :
    Measurable (fun h : Fin k → UnitI × Bool => g (fun s => (proj (h s).1, (h s).2))) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hproj_meas : Measurable proj := by
    intro s _
    have hs : proj ⁻¹' s = ⋃ a ∈ s, proj ⁻¹' {a} := by
      ext x; simp
    rw [hs]
    exact MeasurableSet.biUnion (Set.to_countable s) fun a _ => hproj a
  have henc : Measurable (fun h : Fin k → UnitI × Bool => fun s : Fin k => (proj (h s).1, (h s).2)) := by
    refine Measurable.of_eval fun s => ?_
    exact (hproj_meas.comp (measurable_fst.comp (measurable_pi_apply s))).prodMk
      (measurable_snd.comp (measurable_pi_apply s))
  exact (measurable_of_countable g).comp henc

/-- Classify a report `x : UnitI` by membership in a finite grid `G_grid : Finset UnitI`. -/
noncomputable def toGridOpt (G_grid : Finset UnitI) (x : UnitI) : Option G_grid :=
  if h : x ∈ G_grid then some ⟨x, h⟩ else none

lemma measurableSet_toGridOpt_preimage (G_grid : Finset UnitI) (a : Option G_grid) :
    MeasurableSet (toGridOpt G_grid ⁻¹' {a}) := by
  cases a with
  | none =>
      have : toGridOpt G_grid ⁻¹' {none} = (G_grid : Set UnitI)ᶜ := by
        ext x
        simp [toGridOpt]
      rw [this]
      exact G_grid.measurableSet.compl
  | some v =>
      have : toGridOpt G_grid ⁻¹' {some v} = {(v : UnitI)} := by
        ext x
        by_cases hx : x ∈ G_grid
        · simp [toGridOpt, hx, Subtype.ext_iff]
        · simp only [Set.mem_preimage, Set.mem_singleton_iff, toGridOpt,
            dite_eq_right (fun h => absurd h hx), reduceCtorEq, false_iff]
          rintro rfl
          exact hx v.2
      rw [this]
      exact MeasurableSet.singleton (v : UnitI)

theorem measurable_history_of_grid {k : ℕ} (G_grid : Finset UnitI)
    (g : (Fin k → Option G_grid × Bool) → UnitI) :
    Measurable (fun h : Fin k → UnitI × Bool => g (fun s => (toGridOpt G_grid (h s).1, (h s).2))) :=
  measurable_history_of_factors_finite (toGridOpt G_grid)
    (measurableSet_toGridOpt_preimage G_grid) g

/-- Map a report `x : UnitI` to the first matching index in an indexed grid `grid : Fin M → UnitI`. -/
noncomputable def findGrid {M : ℕ} (grid : Fin M → UnitI) (x : UnitI) : Option (Fin M) :=
  if h : ∃ j : Fin M, grid j = x then
    some ((Finset.univ.filter fun j : Fin M => grid j = x).min'
      (by rcases h with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩))
  else none

lemma measurableSet_findGrid_preimage {M : ℕ} (grid : Fin M → UnitI) (a : Option (Fin M)) :
    MeasurableSet (findGrid grid ⁻¹' {a}) := by
  cases a with
  | none =>
      have : findGrid grid ⁻¹' {none} = (Finset.univ.image grid : Set UnitI)ᶜ := by
        ext x
        simp [findGrid]
      rw [this]
      exact (Finset.univ.image grid).measurableSet.compl
  | some j =>
      have : findGrid grid ⁻¹' {some j} ⊆ {grid j} := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
        unfold findGrid at hx
        split_ifs at hx with h
        · injection hx with hj
          have hmem := Finset.min'_mem (Finset.univ.filter fun i : Fin M => grid i = x)
            (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
          rw [hj] at hmem
          exact (Finset.mem_filter.mp hmem).2.symm
      exact (Set.Subsingleton.measurableSet (Set.subsingleton_singleton.anti this))

theorem measurable_history_of_fin_grid {k M : ℕ} (grid : Fin M → UnitI)
    (g : (Fin k → Option (Fin M) × Bool) → UnitI) :
    Measurable (fun h : Fin k → UnitI × Bool => g (fun s => (findGrid grid (h s).1, (h s).2))) :=
  measurable_history_of_factors_finite (findGrid grid)
    (measurableSet_findGrid_preimage grid) g

/-- Any forecaster step that depends only on past Nature bits is measurable. -/
theorem measurable_history_of_bits_only {k : ℕ} (g : (Fin k → Bool) → UnitI) :
    Measurable (fun h : Fin k → UnitI × Bool => g (fun s => (h s).2)) := by
  have henc : Measurable (fun h : Fin k → UnitI × Bool => fun s : Fin k => (h s).2) :=
    Measurable.of_eval fun s => measurable_snd.comp (measurable_pi_apply s)
  exact (measurable_of_countable g).comp henc

/-! ## 7. Finite mixture randomized forecaster, adaptive upper lift, and tail-probability lift -/

/-- Construct a `RandForecaster T` mixing finitely many measurable pure forecasters `fs : ι → PureForecaster T`
with simplex weights `w : ι → ℝ`. -/
noncomputable def finite_randForecaster_of_pmf {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t)) :
    RandForecaster T where
  μ := ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (finCode i)
  isProb := by
    refine ⟨?_⟩
    rw [finset_sum_dirac_apply_univ]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hw_sum, ENNReal.ofReal_one]
  f := fun ω => fs (finDecode ω)
  meas := fun t => measurable_prod_finDecode (fun i h => fs i t h) (fun i => hmeas i t)

lemma play_fixed_forecaster_measurable {T : ℕ} (f : PureForecaster T)
    (hf : ∀ t : Fin T, Measurable (f t)) (G : RandAdaptive T) :
    Measurable (fun ω_g : ℝ => play f (G.g ω_g)) := by
  let Fconst : RandForecaster T :=
    { μ := Measure.dirac 0
      isProb := Measure.dirac.isProbabilityMeasure
      f := fun _ => f
      meas := fun t => (hf t).comp measurable_snd }
  have h := play_measurable Fconst G
  exact h.comp ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)

lemma integrable_calScore_play_fixed {T : ℕ} (f : PureForecaster T)
    (hf : ∀ t : Fin T, Measurable (f t)) (G : RandAdaptive T) :
    Integrable (fun ω_g : ℝ => calScore (play f (G.g ω_g))) G.μ := by
  refine Integrable.of_bound
    (calScore_measurable.comp (play_fixed_forecaster_measurable f hf G)).aestronglyMeasurable
    (T : ℝ) ?_
  refine Filter.Eventually.of_forall fun _ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (calScore_nonneg _)]
  exact calScore_le_T _

theorem expScoreAda_finite_randForecaster_sum {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    (G : RandAdaptive T) :
    expScoreAda (finite_randForecaster_of_pmf w hw hw_sum fs hmeas) G =
      ∑ i : ι, w i * ∫ ω_g, calScore (play (fs i) (G.g ω_g)) ∂G.μ := by
  let F := finite_randForecaster_of_pmf w hw hw_sum fs hmeas
  change ∫ p, calScore (play (F.f p.1) (G.g p.2)) ∂(F.μ.prod G.μ) = _
  rw [integral_prod _ (integrable_calScore_play_ada F G)]
  simp only [F, finite_randForecaster_of_pmf]
  rw [integral_finset_sum_dirac Finset.univ (fun i => ENNReal.ofReal (w i))
    (fun i _ => ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_ofReal (hw i), finDecode_finCode]

theorem expScoreAda_finite_randForecaster {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    (G : RandAdaptive T) :
    expScoreAda (finite_randForecaster_of_pmf w hw hw_sum fs hmeas) G =
      ∫ ω_g, (∑ i : ι, w i * calScore (play (fs i) (G.g ω_g))) ∂G.μ := by
  rw [expScoreAda_finite_randForecaster_sum w hw hw_sum fs hmeas G]
  have h1 :
      ∑ i : ι, w i * ∫ ω_g, calScore (play (fs i) (G.g ω_g)) ∂G.μ =
        ∑ i : ι, ∫ ω_g, w i * calScore (play (fs i) (G.g ω_g)) ∂G.μ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  rw [h1, integral_finset_sum_aux Finset.univ
    (fun i ω_g => w i * calScore (play (fs i) (G.g ω_g)))
    (fun i _ => (integrable_calScore_play_fixed (fs i) (hmeas i) G).const_mul (w i))]

theorem expScoreAda_finite_le {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    (Θ : ℝ)
    (hbound : ∀ g : PureAdaptive T, ∑ i : ι, w i * calScore (play (fs i) g) ≤ Θ)
    (G : RandAdaptive T) :
    expScoreAda (finite_randForecaster_of_pmf w hw hw_sum fs hmeas) G ≤ Θ := by
  rw [expScoreAda_finite_randForecaster w hw hw_sum fs hmeas G]
  have hint :
      Integrable (fun ω_g => ∑ i : ι, w i * calScore (play (fs i) (G.g ω_g))) G.μ := by
    refine integrable_finset_sum_aux Finset.univ
      (fun i ω_g => w i * calScore (play (fs i) (G.g ω_g)))
      fun i _ => (integrable_calScore_play_fixed (fs i) (hmeas i) G).const_mul (w i)
  have hle :
      ∫ ω_g, (∑ i : ι, w i * calScore (play (fs i) (G.g ω_g))) ∂G.μ ≤
        ∫ _ω_g, Θ ∂G.μ :=
    integral_mono hint (integrable_const Θ) fun ω_g => hbound (G.g ω_g)
  simpa using hle

theorem ada_finite_upper_lift {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    (Θ : ℝ)
    (hbound : ∀ g : PureAdaptive T, ∑ i : ι, w i * calScore (play (fs i) g) ≤ Θ) :
    V_a T ≤ Θ := by
  unfold V_a
  refine le_trans (ciInf_le (bddBelow_sup_expScoreAda T)
    (finite_randForecaster_of_pmf w hw hw_sum fs hmeas)) ?_
  exact ciSup_le fun G => expScoreAda_finite_le w hw hw_sum fs hmeas Θ hbound G

/-- Exact event probability formula for a finite-mixture randomized forecaster against any
randomized adaptive Nature. -/
theorem prob_event_finite_randForecaster {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    {P : (Fin T → UnitI × Bool) → Prop} (hP : MeasurableSet {traj | P traj})
    (G : RandAdaptive T) :
    ((finite_randForecaster_of_pmf w hw hw_sum fs hmeas).μ.prod G.μ
      {p : ℝ × ℝ | P (play ((finite_randForecaster_of_pmf w hw hw_sum fs hmeas).f p.1) (G.g p.2))}).toReal =
      ∫ ω_g, (∑ i : ι, if P (play (fs i) (G.g ω_g)) then w i else 0) ∂G.μ := by
  let F := finite_randForecaster_of_pmf w hw hw_sum fs hmeas
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | P (play (F.f p.1) (G.g p.2))}
  have hA : MeasurableSet A := hP.preimage (play_measurable F G)
  have hA_int : Integrable (A.indicator (1 : ℝ × ℝ → ℝ)) (F.μ.prod G.μ) :=
    (integrable_const (1 : ℝ)).indicator hA
  have hprob_eq : ((F.μ.prod G.μ) A).toReal = ∫ p, A.indicator (1 : ℝ × ℝ → ℝ) p ∂(F.μ.prod G.μ) := by
    simpa [Measure.real_def] using (integral_indicator_one (μ := F.μ.prod G.μ) hA).symm
  rw [show ((F.μ.prod G.μ) {p | P (play (F.f p.1) (G.g p.2))}).toReal = ((F.μ.prod G.μ) A).toReal from rfl]
  rw [hprob_eq, integral_prod _ hA_int]
  change ∫ ω_f, (∫ ω_g, A.indicator (1 : ℝ × ℝ → ℝ) (ω_f, ω_g) ∂G.μ)
      ∂(∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (finCode i)) = _
  rw [integral_finset_sum_dirac Finset.univ (fun i => ENNReal.ofReal (w i))
    (fun i _ => ENNReal.ofReal_ne_top)]
  have hterm : ∀ i : ι,
      (ENNReal.ofReal (w i)).toReal *
          ∫ ω_g, A.indicator (1 : ℝ × ℝ → ℝ) (finCode i, ω_g) ∂G.μ =
        ∫ ω_g, (if P (play (fs i) (G.g ω_g)) then w i else 0) ∂G.μ := by
    intro i
    rw [ENNReal.toReal_ofReal (hw i), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω_g => ?_)
    by_cases hp : P (play (fs i) (G.g ω_g))
    · have hmem : (finCode i, ω_g) ∈ A := by
        change P (play (fs (finDecode (finCode i))) (G.g ω_g))
        simpa [finDecode_finCode] using hp
      simp [Set.indicator_of_mem hmem, hp]
    · have hnot : (finCode i, ω_g) ∉ A := by
        change ¬ P (play (fs (finDecode (finCode i))) (G.g ω_g))
        simpa [finDecode_finCode] using hp
      simp [Set.indicator_of_notMem hnot, hp]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  symm
  refine integral_finset_sum_aux Finset.univ
    (fun i ω_g => if P (play (fs i) (G.g ω_g)) then w i else 0) fun i _ => ?_
  have hAi : MeasurableSet {ω_g : ℝ | P (play (fs i) (G.g ω_g))} :=
    hP.preimage (play_fixed_forecaster_measurable (fs i) (hmeas i) G)
  have heq_ind :
      (fun ω_g : ℝ => if P (play (fs i) (G.g ω_g)) then w i else 0) =
        {ω_g : ℝ | P (play (fs i) (G.g ω_g))}.indicator (fun _ => w i) := by
    funext ω_g
    by_cases hp : P (play (fs i) (G.g ω_g)) <;> simp [hp]
  rw [heq_ind]
  exact (integrable_const (w i)).indicator hAi

/-- Tail-probability upper bound lifting: if against every pure adaptive strategy `g`,
the mixture places total weight at most `δ` on strategies with `Θ < calScore`, then against
every randomized adaptive `G`, the joint probability of `Θ < calScore` is at most `δ`. -/
theorem ada_finite_tail_upper_lift {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    (Θ δ : ℝ)
    (htail : ∀ g : PureAdaptive T,
      (∑ i : ι, if Θ < calScore (play (fs i) g) then w i else 0) ≤ δ)
    (G : RandAdaptive T) :
    ((finite_randForecaster_of_pmf w hw hw_sum fs hmeas).μ.prod G.μ
      {p : ℝ × ℝ | Θ < calScore (play ((finite_randForecaster_of_pmf w hw hw_sum fs hmeas).f p.1) (G.g p.2))}).toReal ≤ δ := by
  have hP : MeasurableSet {traj : Fin T → UnitI × Bool | Θ < calScore traj} :=
    measurableSet_Ioi.preimage calScore_measurable
  rw [prob_event_finite_randForecaster w hw hw_sum fs hmeas hP G]
  have hint :
      Integrable (fun ω_g => ∑ i : ι, if Θ < calScore (play (fs i) (G.g ω_g)) then w i else 0) G.μ := by
    refine integrable_finset_sum_aux Finset.univ
      (fun i ω_g => if Θ < calScore (play (fs i) (G.g ω_g)) then w i else 0) fun i _ => ?_
    have hAi : MeasurableSet {ω_g : ℝ | Θ < calScore (play (fs i) (G.g ω_g))} :=
      hP.preimage (play_fixed_forecaster_measurable (fs i) (hmeas i) G)
    have heq_ind :
        (fun ω_g : ℝ => if Θ < calScore (play (fs i) (G.g ω_g)) then w i else 0) =
          {ω_g : ℝ | Θ < calScore (play (fs i) (G.g ω_g))}.indicator (fun _ => w i) := by
      funext ω_g
      by_cases hp : Θ < calScore (play (fs i) (G.g ω_g)) <;> simp [hp]
    rw [heq_ind]
    exact (integrable_const (w i)).indicator hAi
  have hle :
      ∫ ω_g, (∑ i : ι, if Θ < calScore (play (fs i) (G.g ω_g)) then w i else 0) ∂G.μ ≤
        ∫ _ω_g, δ ∂G.μ :=
    integral_mono hint (integrable_const δ) fun ω_g => htail (G.g ω_g)
  simpa using hle

theorem ada_finite_tail_upper_lift_ennreal {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    (Θ δ : ℝ)
    (htail : ∀ g : PureAdaptive T,
      (∑ i : ι, if Θ < calScore (play (fs i) g) then w i else 0) ≤ δ)
    (G : RandAdaptive T) :
    (finite_randForecaster_of_pmf w hw hw_sum fs hmeas).μ.prod G.μ
      {p : ℝ × ℝ | Θ < calScore (play ((finite_randForecaster_of_pmf w hw hw_sum fs hmeas).f p.1) (G.g p.2))} ≤
      ENNReal.ofReal δ := by
  let F := finite_randForecaster_of_pmf w hw hw_sum fs hmeas
  have hreal := ada_finite_tail_upper_lift w hw hw_sum fs hmeas Θ δ htail G
  have hne : (F.μ.prod G.μ) {p : ℝ × ℝ | Θ < calScore (play (F.f p.1) (G.g p.2))} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hreal

theorem ada_finite_prob_le_lift {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    (Θ δ : ℝ)
    (htail : ∀ g : PureAdaptive T,
      (∑ i : ι, if Θ < calScore (play (fs i) g) then w i else 0) ≤ δ)
    (G : RandAdaptive T) :
    1 - δ ≤
      ((finite_randForecaster_of_pmf w hw hw_sum fs hmeas).μ.prod G.μ
        {p : ℝ × ℝ | calScore (play ((finite_randForecaster_of_pmf w hw hw_sum fs hmeas).f p.1) (G.g p.2)) ≤ Θ}).toReal := by
  have hP : MeasurableSet {traj : Fin T → UnitI × Bool | calScore traj ≤ Θ} :=
    measurableSet_Iic.preimage calScore_measurable
  have hle_good : ∀ g : PureAdaptive T,
      1 - δ ≤ ∑ i : ι, if calScore (play (fs i) g) ≤ Θ then w i else 0 := by
    intro g
    have hsplit :
        (∑ i : ι, if calScore (play (fs i) g) ≤ Θ then w i else 0) +
          (∑ i : ι, if Θ < calScore (play (fs i) g) then w i else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : ι,
          (if calScore (play (fs i) g) ≤ Θ then w i else 0) +
            (if Θ < calScore (play (fs i) g) then w i else 0) = w i := by
        intro i
        by_cases h : calScore (play (fs i) g) ≤ Θ
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      simp_rw [this]
      exact hw_sum
    linarith [htail g]
  rw [prob_event_finite_randForecaster w hw hw_sum fs hmeas hP G]
  have hint :
      Integrable (fun ω_g => ∑ i : ι, if calScore (play (fs i) (G.g ω_g)) ≤ Θ then w i else 0) G.μ := by
    refine integrable_finset_sum_aux Finset.univ
      (fun i ω_g => if calScore (play (fs i) (G.g ω_g)) ≤ Θ then w i else 0) fun i _ => ?_
    have hAi : MeasurableSet {ω_g : ℝ | calScore (play (fs i) (G.g ω_g)) ≤ Θ} :=
      hP.preimage (play_fixed_forecaster_measurable (fs i) (hmeas i) G)
    have heq_ind :
        (fun ω_g : ℝ => if calScore (play (fs i) (G.g ω_g)) ≤ Θ then w i else 0) =
          {ω_g : ℝ | calScore (play (fs i) (G.g ω_g)) ≤ Θ}.indicator (fun _ => w i) := by
      funext ω_g
      by_cases hp : calScore (play (fs i) (G.g ω_g)) ≤ Θ <;> simp [hp]
    rw [heq_ind]
    exact (integrable_const (w i)).indicator hAi
  have hmono :
      ∫ _ω_g, (1 - δ) ∂G.μ ≤
        ∫ ω_g, (∑ i : ι, if calScore (play (fs i) (G.g ω_g)) ≤ Θ then w i else 0) ∂G.μ :=
    integral_mono (integrable_const (1 - δ)) hint fun ω_g => hle_good (G.g ω_g)
  simpa using hmono

theorem ada_finite_prob_le_lift_ennreal {T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (fs : ι → PureForecaster T) (hmeas : ∀ i : ι, ∀ t : Fin T, Measurable (fs i t))
    (Θ δ : ℝ)
    (htail : ∀ g : PureAdaptive T,
      (∑ i : ι, if Θ < calScore (play (fs i) g) then w i else 0) ≤ δ)
    (G : RandAdaptive T) :
    ENNReal.ofReal (1 - δ) ≤
      (finite_randForecaster_of_pmf w hw hw_sum fs hmeas).μ.prod G.μ
        {p : ℝ × ℝ | calScore (play ((finite_randForecaster_of_pmf w hw hw_sum fs hmeas).f p.1) (G.g p.2)) ≤ Θ} := by
  let F := finite_randForecaster_of_pmf w hw hw_sum fs hmeas
  have hreal := ada_finite_prob_le_lift w hw hw_sum fs hmeas Θ δ htail G
  have hne : (F.μ.prod G.μ) {p : ℝ × ℝ | calScore (play (F.f p.1) (G.g p.2)) ≤ Θ} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hreal

end CalibLean
