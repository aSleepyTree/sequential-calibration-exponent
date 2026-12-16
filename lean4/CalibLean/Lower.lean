import CalibLean.Defs
import CalibLean.WordBase
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Oblivious Lower Bound Transfer (`L1`–`L4`)

Self-contained finite-sum formalization of:
1. `L1` (`dyadic_band_filtering`): Dyadic band filtering of a word law.
2. `L2` (Eq. 15): Batched Bernoulli latent space, `H_t`-conditional finite-sum accounting
   for `a_t`, `d_t`, `α_t`, and sign balance on `B_{t+1}`.
3. `L3`: Huber-like convex potential `huberH`, `potF`, upper bound, within-date gain,
   and between-date nonnegativity.
4. `L4` (`oblivious_lower_transfer_pure`): Oblivious lower bound transfer (Eq. 14).
-/

open scoped Classical BigOperators

namespace CalibLean

/-! ## Section 1: Dyadic Band Filtering (`L1`) -/

section DyadicFiltering

lemma prefix_eq_take {α : Type*} {p l : List α} (h : p <+: l) : p = l.take p.length := by
  rcases h with ⟨s, rfl⟩
  simp

lemma prefMass_nonneg {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : 0 ≤ prefMass P h :=
  Finset.sum_nonneg fun w _ => P.nonneg w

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

lemma card_nePrefix_eq_length {n m : ℕ} (w : Word n m) :
    (Finset.univ.filter (fun h : NeWord n m => h.1 <+: w.1)).card = w.1.length := by
  let S := Finset.univ.filter (fun h : NeWord n m => h.1 <+: w.1)
  have hbij : S.card = (Finset.range w.1.length).card := by
    refine Finset.card_bij (fun h _ => h.1.length - 1) ?_ ?_ ?_
    · intro h hh
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      have hlen : h.1.length ≤ w.1.length := hh.length_le
      have h1 : 1 ≤ h.1.length := h.2.1
      simp only [Finset.mem_range]
      omega
    · intro h1 hh1 h2 hh2 heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hh1 hh2
      have hlen_eq : h1.1.length = h2.1.length := by
        have := h1.2.1; have := h2.2.1; omega
      apply Subtype.ext
      rw [prefix_eq_take hh1, prefix_eq_take hh2, hlen_eq]
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hle : k + 1 ≤ w.1.length := hk
      let h : NeWord n m := ⟨w.1.take (k + 1), by
        rw [List.length_take_of_le hle]; omega, by
        rw [List.length_take_of_le hle]; exact le_trans hle w.2⟩
      refine ⟨h, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h]
        exact List.take_prefix (k + 1) w.1
      · simp only [h, List.length_take_of_le hle]
        omega
  simpa using hbij

lemma sum_prefMass_eq_meanLen {n m : ℕ} (P : WordLaw n m) :
    ∑ h : NeWord n m, prefMass P h = meanLen P := by
  unfold prefMass meanLen
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_nePrefix_eq_length]

lemma meanLen_le_m {n m : ℕ} (P : WordLaw n m) : meanLen P ≤ (m : ℝ) := by
  calc
    meanLen P = ∑ w : Word n m, P.prob w * (w.1.length : ℝ) := rfl
    _ ≤ ∑ w : Word n m, P.prob w * (m : ℝ) := by
      refine Finset.sum_le_sum fun w _ => ?_
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w.2) (P.nonneg w)
    _ = (∑ w : Word n m, P.prob w) * (m : ℝ) := by rw [Finset.sum_mul]
    _ = (m : ℝ) := by rw [P.sum_eq_one, one_mul]

lemma strictCount_le_meanLen {n m : ℕ} (P : WordLaw n m) : strictCount P ≤ meanLen P := by
  rw [← sum_prefMass_eq_meanLen]
  refine Finset.sum_le_sum fun h _ => ?_
  exact le_trans (min_le_left _ _) (rMass_le_prefMass P h)

lemma strictCount_le_m {n m : ℕ} (P : WordLaw n m) : strictCount P ≤ (m : ℝ) :=
  le_trans (strictCount_le_meanLen P) (meanLen_le_m P)

/-- Retain letters of `rest` whose accumulated prefix `pref ++ rest.take (i+1)` lies in `S`. -/
def retainAux {n m : ℕ} (S : Finset (NeWord n m)) :
    (pref : List (Fin n)) → (rest : List (Fin n)) → pref.length + rest.length ≤ m → List (Fin n)
  | _, [], _ => []
  | pref, x :: xs, hlen =>
    let pref' := pref ++ [x]
    have h1 : 1 ≤ pref'.length := by simp [pref']
    have h2 : pref'.length ≤ m := by
      simp only [pref', List.length_append, List.length_singleton]
      simp only [List.length_cons] at hlen; omega
    have hlen' : pref'.length + xs.length ≤ m := by
      simp only [pref', List.length_append, List.length_singleton]
      simp only [List.length_cons] at hlen; omega
    if (⟨pref', h1, h2⟩ : NeWord n m) ∈ S then
      x :: retainAux S pref' xs hlen'
    else
      retainAux S pref' xs hlen'

lemma retainAux_length_le {n m : ℕ} (S : Finset (NeWord n m))
    (pref rest : List (Fin n)) (hlen : pref.length + rest.length ≤ m) :
    (retainAux S pref rest hlen).length ≤ rest.length := by
  induction rest generalizing pref with
  | nil => simp [retainAux]
  | cons x xs ih =>
    simp only [retainAux]
    split_ifs
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih (pref ++ [x]) _)
    · exact Nat.le_succ_of_le (ih (pref ++ [x]) _)

lemma retainAux_append {n m : ℕ} (S : Finset (NeWord n m))
    (pref u v : List (Fin n)) (hlen : pref.length + (u ++ v).length ≤ m) :
    retainAux S pref (u ++ v) hlen =
      retainAux S pref u (by simp only [List.length_append] at hlen; omega) ++
        retainAux S (pref ++ u) v (by simp only [List.length_append] at hlen ⊢; omega) := by
  induction u generalizing pref with
  | nil => simp [retainAux]
  | cons x xs ih =>
    simp only [List.cons_append, retainAux]
    have h1 : (pref ++ [x]) ++ xs = pref ++ x :: xs := by simp [List.append_assoc]
    have hlen_next : (pref ++ [x]).length + (xs ++ v).length ≤ m := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
    split_ifs
    · simp only [List.cons_append, List.cons.injEq, true_and]
      simpa [h1] using ih (pref ++ [x]) hlen_next
    · simpa [h1] using ih (pref ++ [x]) hlen_next

lemma retainAux_nil_append {n m : ℕ} (S : Finset (NeWord n m))
    (u v : List (Fin n)) (hlen : (u ++ v).length ≤ m) :
    retainAux S [] (u ++ v) (by simpa using hlen) =
      retainAux S [] u (by simp only [List.length_nil, zero_add]; simp only [List.length_append] at hlen; omega) ++
        retainAux S u v (by simpa [List.length_append] using hlen) := by
  simpa using retainAux_append S [] u v (by simpa using hlen)

lemma mem_retainAux_imp_mem {n m : ℕ} (S : Finset (NeWord n m))
    (pref rest : List (Fin n)) (hlen : pref.length + rest.length ≤ m) {x : Fin n}
    (hx : x ∈ retainAux S pref rest hlen) : x ∈ rest := by
  induction rest generalizing pref with
  | nil => simp [retainAux] at hx
  | cons y ys ih =>
    simp only [retainAux] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih (pref ++ [y]) _ hmem)
    · exact List.mem_cons_of_mem y (ih (pref ++ [y]) _ hx)

lemma retainAux_singleton_mem {n m : ℕ} (S : Finset (NeWord n m))
    (pref : List (Fin n)) (x : Fin n) (hlen : pref.length + [x].length ≤ m)
    (hmem : (⟨pref ++ [x], by simp, by
      simp only [List.length_append, List.length_singleton] at hlen ⊢; omega⟩ : NeWord n m) ∈ S) :
    retainAux S pref [x] hlen = [x] := by
  simp [retainAux, hmem]

lemma retainAux_singleton_not_mem {n m : ℕ} (S : Finset (NeWord n m))
    (pref : List (Fin n)) (x : Fin n) (hlen : pref.length + [x].length ≤ m)
    (hmem : (⟨pref ++ [x], by simp, by
      simp only [List.length_append, List.length_singleton] at hlen ⊢; omega⟩ : NeWord n m) ∉ S) :
    retainAux S pref [x] hlen = [] := by
  simp [retainAux, hmem]

def retainWord {n m : ℕ} (S : Finset (NeWord n m)) (w : Word n m) : Word n m :=
  ⟨retainAux S [] w.1 (by simpa using w.2),
    le_trans (retainAux_length_le S [] w.1 (by simpa using w.2)) w.2⟩

lemma retainAux_length_eq_card {n m : ℕ} (S : Finset (NeWord n m))
    (pref rest : List (Fin n)) (hlen : pref.length + rest.length ≤ m) :
    (retainAux S pref rest hlen).length =
      (Finset.univ.filter (fun h : NeWord n m =>
        h.1 <+: pref ++ rest ∧ pref.length < h.1.length ∧ h ∈ S)).card := by
  induction rest generalizing pref with
  | nil =>
    simp only [retainAux, List.length_nil, List.append_nil]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h _ ⟨hp, hgt, _⟩
    exact absurd hp.length_le (not_le_of_gt hgt)
  | cons x xs ih =>
    have hpref_assoc : pref ++ x :: xs = (pref ++ [x]) ++ xs := by simp [List.append_assoc]
    have hsplit :
        Finset.univ.filter (fun h : NeWord n m =>
          h.1 <+: pref ++ x :: xs ∧ pref.length < h.1.length ∧ h ∈ S) =
        (Finset.univ.filter (fun h : NeWord n m =>
          h.1 = pref ++ [x] ∧ h ∈ S)) ∪
        (Finset.univ.filter (fun h : NeWord n m =>
          h.1 <+: (pref ++ [x]) ++ xs ∧ (pref ++ [x]).length < h.1.length ∧ h ∈ S)) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        List.length_append, List.length_singleton, hpref_assoc]
      constructor
      · rintro ⟨hp, hgt, hS⟩
        by_cases heq : h.1.length = pref.length + 1
        · left
          refine ⟨?_, hS⟩
          have htake := prefix_eq_take hp
          have htake2 : ((pref ++ [x]) ++ xs).take (pref.length + 1) = pref ++ [x] := by
            have hl : (pref ++ [x]).length = pref.length + 1 := by simp
            rw [← hl, List.take_left]
          rw [htake, heq, htake2]
        · right
          exact ⟨hp, by omega, hS⟩
      · rintro (⟨heq, hS⟩ | ⟨hp, hgt, hS⟩)
        · refine ⟨?_, ?_, hS⟩
          · rw [heq]; exact List.prefix_append (pref ++ [x]) xs
          · rw [heq]; simp
        · exact ⟨hp, by omega, hS⟩
    have hdisj : Disjoint
        (Finset.univ.filter (fun h : NeWord n m => h.1 = pref ++ [x] ∧ h ∈ S))
        (Finset.univ.filter (fun h : NeWord n m =>
          h.1 <+: (pref ++ [x]) ++ xs ∧ (pref ++ [x]).length < h.1.length ∧ h ∈ S)) := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.1] at h2
      exact lt_irrefl _ h2.2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hpx_le : (pref ++ [x]).length ≤ m := by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hlen; omega
    let h0 : NeWord n m := ⟨pref ++ [x], by simp, hpx_le⟩
    have hcard0 : (Finset.univ.filter (fun h : NeWord n m => h.1 = pref ++ [x] ∧ h ∈ S)).card =
        if h0 ∈ S then 1 else 0 := by
      split_ifs with hm0
      · rw [Finset.card_eq_one]
        refine ⟨h0, ?_⟩
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h0]
        constructor
        · rintro ⟨heq, _⟩; exact Subtype.ext heq
        · rintro rfl; exact ⟨rfl, hm0⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro h _ ⟨heq, hS⟩
        have : h = h0 := Subtype.ext heq
        exact hm0 (this ▸ hS)
    have hlen_next : (pref ++ [x]).length + xs.length ≤ m := by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hlen; omega
    rw [hcard0, ← ih (pref ++ [x]) hlen_next]
    simp only [retainAux]
    split_ifs with hm0
    · simp only [List.length_cons]; omega
    · simp

lemma retainWord_length_eq_card {n m : ℕ} (S : Finset (NeWord n m)) (w : Word n m) :
    (retainWord S w).1.length =
      (Finset.univ.filter (fun h : NeWord n m => h.1 <+: w.1 ∧ h ∈ S)).card := by
  have h := retainAux_length_eq_card S [] w.1 (by simpa using w.2)
  rw [show (retainWord S w).1 = retainAux S [] w.1 (by simpa using w.2) from rfl, h]
  congr 1
  ext h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append, List.length_nil]
  constructor
  · rintro ⟨hp, _, hS⟩; exact ⟨hp, hS⟩
  · rintro ⟨hp, hS⟩; exact ⟨hp, Nat.lt_of_lt_of_le Nat.zero_lt_one h1.2.1, hS⟩

noncomputable def retainLaw {n m : ℕ} (S : Finset (NeWord n m)) (P : WordLaw n m) : WordLaw n m where
  prob v := ∑ w ∈ Finset.univ.filter (fun w : Word n m => retainWord S w = v), P.prob w
  nonneg v := Finset.sum_nonneg fun w _ => P.nonneg w
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Word n m)))
      (t := (Finset.univ : Finset (Word n m))) (g := retainWord S)
      (fun _ _ => Finset.mem_univ _) (f := P.prob)
    exact h.trans P.sum_eq_one

lemma meanLen_retainLaw {n m : ℕ} (S : Finset (NeWord n m)) (P : WordLaw n m) :
    meanLen (retainLaw S P) = ∑ h ∈ S, prefMass P h := by
  unfold meanLen retainLaw
  have h1 : ∑ v : Word n m,
      (∑ w ∈ Finset.univ.filter (fun w : Word n m => retainWord S w = v), P.prob w) * (v.1.length : ℝ) =
      ∑ w : Word n m, P.prob w * ((retainWord S w).1.length : ℝ) := by
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := retainWord S) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (f := fun w => P.prob w * ((retainWord S w).1.length : ℝ))]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [hw]
  rw [h1]
  simp_rw [retainWord_length_eq_card]
  unfold prefMass
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  congr 1
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

lemma length_take_le_m {n m : ℕ} (w : Word n m) (k : ℕ) : (w.1.take k).length ≤ m := by
  rw [List.length_take]
  exact le_trans (min_le_right _ _) w.2

/-- Existence of a canonical retained preimage prefix in `S`. -/
lemma exists_retained_preimage {n m : ℕ} (S : Finset (NeWord n m))
    (w : Word n m) (h' : NeWord n m) (hpref : h'.1 <+: (retainWord S w).1) :
    ∃ h : NeWord n m, h ∈ S ∧ (retainWord S ⟨h.1, h.2.2⟩).1 = h'.1 ∧ h.1 <+: w.1 := by
  have hex : ∃ k, k ≤ w.1.length ∧
      h'.1 <+: retainAux S [] (w.1.take k) (by simpa using length_take_le_m w k) :=
    ⟨w.1.length, le_rfl, by simpa [retainWord, List.take_length] using hpref⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_le : k ≤ w.1.length := hk_spec.1
  have hk_pref : h'.1 <+: retainAux S [] (w.1.take k) (by simpa using length_take_le_m w k) :=
    hk_spec.2
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have h0 : h'.1 <+: retainAux S [] (w.1.take 0) (by simpa using length_take_le_m w 0) := by
      simpa [hk0'] using hk_pref
    simp [retainAux] at h0
    have := h'.2.1
    rw [h0] at this
    simp at this
  have hk_min : ¬ (h'.1 <+: retainAux S [] (w.1.take (k - 1))
      (by simpa using length_take_le_m w (k - 1))) := by
    have := Nat.find_min hex (m := k - 1) (by omega)
    intro hcontra
    exact this ⟨by omega, hcontra⟩
  have htake_split : w.1.take k = w.1.take (k - 1) ++ [w.1[k - 1]'(by omega)] := by
    have hk1 : k = k - 1 + 1 := by omega
    have hlt : k - 1 < w.1.length := by omega
    conv_lhs => rw [hk1]
    exact List.take_succ_eq_append_getElem hlt
  have hlen_sing : (w.1.take (k - 1)).length + [w.1[k - 1]'(by omega)].length ≤ m := by
    rw [List.length_take_of_le (by omega), List.length_singleton]
    have := w.2; omega
  have hret_split :
      retainAux S [] (w.1.take k) (by simpa using length_take_le_m w k) =
      retainAux S [] (w.1.take (k - 1)) (by simpa using length_take_le_m w (k - 1)) ++
      retainAux S (w.1.take (k - 1)) [w.1[k - 1]'(by omega)] hlen_sing := by
    have h'1 := retainAux_nil_append S (w.1.take (k - 1)) [w.1[k - 1]'(by omega)]
      (by rw [← htake_split]; exact length_take_le_m w k)
    simpa [htake_split] using h'1
  let h : NeWord n m := ⟨w.1.take k, by
    rw [List.length_take_of_le hk_le]; omega, length_take_le_m w k⟩
  let h_app : NeWord n m := ⟨w.1.take (k - 1) ++ [w.1[k - 1]'(by omega)],
    by simp only [List.length_append, List.length_singleton]; omega,
    by rw [List.length_append]; exact hlen_sing⟩
  have hh_eq : h_app = h := Subtype.ext htake_split.symm
  have h_in_S : h ∈ S := by
    by_contra hnot
    have hnot' : h_app ∉ S := hh_eq.symm ▸ hnot
    have hnil := retainAux_singleton_not_mem S (w.1.take (k - 1)) (w.1[k - 1]'(by omega))
      hlen_sing hnot'
    rw [hret_split, hnil, List.append_nil] at hk_pref
    exact hk_min hk_pref
  have hmem' : h_app ∈ S := hh_eq.symm ▸ h_in_S
  have hsing := retainAux_singleton_mem S (w.1.take (k - 1)) (w.1[k - 1]'(by omega)) hlen_sing hmem'
  rw [hret_split, hsing] at hk_pref
  have heq : retainAux S [] (w.1.take k) (by simpa using length_take_le_m w k) = h'.1 := by
    rw [hret_split, hsing]
    rcases hk_pref with ⟨s, hs⟩
    cases s with
    | nil => simpa using hs.symm
    | cons a as =>
      exfalso
      have hlen_le : h'.1.length ≤
          (retainAux S [] (w.1.take (k - 1)) (by simpa using length_take_le_m w (k - 1))).length := by
        have hlen := congrArg List.length hs
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      have hp_prev : h'.1 <+: retainAux S [] (w.1.take (k - 1))
          (by simpa using length_take_le_m w (k - 1)) := by
        have htake_l : (h'.1 ++ a :: as).take h'.1.length = h'.1 := List.take_left
        rw [hs, List.take_append_of_le_length hlen_le] at htake_l
        rw [← htake_l]
        exact List.take_prefix _ _
      exact hk_min hp_prev
  exact ⟨h, h_in_S, heq, List.take_prefix k w.1⟩

lemma retainWord_strict_prefix_length_lt {n m : ℕ} (S : Finset (NeWord n m))
    {h1 h2 : NeWord n m} (h2S : h2 ∈ S) (hpref : h1.1 <+: h2.1) (hlt : h1.1.length < h2.1.length) :
    (retainWord S ⟨h1.1, h1.2.2⟩).1.length < (retainWord S ⟨h2.1, h2.2.2⟩).1.length := by
  rcases hpref with ⟨s, hs⟩
  have hs_ne : s ≠ [] := by
    intro h0; subst h0; simp only [List.append_nil] at hs; rw [hs] at hlt; exact lt_irrefl _ hlt
  have h2_split : h2.1 = (h1.1 ++ s.dropLast) ++ [s.getLast hs_ne] := by
    rw [List.append_assoc, List.dropLast_append_getLast hs_ne, hs]
  have hlen_sing : (h1.1 ++ s.dropLast).length + [s.getLast hs_ne].length ≤ m := by
    have hlen_eq := congrArg List.length h2_split
    simp only [List.length_append, List.length_singleton] at hlen_eq ⊢
    have := h2.2.2; omega
  have hret := retainAux_nil_append S (h1.1 ++ s.dropLast) [s.getLast hs_ne] (by
    rw [← h2_split]; exact h2.2.2)
  let h2_app : NeWord n m := ⟨(h1.1 ++ s.dropLast) ++ [s.getLast hs_ne], by
    rw [← h2_split]; exact h2.2.1, by rw [← h2_split]; exact h2.2.2⟩
  have hmem : h2_app ∈ S := by
    have : h2_app = h2 := Subtype.ext h2_split.symm
    exact this ▸ h2S
  have hsing := retainAux_singleton_mem S (h1.1 ++ s.dropLast) (s.getLast hs_ne) hlen_sing hmem
  have hret1 := retainAux_nil_append S h1.1 s.dropLast (by
    have := hlen_sing; simp only [List.length_singleton] at this; omega)
  have hfull : (retainWord S ⟨h2.1, h2.2.2⟩).1 =
      (retainWord S ⟨h1.1, h1.2.2⟩).1 ++
      retainAux S h1.1 s.dropLast (by
        have := hlen_sing; simp only [List.length_append, List.length_singleton] at this; omega) ++
      [s.getLast hs_ne] := by
    change retainAux S [] h2.1 _ = _
    have h2' : retainAux S [] h2.1 (by simpa using h2.2.2) =
        retainAux S [] ((h1.1 ++ s.dropLast) ++ [s.getLast hs_ne])
          (by rw [← h2_split]; simpa using h2.2.2) := by
      congr 1
    rw [h2', hret, hsing, hret1]
    rfl
  rw [hfull]
  simp only [List.length_append, List.length_singleton]
  omega

lemma retained_preimage_unique {n m : ℕ} (S : Finset (NeWord n m))
    {w : Word n m} {h' h1 h2 : NeWord n m}
    (h1S : h1 ∈ S) (h1r : (retainWord S ⟨h1.1, h1.2.2⟩).1 = h'.1) (h1p : h1.1 <+: w.1)
    (h2S : h2 ∈ S) (h2r : (retainWord S ⟨h2.1, h2.2.2⟩).1 = h'.1) (h2p : h2.1 <+: w.1) :
    h1 = h2 := by
  by_contra hne
  rcases lt_trichotomy h1.1.length h2.1.length with hlt | heq | hgt
  · have h12 : h1.1 <+: h2.1 := by
      rw [prefix_eq_take h1p, prefix_eq_take h2p]
      have hmin : min h1.1.length h2.1.length = h1.1.length := min_eq_left (le_of_lt hlt)
      rw [← hmin, ← List.take_take]
      exact List.take_prefix _ _
    have hlt_ret := retainWord_strict_prefix_length_lt S h2S h12 hlt
    rw [h1r, h2r] at hlt_ret
    exact lt_irrefl _ hlt_ret
  · apply hne
    apply Subtype.ext
    rw [prefix_eq_take h1p, prefix_eq_take h2p, heq]
  · have h21 : h2.1 <+: h1.1 := by
      rw [prefix_eq_take h1p, prefix_eq_take h2p]
      have hmin : min h2.1.length h1.1.length = h2.1.length := min_eq_left (le_of_lt hgt)
      rw [← hmin, ← List.take_take]
      exact List.take_prefix _ _
    have hlt_ret := retainWord_strict_prefix_length_lt S h1S h21 hgt
    rw [h1r, h2r] at hlt_ret
    exact lt_irrefl _ hlt_ret

lemma lastSym_eq_of_retainWord {n m : ℕ} (S : Finset (NeWord n m))
    {h h' : NeWord n m} (hS : h ∈ S) (hr : (retainWord S ⟨h.1, h.2.2⟩).1 = h'.1) :
    lastSym h = lastSym h' := by
  have hne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
  have hne' : h'.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h'.2.1)
  have hsplit : h.1 = h.1.dropLast ++ [lastSym h] := (List.dropLast_append_getLast hne).symm
  have hlen_sing : h.1.dropLast.length + [lastSym h].length ≤ m := by
    have hlen_eq := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton] at hlen_eq ⊢
    have := h.2.2; omega
  let h_app : NeWord n m := ⟨h.1.dropLast ++ [lastSym h], by simp, by rw [← hsplit]; exact h.2.2⟩
  have hmem : h_app ∈ S := by
    have : h_app = h := Subtype.ext hsplit.symm
    exact this ▸ hS
  have hret := retainAux_nil_append S h.1.dropLast [lastSym h] (by rw [← hsplit]; exact h.2.2)
  have hsing := retainAux_singleton_mem S h.1.dropLast (lastSym h) hlen_sing hmem
  have hfull : h'.1 = retainAux S [] h.1.dropLast (by
      simp only [List.length_nil, zero_add]
      have := hlen_sing; simp only [List.length_singleton] at this; omega) ++ [lastSym h] := by
    rw [← hr]
    change retainAux S [] h.1 _ = _
    have h1' : retainAux S [] h.1 (by simpa using h.2.2) =
        retainAux S [] (h.1.dropLast ++ [lastSym h]) (by rw [← hsplit]; simpa using h.2.2) := by
      congr 1
    rw [h1', hret, hsing]
  have hgl : h'.1.getLast hne' = (retainAux S [] h.1.dropLast (by
      simp only [List.length_nil, zero_add]
      have := hlen_sing; simp only [List.length_singleton] at this; omega) ++ [lastSym h]).getLast
      (by simp) := by
    congr 1
  symm
  change h'.1.getLast _ = lastSym h
  rw [hgl, List.getLast_append_singleton]

lemma prefMass_retainLaw_eq {n m : ℕ} (S : Finset (NeWord n m)) (P : WordLaw n m) (h' : NeWord n m) :
    prefMass (retainLaw S P) h' =
      ∑ h ∈ S.filter (fun h : NeWord n m => (retainWord S ⟨h.1, h.2.2⟩).1 = h'.1), prefMass P h := by
  let Pre := S.filter (fun h : NeWord n m => (retainWord S ⟨h.1, h.2.2⟩).1 = h'.1)
  unfold prefMass retainLaw
  have hpull : ∑ v ∈ Finset.univ.filter (fun v : Word n m => h'.1 <+: v.1),
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => retainWord S w = v), P.prob w =
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => h'.1 <+: (retainWord S w).1), P.prob w := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun hw => ⟨retainWord S w, hw, rfl⟩⟩
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hne (hw1.symm.trans hw2)
  rw [hpull]
  symm
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, ⟨_, hr⟩, hp⟩
      rcases hp with ⟨s, hs⟩
      have hret := retainAux_nil_append S h.1 s (by rw [hs]; exact w.2)
      refine ⟨retainAux S h.1 s (by
        have hlen := congrArg List.length hs
        simp only [List.length_append] at hlen
        have := w.2; omega), ?_⟩
      change h'.1 ++ _ = retainAux S [] w.1 _
      rw [← hr]
      have hw' : retainAux S [] w.1 (by simpa using w.2) =
          retainAux S [] (h.1 ++ s) (by rw [hs]; simpa using w.2) := by
        congr 1; exact hs.symm
      rw [hw', hret]
      rfl
    · intro hp
      rcases exists_retained_preimage S w h' hp with ⟨h, hmem, hr, hpw⟩
      exact ⟨h, ⟨hmem, hr⟩, hpw⟩
  · intro h1 hh1 h2 hh2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_coe, Finset.mem_filter] at hh1 hh2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    exact hne (retained_preimage_unique S hh1.1 hh1.2 hw1 hh2.1 hh2.2 hw2)

lemma rMass_retainLaw_ge {n m : ℕ} (S : Finset (NeWord n m)) (P : WordLaw n m) (ε : ℝ)
    (hS : ∀ h ∈ S, ε * prefMass P h ≤ rMass P h) (h' : NeWord n m) :
    ε * prefMass (retainLaw S P) h' ≤ rMass (retainLaw S P) h' := by
  let Pre := S.filter (fun h : NeWord n m => (retainWord S ⟨h.1, h.2.2⟩).1 = h'.1)
  have hr_ge : ∑ h ∈ Pre, rMass P h ≤ rMass (retainLaw S P) h' := by
    unfold rMass retainLaw
    have hpull : ∑ v ∈ Finset.univ.filter (fun v : Word n m => hasStrictRight h' v),
        ∑ w ∈ Finset.univ.filter (fun w : Word n m => retainWord S w = v), P.prob w =
        ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictRight h' (retainWord S w)), P.prob w := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun hw => ⟨retainWord S w, hw, rfl⟩⟩
      · intro v1 _ v2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        exact hne (hw1.symm.trans hw2)
    rw [hpull, ← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
      intro w hw
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Pre] at hw ⊢
      rcases hw with ⟨h, ⟨hmem, hr⟩, ⟨s, hs, hstrict⟩⟩
      have hlen_hs : h.1.length + s.length ≤ m := by
        have hlen := congrArg List.length hs
        simp only [List.length_append] at hlen
        have := w.2; omega
      have hret := retainAux_append S [] h.1 s (by simp only [List.length_nil, zero_add, ← hs]; exact w.2)
      refine ⟨retainAux S h.1 s hlen_hs, ?_, ?_⟩
      · change retainAux S [] w.1 _ = h'.1 ++ _
        rw [← hr]
        have hw' : retainAux S [] w.1 (by simpa using w.2) =
            retainAux S [] (h.1 ++ s) (by rw [← hs]; simpa using w.2) := by congr 1
        rw [hw', hret]
        rfl
      · intro x hx
        rw [← lastSym_eq_of_retainWord S hmem hr]
        exact hstrict x (mem_retainAux_imp_mem S h.1 s hlen_hs hx)
    · intro h1 hh1 h2 hh2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Pre, Finset.mem_coe, Finset.mem_filter] at hh1 hh2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      rcases hw1 with ⟨s1, hs1, _⟩
      rcases hw2 with ⟨s2, hs2, _⟩
      exact hne (retained_preimage_unique S hh1.1 hh1.2 ⟨s1, hs1.symm⟩ hh2.1 hh2.2 ⟨s2, hs2.symm⟩)
  rw [prefMass_retainLaw_eq, Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun h hh => hS h (Finset.mem_filter.mp hh).1) hr_ge

lemma lMass_retainLaw_ge {n m : ℕ} (S : Finset (NeWord n m)) (P : WordLaw n m) (ε : ℝ)
    (hS : ∀ h ∈ S, ε * prefMass P h ≤ lMass P h) (h' : NeWord n m) :
    ε * prefMass (retainLaw S P) h' ≤ lMass (retainLaw S P) h' := by
  let Pre := S.filter (fun h : NeWord n m => (retainWord S ⟨h.1, h.2.2⟩).1 = h'.1)
  have hl_ge : ∑ h ∈ Pre, lMass P h ≤ lMass (retainLaw S P) h' := by
    unfold lMass retainLaw
    have hpull : ∑ v ∈ Finset.univ.filter (fun v : Word n m => hasStrictLeft h' v),
        ∑ w ∈ Finset.univ.filter (fun w : Word n m => retainWord S w = v), P.prob w =
        ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictLeft h' (retainWord S w)), P.prob w := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun hw => ⟨retainWord S w, hw, rfl⟩⟩
      · intro v1 _ v2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        exact hne (hw1.symm.trans hw2)
    rw [hpull, ← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
      intro w hw
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Pre] at hw ⊢
      rcases hw with ⟨h, ⟨hmem, hr⟩, ⟨s, hs, hstrict⟩⟩
      have hlen_hs : h.1.length + s.length ≤ m := by
        have hlen := congrArg List.length hs
        simp only [List.length_append] at hlen
        have := w.2; omega
      have hret := retainAux_append S [] h.1 s (by simp only [List.length_nil, zero_add, ← hs]; exact w.2)
      refine ⟨retainAux S h.1 s hlen_hs, ?_, ?_⟩
      · change retainAux S [] w.1 _ = h'.1 ++ _
        rw [← hr]
        have hw' : retainAux S [] w.1 (by simpa using w.2) =
            retainAux S [] (h.1 ++ s) (by rw [← hs]; simpa using w.2) := by congr 1
        rw [hw', hret]
        rfl
      · intro x hx
        rw [← lastSym_eq_of_retainWord S hmem hr]
        exact hstrict x (mem_retainAux_imp_mem S h.1 s hlen_hs hx)
    · intro h1 hh1 h2 hh2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Pre, Finset.mem_coe, Finset.mem_filter] at hh1 hh2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      rcases hw1 with ⟨s1, hs1, _⟩
      rcases hw2 with ⟨s2, hs2, _⟩
      exact hne (retained_preimage_unique S hh1.1 hh1.2 ⟨s1, hs1.symm⟩ hh2.1 hh2.2 ⟨s2, hs2.symm⟩)
  rw [prefMass_retainLaw_eq, Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun h hh => hS h (Finset.mem_filter.mp hh).1) hl_ge

lemma dyadic_band_cover {J : ℕ} {x : ℝ} (hlo : (1 / 2 : ℝ) ^ J < x) (hhi : x ≤ 1) :
    ∃ j : Fin J, (1 / 2 : ℝ) ^ (j.val + 1) < x ∧ x ≤ (1 / 2 : ℝ) ^ j.val := by
  induction J with
  | zero =>
    simp at hlo
    linarith
  | succ k ih =>
    by_cases h : (1 / 2 : ℝ) ^ k < x
    · rcases ih h with ⟨j, hj1, hj2⟩
      exact ⟨j.castSucc, hj1, hj2⟩
    · exact ⟨Fin.last k, hlo, le_of_not_gt h⟩

/-- L1: Dyadic band filtering of any word law `P` with `strictCount P > 0`. -/
theorem dyadic_band_filtering {n m : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m) (P : WordLaw n m)
    (hU : 0 < strictCount P) :
    let U0 := strictCount P
    let J : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (m : ℝ) / U0)))
    ∃ (ε : ℝ) (P' : WordLaw n m),
      0 < ε ∧ ε ≤ 1 / 2 ∧
      U0 / (4 * (J : ℝ)) ≤ ε * meanLen P' ∧
      (∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h) ∧
      (∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h) := by
  intro U0 J
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hJ_pos_nat : 1 ≤ J := le_max_left 1 _
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ_pos_nat)
  have h2J : 2 * (m : ℝ) / U0 ≤ (2 : ℝ) ^ J := by
    have hlog_le : Real.logb 2 (2 * (m : ℝ) / U0) ≤ (J : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    have hpos : 0 < 2 * (m : ℝ) / U0 := div_pos (by positivity) hU
    have h1 : (2 : ℝ) ^ Real.logb 2 (2 * (m : ℝ) / U0) ≤ (2 : ℝ) ^ (J : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at h1
    exact h1
  have hhalfJ : (m : ℝ) * (1 / 2 : ℝ) ^ J ≤ U0 / 2 := by
    have h2Jp : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2Jp]
    have hmul := (div_le_iff₀ hU).mp h2J
    linarith
  let e : NeWord n m → ℝ := fun h =>
    if prefMass P h = 0 then 0 else min (rMass P h) (lMass P h) / prefMass P h
  have he_nonneg : ∀ h, 0 ≤ e h := by
    intro h
    simp only [e]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (le_min (rMass_nonneg P h) (lMass_nonneg P h)) (prefMass_nonneg P h)
  have he_le_one : ∀ h, e h ≤ 1 := by
    intro h
    simp only [e]
    split_ifs with h0
    · norm_num
    · have hp : 0 < prefMass P h := lt_of_le_of_ne (prefMass_nonneg P h) (Ne.symm h0)
      rw [div_le_one hp]
      exact le_trans (min_le_left _ _) (rMass_le_prefMass P h)
  have hmin_eq : ∀ h, min (rMass P h) (lMass P h) = prefMass P h * e h := by
    intro h
    simp only [e]
    split_ifs with h0
    · have hr0 : rMass P h = 0 := le_antisymm (h0 ▸ rMass_le_prefMass P h) (rMass_nonneg P h)
      have hl0 : lMass P h = 0 := le_antisymm (h0 ▸ lMass_le_prefMass P h) (lMass_nonneg P h)
      simp [hr0, hl0]
    · field_simp [h0]
  have hU0_sum : U0 = ∑ h : NeWord n m, prefMass P h * e h := by
    change strictCount P = _
    unfold strictCount
    exact Finset.sum_congr rfl fun h _ => hmin_eq h
  let Low := Finset.univ.filter (fun h : NeWord n m => e h ≤ (1 / 2 : ℝ) ^ J)
  let High := Finset.univ.filter (fun h : NeWord n m => (1 / 2 : ℝ) ^ J < e h)
  have hLow_le : ∑ h ∈ Low, prefMass P h * e h ≤ U0 / 2 := by
    calc
      ∑ h ∈ Low, prefMass P h * e h
        ≤ ∑ h ∈ Low, prefMass P h * (1 / 2 : ℝ) ^ J := by
          refine Finset.sum_le_sum fun h hh => ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hh).2 (prefMass_nonneg P h)
      _ ≤ ∑ h : NeWord n m, prefMass P h * (1 / 2 : ℝ) ^ J := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun h _ _ => ?_
          exact mul_nonneg (prefMass_nonneg P h) (by positivity)
      _ = (∑ h : NeWord n m, prefMass P h) * (1 / 2 : ℝ) ^ J := by rw [Finset.sum_mul]
      _ = meanLen P * (1 / 2 : ℝ) ^ J := by rw [sum_prefMass_eq_meanLen]
      _ ≤ (m : ℝ) * (1 / 2 : ℝ) ^ J := by
          exact mul_le_mul_of_nonneg_right (meanLen_le_m P) (by positivity)
      _ ≤ U0 / 2 := hhalfJ
  have hHigh_ge : U0 / 2 ≤ ∑ h ∈ High, prefMass P h * e h := by
    have hsplit : ∑ h : NeWord n m, prefMass P h * e h =
        (∑ h ∈ Low, prefMass P h * e h) + (∑ h ∈ High, prefMass P h * e h) := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun h : NeWord n m => e h ≤ (1 / 2 : ℝ) ^ J) (fun h => prefMass P h * e h)
      rw [← this]
      congr 2
      ext h
      simp [High, not_le]
    linarith
  let Band : Fin J → Finset (NeWord n m) := fun j =>
    Finset.univ.filter (fun h : NeWord n m => (1 / 2 : ℝ) ^ (j.val + 1) < e h ∧ e h ≤ (1 / 2 : ℝ) ^ j.val)
  have hBand_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin J)) Band := by
    intro j1 _ j2 _ hne
    change Disjoint (Band j1) (Band j2)
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Band, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hpow : (1 / 2 : ℝ) ^ j2.val ≤ (1 / 2 : ℝ) ^ (j1.val + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
      linarith
    · have hpow : (1 / 2 : ℝ) ^ j1.val ≤ (1 / 2 : ℝ) ^ (j2.val + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      linarith
  have hHigh_le_bands : ∑ h ∈ High, prefMass P h * e h ≤
      ∑ j : Fin J, ∑ h ∈ Band j, prefMass P h * e h := by
    have hsub : High ⊆ Finset.univ.biUnion Band := by
      intro h hh
      simp only [High, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      rcases dyadic_band_cover hh (he_le_one h) with ⟨j, hj1, hj2⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hj1, hj2⟩
    rw [← Finset.sum_biUnion hBand_disj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => ?_
    exact mul_nonneg (prefMass_nonneg P h) (he_nonneg h)
  have hex_j : ∃ j : Fin J, U0 / (2 * (J : ℝ)) ≤ ∑ h ∈ Band j, prefMass P h * e h := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j : Fin J, ∑ h ∈ Band j, prefMass P h * e h <
        ∑ _j : Fin J, U0 / (2 * (J : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun j _ => hall j
      exact ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hJ_pos_nat⟩, Finset.mem_univ _⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have heq : (J : ℝ) * (U0 / (2 * (J : ℝ))) = U0 / 2 := by field_simp [hJ_pos.ne']
    linarith
  rcases hex_j with ⟨j, hj⟩
  let ε : ℝ := (1 / 2 : ℝ) ^ (j.val + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 2 := by
    have : (1 / 2 : ℝ) ^ (j.val + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))
    simpa [ε] using this
  have hband_bound : ∑ h ∈ Band j, prefMass P h * e h ≤ 2 * ε * ∑ h ∈ Band j, prefMass P h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hhi : e h ≤ (1 / 2 : ℝ) ^ j.val := (Finset.mem_filter.mp hh).2.2
    have h2ε : (1 / 2 : ℝ) ^ j.val = 2 * ε := by
      simp only [ε, pow_succ]
      ring
    rw [h2ε] at hhi
    calc
      prefMass P h * e h ≤ prefMass P h * (2 * ε) :=
        mul_le_mul_of_nonneg_left hhi (prefMass_nonneg P h)
      _ = 2 * ε * prefMass P h := by ring
  have hr_band : ∀ h ∈ Band j, ε * prefMass P h ≤ rMass P h := by
    intro h hh
    have hlo : ε < e h := (Finset.mem_filter.mp hh).2.1
    have hmul : ε * prefMass P h ≤ prefMass P h * e h := by
      rw [mul_comm (prefMass P h)]
      exact mul_le_mul_of_nonneg_right (le_of_lt hlo) (prefMass_nonneg P h)
    rw [← hmin_eq h] at hmul
    exact le_trans hmul (min_le_left _ _)
  have hl_band : ∀ h ∈ Band j, ε * prefMass P h ≤ lMass P h := by
    intro h hh
    have hlo : ε < e h := (Finset.mem_filter.mp hh).2.1
    have hmul : ε * prefMass P h ≤ prefMass P h * e h := by
      rw [mul_comm (prefMass P h)]
      exact mul_le_mul_of_nonneg_right (le_of_lt hlo) (prefMass_nonneg P h)
    rw [← hmin_eq h] at hmul
    exact le_trans hmul (min_le_right _ _)
  refine ⟨ε, retainLaw (Band j) P, hε_pos, hε_le, ?_,
    rMass_retainLaw_ge (Band j) P ε hr_band,
    lMass_retainLaw_ge (Band j) P ε hl_band⟩
  rw [meanLen_retainLaw]
  have h1 : U0 / (2 * (J : ℝ)) ≤ 2 * ε * ∑ h ∈ Band j, prefMass P h := le_trans hj hband_bound
  have h2 : U0 / (4 * (J : ℝ)) = (U0 / (2 * (J : ℝ))) / 2 := by ring
  linarith only [h1, h2]

lemma ceil_logb_le_logb_four_mul {m : ℕ} (hm : 1 ≤ m) {U0 : ℝ} (hU1 : 1 ≤ U0) :
    ((max 1 (Nat.ceil (Real.logb 2 (2 * (m : ℝ) / U0))) : ℕ) : ℝ) ≤
      Real.logb 2 (4 * (m : ℝ)) := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog4 : (2 : ℝ) ≤ Real.logb 2 (4 * (m : ℝ)) := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ 4 * (m : ℝ) := by norm_num; linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
    exact this
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ?_
  by_cases hneg : Real.logb 2 (2 * (m : ℝ) / U0) ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hneg, Nat.cast_zero]
    linarith
  · push Not at hneg
    have hceil : (Nat.ceil (Real.logb 2 (2 * (m : ℝ) / U0)) : ℝ) <
        Real.logb 2 (2 * (m : ℝ) / U0) + 1 :=
      Nat.ceil_lt_add_one (le_of_lt hneg)
    have hle_div : 2 * (m : ℝ) / U0 ≤ 2 * (m : ℝ) :=
      div_le_self (by positivity) hU1
    have hlog_mono : Real.logb 2 (2 * (m : ℝ) / U0) ≤ Real.logb 2 (2 * (m : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos (by positivity) (by linarith)) hle_div
    have hadd1 : Real.logb 2 (2 * (m : ℝ)) + 1 = Real.logb 2 (4 * (m : ℝ)) := by
      have hmul : (4 : ℝ) * (m : ℝ) = 2 * (2 * (m : ℝ)) := by ring
      rw [hmul]
      symm
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
      ring
    linarith only [hceil, hlog_mono, hadd1]

/-- Point-mass word law on the length-1 word `[0]`, achieving `strictCount = 1`. -/
noncomputable def singletonWordLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : WordLaw n m :=
  let w0 : Word n m := ⟨[⟨0, by omega⟩], by simpa using hm⟩
  { prob := fun w => if w = w0 then 1 else 0
    nonneg := fun w => by split_ifs <;> norm_num
    sum_eq_one := by simp }

lemma strictCount_singletonWordLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    strictCount (singletonWordLaw hn hm) = 1 := by
  let h0 : NeWord n m := ⟨[⟨0, by omega⟩], by simp, by simpa using hm⟩
  have hr : ∀ h : NeWord n m, rMass (singletonWordLaw hn hm) h = if h = h0 then 1 else 0 := by
    intro h
    unfold rMass singletonWordLaw
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      rcases h1 with ⟨s, hs, _⟩
      have hlen := congrArg List.length hs
      simp only [List.length_singleton, List.length_append] at hlen
      have h1h := h.2.1
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs0
      simp only [List.append_nil] at hs
      exact Subtype.ext hs.symm
    · exfalso; apply h1
      subst h2
      exact ⟨[], by simp [h0], fun _ hx => nomatch hx⟩
    · rfl
  have hl : ∀ h : NeWord n m, lMass (singletonWordLaw hn hm) h = if h = h0 then 1 else 0 := by
    intro h
    unfold lMass singletonWordLaw
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      rcases h1 with ⟨s, hs, _⟩
      have hlen := congrArg List.length hs
      simp only [List.length_singleton, List.length_append] at hlen
      have h1h := h.2.1
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs0
      simp only [List.append_nil] at hs
      exact Subtype.ext hs.symm
    · exfalso; apply h1
      subst h2
      exact ⟨[], by simp [h0], fun _ hx => nomatch hx⟩
    · rfl
  unfold strictCount
  simp [hr, hl]

end DyadicFiltering

/-! ## Section 3: Huber-like Convex Potential (`L3`) -/

section HuberPotential

/-- Huber-like smooth-to-linear penalty `H(x)` with threshold `1 / δ`. -/
noncomputable def huberH (δ x : ℝ) : ℝ :=
  if |x| ≤ 1 / δ then δ * x ^ 2 / 2 else |x| - 1 / (2 * δ)

/-- Derivative of `huberH δ` at `x`. -/
noncomputable def huberHDeriv (δ x : ℝ) : ℝ :=
  max (-1) (min 1 (δ * x))

/-- Per-report convex potential `F(x, α, k)`. -/
noncomputable def potF (ε δ x α : ℝ) (k : ℕ) : ℝ :=
  α * max x 0 - (ε / 6) * |x| + (ε / 24) * (huberH δ x + (k : ℝ) * δ ^ 2 * |x|)

/-- Supporting slope of `potF ε δ · α k` at `x`. -/
noncomputable def potFSlope (ε δ x α : ℝ) (k : ℕ) : ℝ :=
  (if 0 ≤ x then α - ε / 6 else ε / 6) +
    (ε / 24) * (huberHDeriv δ x + (k : ℝ) * δ ^ 2 * (if 0 ≤ x then 1 else -1))

/-- Sign function `s(p, q) = +1` if `q ≤ p` else `-1`. -/
noncomputable def signOf (p q : ℝ) : ℝ :=
  if q ≤ p then 1 else -1

lemma signOf_abs (p q : ℝ) : |signOf p q| = 1 := by
  unfold signOf; split_ifs <;> norm_num

lemma signOf_sq (p q : ℝ) : (signOf p q) ^ 2 = 1 := by
  unfold signOf; split_ifs <;> norm_num

lemma signOf_mul_sub (p q : ℝ) : signOf p q * (p - q) = |p - q| := by
  unfold signOf
  split_ifs with h
  · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  · push Not at h
    rw [neg_one_mul, abs_of_neg (sub_neg.mpr h)]

lemma huberH_zero {δ : ℝ} (hδ : 0 < δ) : huberH δ 0 = 0 := by
  unfold huberH
  have h0 : |(0 : ℝ)| ≤ 1 / δ := by rw [abs_zero]; exact div_nonneg zero_le_one hδ.le
  rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
  ring

lemma huberH_neg (δ x : ℝ) : huberH δ (-x) = huberH δ x := by
  unfold huberH
  simp [abs_neg]

lemma huberH_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ huberH δ x := by
  unfold huberH
  split_ifs with h
  · positivity
  · push Not at h
    have h2 : 1 / (2 * δ) ≤ 1 / δ := by
      have : (0 : ℝ) < 2 * δ := by positivity
      rw [div_le_div_iff₀ this hδ]
      linarith
    linarith

lemma huberH_le_abs {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : huberH δ x ≤ |x| := by
  unfold huberH
  split_ifs with h
  · have hdx : δ * |x| ≤ 1 := by
      have := (le_div_iff₀ hδ).mp h
      linarith
    have hxsq : x ^ 2 = |x| * |x| := by rw [← sq_abs, sq]
    rw [hxsq]
    nlinarith [abs_nonneg x]
  · have hpos : 0 ≤ 1 / (2 * δ) := by positivity
    linarith

lemma potF_zero {ε δ α : ℝ} (hδ : 0 < δ) : potF ε δ 0 α 0 = 0 := by
  simp [potF, huberH_zero hδ]

lemma potF_le_abs {ε δ x α : ℝ} {k : ℕ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hα : α ≤ 1) (hk : (k : ℝ) * δ ^ 2 ≤ 1) :
    potF ε δ x α k ≤ |x| := by
  unfold potF
  have hmax_nonneg : 0 ≤ max x 0 := le_max_right x 0
  have hmax_le : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
  have h1 : α * max x 0 ≤ |x| := by nlinarith
  have hH : huberH δ x ≤ |x| := huberH_le_abs hδ x
  have hk_term : (k : ℝ) * δ ^ 2 * |x| ≤ |x| := by nlinarith [abs_nonneg x]
  nlinarith

lemma potF_mono_k {ε δ x α : ℝ} {k k' : ℕ} (hε : 0 ≤ ε) (hkk : k ≤ k') :
    potF ε δ x α k ≤ potF ε δ x α k' := by
  unfold potF
  have h1 : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr hkk
  have h2 : 0 ≤ (ε / 24) * (δ ^ 2 * |x|) := by positivity
  nlinarith

lemma huberHDeriv_neg (δ x : ℝ) : huberHDeriv δ (-x) = -huberHDeriv δ x := by
  unfold huberHDeriv
  simp only [mul_neg]
  by_cases h1 : δ * x ≤ -1
  · have h1' : 1 ≤ -(δ * x) := by linarith
    have h1'' : δ * x ≤ 1 := by linarith
    rw [min_eq_left h1', max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      min_eq_right h1'', max_eq_left h1]
    norm_num
  · by_cases h2 : 1 ≤ δ * x
    · have h2' : -(δ * x) ≤ -1 := by linarith
      have h2'' : -(δ * x) ≤ 1 := by linarith
      rw [min_eq_right h2'', max_eq_left h2',
        min_eq_left h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    · push Not at h1 h2
      rw [min_eq_right (by linarith : -(δ * x) ≤ 1), max_eq_right (by linarith : -1 ≤ -(δ * x)),
        min_eq_right h2.le, max_eq_right h1.le]

lemma huberHDeriv_bounds (δ x : ℝ) : -1 ≤ huberHDeriv δ x ∧ huberHDeriv δ x ≤ 1 := by
  unfold huberHDeriv
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma huberH_sub_ge_aux {δ x z : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    huberHDeriv δ x * z ≤ huberH δ (x + z) - huberH δ x := by
  have hinv_pos : 0 < 1 / δ := div_pos one_pos hδ
  by_cases hx1 : x ≤ 1 / δ
  · have hdx_le : δ * x ≤ 1 := by
      have := (le_div_iff₀ hδ).mp hx1; linarith
    have hdx_nonneg : 0 ≤ δ * x := mul_nonneg hδ.le hx
    have hder : huberHDeriv δ x = δ * x := by
      unfold huberHDeriv
      rw [min_eq_right hdx_le, max_eq_right (by linarith)]
    have hHx : huberH δ x = δ * x ^ 2 / 2 := by
      unfold huberH; rw [abs_of_nonneg hx, ite_eq_left_iff.mpr (fun h => absurd hx1 h)]
    rw [hder, hHx]
    unfold huberH
    split_ifs with hy
    · have : δ * (x + z) ^ 2 / 2 - δ * x ^ 2 / 2 - δ * x * z = δ * z ^ 2 / 2 := by ring
      nlinarith [sq_nonneg z]
    · push Not at hy
      have hne : δ ≠ 0 := hδ.ne'
      rcases lt_or_ge (1 / δ) (x + z) with hpos | hneg
      · have habs : |x + z| = x + z := abs_of_pos (lt_trans hinv_pos hpos)
        rw [habs]
        have hid : (x + z) - 1 / (2 * δ) - δ * x ^ 2 / 2 - δ * x * z =
            (1 - δ * x) * (x + z - 1 / δ) + (1 - δ * x) ^ 2 / (2 * δ) := by
          field_simp [hne]; ring
        have ht1 : 0 ≤ (1 - δ * x) * (x + z - 1 / δ) :=
          mul_nonneg (by linarith) (by linarith)
        have ht2 : 0 ≤ (1 - δ * x) ^ 2 / (2 * δ) := by positivity
        linarith
      · have hneg' : x + z < -(1 / δ) := by
          by_contra hge
          push Not at hge
          have : |x + z| ≤ 1 / δ := abs_le.mpr ⟨hge, hneg⟩
          linarith
        have habs : |x + z| = -(x + z) := abs_of_neg (by linarith)
        rw [habs]
        have hid : -(x + z) - 1 / (2 * δ) - δ * x ^ 2 / 2 - δ * x * z =
            (1 + δ * x) * (-(x + z) - 1 / δ) + (1 + δ * x) ^ 2 / (2 * δ) := by
          field_simp [hne]; ring
        have ht1 : 0 ≤ (1 + δ * x) * (-(x + z) - 1 / δ) :=
          mul_nonneg (by linarith) (by linarith)
        have ht2 : 0 ≤ (1 + δ * x) ^ 2 / (2 * δ) := by positivity
        linarith
  · push Not at hx1
    have hdx_gt : 1 < δ * x := by
      have := (div_lt_iff₀ hδ).mp hx1; linarith
    have hder : huberHDeriv δ x = 1 := by
      unfold huberHDeriv
      rw [min_eq_left hdx_gt.le, max_eq_right (by norm_num)]
    have hHx : huberH δ x = x - 1 / (2 * δ) := by
      unfold huberH; rw [abs_of_nonneg hx, ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt hx1))]
    rw [hder, one_mul, hHx]
    unfold huberH
    split_ifs with hy
    · have hne : δ ≠ 0 := hδ.ne'
      have hid : δ * (x + z) ^ 2 / 2 - (x - 1 / (2 * δ)) - z =
          (δ * (x + z) - 1) ^ 2 / (2 * δ) := by
        field_simp [hne]; ring
      have ht : 0 ≤ (δ * (x + z) - 1) ^ 2 / (2 * δ) := by positivity
      linarith
    · have habs : x + z ≤ |x + z| := le_abs_self (x + z)
      linarith

lemma huberH_sub_ge {δ : ℝ} (hδ : 0 < δ) (x z : ℝ) :
    huberHDeriv δ x * z ≤ huberH δ (x + z) - huberH δ x := by
  rcases le_total 0 x with hx | hx
  · exact huberH_sub_ge_aux hδ hx
  · have h := huberH_sub_ge_aux hδ (x := -x) (z := -z) (by linarith)
    rw [huberHDeriv_neg, show -x + -z = -(x + z) by ring, huberH_neg, huberH_neg] at h
    linarith

lemma huberH_sub_quad {δ x z : ℝ} (hδ : 0 < δ) (hx : |x| ≤ 1 / δ - 1) (hz : |z| ≤ 1) :
    huberH δ (x + z) - huberH δ x = huberHDeriv δ x * z + δ * z ^ 2 / 2 := by
  have hx_le : |x| ≤ 1 / δ := by linarith
  have hxz_le : |x + z| ≤ 1 / δ := le_trans (abs_add_le x z) (by linarith)
  have hdx_abs : |δ * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hδ]
    have := (le_div_iff₀ hδ).mp hx_le
    linarith
  have hdx_bounds := abs_le.mp hdx_abs
  have hder : huberHDeriv δ x = δ * x := by
    unfold huberHDeriv
    rw [min_eq_right hdx_bounds.2, max_eq_right hdx_bounds.1]
  unfold huberH
  rw [ite_eq_left_iff.mpr (fun h => absurd hxz_le h), ite_eq_left_iff.mpr (fun h => absurd hx_le h), hder]
  ring

lemma potFSlope_ge {ε δ x α : ℝ} {k : ℕ}
    (hε : 0 ≤ ε) (hα : ε / 2 ≤ α) (hk : (k : ℝ) * δ ^ 2 ≤ 1) :
    ε / 12 ≤ potFSlope ε δ x α k := by
  unfold potFSlope
  have h1 : ε / 6 ≤ if 0 ≤ x then α - ε / 6 else ε / 6 := by
    split_ifs <;> linarith
  have hder : -1 ≤ huberHDeriv δ x := (huberHDeriv_bounds δ x).1
  have h3 : -1 ≤ (k : ℝ) * δ ^ 2 * (if 0 ≤ x then 1 else -1) := by
    have hk0 : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
    split_ifs <;> linarith
  nlinarith

lemma piece1_sub_ge {ε α : ℝ} (hα : ε / 2 ≤ α) (hε : 0 ≤ ε) (x z : ℝ) :
    (if 0 ≤ x then α - ε / 6 else ε / 6) * z ≤
      (α * max (x + z) 0 - (ε / 6) * |x + z|) - (α * max x 0 - (ε / 6) * |x|) := by
  by_cases hx : 0 ≤ x <;> by_cases hxz : 0 ≤ x + z
  · rw [ite_eq_left_iff.mpr (fun h => absurd hx h), max_eq_left hxz, max_eq_left hx,
      abs_of_nonneg hxz, abs_of_nonneg hx]
    linarith
  · push Not at hxz
    rw [ite_eq_left_iff.mpr (fun h => absurd hx h), max_eq_right hxz.le, max_eq_left hx,
      abs_of_neg hxz, abs_of_nonneg hx]
    nlinarith
  · push Not at hx
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt hx)), max_eq_left hxz, max_eq_right hx.le,
      abs_of_nonneg hxz, abs_of_neg hx]
    nlinarith
  · push Not at hx hxz
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt hx)), max_eq_right hxz.le,
      max_eq_right hx.le, abs_of_neg hxz, abs_of_neg hx]
    linarith

lemma abs_sub_ge (x z : ℝ) : (if 0 ≤ x then (1 : ℝ) else -1) * z ≤ |x + z| - |x| := by
  split_ifs with hx
  · rw [one_mul, abs_of_nonneg hx]
    linarith [le_abs_self (x + z)]
  · push Not at hx
    rw [neg_one_mul, abs_of_neg hx]
    linarith [neg_le_abs (x + z)]

lemma potF_sub_ge {ε δ α : ℝ} {k : ℕ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hα : ε / 2 ≤ α) (x z : ℝ) :
    potFSlope ε δ x α k * z ≤ potF ε δ (x + z) α k - potF ε δ x α k := by
  have h1 := piece1_sub_ge hα hε x z
  have h2 := huberH_sub_ge hδ x z
  have h3 := abs_sub_ge x z
  have hkd : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
  have h3' : (k : ℝ) * δ ^ 2 * ((if 0 ≤ x then (1 : ℝ) else -1) * z) ≤
      (k : ℝ) * δ ^ 2 * (|x + z| - |x|) := mul_le_mul_of_nonneg_left h3 hkd
  have h23 : (ε / 24) * (huberHDeriv δ x * z + (k : ℝ) * δ ^ 2 * ((if 0 ≤ x then (1 : ℝ) else -1) * z)) ≤
      (ε / 24) * ((huberH δ (x + z) - huberH δ x) + (k : ℝ) * δ ^ 2 * (|x + z| - |x|)) :=
    mul_le_mul_of_nonneg_left (add_le_add h2 h3') (by positivity)
  unfold potF potFSlope
  linarith

lemma potF_sub_quad {ε δ α : ℝ} {k : ℕ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hα : ε / 2 ≤ α) {x z : ℝ}
    (hx : |x| ≤ 1 / δ - 1) (hz : |z| ≤ 1) :
    potFSlope ε δ x α k * z + (ε / 48) * δ * z ^ 2 ≤
      potF ε δ (x + z) α k - potF ε δ x α k := by
  have h1 := piece1_sub_ge hα hε x z
  have h2 := huberH_sub_quad hδ hx hz
  have h3 := abs_sub_ge x z
  have hkd : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
  have h3' : (k : ℝ) * δ ^ 2 * ((if 0 ≤ x then (1 : ℝ) else -1) * z) ≤
      (k : ℝ) * δ ^ 2 * (|x + z| - |x|) := mul_le_mul_of_nonneg_left h3 hkd
  have h23 : (ε / 24) * ((huberHDeriv δ x * z + δ * z ^ 2 / 2) +
        (k : ℝ) * δ ^ 2 * ((if 0 ≤ x then (1 : ℝ) else -1) * z)) ≤
      (ε / 24) * ((huberH δ (x + z) - huberH δ x) + (k : ℝ) * δ ^ 2 * (|x + z| - |x|)) :=
    mul_le_mul_of_nonneg_left (add_le_add (le_of_eq h2.symm) h3') (by positivity)
  unfold potF potFSlope
  linarith

/-- Within-date expected potential gain is always nonnegative (`≥ (ε/12)|p - q|`). -/
lemma within_date_gain_nonneg {ε δ x α p q : ℝ} {k k' : ℕ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hα : ε / 2 ≤ α) (hk : (k : ℝ) * δ ^ 2 ≤ 1) (hkk : k ≤ k')
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (ε / 12) * |p - q| ≤
      q * (potF ε δ (x + signOf p q * (p - 1)) α k' - potF ε δ x α k) +
      (1 - q) * (potF ε δ (x + signOf p q * p) α k' - potF ε δ x α k) := by
  have ht1 : potFSlope ε δ x α k * (signOf p q * (p - 1)) ≤
      potF ε δ (x + signOf p q * (p - 1)) α k' - potF ε δ x α k :=
    le_trans (potF_sub_ge hε hδ hα x _)
      (sub_le_sub_right (potF_mono_k hε hkk) _)
  have ht2 : potFSlope ε δ x α k * (signOf p q * p) ≤
      potF ε δ (x + signOf p q * p) α k' - potF ε δ x α k :=
    le_trans (potF_sub_ge hε hδ hα x _)
      (sub_le_sub_right (potF_mono_k hε hkk) _)
  have hlin :
      q * (potFSlope ε δ x α k * (signOf p q * (p - 1))) +
      (1 - q) * (potFSlope ε δ x α k * (signOf p q * p)) =
      potFSlope ε δ x α k * |p - q| := by
    rw [← signOf_mul_sub p q]; ring
  have hsl := potFSlope_ge (x := x) hε hα hk
  have hcomb : potFSlope ε δ x α k * |p - q| ≤
      q * (potF ε δ (x + signOf p q * (p - 1)) α k' - potF ε δ x α k) +
      (1 - q) * (potF ε δ (x + signOf p q * p) α k' - potF ε δ x α k) := by
    rw [← hlin]
    nlinarith
  exact le_trans (mul_le_mul_of_nonneg_right hsl (abs_nonneg _)) hcomb

/-- Within-date expected potential gain on a genuine center date is at least `ε * δ * (3/16) / 48`. -/
lemma within_date_gain_center {ε δ x α p q : ℝ} {k : ℕ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hα : ε / 2 ≤ α) (hk : (k : ℝ) * δ ^ 2 ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hqlo : 1 / 4 ≤ q) (hqhi : q ≤ 3 / 4) :
    let k' := if |p - q| ≤ δ then k + 1 else k
    ε * δ * (3 / 16) / 48 ≤
      q * (potF ε δ (x + signOf p q * (p - 1)) α k' - potF ε δ x α k) +
      (1 - q) * (potF ε δ (x + signOf p q * p) α k' - potF ε δ x α k) := by
  intro k'
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  by_cases hfar : δ < |p - q|
  · have hkk : k ≤ k' := by simp only [k']; split_ifs <;> omega
    have hgen := within_date_gain_nonneg (x := x) (p := p) (q := q) hε hδ hα hk hkk hq0 hq1
    have hcmp : ε * δ * (3 / 16) / 48 ≤ (ε / 12) * |p - q| := by nlinarith
    exact le_trans hcmp hgen
  · push Not at hfar
    have hk'_eq : k' = k + 1 := by simp [k', hfar]
    rw [hk'_eq]
    have hz1 : |signOf p q * (p - 1)| ≤ 1 := by
      rw [abs_mul, signOf_abs, one_mul, abs_le]; constructor <;> linarith
    have hz2 : |signOf p q * p| ≤ 1 := by
      rw [abs_mul, signOf_abs, one_mul, abs_le]; constructor <;> linarith
    by_cases hsmall : |x| ≤ 1 / δ - 1
    · have ht1 : potFSlope ε δ x α k * (signOf p q * (p - 1)) +
          (ε / 48) * δ * (signOf p q * (p - 1)) ^ 2 ≤
          potF ε δ (x + signOf p q * (p - 1)) α (k + 1) - potF ε δ x α k :=
        le_trans (potF_sub_quad hε hδ hα hsmall hz1)
          (sub_le_sub_right (potF_mono_k hε (Nat.le_succ k)) _)
      have ht2 : potFSlope ε δ x α k * (signOf p q * p) +
          (ε / 48) * δ * (signOf p q * p) ^ 2 ≤
          potF ε δ (x + signOf p q * p) α (k + 1) - potF ε δ x α k :=
        le_trans (potF_sub_quad hε hδ hα hsmall hz2)
          (sub_le_sub_right (potF_mono_k hε (Nat.le_succ k)) _)
      have hlin :
          q * (potFSlope ε δ x α k * (signOf p q * (p - 1))) +
          (1 - q) * (potFSlope ε δ x α k * (signOf p q * p)) =
          potFSlope ε δ x α k * |p - q| := by
        rw [← signOf_mul_sub p q]; ring
      have hquad :
          q * (signOf p q * (p - 1)) ^ 2 + (1 - q) * (signOf p q * p) ^ 2 =
          (p - q) ^ 2 + q * (1 - q) := by
        have hs : (signOf p q) ^ 2 = 1 := signOf_sq p q
        calc
          q * (signOf p q * (p - 1)) ^ 2 + (1 - q) * (signOf p q * p) ^ 2
            = (signOf p q) ^ 2 * (q * (p - 1) ^ 2 + (1 - q) * p ^ 2) := by ring
          _ = q * (p - 1) ^ 2 + (1 - q) * p ^ 2 := by rw [hs, one_mul]
          _ = (p - q) ^ 2 + q * (1 - q) := by ring
      have hvar : (3 / 16 : ℝ) ≤ (p - q) ^ 2 + q * (1 - q) := by
        have hqvar : (3 / 16 : ℝ) ≤ q * (1 - q) := by nlinarith
        nlinarith [sq_nonneg (p - q)]
      have hsl_nonneg : 0 ≤ potFSlope ε δ x α k :=
        le_trans (by positivity) (potFSlope_ge hε hα hk)
      have hmean_nonneg : 0 ≤ potFSlope ε δ x α k * |p - q| :=
        mul_nonneg hsl_nonneg (abs_nonneg _)
      have hcomb : potFSlope ε δ x α k * |p - q| + (ε / 48) * δ * ((p - q) ^ 2 + q * (1 - q)) ≤
          q * (potF ε δ (x + signOf p q * (p - 1)) α (k + 1) - potF ε δ x α k) +
          (1 - q) * (potF ε δ (x + signOf p q * p) α (k + 1) - potF ε δ x α k) := by
        rw [← hlin, ← hquad]
        nlinarith
      have hvar_mul : (ε / 48) * δ * (3 / 16) ≤ (ε / 48) * δ * ((p - q) ^ 2 + q * (1 - q)) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
      linarith
    · push Not at hsmall
      have hgen := within_date_gain_nonneg (x := x) (p := p) (q := q) (k' := k)
        hε hδ hα hk le_rfl hq0 hq1
      have hstep_diff : ∀ y : ℝ, potF ε δ y α (k + 1) - potF ε δ y α k =
          (ε / 24) * δ ^ 2 * |y| := by
        intro y; unfold potF; push_cast; ring
      have hinv2 : 1 / (2 * δ) ≤ 1 / δ - 2 := by
        have h1 : 2 ≤ 1 / (2 * δ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : 1 / δ = 1 / (2 * δ) + 1 / (2 * δ) := by
          field_simp [hδ.ne']; ring
        linarith
      have hbig : ∀ z : ℝ, |z| ≤ 1 → 1 / (2 * δ) ≤ |x + z| := by
        intro z hz
        have htri : |x| - |z| ≤ |x + z| := by
          have := abs_add_le (x + z) (-z)
          rw [add_neg_cancel_right, abs_neg] at this
          linarith
        linarith
      have hstep_ge : ∀ z : ℝ, |z| ≤ 1 →
          ε * δ / 48 ≤ potF ε δ (x + z) α (k + 1) - potF ε δ (x + z) α k := by
        intro z hz
        rw [hstep_diff]
        have h1 := hbig z hz
        have hmul : (ε / 24) * δ ^ 2 * (1 / (2 * δ)) = ε * δ / 48 := by
          field_simp [hδ.ne']; ring
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have he1 := hstep_ge _ hz1
      have he2 := hstep_ge _ hz2
      have hcomb :
          q * (potF ε δ (x + signOf p q * (p - 1)) α (k + 1) - potF ε δ x α k) +
          (1 - q) * (potF ε δ (x + signOf p q * p) α (k + 1) - potF ε δ x α k) =
          (q * (potF ε δ (x + signOf p q * (p - 1)) α k - potF ε δ x α k) +
            (1 - q) * (potF ε δ (x + signOf p q * p) α k - potF ε δ x α k)) +
          (q * (potF ε δ (x + signOf p q * (p - 1)) α (k + 1) -
              potF ε δ (x + signOf p q * (p - 1)) α k) +
            (1 - q) * (potF ε δ (x + signOf p q * p) α (k + 1) -
              potF ε δ (x + signOf p q * p) α k)) := by ring
      rw [hcomb]
      have hgen0 : 0 ≤ q * (potF ε δ (x + signOf p q * (p - 1)) α k - potF ε δ x α k) +
          (1 - q) * (potF ε δ (x + signOf p q * p) α k - potF ε δ x α k) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) hgen
      have he_avg : ε * δ / 48 ≤
          q * (potF ε δ (x + signOf p q * (p - 1)) α (k + 1) -
              potF ε δ (x + signOf p q * (p - 1)) α k) +
          (1 - q) * (potF ε δ (x + signOf p q * p) α (k + 1) -
              potF ε δ (x + signOf p q * p) α k) := by nlinarith
      have hεδ : 0 ≤ ε * δ := mul_nonneg hε hδ.le
      linarith

end HuberPotential

/-! ## Section 2: Batched Bernoulli Construction & Future-Return Accounting (`L2`, Eq. 15) -/

section BatchedBernoulli

/-- Auxiliary shift in `{-2δ, 0, +2δ}` with weights `1/4, 1/2, 1/4`. -/
inductive AuxSign
  | neg | zero | pos
  deriving DecidableEq

instance : Fintype AuxSign where
  elems := {AuxSign.neg, AuxSign.zero, AuxSign.pos}
  complete := fun s => by cases s <;> simp

noncomputable def auxProb : AuxSign → ℝ
  | .neg => 1 / 4
  | .zero => 1 / 2
  | .pos => 1 / 4

lemma auxProb_nonneg (s : AuxSign) : 0 ≤ auxProb s := by
  cases s <;> norm_num [auxProb]

lemma auxProb_pos (s : AuxSign) : 0 < auxProb s := by
  cases s <;> norm_num [auxProb]

lemma sum_auxProb_eq_one : ∑ s : AuxSign, auxProb s = 1 := by
  have h : (Finset.univ : Finset AuxSign) = {AuxSign.neg, AuxSign.zero, AuxSign.pos} := rfl
  rw [h]
  simp [auxProb]
  norm_num

noncomputable def deltaVal (n : ℕ) : ℝ := 1 / (16 * (n : ℝ))

def batchSize (n : ℕ) : ℕ := 16 * n ^ 2

noncomputable def cellCenter (n : ℕ) (i : Fin n) : ℝ :=
  1 / 4 + (2 * (i.val : ℝ) + 1) / (4 * (n : ℝ))

noncomputable def cellMean (n : ℕ) (i : Fin n) : AuxSign → ℝ
  | .neg => cellCenter n i - 2 * deltaVal n
  | .zero => cellCenter n i
  | .pos => cellCenter n i + 2 * deltaVal n

lemma deltaVal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < deltaVal n := by
  unfold deltaVal; positivity

lemma deltaVal_le_quarter {n : ℕ} (hn : 1 ≤ n) : deltaVal n ≤ 1 / 4 := by
  unfold deltaVal
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma batchSize_pos {n : ℕ} (hn : 1 ≤ n) : 0 < batchSize n := by
  unfold batchSize; positivity

lemma batchSize_mul_delta {n : ℕ} (hn : 1 ≤ n) :
    (batchSize n : ℝ) * deltaVal n = (n : ℝ) := by
  unfold batchSize deltaVal
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn0]

lemma batchSize_mul_delta_sq {n : ℕ} (hn : 1 ≤ n) :
    (batchSize n : ℝ) * (deltaVal n) ^ 2 = 1 / 16 := by
  unfold batchSize deltaVal
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn0]

lemma cellMean_bounds {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (s : AuxSign) :
    1 / 4 ≤ cellMean n i s ∧ cellMean n i s ≤ 3 / 4 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hi_lo : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hi_hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have h1 : 1 / 4 + 2 * deltaVal n ≤ cellCenter n i - 2 * deltaVal n := by
    unfold cellCenter deltaVal
    have : 2 * (1 / (16 * (n : ℝ))) + 2 * (1 / (16 * (n : ℝ))) = 1 / (4 * (n : ℝ)) := by
      field_simp [hn0.ne']; ring
    have : 1 / (4 * (n : ℝ)) ≤ (2 * (i.val : ℝ) + 1) / (4 * (n : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h2 : cellCenter n i + 2 * deltaVal n ≤ 3 / 4 - 2 * deltaVal n := by
    unfold cellCenter deltaVal
    have h4 : 2 * (1 / (16 * (n : ℝ))) + 2 * (1 / (16 * (n : ℝ))) = 1 / (4 * (n : ℝ)) := by
      field_simp [hn0.ne']; ring
    have hnum : (2 * (i.val : ℝ) + 1) / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) ≤ 1 / 2 := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hδ : 0 < deltaVal n := deltaVal_pos hn
  cases s <;> unfold cellMean <;> constructor <;> linarith

lemma cellCenter_sub_ge {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i < j) :
    8 * deltaVal n ≤ cellCenter n j - cellCenter n i := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiff : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
  unfold cellCenter deltaVal
  have h1 : 8 * (1 / (16 * (n : ℝ))) = 2 / (4 * (n : ℝ)) := by
    field_simp [hn0.ne']; ring
  rw [h1]
  have h2 : (1 / 4 + (2 * (j.val : ℝ) + 1) / (4 * (n : ℝ))) -
      (1 / 4 + (2 * (i.val : ℝ) + 1) / (4 * (n : ℝ))) =
      (2 * ((j.val : ℝ) - (i.val : ℝ))) / (4 * (n : ℝ)) := by ring
  rw [h2]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma cellMean_strict_mono {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i < j)
    (s1 s2 : AuxSign) : cellMean n i s1 < cellMean n j s2 := by
  have hsep := cellCenter_sub_ge hn hij
  have hδ : 0 < deltaVal n := deltaVal_pos hn
  have hi : cellMean n i s1 ≤ cellCenter n i + 2 * deltaVal n := by
    cases s1 <;> unfold cellMean <;> linarith
  have hj : cellCenter n j - 2 * deltaVal n ≤ cellMean n j s2 := by
    cases s2 <;> unfold cellMean <;> linarith
  linarith

/-- Core cell `i(p)` if `|p - c_i| ≤ δ`, unique since centers are `8δ` apart. -/
noncomputable def coreCell (n : ℕ) (p : ℝ) : Option (Fin n) :=
  if h : ∃ i : Fin n, |p - cellCenter n i| ≤ deltaVal n then some h.choose else none

lemma coreCell_unique_cell {n : ℕ} (hn : 1 ≤ n) {p : ℝ} {i j : Fin n}
    (hi : |p - cellCenter n i| ≤ deltaVal n) (hj : |p - cellCenter n j| ≤ deltaVal n) :
    i = j := by
  by_contra hne
  have hδ : 0 < deltaVal n := deltaVal_pos hn
  have htri : |cellCenter n i - cellCenter n j| ≤ 2 * deltaVal n := by
    have := abs_sub_le (cellCenter n i) p (cellCenter n j)
    rw [abs_sub_comm (cellCenter n i) p] at this
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsep := cellCenter_sub_ge hn hlt
    have habs : cellCenter n j - cellCenter n i ≤ |cellCenter n i - cellCenter n j| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have hsep := cellCenter_sub_ge hn hgt
    have habs : cellCenter n i - cellCenter n j ≤ |cellCenter n i - cellCenter n j| :=
      le_abs_self _
    linarith

lemma coreCell_eq_some_iff {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (i : Fin n) :
    coreCell n p = some i ↔ |p - cellCenter n i| ≤ deltaVal n := by
  unfold coreCell
  split_ifs with h
  · constructor
    · intro heq
      have hch : h.choose = i := Option.some.inj heq
      exact hch ▸ h.choose_spec
    · intro hi
      congr 1
      exact coreCell_unique_cell hn h.choose_spec hi
  · constructor
    · intro heq; exact absurd heq (by simp)
    · intro hi; exact absurd ⟨i, hi⟩ h

lemma coreCell_bracket {n : ℕ} (hn : 1 ≤ n) {p : ℝ} {i : Fin n} (hcore : coreCell n p = some i) :
    cellMean n i .neg < p ∧ p < cellMean n i .pos := by
  have hi := (coreCell_eq_some_iff hn p i).mp hcore
  have hδ := deltaVal_pos hn
  have hb := abs_le.mp hi
  unfold cellMean
  constructor <;> linarith

/-- Finite latent state space: word `w` together with auxiliary shifts `ξ` for all `m` batches. -/
abbrev Latent (n m : ℕ) : Type := Word n m × (Fin m → AuxSign)

noncomputable def latentWeight {n m : ℕ} (P' : WordLaw n m) (ω : Latent n m) : ℝ :=
  P'.prob ω.1 * ∏ r : Fin m, auxProb (ω.2 r)

lemma latentWeight_nonneg {n m : ℕ} (P' : WordLaw n m) (ω : Latent n m) :
    0 ≤ latentWeight P' ω :=
  mul_nonneg (P'.nonneg ω.1) (Finset.prod_nonneg fun r _ => auxProb_nonneg (ω.2 r))

lemma sum_auxSign_prod_eq_one (m : ℕ) :
    ∑ ξ : Fin m → AuxSign, ∏ r : Fin m, auxProb (ξ r) = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin m) (s : AuxSign) => auxProb s)
  rw [← h]
  simp [sum_auxProb_eq_one]

lemma sum_latentWeight_eq_one {n m : ℕ} (P' : WordLaw n m) :
    ∑ ω : Latent n m, latentWeight P' ω = 1 := by
  unfold Latent latentWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_auxSign_prod_eq_one, mul_one]
  exact P'.sum_eq_one

/-- `H_t` revealed history: pairs `(w_k, ξ_k)` for `k < min (t/b + 1) w.length`. -/
def histAt {n m T : ℕ} (t : Fin T) (ω : Latent n m) : List (Fin n × AuxSign) :=
  let len := min (t.val / batchSize n + 1) ω.1.1.length
  List.ofFn fun k : Fin len =>
    (ω.1.1[k.val]'(lt_of_lt_of_le k.isLt (min_le_right _ _)),
     ω.2 ⟨k.val, lt_of_lt_of_le k.isLt (le_trans (min_le_right _ _) ω.1.2)⟩)

lemma histAt_length {n m T : ℕ} (t : Fin T) (ω : Latent n m) :
    (histAt t ω).length = min (t.val / batchSize n + 1) ω.1.1.length := by
  simp [histAt]

lemma histAt_take_of_le {n m T : ℕ} {t1 t2 : Fin T} (hle : t1 ≤ t2) (ω : Latent n m) :
    histAt t1 ω = (histAt t2 ω).take (t1.val / batchSize n + 1) := by
  have hdiv : t1.val / batchSize n + 1 ≤ t2.val / batchSize n + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_right hle)
  apply List.ext_getElem
  · simp only [histAt_length, List.length_take]
    omega
  · intro i h1 h2
    simp only [histAt, List.getElem_take, List.getElem_ofFn]

lemma histAt_eq_of_le {n m T : ℕ} {t1 t2 : Fin T} (hle : t1 ≤ t2) {ω1 ω2 : Latent n m}
    (heq : histAt t2 ω1 = histAt t2 ω2) : histAt t1 ω1 = histAt t1 ω2 := by
  rw [histAt_take_of_le hle ω1, histAt_take_of_le hle ω2, heq]

/-- Mean `q_t` determined directly by `histAt t ω`. -/
noncomputable def qOfHist (n : ℕ) (h : List (Fin n × AuxSign)) : ℝ :=
  match h.getLast? with
  | none => 1 / 2
  | some (i, s) => cellMean n i s

noncomputable def qAt {n m T : ℕ} (t : Fin T) (ω : Latent n m) : ℝ :=
  qOfHist n (histAt t ω)

lemma qOfHist_bounds {n : ℕ} (hn : 1 ≤ n) (h : List (Fin n × AuxSign)) :
    1 / 4 ≤ qOfHist n h ∧ qOfHist n h ≤ 3 / 4 := by
  unfold qOfHist
  cases h.getLast? with
  | none => norm_num
  | some p => exact cellMean_bounds hn p.1 p.2

lemma qAt_bounds {n m T : ℕ} (hn : 1 ≤ n) (t : Fin T) (ω : Latent n m) :
    1 / 4 ≤ qAt t ω ∧ qAt t ω ≤ 3 / 4 :=
  qOfHist_bounds hn _

lemma histAt_getLast_of_genuine {n m T : ℕ} {t : Fin T} {ω : Latent n m}
    (hlt : t.val / batchSize n < ω.1.1.length) :
    (histAt t ω).getLast? =
      some (ω.1.1[t.val / batchSize n]'hlt,
            ω.2 ⟨t.val / batchSize n, lt_of_lt_of_le hlt ω.1.2⟩) := by
  have hlen : (histAt t ω).length = t.val / batchSize n + 1 := by
    rw [histAt_length]; omega
  have hne : histAt t ω ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  have hmin : min (t.val / batchSize n + 1) ω.1.1.length - 1 = t.val / batchSize n := by
    rw [min_eq_left hlt, Nat.add_sub_cancel]
  simp only [histAt, List.getElem_ofFn, List.length_ofFn, Option.some.injEq, hmin]

lemma histAt_eq_of_padding {n m T : ℕ} {t u : Fin T} (hle : t ≤ u) {ω : Latent n m}
    (hpad : ω.1.1.length ≤ t.val / batchSize n) :
    histAt u ω = histAt t ω := by
  have hdiv : t.val / batchSize n ≤ u.val / batchSize n := Nat.div_le_div_right hle
  apply List.ext_getElem
  · simp only [histAt_length]; omega
  · intro i h1 h2
    simp only [histAt, List.getElem_ofFn]

/-- Event `B_t`: start of a genuine batch of `i(p)` (determined by `histAt t ω`). -/
def isBOfHist (n : ℕ) (p : ℝ) (t_val : ℕ) (h : List (Fin n × AuxSign)) : Prop :=
  t_val % batchSize n = 0 ∧ h.length = t_val / batchSize n + 1 ∧
    h.getLast?.map Prod.fst = coreCell n p

def BAt {n m T : ℕ} (p : ℝ) (t : Fin T) (ω : Latent n m) : Prop :=
  isBOfHist n p t.val (histAt t ω)

/-- Event: genuine center date (determined by `histAt t ω`). -/
def isCenterOfHist (n : ℕ) (t_val : ℕ) (h : List (Fin n × AuxSign)) : Prop :=
  h.length = t_val / batchSize n + 1 ∧ h.getLast?.map Prod.snd = some AuxSign.zero

def isCenterAt {n m T : ℕ} (t : Fin T) (ω : Latent n m) : Prop :=
  isCenterOfHist n t.val (histAt t ω)

/-- Event: genuine center date of `i(p)` (used to increment counter `k`). -/
def isCoreCenterOfHist (n : ℕ) (p : ℝ) (t_val : ℕ) (h : List (Fin n × AuxSign)) : Prop :=
  isCenterOfHist n t_val h ∧ h.getLast?.map Prod.fst = coreCell n p

def isCoreCenterAt {n m T : ℕ} (p : ℝ) (t : Fin T) (ω : Latent n m) : Prop :=
  isCoreCenterOfHist n p t.val (histAt t ω)

lemma isCoreCenterAt_iff_abs_le {n m T : ℕ} (hn : 1 ≤ n) (p : ℝ) {t : Fin T} {ω : Latent n m}
    (hc : isCenterAt t ω) :
    isCoreCenterAt p t ω ↔ |p - qAt t ω| ≤ deltaVal n := by
  unfold isCoreCenterAt isCoreCenterOfHist
  unfold isCenterAt at hc
  unfold isCenterOfHist at hc ⊢
  have hlt : t.val / batchSize n < ω.1.1.length := by
    have := hc.1; rw [histAt_length] at this; omega
  have hgl := histAt_getLast_of_genuine hlt
  have hs : ω.2 ⟨t.val / batchSize n, lt_of_lt_of_le hlt ω.1.2⟩ = AuxSign.zero := by
    have h2 := hc.2
    rw [hgl] at h2
    simpa using h2
  have hq : qAt t ω = cellCenter n (ω.1.1[t.val / batchSize n]'hlt) := by
    unfold qAt qOfHist
    rw [hgl, hs]
    rfl
  rw [hq, hgl]
  simp only [Option.map_some, hc, hs, true_and]
  rw [eq_comm, coreCell_eq_some_iff hn]

/-- Sign `s_t(p, ω) ∈ {-1, +1}` (determined by `histAt t ω`). -/
noncomputable def signOfHist (n : ℕ) (p : ℝ) (h : List (Fin n × AuxSign)) : ℝ :=
  signOf p (qOfHist n h)

noncomputable def signAt {n m T : ℕ} (p : ℝ) (t : Fin T) (ω : Latent n m) : ℝ :=
  signOfHist n p (histAt t ω)

def constSign {n m T : ℕ} (p : ℝ) (t j : Fin T) (ω : Latent n m) : Prop :=
  ∀ u : Fin T, t ≤ u → u ≤ j → signAt p u ω = signAt p t ω

def constSignAll {n m T : ℕ} (p : ℝ) (t : Fin T) (ω : Latent n m) : Prop :=
  ∀ u : Fin T, t ≤ u → signAt p u ω = signAt p t ω

/-- Finite-sum mass and conditional expectation / probability given `histAt t`. -/
noncomputable def histMass {n m T : ℕ} (P' : WordLaw n m) (t : Fin T)
    (h : List (Fin n × AuxSign)) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h), latentWeight P' ω

noncomputable def condExpHist {n m T : ℕ} (P' : WordLaw n m) (t : Fin T)
    (f : Latent n m → ℝ) (h : List (Fin n × AuxSign)) : ℝ :=
  if histMass P' t h = 0 then 0
  else (∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
          latentWeight P' ω * f ω) / histMass P' t h

noncomputable def condProbHist {n m T : ℕ} (P' : WordLaw n m) (t : Fin T)
    (E : Latent n m → Prop) (h : List (Fin n × AuxSign)) : ℝ :=
  condExpHist P' t (fun ω => if E ω then 1 else 0) h

lemma histMass_nonneg {n m T : ℕ} (P' : WordLaw n m) (t : Fin T) (h : List (Fin n × AuxSign)) :
    0 ≤ histMass P' t h :=
  Finset.sum_nonneg fun ω _ => latentWeight_nonneg P' ω

lemma latentWeight_eq_zero_of_histMass_eq_zero {n m T : ℕ} (P' : WordLaw n m)
    {t : Fin T} {h : List (Fin n × AuxSign)} (h0 : histMass P' t h = 0)
    {ω : Latent n m} (hω : histAt t ω = h) : latentWeight P' ω = 0 := by
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => latentWeight_nonneg P' x).mp h0
  exact hsum ω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hω⟩)

lemma condExpHist_mul_histMass {n m T : ℕ} (P' : WordLaw n m) (t : Fin T)
    (f : Latent n m → ℝ) (h : List (Fin n × AuxSign)) :
    histMass P' t h * condExpHist P' t f h =
      ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
        latentWeight P' ω * f ω := by
  unfold condExpHist
  split_ifs with h0
  · rw [h0, zero_mul]
    symm
    refine Finset.sum_eq_zero fun ω hω => ?_
    have hw := latentWeight_eq_zero_of_histMass_eq_zero P' h0 (Finset.mem_filter.mp hω).2
    rw [hw, zero_mul]
  · rw [mul_div_cancel₀ _ h0]

/-- Finite-sum tower property for `condExpHist`. -/
lemma condExpHist_tower {n m T : ℕ} (P' : WordLaw n m) {t1 t2 : Fin T} (hle : t1 ≤ t2)
    (f : Latent n m → ℝ) (g : List (Fin n × AuxSign) → ℝ) (h1 : List (Fin n × AuxSign)) :
    condExpHist P' t1 (fun ω => g (histAt t2 ω) * condExpHist P' t2 f (histAt t2 ω)) h1 =
      condExpHist P' t1 (fun ω => g (histAt t2 ω) * f ω) h1 := by
  rw [condExpHist, condExpHist]
  split_ifs with h0
  · rfl
  · congr 1
    let S1 := Finset.univ.filter (fun ω : Latent n m => histAt t1 ω = h1)
    let H2 := S1.image (histAt t2)
    have hpart : ∀ F : Latent n m → ℝ,
        ∑ ω ∈ S1, F ω =
          ∑ h2 ∈ H2, ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t2 ω = h2), F ω := by
      intro F
      rw [← Finset.sum_fiberwise_of_maps_to (s := S1) (t := H2) (g := histAt t2)
        (fun ω hω => Finset.mem_image_of_mem _ hω)]
      refine Finset.sum_congr rfl fun h2 hh2 => ?_
      rcases Finset.mem_image.mp hh2 with ⟨ω0, hω0, rfl⟩
      have hω0_1 : histAt t1 ω0 = h1 := (Finset.mem_filter.mp hω0).2
      congr 1
      ext ω
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h2eq
        exact ⟨(histAt_eq_of_le hle h2eq).trans hω0_1, h2eq⟩
    rw [hpart, hpart]
    refine Finset.sum_congr rfl fun h2 _ => ?_
    have hlhs : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t2 ω = h2),
        latentWeight P' ω * (g (histAt t2 ω) * condExpHist P' t2 f (histAt t2 ω)) =
        g h2 * (histMass P' t2 h2 * condExpHist P' t2 f h2) := by
      calc
        ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t2 ω = h2),
            latentWeight P' ω * (g (histAt t2 ω) * condExpHist P' t2 f (histAt t2 ω))
          = ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t2 ω = h2),
              latentWeight P' ω * (g h2 * condExpHist P' t2 f h2) := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            rw [(Finset.mem_filter.mp hω).2]
        _ = (∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t2 ω = h2),
              latentWeight P' ω) * (g h2 * condExpHist P' t2 f h2) := by
            rw [Finset.sum_mul]
        _ = g h2 * (histMass P' t2 h2 * condExpHist P' t2 f h2) := by
            unfold histMass; ring
    rw [hlhs, condExpHist_mul_histMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.mp hω).2]; ring

lemma condProbHist_le_one {n m T : ℕ} (P' : WordLaw n m) (t : Fin T)
    (E : Latent n m → Prop) (h : List (Fin n × AuxSign)) :
    condProbHist P' t E h ≤ 1 := by
  unfold condProbHist condExpHist
  dsimp only
  split_ifs with h0
  · norm_num
  · have hpos : 0 < histMass P' t h := lt_of_le_of_ne (histMass_nonneg P' t h) (Ne.symm h0)
    rw [div_le_one hpos]
    unfold histMass
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs <;> linarith [latentWeight_nonneg P' ω]

lemma condProbHist_nonneg {n m T : ℕ} (P' : WordLaw n m) (t : Fin T)
    (E : Latent n m → Prop) (h : List (Fin n × AuxSign)) :
    0 ≤ condProbHist P' t E h := by
  unfold condProbHist condExpHist
  dsimp only
  split_ifs with h0
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun ω _ => ?_) (histMass_nonneg P' t h)
    split_ifs <;> linarith [latentWeight_nonneg P' ω]

lemma condProbHist_mono {n m T : ℕ} (P' : WordLaw n m) (t : Fin T)
    {E1 E2 : Latent n m → Prop} (h : List (Fin n × AuxSign))
    (himp : ∀ ω, histAt t ω = h → E1 ω → E2 ω) :
    condProbHist P' t E1 h ≤ condProbHist P' t E2 h := by
  unfold condProbHist condExpHist
  dsimp only
  split_ifs with h0
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (histMass_nonneg P' t h)
    refine Finset.sum_le_sum fun ω hω => ?_
    have hωh : histAt t ω = h := (Finset.mem_filter.mp hω).2
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (himp ω hωh h1) h2
    · linarith [latentWeight_nonneg P' ω]
    · exact le_rfl

/-- Factor `histAt t (w, ξ) = h` into word prefix condition and auxiliary-sign condition
    when `h` is in a genuine batch (`h.length = t/b + 1`). -/
lemma histAt_eq_iff_genuine {n m T : ℕ} {t : Fin T} {h : List (Fin n × AuxSign)}
    (hlen : h.length = t.val / batchSize n + 1) (hle : h.length ≤ m) (ω : Latent n m) :
    histAt t ω = h ↔
      (h.map Prod.fst) <+: ω.1.1 ∧
      (∀ k : Fin h.length, ω.2 ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = h[k.val].2) := by
  constructor
  · intro heq
    have hlen_ω : (histAt t ω).length = h.length := congrArg List.length heq
    rw [histAt_length] at hlen_ω
    have hle_w : h.length ≤ ω.1.1.length := by omega
    constructor
    · refine ⟨ω.1.1.drop h.length, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_append, List.length_map, List.length_drop]; omega
      · intro i hi1 hi2
        by_cases hilt : i < h.length
        · have hi_map : i < (h.map Prod.fst).length := by simpa using hilt
          rw [List.getElem_append_left hi_map, List.getElem_map]
          have hi_hist : i < (histAt t ω).length := by rw [histAt_length]; omega
          have hget := congrArg (fun l : List (Fin n × AuxSign) => l[i]?) heq
          rw [List.getElem?_eq_getElem hi_hist, List.getElem?_eq_getElem hilt,
            Option.some.injEq] at hget
          have hfst := congrArg Prod.fst hget.symm
          simpa [histAt] using hfst
        · have hi_map : (h.map Prod.fst).length ≤ i := by simpa using hilt
          rw [List.getElem_append_right hi_map, List.getElem_drop]
          congr 1; simp; omega
    · intro k
      have hk1 : k.val < (histAt t ω).length := by rw [histAt_length]; omega
      have hget := congrArg (fun l : List (Fin n × AuxSign) => l[k.val]?) heq
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem k.isLt,
        Option.some.injEq] at hget
      have hsnd := congrArg Prod.snd hget
      simpa [histAt] using hsnd
  · rintro ⟨hpref, haux⟩
    have hle_w : h.length ≤ ω.1.1.length := by
      have := hpref.length_le; simpa using this
    apply List.ext_getElem
    · rw [histAt_length]; omega
    · intro i hi1 hi2
      simp only [histAt, List.getElem_ofFn]
      rcases hpref with ⟨s, hs⟩
      have hfst : ω.1.1[i]'(lt_of_lt_of_le hi2 hle_w) = (h[i]'hi2).1 := by
        have hget := congrArg (fun l : List (Fin n) => l[i]?) hs
        have hi_map : i < (h.map Prod.fst).length := by simpa using hi2
        rw [List.getElem?_append_left hi_map, List.getElem?_eq_getElem hi_map,
          List.getElem?_eq_getElem (lt_of_lt_of_le hi2 hle_w)] at hget
        simpa [List.getElem_map] using Option.some.inj hget.symm
      have hsnd : ω.2 ⟨i, lt_of_lt_of_le hi2 hle⟩ = (h[i]'hi2).2 := haux ⟨i, hi2⟩
      exact Prod.ext hfst hsnd

lemma sum_latentWeight_genuine_factor {n m T : ℕ} (P' : WordLaw n m) {t : Fin T}
    {h : List (Fin n × AuxSign)} (hlen : h.length = t.val / batchSize n + 1) (hle : h.length ≤ m)
    (Q : Word n m → Prop) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h ∧ Q ω.1), latentWeight P' ω =
      (∑ w ∈ Finset.univ.filter (fun w : Word n m => (h.map Prod.fst) <+: w.1 ∧ Q w), P'.prob w) *
      (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → AuxSign =>
          ∀ k : Fin h.length, ξ ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = h[k.val].2),
        ∏ r : Fin m, auxProb (ξ r)) := by
  rw [Finset.sum_filter,
    show (Finset.univ : Finset (Latent n m)) = Finset.univ ×ˢ Finset.univ from rfl,
    Finset.sum_product, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : (h.map Prod.fst) <+: w.1 ∧ Q w
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hw hn), Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hiff := histAt_eq_iff_genuine hlen hle (w, ξ)
    by_cases hξ : ∀ k : Fin h.length, ξ ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = h[k.val].2
    · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hiff.mpr ⟨hw.1, hξ⟩, hw.2⟩ hn),
        ite_eq_left_iff.mpr (fun hn => absurd hξ hn)]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h1 => absurd (hiff.mp h1.1).2 hξ),
        ite_eq_right_iff.mpr (fun h1 => absurd h1 hξ), mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 hw), zero_mul]
    refine Finset.sum_eq_zero fun ξ _ => ?_
    have hiff := histAt_eq_iff_genuine hlen hle (w, ξ)
    rw [ite_eq_right_iff.mpr (fun h1 => absurd ⟨(hiff.mp h1.1).1, h1.2⟩ hw)]

lemma condProbHist_strictRight_ge {n m T : ℕ} {P' : WordLaw n m} {ε : ℝ}
    (hR : ∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h)
    {t : Fin T} {h : List (Fin n × AuxSign)} (hpos : 0 < histMass P' t h)
    (hlen : h.length = t.val / batchSize n + 1) :
    ∃ h_word : NeWord n m, h_word.1 = h.map Prod.fst ∧
      ε ≤ condProbHist P' t (fun ω => hasStrictRight h_word ω.1) h := by
  have hex : ∃ ω : Latent n m, histAt t ω = h := by
    by_contra hnone
    push Not at hnone
    have : histMass P' t h = 0 := by
      unfold histMass
      exact Finset.sum_eq_zero fun ω hω => absurd (Finset.mem_filter.mp hω).2 (hnone ω)
    linarith
  rcases hex with ⟨ω0, hω0⟩
  have hle : h.length ≤ m := by
    rw [← hω0, histAt_length]; exact le_trans (min_le_right _ _) ω0.1.2
  let h_word : NeWord n m := ⟨h.map Prod.fst, by simp [hlen], by simp; exact hle⟩
  refine ⟨h_word, rfl, ?_⟩
  unfold condProbHist condExpHist
  rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hpos.ne'), le_div_iff₀ hpos]
  have hlhs : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
      latentWeight P' ω * (if hasStrictRight h_word ω.1 then 1 else 0) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h ∧ hasStrictRight h_word ω.1),
        latentWeight P' ω := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp_all
  rw [hlhs, sum_latentWeight_genuine_factor P' hlen hle (hasStrictRight h_word)]
  have hmass_eq : histMass P' t h = prefMass P' h_word *
      (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → AuxSign =>
          ∀ k : Fin h.length, ξ ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = h[k.val].2),
        ∏ r : Fin m, auxProb (ξ r)) := by
    have hfac := sum_latentWeight_genuine_factor P' hlen hle (fun _ => True)
    simpa [histMass, prefMass, h_word] using hfac
  have hr_eq : ∑ w ∈ Finset.univ.filter (fun w : Word n m => (h.map Prod.fst) <+: w.1 ∧ hasStrictRight h_word w),
      P'.prob w = rMass P' h_word := by
    unfold rMass
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_word]
    exact ⟨fun hw => hw.2, fun hw => ⟨by rcases hw with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩, hw⟩⟩
  rw [hmass_eq, hr_eq, ← mul_assoc]
  have haux_nonneg : 0 ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → AuxSign =>
      ∀ k : Fin h.length, ξ ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = h[k.val].2),
      ∏ r : Fin m, auxProb (ξ r) :=
    Finset.sum_nonneg fun ξ _ => Finset.prod_nonneg fun r _ => auxProb_nonneg (ξ r)
  exact mul_le_mul_of_nonneg_right (hR h_word) haux_nonneg

lemma condProbHist_strictLeft_ge {n m T : ℕ} {P' : WordLaw n m} {ε : ℝ}
    (hL : ∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h)
    {t : Fin T} {h : List (Fin n × AuxSign)} (hpos : 0 < histMass P' t h)
    (hlen : h.length = t.val / batchSize n + 1) :
    ∃ h_word : NeWord n m, h_word.1 = h.map Prod.fst ∧
      ε ≤ condProbHist P' t (fun ω => hasStrictLeft h_word ω.1) h := by
  have hex : ∃ ω : Latent n m, histAt t ω = h := by
    by_contra hnone
    push Not at hnone
    have : histMass P' t h = 0 := by
      unfold histMass
      exact Finset.sum_eq_zero fun ω hω => absurd (Finset.mem_filter.mp hω).2 (hnone ω)
    linarith
  rcases hex with ⟨ω0, hω0⟩
  have hle : h.length ≤ m := by
    rw [← hω0, histAt_length]; exact le_trans (min_le_right _ _) ω0.1.2
  let h_word : NeWord n m := ⟨h.map Prod.fst, by simp [hlen], by simp; exact hle⟩
  refine ⟨h_word, rfl, ?_⟩
  unfold condProbHist condExpHist
  rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hpos.ne'), le_div_iff₀ hpos]
  have hlhs : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
      latentWeight P' ω * (if hasStrictLeft h_word ω.1 then 1 else 0) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h ∧ hasStrictLeft h_word ω.1),
        latentWeight P' ω := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp_all
  rw [hlhs, sum_latentWeight_genuine_factor P' hlen hle (hasStrictLeft h_word)]
  have hmass_eq : histMass P' t h = prefMass P' h_word *
      (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → AuxSign =>
          ∀ k : Fin h.length, ξ ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = h[k.val].2),
        ∏ r : Fin m, auxProb (ξ r)) := by
    have hfac := sum_latentWeight_genuine_factor P' hlen hle (fun _ => True)
    simpa [histMass, prefMass, h_word] using hfac
  have hl_eq : ∑ w ∈ Finset.univ.filter (fun w : Word n m => (h.map Prod.fst) <+: w.1 ∧ hasStrictLeft h_word w),
      P'.prob w = lMass P' h_word := by
    unfold lMass
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_word]
    exact ⟨fun hw => hw.2, fun hw => ⟨by rcases hw with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩, hw⟩⟩
  rw [hmass_eq, hl_eq, ← mul_assoc]
  have haux_nonneg : 0 ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → AuxSign =>
      ∀ k : Fin h.length, ξ ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = h[k.val].2),
      ∏ r : Fin m, auxProb (ξ r) :=
    Finset.sum_nonneg fun ξ _ => Finset.prod_nonneg fun r _ => auxProb_nonneg (ξ r)
  exact mul_le_mul_of_nonneg_right (hL h_word) haux_nonneg

/-- Strict suffix in the direction preserving `signAt p t ω` implies `constSignAll p t ω`. -/
lemma strictSuffix_implies_constSignAll {n m T : ℕ} (hn : 1 ≤ n) (p : ℝ) {t : Fin T}
    {ω : Latent n m} {h_word : NeWord n m}
    (hlt : t.val / batchSize n < ω.1.1.length)
    (hhw : h_word.1 = (histAt t ω).map Prod.fst)
    (hsuf : if signAt p t ω = 1 then hasStrictLeft h_word ω.1 else hasStrictRight h_word ω.1) :
    constSignAll p t ω := by
  have hr_len : h_word.1.length = t.val / batchSize n + 1 := by
    rw [hhw, List.length_map, histAt_length]; omega
  have hlast : lastSym h_word = ω.1.1[t.val / batchSize n]'hlt := by
    unfold lastSym
    rw [List.getLast_eq_getElem]
    have hi : h_word.1.length - 1 = t.val / batchSize n := by omega
    have hget : h_word.1[h_word.1.length - 1] = ((histAt t ω).map Prod.fst)[t.val / batchSize n]'(by
        rw [List.length_map, histAt_length]; omega) := by
      congr 1
    rw [hget, List.getElem_map]
    simp [histAt]
  have hqt : qAt t ω = cellMean n (ω.1.1[t.val / batchSize n]'hlt)
      (ω.2 ⟨t.val / batchSize n, lt_of_lt_of_le hlt ω.1.2⟩) := by
    unfold qAt qOfHist
    rw [histAt_getLast_of_genuine hlt]
  intro u htu
  have hdiv_le : t.val / batchSize n ≤ u.val / batchSize n := Nat.div_le_div_right htu
  -- Determine cell index `k_u` of `qAt u ω`
  have hku : ∃ k : ℕ, ∃ hk : k < ω.1.1.length, t.val / batchSize n ≤ k ∧
      qAt u ω = cellMean n (ω.1.1[k]'hk) (ω.2 ⟨k, lt_of_lt_of_le hk ω.1.2⟩) := by
    by_cases hu : u.val / batchSize n < ω.1.1.length
    · exact ⟨u.val / batchSize n, hu, hdiv_le, by
        unfold qAt qOfHist; rw [histAt_getLast_of_genuine hu]⟩
    · push Not at hu
      have hne_w : ω.1.1.length - 1 < ω.1.1.length := by omega
      have hge_r : t.val / batchSize n ≤ ω.1.1.length - 1 := by omega
      refine ⟨ω.1.1.length - 1, hne_w, hge_r, ?_⟩
      unfold qAt qOfHist
      have hlen_u : (histAt u ω).length = ω.1.1.length := by rw [histAt_length]; omega
      have hne_u : histAt u ω ≠ [] := by intro h0; rw [h0] at hlen_u; simp at hlen_u; omega
      rw [List.getLast?_eq_some_getLast hne_u, List.getLast_eq_getElem]
      have hmin : min (u.val / batchSize n + 1) ω.1.1.length - 1 = ω.1.1.length - 1 := by
        rw [min_eq_right (by omega)]
      simp only [histAt, List.getElem_ofFn, List.length_ofFn, hmin]
  rcases hku with ⟨k, hk, hge_r, hqu⟩
  by_cases hkeq : k = t.val / batchSize n
  · subst hkeq
    unfold signAt signOfHist
    change signOf p (qAt u ω) = signOf p (qAt t ω)
    rw [hqu, hqt]
  · have hkgt : t.val / batchSize n < k := lt_of_le_of_ne hge_r (Ne.symm hkeq)
    by_cases hs : signAt p t ω = 1
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hs hn)] at hsuf
      rcases hsuf with ⟨s, hs_eq, hstrict⟩
      have hmem_s : ω.1.1[k]'hk ∈ s := by
        have hk_ge : h_word.1.length ≤ k := by omega
        have hk_sub : k - h_word.1.length < s.length := by
          have := congrArg List.length hs_eq
          simp only [List.length_append] at this; omega
        have hget := congrArg (fun l : List (Fin n) => l[k]?) hs_eq
        rw [List.getElem?_eq_getElem hk, List.getElem?_append_right hk_ge,
          List.getElem?_eq_getElem hk_sub] at hget
        rw [Option.some.inj hget]
        exact List.getElem_mem hk_sub
      have hlt_cell : ω.1.1[k]'hk < ω.1.1[t.val / batchSize n]'hlt := by
        rw [← hlast]; exact hstrict _ hmem_s
      have hq_lt : qAt u ω < qAt t ω := by
        rw [hqu, hqt]; exact cellMean_strict_mono hn hlt_cell _ _
      have hle_p : qAt t ω ≤ p := by
        unfold signAt signOfHist signOf at hs
        change (if qAt t ω ≤ p then (1 : ℝ) else -1) = 1 at hs
        by_contra hgt
        rw [ite_eq_right_iff.mpr (fun h => absurd h hgt)] at hs
        norm_num at hs
      rw [hs]
      change (if qAt u ω ≤ p then (1 : ℝ) else -1) = 1
      exact ite_eq_left_iff.mpr (fun hn => absurd (le_of_lt (lt_of_lt_of_le hq_lt hle_p)) hn)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)] at hsuf
      rcases hsuf with ⟨s, hs_eq, hstrict⟩
      have hmem_s : ω.1.1[k]'hk ∈ s := by
        have hk_ge : h_word.1.length ≤ k := by omega
        have hk_sub : k - h_word.1.length < s.length := by
          have := congrArg List.length hs_eq
          simp only [List.length_append] at this; omega
        have hget := congrArg (fun l : List (Fin n) => l[k]?) hs_eq
        rw [List.getElem?_eq_getElem hk, List.getElem?_append_right hk_ge,
          List.getElem?_eq_getElem hk_sub] at hget
        rw [Option.some.inj hget]
        exact List.getElem_mem hk_sub
      have hgt_cell : ω.1.1[t.val / batchSize n]'hlt < ω.1.1[k]'hk := by
        rw [← hlast]; exact hstrict _ hmem_s
      have hq_gt : qAt t ω < qAt u ω := by
        rw [hqu, hqt]; exact cellMean_strict_mono hn hgt_cell _ _
      have hlt_p : p < qAt t ω := by
        unfold signAt signOfHist signOf at hs
        change ¬ ((if qAt t ω ≤ p then (1 : ℝ) else -1) = 1) at hs
        by_contra hge
        push Not at hge
        exact hs (ite_eq_left_iff.mpr (fun hn => absurd hge hn))
      have hst_neg : signAt p t ω = -1 := by
        change (if qAt t ω ≤ p then (1 : ℝ) else -1) = -1
        exact ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt hlt_p))
      rw [hst_neg]
      change (if qAt u ω ≤ p then (1 : ℝ) else -1) = -1
      exact ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt (lt_trans hlt_p hq_gt)))

/-- Accounting quantities `a_t`, `d_t`, `α_t = a_t - d_t / 2` (Section 2). -/
noncomputable def aAt {n m T : ℕ} (P' : WordLaw n m) (p : ℝ) (t : Fin T)
    (h : List (Fin n × AuxSign)) : ℝ :=
  condProbHist P' t (constSignAll p t) h

noncomputable def dAt {n m T : ℕ} (P' : WordLaw n m) (ε p : ℝ) (t : Fin T)
    (h : List (Fin n × AuxSign)) : ℝ :=
  ε * ∑ j ∈ Finset.univ.filter (fun j : Fin T => t < j),
    condProbHist P' t (fun ω => constSign p t j ω ∧ BAt p j ω) h

noncomputable def alphaAt {n m T : ℕ} (P' : WordLaw n m) (ε p : ℝ) (t : Fin T)
    (h : List (Fin n × AuxSign)) : ℝ :=
  aAt P' p t h - dAt P' ε p t h / 2

lemma aAt_le_one {n m T : ℕ} (P' : WordLaw n m) (p : ℝ) (t : Fin T)
    (h : List (Fin n × AuxSign)) : aAt P' p t h ≤ 1 :=
  condProbHist_le_one P' t _ h

lemma dAt_nonneg {n m T : ℕ} (P' : WordLaw n m) {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) (t : Fin T)
    (h : List (Fin n × AuxSign)) : 0 ≤ dAt P' ε p t h :=
  mul_nonneg hε (Finset.sum_nonneg fun j _ => condProbHist_nonneg P' t _ h)

lemma aAt_ge_eps {n m T : ℕ} (hn : 1 ≤ n) {P' : WordLaw n m} {ε : ℝ}
    (hε1 : ε ≤ 1)
    (hR : ∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h)
    (hL : ∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h)
    (p : ℝ) {t : Fin T} {h : List (Fin n × AuxSign)} (hpos : 0 < histMass P' t h) :
    ε ≤ aAt P' p t h := by
  by_cases hgen : h.length = t.val / batchSize n + 1
  · by_cases hs : signOfHist n p h = 1
    · rcases condProbHist_strictLeft_ge hL hpos hgen with ⟨h_word, hhw, hge⟩
      refine le_trans hge (condProbHist_mono P' t h fun ω hω hleft => ?_)
      have hlt : t.val / batchSize n < ω.1.1.length := by
        have := congrArg List.length hω; rw [histAt_length] at this; omega
      have hst : signAt p t ω = 1 := by unfold signAt; rw [hω]; exact hs
      exact strictSuffix_implies_constSignAll hn p hlt (by rw [hω]; exact hhw)
        (by rw [ite_eq_left_iff.mpr (fun hn => absurd hst hn)]; exact hleft)
    · rcases condProbHist_strictRight_ge hR hpos hgen with ⟨h_word, hhw, hge⟩
      refine le_trans hge (condProbHist_mono P' t h fun ω hω hright => ?_)
      have hlt : t.val / batchSize n < ω.1.1.length := by
        have := congrArg List.length hω; rw [histAt_length] at this; omega
      have hst : signAt p t ω ≠ 1 := by unfold signAt; rw [hω]; exact hs
      exact strictSuffix_implies_constSignAll hn p hlt (by rw [hω]; exact hhw)
        (by rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 hst)]; exact hright)
  · -- Padding: histAt u ω = histAt t ω for all u ≥ t, so aAt = 1 ≥ ε
    have hconst : aAt P' p t h = 1 := by
      unfold aAt condProbHist condExpHist
      rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hpos.ne')]
      have hsum_eq : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
          latentWeight P' ω * (if constSignAll p t ω then 1 else 0) = histMass P' t h := by
        unfold histMass
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hωh : histAt t ω = h := (Finset.mem_filter.mp hω).2
        have hpad : ω.1.1.length ≤ t.val / batchSize n := by
          have := congrArg List.length hωh; rw [histAt_length] at this; omega
        have hcs : constSignAll p t ω := by
          intro u htu
          unfold signAt
          rw [histAt_eq_of_padding htu hpad]
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcs hn), mul_one]
      rw [hsum_eq, div_self hpos.ne']
    linarith

/-- Disjointness + conditional lower bound gives `d_t ≤ a_t`. -/
lemma dAt_le_aAt {n m T : ℕ} (hn : 1 ≤ n) {P' : WordLaw n m} {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hR : ∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h)
    (hL : ∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h)
    (p : ℝ) {t : Fin T} {h : List (Fin n × AuxSign)} (hpos : 0 < histMass P' t h) :
    dAt P' ε p t h ≤ aAt P' p t h := by
  -- Define for each j > t the event E_j(ω): constSign p t j ω ∧ BAt p j ω ∧ strict suffix from j
  let E : Fin T → Latent n m → Prop := fun j ω =>
    constSign p t j ω ∧ BAt p j ω ∧
    ∃ (hlt : j.val / batchSize n < ω.1.1.length) (h_word : NeWord n m),
      h_word.1 = (histAt j ω).map Prod.fst ∧
      (if signAt p j ω = 1 then hasStrictLeft h_word ω.1 else hasStrictRight h_word ω.1)
  have hE_sub : ∀ j : Fin T, t < j → ∀ ω : Latent n m, E j ω → constSignAll p t ω := by
    intro j htj ω ⟨hcs, _, hlt, h_word, hhw, hsuf⟩
    have hcs_j : constSignAll p j ω :=
      strictSuffix_implies_constSignAll hn p hlt hhw hsuf
    intro u htu
    rcases le_total u j with huj | hju
    · exact hcs u htu huj
    · exact (hcs_j u hju).trans (hcs j (le_of_lt htj) le_rfl)
  have hE_disj : ∀ j1 j2 : Fin T, t < j1 → t < j2 → j1 ≠ j2 →
      ∀ ω : Latent n m, ¬ (E j1 ω ∧ E j2 ω) := by
    intro j1 j2 _ _ hne ω ⟨h1, h2⟩
    have hlt_sym : ∀ a b : Fin T, a < b → E a ω → E b ω → False := by
      intro a b hab ⟨_, hBa, hlta, hwa, hhwa, hsufa⟩ ⟨_, hBb, hltb, _, _, _⟩
      have ha_mod : a.val % batchSize n = 0 := hBa.1
      have hb_mod : b.val % batchSize n = 0 := hBb.1
      have hdiv_lt : a.val / batchSize n < b.val / batchSize n := by
        have hbpos := batchSize_pos hn
        have hda := Nat.div_add_mod a.val (batchSize n)
        have hdb := Nat.div_add_mod b.val (batchSize n)
        have hab' : a.val < b.val := hab
        nlinarith
      have hlen_a : hwa.1.length = a.val / batchSize n + 1 := by
        rw [hhwa, List.length_map, histAt_length]; omega
      have hlast_a : lastSym hwa = ω.1.1[a.val / batchSize n]'hlta := by
        unfold lastSym
        rw [List.getLast_eq_getElem]
        have hi : hwa.1.length - 1 = a.val / batchSize n := by omega
        have hget : hwa.1[hwa.1.length - 1] = ((histAt a ω).map Prod.fst)[a.val / batchSize n]'(by
            rw [List.length_map, histAt_length]; omega) := by
          congr 1
        rw [hget, List.getElem_map]; simp [histAt]
      have hcell_eq : ω.1.1[a.val / batchSize n]'hlta = ω.1.1[b.val / batchSize n]'hltb := by
        have ha_c := hBa.2.2
        have hb_c := hBb.2.2
        rw [histAt_getLast_of_genuine hlta] at ha_c
        rw [histAt_getLast_of_genuine hltb] at hb_c
        simp only [Option.map_some] at ha_c hb_c
        exact Option.some.inj (ha_c.trans hb_c.symm)
      by_cases hs : signAt p a ω = 1
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hs hn)] at hsufa
        rcases hsufa with ⟨s, hs_eq, hstrict⟩
        have hmem_s : ω.1.1[b.val / batchSize n]'hltb ∈ s := by
          have hk_ge : hwa.1.length ≤ b.val / batchSize n := by omega
          have hk_sub : b.val / batchSize n - hwa.1.length < s.length := by
            have := congrArg List.length hs_eq; simp only [List.length_append] at this; omega
          have hget := congrArg (fun l : List (Fin n) => l[b.val / batchSize n]?) hs_eq
          rw [List.getElem?_eq_getElem hltb, List.getElem?_append_right hk_ge,
            List.getElem?_eq_getElem hk_sub] at hget
          rw [Option.some.inj hget]; exact List.getElem_mem hk_sub
        have hlt := hstrict _ hmem_s
        rw [hlast_a, hcell_eq] at hlt
        exact lt_irrefl _ hlt
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)] at hsufa
        rcases hsufa with ⟨s, hs_eq, hstrict⟩
        have hmem_s : ω.1.1[b.val / batchSize n]'hltb ∈ s := by
          have hk_ge : hwa.1.length ≤ b.val / batchSize n := by omega
          have hk_sub : b.val / batchSize n - hwa.1.length < s.length := by
            have := congrArg List.length hs_eq; simp only [List.length_append] at this; omega
          have hget := congrArg (fun l : List (Fin n) => l[b.val / batchSize n]?) hs_eq
          rw [List.getElem?_eq_getElem hltb, List.getElem?_append_right hk_ge,
            List.getElem?_eq_getElem hk_sub] at hget
          rw [Option.some.inj hget]; exact List.getElem_mem hk_sub
        have hlt := hstrict _ hmem_s
        rw [hlast_a, hcell_eq] at hlt
        exact lt_irrefl _ hlt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_sym j1 j2 hlt h1 h2
    · exact hlt_sym j2 j1 hgt h2 h1
  -- Step 1: For each j > t, ε * Pr(constSign t j ∧ B_j | H_t) ≤ Pr(E j | H_t)
  have hstep : ∀ j : Fin T, t < j →
      ε * condProbHist P' t (fun ω => constSign p t j ω ∧ BAt p j ω) h ≤
        condProbHist P' t (E j) h := by
    intro j htj
    have hle : t ≤ j := le_of_lt htj
    -- constSign p t j ω ∧ BAt p j ω depends only on histAt j ω
    let gInd : List (Fin n × AuxSign) → ℝ := fun hj =>
      if (∀ u : Fin T, t ≤ u → u ≤ j →
            signOfHist n p (hj.take (u.val / batchSize n + 1)) =
            signOfHist n p (hj.take (t.val / batchSize n + 1))) ∧
          isBOfHist n p j.val hj then 1 else 0
    have hgInd_eq : ∀ ω : Latent n m,
        gInd (histAt j ω) = if constSign p t j ω ∧ BAt p j ω then 1 else 0 := by
      intro ω
      simp only [gInd, constSign, BAt, signAt]
      congr 1; apply propext; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun u htu huj => ?_, h2⟩
        rw [histAt_take_of_le huj ω, histAt_take_of_le hle ω]
        exact h1 u htu huj
      · rintro ⟨h1, h2⟩
        refine ⟨fun u htu huj => ?_, h2⟩
        rw [← histAt_take_of_le huj ω, ← histAt_take_of_le hle ω]
        exact h1 u htu huj
    have hE_eq : ∀ ω : Latent n m,
        (if E j ω then (1 : ℝ) else 0) =
          gInd (histAt j ω) * (if E j ω then 1 else 0) := by
      intro ω
      rw [hgInd_eq ω]
      by_cases hE : E j ω
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hE hn),
          ite_eq_left_iff.mpr (fun hn => absurd ⟨hE.1, hE.2.1⟩ hn), one_mul]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hE), mul_zero]
    have hE_tower : condProbHist P' t (E j) h =
        condExpHist P' t (fun ω => gInd (histAt j ω) * condProbHist P' j (E j) (histAt j ω)) h := by
      unfold condProbHist
      rw [condExpHist_tower P' hle _ gInd h]
      unfold condExpHist
      dsimp only
      split_ifs with h0
      · rfl
      · congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        congr 1
        by_cases hE : E j ω
        · have h1 : gInd (histAt j ω) = 1 := by
            rw [hgInd_eq ω]; simp [hE.1, hE.2.1]
          simp [hE, h1]
        · simp [hE]
    rw [hE_tower]
    unfold condProbHist condExpHist
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hpos.ne'),
      ite_eq_right_iff.mpr (fun h0 => absurd h0 hpos.ne'),
      ← mul_div_assoc, div_le_div_iff_of_pos_right hpos, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    by_cases hcond : constSign p t j ω ∧ BAt p j ω
    · by_cases hw0 : latentWeight P' ω = 0
      · simp [hw0]
      · have hpos_j : 0 < histMass P' j (histAt j ω) := by
          have hwpos : 0 < latentWeight P' ω :=
            lt_of_le_of_ne (latentWeight_nonneg P' ω) (Ne.symm hw0)
          have hle_sum : latentWeight P' ω ≤ histMass P' j (histAt j ω) :=
            Finset.single_le_sum (fun x _ => latentWeight_nonneg P' x)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩)
          linarith
        have hg1 : gInd (histAt j ω) = 1 := by
          rw [hgInd_eq ω]; simp [hcond]
        have hlen_j : (histAt j ω).length = j.val / batchSize n + 1 := hcond.2.2.1
        have hge_ej : ε ≤ condProbHist P' j (E j) (histAt j ω) := by
          by_cases hs : signAt p j ω = 1
          · rcases condProbHist_strictLeft_ge hL hpos_j hlen_j with ⟨h_word, hhw, hge⟩
            refine le_trans hge (condProbHist_mono P' j (histAt j ω) fun ω' hω' hleft => ?_)
            have hlt' : j.val / batchSize n < ω'.1.1.length := by
              have := congrArg List.length hω'; rw [histAt_length] at this; omega
            have hcond' : constSign p t j ω' ∧ BAt p j ω' := by
              have h1 : gInd (histAt j ω') = 1 := by rw [hω']; exact hg1
              rw [hgInd_eq ω'] at h1
              by_contra hnc; rw [ite_eq_right_iff.mpr (fun h => absurd h hnc)] at h1; norm_num at h1
            have hs' : signAt p j ω' = 1 := by unfold signAt; rw [hω']; exact hs
            exact ⟨hcond'.1, hcond'.2, hlt', h_word, by rw [hω']; exact hhw,
              by rw [ite_eq_left_iff.mpr (fun hn => absurd hs' hn)]; exact hleft⟩
          · rcases condProbHist_strictRight_ge hR hpos_j hlen_j with ⟨h_word, hhw, hge⟩
            refine le_trans hge (condProbHist_mono P' j (histAt j ω) fun ω' hω' hright => ?_)
            have hlt' : j.val / batchSize n < ω'.1.1.length := by
              have := congrArg List.length hω'; rw [histAt_length] at this; omega
            have hcond' : constSign p t j ω' ∧ BAt p j ω' := by
              have h1 : gInd (histAt j ω') = 1 := by rw [hω']; exact hg1
              rw [hgInd_eq ω'] at h1
              by_contra hnc; rw [ite_eq_right_iff.mpr (fun h => absurd h hnc)] at h1; norm_num at h1
            have hs' : signAt p j ω' ≠ 1 := by unfold signAt; rw [hω']; exact hs
            exact ⟨hcond'.1, hcond'.2, hlt', h_word, by rw [hω']; exact hhw,
              by rw [ite_eq_right_iff.mpr (fun h => absurd h hs')]; exact hright⟩
        have hlw := latentWeight_nonneg P' ω
        have hstep_goal : ε * (latentWeight P' ω * 1) ≤ latentWeight P' ω * (1 * condProbHist P' j (E j) (histAt j ω)) := by
          rw [mul_one, one_mul, mul_comm ε (latentWeight P' ω)]
          exact mul_le_mul_of_nonneg_left hge_ej hlw
        convert hstep_goal using 1
        · simp [hcond]
        · rw [hg1]; rfl
    · have hg0 : gInd (histAt j ω) = 0 := by
        rw [hgInd_eq ω]; simp [hcond]
      simp [hcond, hg0]
  -- Step 2: Sum over j > t and use disjointness inside constSignAll
  unfold dAt
  rw [Finset.mul_sum]
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin T => t < j),
        ε * condProbHist P' t (fun ω => constSign p t j ω ∧ BAt p j ω) h
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin T => t < j), condProbHist P' t (E j) h :=
        Finset.sum_le_sum fun j hj => hstep j (Finset.mem_filter.mp hj).2
    _ ≤ aAt P' p t h := by
        unfold aAt condProbHist condExpHist
        dsimp only
        simp_rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hpos.ne')]
        rw [← Finset.sum_div, div_le_div_iff_of_pos_right hpos, Finset.sum_comm]
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (latentWeight_nonneg P' ω)
        by_cases hex : ∃ j ∈ Finset.univ.filter (fun j : Fin T => t < j), E j ω
        · rcases hex with ⟨j0, hj0, hEj0⟩
          have hcs : constSignAll p t ω := hE_sub j0 (Finset.mem_filter.mp hj0).2 ω hEj0
          rw [ite_eq_left_iff.mpr (fun hn => absurd hcs hn)]
          rw [Finset.sum_eq_single j0]
          · simp [hEj0]
          · intro j hj hne
            have hnot : ¬ E j ω := fun hEj =>
              hE_disj j j0 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj0).2 hne ω ⟨hEj, hEj0⟩
            simp [hnot]
          · intro hnot; exact absurd hj0 hnot
        · push Not at hex
          have hsum0 : ∀ i ∈ Finset.univ.filter (fun j : Fin T => t < j),
              (if E i ω then (1 : ℝ) else 0) = 0 := fun i hi => by simp [hex i hi]
          have hzero : ∑ i ∈ Finset.univ.filter (fun j : Fin T => t < j),
              @ite ℝ (E i ω) (Classical.propDecidable (E i ω)) 1 0 = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [hex i hi]
          rw [hzero]
          split_ifs <;> norm_num

/-- Bounds `ε / 2 ≤ α_t ≤ 1` (Section 2). -/
theorem alphaAt_bounds {n m T : ℕ} (hn : 1 ≤ n) {P' : WordLaw n m} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : ∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h)
    (hL : ∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h)
    (p : ℝ) {t : Fin T} {h : List (Fin n × AuxSign)} (hpos : 0 < histMass P' t h) :
    ε / 2 ≤ alphaAt P' ε p t h ∧ alphaAt P' ε p t h ≤ 1 := by
  have ha_ge := aAt_ge_eps hn hε1 hR hL p hpos
  have ha_le := aAt_le_one P' p t h
  have hd_nn := dAt_nonneg P' hε0 p t h
  have hd_le := dAt_le_aAt hn hε0 hR hL p hpos
  unfold alphaAt
  constructor <;> linarith

/-- Eq. (15): `E[I α_{t+1} | H_t] = α_t + (ε/2) Pr(I = 1, B_{t+1} | H_t)`. -/
theorem eq15_alpha_recursion {n m T : ℕ} (P' : WordLaw n m) (ε p : ℝ)
    {t t' : Fin T} (htt : t'.val = t.val + 1) (h : List (Fin n × AuxSign)) :
    condExpHist P' t
      (fun ω => (if signAt p t' ω = signAt p t ω then (1 : ℝ) else 0) *
        alphaAt P' ε p t' (histAt t' ω)) h =
    alphaAt P' ε p t h +
      (ε / 2) * condProbHist P' t (fun ω => signAt p t' ω = signAt p t ω ∧ BAt p t' ω) h := by
  have hle : t ≤ t' := by change t.val ≤ t'.val; omega
  let indI : List (Fin n × AuxSign) → ℝ := fun h' =>
    if signOfHist n p h' = signOfHist n p (h'.take (t.val / batchSize n + 1)) then 1 else 0
  have hindI_eq : ∀ ω : Latent n m,
      indI (histAt t' ω) = if signAt p t' ω = signAt p t ω then 1 else 0 := by
    intro ω
    dsimp only [indI, signAt]
    rw [← histAt_take_of_le hle ω]
    by_cases h1 : signOfHist n p (histAt t' ω) = signOfHist n p (histAt t ω) <;> simp [h1]
  -- Part 1: E[I * a_{t+1} | H_t] = a_t
  have hpartA : condExpHist P' t
      (fun ω => indI (histAt t' ω) * aAt P' p t' (histAt t' ω)) h = aAt P' p t h := by
    unfold aAt condProbHist
    rw [condExpHist_tower P' hle _ indI h]
    unfold condExpHist
    dsimp only
    split_ifs with h0
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hindI_eq ω]
      congr 1
      have hiff : (signAt p t' ω = signAt p t ω ∧ constSignAll p t' ω) ↔ constSignAll p t ω := by
        constructor
        · rintro ⟨hs, hcs⟩ u htu
          by_cases hut : u = t
          · subst hut; rfl
          · have hu' : t' ≤ u := by
              change t'.val ≤ u.val
              have : t.val < u.val := lt_of_le_of_ne htu (Ne.symm (Fin.val_ne_of_ne hut))
              omega
            exact (hcs u hu').trans hs
        · intro hcs
          exact ⟨hcs t' hle, fun u hu' => (hcs u (le_trans hle hu')).trans (hcs t' hle).symm⟩
      by_cases h1 : signAt p t' ω = signAt p t ω <;> by_cases h2 : constSignAll p t' ω
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
          ite_eq_left_iff.mpr (fun hn => absurd (hiff.mp ⟨h1, h2⟩) hn), mul_one]
      · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h2), mul_zero,
          ite_eq_right_iff.mpr (fun hn => absurd (hiff.mpr hn).2 h2)]
      · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1), zero_mul,
          ite_eq_right_iff.mpr (fun hn => absurd (hiff.mpr hn).1 h1)]
      · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1), zero_mul,
          ite_eq_right_iff.mpr (fun hn => absurd (hiff.mpr hn).1 h1)]
  -- Part 2: E[I * d_{t+1} | H_t] = d_t - ε * Pr(I = 1 ∧ B_{t+1} | H_t)
  have hpartD_term : ∀ j : Fin T, t' < j →
      condExpHist P' t
        (fun ω => indI (histAt t' ω) *
          condProbHist P' t' (fun ω => constSign p t' j ω ∧ BAt p j ω) (histAt t' ω)) h =
      condProbHist P' t (fun ω => constSign p t j ω ∧ BAt p j ω) h := by
    intro j hj
    unfold condProbHist
    rw [condExpHist_tower P' hle _ indI h]
    unfold condExpHist
    dsimp only
    split_ifs with h0
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hindI_eq ω]
      congr 1
      have hiff : (signAt p t' ω = signAt p t ω ∧ (constSign p t' j ω ∧ BAt p j ω)) ↔
          (constSign p t j ω ∧ BAt p j ω) := by
        constructor
        · rintro ⟨hs, hcs, hB⟩
          refine ⟨fun u htu huj => ?_, hB⟩
          by_cases hut : u = t
          · subst hut; rfl
          · have hu' : t' ≤ u := by
              change t'.val ≤ u.val
              have : t.val < u.val := lt_of_le_of_ne htu (Ne.symm (Fin.val_ne_of_ne hut))
              omega
            exact (hcs u hu' huj).trans hs
        · rintro ⟨hcs, hB⟩
          have ht'j : t' ≤ j := le_of_lt hj
          exact ⟨hcs t' hle ht'j,
            ⟨fun u hu' huj => (hcs u (le_trans hle hu') huj).trans (hcs t' hle ht'j).symm, hB⟩⟩
      by_cases h1 : signAt p t' ω = signAt p t ω <;> by_cases h2 : constSign p t' j ω ∧ BAt p j ω
      · have h3 : constSign p t j ω ∧ BAt p j ω := hiff.mp ⟨h1, h2⟩
        simp [h1, h2, h3]
      · have h3 : ¬ (constSign p t j ω ∧ BAt p j ω) := fun h => h2 (hiff.mpr h).2
        simp [h1, h2, h3]
      · have h3 : ¬ (constSign p t j ω ∧ BAt p j ω) := fun h => h1 (hiff.mpr h).1
        split_ifs <;> simp_all
      · have h3 : ¬ (constSign p t j ω ∧ BAt p j ω) := fun h => h1 (hiff.mpr h).1
        split_ifs <;> simp_all
  have hpartD : condExpHist P' t
      (fun ω => indI (histAt t' ω) * dAt P' ε p t' (histAt t' ω)) h =
      dAt P' ε p t h -
        ε * condProbHist P' t (fun ω => signAt p t' ω = signAt p t ω ∧ BAt p t' ω) h := by
    have hlin : condExpHist P' t
        (fun ω => indI (histAt t' ω) * dAt P' ε p t' (histAt t' ω)) h =
        ε * ∑ j ∈ Finset.univ.filter (fun j : Fin T => t' < j),
          condExpHist P' t (fun ω => indI (histAt t' ω) *
            condProbHist P' t' (fun ω => constSign p t' j ω ∧ BAt p j ω) (histAt t' ω)) h := by
      unfold dAt condExpHist
      dsimp only
      split_ifs with h0
      · simp
      · rw [Finset.mul_sum]
        have hstep1 : ∑ j ∈ Finset.univ.filter (fun j : Fin T => t' < j),
            ε * ((∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
              latentWeight P' ω * (indI (histAt t' ω) *
                condProbHist P' t' (fun ω => constSign p t' j ω ∧ BAt p j ω) (histAt t' ω))) /
              histMass P' t h) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin T => t' < j),
              ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
                ε * (latentWeight P' ω * (indI (histAt t' ω) *
                  condProbHist P' t' (fun ω => constSign p t' j ω ∧ BAt p j ω) (histAt t' ω)))) /
            histMass P' t h := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, mul_div_assoc]
        rw [hstep1]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin]
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin T => t' < j),
        condExpHist P' t (fun ω => indI (histAt t' ω) *
          condProbHist P' t' (fun ω => constSign p t' j ω ∧ BAt p j ω) (histAt t' ω)) h =
        ∑ j ∈ Finset.univ.filter (fun j : Fin T => t' < j),
          condProbHist P' t (fun ω => constSign p t j ω ∧ BAt p j ω) h :=
      Finset.sum_congr rfl fun j hj => hpartD_term j (Finset.mem_filter.mp hj).2
    rw [hsum_eq]
    have hfilter_split :
        Finset.univ.filter (fun j : Fin T => t < j) =
        insert t' (Finset.univ.filter (fun j : Fin T => t' < j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change t.val < j.val ↔ j = t' ∨ t'.val < j.val
      constructor
      · intro hlt
        by_cases heq : j.val = t'.val
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | hlt) <;> omega
    have ht'_not_mem : t' ∉ Finset.univ.filter (fun j : Fin T => t' < j) := by simp
    have hcs_t' : (fun ω : Latent n m => constSign p t t' ω ∧ BAt p t' ω) =
        (fun ω => signAt p t' ω = signAt p t ω ∧ BAt p t' ω) := by
      funext ω
      apply propext
      constructor
      · rintro ⟨hcs, hB⟩; exact ⟨hcs t' hle le_rfl, hB⟩
      · rintro ⟨hs, hB⟩
        refine ⟨fun u htu hut' => ?_, hB⟩
        have hcases : u = t ∨ u = t' := by
          have : u.val = t.val ∨ u.val = t'.val := by
            have h1 : t.val ≤ u.val := htu
            have h2 : u.val ≤ t'.val := hut'
            omega
          rcases this with h1 | h2
          · left; exact Fin.ext h1
          · right; exact Fin.ext h2
        rcases hcases with rfl | rfl
        · rfl
        · exact hs
    unfold dAt
    rw [hfilter_split, Finset.sum_insert ht'_not_mem, hcs_t']
    ring
  -- Combine Part 1 and Part 2
  have hcomb : condExpHist P' t
      (fun ω => (if signAt p t' ω = signAt p t ω then (1 : ℝ) else 0) *
        alphaAt P' ε p t' (histAt t' ω)) h =
      condExpHist P' t (fun ω => indI (histAt t' ω) * aAt P' p t' (histAt t' ω)) h -
      condExpHist P' t (fun ω => indI (histAt t' ω) * dAt P' ε p t' (histAt t' ω)) h / 2 := by
    unfold alphaAt condExpHist
    dsimp only
    split_ifs with h0
    · norm_num
    · rw [show (∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
          latentWeight P' ω * (indI (histAt t' ω) * dAt P' ε p t' (histAt t' ω))) /
          histMass P' t h / 2 =
          (∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
            latentWeight P' ω * (indI (histAt t' ω) * dAt P' ε p t' (histAt t' ω)) / 2) /
          histMass P' t h by
        rw [← Finset.sum_div]; ring]
      rw [← sub_div]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hindI_eq ω]; ring
  rw [hcomb, hpartA, hpartD]
  unfold alphaAt
  ring

/-- Marginalization over one independent coordinate `rFin : Fin m` of `ξ : Fin m → AuxSign`. -/
lemma sum_latentWeight_coord_eq {n m : ℕ} (P' : WordLaw n m) (rFin : Fin m) (s0 : AuxSign)
    (Φ : Latent n m → Prop)
    (hΦ : ∀ (w : Word n m) (ξ : Fin m → AuxSign) (s : AuxSign),
      Φ (w, Function.update ξ rFin s) ↔ Φ (w, ξ)) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => Φ ω ∧ ω.2 rFin = s0), latentWeight P' ω =
      auxProb s0 * ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => Φ ω), latentWeight P' ω := by
  have hscale : ∀ s1 : AuxSign,
      auxProb s0 * ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => Φ ω ∧ ω.2 rFin = s1),
        latentWeight P' ω =
      auxProb s1 * ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => Φ ω ∧ ω.2 rFin = s0),
        latentWeight P' ω := by
    intro s1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun ω _ => (ω.1, Function.update ω.2 rFin s0)) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact ⟨(hΦ ω.1 ω.2 s0).mpr hω.1, by simp⟩
    · intro ω1 hω1 ω2 hω2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω1 hω2
      have hw : ω1.1 = ω2.1 := (Prod.mk.inj heq).1
      have hξ : Function.update ω1.2 rFin s0 = Function.update ω2.2 rFin s0 := (Prod.mk.inj heq).2
      apply Prod.ext hw
      funext k
      by_cases hk : k = rFin
      · subst hk; exact hω1.2.trans hω2.2.symm
      · have := congrFun hξ k
        simpa [Function.update, hk] using this
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine ⟨(ω.1, Function.update ω.2 rFin s1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hΦ ω.1 ω.2 s1).mpr hω.1, by simp⟩
      · ext
        · rfl
        · rename_i k
          by_cases hk : k = rFin
          · subst hk; simp [hω.2]
          · simp [Function.update, hk]
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      unfold latentWeight
      have hprod1 : ∏ r : Fin m, auxProb (ω.2 r) =
          auxProb s1 * ∏ r ∈ Finset.univ.erase rFin, auxProb (ω.2 r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rFin), hω.2]
      have hprod0 : ∏ r : Fin m, auxProb (Function.update ω.2 rFin s0 r) =
          auxProb s0 * ∏ r ∈ Finset.univ.erase rFin, auxProb (ω.2 r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rFin)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      rw [hprod1, hprod0]
      ring
  have hpart : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => Φ ω), latentWeight P' ω =
      ∑ s1 : AuxSign,
        ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => Φ ω ∧ ω.2 rFin = s1), latentWeight P' ω := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun ω : Latent n m => Φ ω))
      (t := (Finset.univ : Finset AuxSign)) (g := fun ω => ω.2 rFin)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    congr 1; ext ω; simp
  have hmul : auxProb s0 * ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => Φ ω), latentWeight P' ω =
      (∑ s1 : AuxSign, auxProb s1) *
        ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => Φ ω ∧ ω.2 rFin = s0), latentWeight P' ω := by
    rw [hpart, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s1 _ => hscale s1
  rw [sum_auxProb_eq_one, one_mul] at hmul
  exact hmul.symm

/-- On `B_{t+1}`, both signs `s_{t+1} = +1` and `s_{t+1} = -1` have probability `≥ 1/4`. -/
theorem sign_balance_on_B {n m T : ℕ} (hn : 1 ≤ n) (P' : WordLaw n m) (p : ℝ)
    {t t' : Fin T} (htt : t'.val = t.val + 1) (h : List (Fin n × AuxSign))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (1 / 4 : ℝ) * condProbHist P' t (fun ω => BAt p t' ω) h ≤
      condProbHist P' t (fun ω => signAt p t' ω = s ∧ BAt p t' ω) h := by
  unfold condProbHist condExpHist
  dsimp only
  split_ifs with h0
  · norm_num
  · have hpos : 0 < histMass P' t h := lt_of_le_of_ne (histMass_nonneg P' t h) (Ne.symm h0)
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hpos]
    have hlhs_eq : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
        latentWeight P' ω * (if BAt p t' ω then 1 else 0) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h ∧ BAt p t' ω),
          latentWeight P' ω := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp_all
    have hrhs_eq : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
        latentWeight P' ω * @ite ℝ (signAt p t' ω = s ∧ BAt p t' ω) (Classical.propDecidable _) 1 0 =
        ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m =>
          (histAt t ω = h ∧ BAt p t' ω) ∧ signAt p t' ω = s),
          latentWeight P' ω := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h1 : histAt t ω = h <;> by_cases h2 : BAt p t' ω <;> by_cases h3 : signAt p t' ω = s <;>
        simp [h1, h2, h3]
    rw [hlhs_eq, hrhs_eq]
    by_cases hex : ∃ ω : Latent n m, histAt t ω = h ∧ BAt p t' ω
    · rcases hex with ⟨ω0, _, hB0⟩
      have hmod : t'.val % batchSize n = 0 := hB0.1
      have hlt0 : t'.val / batchSize n < ω0.1.1.length := by
        have := hB0.2.1; rw [histAt_length] at this; omega
      have hrm : t'.val / batchSize n < m := lt_of_lt_of_le hlt0 ω0.1.2
      let rFin : Fin m := ⟨t'.val / batchSize n, hrm⟩
      have hdiv_step : t.val / batchSize n + 1 = t'.val / batchSize n := by
        have hdb := Nat.div_add_mod t'.val (batchSize n)
        have hda := Nat.div_add_mod t.val (batchSize n)
        have hmod_lt := Nat.mod_lt t.val (batchSize_pos hn)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle2 : t.val / batchSize n + 2 ≤ t'.val / batchSize n := hlt
          have hmul := Nat.mul_le_mul_left (batchSize n) hle2
          rw [mul_add] at hmul
          omega
        · have hle1 : t'.val / batchSize n ≤ t.val / batchSize n := by omega
          have hmul := Nat.mul_le_mul_left (batchSize n) hle1
          omega
      let Φ : Latent n m → Prop := fun ω => histAt t ω = h ∧ BAt p t' ω
      have hΦ_indep : ∀ (w : Word n m) (ξ : Fin m → AuxSign) (s1 : AuxSign),
          Φ (w, Function.update ξ rFin s1) ↔ Φ (w, ξ) := by
        intro w ξ s1
        have hhist_eq : histAt t (w, Function.update ξ rFin s1) = histAt t (w, ξ) := by
          apply List.ext_getElem
          · simp [histAt_length]
          · intro k hk1 hk2
            simp only [histAt, List.getElem_ofFn]
            have hkne : (⟨k, lt_of_lt_of_le hk1 (le_trans (by rw [histAt_length]; exact min_le_right _ _) w.2)⟩ : Fin m) ≠ rFin := by
              intro heq
              have hval := congrArg Fin.val heq
              rw [histAt_length] at hk1
              simp only [rFin] at hval
              omega
            rw [Function.update_of_ne hkne]
        have hB_iff : BAt p t' (w, Function.update ξ rFin s1) ↔ BAt p t' (w, ξ) := by
          unfold BAt isBOfHist
          simp only [histAt_length]
          constructor <;> rintro ⟨hm1, hm2, hm3⟩ <;> refine ⟨hm1, hm2, ?_⟩
          · have hltw : t'.val / batchSize n < w.1.length := by omega
            rw [histAt_getLast_of_genuine (ω := (w, Function.update ξ rFin s1)) hltw] at hm3
            rw [histAt_getLast_of_genuine (ω := (w, ξ)) hltw]
            simpa using hm3
          · have hltw : t'.val / batchSize n < w.1.length := by omega
            rw [histAt_getLast_of_genuine (ω := (w, ξ)) hltw] at hm3
            rw [histAt_getLast_of_genuine (ω := (w, Function.update ξ rFin s1)) hltw]
            simpa using hm3
        simp only [Φ, hhist_eq, hB_iff]
      let s0 : AuxSign := if s = 1 then AuxSign.neg else AuxSign.pos
      have hs0_prob : auxProb s0 = 1 / 4 := by
        simp only [s0]; split_ifs <;> rfl
      have hcoord := sum_latentWeight_coord_eq P' rFin s0
        (fun ω : Latent n m => histAt t ω = h ∧ BAt p t' ω) hΦ_indep
      rw [← hs0_prob]
      have hcoord' : auxProb s0 *
          ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h ∧ BAt p t' ω),
            latentWeight P' ω =
          ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => (histAt t ω = h ∧ BAt p t' ω) ∧ ω.2 rFin = s0),
            latentWeight P' ω :=
        ((congrArg (auxProb s0 * ·) (Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl))).trans
          hcoord.symm).trans (Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl))
      rw [hcoord']
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => latentWeight_nonneg P' ω)
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      refine ⟨hω.1, ?_⟩
      have hltw : t'.val / batchSize n < ω.1.1.length := by
        have := hω.1.2.2.1; rw [histAt_length] at this; omega
      have hgl := histAt_getLast_of_genuine hltw
      have hcore : coreCell n p = some (ω.1.1[t'.val / batchSize n]'hltw) := by
        have hc := hω.1.2.2.2
        rw [hgl] at hc
        simpa using hc.symm
      have hbr := coreCell_bracket hn hcore
      have hqt' : qAt t' ω = cellMean n (ω.1.1[t'.val / batchSize n]'hltw) s0 := by
        unfold qAt qOfHist
        rw [hgl]
        change cellMean n (ω.1.1[t'.val / batchSize n]'hltw) (ω.2 rFin) = _
        rw [hω.2]
      rcases hs with rfl | rfl
      · have hs0_eq : s0 = AuxSign.neg := by simp [s0]
        rw [hs0_eq] at hqt'
        change (if qAt t' ω ≤ p then (1 : ℝ) else -1) = 1
        rw [hqt']
        exact ite_eq_left_iff.mpr (fun hn => absurd (le_of_lt hbr.1) hn)
      · have hs0_eq : s0 = AuxSign.pos := by simp only [s0]; norm_num
        rw [hs0_eq] at hqt'
        change (if qAt t' ω ≤ p then (1 : ℝ) else -1) = -1
        rw [hqt']
        exact ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt hbr.2))
    · push Not at hex
      have h0_l : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h ∧ BAt p t' ω),
          latentWeight P' ω = 0 :=
        Finset.sum_eq_zero fun ω hω =>
          absurd (Finset.mem_filter.mp hω).2 (fun h1 => hex ω h1.1 h1.2)
      rw [h0_l, mul_zero]
      exact Finset.sum_nonneg fun ω _ => latentWeight_nonneg P' ω

/-- Between-date expected potential change (`t → t + 1`) is nonnegative (Section 3). -/
theorem between_date_potential_nonneg {n m T : ℕ} (hn : 1 ≤ n) {P' : WordLaw n m} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : ∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h)
    (hL : ∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h)
    (p E : ℝ) {k : ℕ} (hk : (k : ℝ) * (deltaVal n) ^ 2 ≤ 1)
    {t t' : Fin T} (htt : t'.val = t.val + 1) (h : List (Fin n × AuxSign)) :
    0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
      latentWeight P' ω *
        (potF ε (deltaVal n) (signAt p t' ω * E) (alphaAt P' ε p t' (histAt t' ω))
            (if BAt p t' ω then 0 else k) -
         potF ε (deltaVal n) (signAt p t ω * E) (alphaAt P' ε p t h) k) := by
  by_cases h0 : histMass P' t h = 0
  · have hsum0 : ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
        latentWeight P' ω *
          (potF ε (deltaVal n) (signAt p t' ω * E) (alphaAt P' ε p t' (histAt t' ω))
              (if BAt p t' ω then 0 else k) -
           potF ε (deltaVal n) (signAt p t ω * E) (alphaAt P' ε p t h) k) = 0 :=
      Finset.sum_eq_zero fun ω hω => by
        rw [latentWeight_eq_zero_of_histMass_eq_zero P' h0 (Finset.mem_filter.mp hω).2, zero_mul]
    rw [hsum0]
  have hpos : 0 < histMass P' t h := lt_of_le_of_ne (histMass_nonneg P' t h) (Ne.symm h0)
  let s_t := signOfHist n p h
  let x := s_t * E
  have hst_vals : s_t = 1 ∨ s_t = -1 := by
    unfold s_t signOfHist signOf; split_ifs <;> [left; right] <;> rfl
  have habs_x : |x| = |E| := by
    unfold x
    rw [abs_mul]
    rcases hst_vals with hs | hs <;> simp [hs]
  -- Pointwise decomposition of ΔpotF on {ω | histAt t ω = h}
  have hpt : ∀ ω : Latent n m, histAt t ω = h →
      potF ε (deltaVal n) (signAt p t' ω * E) (alphaAt P' ε p t' (histAt t' ω))
          (if BAt p t' ω then 0 else k) -
        potF ε (deltaVal n) (signAt p t ω * E) (alphaAt P' ε p t h) k ≥
      (alphaAt P' ε p t' (histAt t' ω) * max (signAt p t' ω * E) 0 -
        alphaAt P' ε p t h * max x 0) -
      (ε / 24) * |x| * (if BAt p t' ω then 1 else 0) := by
    intro ω hω
    have hst_eq : signAt p t ω = s_t := by unfold signAt; rw [hω]
    have habs_t' : |signAt p t' ω * E| = |x| := by
      rw [habs_x, abs_mul, signAt, signOfHist, signOf_abs, one_mul]
    have hH_eq : huberH (deltaVal n) (signAt p t' ω * E) = huberH (deltaVal n) x := by
      rcases hst_vals with hs | hs
      · by_cases h1 : signAt p t' ω = 1
        · rw [h1, show x = E by simp [x, hs]]; simp
        · have hneg : signAt p t' ω = -1 := by
            unfold signAt signOfHist signOf at h1 ⊢
            split_ifs at h1 ⊢ <;> [exact absurd rfl h1; rfl]
          rw [hneg, show x = E by simp [x, hs], neg_one_mul, huberH_neg]
      · by_cases h1 : signAt p t' ω = 1
        · rw [h1, show x = -E by simp [x, hs], one_mul, huberH_neg]
        · have hneg : signAt p t' ω = -1 := by
            unfold signAt signOfHist signOf at h1 ⊢
            split_ifs at h1 ⊢ <;> [exact absurd rfl h1; rfl]
          rw [hneg, show x = -E by simp [x, hs], neg_one_mul]
    unfold potF
    rw [hst_eq, habs_t', hH_eq]
    have hk_cost : (ε / 24) * (((if BAt p t' ω then 0 else k : ℕ) : ℝ) * (deltaVal n) ^ 2 * |x|) -
        (ε / 24) * ((k : ℝ) * (deltaVal n) ^ 2 * |x|) ≥
        -(ε / 24) * |x| * (if BAt p t' ω then 1 else 0) := by
      split_ifs with hB
      · simp only [Nat.cast_zero, zero_mul, zero_sub, mul_one]
        have h1 : (k : ℝ) * (deltaVal n) ^ 2 * |x| ≤ |x| := by nlinarith [abs_nonneg x]
        nlinarith
      · simp
    linarith
  have hsum_ge :
      ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
        latentWeight P' ω *
          ((alphaAt P' ε p t' (histAt t' ω) * max (signAt p t' ω * E) 0 -
            alphaAt P' ε p t h * max x 0) -
          (ε / 24) * |x| * (if BAt p t' ω then 1 else 0)) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
        latentWeight P' ω *
          (potF ε (deltaVal n) (signAt p t' ω * E) (alphaAt P' ε p t' (histAt t' ω))
              (if BAt p t' ω then 0 else k) -
           potF ε (deltaVal n) (signAt p t ω * E) (alphaAt P' ε p t h) k) :=
    Finset.sum_le_sum fun ω hω =>
      mul_le_mul_of_nonneg_left (hpt ω (Finset.mem_filter.mp hω).2) (latentWeight_nonneg P' ω)
  refine le_trans ?_ hsum_ge
  -- Rewrite lower bound via condExpHist * histMass
  rw [← condExpHist_mul_histMass]
  refine mul_nonneg (histMass_nonneg P' t h) ?_
  -- Split cases on 0 ≤ x vs x < 0
  by_cases hx : 0 ≤ x
  · -- x ≥ 0: max (signAt p t' ω * E) 0 = (if I then 1 else 0) * |x|
    have hmax_x : max x 0 = |x| := by rw [max_eq_left hx, abs_of_nonneg hx]
    have hmax_t' : ∀ ω : Latent n m, histAt t ω = h →
        max (signAt p t' ω * E) 0 = (if signAt p t' ω = signAt p t ω then (1 : ℝ) else 0) * |x| := by
      intro ω hω
      have hst_eq : signAt p t ω = s_t := by unfold signAt; rw [hω]
      rw [hst_eq]
      by_cases hsame : signAt p t' ω = s_t
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hsame hn), one_mul, hsame]
        exact hmax_x
      · have hopp : signAt p t' ω = -s_t := by
          have hv : signAt p t' ω = 1 ∨ signAt p t' ω = -1 := by
            unfold signAt signOfHist signOf; split_ifs <;> [left; right] <;> rfl
          rcases hst_vals with h1 | h1 <;> rcases hv with h2 | h2 <;> simp_all
        rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 hsame), zero_mul, hopp, neg_mul]
        exact max_eq_right (by linarith)
    have hrew : condExpHist P' t (fun ω =>
        (alphaAt P' ε p t' (histAt t' ω) * max (signAt p t' ω * E) 0 -
          alphaAt P' ε p t h * max x 0) -
        (ε / 24) * |x| * (if BAt p t' ω then 1 else 0)) h =
        |x| * (condExpHist P' t (fun ω =>
            (if signAt p t' ω = signAt p t ω then (1 : ℝ) else 0) *
              alphaAt P' ε p t' (histAt t' ω)) h -
          alphaAt P' ε p t h -
          (ε / 24) * condProbHist P' t (fun ω => BAt p t' ω) h) := by
      unfold condProbHist condExpHist
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h0' => absurd h0' h0),
        ite_eq_right_iff.mpr (fun h0' => absurd h0' h0),
        ite_eq_right_iff.mpr (fun h0' => absurd h0' h0)]
      have hα_const : alphaAt P' ε p t h =
          (∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
            latentWeight P' ω * alphaAt P' ε p t h) / histMass P' t h := by
        rw [← Finset.sum_mul, show ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = h),
          latentWeight P' ω = histMass P' t h from rfl, mul_div_cancel_left₀ _ h0]
      conv_rhs => rw [hα_const]
      rw [← sub_div, ← mul_div_assoc, ← sub_div, ← mul_div_assoc]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [hmax_t' ω (Finset.mem_filter.mp hω).2, hmax_x]
      ring
    rw [hrew, eq15_alpha_recursion P' ε p htt h]
    refine mul_nonneg (abs_nonneg x) ?_
    have hbal := sign_balance_on_B hn P' p htt h hst_vals
    have hsame_eq : condProbHist P' t (fun ω => signAt p t' ω = s_t ∧ BAt p t' ω) h =
        condProbHist P' t (fun ω => signAt p t' ω = signAt p t ω ∧ BAt p t' ω) h := by
      unfold condProbHist condExpHist
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h0' => absurd h0' h0),
        ite_eq_right_iff.mpr (fun h0' => absurd h0' h0)]
      congr 1
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hst_eq : signAt p t ω = s_t := by unfold signAt; rw [(Finset.mem_filter.mp hω).2]
      by_cases h1 : signAt p t' ω = s_t <;> by_cases h2 : BAt p t' ω <;> simp [hst_eq, h1, h2]
    rw [hsame_eq] at hbal
    have hmul := mul_le_mul_of_nonneg_left hbal (show 0 ≤ ε / 2 by positivity)
    have hB_nn := condProbHist_nonneg P' t (fun ω => BAt p t' ω) h
    have hεB_nn : 0 ≤ ε * condProbHist P' t (fun ω => BAt p t' ω) h := mul_nonneg hε0 hB_nn
    have h18 : ε / 2 * (1 / 4 * condProbHist P' t (fun ω => BAt p t' ω) h) =
        ε / 8 * condProbHist P' t (fun ω => BAt p t' ω) h := by ring
    linarith
  · -- x < 0: max x 0 = 0, max (signAt p t' ω * E) 0 = (if signAt p t' ω = -s_t then 1 else 0) * |x|
    push Not at hx
    have hmax_x : max x 0 = 0 := max_eq_right hx.le
    have hneg_st_vals : -s_t = 1 ∨ -s_t = -1 := by
      rcases hst_vals with h1 | h1 <;> [right; left] <;> linarith
    have hmax_t' : ∀ ω : Latent n m, histAt t ω = h →
        max (signAt p t' ω * E) 0 = (if signAt p t' ω = -s_t then (1 : ℝ) else 0) * |x| := by
      intro ω _
      by_cases hopp : signAt p t' ω = -s_t
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hopp hn), one_mul, hopp, neg_mul,
          max_eq_left (by linarith), abs_of_neg hx]
      · have hsame : signAt p t' ω = s_t := by
          have hv : signAt p t' ω = 1 ∨ signAt p t' ω = -1 := by
            unfold signAt signOfHist signOf; split_ifs <;> [left; right] <;> rfl
          rcases hst_vals with h1 | h1 <;> rcases hv with h2 | h2 <;> simp_all
        rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 hopp), zero_mul, hsame, hmax_x]
    have hrew : condExpHist P' t (fun ω =>
        (alphaAt P' ε p t' (histAt t' ω) * max (signAt p t' ω * E) 0 -
          alphaAt P' ε p t h * max x 0) -
        (ε / 24) * |x| * (if BAt p t' ω then 1 else 0)) h ≥
        |x| * ((ε / 2) * condProbHist P' t (fun ω => signAt p t' ω = -s_t ∧ BAt p t' ω) h -
          (ε / 24) * condProbHist P' t (fun ω => BAt p t' ω) h) := by
      unfold condProbHist condExpHist
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h0' => absurd h0' h0),
        ite_eq_right_iff.mpr (fun h0' => absurd h0' h0),
        ite_eq_right_iff.mpr (fun h0' => absurd h0' h0)]
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hωh := (Finset.mem_filter.mp hω).2
      rw [hmax_t' ω hωh, hmax_x, mul_zero, sub_zero]
      by_cases hw0 : latentWeight P' ω = 0
      · simp [hw0]
      · have hpos' : 0 < histMass P' t' (histAt t' ω) := by
          have hwpos : 0 < latentWeight P' ω :=
            lt_of_le_of_ne (latentWeight_nonneg P' ω) (Ne.symm hw0)
          exact lt_of_lt_of_le hwpos (Finset.single_le_sum
            (fun y _ => latentWeight_nonneg P' y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩))
        have hα_ge : ε / 2 ≤ alphaAt P' ε p t' (histAt t' ω) :=
          (alphaAt_bounds hn hε0 hε1 hR hL p hpos').1
        have hlw := latentWeight_nonneg P' ω
        have habs_nn := abs_nonneg x
        by_cases h1 : signAt p t' ω = -s_t <;> by_cases h2 : BAt p t' ω
        · simp only [h1, h2, and_self, ↓reduceIte, one_mul, mul_one]
          nlinarith [mul_nonneg hlw habs_nn]
        · simp only [h1, h2, and_false, ↓reduceIte, one_mul, mul_zero, sub_zero]
          nlinarith [mul_nonneg hlw habs_nn]
        · simp only [h1, h2, false_and, ↓reduceIte, zero_mul, mul_zero, mul_one, zero_sub]
          linarith
        · simp only [h1, h2, and_self, ↓reduceIte, zero_mul, mul_zero, sub_self, le_refl]
    refine le_trans ?_ hrew
    refine mul_nonneg (abs_nonneg x) ?_
    have hbal := sign_balance_on_B hn P' p htt h hneg_st_vals
    have hmul := mul_le_mul_of_nonneg_left hbal (show 0 ≤ ε / 2 by positivity)
    have hB_nn := condProbHist_nonneg P' t (fun ω => BAt p t' ω) h
    have hεB_nn : 0 ≤ ε * condProbHist P' t (fun ω => BAt p t' ω) h := mul_nonneg hε0 hB_nn
    have h18 : ε / 2 * (1 / 4 * condProbHist P' t (fun ω => BAt p t' ω) h) =
        ε / 8 * condProbHist P' t (fun ω => BAt p t' ω) h := by ring
    linarith

end BatchedBernoulli

/-! ## Section 4: Oblivious Lower Transfer (`L4`, Eq. 14) -/

section ObliviousTransfer

/-- Bernoulli bit probability. -/
noncomputable def bernProb (q : ℝ) (b : Bool) : ℝ :=
  if b then q else 1 - q

lemma bernProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) : 0 ≤ bernProb q b := by
  cases b <;> unfold bernProb <;> simp <;> linarith

lemma bernProb_true_add_false (q : ℝ) : bernProb q true + bernProb q false = 1 := by
  simp [bernProb]

lemma sum_bernProb_eq_one (q : ℝ) : ∑ b : Bool, bernProb q b = 1 := by
  simp [bernProb]

/-- Conditional product probability of a full bit string `y` given latent state `ω`. -/
noncomputable def bitProd {n m T : ℕ} (ω : Latent n m) (y : Fin T → Bool) : ℝ :=
  ∏ t : Fin T, bernProb (qAt t ω) (y t)

/-- Joint weight of `(ω, y)`. -/
noncomputable def jointWeight {n m T : ℕ} (P' : WordLaw n m) (ω : Latent n m)
    (y : Fin T → Bool) : ℝ :=
  latentWeight P' ω * bitProd ω y

lemma bitProd_nonneg {n m T : ℕ} (hn : 1 ≤ n) (ω : Latent n m) (y : Fin T → Bool) :
    0 ≤ bitProd ω y := by
  refine Finset.prod_nonneg fun t _ => ?_
  have hq := qAt_bounds hn t ω
  exact bernProb_nonneg (by linarith) (by linarith) (y t)

lemma jointWeight_nonneg {n m T : ℕ} (hn : 1 ≤ n) (P' : WordLaw n m) (ω : Latent n m)
    (y : Fin T → Bool) : 0 ≤ jointWeight P' ω y :=
  mul_nonneg (latentWeight_nonneg P' ω) (bitProd_nonneg hn ω y)

lemma sum_bitProd_eq_one {n m T : ℕ} (ω : Latent n m) :
    ∑ y : Fin T → Bool, bitProd ω y = 1 := by
  unfold bitProd
  rw [← Fintype.prod_sum (fun (t : Fin T) (b : Bool) => bernProb (qAt t ω) b)]
  simp [bernProb_true_add_false]

/-- Marginal oblivious law `ν : OblivLaw T` induced by `P'`. -/
noncomputable def oblivLawOf {n m T : ℕ} (hn : 1 ≤ n) (P' : WordLaw n m) : OblivLaw T :=
  let pY : (Fin T → Bool) → ℝ := fun y => ∑ ω : Latent n m, jointWeight P' ω y
  have hp_nn : ∀ y, 0 ≤ pY y := fun y => Finset.sum_nonneg fun ω _ => jointWeight_nonneg hn P' ω y
  have hp_sum : ∑ y : Fin T → Bool, pY y = 1 := by
    simp only [pY]
    rw [Finset.sum_comm]
    simp_rw [jointWeight, ← Finset.mul_sum, sum_bitProd_eq_one, mul_one]
    exact sum_latentWeight_eq_one P'
  ⟨fun y => ENNReal.ofReal (pY y), by
    convert hasSum_fintype (fun y => ENNReal.ofReal (pY y))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp_nn y), hp_sum, ENNReal.ofReal_one]⟩

lemma oblivLawOf_toReal {n m T : ℕ} (hn : 1 ≤ n) (P' : WordLaw n m) (y : Fin T → Bool) :
    (oblivLawOf hn P' y).toReal = ∑ ω : Latent n m, jointWeight P' ω y := by
  change (ENNReal.ofReal (∑ ω : Latent n m, jointWeight P' ω y)).toReal = _
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω _ => jointWeight_nonneg hn P' ω y)

/-- Equivalence splitting `Fin T → Bool` at prefix length `k ≤ T`. -/
def splitBits {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    (Fin T → Bool) ≃ (Fin k → Bool) × (Fin (T - k) → Bool) where
  toFun y := (fun i => y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
              fun j => y ⟨k + j.val, by omega⟩)
  invFun p t := if h : t.val < k then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - k, by omega⟩
  left_inv y := by
    funext t
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨yp, ys⟩
    apply Prod.ext
    · funext i
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd i.isLt h
    · funext j
      dsimp only
      split_ifs with h
      · omega
      · congr 1; apply Fin.ext; dsimp only; omega

lemma bitProd_split {n m T : ℕ} (ω : Latent n m) (k : ℕ) (hk : k ≤ T)
    (yp : Fin k → Bool) (ys : Fin (T - k) → Bool) :
    bitProd ω ((splitBits k hk).symm (yp, ys)) =
      (∏ i : Fin k, bernProb (qAt (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin T) ω) (yp i)) *
      (∏ j : Fin (T - k), bernProb (qAt (⟨k + j.val, by have := j.isLt; omega⟩ : Fin T) ω) (ys j)) := by
  unfold bitProd
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin T => t.val < k)]
  congr 1
  · refine Finset.prod_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro t1 _ t2 _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro i _
      exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    · intro t ht
      have hlt : t.val < k := (Finset.mem_filter.mp ht).2
      dsimp only [splitBits, Equiv.coe_fn_symm_mk]
      split_ifs
      rfl
  · refine Finset.prod_bij (fun t ht => ⟨t.val - k, by
        have := (Finset.mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro t1 ht1 t2 ht2 heq
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      have hv := Fin.mk.inj heq
      exact Fin.ext (by omega)
    · intro j _
      have hj : k + j.val < T := by have := j.isLt; omega
      refine ⟨⟨k + j.val, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      apply Fin.ext; dsimp only; omega
    · intro t ht
      have hnot : ¬ t.val < k := (Finset.mem_filter.mp ht).2
      dsimp only [splitBits, Equiv.coe_fn_symm_mk]
      split_ifs
      have hidx : (⟨k + (t.val - k), by omega⟩ : Fin T) = t := Fin.ext (by dsimp only; omega)
      rw [hidx]

lemma sum_bitProd_prefix_only {n m T : ℕ} (ω : Latent n m) (k : ℕ) (hk : k ≤ T)
    (G : (Fin k → Bool) → ℝ) :
    ∑ y : Fin T → Bool,
        bitProd ω y * G (fun i : Fin k => y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
      ∑ yp : Fin k → Bool,
        (∏ i : Fin k, bernProb (qAt ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ω) (yp i)) * G yp := by
  rw [← Equiv.sum_comp (splitBits k hk).symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun yp _ => ?_
  have hpref : ∀ ys : Fin (T - k) → Bool,
      (fun i : Fin k => (splitBits k hk).symm (yp, ys) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = yp := by
    intro ys; funext i; dsimp only [splitBits, Equiv.coe_fn_symm_mk]
    split_ifs with h
    · rfl
    · exact absurd i.isLt h
  simp_rw [hpref, bitProd_split]
  have hpull : ∀ ys : Fin (T - k) → Bool,
      (∏ i : Fin k, bernProb (qAt (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin T) ω) (yp i)) *
        (∏ j : Fin (T - k), bernProb (qAt (⟨k + j.val, by have := j.isLt; omega⟩ : Fin T) ω) (ys j)) * G yp =
      ((∏ i : Fin k, bernProb (qAt (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin T) ω) (yp i)) * G yp) *
        (∏ j : Fin (T - k), bernProb (qAt (⟨k + j.val, by have := j.isLt; omega⟩ : Fin T) ω) (ys j)) := by
    intro ys; ring
  simp_rw [hpull, ← Finset.mul_sum]
  have hsum_ys : ∑ ys : Fin (T - k) → Bool,
      ∏ j : Fin (T - k), bernProb (qAt (⟨k + j.val, by have := j.isLt; omega⟩ : Fin T) ω) (ys j) = 1 := by
    rw [← Fintype.prod_sum (fun (j : Fin (T - k)) (b : Bool) =>
      bernProb (qAt (⟨k + j.val, by have := j.isLt; omega⟩ : Fin T) ω) b)]
    simp [bernProb_true_add_false]
  rw [hsum_ys, mul_one]

/-- One-bit peel-off at step `t : Fin T`. -/
lemma sum_bitProd_step {n m T : ℕ} (ω : Latent n m) (t : Fin T)
    (G : (Fin t.val → Bool) → Bool → ℝ) :
    ∑ y : Fin T → Bool,
        bitProd ω y * G (fun i : Fin t.val => y ⟨i.val, lt_trans i.isLt t.isLt⟩) (y t) =
      ∑ yp : Fin t.val → Bool,
        (∏ i : Fin t.val, bernProb (qAt ⟨i.val, lt_trans i.isLt t.isLt⟩ ω) (yp i)) *
          (qAt t ω * G yp true + (1 - qAt t ω) * G yp false) := by
  let G1 : (Fin (t.val + 1) → Bool) → ℝ := fun y1 =>
    G (fun i : Fin t.val => y1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (y1 ⟨t.val, Nat.lt_succ_self _⟩)
  have h1 := sum_bitProd_prefix_only ω (t.val + 1) t.isLt G1
  have hmatch : ∑ y : Fin T → Bool,
      bitProd ω y * G (fun i : Fin t.val => y ⟨i.val, lt_trans i.isLt t.isLt⟩) (y t) =
      ∑ y : Fin T → Bool,
        bitProd ω y * G1 (fun i : Fin (t.val + 1) => y ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩) := by
    refine Finset.sum_congr rfl fun y _ => by rfl
  rw [hmatch, h1]
  let e : (Fin (t.val + 1) → Bool) ≃ (Fin t.val → Bool) × Bool :=
    { toFun := fun y1 => (fun i => y1 i.castSucc, y1 (Fin.last t.val))
      invFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
      left_inv := fun y1 => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun ⟨yp, b⟩ => by
        apply Prod.ext
        · funext i; simp
        · simp }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun yp _ => ?_
  have hbool : ∑ b : Bool,
      (∏ i : Fin (t.val + 1), bernProb (qAt ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ ω)
        (Fin.snoc (α := fun _ => Bool) yp b i)) * G1 (Fin.snoc (α := fun _ => Bool) yp b) =
      (∏ i : Fin t.val, bernProb (qAt ⟨i.val, lt_trans i.isLt t.isLt⟩ ω) (yp i)) *
        (qAt t ω * G yp true + (1 - qAt t ω) * G yp false) := by
    have hprod : ∀ b : Bool,
        (∏ i : Fin (t.val + 1), bernProb (qAt ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ ω)
          (Fin.snoc (α := fun _ => Bool) yp b i)) =
        (∏ i : Fin t.val, bernProb (qAt ⟨i.val, lt_trans i.isLt t.isLt⟩ ω) (yp i)) *
          bernProb (qAt t ω) b := by
      intro b
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    have hG1 : ∀ b : Bool, G1 (Fin.snoc (α := fun _ => Bool) yp b) = G yp b := by
      intro b
      dsimp only [G1]
      congr 1
      · funext i
        change Fin.snoc (α := fun _ => Bool) yp b i.castSucc = yp i
        simp
      · change Fin.snoc (α := fun _ => Bool) yp b (Fin.last t.val) = b
        simp
    simp_rw [hprod, hG1]
    rw [Fintype.sum_bool]
    have ht1 : bernProb (qAt t ω) true = qAt t ω := rfl
    have hf1 : bernProb (qAt t ω) false = 1 - qAt t ω := rfl
    rw [ht1, hf1]
    ring
  simpa [e] using hbool

/-- `playPrefix` for an oblivious bit string depends only on earlier bits. -/
lemma playPrefix_congr_bits {T : ℕ} (f : PureForecaster T) {y1 y2 : Fin T → Bool}
    (k : ℕ) (hk : k ≤ T) (hbits : ∀ i : Fin T, i.val < k → y1 i = y2 i) :
    playPrefix f (fun t _ => y1 t) k hk = playPrefix f (fun t _ => y2 t) k hk := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk) (fun i hi => hbits i (Nat.lt_succ_of_lt hi))
    funext i
    unfold playPrefix
    rw [hprev, hbits ⟨k, hk⟩ (Nat.lt_succ_self k)]

lemma playPrefix_apply_eq {T : ℕ} (f : PureForecaster T) (g : PureAdaptive T)
    (k : ℕ) (hk : k ≤ T) (t : Fin T) (htk : t.val < k) :
    playPrefix f g k hk ⟨t.val, htk⟩ =
      (f t (playPrefix f g t.val (Nat.le_of_lt t.isLt)),
       g t (playPrefix f g t.val (Nat.le_of_lt t.isLt))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : t.val = k
    · have ht_eq : t = ⟨k, hk⟩ := Fin.ext heq
      subst ht_eq
      change Fin.snoc (α := fun _ => UnitI × Bool) (playPrefix f g k (Nat.le_of_succ_le hk))
        (f ⟨k, hk⟩ (playPrefix f g k (Nat.le_of_succ_le hk)),
         g ⟨k, hk⟩ (playPrefix f g k (Nat.le_of_succ_le hk))) (Fin.last k) = _
      exact Fin.snoc_last (α := fun _ => UnitI × Bool) _ _
    · have hlt : t.val < k := by omega
      change Fin.snoc (α := fun _ => UnitI × Bool) (playPrefix f g k (Nat.le_of_succ_le hk))
        _ (Fin.castSucc ⟨t.val, hlt⟩) = _
      rw [Fin.snoc_castSucc (α := fun _ => UnitI × Bool)]
      exact ih (Nat.le_of_succ_le hk) hlt

lemma play_apply_eq {T : ℕ} (f : PureForecaster T) (y : Fin T → Bool) (t : Fin T) :
    play f (fun u _ => y u) t =
      (f t (playPrefix f (fun u _ => y u) t.val (Nat.le_of_lt t.isLt)), y t) :=
  playPrefix_apply_eq f (fun u _ => y u) T le_rfl t t.isLt

/-- Report played by `f` at step `u` against bit string `y`. -/
def repAt {T : ℕ} (f : PureForecaster T) (y : Fin T → Bool) (u : Fin T) : UnitI :=
  (play f (fun t _ => y t) u).1

lemma repAt_congr {T : ℕ} (f : PureForecaster T) {y1 y2 : Fin T → Bool} (u : Fin T)
    (hbits : ∀ i : Fin T, i.val < u.val → y1 i = y2 i) :
    repAt f y1 u = repAt f y2 u := by
  unfold repAt
  rw [play_apply_eq, play_apply_eq, playPrefix_congr_bits f u.val (Nat.le_of_lt u.isLt) hbits]

/-- Set of reports used strictly before step `k`. -/
noncomputable def usedUpTo {T : ℕ} (f : PureForecaster T) (y : Fin T → Bool) (k : ℕ) :
    Finset UnitI :=
  (Finset.univ.filter (fun u : Fin T => u.val < k)).image (repAt f y)

lemma usedUpTo_congr {T : ℕ} (f : PureForecaster T) {y1 y2 : Fin T → Bool} {k : ℕ}
    (hbits : ∀ i : Fin T, i.val < k → y1 i = y2 i) :
    usedUpTo f y1 k = usedUpTo f y2 k := by
  unfold usedUpTo
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
  · exact (repAt_congr f u (fun i hi => hbits i (lt_trans hi hu))).symm
  · exact repAt_congr f u (fun i hi => hbits i (lt_trans hi hu))

lemma usedUpTo_succ {T : ℕ} (f : PureForecaster T) (y : Fin T → Bool) (t : Fin T) :
    usedUpTo f y (t.val + 1) = insert (repAt f y t) (usedUpTo f y t.val) := by
  unfold usedUpTo
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases hut : u = t
    · left; rw [hut]
    · right
      exact ⟨u, lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) (Fin.val_ne_of_ne hut), rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨t, Nat.lt_succ_self _, rfl⟩
    · exact ⟨u, Nat.lt_succ_of_lt hu, rfl⟩

/-- Discrepancy `E_k(p) = ∑_{u < k, p_u = p} (p - y_u)`. -/
noncomputable def discUpTo {T : ℕ} (f : PureForecaster T) (y : Fin T → Bool) (k : ℕ)
    (p : UnitI) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val < k ∧ repAt f y u = p),
    ((p : ℝ) - (if y u then (1 : ℝ) else 0))

lemma discUpTo_zero {T : ℕ} (f : PureForecaster T) (y : Fin T → Bool) (p : UnitI) :
    discUpTo f y 0 p = 0 := by
  unfold discUpTo; simp

lemma discUpTo_congr {T : ℕ} (f : PureForecaster T) {y1 y2 : Fin T → Bool} {k : ℕ} (p : UnitI)
    (hbits : ∀ i : Fin T, i.val < k → y1 i = y2 i) :
    discUpTo f y1 k p = discUpTo f y2 k p := by
  unfold discUpTo
  have hfilt : Finset.univ.filter (fun u : Fin T => u.val < k ∧ repAt f y1 u = p) =
      Finset.univ.filter (fun u : Fin T => u.val < k ∧ repAt f y2 u = p) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hu, hr⟩ <;> refine ⟨hu, ?_⟩
    · rw [← repAt_congr f u (fun i hi => hbits i (lt_trans hi hu))]; exact hr
    · rw [repAt_congr f u (fun i hi => hbits i (lt_trans hi hu))]; exact hr
  rw [hfilt]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hbits u (Finset.mem_filter.mp hu).2.1]

lemma discUpTo_succ {T : ℕ} (f : PureForecaster T) (y : Fin T → Bool) (t : Fin T) (p : UnitI) :
    discUpTo f y (t.val + 1) p =
      discUpTo f y t.val p +
        if repAt f y t = p then ((p : ℝ) - (if y t then (1 : ℝ) else 0)) else 0 := by
  unfold discUpTo
  by_cases hrep : repAt f y t = p
  · have hfilt : Finset.univ.filter (fun u : Fin T => u.val < t.val + 1 ∧ repAt f y u = p) =
        insert t (Finset.univ.filter (fun u : Fin T => u.val < t.val ∧ repAt f y u = p)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hu, hr⟩
        by_cases hut : u = t
        · left; exact hut
        · right; exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) (Fin.val_ne_of_ne hut), hr⟩
      · rintro (rfl | ⟨hu, hr⟩)
        · exact ⟨Nat.lt_succ_self _, hrep⟩
        · exact ⟨Nat.lt_succ_of_lt hu, hr⟩
    have hnot : t ∉ Finset.univ.filter (fun u : Fin T => u.val < t.val ∧ repAt f y u = p) := by simp
    rw [hfilt, Finset.sum_insert hnot, ite_eq_left_iff.mpr (fun hn => absurd hrep hn), add_comm]
  · have hfilt : Finset.univ.filter (fun u : Fin T => u.val < t.val + 1 ∧ repAt f y u = p) =
        Finset.univ.filter (fun u : Fin T => u.val < t.val ∧ repAt f y u = p) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu, hr⟩
        have hne : u ≠ t := fun h => hrep (h ▸ hr)
        exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) (Fin.val_ne_of_ne hne), hr⟩
      · rintro ⟨hu, hr⟩; exact ⟨Nat.lt_succ_of_lt hu, hr⟩
    rw [hfilt, ite_eq_right_iff.mpr (fun h => absurd h hrep), add_zero]

lemma discUpTo_eq_zero_of_not_mem {T : ℕ} (f : PureForecaster T) (y : Fin T → Bool) {k : ℕ}
    {p : UnitI} (hnot : p ∉ usedUpTo f y k) : discUpTo f y k p = 0 := by
  unfold discUpTo
  refine Finset.sum_eq_zero fun u hu => ?_
  exfalso
  have h1 := (Finset.mem_filter.mp hu).2
  exact hnot (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1.1⟩, h1.2⟩)

/-- Per-report counter `k` after the first `step` dates. -/
noncomputable def counterState {n m T : ℕ} (f : PureForecaster T) (ω : Latent n m)
    (y : Fin T → Bool) (p : UnitI) : (step : ℕ) → step ≤ T → ℕ
  | 0, _ => 0
  | k + 1, hk =>
    let t : Fin T := ⟨k, hk⟩
    let kPrev := counterState f ω y p k (Nat.le_of_succ_le hk)
    let kBef := if BAt (p : ℝ) t ω then 0 else kPrev
    if repAt f y t = p ∧ isCoreCenterAt (p : ℝ) t ω then kBef + 1 else kBef

noncomputable def kBefore {n m T : ℕ} (f : PureForecaster T) (ω : Latent n m)
    (y : Fin T → Bool) (p : UnitI) (t : Fin T) : ℕ :=
  if BAt (p : ℝ) t ω then 0 else counterState f ω y p t.val (Nat.le_of_lt t.isLt)

noncomputable def kAfter {n m T : ℕ} (f : PureForecaster T) (ω : Latent n m)
    (y : Fin T → Bool) (p : UnitI) (t : Fin T) : ℕ :=
  counterState f ω y p (t.val + 1) t.isLt

lemma kBefore_zero {n m T : ℕ} (f : PureForecaster T) (ω : Latent n m)
    (y : Fin T → Bool) (p : UnitI) (hT0 : 0 < T) :
    kBefore f ω y p ⟨0, hT0⟩ = 0 := by
  unfold kBefore counterState; split_ifs <;> rfl

lemma kAfter_eq {n m T : ℕ} (f : PureForecaster T) (ω : Latent n m)
    (y : Fin T → Bool) (p : UnitI) (t : Fin T) :
    kAfter f ω y p t =
      if repAt f y t = p ∧ isCoreCenterAt (p : ℝ) t ω
      then kBefore f ω y p t + 1 else kBefore f ω y p t := rfl

lemma kBefore_succ {n m T : ℕ} (f : PureForecaster T) (ω : Latent n m)
    (y : Fin T → Bool) (p : UnitI) {t t' : Fin T} (htt : t'.val = t.val + 1) :
    kBefore f ω y p t' = if BAt (p : ℝ) t' ω then 0 else kAfter f ω y p t := by
  unfold kBefore kAfter
  simp only [htt]

lemma counterState_congr {n m T : ℕ} (f : PureForecaster T) {ω1 ω2 : Latent n m}
    {y1 y2 : Fin T → Bool} (p : UnitI) (step : ℕ) (hs : step ≤ T)
    (hbits : ∀ i : Fin T, i.val < step → y1 i = y2 i)
    (hhist : ∀ u : Fin T, u.val < step → histAt u ω1 = histAt u ω2) :
    counterState f ω1 y1 p step hs = counterState f ω2 y2 p step hs := by
  induction step with
  | zero => rfl
  | succ k ih =>
    unfold counterState
    have hprev := ih (Nat.le_of_succ_le hs)
      (fun i hi => hbits i (Nat.lt_succ_of_lt hi))
      (fun u hu => hhist u (Nat.lt_succ_of_lt hu))
    have hrep : repAt f y1 ⟨k, hs⟩ = repAt f y2 ⟨k, hs⟩ :=
      repAt_congr f ⟨k, hs⟩ (fun i hi => hbits i (Nat.lt_succ_of_lt hi))
    have hhk : histAt ⟨k, hs⟩ ω1 = histAt ⟨k, hs⟩ ω2 := hhist ⟨k, hs⟩ (Nat.lt_succ_self k)
    have hB : BAt (p : ℝ) ⟨k, hs⟩ ω1 ↔ BAt (p : ℝ) ⟨k, hs⟩ ω2 := by
      unfold BAt; rw [hhk]
    have hC : isCoreCenterAt (p : ℝ) ⟨k, hs⟩ ω1 ↔ isCoreCenterAt (p : ℝ) ⟨k, hs⟩ ω2 := by
      unfold isCoreCenterAt; rw [hhk]
    simp only [hprev, hrep, hB, hC]

lemma counterState_eq_zero_of_not_mem {n m T : ℕ} (f : PureForecaster T) (ω : Latent n m)
    (y : Fin T → Bool) (p : UnitI) (step : ℕ) (hs : step ≤ T)
    (hnot : p ∉ usedUpTo f y step) :
    counterState f ω y p step hs = 0 := by
  induction step with
  | zero => rfl
  | succ k ih =>
    unfold counterState
    have hnot_k : p ∉ usedUpTo f y k := fun hmem =>
      hnot (by rw [usedUpTo_succ f y ⟨k, hs⟩]; exact Finset.mem_insert_of_mem hmem)
    have hne : repAt f y ⟨k, hs⟩ ≠ p := fun heq =>
      hnot (by rw [usedUpTo_succ f y ⟨k, hs⟩, heq]; exact Finset.mem_insert_self _ _)
    rw [ih (Nat.le_of_succ_le hs) hnot_k]
    simp [hne]

/-- Crucial counter invariant: `counterState ≤ batchSize n` always (and `≤ (k-1) % b + 1` inside a genuine core batch). -/
lemma counterState_le_batchSize_aux {n m T : ℕ} (hn : 1 ≤ n) (f : PureForecaster T)
    (ω : Latent n m) (y : Fin T → Bool) (p : UnitI) (step : ℕ) (hs : step ≤ T) :
    counterState f ω y p step hs ≤ batchSize n ∧
    (∀ (k : ℕ) (hk : k + 1 = step),
      (histAt (⟨k, by omega⟩ : Fin T) ω).length = k / batchSize n + 1 →
      (histAt (⟨k, by omega⟩ : Fin T) ω).getLast?.map Prod.fst = coreCell n (p : ℝ) →
      counterState f ω y p step hs ≤ k % batchSize n + 1) := by
  induction step with
  | zero =>
    exact ⟨Nat.zero_le _, fun _ hk => by omega⟩
  | succ k ih =>
    have hbpos := batchSize_pos hn
    rcases ih (Nat.le_of_succ_le hs) with ⟨ih_le, ih_mod⟩
    let t : Fin T := ⟨k, hs⟩
    let kPrev := counterState f ω y p k (Nat.le_of_succ_le hs)
    let kBef := if BAt (p : ℝ) t ω then 0 else kPrev
    have hkBef_le : kBef ≤ batchSize n := by
      dsimp only [kBef]; split_ifs
      · exact Nat.zero_le _
      · exact ih_le
    -- Inside a genuine batch of coreCell n p, kBef ≤ k % b
    have hkBef_mod :
        (histAt t ω).length = k / batchSize n + 1 →
        (histAt t ω).getLast?.map Prod.fst = coreCell n (p : ℝ) →
        kBef ≤ k % batchSize n := by
      intro hlen hcore
      by_cases hmod0 : k % batchSize n = 0
      · have hB : BAt (p : ℝ) t ω := ⟨hmod0, hlen, hcore⟩
        simp [kBef, hB]
      · have hkpos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0'] at hmod0; simp at hmod0
        have hdiv_eq : (k - 1) / batchSize n = k / batchSize n := by
          have hd1 := Nat.div_add_mod (k - 1) (batchSize n)
          have hd2 := Nat.div_add_mod k (batchSize n)
          have hm1 := Nat.mod_lt (k - 1) hbpos
          have hm2 := Nat.mod_lt k hbpos
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmul := Nat.mul_le_mul_left (batchSize n) (show (k - 1) / batchSize n + 1 ≤ k / batchSize n from hlt)
            rw [mul_add, mul_one] at hmul; omega
          · have hmul := Nat.mul_le_mul_left (batchSize n) (show k / batchSize n + 1 ≤ (k - 1) / batchSize n from hgt)
            rw [mul_add, mul_one] at hmul; omega
        have hmod_eq : (k - 1) % batchSize n + 1 = k % batchSize n := by
          have hd1 := Nat.div_add_mod (k - 1) (batchSize n)
          have hd2 := Nat.div_add_mod k (batchSize n)
          rw [hdiv_eq] at hd1; omega
        have hhist_eq : histAt (⟨k - 1, by omega⟩ : Fin T) ω = histAt t ω := by
          apply List.ext_getElem
          · simp only [histAt_length, t, hdiv_eq]
          · intro i _ _; simp [histAt]
        have hprev_le : kPrev ≤ (k - 1) % batchSize n + 1 :=
          ih_mod (k - 1) (by omega) (by rw [hhist_eq, hdiv_eq]; exact hlen) (by rw [hhist_eq]; exact hcore)
        dsimp only [kBef]; split_ifs
        · exact Nat.zero_le _
        · omega
    constructor
    · change (if repAt f y t = p ∧ isCoreCenterAt (p : ℝ) t ω then kBef + 1 else kBef) ≤ batchSize n
      split_ifs with hinc
      · have hbm := hkBef_mod hinc.2.1.1 hinc.2.2
        have hlt := Nat.mod_lt k hbpos
        omega
      · exact hkBef_le
    · intro k' hk' hlen hcore
      have hk_eq : k' = k := by omega
      subst k'
      have hbm := hkBef_mod hlen hcore
      change (if repAt f y t = p ∧ isCoreCenterAt (p : ℝ) t ω then kBef + 1 else kBef) ≤ k % batchSize n + 1
      split_ifs <;> omega

lemma kBefore_mul_delta_sq_le_one {n m T : ℕ} (hn : 1 ≤ n) (f : PureForecaster T)
    (ω : Latent n m) (y : Fin T → Bool) (p : UnitI) (t : Fin T) :
    (kBefore f ω y p t : ℝ) * (deltaVal n) ^ 2 ≤ 1 := by
  have hk_le : kBefore f ω y p t ≤ batchSize n := by
    unfold kBefore; split_ifs
    · exact Nat.zero_le _
    · exact (counterState_le_batchSize_aux hn f ω y p t.val (Nat.le_of_lt t.isLt)).1
  calc
    (kBefore f ω y p t : ℝ) * (deltaVal n) ^ 2
      ≤ (batchSize n : ℝ) * (deltaVal n) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) (sq_nonneg _)
    _ = 1 / 16 := batchSize_mul_delta_sq hn
    _ ≤ 1 := by norm_num

lemma kAfter_mul_delta_sq_le_one {n m T : ℕ} (hn : 1 ≤ n) (f : PureForecaster T)
    (ω : Latent n m) (y : Fin T → Bool) (p : UnitI) (t : Fin T) :
    (kAfter f ω y p t : ℝ) * (deltaVal n) ^ 2 ≤ 1 := by
  have hk_le : kAfter f ω y p t ≤ batchSize n :=
    (counterState_le_batchSize_aux hn f ω y p (t.val + 1) t.isLt).1
  calc
    (kAfter f ω y p t : ℝ) * (deltaVal n) ^ 2
      ≤ (batchSize n : ℝ) * (deltaVal n) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) (sq_nonneg _)
    _ = 1 / 16 := batchSize_mul_delta_sq hn
    _ ≤ 1 := by norm_num

/-- Total potential immediately before bit `y t`. -/
noncomputable def phiBefore {n m T : ℕ} (P' : WordLaw n m) (ε : ℝ) (f : PureForecaster T)
    (ω : Latent n m) (y : Fin T → Bool) (t : Fin T) : ℝ :=
  ∑ p ∈ usedUpTo f y (t.val + 1),
    potF ε (deltaVal n) (signAt (p : ℝ) t ω * discUpTo f y t.val p)
      (alphaAt P' ε (p : ℝ) t (histAt t ω)) (kBefore f ω y p t)

/-- Total potential immediately after bit `y t`. -/
noncomputable def phiAfter {n m T : ℕ} (P' : WordLaw n m) (ε : ℝ) (f : PureForecaster T)
    (ω : Latent n m) (y : Fin T → Bool) (t : Fin T) : ℝ :=
  ∑ p ∈ usedUpTo f y (t.val + 1),
    potF ε (deltaVal n) (signAt (p : ℝ) t ω * discUpTo f y (t.val + 1) p)
      (alphaAt P' ε (p : ℝ) t (histAt t ω)) (kAfter f ω y p t)

lemma phiBefore_zero {n m T : ℕ} (hn : 1 ≤ n) (P' : WordLaw n m) (ε : ℝ)
    (f : PureForecaster T) (ω : Latent n m) (y : Fin T → Bool) (hT0 : 0 < T) :
    phiBefore P' ε f ω y ⟨0, hT0⟩ = 0 := by
  unfold phiBefore
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [discUpTo_zero, mul_zero, kBefore_zero, potF_zero (deltaVal_pos hn)]

lemma phiAfter_last_le_calScore {n m T : ℕ} (hn : 1 ≤ n) {P' : WordLaw n m} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : ∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h)
    (hL : ∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h)
    (f : PureForecaster T) {ω : Latent n m} (hwpos : 0 < latentWeight P' ω)
    (y : Fin T → Bool) (hT0 : 0 < T) :
    phiAfter P' ε f ω y ⟨T - 1, by omega⟩ ≤ calScore (play f (fun u _ => y u)) := by
  let tLast : Fin T := ⟨T - 1, by omega⟩
  have hT_eq : tLast.val + 1 = T := by simp [tLast]; omega
  have hpos_last : 0 < histMass P' tLast (histAt tLast ω) :=
    lt_of_lt_of_le hwpos (Finset.single_le_sum (fun x _ => latentWeight_nonneg P' x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩))
  have hused_eq : usedUpTo f y (tLast.val + 1) =
      Finset.univ.image (fun t : Fin T => (play f (fun u _ => y u) t).1) := by
    rw [hT_eq]
    unfold usedUpTo repAt
    congr 1; ext u; simp [u.isLt]
  unfold phiAfter calScore
  rw [hused_eq]
  refine Finset.sum_le_sum fun p _ => ?_
  have hα_le : alphaAt P' ε (p : ℝ) tLast (histAt tLast ω) ≤ 1 :=
    (alphaAt_bounds hn hε0 hε1 hR hL (p : ℝ) hpos_last).2
  have hk_le : (kAfter f ω y p tLast : ℝ) * (deltaVal n) ^ 2 ≤ 1 :=
    kAfter_mul_delta_sq_le_one hn f ω y p tLast
  have hpot := potF_le_abs (x := signAt (p : ℝ) tLast ω * discUpTo f y (tLast.val + 1) p)
    hε0 (deltaVal_pos hn) hα_le hk_le
  refine le_trans hpot ?_
  rw [abs_mul, signAt, signOfHist, signOf_abs, one_mul, hT_eq]
  unfold discUpTo repAt
  have hfilt : Finset.univ.filter (fun u : Fin T => u.val < T ∧ (play f (fun t _ => y t) u).1 = p) =
      Finset.univ.filter (fun u : Fin T => (play f (fun t _ => y t) u).1 = p) := by
    ext u; simp [u.isLt]
  rw [hfilt]
  have hneg : ∑ u ∈ Finset.univ.filter (fun u : Fin T => (play f (fun t _ => y t) u).1 = p),
      ((p : ℝ) - (if y u then (1 : ℝ) else 0)) =
      -(∑ u ∈ Finset.univ.filter (fun u : Fin T => (play f (fun t _ => y t) u).1 = p),
        ((if (play f (fun t _ => y t) u).2 then (1 : ℝ) else 0) - (p : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [play_apply_eq]; ring
  rw [hneg, abs_neg]

/-- Pure finite telescoping identity for `phiAfter` and `phiBefore`. -/
lemma telescope_sum_fin {T : ℕ} (hT0 : 0 < T) (A B : Fin T → ℝ) (hB0 : B ⟨0, hT0⟩ = 0) :
    A ⟨T - 1, by omega⟩ =
      (∑ t : Fin T, (A t - B t)) +
      (∑ i : Fin (T - 1), (B ⟨i.val + 1, by omega⟩ - A ⟨i.val, by omega⟩)) := by
  have hsub : ∀ k : ℕ, (hk : k < T) →
      A ⟨k, hk⟩ =
        (∑ i : Fin (k + 1), (A ⟨i.val, by omega⟩ - B ⟨i.val, by omega⟩)) +
        (∑ i : Fin k, (B ⟨i.val + 1, by omega⟩ - A ⟨i.val, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [hB0]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hs1 : (∑ i : Fin (k + 1 + 1), (A ⟨i.val, by omega⟩ - B ⟨i.val, by omega⟩)) =
          (∑ i : Fin (k + 1), (A ⟨i.val, by omega⟩ - B ⟨i.val, by omega⟩)) +
            (A ⟨k + 1, hk⟩ - B ⟨k + 1, hk⟩) := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hs2 : (∑ i : Fin (k + 1), (B ⟨i.val + 1, by omega⟩ - A ⟨i.val, by omega⟩)) =
          (∑ i : Fin k, (B ⟨i.val + 1, by omega⟩ - A ⟨i.val, by omega⟩)) +
            (B ⟨k + 1, hk⟩ - A ⟨k, by omega⟩) := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [hs1, hs2]
      linarith
  have hlast := hsub (T - 1) (by omega)
  have heq1 : ∑ i : Fin (T - 1 + 1), (A ⟨i.val, by omega⟩ - B ⟨i.val, by omega⟩) =
      ∑ t : Fin T, (A t - B t) := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h; exact Fin.ext (Fin.mk.inj h)
    · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  rw [heq1] at hlast
  exact hlast

/-- Within-date expected potential gain at step `t` for fixed `ω` with `latentWeight P' ω > 0`. -/
lemma within_date_expected_gain {n m T : ℕ} (hn : 1 ≤ n) {P' : WordLaw n m} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : ∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h)
    (hL : ∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h)
    (f : PureForecaster T) {ω : Latent n m} (hwpos : 0 < latentWeight P' ω) (t : Fin T) :
    (if isCenterAt t ω then ε * deltaVal n * (3 / 16) / 48 else 0) ≤
      ∑ y : Fin T → Bool, bitProd ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t) := by
  have hpos_t : 0 < histMass P' t (histAt t ω) :=
    lt_of_lt_of_le hwpos (Finset.single_le_sum (fun x _ => latentWeight_nonneg P' x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩))
  -- Collapse phiAfter - phiBefore to the single term p = repAt f y t
  have hdiff_eq : ∀ y : Fin T → Bool,
      phiAfter P' ε f ω y t - phiBefore P' ε f ω y t =
        potF ε (deltaVal n)
          (signAt (repAt f y t : ℝ) t ω * discUpTo f y t.val (repAt f y t) +
            signAt (repAt f y t : ℝ) t ω * ((repAt f y t : ℝ) - if y t then (1 : ℝ) else 0))
          (alphaAt P' ε (repAt f y t : ℝ) t (histAt t ω))
          (if isCoreCenterAt (repAt f y t : ℝ) t ω
            then kBefore f ω y (repAt f y t) t + 1 else kBefore f ω y (repAt f y t) t) -
        potF ε (deltaVal n)
          (signAt (repAt f y t : ℝ) t ω * discUpTo f y t.val (repAt f y t))
          (alphaAt P' ε (repAt f y t : ℝ) t (histAt t ω))
          (kBefore f ω y (repAt f y t) t) := by
    intro y
    unfold phiAfter phiBefore
    rw [← Finset.sum_sub_distrib]
    have hmem : repAt f y t ∈ usedUpTo f y (t.val + 1) := by
      rw [usedUpTo_succ]; exact Finset.mem_insert_self _ _
    rw [Finset.sum_eq_single (repAt f y t)]
    · rw [discUpTo_succ, kAfter_eq]
      simp only [↓reduceIte, true_and, mul_add]
    · intro p _ hne
      rw [discUpTo_succ, kAfter_eq]
      have hne' : repAt f y t ≠ p := hne.symm
      simp [hne']
    · intro hnot; exact absurd hmem hnot
  -- Express as a function of (y_pref : Fin t.val → Bool, y t : Bool)
  let extY : (Fin t.val → Bool) → Bool → (Fin T → Bool) := fun yp b u =>
    if h1 : u.val < t.val then yp ⟨u.val, h1⟩ else if u = t then b else false
  let G : (Fin t.val → Bool) → Bool → ℝ := fun yp b =>
    let y0 := extY yp b
    let p := repAt f y0 t
    let x := signAt (p : ℝ) t ω * discUpTo f y0 t.val p
    let k := kBefore f ω y0 p t
    let k' := if isCoreCenterAt (p : ℝ) t ω then k + 1 else k
    potF ε (deltaVal n)
      (x + signAt (p : ℝ) t ω * ((p : ℝ) - if b then (1 : ℝ) else 0))
      (alphaAt P' ε (p : ℝ) t (histAt t ω)) k' -
    potF ε (deltaVal n) x (alphaAt P' ε (p : ℝ) t (histAt t ω)) k
  have hmatch : ∀ y : Fin T → Bool,
      phiAfter P' ε f ω y t - phiBefore P' ε f ω y t =
        G (fun i : Fin t.val => y ⟨i.val, lt_trans i.isLt t.isLt⟩) (y t) := by
    intro y
    rw [hdiff_eq y]
    let y0 := extY (fun i : Fin t.val => y ⟨i.val, lt_trans i.isLt t.isLt⟩) (y t)
    have hbits : ∀ i : Fin T, i.val < t.val → y0 i = y i := by
      intro i hi; dsimp only [y0, extY]; split_ifs; rfl
    have hrep : repAt f y0 t = repAt f y t := repAt_congr f t hbits
    have hdisc : discUpTo f y0 t.val (repAt f y t) = discUpTo f y t.val (repAt f y t) :=
      discUpTo_congr f (repAt f y t) hbits
    have hk : kBefore f ω y0 (repAt f y t) t = kBefore f ω y (repAt f y t) t := by
      unfold kBefore
      rw [counterState_congr f (repAt f y t) t.val (Nat.le_of_lt t.isLt) hbits (fun _ _ => rfl)]
    dsimp only [G]
    rw [show extY (fun i : Fin t.val => y ⟨i.val, lt_trans i.isLt t.isLt⟩) (y t) = y0 from rfl,
      hrep, hdisc, hk]
  simp_rw [hmatch]
  rw [sum_bitProd_step ω t G]
  have hstep_ge : ∀ yp : Fin t.val → Bool,
      (if isCenterAt t ω then ε * deltaVal n * (3 / 16) / 48 else 0) ≤
        qAt t ω * G yp true + (1 - qAt t ω) * G yp false := by
    intro yp
    let y0 := extY yp true
    have hy0_eq : ∀ b : Bool, ∀ i : Fin T, i.val < t.val → extY yp b i = y0 i := by
      intro b i hi
      dsimp only [y0, extY]
      split_ifs
      rfl
    let p := repAt f y0 t
    let x := signAt (p : ℝ) t ω * discUpTo f y0 t.val p
    let k := kBefore f ω y0 p t
    let α := alphaAt P' ε (p : ℝ) t (histAt t ω)
    have hG_true : G yp true =
        potF ε (deltaVal n) (x + signOf (p : ℝ) (qAt t ω) * ((p : ℝ) - 1)) α
          (if isCoreCenterAt (p : ℝ) t ω then k + 1 else k) -
        potF ε (deltaVal n) x α k := by
      dsimp only [G, y0, p, x, k, α, signAt, signOfHist, qAt]
      simp
    have hG_false : G yp false =
        potF ε (deltaVal n) (x + signOf (p : ℝ) (qAt t ω) * (p : ℝ)) α
          (if isCoreCenterAt (p : ℝ) t ω then k + 1 else k) -
        potF ε (deltaVal n) x α k := by
      have hrep_f : repAt f (extY yp false) t = p := repAt_congr f t (hy0_eq false)
      have hdisc_f : discUpTo f (extY yp false) t.val p = discUpTo f y0 t.val p :=
        discUpTo_congr f p (hy0_eq false)
      have hk_f : kBefore f ω (extY yp false) p t = k := by
        unfold kBefore
        rw [counterState_congr f p t.val (Nat.le_of_lt t.isLt) (hy0_eq false) (fun _ _ => rfl)]
        rfl
      dsimp only [G]
      rw [hrep_f, hdisc_f, hk_f]
      simp [x, k, α, signAt, signOfHist, qAt]
    rw [hG_true, hG_false]
    have hα_ge : ε / 2 ≤ α := (alphaAt_bounds hn hε0 hε1 hR hL (p : ℝ) hpos_t).1
    have hk_le : (k : ℝ) * (deltaVal n) ^ 2 ≤ 1 := kBefore_mul_delta_sq_le_one hn f ω y0 p t
    have hq_b := qAt_bounds hn t ω
    by_cases hc : isCenterAt t ω
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
      have hiff := isCoreCenterAt_iff_abs_le hn (p : ℝ) hc
      have hk'_eq : (if isCoreCenterAt (p : ℝ) t ω then k + 1 else k) =
          (if |(p : ℝ) - qAt t ω| ≤ deltaVal n then k + 1 else k) := by
        by_cases h1 : isCoreCenterAt (p : ℝ) t ω
        · simp [h1, hiff.mp h1]
        · simp [h1, show ¬ (|(p : ℝ) - qAt t ω| ≤ deltaVal n) from fun h => h1 (hiff.mpr h)]
      rw [hk'_eq]
      exact within_date_gain_center hε0 (deltaVal_pos hn) (deltaVal_le_quarter hn)
        hα_ge hk_le p.2.1 p.2.2 hq_b.1 hq_b.2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
      have hkk : k ≤ if isCoreCenterAt (p : ℝ) t ω then k + 1 else k := by split_ifs <;> omega
      have hnn := within_date_gain_nonneg (x := x) (p := (p : ℝ)) (q := qAt t ω)
        hε0 (deltaVal_pos hn) hα_ge hk_le hkk (by linarith) (by linarith)
      exact le_trans (mul_nonneg (by positivity) (abs_nonneg _)) hnn
  calc
    (if isCenterAt t ω then ε * deltaVal n * (3 / 16) / 48 else 0)
      = (∑ yp : Fin t.val → Bool,
          ∏ i : Fin t.val, bernProb (qAt ⟨i.val, lt_trans i.isLt t.isLt⟩ ω) (yp i)) *
        (if isCenterAt t ω then ε * deltaVal n * (3 / 16) / 48 else 0) := by
        have hsum1 : ∑ yp : Fin t.val → Bool,
            ∏ i : Fin t.val, bernProb (qAt ⟨i.val, lt_trans i.isLt t.isLt⟩ ω) (yp i) = 1 := by
          rw [← Fintype.prod_sum (fun (i : Fin t.val) (b : Bool) =>
            bernProb (qAt ⟨i.val, lt_trans i.isLt t.isLt⟩ ω) b)]
          simp [bernProb_true_add_false]
        rw [hsum1, one_mul]
    _ = ∑ yp : Fin t.val → Bool,
          (∏ i : Fin t.val, bernProb (qAt ⟨i.val, lt_trans i.isLt t.isLt⟩ ω) (yp i)) *
            (if isCenterAt t ω then ε * deltaVal n * (3 / 16) / 48 else 0) := by
        rw [Finset.sum_mul]
    _ ≤ ∑ yp : Fin t.val → Bool,
          (∏ i : Fin t.val, bernProb (qAt ⟨i.val, lt_trans i.isLt t.isLt⟩ ω) (yp i)) *
            (qAt t ω * G yp true + (1 - qAt t ω) * G yp false) := by
        refine Finset.sum_le_sum fun yp _ => ?_
        refine mul_le_mul_of_nonneg_left (hstep_ge yp) ?_
        refine Finset.prod_nonneg fun i _ => ?_
        have hq := qAt_bounds hn ⟨i.val, lt_trans i.isLt t.isLt⟩ ω
        exact bernProb_nonneg (by linarith) (by linarith) (yp i)

/-- Between-date expected potential change `t → t + 1` is nonnegative. -/
lemma between_date_expected_nonneg {n m T : ℕ} (hn : 1 ≤ n) {P' : WordLaw n m} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : ∀ h : NeWord n m, ε * prefMass P' h ≤ rMass P' h)
    (hL : ∀ h : NeWord n m, ε * prefMass P' h ≤ lMass P' h)
    (f : PureForecaster T) {t t' : Fin T} (htt : t'.val = t.val + 1) :
    0 ≤ ∑ ω : Latent n m, ∑ y : Fin T → Bool,
      jointWeight P' ω y * (phiBefore P' ε f ω y t' - phiAfter P' ε f ω y t) := by
  -- Step 1: phiBefore t' can be summed over usedUpTo f y (t.val + 1) (since new report has E = 0, k = 0)
  have hdiff_eq : ∀ (ω : Latent n m) (y : Fin T → Bool),
      phiBefore P' ε f ω y t' - phiAfter P' ε f ω y t =
        ∑ p ∈ usedUpTo f y (t.val + 1),
          (potF ε (deltaVal n) (signAt (p : ℝ) t' ω * discUpTo f y (t.val + 1) p)
              (alphaAt P' ε (p : ℝ) t' (histAt t' ω)) (if BAt (p : ℝ) t' ω then 0 else kAfter f ω y p t) -
           potF ε (deltaVal n) (signAt (p : ℝ) t ω * discUpTo f y (t.val + 1) p)
              (alphaAt P' ε (p : ℝ) t (histAt t ω)) (kAfter f ω y p t)) := by
    intro ω y
    unfold phiBefore phiAfter
    have hused' : usedUpTo f y (t'.val + 1) = insert (repAt f y t') (usedUpTo f y (t.val + 1)) := by
      rw [usedUpTo_succ, htt]
    have hphiB : ∑ p ∈ usedUpTo f y (t'.val + 1),
        potF ε (deltaVal n) (signAt (p : ℝ) t' ω * discUpTo f y t'.val p)
          (alphaAt P' ε (p : ℝ) t' (histAt t' ω)) (kBefore f ω y p t') =
        ∑ p ∈ usedUpTo f y (t.val + 1),
          potF ε (deltaVal n) (signAt (p : ℝ) t' ω * discUpTo f y (t.val + 1) p)
            (alphaAt P' ε (p : ℝ) t' (histAt t' ω)) (if BAt (p : ℝ) t' ω then 0 else kAfter f ω y p t) := by
      rw [hused']
      by_cases hmem : repAt f y t' ∈ usedUpTo f y (t.val + 1)
      · rw [Finset.insert_eq_of_mem hmem]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [htt, kBefore_succ f ω y p htt]
      · rw [Finset.sum_insert hmem]
        have hzero : potF ε (deltaVal n) (signAt (repAt f y t' : ℝ) t' ω * discUpTo f y t'.val (repAt f y t'))
            (alphaAt P' ε (repAt f y t' : ℝ) t' (histAt t' ω)) (kBefore f ω y (repAt f y t') t') = 0 := by
          rw [htt, discUpTo_eq_zero_of_not_mem f y hmem, mul_zero]
          have hk0 : kBefore f ω y (repAt f y t') t' = 0 := by
            rw [kBefore_succ f ω y _ htt]
            unfold kAfter
            rw [counterState_eq_zero_of_not_mem f ω y _ (t.val + 1) t.isLt hmem]
            split_ifs <;> rfl
          rw [hk0, potF_zero (deltaVal_pos hn)]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [htt, kBefore_succ f ω y p htt]
    rw [hphiB, ← Finset.sum_sub_distrib]
  -- Step 2: Marginalize out suffix bits y_{t+1}, ..., y_{T-1}
  let extP : (Fin (t.val + 1) → Bool) → (Fin T → Bool) := fun yp u =>
    if h1 : u.val < t.val + 1 then yp ⟨u.val, h1⟩ else false
  have hstep_pref : ∀ ω : Latent n m,
      ∑ y : Fin T → Bool, bitProd ω y * (phiBefore P' ε f ω y t' - phiAfter P' ε f ω y t) =
        ∑ yp : Fin (t.val + 1) → Bool,
          (∏ i : Fin (t.val + 1), bernProb (qAt ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ ω) (yp i)) *
          ∑ p ∈ usedUpTo f (extP yp) (t.val + 1),
            (potF ε (deltaVal n) (signAt (p : ℝ) t' ω * discUpTo f (extP yp) (t.val + 1) p)
                (alphaAt P' ε (p : ℝ) t' (histAt t' ω)) (if BAt (p : ℝ) t' ω then 0 else kAfter f ω (extP yp) p t) -
             potF ε (deltaVal n) (signAt (p : ℝ) t ω * discUpTo f (extP yp) (t.val + 1) p)
                (alphaAt P' ε (p : ℝ) t (histAt t ω)) (kAfter f ω (extP yp) p t)) := by
    intro ω
    let G : (Fin (t.val + 1) → Bool) → ℝ := fun yp =>
      ∑ p ∈ usedUpTo f (extP yp) (t.val + 1),
        (potF ε (deltaVal n) (signAt (p : ℝ) t' ω * discUpTo f (extP yp) (t.val + 1) p)
            (alphaAt P' ε (p : ℝ) t' (histAt t' ω)) (if BAt (p : ℝ) t' ω then 0 else kAfter f ω (extP yp) p t) -
         potF ε (deltaVal n) (signAt (p : ℝ) t ω * discUpTo f (extP yp) (t.val + 1) p)
            (alphaAt P' ε (p : ℝ) t (histAt t ω)) (kAfter f ω (extP yp) p t))
    have hmatch : ∀ y : Fin T → Bool,
        phiBefore P' ε f ω y t' - phiAfter P' ε f ω y t =
          G (fun i : Fin (t.val + 1) => y ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩) := by
      intro y
      rw [hdiff_eq ω y]
      let y0 := extP (fun i : Fin (t.val + 1) => y ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩)
      have hbits : ∀ i : Fin T, i.val < t.val + 1 → y0 i = y i := by
        intro i hi; dsimp only [y0, extP]; split_ifs; rfl
      have hused : usedUpTo f y0 (t.val + 1) = usedUpTo f y (t.val + 1) := usedUpTo_congr f hbits
      dsimp only [G]
      rw [show extP (fun i : Fin (t.val + 1) => y ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩) = y0 from rfl, hused]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hdisc : discUpTo f y0 (t.val + 1) p = discUpTo f y (t.val + 1) p := discUpTo_congr f p hbits
      have hk : kAfter f ω y0 p t = kAfter f ω y p t :=
        counterState_congr f p (t.val + 1) t.isLt hbits (fun _ _ => rfl)
      rw [hdisc, hk]
    simp_rw [hmatch]
    exact sum_bitProd_prefix_only ω (t.val + 1) t.isLt G
  -- Step 3: Swap ∑ ω and ∑ yp, group ω by histAt t ω, and apply between_date_potential_nonneg
  have htotal : ∑ ω : Latent n m, ∑ y : Fin T → Bool,
      jointWeight P' ω y * (phiBefore P' ε f ω y t' - phiAfter P' ε f ω y t) =
      ∑ yp : Fin (t.val + 1) → Bool,
        ∑ ω : Latent n m,
          latentWeight P' ω *
          ((∏ i : Fin (t.val + 1), bernProb (qAt ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ ω) (yp i)) *
           ∑ p ∈ usedUpTo f (extP yp) (t.val + 1),
             (potF ε (deltaVal n) (signAt (p : ℝ) t' ω * discUpTo f (extP yp) (t.val + 1) p)
                 (alphaAt P' ε (p : ℝ) t' (histAt t' ω)) (if BAt (p : ℝ) t' ω then 0 else kAfter f ω (extP yp) p t) -
              potF ε (deltaVal n) (signAt (p : ℝ) t ω * discUpTo f (extP yp) (t.val + 1) p)
                 (alphaAt P' ε (p : ℝ) t (histAt t ω)) (kAfter f ω (extP yp) p t))) := by
    have h1 : ∀ ω : Latent n m,
        ∑ y : Fin T → Bool, jointWeight P' ω y * (phiBefore P' ε f ω y t' - phiAfter P' ε f ω y t) =
        latentWeight P' ω *
          ∑ y : Fin T → Bool, bitProd ω y * (phiBefore P' ε f ω y t' - phiAfter P' ε f ω y t) := by
      intro ω; unfold jointWeight; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h1, hstep_pref, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [htotal]
  refine Finset.sum_nonneg fun yp _ => ?_
  -- Group ω by h = histAt t ω
  let H := (Finset.univ : Finset (Latent n m)).image (histAt t)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := H) (g := histAt t)
    (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
  refine Finset.sum_nonneg fun h hh => ?_
  rcases Finset.mem_image.mp hh with ⟨ω0, _, rfl⟩
  let bProdH : ℝ := ∏ i : Fin (t.val + 1),
    bernProb (qAt ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ ω0) (yp i)
  have hbProdH_nn : 0 ≤ bProdH := Finset.prod_nonneg fun i _ => by
    have hq := qAt_bounds hn ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ ω0
    exact bernProb_nonneg (by linarith) (by linarith) (yp i)
  have hconst_fiber : ∀ ω ∈ Finset.univ.filter (fun ω : Latent n m => histAt t ω = histAt t ω0),
      latentWeight P' ω *
        ((∏ i : Fin (t.val + 1), bernProb (qAt ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ ω) (yp i)) *
         ∑ p ∈ usedUpTo f (extP yp) (t.val + 1),
           (potF ε (deltaVal n) (signAt (p : ℝ) t' ω * discUpTo f (extP yp) (t.val + 1) p)
               (alphaAt P' ε (p : ℝ) t' (histAt t' ω)) (if BAt (p : ℝ) t' ω then 0 else kAfter f ω (extP yp) p t) -
            potF ε (deltaVal n) (signAt (p : ℝ) t ω * discUpTo f (extP yp) (t.val + 1) p)
               (alphaAt P' ε (p : ℝ) t (histAt t ω)) (kAfter f ω (extP yp) p t))) =
      bProdH * ∑ p ∈ usedUpTo f (extP yp) (t.val + 1),
        latentWeight P' ω *
          (potF ε (deltaVal n) (signAt (p : ℝ) t' ω * discUpTo f (extP yp) (t.val + 1) p)
              (alphaAt P' ε (p : ℝ) t' (histAt t' ω)) (if BAt (p : ℝ) t' ω then 0 else kAfter f ω0 (extP yp) p t) -
           potF ε (deltaVal n) (signAt (p : ℝ) t ω * discUpTo f (extP yp) (t.val + 1) p)
              (alphaAt P' ε (p : ℝ) t (histAt t ω0)) (kAfter f ω0 (extP yp) p t)) := by
    intro ω hω
    have hωeq : histAt t ω = histAt t ω0 := (Finset.mem_filter.mp hω).2
    have hhist_le : ∀ u : Fin T, u.val < t.val + 1 → histAt u ω = histAt u ω0 := by
      intro u hu
      exact histAt_eq_of_le (show u ≤ t by change u.val ≤ t.val; omega) hωeq
    have hb_eq : ∏ i : Fin (t.val + 1), bernProb (qAt ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ ω) (yp i) =
        bProdH := by
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold qAt; rw [hhist_le ⟨i.val, lt_of_lt_of_le i.isLt t.isLt⟩ i.isLt]
    rw [hb_eq, ← mul_assoc, mul_comm (latentWeight P' ω) bProdH, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have hk_eq : kAfter f ω (extP yp) p t = kAfter f ω0 (extP yp) p t :=
      counterState_congr f p (t.val + 1) t.isLt (fun _ _ => rfl) hhist_le
    rw [hk_eq, hωeq]
  rw [Finset.sum_congr rfl hconst_fiber, ← Finset.mul_sum, Finset.sum_comm]
  refine mul_nonneg hbProdH_nn (Finset.sum_nonneg fun p _ => ?_)
  exact between_date_potential_nonneg hn hε0 hε1 hR hL (p : ℝ) (discUpTo f (extP yp) (t.val + 1) p)
    (kAfter_mul_delta_sq_le_one hn f ω0 (extP yp) p t) htt (histAt t ω0)

/-- Expected number of genuine center dates equals `b * meanLen P' / 2`. -/
lemma expected_center_dates {n m T : ℕ} (hn : 1 ≤ n) (hT : 16 * n ^ 2 * m ≤ T) (P' : WordLaw n m) :
    ∑ t : Fin T, ∑ ω : Latent n m,
      (if isCenterAt t ω then latentWeight P' ω else 0) =
    (batchSize n : ℝ) * meanLen P' / 2 := by
  have hbpos := batchSize_pos hn
  have hT_b : batchSize n * m ≤ T := hT
  -- Step 1: For fixed ω, count t : Fin T with isCenterAt t ω
  have hcount : ∀ ω : Latent n m,
      (Finset.univ.filter (fun t : Fin T => isCenterAt t ω)).card =
        batchSize n * (Finset.univ.filter (fun r : Fin m =>
          r.val < ω.1.1.length ∧ ω.2 r = AuxSign.zero)).card := by
    intro ω
    let R := Finset.univ.filter (fun r : Fin m => r.val < ω.1.1.length ∧ ω.2 r = AuxSign.zero)
    have hbij : (Finset.univ.filter (fun t : Fin T => isCenterAt t ω)).card =
        (R ×ˢ Finset.range (batchSize n)).card := by
      refine Finset.card_bij
        (fun t ht =>
          have h1 : t.val / batchSize n < ω.1.1.length := by
            have := (Finset.mem_filter.mp ht).2.1; rw [histAt_length] at this; omega
          (⟨t.val / batchSize n, lt_of_lt_of_le h1 ω.1.2⟩, t.val % batchSize n))
        ?_ ?_ ?_
      · intro t ht
        have hc := (Finset.mem_filter.mp ht).2
        have hlt : t.val / batchSize n < ω.1.1.length := by
          have := hc.1; rw [histAt_length] at this; omega
        have hs : ω.2 ⟨t.val / batchSize n, lt_of_lt_of_le hlt ω.1.2⟩ = AuxSign.zero := by
          have h2 := hc.2
          rw [histAt_getLast_of_genuine hlt] at h2
          simpa using h2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hs⟩,
          Finset.mem_range.mpr (Nat.mod_lt t.val hbpos)⟩
      · intro t1 _ t2 _ heq
        have hdiv : t1.val / batchSize n = t2.val / batchSize n :=
          congrArg Fin.val (Prod.mk.inj heq).1
        have hmod : t1.val % batchSize n = t2.val % batchSize n := (Prod.mk.inj heq).2
        apply Fin.ext
        rw [← Nat.div_add_mod t1.val (batchSize n), ← Nat.div_add_mod t2.val (batchSize n),
          hdiv, hmod]
      · intro p hp
        rcases p with ⟨r, j⟩
        rcases Finset.mem_product.mp hp with ⟨hr, hj⟩
        have hr_spec := (Finset.mem_filter.mp hr).2
        have hj_lt : j < batchSize n := Finset.mem_range.mp hj
        have ht_lt : batchSize n * r.val + j < T := by
          have hrm : r.val + 1 ≤ m := r.isLt
          have hmul : batchSize n * (r.val + 1) ≤ batchSize n * m := Nat.mul_le_mul_left _ hrm
          rw [mul_add, mul_one] at hmul
          omega
        let t : Fin T := ⟨batchSize n * r.val + j, ht_lt⟩
        have hdiv : t.val / batchSize n = r.val := by
          simp only [t]
          rw [Nat.mul_add_div hbpos, Nat.div_eq_of_lt hj_lt, add_zero]
        have hmod : t.val % batchSize n = j := by
          simp only [t]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
        refine ⟨t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          unfold isCenterAt isCenterOfHist
          have hlt : t.val / batchSize n < ω.1.1.length := by rw [hdiv]; exact hr_spec.1
          refine ⟨by rw [histAt_length]; omega, ?_⟩
          rw [histAt_getLast_of_genuine hlt]
          simp only [Option.map_some, Option.some.injEq]
          have hfin : (⟨t.val / batchSize n, lt_of_lt_of_le hlt ω.1.2⟩ : Fin m) = r := Fin.ext hdiv
          rw [hfin]; exact hr_spec.2
        · apply Prod.ext
          · exact Fin.ext hdiv
          · exact hmod
    rw [hbij, Finset.card_product, Finset.card_range, mul_comm]
  -- Step 2: Swap sums and marginalize ξ r = AuxSign.zero
  rw [Finset.sum_comm]
  have hinner : ∀ ω : Latent n m,
      ∑ t : Fin T, (if isCenterAt t ω then latentWeight P' ω else 0) =
        (batchSize n : ℝ) * ∑ r : Fin m,
          (if r.val < ω.1.1.length ∧ ω.2 r = AuxSign.zero then latentWeight P' ω else 0) := by
    intro ω
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount ω, Nat.cast_mul, mul_assoc]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hper_r : ∀ r : Fin m,
      ∑ ω : Latent n m, (if r.val < ω.1.1.length ∧ ω.2 r = AuxSign.zero then latentWeight P' ω else 0) =
        (1 / 2 : ℝ) * ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => r.val < ω.1.1.length),
          latentWeight P' ω := by
    intro r
    rw [← Finset.sum_filter]
    have hcoord := sum_latentWeight_coord_eq P' r AuxSign.zero
      (fun ω : Latent n m => r.val < ω.1.1.length) (fun _ _ _ => Iff.rfl)
    have haux : auxProb AuxSign.zero = 1 / 2 := rfl
    rw [haux] at hcoord
    exact (Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl)).trans
      (hcoord.trans (congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl))))
  simp_rw [hper_r]
  rw [← Finset.mul_sum]
  have hsum_len : ∑ r : Fin m,
      ∑ ω ∈ Finset.univ.filter (fun ω : Latent n m => r.val < ω.1.1.length), latentWeight P' ω =
      meanLen P' := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    have hcard_r : ∀ ω : Latent n m,
        ∑ r : Fin m, (if r.val < ω.1.1.length then latentWeight P' ω else 0) =
          latentWeight P' ω * (ω.1.1.length : ℝ) := by
      intro ω
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      norm_cast
      have hbij : (Finset.univ.filter (fun r : Fin m => r.val < ω.1.1.length)).card =
          (Finset.range ω.1.1.length).card := by
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        · intro r1 _ r2 _ h; exact Fin.ext h
        · intro k hk
          have hklt := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_of_lt_of_le hklt ω.1.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
      simpa using hbij
    simp_rw [hcard_r]
    unfold Latent latentWeight meanLen
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfac : ∑ ξ : Fin m → AuxSign,
        P'.prob w * (∏ r : Fin m, auxProb (ξ r)) * (w.1.length : ℝ) =
        P'.prob w * (w.1.length : ℝ) * ∑ ξ : Fin m → AuxSign, ∏ r : Fin m, auxProb (ξ r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => by ring
    rw [hfac, sum_auxSign_prod_eq_one, mul_one]
  rw [hsum_len]; ring

/-- L4 (Eq. 14): Oblivious lower transfer for pure forecasters. -/
theorem oblivious_lower_transfer_pure {n m T : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hT : 16 * n ^ 2 * m ≤ T)
    (P : WordLaw n m) (hU : 0 < strictCount P) :
    ∃ ν : OblivLaw T, ∀ f : PureForecaster T,
      (n : ℝ) * strictCount P / (2048 * Real.logb 2 (4 * (m : ℝ))) ≤
        ∑ y : Fin T → Bool, (ν y).toReal * calScore (play f (fun t _ => y t)) := by
  -- Ensure U* ≥ 1 so that J ≤ log_2(4m) even if 0 < strictCount P < 1
  let Pstar : WordLaw n m := if 1 ≤ strictCount P then P else singletonWordLaw hn hm
  have hUstar_ge1 : 1 ≤ strictCount Pstar := by
    dsimp only [Pstar]
    split_ifs with h1
    · exact h1
    · rw [strictCount_singletonWordLaw hn hm]
  have hU_le_Ustar : strictCount P ≤ strictCount Pstar := by
    dsimp only [Pstar]
    split_ifs with h1
    · exact le_rfl
    · rw [strictCount_singletonWordLaw hn hm]; linarith
  have hUstar_pos : 0 < strictCount Pstar := lt_of_lt_of_le zero_lt_one hUstar_ge1
  rcases dyadic_band_filtering hn hm Pstar hUstar_pos with
    ⟨ε, P', hε_pos, hε_half, hmean, hR, hL⟩
  have hε0 : 0 ≤ ε := hε_pos.le
  have hε1 : ε ≤ 1 := by linarith
  have hT0 : 0 < T := by
    have : 1 ≤ 16 * n ^ 2 * m := by nlinarith
    omega
  refine ⟨oblivLawOf hn P', fun f => ?_⟩
  -- Rewrite LHS expectation via joint sum over (ω, y)
  have hexp_eq : ∑ y : Fin T → Bool,
      (oblivLawOf hn P' y).toReal * calScore (play f (fun t _ => y t)) =
      ∑ ω : Latent n m, ∑ y : Fin T → Bool,
        jointWeight P' ω y * calScore (play f (fun t _ => y t)) := by
    simp_rw [oblivLawOf_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp_eq]
  -- Bound calScore below by terminal potential phiAfter at T - 1
  have hcal_ge : ∑ ω : Latent n m, ∑ y : Fin T → Bool,
      jointWeight P' ω y * phiAfter P' ε f ω y ⟨T - 1, by omega⟩ ≤
      ∑ ω : Latent n m, ∑ y : Fin T → Bool,
        jointWeight P' ω y * calScore (play f (fun t _ => y t)) := by
    refine Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hw0 : latentWeight P' ω = 0
    · simp [jointWeight, hw0]
    · have hwpos : 0 < latentWeight P' ω :=
        lt_of_le_of_ne (latentWeight_nonneg P' ω) (Ne.symm hw0)
      exact mul_le_mul_of_nonneg_left
        (phiAfter_last_le_calScore hn hε0 hε1 hR hL f hwpos y hT0)
        (jointWeight_nonneg hn P' ω y)
  -- Telescope phiAfter at T - 1 into within-date + between-date sums
  have htele : ∑ ω : Latent n m, ∑ y : Fin T → Bool,
      jointWeight P' ω y * phiAfter P' ε f ω y ⟨T - 1, by omega⟩ =
      (∑ t : Fin T, ∑ ω : Latent n m, ∑ y : Fin T → Bool,
        jointWeight P' ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t)) +
      (∑ i : Fin (T - 1), ∑ ω : Latent n m, ∑ y : Fin T → Bool,
        jointWeight P' ω y *
          (phiBefore P' ε f ω y ⟨i.val + 1, by omega⟩ - phiAfter P' ε f ω y ⟨i.val, by omega⟩)) := by
    have hpt : ∀ (ω : Latent n m) (y : Fin T → Bool),
        jointWeight P' ω y * phiAfter P' ε f ω y ⟨T - 1, by omega⟩ =
        (∑ t : Fin T, jointWeight P' ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t)) +
        (∑ i : Fin (T - 1), jointWeight P' ω y *
          (phiBefore P' ε f ω y ⟨i.val + 1, by omega⟩ - phiAfter P' ε f ω y ⟨i.val, by omega⟩)) := by
      intro ω y
      rw [telescope_sum_fin hT0 (phiAfter P' ε f ω y) (phiBefore P' ε f ω y)
        (phiBefore_zero hn P' ε f ω y hT0), mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · calc
        ∑ ω : Latent n m, ∑ y : Fin T → Bool,
            ∑ t : Fin T, jointWeight P' ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t)
          = ∑ ω : Latent n m, ∑ t : Fin T, ∑ y : Fin T → Bool,
              jointWeight P' ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t) :=
            Finset.sum_congr rfl fun ω _ => Finset.sum_comm
        _ = ∑ t : Fin T, ∑ ω : Latent n m, ∑ y : Fin T → Bool,
              jointWeight P' ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t) :=
            Finset.sum_comm
    · calc
        ∑ ω : Latent n m, ∑ y : Fin T → Bool,
            ∑ i : Fin (T - 1), jointWeight P' ω y *
              (phiBefore P' ε f ω y ⟨i.val + 1, by omega⟩ - phiAfter P' ε f ω y ⟨i.val, by omega⟩)
          = ∑ ω : Latent n m, ∑ i : Fin (T - 1), ∑ y : Fin T → Bool,
              jointWeight P' ω y *
                (phiBefore P' ε f ω y ⟨i.val + 1, by omega⟩ - phiAfter P' ε f ω y ⟨i.val, by omega⟩) :=
            Finset.sum_congr rfl fun ω _ => Finset.sum_comm
        _ = ∑ i : Fin (T - 1), ∑ ω : Latent n m, ∑ y : Fin T → Bool,
              jointWeight P' ω y *
                (phiBefore P' ε f ω y ⟨i.val + 1, by omega⟩ - phiAfter P' ε f ω y ⟨i.val, by omega⟩) :=
            Finset.sum_comm
  -- Between-date sum ≥ 0
  have hbet_nn : 0 ≤ ∑ i : Fin (T - 1), ∑ ω : Latent n m, ∑ y : Fin T → Bool,
      jointWeight P' ω y *
        (phiBefore P' ε f ω y ⟨i.val + 1, by omega⟩ - phiAfter P' ε f ω y ⟨i.val, by omega⟩) :=
    Finset.sum_nonneg fun i _ =>
      between_date_expected_nonneg hn hε0 hε1 hR hL f (t := ⟨i.val, by omega⟩)
        (t' := ⟨i.val + 1, by omega⟩) rfl
  -- Within-date sum ≥ (ε * δ * (3/16) / 48) * (b * meanLen P' / 2)
  have hwith_ge : (ε * deltaVal n * (3 / 16) / 48) * ((batchSize n : ℝ) * meanLen P' / 2) ≤
      ∑ t : Fin T, ∑ ω : Latent n m, ∑ y : Fin T → Bool,
        jointWeight P' ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t) := by
    rw [← expected_center_dates hn hT P', Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hw0 : latentWeight P' ω = 0
    · simp [jointWeight, hw0]
    · have hwpos : 0 < latentWeight P' ω :=
        lt_of_le_of_ne (latentWeight_nonneg P' ω) (Ne.symm hw0)
      have hfactor : ∑ y : Fin T → Bool,
          jointWeight P' ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t) =
          latentWeight P' ω * ∑ y : Fin T → Bool,
            bitProd ω y * (phiAfter P' ε f ω y t - phiBefore P' ε f ω y t) := by
        unfold jointWeight; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hfactor]
      have hstep := within_date_expected_gain hn hε0 hε1 hR hL f hwpos t
      have hlhs : (ε * deltaVal n * (3 / 16) / 48) * (if isCenterAt t ω then latentWeight P' ω else 0) =
          latentWeight P' ω * (if isCenterAt t ω then ε * deltaVal n * (3 / 16) / 48 else 0) := by
        split_ifs <;> ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_left hstep hwpos.le
  -- Combine numerical bounds: (ε * δ * (3/16) / 48) * (b * E[A] / 2) ≥ n * strictCount P / (2048 * logb 2 (4m))
  let J : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (m : ℝ) / strictCount Pstar)))
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by
    have : 1 ≤ J := le_max_left 1 _
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hJ_le : (J : ℝ) ≤ Real.logb 2 (4 * (m : ℝ)) :=
    ceil_logb_le_logb_four_mul hm hUstar_ge1
  have hlog_pos : 0 < Real.logb 2 (4 * (m : ℝ)) := lt_of_lt_of_le hJ_pos hJ_le
  have hnum : (n : ℝ) * strictCount P / (2048 * Real.logb 2 (4 * (m : ℝ))) ≤
      (ε * deltaVal n * (3 / 16) / 48) * ((batchSize n : ℝ) * meanLen P' / 2) := by
    have hid1 : (ε * deltaVal n * (3 / 16) / 48) * ((batchSize n : ℝ) * meanLen P' / 2) =
        ((batchSize n : ℝ) * deltaVal n) * (3 / 16) / 96 * (ε * meanLen P') := by ring
    rw [hid1, batchSize_mul_delta hn]
    have hstep1 : (n : ℝ) * (3 / 16) / 96 * (strictCount Pstar / (4 * (J : ℝ))) ≤
        (n : ℝ) * (3 / 16) / 96 * (ε * meanLen P') :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    have hid2 : (n : ℝ) * (3 / 16) / 96 * (strictCount Pstar / (4 * (J : ℝ))) =
        (n : ℝ) * strictCount Pstar / (2048 * (J : ℝ)) := by ring
    rw [hid2] at hstep1
    have hstep2 : (n : ℝ) * strictCount Pstar / (2048 * Real.logb 2 (4 * (m : ℝ))) ≤
        (n : ℝ) * strictCount Pstar / (2048 * (J : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      linarith
    have hstep3 : (n : ℝ) * strictCount P / (2048 * Real.logb 2 (4 * (m : ℝ))) ≤
        (n : ℝ) * strictCount Pstar / (2048 * Real.logb 2 (4 * (m : ℝ))) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hU_le_Ustar (Nat.cast_nonneg n)
    exact le_trans hstep3 (le_trans hstep2 hstep1)
  linarith

end ObliviousTransfer

end CalibLean
