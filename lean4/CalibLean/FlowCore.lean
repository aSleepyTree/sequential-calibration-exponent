import CalibLean.WordBase
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.MeanInequalities

/-!
# Flow Core: Two-Age Filtering, Weak-to-Strict Key Property, and Lemma 7

Purely finite combinatorial layer (`CalibLean.FlowCore`) proving:
- `F1`: Maximal run-head decomposition, two ages `ageA` / `ageJ`, `age_one_or_one`,
  and dyadic age pair cardinality bound `≤ 2 * (1 + Nat.log 2 T) - 1`.
- `F2`: Prefix-causal two-age filter `ageFilter` and the weak-to-strict Key Property
  (`ageFilter_weakRight_decomp`, `ageFilter_weakLeft_decomp`, `ageFilter_weak_to_strict`).
- `F3`: Rank-`< M` serial-mod-`M` emission, dyadic rank-`[K, 2K - 1]` emission,
  and Lemma 7 (`flow_bound_from_geom`).

Uses no direct `MeasureTheory` imports.
-/

open scoped Classical BigOperators

namespace CalibLean

/-! ## Section 0: Weak suffixes and pushforward word laws -/

/-- `h` is a prefix of `w` and every subsequent symbol in `w` is `≥ lastSym h`. -/
def hasWeakRight {n m : ℕ} (h : NeWord n m) (w : Word n m) : Prop :=
  ∃ s : List (Fin n), w.1 = h.1 ++ s ∧ ∀ x ∈ s, lastSym h ≤ x

/-- `h` is a prefix of `w` and every subsequent symbol in `w` is `≤ lastSym h`. -/
def hasWeakLeft {n m : ℕ} (h : NeWord n m) (w : Word n m) : Prop :=
  ∃ s : List (Fin n), w.1 = h.1 ++ s ∧ ∀ x ∈ s, x ≤ lastSym h

/-- Joint probability that `h` occurs as prefix with weakly greater suffix. -/
noncomputable def rMassWeak {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasWeakRight h w), P.prob w

/-- Joint probability that `h` occurs as prefix with weakly smaller suffix. -/
noncomputable def lMassWeak {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasWeakLeft h w), P.prob w

lemma rMassWeak_nonneg {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : 0 ≤ rMassWeak P h :=
  Finset.sum_nonneg fun w _ => P.nonneg w

lemma lMassWeak_nonneg {n m : ℕ} (P : WordLaw n m) (h : NeWord n m) : 0 ≤ lMassWeak P h :=
  Finset.sum_nonneg fun w _ => P.nonneg w

/-- Pushforward of a `WordLaw` along a map between bounded word types. -/
noncomputable def pushforwardLaw {n m m' : ℕ} (φ : Word n m → Word n m')
    (P : WordLaw n m) : WordLaw n m' where
  prob y := ∑ w ∈ Finset.univ.filter (fun w : Word n m => φ w = y), P.prob w
  nonneg _ := Finset.sum_nonneg fun w _ => P.nonneg w
  sum_eq_one := by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Word n m)))
      (t := (Finset.univ : Finset (Word n m'))) (g := φ) (f := P.prob) (fun _ _ => Finset.mem_univ _)
    simpa [hsum] using P.sum_eq_one

lemma meanLen_pushforwardLaw {n m m' : ℕ} (φ : Word n m → Word n m') (P : WordLaw n m) :
    meanLen (pushforwardLaw φ P) = ∑ w : Word n m, P.prob w * ((φ w).1.length : ℝ) := by
  unfold meanLen pushforwardLaw
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Word n m)))
    (t := (Finset.univ : Finset (Word n m'))) (g := φ)
    (f := fun w => P.prob w * ((φ w).1.length : ℝ)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.mp hw).2]

lemma rMass_pushforwardLaw {n m m' : ℕ} (φ : Word n m → Word n m') (P : WordLaw n m)
    (g : NeWord n m') :
    rMass (pushforwardLaw φ P) g =
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictRight g (φ w)), P.prob w := by
  unfold rMass pushforwardLaw
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun w : Word n m => hasStrictRight g (φ w)))
    (t := Finset.univ.filter (fun y : Word n m' => hasStrictRight g y))
    (g := φ) (f := P.prob)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hy).2, h⟩, fun h => h.2⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩

lemma lMass_pushforwardLaw {n m m' : ℕ} (φ : Word n m → Word n m') (P : WordLaw n m)
    (g : NeWord n m') :
    lMass (pushforwardLaw φ P) g =
      ∑ w ∈ Finset.univ.filter (fun w : Word n m => hasStrictLeft g (φ w)), P.prob w := by
  unfold lMass pushforwardLaw
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun w : Word n m => hasStrictLeft g (φ w)))
    (t := Finset.univ.filter (fun y : Word n m' => hasStrictLeft g y))
    (g := φ) (f := P.prob)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hy).2, h⟩, fun h => h.2⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩

lemma meanLen_nonneg {n m : ℕ} (P : WordLaw n m) : 0 ≤ meanLen P :=
  Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (Nat.cast_nonneg _)

lemma meanLen_le_bound {n m : ℕ} (P : WordLaw n m) : meanLen P ≤ (m : ℝ) := by
  unfold meanLen
  calc
    ∑ w : Word n m, P.prob w * (w.1.length : ℝ)
        ≤ ∑ w : Word n m, P.prob w * (m : ℝ) := by
          refine Finset.sum_le_sum fun w _ => ?_
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w.2) (P.nonneg w)
    _ = (∑ w : Word n m, P.prob w) * (m : ℝ) := by rw [← Finset.sum_mul]
    _ = (m : ℝ) := by rw [P.sum_eq_one, one_mul]

/-! ## Section F1: Run-head decomposition and two ages -/

/-- Collapse maximal contiguous constant runs into their run-head symbols. -/
def runHeads {n : ℕ} : List (Fin n) → List (Fin n)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then runHeads (y :: rest) else x :: runHeads (y :: rest)

lemma runHeads_nil {n : ℕ} : runHeads ([] : List (Fin n)) = [] := rfl

lemma runHeads_singleton {n : ℕ} (x : Fin n) : runHeads [x] = [x] := rfl

lemma runHeads_length_le {n : ℕ} : ∀ w : List (Fin n), (runHeads w).length ≤ w.length
  | [] => by simp [runHeads]
  | [_] => by simp [runHeads]
  | x :: y :: rest => by
      have ih := runHeads_length_le (y :: rest)
      unfold runHeads
      split_ifs <;> simp_all
      omega

lemma runHeads_ne_nil {n : ℕ} : ∀ {w : List (Fin n)}, w ≠ [] → runHeads w ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [runHeads]
  | x :: y :: rest, _ => by
      unfold runHeads
      split_ifs
      · exact runHeads_ne_nil (List.cons_ne_nil y rest)
      · exact List.cons_ne_nil _ _

lemma runHeads_getLast {n : ℕ} : ∀ {w : List (Fin n)} (hw : w ≠ []),
    (runHeads w).getLast (runHeads_ne_nil hw) = w.getLast hw
  | [], hw => absurd rfl hw
  | [x], _ => by simp [runHeads]
  | x :: y :: rest, _ => by
      have ih := runHeads_getLast (w := y :: rest) (List.cons_ne_nil y rest)
      by_cases hxy : x = y
      · simp [runHeads, hxy, ih]
      · simp [runHeads, hxy, ih, runHeads_ne_nil (List.cons_ne_nil y rest)]

lemma runHeads_append_singleton_eq {n : ℕ} : ∀ {w : List (Fin n)} (hw : w ≠ []) (c : Fin n),
    w.getLast hw = c → runHeads (w ++ [c]) = runHeads w
  | [], hw, _, _ => absurd rfl hw
  | [x], _, c, hc => by
      simp only [List.getLast_singleton] at hc
      subst hc
      simp [runHeads]
  | x :: y :: rest, _, c, hc => by
      have hc' : (y :: rest).getLast (List.cons_ne_nil y rest) = c := by simpa using hc
      have ih := runHeads_append_singleton_eq (List.cons_ne_nil y rest) c hc'
      by_cases hxy : x = y
      · simpa [runHeads, hxy] using ih
      · simpa [runHeads, hxy] using ih

lemma runHeads_append_singleton_ne {n : ℕ} : ∀ {w : List (Fin n)} (hw : w ≠ []) (c : Fin n),
    w.getLast hw ≠ c → runHeads (w ++ [c]) = runHeads w ++ [c]
  | [], hw, _, _ => absurd rfl hw
  | [x], _, c, hc => by
      simp only [List.getLast_singleton] at hc
      simp [runHeads, hc]
  | x :: y :: rest, _, c, hc => by
      have hc' : (y :: rest).getLast (List.cons_ne_nil y rest) ≠ c := by simpa using hc
      have ih := runHeads_append_singleton_ne (List.cons_ne_nil y rest) c hc'
      by_cases hxy : x = y
      · simpa [runHeads, hxy] using ih
      · simpa [runHeads, hxy] using ih

lemma runHeads_head_eq {n : ℕ} : ∀ (x : Fin n) (rest : List (Fin n)),
    (runHeads (x :: rest)).head (runHeads_ne_nil (List.cons_ne_nil x rest)) = x
  | x, [] => by simp [runHeads]
  | x, y :: rest => by
      have ih := runHeads_head_eq y rest
      by_cases hxy : x = y
      · subst hxy
        simp [runHeads, ih]
      · simp [runHeads, hxy]

/-- Adjacent elements of `runHeads w` are distinct. -/
lemma runHeads_adj_ne {n : ℕ} : ∀ (w : List (Fin n)) (i : ℕ) (hi : i + 1 < (runHeads w).length),
    (runHeads w)[i]'(Nat.lt_of_succ_lt hi) ≠ (runHeads w)[i + 1]'hi
  | [], _, hi => by simp [runHeads] at hi
  | [_], _, hi => by simp [runHeads] at hi
  | x :: y :: rest, i, hi => by
      by_cases hxy : x = y
      · simp only [runHeads, hxy, ↓reduceIte] at hi ⊢
        exact runHeads_adj_ne (y :: rest) i hi
      · simp only [runHeads, hxy, ↓reduceIte] at hi ⊢
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h0 : (runHeads (y :: rest))[0]'(Nat.lt_of_succ_lt_succ hi) =
                (runHeads (y :: rest)).head (runHeads_ne_nil (List.cons_ne_nil y rest)) := by
              simp [List.head_eq_getElem]
            rw [h0, runHeads_head_eq]
            exact hxy
        | succ k =>
            simp only [List.getElem_cons_succ]
            exact runHeads_adj_ne (y :: rest) k (Nat.lt_of_succ_lt_succ hi)

lemma runHeads_prefix_of_prefix {n : ℕ} {h w : List (Fin n)} (hp : h <+: w) :
    runHeads h <+: runHeads w := by
  rcases hp with ⟨s, rfl⟩
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s c ih =>
      rw [← List.append_assoc]
      by_cases hne : h ++ s = []
      · have hnil : h = [] := (List.append_eq_nil_iff.mp hne).1
        subst hnil
        simp [runHeads]
      · by_cases hlast : (h ++ s).getLast hne = c
        · rw [runHeads_append_singleton_eq hne c hlast]
          exact ih
        · rw [runHeads_append_singleton_ne hne c hlast]
          exact ih.trans (List.prefix_append _ _)

lemma runHeads_append_suffix_mem {n : ℕ} (h s : List (Fin n)) :
    ∀ x ∈ (runHeads (h ++ s)).drop (runHeads h).length, x ∈ s := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s c ih =>
      rw [← List.append_assoc]
      intro x hx
      by_cases hne : h ++ s = []
      · have hs : h = [] ∧ s = [] := List.append_eq_nil_iff.mp hne
        rcases hs with ⟨rfl, rfl⟩
        simp [runHeads] at hx
        subst hx
        simp
      · by_cases hlast : (h ++ s).getLast hne = c
        · rw [runHeads_append_singleton_eq hne c hlast] at hx
          exact List.mem_append_left [c] (ih x hx)
        · rw [runHeads_append_singleton_ne hne c hlast] at hx
          have hle : (runHeads h).length ≤ (runHeads (h ++ s)).length :=
            (runHeads_prefix_of_prefix (List.prefix_append h s)).length_le
          rw [List.drop_append_of_le_length hle] at hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact List.mem_append_left [c] (ih x hx1)
          · simp at hx2
            subst hx2
            simp

/-- Distance from the head of a list to the first element satisfying `p` (1-indexed; `len + 1` if none). -/
def distFromHead {α : Type*} (p : α → Bool) : List α → ℕ
  | [] => 1
  | x :: xs => if p x then 1 else distFromHead p xs + 1

/-- Distance from the right end of `xs` back to the rightmost element satisfying `p`
    (1-indexed; `xs.length + 1` if none). -/
def distToPred {α : Type*} (p : α → Bool) (xs : List α) : ℕ :=
  distFromHead p xs.reverse

lemma distFromHead_pos {α : Type*} (p : α → Bool) : ∀ xs : List α, 1 ≤ distFromHead p xs
  | [] => le_rfl
  | x :: xs => by
      unfold distFromHead
      split_ifs
      · exact le_rfl
      · have := distFromHead_pos p xs; omega

lemma distFromHead_le_length_add_one {α : Type*} (p : α → Bool) :
    ∀ xs : List α, distFromHead p xs ≤ xs.length + 1
  | [] => le_rfl
  | x :: xs => by
      unfold distFromHead
      split_ifs
      · simp
      · have := distFromHead_le_length_add_one p xs; simp; omega

lemma distToPred_pos {α : Type*} (p : α → Bool) (xs : List α) : 1 ≤ distToPred p xs :=
  distFromHead_pos p xs.reverse

lemma distToPred_le_length_add_one {α : Type*} (p : α → Bool) (xs : List α) :
    distToPred p xs ≤ xs.length + 1 := by
  simpa [distToPred] using distFromHead_le_length_add_one p xs.reverse

@[simp]
lemma distToPred_nil {α : Type*} (p : α → Bool) : distToPred p [] = 1 := rfl

@[simp]
lemma distToPred_append_singleton {α : Type*} (p : α → Bool) (xs : List α) (y : α) :
    distToPred p (xs ++ [y]) = if p y then 1 else distToPred p xs + 1 := by
  simp [distToPred, distFromHead]

lemma distFromHead_append_of_all_false {α : Type*} (p : α → Bool) :
    ∀ (r l : List α), (∀ y ∈ r, p y = false) →
      distFromHead p (r ++ l) = distFromHead p l + r.length
  | [], l, _ => by simp
  | y :: r, l, h => by
      have hy : p y = false := h y (by simp)
      have hr : ∀ z ∈ r, p z = false := fun z hz => h z (by simp [hz])
      simp [distFromHead, hy, distFromHead_append_of_all_false p r l hr]
      omega

lemma distToPred_append_of_all_false {α : Type*} (p : α → Bool) (l r : List α)
    (hr : ∀ y ∈ r, p y = false) :
    distToPred p (l ++ r) = distToPred p l + r.length := by
  unfold distToPred
  rw [List.reverse_append]
  have hr' : ∀ y ∈ r.reverse, p y = false := fun y hy => hr y (List.mem_reverse.mp hy)
  simpa using distFromHead_append_of_all_false p r.reverse l.reverse hr'

lemma distFromHead_le_of_split {α : Type*} (p : α → Bool) :
    ∀ (r l : List α) (y : α), p y = true → distFromHead p (r ++ y :: l) ≤ r.length + 1
  | [], l, y, hy => by simp [distFromHead, hy]
  | z :: r, l, y, hy => by
      rw [List.cons_append]
      unfold distFromHead
      split_ifs
      · simp
      · have ih := distFromHead_le_of_split p r l y hy
        simp; omega

lemma distToPred_le_of_getElem {α : Type*} (p : α → Bool) (xs : List α) {i : ℕ}
    (hi : i < xs.length) (hp : p (xs[i]'hi) = true) :
    distToPred p xs ≤ xs.length - i := by
  have hsplit : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
    have h1 := (List.take_append_drop i xs).symm
    have h2 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1
  have hrev : xs.reverse = (xs.drop (i + 1)).reverse ++ xs[i] :: (xs.take i).reverse := by
    conv_lhs => rw [hsplit]
    simp
  unfold distToPred
  rw [hrev]
  have hle := distFromHead_le_of_split p (xs.drop (i + 1)).reverse (xs.take i).reverse xs[i] hp
  simp only [List.length_reverse, List.length_drop] at hle
  omega

/-- Age `A_t`: distance back in run-head sequence `x` from position `t` to the previous
    strictly greater symbol (or to the start of the word if none). -/
def ageA {n : ℕ} (x : List (Fin n)) (t : ℕ) (ht : t < x.length) : ℕ :=
  distToPred (fun y => decide (x[t] < y)) (x.take t)

/-- Age `J_t`: distance back in run-head sequence `x` from position `t` to the previous
    strictly smaller symbol (or to the start of the word if none). -/
def ageJ {n : ℕ} (x : List (Fin n)) (t : ℕ) (ht : t < x.length) : ℕ :=
  distToPred (fun y => decide (y < x[t])) (x.take t)

lemma ageA_pos {n : ℕ} (x : List (Fin n)) (t : ℕ) (ht : t < x.length) :
    1 ≤ ageA x t ht := distToPred_pos _ _

lemma ageJ_pos {n : ℕ} (x : List (Fin n)) (t : ℕ) (ht : t < x.length) :
    1 ≤ ageJ x t ht := distToPred_pos _ _

lemma ageA_le {n : ℕ} (x : List (Fin n)) (t : ℕ) (ht : t < x.length) :
    ageA x t ht ≤ t + 1 := by
  have h := distToPred_le_length_add_one (fun y => decide (x[t] < y)) (x.take t)
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)] at h
  exact h

lemma ageJ_le {n : ℕ} (x : List (Fin n)) (t : ℕ) (ht : t < x.length) :
    ageJ x t ht ≤ t + 1 := by
  have h := distToPred_le_length_add_one (fun y => decide (y < x[t])) (x.take t)
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)] at h
  exact h

/-- At every position `t` of an adjacent-distinct run-head sequence `x`, `A_t = 1 ∨ J_t = 1`. -/
theorem age_one_or_one {n : ℕ} (x : List (Fin n))
    (hadj : ∀ i (hi : i + 1 < x.length), x[i]'(Nat.lt_of_succ_lt hi) ≠ x[i + 1]'hi)
    (t : ℕ) (ht : t < x.length) :
    ageA x t ht = 1 ∨ ageJ x t ht = 1 := by
  cases t with
  | zero =>
      left
      simp [ageA]
  | succ k =>
      have htake : x.take (k + 1) = x.take k ++ [x[k]'(Nat.lt_of_succ_lt ht)] :=
        List.take_succ_eq_append_getElem (Nat.lt_of_succ_lt ht)
      have hne : x[k]'(Nat.lt_of_succ_lt ht) ≠ x[k + 1]'ht := hadj k ht
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right
        unfold ageJ
        rw [htake, distToPred_append_singleton]
        simp [hlt]
      · left
        unfold ageA
        rw [htake, distToPred_append_singleton]
        simp [hgt]

/-- Dyadic age pair `(Nat.log 2 A_t, Nat.log 2 J_t)` at run-head index `t`. -/
def dyadicAgePair {n : ℕ} (x : List (Fin n)) (t : ℕ) (ht : t < x.length) : ℕ × ℕ :=
  (Nat.log 2 (ageA x t ht), Nat.log 2 (ageJ x t ht))

/-- Set of reachable dyadic age pairs for words of length at most `T`. -/
def agePairs (T : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (1 + Nat.log 2 T)).image (fun v => (0, v))) ∪
    ((Finset.range (1 + Nat.log 2 T)).image (fun u => (u, 0)))

lemma mem_agePairs {T u v : ℕ} :
    (u, v) ∈ agePairs T ↔ (u = 0 ∨ v = 0) ∧ u ≤ Nat.log 2 T ∧ v ≤ Nat.log 2 T := by
  simp only [agePairs, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨b, hb, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
    · exact ⟨Or.inl rfl, Nat.zero_le _, by omega⟩
    · exact ⟨Or.inr rfl, by omega, Nat.zero_le _⟩
  · rintro ⟨rfl | rfl, hu, hv⟩
    · left; exact ⟨v, by omega, rfl, rfl⟩
    · right; exact ⟨u, by omega, rfl, rfl⟩

/-- Exact cardinality `2 * (1 + Nat.log 2 T) - 1` of the reachable dyadic age pairs. -/
theorem card_agePairs (T : ℕ) : (agePairs T).card = 2 * (1 + Nat.log 2 T) - 1 := by
  let S₁ := (Finset.range (1 + Nat.log 2 T)).image (fun v => (0, v))
  let S₂ := (Finset.range (1 + Nat.log 2 T)).image (fun u => (u, 0))
  have hS₁ : S₁.card = 1 + Nat.log 2 T := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  have hS₂ : S₂.card = 1 + Nat.log 2 T := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
  have hinter : S₁ ∩ S₂ = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨0, by omega, rfl, rfl⟩, ⟨0, by omega, rfl, rfl⟩⟩
  have h := Finset.card_union_add_card_inter S₁ S₂
  rw [hS₁, hS₂, hinter, Finset.card_singleton] at h
  change (S₁ ∪ S₂).card = _
  omega

theorem dyadicAgePair_mem_agePairs {n T : ℕ} (x : List (Fin n)) (hx : x.length ≤ T)
    (hadj : ∀ i (hi : i + 1 < x.length), x[i]'(Nat.lt_of_succ_lt hi) ≠ x[i + 1]'hi)
    (t : ℕ) (ht : t < x.length) :
    dyadicAgePair x t ht ∈ agePairs T := by
  rw [dyadicAgePair, mem_agePairs]
  refine ⟨?_, ?_, ?_⟩
  · rcases age_one_or_one x hadj t ht with hA | hJ
    · left; simp [hA]
    · right; simp [hJ]
  · exact Nat.log_mono_right ((ageA_le x t ht).trans (by omega))
  · exact Nat.log_mono_right ((ageJ_le x t ht).trans (by omega))

/-- Age `A` of the last run-head of a word `w` (`1` for empty word). -/
def lastAgeA {n : ℕ} (w : List (Fin n)) : ℕ :=
  if hw : w = [] then 1
  else
    let x := runHeads w
    ageA x (x.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hw)) Nat.zero_lt_one)

/-- Age `J` of the last run-head of a word `w` (`1` for empty word). -/
def lastAgeJ {n : ℕ} (w : List (Fin n)) : ℕ :=
  if hw : w = [] then 1
  else
    let x := runHeads w
    ageJ x (x.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hw)) Nat.zero_lt_one)

/-- Dyadic age pair of the last symbol (i.e. its run-head) of a word `w`. -/
def lastAgePair {n : ℕ} (w : List (Fin n)) : ℕ × ℕ :=
  (Nat.log 2 (lastAgeA w), Nat.log 2 (lastAgeJ w))

lemma lastAge_one_or_one {n : ℕ} (w : List (Fin n)) :
    lastAgeA w = 1 ∨ lastAgeJ w = 1 := by
  by_cases hw : w = []
  · left; simp [lastAgeA, hw]
  · simp only [lastAgeA, lastAgeJ, hw, ↓reduceDIte]
    exact age_one_or_one (runHeads w) (runHeads_adj_ne w) _ _

lemma lastAgePair_mem_agePairs {n T : ℕ} (w : List (Fin n)) (hw : w.length ≤ T) :
    lastAgePair w ∈ agePairs T := by
  by_cases hnil : w = []
  · simp [lastAgePair, lastAgeA, lastAgeJ, hnil, mem_agePairs]
  · simp only [lastAgePair, lastAgeA, lastAgeJ, hnil, ↓reduceDIte]
    exact dyadicAgePair_mem_agePairs (runHeads w)
      ((runHeads_length_le w).trans hw) (runHeads_adj_ne w) _ _

/-! ## Section F2: Prefix-causal filtering, `ageFilter`, and the Key Property -/

/-- General prefix-causal filter auxiliary scanning `rest` after prefix `pref`. -/
def prefFilterAux {n : ℕ} (pred : List (Fin n) → Bool) :
    List (Fin n) → List (Fin n) → List (Fin n)
  | _, [] => []
  | pref, c :: rest =>
      let pref' := pref ++ [c]
      if pred pref' then c :: prefFilterAux pred pref' rest
      else prefFilterAux pred pref' rest

/-- General prefix-causal filter keeping positions where `pred` holds on the prefix ending there. -/
def prefFilter {n : ℕ} (pred : List (Fin n) → Bool) (w : List (Fin n)) : List (Fin n) :=
  prefFilterAux pred [] w

lemma prefFilterAux_append {n : ℕ} (pred : List (Fin n) → Bool) :
    ∀ (pref s₁ s₂ : List (Fin n)),
      prefFilterAux pred pref (s₁ ++ s₂) =
        prefFilterAux pred pref s₁ ++ prefFilterAux pred (pref ++ s₁) s₂
  | pref, [], s₂ => by simp [prefFilterAux]
  | pref, c :: s₁, s₂ => by
      simp only [List.cons_append, prefFilterAux]
      split_ifs
      · simpa [List.append_assoc] using congrArg (c :: ·) (prefFilterAux_append pred (pref ++ [c]) s₁ s₂)
      · simpa [List.append_assoc] using prefFilterAux_append pred (pref ++ [c]) s₁ s₂

lemma prefFilter_append {n : ℕ} (pred : List (Fin n) → Bool) (h s : List (Fin n)) :
    prefFilter pred (h ++ s) = prefFilter pred h ++ prefFilterAux pred h s := by
  simpa [prefFilter] using prefFilterAux_append pred [] h s

lemma prefFilter_append_singleton {n : ℕ} (pred : List (Fin n) → Bool) (w : List (Fin n))
    (c : Fin n) :
    prefFilter pred (w ++ [c]) = prefFilter pred w ++ (if pred (w ++ [c]) then [c] else []) := by
  rw [prefFilter_append]
  simp [prefFilterAux]

lemma prefFilter_prefix_mono {n : ℕ} (pred : List (Fin n) → Bool) {h w : List (Fin n)}
    (hp : h <+: w) : prefFilter pred h <+: prefFilter pred w := by
  rcases hp with ⟨s, rfl⟩
  exact ⟨prefFilterAux pred h s, (prefFilter_append pred h s).symm⟩

lemma prefFilterAux_length_le {n : ℕ} (pred : List (Fin n) → Bool) :
    ∀ (pref s : List (Fin n)), (prefFilterAux pred pref s).length ≤ s.length
  | _, [] => by simp [prefFilterAux]
  | pref, c :: rest => by
      simp only [prefFilterAux]
      have ih := prefFilterAux_length_le pred (pref ++ [c]) rest
      split_ifs <;> simp <;> omega

lemma prefFilter_length_le {n : ℕ} (pred : List (Fin n) → Bool) (w : List (Fin n)) :
    (prefFilter pred w).length ≤ w.length :=
  prefFilterAux_length_le pred [] w

lemma prefFilterAux_mem_subset {n : ℕ} (pred : List (Fin n) → Bool) :
    ∀ (pref s : List (Fin n)) (x : Fin n), x ∈ prefFilterAux pred pref s → x ∈ s
  | _, [], _, hx => by simp [prefFilterAux] at hx
  | pref, c :: rest, x, hx => by
      simp only [prefFilterAux] at hx
      split_ifs at hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem c (prefFilterAux_mem_subset pred (pref ++ [c]) rest x hx')
      · exact List.mem_cons_of_mem c (prefFilterAux_mem_subset pred (pref ++ [c]) rest x hx)

lemma prefFilterAux_eq_nil_of_all_false {n : ℕ} (pred : List (Fin n) → Bool) :
    ∀ (pref s : List (Fin n)),
      (∀ t₁ t₂ : List (Fin n), ∀ c : Fin n, s = t₁ ++ c :: t₂ → pred (pref ++ t₁ ++ [c]) = false) →
      prefFilterAux pred pref s = []
  | _, [], _ => rfl
  | pref, c :: rest, h => by
      have hc : pred (pref ++ [c]) = false := by
        simpa using h [] rest c rfl
      simp only [prefFilterAux, hc, Bool.false_eq_true, ↓reduceIte]
      refine prefFilterAux_eq_nil_of_all_false pred (pref ++ [c]) rest fun t₁ t₂ d hd => ?_
      have h' := h (c :: t₁) t₂ d (by simp [hd])
      simpa [List.append_assoc] using h'

lemma prefFilter_ne_nil_of_pred_true {n : ℕ} (pred : List (Fin n) → Bool) {w : List (Fin n)}
    (hw : w ≠ []) (hp : pred w = true) : prefFilter pred w ≠ [] := by
  have hsplit : w = w.dropLast ++ [w.getLast hw] := (List.dropLast_append_getLast hw).symm
  rw [hsplit, prefFilter_append_singleton, ← hsplit, hp]
  simp

lemma prefFilter_getLast_of_pred_true {n : ℕ} (pred : List (Fin n) → Bool) {w : List (Fin n)}
    (hw : w ≠ []) (hp : pred w = true) :
    (prefFilter pred w).getLast (prefFilter_ne_nil_of_pred_true pred hw hp) = w.getLast hw := by
  have hsplit : w = w.dropLast ++ [w.getLast hw] := (List.dropLast_append_getLast hw).symm
  have heq : prefFilter pred w = prefFilter pred w.dropLast ++ [w.getLast hw] := by
    conv_lhs => rw [hsplit]
    rw [prefFilter_append_singleton, ← hsplit, hp]
    simp
  simp [heq]

lemma prefFilter_length_lt_of_strict_prefix {n : ℕ} (pred : List (Fin n) → Bool)
    {h₁ h₂ : List (Fin n)} (hp : h₁ <+: h₂) (hne : h₁ ≠ h₂) (h₂ne : h₂ ≠ [])
    (hpred : pred h₂ = true) :
    (prefFilter pred h₁).length < (prefFilter pred h₂).length := by
  have hlt : h₁.length < h₂.length := by
    rcases hp with ⟨s, rfl⟩
    cases s with
    | nil => simp at hne
    | cons _ _ => simp
  have hdrop : h₁ <+: h₂.dropLast := by
    have h1 : h₁ = h₂.take h₁.length := by
      rcases hp with ⟨s, rfl⟩
      simp
    have h2 : h₂.dropLast = h₂.take (h₂.length - 1) := List.dropLast_eq_take
    rw [h1, h2]
    exact List.take_prefix_take_left (by omega)
  have hle : (prefFilter pred h₁).length ≤ (prefFilter pred h₂.dropLast).length :=
    (prefFilter_prefix_mono pred hdrop).length_le
  have hsplit : h₂ = h₂.dropLast ++ [h₂.getLast h₂ne] := (List.dropLast_append_getLast h₂ne).symm
  have heq : prefFilter pred h₂ = prefFilter pred h₂.dropLast ++ [h₂.getLast h₂ne] := by
    conv_lhs => rw [hsplit]
    rw [prefFilter_append_singleton, ← hsplit, hpred]
    simp
  rw [heq, List.length_append, List.length_singleton]
  omega

/-- Disjoint cylinders: two prefixes of the same word where `pred` fires with equal filtered
    outputs must coincide. -/
lemma prefFilter_eq_of_prefix_of_pred_true {n : ℕ} (pred : List (Fin n) → Bool)
    {h₁ h₂ w : List (Fin n)} (h₁w : h₁ <+: w) (h₂w : h₂ <+: w)
    (h₁ne : h₁ ≠ []) (h₂ne : h₂ ≠ []) (hp₁ : pred h₁ = true) (hp₂ : pred h₂ = true)
    (heq : prefFilter pred h₁ = prefFilter pred h₂) : h₁ = h₂ := by
  by_contra hne
  rcases h₁w with ⟨s₁, hs₁⟩
  rcases h₂w with ⟨s₂, hs₂⟩
  have hcomp : h₁ <+: h₂ ∨ h₂ <+: h₁ := by
    by_cases hlen : h₁.length ≤ h₂.length
    · left
      have h1 : h₁ = w.take h₁.length := by rw [← hs₁]; simp
      have h2 : h₂ = w.take h₂.length := by rw [← hs₂]; simp
      rw [h1, h2]
      exact List.take_prefix_take_left hlen
    · right
      have h1 : h₁ = w.take h₁.length := by rw [← hs₁]; simp
      have h2 : h₂ = w.take h₂.length := by rw [← hs₂]; simp
      rw [h1, h2]
      exact List.take_prefix_take_left (by omega)
  have hlen_eq : (prefFilter pred h₁).length = (prefFilter pred h₂).length :=
    congrArg List.length heq
  rcases hcomp with h12 | h21
  · have := prefFilter_length_lt_of_strict_prefix pred h12 hne h₂ne hp₂
    omega
  · have := prefFilter_length_lt_of_strict_prefix pred h21 (Ne.symm hne) h₁ne hp₁
    omega

/-- Predicate testing whether the last symbol's run-head has dyadic age pair `(u, v)`. -/
def ageFilterPred {n : ℕ} (u v : ℕ) (h : List (Fin n)) : Bool :=
  decide (lastAgePair h = (u, v))

/-- Prefix-causal two-age filter retaining every occurrence whose run-head has dyadic age pair `(u, v)`. -/
def ageFilter {n : ℕ} (u v : ℕ) (w : List (Fin n)) : List (Fin n) :=
  prefFilter (ageFilterPred u v) w

/-- Prefix causality of `ageFilter`. -/
theorem ageFilter_prefix_mono {n : ℕ} (u v : ℕ) {h w : List (Fin n)} (hp : h <+: w) :
    ageFilter u v h <+: ageFilter u v w :=
  prefFilter_prefix_mono (ageFilterPred u v) hp

lemma ageFilter_length_le {n : ℕ} (u v : ℕ) (w : List (Fin n)) :
    (ageFilter u v w).length ≤ w.length :=
  prefFilter_length_le (ageFilterPred u v) w

lemma ageFilter_append_singleton {n : ℕ} (u v : ℕ) (w : List (Fin n)) (c : Fin n) :
    ageFilter u v (w ++ [c]) =
      ageFilter u v w ++ (if lastAgePair (w ++ [c]) = (u, v) then [c] else []) := by
  simpa [ageFilter, ageFilterPred] using
    prefFilter_append_singleton (ageFilterPred u v) w c

/-- Filtered lengths partition the original word length across reachable dyadic age pairs. -/
theorem sum_ageFilter_length {n T : ℕ} (w : List (Fin n)) (hw : w.length ≤ T) :
    ∑ p ∈ agePairs T, (ageFilter p.1 p.2 w).length = w.length := by
  induction w using List.reverseRecOn with
  | nil =>
      simp [ageFilter, prefFilter, prefFilterAux]
  | append_singleton w c ih =>
      have hw' : w.length ≤ T := by simp at hw; omega
      have hmem : lastAgePair (w ++ [c]) ∈ agePairs T := lastAgePair_mem_agePairs (w ++ [c]) hw
      calc
        ∑ p ∈ agePairs T, (ageFilter p.1 p.2 (w ++ [c])).length
            = ∑ p ∈ agePairs T,
                ((ageFilter p.1 p.2 w).length +
                  if lastAgePair (w ++ [c]) = p then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [ageFilter_append_singleton, List.length_append]
              split_ifs <;> simp
        _ = (∑ p ∈ agePairs T, (ageFilter p.1 p.2 w).length) +
              ∑ p ∈ agePairs T, (if lastAgePair (w ++ [c]) = p then 1 else 0) :=
              Finset.sum_add_distrib
        _ = w.length + 1 := by
              rw [ih hw', Finset.sum_ite_eq]
              simp [hmem]
        _ = (w ++ [c]).length := by simp

/-! ### Key Property on run-heads and on `ageFilter` -/

/-- Helper: if `Nat.log 2 a = v` and `1 ≤ a`, then `2 ^ v ≤ a ∧ a < 2 ^ (v + 1)`. -/
lemma pow_le_and_lt_of_log_eq {a v : ℕ} (ha : 1 ≤ a) (hlog : Nat.log 2 a = v) :
    2 ^ v ≤ a ∧ a < 2 ^ (v + 1) := by
  subst hlog
  exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) a⟩

/-- Key run-head exclusion lemma (lower-age / weak-right direction):
    If `i < k < j` in `x`, `x[i] = c = x[j]`, `c < x[k]`, and `∀ t ∈ [i, j), c ≤ x[t]`,
    then `i, k, j` cannot all lie in the same dyadic `ageJ` band `v`. -/
lemma runHead_key_no_between_gt {n : ℕ} (x : List (Fin n)) {i k j v : ℕ}
    (hik : i < k) (hkj : k < j) (hj : j < x.length)
    (hxi : x[i]'(by omega) = x[j]'hj)
    (hxk : x[i]'(by omega) < x[k]'(by omega))
    (hge : ∀ t (ht : t < x.length), i ≤ t → t < j → x[i]'(by omega) ≤ x[t]'ht)
    (hvi : Nat.log 2 (ageJ x i (by omega)) = v)
    (hvj : Nat.log 2 (ageJ x j hj) = v) :
    Nat.log 2 (ageJ x k (by omega)) ≠ v := by
  let c := x[i]'(by omega)
  have htake : x.take j = x.take i ++ (x.take j).drop i := by
    have h := (List.take_append_drop i (x.take j)).symm
    rwa [List.take_take, Nat.min_eq_left (by omega)] at h
  have hall_false : ∀ y ∈ (x.take j).drop i, decide (y < c) = false := by
    intro y hy
    rcases List.mem_iff_getElem.mp hy with ⟨m, hm, rfl⟩
    simp only [List.getElem_drop, List.getElem_take]
    have hlt_j : i + m < j := by
      simp only [List.length_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at hm
      omega
    have hle : c ≤ x[i + m]'(by omega) := hge (i + m) (by omega) (by omega) hlt_j
    simp [not_lt.mpr hle]
  have hage_diff : ageJ x j hj = ageJ x i (by omega) + (j - i) := by
    unfold ageJ
    rw [← hxi, htake, distToPred_append_of_all_false _ _ _ hall_false]
    simp [c, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hbi := pow_le_and_lt_of_log_eq (ageJ_pos x i (by omega)) hvi
  have hbj := pow_le_and_lt_of_log_eq (ageJ_pos x j hj) hvj
  have hji_lt : j - i < 2 ^ v := by
    have hpow : 2 ^ (v + 1) = 2 ^ v + 2 ^ v := by rw [pow_succ]; omega
    omega
  have hage_k_le : ageJ x k (by omega) ≤ k - i := by
    unfold ageJ
    have hi_take : i < (x.take k).length := by simp; omega
    have hp : decide ((x.take k)[i]'hi_take < x[k]'(by omega)) = true := by
      simp [List.getElem_take, hxk]
    have hle := distToPred_le_of_getElem (fun y => decide (y < x[k]'(by omega))) (x.take k) hi_take hp
    simp only [List.length_take] at hle
    omega
  have hage_k_lt : ageJ x k (by omega) < 2 ^ v := by omega
  intro hvk
  have hbk := pow_le_and_lt_of_log_eq (ageJ_pos x k (by omega)) hvk
  omega

/-- Key run-head exclusion lemma (upper-age / weak-left direction):
    If `i < k < j` in `x`, `x[i] = c = x[j]`, `x[k] < c`, and `∀ t ∈ [i, j), x[t] ≤ c`,
    then `i, k, j` cannot all lie in the same dyadic `ageA` band `u`. -/
lemma runHead_key_no_between_lt {n : ℕ} (x : List (Fin n)) {i k j u : ℕ}
    (hik : i < k) (hkj : k < j) (hj : j < x.length)
    (hxi : x[i]'(by omega) = x[j]'hj)
    (hxk : x[k]'(by omega) < x[i]'(by omega))
    (hle : ∀ t (ht : t < x.length), i ≤ t → t < j → x[t]'ht ≤ x[i]'(by omega))
    (hui : Nat.log 2 (ageA x i (by omega)) = u)
    (huj : Nat.log 2 (ageA x j hj) = u) :
    Nat.log 2 (ageA x k (by omega)) ≠ u := by
  let c := x[i]'(by omega)
  have htake : x.take j = x.take i ++ (x.take j).drop i := by
    have h := (List.take_append_drop i (x.take j)).symm
    rwa [List.take_take, Nat.min_eq_left (by omega)] at h
  have hall_false : ∀ y ∈ (x.take j).drop i, decide (c < y) = false := by
    intro y hy
    rcases List.mem_iff_getElem.mp hy with ⟨m, hm, rfl⟩
    simp only [List.getElem_drop, List.getElem_take]
    have hlt_j : i + m < j := by
      simp only [List.length_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at hm
      omega
    have hle' : x[i + m]'(by omega) ≤ c := hle (i + m) (by omega) (by omega) hlt_j
    simp [not_lt.mpr hle']
  have hage_diff : ageA x j hj = ageA x i (by omega) + (j - i) := by
    unfold ageA
    rw [← hxi, htake, distToPred_append_of_all_false _ _ _ hall_false]
    simp [c, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hbi := pow_le_and_lt_of_log_eq (ageA_pos x i (by omega)) hui
  have hbj := pow_le_and_lt_of_log_eq (ageA_pos x j hj) huj
  have hji_lt : j - i < 2 ^ u := by
    have hpow : 2 ^ (u + 1) = 2 ^ u + 2 ^ u := by rw [pow_succ]; omega
    omega
  have hage_k_le : ageA x k (by omega) ≤ k - i := by
    unfold ageA
    have hi_take : i < (x.take k).length := by simp; omega
    have hp : decide (x[k]'(by omega) < (x.take k)[i]'hi_take) = true := by
      simp [List.getElem_take, hxk]
    have hle' := distToPred_le_of_getElem (fun y => decide (x[k]'(by omega) < y)) (x.take k) hi_take hp
    simp only [List.length_take] at hle'
    omega
  have hage_k_lt : ageA x k (by omega) < 2 ^ u := by omega
  intro huk
  have hbk := pow_le_and_lt_of_log_eq (ageA_pos x k (by omega)) huk
  omega

/-- Prefix invariance of `ageA` and `ageJ` on run-head prefixes. -/
lemma ageA_eq_of_prefix {n : ℕ} {x₁ x₂ : List (Fin n)} (hp : x₁ <+: x₂)
    (t : ℕ) (ht : t < x₁.length) :
    ageA x₁ t ht = ageA x₂ t (lt_of_lt_of_le ht hp.length_le) := by
  rcases hp with ⟨r, rfl⟩
  unfold ageA
  rw [List.getElem_append_left ht, List.take_append_of_le_length (Nat.le_of_lt ht)]

lemma ageJ_eq_of_prefix {n : ℕ} {x₁ x₂ : List (Fin n)} (hp : x₁ <+: x₂)
    (t : ℕ) (ht : t < x₁.length) :
    ageJ x₁ t ht = ageJ x₂ t (lt_of_lt_of_le ht hp.length_le) := by
  rcases hp with ⟨r, rfl⟩
  unfold ageJ
  rw [List.getElem_append_left ht, List.take_append_of_le_length (Nat.le_of_lt ht)]

lemma runHeads_last_index_lt {n : ℕ} {h w : List (Fin n)} (hh : h ≠ []) (hp : h <+: w)
    (hne : w.getLast (by rintro rfl; exact hh (List.prefix_nil.mp hp)) ≠ h.getLast hh) :
    (runHeads h).length - 1 < (runHeads w).length - 1 := by
  have hrp : runHeads h <+: runHeads w := runHeads_prefix_of_prefix hp
  have hlen_le : (runHeads h).length ≤ (runHeads w).length := hrp.length_le
  have hlen_ne : (runHeads h).length ≠ (runHeads w).length := by
    intro heq
    rcases hrp with ⟨r, hr⟩
    have hrnil : r = [] := by
      have : r.length = 0 := by rw [← hr, List.length_append] at heq; omega
      exact List.eq_nil_of_length_eq_zero this
    subst hrnil
    simp only [List.append_nil] at hr
    have hw : w ≠ [] := by rintro rfl; exact hh (List.prefix_nil.mp hp)
    have h1 := runHeads_getLast hh
    have h2 := runHeads_getLast hw
    have : w.getLast hw = h.getLast hh := by
      rw [← h2, ← h1]
      congr 1
      exact hr.symm
    exact hne this
  have hpos : 0 < (runHeads h).length := List.length_pos_of_ne_nil (runHeads_ne_nil hh)
  omega

/-- After a retained strictly greater symbol `y > c` appears in a weak-right suffix of `h₀`,
    no subsequent occurrence of `c` can be retained in `ageFilter u v`. -/
lemma ageFilterAux_gt_after_strict_gt {n : ℕ} (u v : ℕ)
    (h₀ s₁ s₂ : List (Fin n)) (y : Fin n) (hh₀ : h₀ ≠ [])
    (hp₀ : lastAgePair h₀ = (u, v))
    (hpy : lastAgePair (h₀ ++ s₁ ++ [y]) = (u, v))
    (hy : h₀.getLast hh₀ < y)
    (hs₁ : ∀ x ∈ s₁, h₀.getLast hh₀ ≤ x)
    (hs₂ : ∀ x ∈ s₂, h₀.getLast hh₀ ≤ x) :
    ∀ z ∈ prefFilterAux (ageFilterPred u v) (h₀ ++ s₁ ++ [y]) s₂, h₀.getLast hh₀ < z := by
  let c := h₀.getLast hh₀
  have hy_ne : y ≠ c := ne_of_gt hy
  have step : ∀ (mid rest : List (Fin n)),
      (∀ x ∈ mid, c ≤ x) → (∀ x ∈ rest, c ≤ x) →
      ∀ z ∈ prefFilterAux (ageFilterPred u v) (h₀ ++ s₁ ++ [y] ++ mid) rest, c < z := by
    intro mid rest
    induction rest generalizing mid with
    | nil =>
        intro _ _ z hz
        simp [prefFilterAux] at hz
    | cons d rest ih =>
        intro hmid hrest z hz
        have hd_ge : c ≤ d := hrest d List.mem_cons_self
        have hrest' : ∀ x ∈ rest, c ≤ x := fun x hx => hrest x (List.mem_cons_of_mem d hx)
        simp only [prefFilterAux] at hz
        by_cases hpred : ageFilterPred u v (h₀ ++ s₁ ++ [y] ++ mid ++ [d]) = true
        · simp only [hpred, ↓reduceIte] at hz
          rcases List.mem_cons.mp hz with hzd | hz'
          · rw [hzd]
            -- Show `d ≠ c`, hence `c < d`
            by_contra hnotlt
            have hdc : d = c := le_antisymm (not_lt.mp hnotlt) hd_ge
            subst hdc
            -- Apply `runHead_key_no_between_gt` to `x = runHeads (h₀ ++ s₁ ++ [y] ++ mid ++ [c])`
            let w₁ := h₀ ++ s₁ ++ [y]
            let w₂ := w₁ ++ mid ++ [c]
            let x := runHeads w₂
            have hw₁_ne : w₁ ≠ [] := by simp [w₁]
            have hw₂_ne : w₂ ≠ [] := by simp [w₂]
            have hp01 : h₀ <+: w₁ := by
              rw [show w₁ = h₀ ++ (s₁ ++ [y]) by simp [w₁, List.append_assoc]]
              exact List.prefix_append _ _
            have hp12 : w₁ <+: w₂ := by
              rw [show w₂ = w₁ ++ (mid ++ [c]) by simp [w₂, List.append_assoc]]
              exact List.prefix_append _ _
            have hp02 : h₀ <+: w₂ := hp01.trans hp12
            let i := (runHeads h₀).length - 1
            let k := (runHeads w₁).length - 1
            let j := x.length - 1
            have hx_pos : 0 < x.length := List.length_pos_of_ne_nil (runHeads_ne_nil hw₂_ne)
            have hj_lt : j < x.length := Nat.sub_lt hx_pos Nat.zero_lt_one
            have hik : i < k := by
              apply runHeads_last_index_lt hh₀ hp01
              have : w₁.getLast hw₁_ne = y := by simp [w₁]
              rw [this]; exact hy_ne
            have hkj : k < j := by
              apply runHeads_last_index_lt hw₁_ne hp12
              have h1 : w₁.getLast hw₁_ne = y := by simp [w₁]
              have h2 : w₂.getLast hw₂_ne = c := by simp [w₂]
              rw [h1, h2]; exact hy_ne.symm
            have hxi_val : x[i]'(by omega) = c := by
              have hrp := runHeads_prefix_of_prefix hp02
              rcases hrp with ⟨r, hr⟩
              have hi_lt : i < (runHeads h₀).length :=
                Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hh₀)) Nat.zero_lt_one
              have : x[i]'(by omega) = (runHeads h₀)[i]'hi_lt := by
                simp only [x, ← hr, List.getElem_append_left hi_lt]
              rw [this, ← List.getLast_eq_getElem (runHeads_ne_nil hh₀), runHeads_getLast hh₀]
            have hxk_val : x[k]'(by omega) = y := by
              have hrp := runHeads_prefix_of_prefix hp12
              rcases hrp with ⟨r, hr⟩
              have hk_lt : k < (runHeads w₁).length :=
                Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hw₁_ne)) Nat.zero_lt_one
              have : x[k]'(by omega) = (runHeads w₁)[k]'hk_lt := by
                simp only [x, ← hr, List.getElem_append_left hk_lt]
              rw [this, ← List.getLast_eq_getElem (runHeads_ne_nil hw₁_ne), runHeads_getLast hw₁_ne]
              simp [w₁]
            have hxj_val : x[j]'hj_lt = c := by
              rw [← List.getLast_eq_getElem (runHeads_ne_nil hw₂_ne), runHeads_getLast hw₂_ne]
              simp [w₂]
            have hge : ∀ t (ht : t < x.length), i ≤ t → t < j → x[i]'(by omega) ≤ x[t]'ht := by
              intro t ht hit _
              rw [hxi_val]
              by_cases hti : t = i
              · subst hti; rw [hxi_val]
              · have hgt : (runHeads h₀).length ≤ t := by
                  have := List.length_pos_of_ne_nil (runHeads_ne_nil hh₀)
                  omega
                have hmem : x[t]'ht ∈ x.drop (runHeads h₀).length := by
                  rw [List.mem_iff_getElem]
                  refine ⟨t - (runHeads h₀).length, by simp; omega, ?_⟩
                  simp [Nat.add_sub_of_le hgt]
                have hw2_eq : w₂ = h₀ ++ (s₁ ++ [y] ++ mid ++ [c]) := by
                  simp [w₂, w₁, List.append_assoc]
                have hmem_s : x[t]'ht ∈ s₁ ++ [y] ++ mid ++ [c] := by
                  change x[t]'ht ∈ (runHeads w₂).drop (runHeads h₀).length at hmem
                  rw [hw2_eq] at hmem
                  exact runHeads_append_suffix_mem h₀ _ _ hmem
                simp only [List.mem_append, List.mem_singleton] at hmem_s
                rcases hmem_s with ((h1 | heq) | h2) | heq
                · exact hs₁ _ h1
                · rw [heq]; exact le_of_lt hy
                · exact hmid _ h2
                · rw [heq]
            have hvi : Nat.log 2 (ageJ x i (by omega)) = v := by
              have hrp := runHeads_prefix_of_prefix hp02
              have hi_lt : i < (runHeads h₀).length :=
                Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hh₀)) Nat.zero_lt_one
              rw [← ageJ_eq_of_prefix hrp i hi_lt]
              have h := congrArg Prod.snd hp₀
              simpa [lastAgePair, lastAgeJ, hh₀, i] using h
            have hvk : Nat.log 2 (ageJ x k (by omega)) = v := by
              have hrp := runHeads_prefix_of_prefix hp12
              have hk_lt : k < (runHeads w₁).length :=
                Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hw₁_ne)) Nat.zero_lt_one
              rw [← ageJ_eq_of_prefix hrp k hk_lt]
              have h := congrArg Prod.snd hpy
              simpa [lastAgePair, lastAgeJ, hw₁_ne, w₁, k] using h
            have hvj : Nat.log 2 (ageJ x j hj_lt) = v := by
              have hpair : lastAgePair w₂ = (u, v) := by
                simpa [ageFilterPred, w₂, w₁, List.append_assoc] using hpred
              have h := congrArg Prod.snd hpair
              simpa [lastAgePair, lastAgeJ, hw₂_ne, j, x] using h
            exact runHead_key_no_between_gt x hik hkj hj_lt
              (by rw [hxi_val, hxj_val]) (by rw [hxi_val, hxk_val]; exact hy)
              hge hvi hvj hvk
          · have hmid' : ∀ x ∈ mid ++ [d], c ≤ x := by
              intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact hmid x h1
              · simp at h2; subst h2; exact hd_ge
            exact ih (mid ++ [d]) hmid' hrest' z (by simpa [List.append_assoc] using hz')
        · simp only [hpred] at hz
          have hmid' : ∀ x ∈ mid ++ [d], c ≤ x := by
            intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hmid x h1
            · simp at h2; subst h2; exact hd_ge
          exact ih (mid ++ [d]) hmid' hrest' z (by simpa [List.append_assoc] using hz)
  simpa using step [] s₂ (by simp) hs₂

/-- Symmetric lemma for weak-left suffixes: after a retained strictly smaller symbol `y < c`,
    no subsequent occurrence of `c` can be retained in `ageFilter u v`. -/
lemma ageFilterAux_lt_after_strict_lt {n : ℕ} (u v : ℕ)
    (h₀ s₁ s₂ : List (Fin n)) (y : Fin n) (hh₀ : h₀ ≠ [])
    (hp₀ : lastAgePair h₀ = (u, v))
    (hpy : lastAgePair (h₀ ++ s₁ ++ [y]) = (u, v))
    (hy : y < h₀.getLast hh₀)
    (hs₁ : ∀ x ∈ s₁, x ≤ h₀.getLast hh₀)
    (hs₂ : ∀ x ∈ s₂, x ≤ h₀.getLast hh₀) :
    ∀ z ∈ prefFilterAux (ageFilterPred u v) (h₀ ++ s₁ ++ [y]) s₂, z < h₀.getLast hh₀ := by
  let c := h₀.getLast hh₀
  have hy_ne : y ≠ c := ne_of_lt hy
  have step : ∀ (mid rest : List (Fin n)),
      (∀ x ∈ mid, x ≤ c) → (∀ x ∈ rest, x ≤ c) →
      ∀ z ∈ prefFilterAux (ageFilterPred u v) (h₀ ++ s₁ ++ [y] ++ mid) rest, z < c := by
    intro mid rest
    induction rest generalizing mid with
    | nil =>
        intro _ _ z hz
        simp [prefFilterAux] at hz
    | cons d rest ih =>
        intro hmid hrest z hz
        have hd_le : d ≤ c := hrest d List.mem_cons_self
        have hrest' : ∀ x ∈ rest, x ≤ c := fun x hx => hrest x (List.mem_cons_of_mem d hx)
        simp only [prefFilterAux] at hz
        by_cases hpred : ageFilterPred u v (h₀ ++ s₁ ++ [y] ++ mid ++ [d]) = true
        · simp only [hpred, ↓reduceIte] at hz
          rcases List.mem_cons.mp hz with hzd | hz'
          · rw [hzd]
            by_contra hnotlt
            have hdc : d = c := le_antisymm hd_le (not_lt.mp hnotlt)
            subst hdc
            let w₁ := h₀ ++ s₁ ++ [y]
            let w₂ := w₁ ++ mid ++ [c]
            let x := runHeads w₂
            have hw₁_ne : w₁ ≠ [] := by simp [w₁]
            have hw₂_ne : w₂ ≠ [] := by simp [w₂]
            have hp01 : h₀ <+: w₁ := by
              rw [show w₁ = h₀ ++ (s₁ ++ [y]) by simp [w₁, List.append_assoc]]
              exact List.prefix_append _ _
            have hp12 : w₁ <+: w₂ := by
              rw [show w₂ = w₁ ++ (mid ++ [c]) by simp [w₂, List.append_assoc]]
              exact List.prefix_append _ _
            have hp02 : h₀ <+: w₂ := hp01.trans hp12
            let i := (runHeads h₀).length - 1
            let k := (runHeads w₁).length - 1
            let j := x.length - 1
            have hx_pos : 0 < x.length := List.length_pos_of_ne_nil (runHeads_ne_nil hw₂_ne)
            have hj_lt : j < x.length := Nat.sub_lt hx_pos Nat.zero_lt_one
            have hik : i < k := by
              apply runHeads_last_index_lt hh₀ hp01
              have : w₁.getLast hw₁_ne = y := by simp [w₁]
              rw [this]; exact hy_ne
            have hkj : k < j := by
              apply runHeads_last_index_lt hw₁_ne hp12
              have h1 : w₁.getLast hw₁_ne = y := by simp [w₁]
              have h2 : w₂.getLast hw₂_ne = c := by simp [w₂]
              rw [h1, h2]; exact hy_ne.symm
            have hxi_val : x[i]'(by omega) = c := by
              have hrp := runHeads_prefix_of_prefix hp02
              rcases hrp with ⟨r, hr⟩
              have hi_lt : i < (runHeads h₀).length :=
                Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hh₀)) Nat.zero_lt_one
              have : x[i]'(by omega) = (runHeads h₀)[i]'hi_lt := by
                simp only [x, ← hr, List.getElem_append_left hi_lt]
              rw [this, ← List.getLast_eq_getElem (runHeads_ne_nil hh₀), runHeads_getLast hh₀]
            have hxk_val : x[k]'(by omega) = y := by
              have hrp := runHeads_prefix_of_prefix hp12
              rcases hrp with ⟨r, hr⟩
              have hk_lt : k < (runHeads w₁).length :=
                Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hw₁_ne)) Nat.zero_lt_one
              have : x[k]'(by omega) = (runHeads w₁)[k]'hk_lt := by
                simp only [x, ← hr, List.getElem_append_left hk_lt]
              rw [this, ← List.getLast_eq_getElem (runHeads_ne_nil hw₁_ne), runHeads_getLast hw₁_ne]
              simp [w₁]
            have hxj_val : x[j]'hj_lt = c := by
              rw [← List.getLast_eq_getElem (runHeads_ne_nil hw₂_ne), runHeads_getLast hw₂_ne]
              simp [w₂]
            have hle : ∀ t (ht : t < x.length), i ≤ t → t < j → x[t]'ht ≤ x[i]'(by omega) := by
              intro t ht hit _
              rw [hxi_val]
              by_cases hti : t = i
              · subst hti; rw [hxi_val]
              · have hgt : (runHeads h₀).length ≤ t := by
                  have := List.length_pos_of_ne_nil (runHeads_ne_nil hh₀)
                  omega
                have hmem : x[t]'ht ∈ x.drop (runHeads h₀).length := by
                  rw [List.mem_iff_getElem]
                  refine ⟨t - (runHeads h₀).length, by simp; omega, ?_⟩
                  simp [Nat.add_sub_of_le hgt]
                have hw2_eq : w₂ = h₀ ++ (s₁ ++ [y] ++ mid ++ [c]) := by
                  simp [w₂, w₁, List.append_assoc]
                have hmem_s : x[t]'ht ∈ s₁ ++ [y] ++ mid ++ [c] := by
                  change x[t]'ht ∈ (runHeads w₂).drop (runHeads h₀).length at hmem
                  rw [hw2_eq] at hmem
                  exact runHeads_append_suffix_mem h₀ _ _ hmem
                simp only [List.mem_append, List.mem_singleton] at hmem_s
                rcases hmem_s with ((h1 | heq) | h2) | heq
                · exact hs₁ _ h1
                · rw [heq]; exact le_of_lt hy
                · exact hmid _ h2
                · rw [heq]
            have hui : Nat.log 2 (ageA x i (by omega)) = u := by
              have hrp := runHeads_prefix_of_prefix hp02
              have hi_lt : i < (runHeads h₀).length :=
                Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hh₀)) Nat.zero_lt_one
              rw [← ageA_eq_of_prefix hrp i hi_lt]
              have h := congrArg Prod.fst hp₀
              simpa [lastAgePair, lastAgeA, hh₀, i] using h
            have huk : Nat.log 2 (ageA x k (by omega)) = u := by
              have hrp := runHeads_prefix_of_prefix hp12
              have hk_lt : k < (runHeads w₁).length :=
                Nat.sub_lt (List.length_pos_of_ne_nil (runHeads_ne_nil hw₁_ne)) Nat.zero_lt_one
              rw [← ageA_eq_of_prefix hrp k hk_lt]
              have h := congrArg Prod.fst hpy
              simpa [lastAgePair, lastAgeA, hw₁_ne, w₁, k] using h
            have huj : Nat.log 2 (ageA x j hj_lt) = u := by
              have hpair : lastAgePair w₂ = (u, v) := by
                simpa [ageFilterPred, w₂, w₁, List.append_assoc] using hpred
              have h := congrArg Prod.fst hpair
              simpa [lastAgePair, lastAgeA, hw₂_ne, j, x] using h
            exact runHead_key_no_between_lt x hik hkj hj_lt
              (by rw [hxi_val, hxj_val]) (by rw [hxi_val, hxk_val]; exact hy)
              hle hui huj huk
          · have hmid' : ∀ x ∈ mid ++ [d], x ≤ c := by
              intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact hmid x h1
              · simp at h2; subst h2; exact hd_le
            exact ih (mid ++ [d]) hmid' hrest' z (by simpa [List.append_assoc] using hz')
        · simp only [hpred] at hz
          have hmid' : ∀ x ∈ mid ++ [d], x ≤ c := by
            intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hmid x h1
            · simp at h2; subst h2; exact hd_le
          exact ih (mid ++ [d]) hmid' hrest' z (by simpa [List.append_assoc] using hz)
  simpa using step [] s₂ (by simp) hs₂

/-- **Key Property (weak right)**: If `h` is retained in `ageFilter u v` and has a weak right
    suffix in `w = h ++ s`, then `ageFilter u v w = ageFilter u v h ++ replicate m c ++ tail`
    where every symbol in `tail` is strictly greater than `c = h.getLast`. -/
theorem ageFilter_weakRight_decomp {n : ℕ} (u v : ℕ) (h s : List (Fin n)) (hh : h ≠ [])
    (hp : lastAgePair h = (u, v)) (hwr : ∀ x ∈ s, h.getLast hh ≤ x) :
    ∃ m : ℕ, ∃ tail : List (Fin n),
      ageFilter u v (h ++ s) = ageFilter u v h ++ List.replicate m (h.getLast hh) ++ tail ∧
      ∀ x ∈ tail, h.getLast hh < x := by
  let c := h.getLast hh
  have aux : ∀ (mid rest : List (Fin n)),
      (∀ x ∈ mid, c ≤ x) → (∀ x ∈ rest, c ≤ x) →
      ∃ m : ℕ, ∃ tail : List (Fin n),
        prefFilterAux (ageFilterPred u v) (h ++ mid) rest = List.replicate m c ++ tail ∧
        ∀ x ∈ tail, c < x := by
    intro mid rest
    induction rest generalizing mid with
    | nil =>
        intro _ _
        exact ⟨0, [], by simp [prefFilterAux], by simp⟩
    | cons d rest ih =>
        intro hmid hrest
        have hd_ge : c ≤ d := hrest d List.mem_cons_self
        have hrest' : ∀ x ∈ rest, c ≤ x := fun x hx => hrest x (List.mem_cons_of_mem d hx)
        have hmid' : ∀ x ∈ mid ++ [d], c ≤ x := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hmid x h1
          · simp at h2; subst h2; exact hd_ge
        simp only [prefFilterAux]
        by_cases hpred : ageFilterPred u v (h ++ mid ++ [d]) = true
        · simp only [hpred, ↓reduceIte]
          by_cases hdc : d = c
          · subst hdc
            rcases ih (mid ++ [c]) hmid' hrest' with ⟨m, tail, heq, htail⟩
            refine ⟨m + 1, tail, ?_, htail⟩
            simpa [List.replicate_succ, List.append_assoc] using congrArg (c :: ·) heq
          · have hlt : c < d := lt_of_le_of_ne hd_ge (Ne.symm hdc)
            have hpd : lastAgePair (h ++ mid ++ [d]) = (u, v) := by
              simpa [ageFilterPred] using hpred
            refine ⟨0, d :: prefFilterAux (ageFilterPred u v) (h ++ mid ++ [d]) rest, by simp, ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hlt
            · exact ageFilterAux_gt_after_strict_gt u v h mid rest d hh hp hpd hlt hmid hrest' z hz'
        · simp only [hpred]
          simpa [List.append_assoc] using ih (mid ++ [d]) hmid' hrest'
  rcases aux [] s (by simp) hwr with ⟨m, tail, heq, htail⟩
  simp only [List.append_nil] at heq
  refine ⟨m, tail, ?_, htail⟩
  rw [ageFilter, prefFilter_append, List.append_assoc, heq]
  rfl

/-- **Key Property (weak left)**: Symmetric decomposition when `h` has a weak left suffix. -/
theorem ageFilter_weakLeft_decomp {n : ℕ} (u v : ℕ) (h s : List (Fin n)) (hh : h ≠ [])
    (hp : lastAgePair h = (u, v)) (hwl : ∀ x ∈ s, x ≤ h.getLast hh) :
    ∃ m : ℕ, ∃ tail : List (Fin n),
      ageFilter u v (h ++ s) = ageFilter u v h ++ List.replicate m (h.getLast hh) ++ tail ∧
      ∀ x ∈ tail, x < h.getLast hh := by
  let c := h.getLast hh
  have aux : ∀ (mid rest : List (Fin n)),
      (∀ x ∈ mid, x ≤ c) → (∀ x ∈ rest, x ≤ c) →
      ∃ m : ℕ, ∃ tail : List (Fin n),
        prefFilterAux (ageFilterPred u v) (h ++ mid) rest = List.replicate m c ++ tail ∧
        ∀ x ∈ tail, x < c := by
    intro mid rest
    induction rest generalizing mid with
    | nil =>
        intro _ _
        exact ⟨0, [], by simp [prefFilterAux], by simp⟩
    | cons d rest ih =>
        intro hmid hrest
        have hd_le : d ≤ c := hrest d List.mem_cons_self
        have hrest' : ∀ x ∈ rest, x ≤ c := fun x hx => hrest x (List.mem_cons_of_mem d hx)
        have hmid' : ∀ x ∈ mid ++ [d], x ≤ c := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hmid x h1
          · simp at h2; subst h2; exact hd_le
        simp only [prefFilterAux]
        by_cases hpred : ageFilterPred u v (h ++ mid ++ [d]) = true
        · simp only [hpred, ↓reduceIte]
          by_cases hdc : d = c
          · subst hdc
            rcases ih (mid ++ [c]) hmid' hrest' with ⟨m, tail, heq, htail⟩
            refine ⟨m + 1, tail, ?_, htail⟩
            simpa [List.replicate_succ, List.append_assoc] using congrArg (c :: ·) heq
          · have hlt : d < c := lt_of_le_of_ne hd_le hdc
            have hpd : lastAgePair (h ++ mid ++ [d]) = (u, v) := by
              simpa [ageFilterPred] using hpred
            refine ⟨0, d :: prefFilterAux (ageFilterPred u v) (h ++ mid ++ [d]) rest, by simp, ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hlt
            · exact ageFilterAux_lt_after_strict_lt u v h mid rest d hh hp hpd hlt hmid hrest' z hz'
        · simp only [hpred]
          simpa [List.append_assoc] using ih (mid ++ [d]) hmid' hrest'
  rcases aux [] s (by simp) hwl with ⟨m, tail, heq, htail⟩
  simp only [List.append_nil] at heq
  refine ⟨m, tail, ?_, htail⟩
  rw [ageFilter, prefFilter_append, List.append_assoc, heq]
  rfl

/-- **Key Property (`ageFilter_weak_to_strict`)**: Any prefix-causal emitter `prefFilter emitPred`
    that emits nothing further on copies of `c` continuing `h`'s filtered run converts a weak
    right (resp. left) suffix at a retained prefix `h` into a strict right (resp. left) suffix
    at the emitted prefix `g`. -/
theorem ageFilter_weak_to_strict {n T : ℕ} (u v : ℕ) (emitPred : List (Fin n) → Bool)
    (h : NeWord n T) (w : Word n T) (g : NeWord n T)
    (hp : lastAgePair h.1 = (u, v))
    (hg : prefFilter emitPred (ageFilter u v h.1) = g.1)
    (hglast : lastSym g = lastSym h)
    (hno_rep : ∀ m : ℕ,
      prefFilterAux emitPred (ageFilter u v h.1) (List.replicate m (lastSym h)) = []) :
    (hasWeakRight h w →
      hasStrictRight g ⟨prefFilter emitPred (ageFilter u v w.1),
        (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans w.2)⟩) ∧
    (hasWeakLeft h w →
      hasStrictLeft g ⟨prefFilter emitPred (ageFilter u v w.1),
        (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans w.2)⟩) := by
  have hh_ne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
  have hls : h.1.getLast hh_ne = lastSym h := rfl
  constructor
  · rintro ⟨s, hw, hwr⟩
    rcases ageFilter_weakRight_decomp u v h.1 s hh_ne hp hwr with ⟨m, tail, hdecomp, htail⟩
    rw [hls] at hdecomp htail
    refine ⟨prefFilterAux emitPred (ageFilter u v h.1 ++ List.replicate m (lastSym h)) tail, ?_, ?_⟩
    · dsimp only
      rw [hw, hdecomp, prefFilter_append, prefFilter_append, hg, hno_rep m, List.append_nil]
    · intro x hx
      rw [hglast]
      exact htail x (prefFilterAux_mem_subset _ _ _ x hx)
  · rintro ⟨s, hw, hwl⟩
    rcases ageFilter_weakLeft_decomp u v h.1 s hh_ne hp hwl with ⟨m, tail, hdecomp, htail⟩
    rw [hls] at hdecomp htail
    refine ⟨prefFilterAux emitPred (ageFilter u v h.1 ++ List.replicate m (lastSym h)) tail, ?_, ?_⟩
    · dsimp only
      rw [hw, hdecomp, prefFilter_append, prefFilter_append, hg, hno_rep m, List.append_nil]
    · intro x hx
      rw [hglast]
      exact htail x (prefFilterAux_mem_subset _ _ _ x hx)

/-! ## Section F3: Tail-run rank, `emitMod`, `emitRankK`, and Lemma 7 -/

/-- Auxiliary: count leading copies of `c` in a list. -/
def tailRunLenAux {n : ℕ} (c : Fin n) : List (Fin n) → ℕ
  | [] => 0
  | x :: xs => if x = c then tailRunLenAux c xs + 1 else 0

/-- Length of the maximal constant suffix at the end of a list (`0` if empty). -/
def tailRunLen {n : ℕ} (w : List (Fin n)) : ℕ :=
  match w.reverse with
  | [] => 0
  | c :: rest => tailRunLenAux c rest + 1

@[simp]
lemma tailRunLen_nil {n : ℕ} : tailRunLen ([] : List (Fin n)) = 0 := rfl

@[simp]
lemma tailRunLen_singleton {n : ℕ} (c : Fin n) : tailRunLen [c] = 1 := rfl

lemma tailRunLenAux_le_length {n : ℕ} (c : Fin n) : ∀ xs : List (Fin n), tailRunLenAux c xs ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
      unfold tailRunLenAux
      split_ifs
      · have := tailRunLenAux_le_length c xs; simp; omega
      · simp

lemma tailRunLen_pos {n : ℕ} {w : List (Fin n)} (hw : w ≠ []) : 1 ≤ tailRunLen w := by
  cases hr : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hw
  | cons c rest =>
      simp only [tailRunLen, hr]
      omega

lemma tailRunLen_le_length {n : ℕ} (w : List (Fin n)) : tailRunLen w ≤ w.length := by
  cases hr : w.reverse with
  | nil => simp [tailRunLen, hr]
  | cons c rest =>
      have hlen : w.length = rest.length + 1 := by
        have := congrArg List.length hr
        simp at this
        omega
      have := tailRunLenAux_le_length c rest
      simp only [tailRunLen, hr]
      omega

lemma tailRunLen_append_singleton_eq {n : ℕ} {w : List (Fin n)} (hw : w ≠ []) (c : Fin n)
    (hc : w.getLast hw = c) :
    tailRunLen (w ++ [c]) = tailRunLen w + 1 := by
  unfold tailRunLen
  cases hr : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hw
  | cons d rest =>
      have hrev_ne : w.reverse ≠ [] := by simp [hw]
      have hd : d = c := by
        have h1 : w.getLast hw = w.reverse.head hrev_ne := (List.head_reverse hrev_ne).symm
        rw [← hc, h1]
        simp [hr]
      subst hd
      simp [List.reverse_append, hr, tailRunLenAux]

lemma tailRunLen_append_singleton_ne {n : ℕ} {w : List (Fin n)} (hw : w ≠ []) (c : Fin n)
    (hc : w.getLast hw ≠ c) :
    tailRunLen (w ++ [c]) = 1 := by
  unfold tailRunLen
  cases hr : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hw
  | cons d rest =>
      have hrev_ne : w.reverse ≠ [] := by simp [hw]
      have hd : d ≠ c := by
        have h1 : w.getLast hw = w.reverse.head hrev_ne := (List.head_reverse hrev_ne).symm
        have hd_eq : d = w.getLast hw := by rw [h1]; simp [hr]
        rw [hd_eq]; exact hc
      simp [List.reverse_append, hr, tailRunLenAux, hd]

lemma tailRunLen_append_replicate {n : ℕ} {w : List (Fin n)} (hw : w ≠ []) (d : ℕ) :
    tailRunLen (w ++ List.replicate d (w.getLast hw)) = tailRunLen w + d := by
  induction d with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc]
      have hne : w ++ List.replicate k (w.getLast hw) ≠ [] := by simp [hw]
      have hlast : (w ++ List.replicate k (w.getLast hw)).getLast hne = w.getLast hw := by
        cases k with
        | zero => simp
        | succ m =>
            have hrep_ne : List.replicate (m + 1) (w.getLast hw) ≠ [] := by simp
            rw [List.getLast_append_of_ne_nil _ hrep_ne]
            simp
      rw [tailRunLen_append_singleton_eq hne (w.getLast hw) hlast, ih]
      omega

lemma tailRunLenAux_decomp {n : ℕ} (c : Fin n) :
    ∀ xs : List (Fin n),
      ∃ rest : List (Fin n),
        xs = List.replicate (tailRunLenAux c xs) c ++ rest ∧
        ∀ hrest : rest ≠ [], rest.head hrest ≠ c
  | [] => ⟨[], by simp [tailRunLenAux], fun h => absurd rfl h⟩
  | x :: xs => by
      by_cases hxc : x = c
      · subst hxc
        rcases tailRunLenAux_decomp x xs with ⟨rest, heq, hhead⟩
        refine ⟨rest, ?_, hhead⟩
        simp only [tailRunLenAux, ↓reduceIte, List.replicate_succ, List.cons_append]
        exact congrArg (x :: ·) heq
      · refine ⟨x :: xs, by simp [tailRunLenAux, hxc], fun _ => by simpa using hxc⟩

/-- Decompose a nonempty word `w` into `pre ++ replicate (tailRunLen w) (w.getLast)` where `pre`
    is empty or ends with a symbol different from `w.getLast`. -/
lemma tailRunLen_decomp {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) :
    ∃ pre : List (Fin n),
      w = pre ++ List.replicate (tailRunLen w) (w.getLast hw) ∧
      ∀ hpre : pre ≠ [], pre.getLast hpre ≠ w.getLast hw := by
  have hrev_ne : w.reverse ≠ [] := by simp [hw]
  cases hr : w.reverse with
  | nil => exact absurd hr hrev_ne
  | cons d rest =>
      have hd : d = w.getLast hw := by
        have h1 : w.getLast hw = w.reverse.head hrev_ne := (List.head_reverse hrev_ne).symm
        rw [h1]; simp [hr]
      subst hd
      have htrl : tailRunLen w = tailRunLenAux (w.getLast hw) rest + 1 := by
        simp [tailRunLen, hr]
      rcases tailRunLenAux_decomp (w.getLast hw) rest with ⟨tail, htail_eq, htail_head⟩
      refine ⟨tail.reverse, ?_, ?_⟩
      · have hrev : w.reverse = List.replicate (tailRunLen w) (w.getLast hw) ++ tail := by
          rw [hr, htrl, List.replicate_succ, List.cons_append]
          exact congrArg (w.getLast hw :: ·) htail_eq
        have h := congrArg List.reverse hrev
        simpa [List.reverse_append, List.reverse_replicate] using h
      · intro hpre
        have htail_ne : tail ≠ [] := by
          intro hnil; apply hpre; simp [hnil]
        have hlast : tail.reverse.getLast hpre = tail.head htail_ne := by
          simp
        rw [hlast]
        exact htail_head htail_ne

lemma tailRunLenAux_replicate_append {n : ℕ} (c : Fin n) (rest : List (Fin n))
    (hrest : ∀ hr : rest ≠ [], rest.head hr ≠ c) :
    ∀ k : ℕ, tailRunLenAux c (List.replicate k c ++ rest) = k
  | 0 => by
      cases rest with
      | nil => simp [tailRunLenAux]
      | cons x xs =>
          have hx : x ≠ c := hrest (List.cons_ne_nil x xs)
          simp [tailRunLenAux, hx]
  | k + 1 => by
      simp [List.replicate_succ, tailRunLenAux, tailRunLenAux_replicate_append c rest hrest k]

lemma tailRunLen_pre_append_replicate {n : ℕ} (pre : List (Fin n)) (c : Fin n) {k : ℕ}
    (hk : 1 ≤ k) (hpre : ∀ hp : pre ≠ [], pre.getLast hp ≠ c) :
    tailRunLen (pre ++ List.replicate k c) = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold tailRunLen
  rw [List.reverse_append, List.reverse_replicate, List.replicate_succ, List.cons_append]
  have hrev : ∀ hr : pre.reverse ≠ [], pre.reverse.head hr ≠ c := by
    intro hr
    have hp : pre ≠ [] := by intro h; apply hr; simp [h]
    rw [List.head_reverse hr]
    exact hpre hp
  dsimp only
  rw [tailRunLenAux_replicate_append c pre.reverse hrev m]

/-- Predicate for rank-`< M` serial-mod-`M` emission at offset `j`. -/
def emitModPred {n : ℕ} (M j : ℕ) (fh : List (Fin n)) : Bool :=
  decide (tailRunLen fh < M ∧ (fh.length - 1) % M = j)

/-- Emit positions of a filtered word with rank `< M` and 0-indexed serial position `≡ j (mod M)`. -/
def emitMod {n : ℕ} (M j : ℕ) (fw : List (Fin n)) : List (Fin n) :=
  prefFilter (emitModPred M j) fw

/-- Predicate for rank-`K` emission. -/
def emitRankKPred {n : ℕ} (K : ℕ) (fh : List (Fin n)) : Bool :=
  decide (tailRunLen fh = K)

/-- Emit the exact `K`-th occurrence of every filtered run reaching length `K`. -/
def emitRankK {n : ℕ} (K : ℕ) (fw : List (Fin n)) : List (Fin n) :=
  prefFilter (emitRankKPred K) fw

/-- Sum of `emitMod` output lengths over all `M` offsets is at most the filtered word length. -/
theorem sum_emitMod_length_le {n : ℕ} {M : ℕ} (hM : 1 ≤ M) (fw : List (Fin n)) :
    ∑ j ∈ Finset.range M, (emitMod M j fw).length ≤ fw.length := by
  induction fw using List.reverseRecOn with
  | nil => simp [emitMod, prefFilter, prefFilterAux]
  | append_singleton fw c ih =>
      have hstep :
          ∑ j ∈ Finset.range M, (emitMod M j (fw ++ [c])).length ≤
            (∑ j ∈ Finset.range M, (emitMod M j fw).length) + 1 := by
        calc
          ∑ j ∈ Finset.range M, (emitMod M j (fw ++ [c])).length
              = ∑ j ∈ Finset.range M,
                  ((emitMod M j fw).length + if emitModPred M j (fw ++ [c]) = true then 1 else 0) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                unfold emitMod
                rw [prefFilter_append_singleton, List.length_append]
                split_ifs <;> simp
          _ = (∑ j ∈ Finset.range M, (emitMod M j fw).length) +
                ∑ j ∈ Finset.range M, (if emitModPred M j (fw ++ [c]) = true then 1 else 0) :=
                Finset.sum_add_distrib
          _ ≤ (∑ j ∈ Finset.range M, (emitMod M j fw).length) +
                ∑ j ∈ Finset.range M, (if fw.length % M = j then 1 else 0) := by
                refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso
                  simp only [emitModPred, decide_eq_true_eq, List.length_append,
                    List.length_singleton, Nat.add_sub_cancel] at h1
                  exact h2 h1.2
                · omega
                · exact le_rfl
          _ = (∑ j ∈ Finset.range M, (emitMod M j fw).length) + 1 := by
                rw [Finset.sum_ite_eq]
                have hlt : fw.length % M ∈ Finset.range M :=
                  Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
                simp [hlt]
      simp only [List.length_append, List.length_singleton]
      omega

/-- Within a filtered run, `emitMod M j` emits nothing further after emitting at a rank-`< M` prefix. -/
lemma emitMod_no_rep {n : ℕ} (M j : ℕ) (fh : List (Fin n)) (hfh : fh ≠ [])
    (_hrank : tailRunLen fh < M) (hmod : (fh.length - 1) % M = j) :
    ∀ m : ℕ, prefFilterAux (emitModPred M j) fh (List.replicate m (fh.getLast hfh)) = [] := by
  intro m
  refine prefFilterAux_eq_nil_of_all_false (emitModPred M j) fh _ fun t₁ t₂ d hd => ?_
  have hlen_t : t₁.length + 1 ≤ m := by
    have := congrArg List.length hd
    simp at this
    omega
  have ht₁ : t₁ = List.replicate t₁.length (fh.getLast hfh) := by
    refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
    have hx' : x ∈ List.replicate m (fh.getLast hfh) := by rw [hd]; simp [hx]
    exact (List.mem_replicate.mp hx').2
  have hd_eq : d = fh.getLast hfh := by
    have hd' : d ∈ List.replicate m (fh.getLast hfh) := by rw [hd]; simp
    exact (List.mem_replicate.mp hd').2
  have hcat : fh ++ t₁ ++ [d] = fh ++ List.replicate (t₁.length + 1) (fh.getLast hfh) := by
    rw [List.replicate_succ', ← List.append_assoc, hd_eq]
    exact congrArg (fun x => fh ++ x ++ [fh.getLast hfh]) ht₁
  rw [hcat]
  simp only [emitModPred, decide_eq_false_iff_not, not_and]
  intro hlt hmod'
  rw [tailRunLen_append_replicate hfh] at hlt
  have hpos_r : 1 ≤ tailRunLen fh := tailRunLen_pos hfh
  have hk_lt : t₁.length + 1 < M := by omega
  have hfh_pos : 1 ≤ fh.length := List.length_pos_of_ne_nil hfh
  have hlen_eq : (fh ++ List.replicate (t₁.length + 1) (fh.getLast hfh)).length - 1 =
      (fh.length - 1) + (t₁.length + 1) := by
    simp; omega
  rw [hlen_eq, ← hmod] at hmod'
  have hdiv : M ∣ t₁.length + 1 := by
    have h1 : ((fh.length - 1) + (t₁.length + 1)) % M = ((fh.length - 1) % M + (t₁.length + 1) % M) % M :=
      Nat.add_mod _ _ _
    rw [h1, Nat.mod_eq_of_lt hk_lt] at hmod'
    have ha_lt : (fh.length - 1) % M < M := Nat.mod_lt _ (by omega)
    by_cases hsum : (fh.length - 1) % M + (t₁.length + 1) < M
    · rw [Nat.mod_eq_of_lt hsum] at hmod'
      omega
    · have hsub : ((fh.length - 1) % M + (t₁.length + 1)) % M =
          (fh.length - 1) % M + (t₁.length + 1) - M := by
        have hlt2 : (fh.length - 1) % M + (t₁.length + 1) - M < M := by omega
        have heq : (fh.length - 1) % M + (t₁.length + 1) =
            ((fh.length - 1) % M + (t₁.length + 1) - M) + M := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at hmod'
      omega
  have := Nat.le_of_dvd (by omega) hdiv
  omega

/-- Weak-to-strict property for `emitMod M j`. -/
theorem emitMod_weak_to_strict {n T : ℕ} (u v M j : ℕ)
    (h : NeWord n T) (w : Word n T) (g : NeWord n T)
    (hp : lastAgePair h.1 = (u, v))
    (hrank : tailRunLen (ageFilter u v h.1) < M)
    (hmod : ((ageFilter u v h.1).length - 1) % M = j)
    (hg : emitMod M j (ageFilter u v h.1) = g.1) :
    (hasWeakRight h w →
      hasStrictRight g ⟨emitMod M j (ageFilter u v w.1),
        (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans w.2)⟩) ∧
    (hasWeakLeft h w →
      hasStrictLeft g ⟨emitMod M j (ageFilter u v w.1),
        (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans w.2)⟩) := by
  have hh_ne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
  have hage_pred : ageFilterPred u v h.1 = true := by simp [ageFilterPred, hp]
  have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hh_ne hage_pred
  have hfh_last : (ageFilter u v h.1).getLast hfh_ne = lastSym h :=
    prefFilter_getLast_of_pred_true _ hh_ne hage_pred
  have hemit_pred : emitModPred M j (ageFilter u v h.1) = true := by
    simp [emitModPred, hrank, hmod]
  have hglast : lastSym g = lastSym h := by
    have h1 := prefFilter_getLast_of_pred_true (emitModPred M j) hfh_ne hemit_pred
    rw [hfh_last] at h1
    change g.1.getLast _ = lastSym h
    have h2 : g.1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one g.2.1)) =
        (prefFilter (emitModPred M j) (ageFilter u v h.1)).getLast
          (prefFilter_ne_nil_of_pred_true _ hfh_ne hemit_pred) := by
      congr 1; exact hg.symm
    exact h2.trans h1
  refine ageFilter_weak_to_strict u v (emitModPred M j) h w g hp hg hglast ?_
  intro m
  rw [← hfh_last]
  exact emitMod_no_rep M j (ageFilter u v h.1) hfh_ne hrank hmod m

/-- Disjoint cylinders for `emitMod M j`. -/
lemma emitMod_disjoint_cylinders {n T : ℕ} (u v M j : ℕ)
    {h₁ h₂ : NeWord n T} {w : Word n T} {g : NeWord n T}
    (hp₁ : lastAgePair h₁.1 = (u, v)) (hp₂ : lastAgePair h₂.1 = (u, v))
    (hr₁ : tailRunLen (ageFilter u v h₁.1) < M) (hr₂ : tailRunLen (ageFilter u v h₂.1) < M)
    (hm₁ : ((ageFilter u v h₁.1).length - 1) % M = j) (hm₂ : ((ageFilter u v h₂.1).length - 1) % M = j)
    (hg₁ : emitMod M j (ageFilter u v h₁.1) = g.1) (hg₂ : emitMod M j (ageFilter u v h₂.1) = g.1)
    (hw₁ : h₁.1 <+: w.1) (hw₂ : h₂.1 <+: w.1) :
    h₁ = h₂ := by
  have hh₁_ne : h₁.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁.2.1)
  have hh₂_ne : h₂.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₂.2.1)
  have hap₁ : ageFilterPred u v h₁.1 = true := by simp [ageFilterPred, hp₁]
  have hap₂ : ageFilterPred u v h₂.1 = true := by simp [ageFilterPred, hp₂]
  have hfh₁_ne : ageFilter u v h₁.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hh₁_ne hap₁
  have hfh₂_ne : ageFilter u v h₂.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hh₂_ne hap₂
  have hep₁ : emitModPred M j (ageFilter u v h₁.1) = true := by simp [emitModPred, hr₁, hm₁]
  have hep₂ : emitModPred M j (ageFilter u v h₂.1) = true := by simp [emitModPred, hr₂, hm₂]
  have hfh_eq : ageFilter u v h₁.1 = ageFilter u v h₂.1 :=
    prefFilter_eq_of_prefix_of_pred_true (emitModPred M j)
      (ageFilter_prefix_mono u v hw₁) (ageFilter_prefix_mono u v hw₂)
      hfh₁_ne hfh₂_ne hep₁ hep₂ (hg₁.trans hg₂.symm)
  exact Subtype.ext (prefFilter_eq_of_prefix_of_pred_true (ageFilterPred u v)
    hw₁ hw₂ hh₁_ne hh₂_ne hap₁ hap₂ hfh_eq)

/-- Every emitted symbol of `emitRankK K` consumes a disjoint block of `K` symbols in `fw`. -/
theorem emitRankK_length_bound {n : ℕ} {K : ℕ} (hK : 1 ≤ K) (fw : List (Fin n)) :
    K * (emitRankK K fw).length ≤ fw.length := by
  suffices h : K * (emitRankK K fw).length + (if tailRunLen fw < K then tailRunLen fw else 0) ≤ fw.length by
    omega
  induction fw using List.reverseRecOn with
  | nil =>
      have h0 : 0 < K := hK
      simp [emitRankK, prefFilter, prefFilterAux, h0]
  | append_singleton fw c ih =>
      have hemit : emitRankK K (fw ++ [c]) =
          emitRankK K fw ++ (if tailRunLen (fw ++ [c]) = K then [c] else []) := by
        simpa [emitRankK, emitRankKPred] using
          prefFilter_append_singleton (emitRankKPred K) fw c
      rw [hemit, List.length_append]
      simp only [List.length_append, List.length_singleton]
      by_cases hfw : fw = []
      · subst hfw
        simp only [List.nil_append, tailRunLen_singleton, List.length_nil] at ih ⊢
        by_cases hK1 : K = 1
        · subst hK1; simp [emitRankK, prefFilter, prefFilterAux]
        · have h1lt : 1 < K := by omega
          have h1ne : (1 : ℕ) ≠ K := by omega
          simp [h1lt, h1ne, emitRankK, prefFilter, prefFilterAux]
      · by_cases hlast : fw.getLast hfw = c
        · rw [tailRunLen_append_singleton_eq hfw c hlast]
          have hrpos : 1 ≤ tailRunLen fw := tailRunLen_pos hfw
          by_cases h1 : tailRunLen fw + 1 < K
          · have h2 : tailRunLen fw < K := by omega
            have h3 : tailRunLen fw + 1 ≠ K := by omega
            simp only [h1, h2, h3, ↓reduceIte, List.length_nil, add_zero] at ih ⊢
            omega
          · by_cases h2 : tailRunLen fw + 1 = K
            · have h3 : tailRunLen fw < K := by omega
              simp only [h2, h3, lt_irrefl, ↓reduceIte, List.length_singleton, mul_add, mul_one] at ih ⊢
              omega
            · have h3 : ¬ tailRunLen fw < K := by omega
              simp only [h1, h2, h3, ↓reduceIte, List.length_nil, add_zero] at ih ⊢
              omega
        · rw [tailRunLen_append_singleton_ne hfw c hlast]
          have hrpos : 1 ≤ tailRunLen fw := tailRunLen_pos hfw
          by_cases hK1 : K = 1
          · subst hK1
            have hnot : ¬ tailRunLen fw < 1 := by omega
            simp only [hnot, lt_irrefl, ↓reduceIte, List.length_singleton, mul_add, mul_one, add_zero] at ih ⊢
            omega
          · have h1lt : 1 < K := by omega
            have h1ne : (1 : ℕ) ≠ K := by omega
            simp only [h1lt, h1ne, ↓reduceIte, List.length_nil, add_zero] at ih ⊢
            split_ifs at ih <;> omega

/-- If `K ≤ tailRunLen fw`, then `emitRankK K fw` is nonempty and ends with `fw.getLast`. -/
lemma emitRankK_ne_nil_and_getLast {n : ℕ} {K : ℕ} (hK : 1 ≤ K) :
    ∀ (fw : List (Fin n)) (hfw : fw ≠ []), K ≤ tailRunLen fw →
      ∃ hne : emitRankK K fw ≠ [], (emitRankK K fw).getLast hne = fw.getLast hfw := by
  intro fw
  induction fw using List.reverseRecOn with
  | nil => intro hfw; exact absurd rfl hfw
  | append_singleton fw c ih =>
      intro hne hge
      have hemit : emitRankK K (fw ++ [c]) =
          emitRankK K fw ++ (if tailRunLen (fw ++ [c]) = K then [c] else []) := by
        simpa [emitRankK, emitRankKPred] using
          prefFilter_append_singleton (emitRankKPred K) fw c
      by_cases heq : tailRunLen (fw ++ [c]) = K
      · refine ⟨?_, ?_⟩
        · simp [hemit, heq]
        · simp [hemit, heq]
      · have hgt : K < tailRunLen (fw ++ [c]) := lt_of_le_of_ne hge (Ne.symm heq)
        have hfw_ne : fw ≠ [] := by
          intro hnil; subst hnil; simp at hgt; omega
        have hlast : fw.getLast hfw_ne = c := by
          by_contra hne_c
          rw [tailRunLen_append_singleton_ne hfw_ne c hne_c] at hgt
          omega
        rw [tailRunLen_append_singleton_eq hfw_ne c hlast] at hgt
        rcases ih hfw_ne (by omega) with ⟨hne', hgl'⟩
        have hemit_eq : emitRankK K (fw ++ [c]) = emitRankK K fw := by
          simp [hemit, heq]
        refine ⟨?_, ?_⟩
        · rw [hemit_eq]; exact hne'
        · simp only [List.getLast_append_singleton]
          have h1 : (emitRankK K (fw ++ [c])).getLast (by rw [hemit_eq]; exact hne') =
              (emitRankK K fw).getLast hne' := by
            congr 1
          exact h1.trans (hgl'.trans hlast)

lemma emitRankK_no_rep {n : ℕ} (K : ℕ) (fh : List (Fin n)) (hfh : fh ≠ [])
    (hrank : K ≤ tailRunLen fh) :
    ∀ m : ℕ, prefFilterAux (emitRankKPred K) fh (List.replicate m (fh.getLast hfh)) = [] := by
  intro m
  refine prefFilterAux_eq_nil_of_all_false (emitRankKPred K) fh _ fun t₁ t₂ d hd => ?_
  have ht₁ : t₁ = List.replicate t₁.length (fh.getLast hfh) := by
    refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
    have hx' : x ∈ List.replicate m (fh.getLast hfh) := by rw [hd]; simp [hx]
    exact (List.mem_replicate.mp hx').2
  have hd_eq : d = fh.getLast hfh := by
    have hd' : d ∈ List.replicate m (fh.getLast hfh) := by rw [hd]; simp
    exact (List.mem_replicate.mp hd').2
  have hcat : fh ++ t₁ ++ [d] = fh ++ List.replicate (t₁.length + 1) (fh.getLast hfh) := by
    rw [List.replicate_succ', ← List.append_assoc, hd_eq]
    exact congrArg (fun x => fh ++ x ++ [fh.getLast hfh]) ht₁
  rw [hcat]
  simp only [emitRankKPred, decide_eq_false_iff_not]
  rw [tailRunLen_append_replicate hfh]
  omega

/-- Weak-to-strict property for `emitRankK K`. -/
theorem emitRankK_weak_to_strict {n T : ℕ} (u v K : ℕ) (hK : 1 ≤ K)
    (h : NeWord n T) (w : Word n T) (g : NeWord n T)
    (hp : lastAgePair h.1 = (u, v))
    (hrank : K ≤ tailRunLen (ageFilter u v h.1))
    (hg : emitRankK K (ageFilter u v h.1) = g.1) :
    (hasWeakRight h w →
      hasStrictRight g ⟨emitRankK K (ageFilter u v w.1),
        (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans w.2)⟩) ∧
    (hasWeakLeft h w →
      hasStrictLeft g ⟨emitRankK K (ageFilter u v w.1),
        (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans w.2)⟩) := by
  have hh_ne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
  have hage_pred : ageFilterPred u v h.1 = true := by simp [ageFilterPred, hp]
  have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hh_ne hage_pred
  have hfh_last : (ageFilter u v h.1).getLast hfh_ne = lastSym h :=
    prefFilter_getLast_of_pred_true _ hh_ne hage_pred
  rcases emitRankK_ne_nil_and_getLast hK (ageFilter u v h.1) hfh_ne hrank with ⟨hne_e, hlast_e⟩
  have hglast : lastSym g = lastSym h := by
    change g.1.getLast _ = lastSym h
    have h2 : g.1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one g.2.1)) =
        (emitRankK K (ageFilter u v h.1)).getLast hne_e := by
      congr 1; exact hg.symm
    exact h2.trans (hlast_e.trans hfh_last)
  refine ageFilter_weak_to_strict u v (emitRankKPred K) h w g hp hg hglast ?_
  intro m
  rw [← hfh_last]
  exact emitRankK_no_rep K (ageFilter u v h.1) hfh_ne hrank m

/-- For fixed input word `w` and emitted prefix `g`, at most `K` retained prefixes of `w` with
    rank in `[K, 2K - 1]` map to `g` under `emitRankK K`. -/
theorem emitRankK_card_prefixes_le {n T : ℕ} (u v K : ℕ) (hK : 1 ≤ K)
    (g : NeWord n T) (w : Word n T) :
    (Finset.univ.filter (fun h : NeWord n T =>
      lastAgePair h.1 = (u, v) ∧
      K ≤ tailRunLen (ageFilter u v h.1) ∧
      tailRunLen (ageFilter u v h.1) < 2 * K ∧
      emitRankK K (ageFilter u v h.1) = g.1 ∧
      h.1 <+: w.1)).card ≤ K := by
  let S := Finset.univ.filter (fun h : NeWord n T =>
    lastAgePair h.1 = (u, v) ∧
    K ≤ tailRunLen (ageFilter u v h.1) ∧
    tailRunLen (ageFilter u v h.1) < 2 * K ∧
    emitRankK K (ageFilter u v h.1) = g.1 ∧
    h.1 <+: w.1)
  change S.card ≤ K
  by_cases hS : S.Nonempty
  · obtain ⟨h0, hh0_mem, hh0_min⟩ :=
      Finset.exists_min_image S (fun h => (ageFilter u v h.1).length) hS
    have h0_props := (Finset.mem_filter.mp hh0_mem).2
    let f_idx : NeWord n T → ℕ := fun h =>
      (ageFilter u v h.1).length - (ageFilter u v h0.1).length
    have hmaps : ∀ h ∈ S, f_idx h ∈ Finset.range K := by
      intro h hh_mem
      rw [Finset.mem_range]
      have hh_props := (Finset.mem_filter.mp hh_mem).2
      have hlen_le : (ageFilter u v h0.1).length ≤ (ageFilter u v h.1).length :=
        hh0_min h hh_mem
      have hh0_pref : h0.1 <+: h.1 := by
        rcases h0_props.2.2.2.2 with ⟨s0, hs0⟩
        rcases hh_props.2.2.2.2 with ⟨s, hs⟩
        have hlen_h : h0.1.length ≤ h.1.length := by
          by_contra hgt
          have hlt : h.1 <+: h0.1 := by
            have h1 : h.1 = w.1.take h.1.length := by rw [← hs]; simp
            have h2 : h0.1 = w.1.take h0.1.length := by rw [← hs0]; simp
            rw [h1, h2]
            exact List.take_prefix_take_left (by omega)
          have hne : h.1 ≠ h0.1 := fun heq => by rw [heq] at hgt; exact hgt le_rfl
          have hh0_ne : h0.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h0.2.1)
          have hap0 : ageFilterPred u v h0.1 = true := by simp [ageFilterPred, h0_props.1]
          have := prefFilter_length_lt_of_strict_prefix (ageFilterPred u v) hlt hne hh0_ne hap0
          exact absurd this (not_lt.mpr hlen_le)
        have h1 : h0.1 = w.1.take h0.1.length := by rw [← hs0]; simp
        have h2 : h.1 = w.1.take h.1.length := by rw [← hs]; simp
        rw [h1, h2]
        exact List.take_prefix_take_left hlen_h
      have hfh_pref : ageFilter u v h0.1 <+: ageFilter u v h.1 := ageFilter_prefix_mono u v hh0_pref
      rcases hfh_pref with ⟨extra, hextra⟩
      have hh_ne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
      have hap : ageFilterPred u v h.1 = true := by simp [ageFilterPred, hh_props.1]
      have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hh_ne hap
      let fh := ageFilter u v h.1
      let fh0 := ageFilter u v h0.1
      let r := tailRunLen fh
      have hextra' : fh0 ++ extra = fh := hextra
      have hextra_len : f_idx h = extra.length := by
        dsimp [f_idx]
        have := congrArg List.length hextra
        simp only [List.length_append] at this
        omega
      rw [hextra_len]
      rcases tailRunLen_decomp fh hfh_ne with ⟨pre, hpre_eq, hpre_last⟩
      by_cases hcase : r ≤ extra.length
      · -- Contradiction: `emitRankK K` fires strictly inside `extra`
        exfalso
        let c_fh := fh.getLast hfh_ne
        let p := pre ++ List.replicate K c_fh
        have hp_trl : tailRunLen p = K := tailRunLen_pre_append_replicate pre _ hK hpre_last
        have hp_ne : p ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [p, List.length_append, List.length_replicate, List.length_nil] at this
          omega
        have hp_pred : emitRankKPred K p = true := by simp [emitRankKPred, hp_trl]
        have hp_pref_fh : p <+: fh := by
          have hrK : K ≤ r := hh_props.2.1
          refine ⟨List.replicate (r - K) c_fh, ?_⟩
          conv_rhs => rw [hpre_eq]
          simp only [p, c_fh, List.append_assoc, ← List.replicate_add]
          congr 2; omega
        have hlen_fh : fh.length = fh0.length + extra.length := by
          have := congrArg List.length hextra'
          simpa using this.symm
        have hlen_pre : pre.length + r = fh.length := by
          have := congrArg List.length hpre_eq
          simpa using this.symm
        have hfh0_lt_p : fh0.length < p.length := by
          simp only [p, List.length_append, List.length_replicate]
          omega
        have hfh0_pref_p : fh0 <+: p := by
          have h1 : fh0 = fh.take fh0.length := by rw [← hextra']; simp
          have h2 : p = fh.take p.length := by
            rcases hp_pref_fh with ⟨t, ht⟩
            rw [← ht]; simp
          rw [h1, h2]
          exact List.take_prefix_take_left (Nat.le_of_lt hfh0_lt_p)
        have hfh0_ne_p : fh0 ≠ p := fun heq => by rw [heq] at hfh0_lt_p; exact lt_irrefl _ hfh0_lt_p
        have hlt1 : (emitRankK K fh0).length < (emitRankK K p).length :=
          prefFilter_length_lt_of_strict_prefix (emitRankKPred K) hfh0_pref_p hfh0_ne_p hp_ne hp_pred
        have hle2 : (emitRankK K p).length ≤ (emitRankK K fh).length :=
          (prefFilter_prefix_mono (emitRankKPred K) hp_pref_fh).length_le
        have heq_e : emitRankK K fh0 = emitRankK K fh :=
          h0_props.2.2.2.1.trans hh_props.2.2.2.1.symm
        rw [heq_e] at hlt1
        omega
      · -- `extra.length < r`, so `fh0` overlaps the final run of `fh`
        have hex_lt : extra.length < r := Nat.lt_of_not_ge hcase
        have hlen_fh : fh.length = fh0.length + extra.length := by
          have := congrArg List.length hextra'
          simpa using this.symm
        have hlen_pre : pre.length + r = fh.length := by
          have := congrArg List.length hpre_eq
          simpa using this.symm
        have hpre_lt : pre.length < fh0.length := by omega
        let c_fh := fh.getLast hfh_ne
        have hfh0_eq' : fh0 = pre ++ List.replicate (r - extra.length) c_fh := by
          have h1 : fh0 = fh.take fh0.length := by rw [← hextra']; simp
          rw [h1]
          conv_lhs => rw [hpre_eq]
          rw [List.take_append]
          have htake1 : pre.take fh0.length = pre := List.take_of_length_le (Nat.le_of_lt hpre_lt)
          rw [htake1, List.take_replicate, Nat.min_eq_left (by omega)]
          congr 2; omega
        have htrl0 : tailRunLen fh0 = r - extra.length := by
          rw [hfh0_eq']
          exact tailRunLen_pre_append_replicate pre c_fh (by omega) hpre_last
        have hK_le0 : K ≤ tailRunLen fh0 := h0_props.2.1
        have hr_lt : r < 2 * K := hh_props.2.2.1
        omega
    have hinj : Set.InjOn f_idx (S : Set (NeWord n T)) := by
      intro h₁ hh₁ h₂ hh₂ hfeq
      have hp₁ := (Finset.mem_filter.mp hh₁).2
      have hp₂ := (Finset.mem_filter.mp hh₂).2
      have hlen₁ : (ageFilter u v h0.1).length ≤ (ageFilter u v h₁.1).length := hh0_min h₁ hh₁
      have hlen₂ : (ageFilter u v h0.1).length ≤ (ageFilter u v h₂.1).length := hh0_min h₂ hh₂
      have hlen_eq : (ageFilter u v h₁.1).length = (ageFilter u v h₂.1).length := by
        dsimp [f_idx] at hfeq; omega
      by_contra hne
      have hne_list : h₁.1 ≠ h₂.1 := fun h => hne (Subtype.ext h)
      rcases hp₁.2.2.2.2 with ⟨s₁, hs₁⟩
      rcases hp₂.2.2.2.2 with ⟨s₂, hs₂⟩
      have h₁_ne : h₁.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁.2.1)
      have h₂_ne : h₂.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h₂.2.1)
      have hap₁ : ageFilterPred u v h₁.1 = true := by simp [ageFilterPred, hp₁.1]
      have hap₂ : ageFilterPred u v h₂.1 = true := by simp [ageFilterPred, hp₂.1]
      by_cases hle : h₁.1.length ≤ h₂.1.length
      · have hp12 : h₁.1 <+: h₂.1 := by
          have e1 : h₁.1 = w.1.take h₁.1.length := by rw [← hs₁]; simp
          have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hs₂]; simp
          rw [e1, e2]; exact List.take_prefix_take_left hle
        have := prefFilter_length_lt_of_strict_prefix (ageFilterPred u v) hp12 hne_list h₂_ne hap₂
        exact absurd this (by change ¬ (ageFilter u v h₁.1).length < (ageFilter u v h₂.1).length; omega)
      · have hp21 : h₂.1 <+: h₁.1 := by
          have e1 : h₁.1 = w.1.take h₁.1.length := by rw [← hs₁]; simp
          have e2 : h₂.1 = w.1.take h₂.1.length := by rw [← hs₂]; simp
          rw [e1, e2]; exact List.take_prefix_take_left (by omega)
        have := prefFilter_length_lt_of_strict_prefix (ageFilterPred u v) hp21 (Ne.symm hne_list) h₁_ne hap₁
        exact absurd this (by change ¬ (ageFilter u v h₂.1).length < (ageFilter u v h₁.1).length; omega)
    calc
      S.card ≤ (Finset.range K).card := Finset.card_le_card_of_injOn f_idx hmaps hinj
      _ = K := Finset.card_range K
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le K

/-! ### Analytic inequalities for Lemma 7 -/

/-- Concavity / Hölder bound: `∑_{i ∈ s} x_i ^ E ≤ s.card ^ (1 - E) * (∑_{i ∈ s} x_i) ^ E`
    for `x_i ≥ 0` and `0 < E < 1`. -/
lemma sum_rpow_le_card_rpow_mul_sum_rpow {ι : Type*} (s : Finset ι) (x : ι → ℝ) {E : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hE0 : 0 < E) (hE1 : E < 1) :
    ∑ i ∈ s, (x i) ^ E ≤ (s.card : ℝ) ^ (1 - E) * (∑ i ∈ s, x i) ^ E := by
  by_cases hs : s.card = 0
  · have hemp : s = ∅ := Finset.card_eq_zero.mp hs
    subst hemp
    simp [Real.zero_rpow (ne_of_gt hE0)]
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    set S : ℝ := ∑ i ∈ s, x i
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hx
    by_cases hS0 : S = 0
    · have hzero : ∀ i ∈ s, x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hx).mp hS0
      have hlhs : ∑ i ∈ s, (x i) ^ E = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hzero i hi, Real.zero_rpow (ne_of_gt hE0)]
      rw [hlhs, hS0, Real.zero_rpow (ne_of_gt hE0), mul_zero]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      have h1E_pos : 0 < 1 - E := by linarith
      have hsum_le :
          ∑ i ∈ s, (x i / S) ^ E * ((1 : ℝ) / (s.card : ℝ)) ^ (1 - E) ≤ 1 := by
        calc
          ∑ i ∈ s, (x i / S) ^ E * ((1 : ℝ) / (s.card : ℝ)) ^ (1 - E)
              ≤ ∑ i ∈ s, (E * (x i / S) + (1 - E) * ((1 : ℝ) / (s.card : ℝ))) := by
                refine Finset.sum_le_sum fun i hi => ?_
                exact Real.geom_mean_le_arith_mean2_weighted (le_of_lt hE0) (le_of_lt h1E_pos)
                  (div_nonneg (hx i hi) (le_of_lt hS_pos))
                  (div_nonneg zero_le_one (le_of_lt hcard_pos)) (by ring)
          _ = E * (∑ i ∈ s, x i / S) + (1 - E) * (∑ _i ∈ s, ((1 : ℝ) / (s.card : ℝ))) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = E * (S / S) + (1 - E) * ((s.card : ℝ) * ((1 : ℝ) / (s.card : ℝ))) := by
                rw [← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
          _ = 1 := by
                rw [div_self (ne_of_gt hS_pos), mul_one, mul_one_div_cancel (ne_of_gt hcard_pos)]
                ring
      have hfact :
          ∑ i ∈ s, (x i / S) ^ E * ((1 : ℝ) / (s.card : ℝ)) ^ (1 - E) =
            (∑ i ∈ s, (x i) ^ E) / (S ^ E * (s.card : ℝ) ^ (1 - E)) := by
        rw [← Finset.sum_mul]
        have h1 : ∑ i ∈ s, (x i / S) ^ E = (∑ i ∈ s, (x i) ^ E) / S ^ E := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi => ?_
          exact Real.div_rpow (hx i hi) (le_of_lt hS_pos) E
        have h2 : ((1 : ℝ) / (s.card : ℝ)) ^ (1 - E) = 1 / (s.card : ℝ) ^ (1 - E) := by
          rw [Real.div_rpow zero_le_one (le_of_lt hcard_pos) (1 - E), Real.one_rpow]
        rw [h1, h2]
        ring
      rw [hfact] at hsum_le
      have hden_pos : 0 < S ^ E * (s.card : ℝ) ^ (1 - E) :=
        mul_pos (Real.rpow_pos_of_pos hS_pos E) (Real.rpow_pos_of_pos hcard_pos (1 - E))
      have hmul := (div_le_one hden_pos).mp hsum_le
      linarith [mul_comm (S ^ E) ((s.card : ℝ) ^ (1 - E))]

/-- Finite geometric series upper bound: `∑ j ∈ range N, q ^ j ≤ (1 - q)⁻¹` for `0 ≤ q < 1`. -/
lemma geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
  have hmul : (1 - q) * ∑ j ∈ Finset.range N, q ^ j = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
  have hpos : 0 < 1 - q := by linarith
  have hle1 : (1 - q) * ∑ j ∈ Finset.range N, q ^ j ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg hq0 N]
  have := (le_div_iff₀' hpos).mpr hle1
  simpa [one_div] using this

/-! ### Lemma 7: Ranks `< M`, dyadic ranks `[K, 2K - 1]`, and full flow bound -/

/-- Part 1 of Lemma 7 (Eq. 8): bound on ranks `< M = B * n ^ 2` for a fixed dyadic age pair `(u, v)`. -/
lemma flow_bound_rank_lt_M {n T B : ℕ} {E : ℝ}
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hE0 : 0 < E) (hE1 : E < 1)
    (hG : ∀ {m' : ℕ} (Q : WordLaw n m'),
      geomCount Q ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen Q) ^ E)
    (P : WordLaw n T)
    (f : NeWord n T → ℝ)
    (hf_nonneg : ∀ h, 0 ≤ f h)
    (hf_le : ∀ h, f h ≤ min (rMassWeak P h) (lMassWeak P h) / (n : ℝ))
    (u v : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : NeWord n T =>
        lastAgePair h.1 = (u, v) ∧ tailRunLen (ageFilter u v h.1) < B * n ^ 2), f h ≤
      (B : ℝ) ^ (1 - E) *
        (∑ w : Word n T, P.prob w * ((ageFilter u v w.1).length : ℝ)) ^ E := by
  set M : ℕ := B * n ^ 2
  set up : ℝ := ∑ w : Word n T, P.prob w * ((ageFilter u v w.1).length : ℝ)
  have hM_pos : 1 ≤ M := by
    have : 1 ≤ n ^ 2 := by nlinarith
    exact Nat.mul_pos hB this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hup_nonneg : 0 ≤ up :=
    Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (Nat.cast_nonneg _)
  -- Define pushforward law `Q j` for each offset `j < M`
  let φ : ℕ → Word n T → Word n T := fun j w =>
    ⟨emitMod M j (ageFilter u v w.1),
      (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans w.2)⟩
  let Q : ℕ → WordLaw n T := fun j => pushforwardLaw (φ j) P
  -- Partition the rank-`< M` prefixes by offset `j = (fh.length - 1) % M`
  let H_lt := Finset.univ.filter (fun h : NeWord n T =>
    lastAgePair h.1 = (u, v) ∧ tailRunLen (ageFilter u v h.1) < M)
  have hpart_j :
      ∑ h ∈ H_lt, f h =
        ∑ j ∈ Finset.range M,
          ∑ h ∈ H_lt.filter (fun h => ((ageFilter u v h.1).length - 1) % M = j), f h := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := H_lt) (t := Finset.range M)
      (g := fun h => ((ageFilter u v h.1).length - 1) % M) (f := f)]
    intro h _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  -- Bound each offset `j` by `n ^ (2E - 2) * (meanLen (Q j)) ^ E`
  have hbound_j : ∀ j ∈ Finset.range M,
      ∑ h ∈ H_lt.filter (fun h => ((ageFilter u v h.1).length - 1) % M = j), f h ≤
        (n : ℝ) ^ (2 * E - 2) * (meanLen (Q j)) ^ E := by
    intro j _
    let H_j := H_lt.filter (fun h => ((ageFilter u v h.1).length - 1) % M = j)
    -- Map each `h ∈ H_j` to its emitted output prefix `g(h) : NeWord n T`
    have hmap_ne : ∀ h ∈ H_j, 1 ≤ (emitMod M j (ageFilter u v h.1)).length ∧
        (emitMod M j (ageFilter u v h.1)).length ≤ T := by
      intro h hh
      have h1 := Finset.mem_filter.mp hh
      have h2 := (Finset.mem_filter.mp h1.1).2
      have hh_ne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
      have hap : ageFilterPred u v h.1 = true := by simp [ageFilterPred, h2.1]
      have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hh_ne hap
      have hep : emitModPred M j (ageFilter u v h.1) = true := by simp [emitModPred, h2.2, h1.2]
      have he_ne : emitMod M j (ageFilter u v h.1) ≠ [] :=
        prefFilter_ne_nil_of_pred_true _ hfh_ne hep
      exact ⟨List.length_pos_of_ne_nil he_ne,
        (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans h.2.2)⟩
    let mkG : (h : NeWord n T) → NeWord n T := fun h =>
      if hm : h ∈ H_j then ⟨emitMod M j (ageFilter u v h.1), hmap_ne h hm⟩ else h
    have hpart_g :
        ∑ h ∈ H_j, f h =
          ∑ g : NeWord n T, ∑ h ∈ H_j.filter (fun h => emitMod M j (ageFilter u v h.1) = g.1), f h := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := H_j) (t := Finset.univ) (g := mkG) (f := f)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext h
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hh, heq⟩
        refine ⟨hh, ?_⟩
        simp only [mkG, hh, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
      · rintro ⟨hh, heq⟩
        refine ⟨hh, ?_⟩
        simp only [mkG, hh, ↓reduceDIte]
        exact Subtype.ext heq
    have hgroup_g : ∀ g : NeWord n T,
        ∑ h ∈ H_j.filter (fun h => emitMod M j (ageFilter u v h.1) = g.1), f h ≤
          (1 / (n : ℝ)) * Real.sqrt (rMass (Q j) g * lMass (Q j) g) := by
      intro g
      let S_g := H_j.filter (fun h => emitMod M j (ageFilter u v h.1) = g.1)
      -- Disjoint weak-right / weak-left events over `h ∈ S_g`
      have hdisj : ∀ h₁ ∈ S_g, ∀ h₂ ∈ S_g, h₁ ≠ h₂ →
          Disjoint (Finset.univ.filter (fun w : Word n T => hasWeakRight h₁ w))
                   (Finset.univ.filter (fun w : Word n T => hasWeakRight h₂ w)) := by
        intro h₁ hh₁ h₂ hh₂ hne
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have hr₁ := (Finset.mem_filter.mp hw₁).2
        have hr₂ := (Finset.mem_filter.mp hw₂).2
        have hp₁ : h₁.1 <+: w.1 := by rcases hr₁ with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
        have hp₂ : h₂.1 <+: w.1 := by rcases hr₂ with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
        have m₁ := Finset.mem_filter.mp hh₁
        have m₁' := Finset.mem_filter.mp m₁.1
        have m₁'' := (Finset.mem_filter.mp m₁'.1).2
        have m₂ := Finset.mem_filter.mp hh₂
        have m₂' := Finset.mem_filter.mp m₂.1
        have m₂'' := (Finset.mem_filter.mp m₂'.1).2
        exact hne (emitMod_disjoint_cylinders u v M j m₁''.1 m₂''.1 m₁''.2 m₂''.2 m₁'.2 m₂'.2
          m₁.2 m₂.2 hp₁ hp₂)
      have hdisjL : ∀ h₁ ∈ S_g, ∀ h₂ ∈ S_g, h₁ ≠ h₂ →
          Disjoint (Finset.univ.filter (fun w : Word n T => hasWeakLeft h₁ w))
                   (Finset.univ.filter (fun w : Word n T => hasWeakLeft h₂ w)) := by
        intro h₁ hh₁ h₂ hh₂ hne
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have hl₁ := (Finset.mem_filter.mp hw₁).2
        have hl₂ := (Finset.mem_filter.mp hw₂).2
        have hp₁ : h₁.1 <+: w.1 := by rcases hl₁ with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
        have hp₂ : h₂.1 <+: w.1 := by rcases hl₂ with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
        have m₁ := Finset.mem_filter.mp hh₁
        have m₁' := Finset.mem_filter.mp m₁.1
        have m₁'' := (Finset.mem_filter.mp m₁'.1).2
        have m₂ := Finset.mem_filter.mp hh₂
        have m₂' := Finset.mem_filter.mp m₂.1
        have m₂'' := (Finset.mem_filter.mp m₂'.1).2
        exact hne (emitMod_disjoint_cylinders u v M j m₁''.1 m₂''.1 m₁''.2 m₂''.2 m₁'.2 m₂'.2
          m₁.2 m₂.2 hp₁ hp₂)
      have hR_le : ∑ h ∈ S_g, rMassWeak P h ≤ rMass (Q j) g := by
        rw [rMass_pushforwardLaw]
        unfold rMassWeak
        rw [← Finset.sum_biUnion (fun h₁ hh₁ h₂ hh₂ hne => hdisj h₁ hh₁ h₂ hh₂ hne)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwr⟩
        have m := Finset.mem_filter.mp hh
        have m' := Finset.mem_filter.mp m.1
        have m'' := (Finset.mem_filter.mp m'.1).2
        have hstrict := (emitMod_weak_to_strict u v M j h w g m''.1 m''.2 m'.2 m.2).1
          (Finset.mem_filter.mp hwr).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrict⟩
      have hL_le : ∑ h ∈ S_g, lMassWeak P h ≤ lMass (Q j) g := by
        rw [lMass_pushforwardLaw]
        unfold lMassWeak
        rw [← Finset.sum_biUnion (fun h₁ hh₁ h₂ hh₂ hne => hdisjL h₁ hh₁ h₂ hh₂ hne)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => P.nonneg w)
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨h, hh, hwl⟩
        have m := Finset.mem_filter.mp hh
        have m' := Finset.mem_filter.mp m.1
        have m'' := (Finset.mem_filter.mp m'.1).2
        have hstrict := (emitMod_weak_to_strict u v M j h w g m''.1 m''.2 m'.2 m.2).2
          (Finset.mem_filter.mp hwl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrict⟩
      have hnF_R : (n : ℝ) * ∑ h ∈ S_g, f h ≤ rMass (Q j) g := by
        calc
          (n : ℝ) * ∑ h ∈ S_g, f h = ∑ h ∈ S_g, (n : ℝ) * f h := Finset.mul_sum _ _ _
          _ ≤ ∑ h ∈ S_g, rMassWeak P h := by
                refine Finset.sum_le_sum fun h _ => ?_
                have h1 := (le_div_iff₀' hn_pos).mp (hf_le h)
                exact h1.trans (min_le_left _ _)
          _ ≤ rMass (Q j) g := hR_le
      have hnF_L : (n : ℝ) * ∑ h ∈ S_g, f h ≤ lMass (Q j) g := by
        calc
          (n : ℝ) * ∑ h ∈ S_g, f h = ∑ h ∈ S_g, (n : ℝ) * f h := Finset.mul_sum _ _ _
          _ ≤ ∑ h ∈ S_g, lMassWeak P h := by
                refine Finset.sum_le_sum fun h _ => ?_
                have h1 := (le_div_iff₀' hn_pos).mp (hf_le h)
                exact h1.trans (min_le_right _ _)
          _ ≤ lMass (Q j) g := hL_le
      have hF_nonneg : 0 ≤ ∑ h ∈ S_g, f h := Finset.sum_nonneg fun h _ => hf_nonneg h
      have hnF_nonneg : 0 ≤ (n : ℝ) * ∑ h ∈ S_g, f h := mul_nonneg (le_of_lt hn_pos) hF_nonneg
      have hsq : ((n : ℝ) * ∑ h ∈ S_g, f h) ≤ Real.sqrt (rMass (Q j) g * lMass (Q j) g) := by
        rw [← Real.sqrt_sq hnF_nonneg]
        apply Real.sqrt_le_sqrt
        rw [sq]
        exact mul_le_mul hnF_R hnF_L hnF_nonneg (rMass_nonneg (Q j) g)
      have hdiv := (le_div_iff₀' hn_pos).mpr hsq
      simpa [one_div, div_eq_inv_mul] using hdiv
    calc
      ∑ h ∈ H_j, f h
          = ∑ g : NeWord n T, ∑ h ∈ H_j.filter (fun h => emitMod M j (ageFilter u v h.1) = g.1), f h := hpart_g
      _ ≤ ∑ g : NeWord n T, (1 / (n : ℝ)) * Real.sqrt (rMass (Q j) g * lMass (Q j) g) :=
            Finset.sum_le_sum fun g _ => hgroup_g g
      _ = (1 / (n : ℝ)) * geomCount (Q j) := by rw [← Finset.mul_sum]; rfl
      _ ≤ (1 / (n : ℝ)) * ((n : ℝ) ^ (2 * E - 1) * (meanLen (Q j)) ^ E) :=
            mul_le_mul_of_nonneg_left (hG (Q j)) (div_nonneg zero_le_one (le_of_lt hn_pos))
      _ = (n : ℝ) ^ (2 * E - 2) * (meanLen (Q j)) ^ E := by
            rw [← mul_assoc]
            congr 1
            rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
            congr 1; ring
  -- Sum over `j ∈ Finset.range M` and apply concavity
  have hsum_mu : ∑ j ∈ Finset.range M, meanLen (Q j) ≤ up := by
    calc
      ∑ j ∈ Finset.range M, meanLen (Q j)
          = ∑ j ∈ Finset.range M, ∑ w : Word n T, P.prob w * ((emitMod M j (ageFilter u v w.1)).length : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => meanLen_pushforwardLaw (φ j) P
      _ = ∑ w : Word n T, P.prob w * (∑ j ∈ Finset.range M, ((emitMod M j (ageFilter u v w.1)).length : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ w : Word n T, P.prob w * ((ageFilter u v w.1).length : ℝ) := by
            refine Finset.sum_le_sum fun w _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (P.nonneg w)
            rw [← Nat.cast_sum]
            exact Nat.cast_le.mpr (sum_emitMod_length_le hM_pos (ageFilter u v w.1))
  calc
    ∑ h ∈ H_lt, f h
        = ∑ j ∈ Finset.range M,
            ∑ h ∈ H_lt.filter (fun h => ((ageFilter u v h.1).length - 1) % M = j), f h := hpart_j
    _ ≤ ∑ j ∈ Finset.range M, (n : ℝ) ^ (2 * E - 2) * (meanLen (Q j)) ^ E :=
          Finset.sum_le_sum hbound_j
    _ = (n : ℝ) ^ (2 * E - 2) * ∑ j ∈ Finset.range M, (meanLen (Q j)) ^ E :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (n : ℝ) ^ (2 * E - 2) * ((M : ℝ) ^ (1 - E) * (∑ j ∈ Finset.range M, meanLen (Q j)) ^ E) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hn_pos) _)
          have h := sum_rpow_le_card_rpow_mul_sum_rpow (Finset.range M) (fun j => meanLen (Q j))
            (fun j _ => meanLen_nonneg (Q j)) hE0 hE1
          simpa [Finset.card_range] using h
    _ ≤ (n : ℝ) ^ (2 * E - 2) * ((M : ℝ) ^ (1 - E) * up ^ E) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hn_pos) _)
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg M) _)
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => meanLen_nonneg (Q j)) hsum_mu (le_of_lt hE0)
    _ = (B : ℝ) ^ (1 - E) * up ^ E := by
          rw [← mul_assoc]
          congr 1
          have hM_cast : (M : ℝ) = (B : ℝ) * (n : ℝ) ^ (2 : ℝ) := by
            simp [M]
          rw [hM_cast, Real.mul_rpow (le_of_lt hB_pos) (Real.rpow_nonneg (le_of_lt hn_pos) 2),
              ← Real.rpow_mul (le_of_lt hn_pos)]
          calc
            (n : ℝ) ^ (2 * E - 2) * ((B : ℝ) ^ (1 - E) * (n : ℝ) ^ (2 * (1 - E)))
                = (B : ℝ) ^ (1 - E) * ((n : ℝ) ^ (2 * E - 2) * (n : ℝ) ^ (2 * (1 - E))) := by ring
            _ = (B : ℝ) ^ (1 - E) * (n : ℝ) ^ ((2 * E - 2) + 2 * (1 - E)) := by
                  rw [← Real.rpow_add hn_pos]
            _ = (B : ℝ) ^ (1 - E) := by
                  have hexp : (2 * E - 2) + 2 * (1 - E) = 0 := by ring
                  rw [hexp, Real.rpow_zero, mul_one]

/-- Part 2 of Lemma 7 (Eq. 9): bound on dyadic rank band `[K, 2K - 1]` with `K = 2 ^ j * (B * n ^ 2)`. -/
lemma flow_bound_rank_band {n T B : ℕ} {E : ℝ}
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hE0 : 0 < E)
    (hG : ∀ {m' : ℕ} (Q : WordLaw n m'),
      geomCount Q ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen Q) ^ E)
    (P : WordLaw n T)
    (f : NeWord n T → ℝ)
    (hf_nonneg : ∀ h, 0 ≤ f h)
    (hf_le : ∀ h, f h ≤ min (rMassWeak P h) (lMassWeak P h) / (n : ℝ))
    (a : NeWord n T → Word n T → ℝ)
    (ha_nonneg : ∀ h s, 0 ≤ a h s)
    (ha_supp : ∀ h s, ¬ hasWeakLeft h s → a h s = 0)
    (ha_sum : ∀ h, ∑ s : Word n T, a h s = f h)
    (ha_cap : ∀ (s : Word n T) (c : Fin n),
      ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c), a h s ≤
        (B : ℝ) * (n : ℝ) * P.prob s)
    (u v j : ℕ) :
    let K := 2 ^ j * (B * n ^ 2)
    ∑ h ∈ Finset.univ.filter (fun h : NeWord n T =>
        lastAgePair h.1 = (u, v) ∧
        K ≤ tailRunLen (ageFilter u v h.1) ∧
        tailRunLen (ageFilter u v h.1) < 2 * K), f h ≤
      (B : ℝ) ^ (1 - E) *
        (∑ w : Word n T, P.prob w * ((ageFilter u v w.1).length : ℝ)) ^ E *
        ((2 : ℝ) ^ (-(E - 1 / 2))) ^ j := by
  intro K
  set M : ℕ := B * n ^ 2
  set up : ℝ := ∑ w : Word n T, P.prob w * ((ageFilter u v w.1).length : ℝ)
  have hM_pos : 1 ≤ M := Nat.mul_pos hB (by nlinarith)
  have hK_pos : 1 ≤ K := Nat.mul_pos (Nat.one_le_two_pow) hM_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hup_nonneg : 0 ≤ up :=
    Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (Nat.cast_nonneg _)
  let φ : Word n T → Word n T := fun w =>
    ⟨emitRankK K (ageFilter u v w.1),
      (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans w.2)⟩
  let Q : WordLaw n T := pushforwardLaw φ P
  let H_K := Finset.univ.filter (fun h : NeWord n T =>
    lastAgePair h.1 = (u, v) ∧
    K ≤ tailRunLen (ageFilter u v h.1) ∧
    tailRunLen (ageFilter u v h.1) < 2 * K)
  have hmap_ne : ∀ h ∈ H_K, 1 ≤ (emitRankK K (ageFilter u v h.1)).length ∧
      (emitRankK K (ageFilter u v h.1)).length ≤ T := by
    intro h hh
    have hm := (Finset.mem_filter.mp hh).2
    have hh_ne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
    have hap : ageFilterPred u v h.1 = true := by simp [ageFilterPred, hm.1]
    have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hh_ne hap
    rcases emitRankK_ne_nil_and_getLast hK_pos (ageFilter u v h.1) hfh_ne hm.2.1 with ⟨hne_e, _⟩
    exact ⟨List.length_pos_of_ne_nil hne_e,
      (prefFilter_length_le _ _).trans ((ageFilter_length_le _ _ _).trans h.2.2)⟩
  let mkG : NeWord n T → NeWord n T := fun h =>
    if hm : h ∈ H_K then ⟨emitRankK K (ageFilter u v h.1), hmap_ne h hm⟩ else h
  have hpart_g :
      ∑ h ∈ H_K, f h =
        ∑ g : NeWord n T, ∑ h ∈ H_K.filter (fun h => emitRankK K (ageFilter u v h.1) = g.1), f h := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := H_K) (t := Finset.univ) (g := mkG) (f := f)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hh, heq⟩
      refine ⟨hh, ?_⟩
      simp only [mkG, hh, ↓reduceDIte] at heq
      exact congrArg Subtype.val heq
    · rintro ⟨hh, heq⟩
      refine ⟨hh, ?_⟩
      simp only [mkG, hh, ↓reduceDIte]
      exact Subtype.ext heq
  -- Bound each group `F_g` by `√(B * K) * √(rMass Q g * lMass Q g)`
  have hgroup_g : ∀ g : NeWord n T,
      ∑ h ∈ H_K.filter (fun h => emitRankK K (ageFilter u v h.1) = g.1), f h ≤
        Real.sqrt ((B : ℝ) * (K : ℝ)) * Real.sqrt (rMass Q g * lMass Q g) := by
    intro g
    let S_g := H_K.filter (fun h => emitRankK K (ageFilter u v h.1) = g.1)
    set F_g : ℝ := ∑ h ∈ S_g, f h
    have hFg_nonneg : 0 ≤ F_g := Finset.sum_nonneg fun h _ => hf_nonneg h
    -- Bound 1: `n * F_g ≤ K * rMass Q g`
    have hBound1 : (n : ℝ) * F_g ≤ (K : ℝ) * rMass Q g := by
      have h1 : (n : ℝ) * F_g ≤ ∑ h ∈ S_g, rMassWeak P h := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ => ?_
        have hle := (le_div_iff₀' hn_pos).mp (hf_le h)
        exact hle.trans (min_le_left _ _)
      have h2 : ∑ h ∈ S_g, rMassWeak P h =
          ∑ w : Word n T, P.prob w * ((S_g.filter (fun h => hasWeakRight h w)).card : ℝ) := by
        unfold rMassWeak
        calc
          ∑ h ∈ S_g, ∑ w ∈ Finset.univ.filter (fun w => hasWeakRight h w), P.prob w
              = ∑ h ∈ S_g, ∑ w : Word n T, (if hasWeakRight h w then P.prob w else 0) := by
                refine Finset.sum_congr rfl fun h _ => ?_
                rw [Finset.sum_filter]
          _ = ∑ w : Word n T, ∑ h ∈ S_g, (if hasWeakRight h w then P.prob w else 0) :=
                Finset.sum_comm
          _ = ∑ w : Word n T, P.prob w * ((S_g.filter (fun h => hasWeakRight h w)).card : ℝ) := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h3 : ∑ w : Word n T, P.prob w * ((S_g.filter (fun h => hasWeakRight h w)).card : ℝ) ≤
          (K : ℝ) * rMass Q g := by
        rw [rMass_pushforwardLaw, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hsr : hasStrictRight g (φ w)
        · simp only [hsr, ↓reduceIte]
          rw [mul_comm (K : ℝ) (P.prob w)]
          refine mul_le_mul_of_nonneg_left ?_ (P.nonneg w)
          rw [Nat.cast_le]
          refine (Finset.card_le_card ?_).trans (emitRankK_card_prefixes_le u v K hK_pos g w)
          intro h hh
          have m1 := Finset.mem_filter.mp hh
          have m2 := Finset.mem_filter.mp m1.1
          have m3 := (Finset.mem_filter.mp m2.1).2
          have hpref : h.1 <+: w.1 := by rcases m1.2 with ⟨s, hs, _⟩; exact ⟨s, hs.symm⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m3.1, m3.2.1, m3.2.2, m2.2, hpref⟩
        · simp only [hsr, ↓reduceIte]
          have hemp : S_g.filter (fun h => hasWeakRight h w) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro h hh
            have m1 := Finset.mem_filter.mp hh
            have m2 := Finset.mem_filter.mp m1.1
            have m3 := (Finset.mem_filter.mp m2.1).2
            exact hsr ((emitRankK_weak_to_strict u v K hK_pos h w g m3.1 m3.2.1 m2.2).1 m1.2)
          simp [hemp]
      exact h1.trans (h2.trans_le h3)
    -- Bound 2: `F_g ≤ B * n * lMass Q g`
    have hBound2 : F_g ≤ (B : ℝ) * (n : ℝ) * lMass Q g := by
      have h1 : F_g = ∑ s : Word n T, ∑ h ∈ S_g, a h s := by
        calc
          F_g = ∑ h ∈ S_g, ∑ s : Word n T, a h s :=
                Finset.sum_congr rfl fun h _ => (ha_sum h).symm
          _ = ∑ s : Word n T, ∑ h ∈ S_g, a h s := Finset.sum_comm
      rw [h1, lMass_pushforwardLaw, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hsl : hasStrictLeft g (φ s)
      · simp only [hsl, ↓reduceIte]
        have hsub : S_g ⊆ Finset.univ.filter (fun h : NeWord n T => lastSym h = lastSym g) := by
          intro h hh
          have m2 := Finset.mem_filter.mp hh
          have m3 := (Finset.mem_filter.mp m2.1).2
          have hh_ne : h.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
          have hap : ageFilterPred u v h.1 = true := by simp [ageFilterPred, m3.1]
          have hfh_ne : ageFilter u v h.1 ≠ [] := prefFilter_ne_nil_of_pred_true _ hh_ne hap
          have hfh_last : (ageFilter u v h.1).getLast hfh_ne = lastSym h :=
            prefFilter_getLast_of_pred_true _ hh_ne hap
          rcases emitRankK_ne_nil_and_getLast hK_pos (ageFilter u v h.1) hfh_ne m3.2.1 with ⟨hne_e, hlast_e⟩
          have hglast : lastSym g = lastSym h := by
            change g.1.getLast _ = lastSym h
            have h2 : g.1.getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one g.2.1)) =
                (emitRankK K (ageFilter u v h.1)).getLast hne_e := by
              congr 1; exact m2.2.symm
            exact h2.trans (hlast_e.trans hfh_last)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hglast.symm⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => ha_nonneg h s)).trans
          (ha_cap s (lastSym g))
      · simp only [hsl, ↓reduceIte]
        have hzero : ∑ h ∈ S_g, a h s = 0 := by
          refine Finset.sum_eq_zero fun h hh => ha_supp h s fun hwl => ?_
          have m2 := Finset.mem_filter.mp hh
          have m3 := (Finset.mem_filter.mp m2.1).2
          exact hsl ((emitRankK_weak_to_strict u v K hK_pos h s g m3.1 m3.2.1 m2.2).2 hwl)
        rw [hzero]
    -- Multiply Bound 1 and Bound 2
    have hF1 : F_g ≤ ((K : ℝ) / (n : ℝ)) * rMass Q g := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hn_pos]
      exact hBound1
    have hsq : F_g ^ 2 ≤ ((B : ℝ) * (K : ℝ)) * (rMass Q g * lMass Q g) := by
      have hprod := mul_le_mul hF1 hBound2 hFg_nonneg
        (mul_nonneg (div_nonneg (le_of_lt hK_rpos) (le_of_lt hn_pos)) (rMass_nonneg Q g))
      calc
        F_g ^ 2 = F_g * F_g := sq F_g
        _ ≤ ((K : ℝ) / (n : ℝ) * rMass Q g) * ((B : ℝ) * (n : ℝ) * lMass Q g) := hprod
        _ = ((B : ℝ) * (K : ℝ)) * (rMass Q g * lMass Q g) := by
              field_simp [ne_of_gt hn_pos]
    rw [← Real.sqrt_mul (mul_nonneg (le_of_lt hB_pos) (le_of_lt hK_rpos))]
    rw [← Real.sqrt_sq hFg_nonneg]
    exact Real.sqrt_le_sqrt hsq
  -- Expected output length bound `meanLen Q ≤ up / K`
  have hmean_Q : meanLen Q ≤ up / (K : ℝ) := by
    rw [le_div_iff₀' hK_rpos, meanLen_pushforwardLaw, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hle := emitRankK_length_bound hK_pos (ageFilter u v w.1)
    have hcast : (K : ℝ) * ((emitRankK K (ageFilter u v w.1)).length : ℝ) ≤
        ((ageFilter u v w.1).length : ℝ) := by exact_mod_cast hle
    calc
      (K : ℝ) * (P.prob w * ((φ w).1.length : ℝ))
          = P.prob w * ((K : ℝ) * ((emitRankK K (ageFilter u v w.1)).length : ℝ)) := by
            simp only [φ]; ring
      _ ≤ P.prob w * ((ageFilter u v w.1).length : ℝ) :=
            mul_le_mul_of_nonneg_left hcast (P.nonneg w)
  -- Sum over `g`, apply `hG`, and simplify exponents
  calc
    ∑ h ∈ H_K, f h
        = ∑ g : NeWord n T, ∑ h ∈ H_K.filter (fun h => emitRankK K (ageFilter u v h.1) = g.1), f h := hpart_g
    _ ≤ ∑ g : NeWord n T, Real.sqrt ((B : ℝ) * (K : ℝ)) * Real.sqrt (rMass Q g * lMass Q g) :=
          Finset.sum_le_sum fun g _ => hgroup_g g
    _ = Real.sqrt ((B : ℝ) * (K : ℝ)) * geomCount Q := by rw [← Finset.mul_sum]; rfl
    _ ≤ Real.sqrt ((B : ℝ) * (K : ℝ)) * ((n : ℝ) ^ (2 * E - 1) * (meanLen Q) ^ E) :=
          mul_le_mul_of_nonneg_left (hG Q) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((B : ℝ) * (K : ℝ)) * ((n : ℝ) ^ (2 * E - 1) * (up / (K : ℝ)) ^ E) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hn_pos) _)
          exact Real.rpow_le_rpow (meanLen_nonneg Q) hmean_Q (le_of_lt hE0)
    _ = (B : ℝ) ^ (1 - E) * up ^ E * ((2 : ℝ) ^ (-(E - 1 / 2))) ^ j := by
          rw [Real.sqrt_eq_rpow,
              Real.mul_rpow (le_of_lt hB_pos) (le_of_lt hK_rpos),
              Real.div_rpow hup_nonneg (le_of_lt hK_rpos) E]
          have hK_div : (K : ℝ) ^ (1 / 2 : ℝ) * (up ^ E / (K : ℝ) ^ E) =
              up ^ E * (K : ℝ) ^ (1 / 2 - E) := by
            rw [mul_div_assoc', mul_comm ((K : ℝ) ^ (1 / 2 : ℝ)), mul_div_assoc,
                ← Real.rpow_sub hK_rpos]
          have hK_cast : (K : ℝ) = (2 : ℝ) ^ (j : ℝ) * ((B : ℝ) * (n : ℝ) ^ (2 : ℝ)) := by
            simp [K, Real.rpow_natCast]
          have hK_pow : (K : ℝ) ^ (1 / 2 - E) =
              ((2 : ℝ) ^ (-(E - 1 / 2))) ^ j * (B : ℝ) ^ (1 / 2 - E) * (n : ℝ) ^ (1 - 2 * E) := by
            rw [hK_cast,
                Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
                  (mul_nonneg (le_of_lt hB_pos) (Real.rpow_nonneg (le_of_lt hn_pos) 2)),
                Real.mul_rpow (le_of_lt hB_pos) (Real.rpow_nonneg (le_of_lt hn_pos) 2),
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                ← Real.rpow_mul (le_of_lt hn_pos)]
            have h2j : (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - E)) = ((2 : ℝ) ^ (-(E - 1 / 2))) ^ j := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(E - 1 / 2))) j,
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
              congr 1; ring
            have hn2 : (2 : ℝ) * (1 / 2 - E) = 1 - 2 * E := by ring
            rw [h2j, hn2, mul_assoc]
          calc
            (B : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) *
                ((n : ℝ) ^ (2 * E - 1) * (up ^ E / (K : ℝ) ^ E))
                = (B : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (2 * E - 1) *
                    ((K : ℝ) ^ (1 / 2 : ℝ) * (up ^ E / (K : ℝ) ^ E)) := by ring
            _ = (B : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (2 * E - 1) * (up ^ E * (K : ℝ) ^ (1 / 2 - E)) := by
                  rw [hK_div]
            _ = ((B : ℝ) ^ (1 / 2 : ℝ) * (B : ℝ) ^ (1 / 2 - E)) *
                  ((n : ℝ) ^ (2 * E - 1) * (n : ℝ) ^ (1 - 2 * E)) *
                  up ^ E * ((2 : ℝ) ^ (-(E - 1 / 2))) ^ j := by
                  rw [hK_pow]; ring
            _ = (B : ℝ) ^ (1 - E) * up ^ E * ((2 : ℝ) ^ (-(E - 1 / 2))) ^ j := by
                  rw [← Real.rpow_add hB_pos, ← Real.rpow_add hn_pos]
                  have hBe : (1 / 2 : ℝ) + (1 / 2 - E) = 1 - E := by ring
                  have hne : (2 * E - 1) + (1 - 2 * E) = 0 := by ring
                  rw [hBe, hne, Real.rpow_zero, mul_one]

/-- **Lemma 7 (`flow_bound_from_geom`)** (Section 4):
    Given any geometric-count exponent `E ∈ (13/25, 2/3]` and nonnegative prefix flow `f` with
    left-weak allocations `a` bounded by capacity `B * n * P(s)`,
    `∑ h, f h ≤ (1 + (1 - 2 ^ (-(E - 1/2)))⁻¹) * (B * (2 * (1 + Nat.log 2 T) - 1)) ^ (1 - E) * T ^ E`. -/
theorem flow_bound_from_geom {n T B : ℕ} {E : ℝ}
    (hn : 1 ≤ n) (_hT : 1 ≤ T) (hB : 1 ≤ B)
    (hE : (13 : ℝ) / 25 < E ∧ E ≤ 2 / 3)
    (hG : ∀ {m' : ℕ} (Q : WordLaw n m'),
      geomCount Q ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen Q) ^ E)
    (P : WordLaw n T)
    (f : NeWord n T → ℝ)
    (hf_nonneg : ∀ h, 0 ≤ f h)
    (hf_le : ∀ h, f h ≤ min (rMassWeak P h) (lMassWeak P h) / (n : ℝ))
    (a : NeWord n T → Word n T → ℝ)
    (ha_nonneg : ∀ h s, 0 ≤ a h s)
    (ha_supp : ∀ h s, ¬ hasWeakLeft h s → a h s = 0)
    (ha_sum : ∀ h, ∑ s : Word n T, a h s = f h)
    (ha_cap : ∀ (s : Word n T) (c : Fin n),
      ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c), a h s ≤
        (B : ℝ) * (n : ℝ) * P.prob s) :
    ∑ h : NeWord n T, f h ≤
      (1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
        ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E := by
  have hE0 : 0 < E := by linarith [hE.1]
  have hE1 : E < 1 := by linarith [hE.2]
  have hEhalf : 0 < E - 1 / 2 := by linarith [hE.1]
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  set M : ℕ := B * n ^ 2
  have hM_pos : 1 ≤ M := Nat.mul_pos hB (by nlinarith)
  set q : ℝ := (2 : ℝ) ^ (-(E - 1 / 2))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hq1 : q < 1 := by
    have : (2 : ℝ) ^ (-(E - 1 / 2)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa [q] using this
  let uOf : ℕ × ℕ → ℝ := fun p =>
    ∑ w : Word n T, P.prob w * ((ageFilter p.1 p.2 w.1).length : ℝ)
  -- Step 1: Partition all `h : NeWord n T` by `lastAgePair h.1 ∈ agePairs T`
  have hpart_p :
      ∑ h : NeWord n T, f h =
        ∑ p ∈ agePairs T, ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastAgePair h.1 = p), f h := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := agePairs T)
      (g := fun h : NeWord n T => lastAgePair h.1) (f := f)]
    intro h _
    exact lastAgePair_mem_agePairs h.1 h.2.2
  -- Step 2: For each pair `p`, partition into rank `< M` and dyadic bands `j ∈ range (Nat.log 2 T + 1)`
  have hbound_p : ∀ p ∈ agePairs T,
      ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastAgePair h.1 = p), f h ≤
        (1 + (1 - q)⁻¹) * (B : ℝ) ^ (1 - E) * (uOf p) ^ E := by
    intro p _
    let Hp := Finset.univ.filter (fun h : NeWord n T => lastAgePair h.1 = p)
    let Hp_lt := Hp.filter (fun h => tailRunLen (ageFilter p.1 p.2 h.1) < M)
    let Hp_ge := Hp.filter (fun h => ¬ tailRunLen (ageFilter p.1 p.2 h.1) < M)
    have hsplit : ∑ h ∈ Hp, f h = ∑ h ∈ Hp_lt, f h + ∑ h ∈ Hp_ge, f h :=
      (Finset.sum_filter_add_sum_filter_not Hp (fun h => tailRunLen (ageFilter p.1 p.2 h.1) < M) f).symm
    have hlt_bound : ∑ h ∈ Hp_lt, f h ≤ (B : ℝ) ^ (1 - E) * (uOf p) ^ E := by
      have heq : Hp_lt = Finset.univ.filter (fun h : NeWord n T =>
          lastAgePair h.1 = (p.1, p.2) ∧ tailRunLen (ageFilter p.1 p.2 h.1) < B * n ^ 2) := by
        ext h; simp [Hp_lt, Hp, M]
      rw [heq]
      exact flow_bound_rank_lt_M hn hB hE0 hE1 hG P f hf_nonneg hf_le p.1 p.2
    -- Partition `Hp_ge` by `j = Nat.log 2 (tailRunLen (ageFilter p.1 p.2 h.1) / M)`
    have hge_part :
        ∑ h ∈ Hp_ge, f h =
          ∑ j ∈ Finset.range (Nat.log 2 T + 1),
            ∑ h ∈ Hp_ge.filter (fun h => Nat.log 2 (tailRunLen (ageFilter p.1 p.2 h.1) / M) = j), f h := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Hp_ge) (t := Finset.range (Nat.log 2 T + 1))
        (g := fun h => Nat.log 2 (tailRunLen (ageFilter p.1 p.2 h.1) / M)) (f := f)]
      intro h hh
      rw [Finset.mem_range]
      have hle_T : tailRunLen (ageFilter p.1 p.2 h.1) ≤ T :=
        (tailRunLen_le_length _).trans ((ageFilter_length_le _ _ _).trans h.2.2)
      have hdiv_le : tailRunLen (ageFilter p.1 p.2 h.1) / M ≤ T :=
        (Nat.div_le_self _ _).trans hle_T
      exact Nat.lt_succ_of_le (Nat.log_mono_right hdiv_le)
    have hge_bound : ∑ h ∈ Hp_ge, f h ≤ (1 - q)⁻¹ * ((B : ℝ) ^ (1 - E) * (uOf p) ^ E) := by
      rw [hge_part]
      calc
        ∑ j ∈ Finset.range (Nat.log 2 T + 1),
            ∑ h ∈ Hp_ge.filter (fun h => Nat.log 2 (tailRunLen (ageFilter p.1 p.2 h.1) / M) = j), f h
            ≤ ∑ j ∈ Finset.range (Nat.log 2 T + 1),
                (B : ℝ) ^ (1 - E) * (uOf p) ^ E * q ^ j := by
              refine Finset.sum_le_sum fun j _ => ?_
              let K := 2 ^ j * M
              have hsub : Hp_ge.filter (fun h => Nat.log 2 (tailRunLen (ageFilter p.1 p.2 h.1) / M) = j) ⊆
                  Finset.univ.filter (fun h : NeWord n T =>
                    lastAgePair h.1 = (p.1, p.2) ∧
                    K ≤ tailRunLen (ageFilter p.1 p.2 h.1) ∧
                    tailRunLen (ageFilter p.1 p.2 h.1) < 2 * K) := by
                intro h hh
                have m1 := Finset.mem_filter.mp hh
                have m2 := Finset.mem_filter.mp m1.1
                have m3 := (Finset.mem_filter.mp m2.1).2
                have hr_ge : M ≤ tailRunLen (ageFilter p.1 p.2 h.1) := Nat.le_of_not_lt m2.2
                have hq_pos : 1 ≤ tailRunLen (ageFilter p.1 p.2 h.1) / M :=
                  Nat.div_pos hr_ge (by omega)
                have hpow := pow_le_and_lt_of_log_eq hq_pos m1.2
                have hK_le : K ≤ tailRunLen (ageFilter p.1 p.2 h.1) := by
                  have := Nat.mul_le_mul_right M hpow.1
                  exact this.trans (Nat.div_mul_le_self _ _)
                have hK_lt : tailRunLen (ageFilter p.1 p.2 h.1) < 2 * K := by
                  have hdiv_lt : tailRunLen (ageFilter p.1 p.2 h.1) / M < 2 ^ (j + 1) := hpow.2
                  have hmod : tailRunLen (ageFilter p.1 p.2 h.1) < (tailRunLen (ageFilter p.1 p.2 h.1) / M + 1) * M := by
                    have hdm := Nat.div_add_mod (tailRunLen (ageFilter p.1 p.2 h.1)) M
                    have hmlt := Nat.mod_lt (tailRunLen (ageFilter p.1 p.2 h.1)) (by omega : 0 < M)
                    nlinarith
                  have hmul_le : (tailRunLen (ageFilter p.1 p.2 h.1) / M + 1) * M ≤ 2 ^ (j + 1) * M :=
                    Nat.mul_le_mul_right M hdiv_lt
                  have h2K : 2 ^ (j + 1) * M = 2 * K := by
                    simp only [K, pow_succ]; ring
                  omega
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using m3, hK_le, hK_lt⟩
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hf_nonneg h)).trans
                (flow_bound_rank_band hn hB hE0 hG P f hf_nonneg hf_le a ha_nonneg ha_supp ha_sum ha_cap p.1 p.2 j)
        _ = ((B : ℝ) ^ (1 - E) * (uOf p) ^ E) * ∑ j ∈ Finset.range (Nat.log 2 T + 1), q ^ j :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ ((B : ℝ) ^ (1 - E) * (uOf p) ^ E) * (1 - q)⁻¹ := by
              refine mul_le_mul_of_nonneg_left (geom_sum_le_inv hq0 hq1 _) ?_
              exact mul_nonneg (Real.rpow_nonneg (le_of_lt hB_pos) _)
                (Real.rpow_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (Nat.cast_nonneg _)) _)
        _ = (1 - q)⁻¹ * ((B : ℝ) ^ (1 - E) * (uOf p) ^ E) := mul_comm _ _
    linarith [hsplit, hlt_bound, hge_bound]
  -- Step 3: Sum `uOf p` over `p ∈ agePairs T` is `meanLen P ≤ T`
  have hsum_u : ∑ p ∈ agePairs T, uOf p ≤ (T : ℝ) := by
    calc
      ∑ p ∈ agePairs T, uOf p
          = ∑ w : Word n T, P.prob w * ∑ p ∈ agePairs T, ((ageFilter p.1 p.2 w.1).length : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ = meanLen P := by
            unfold meanLen
            refine Finset.sum_congr rfl fun w _ => ?_
            congr 1
            rw [← Nat.cast_sum, sum_ageFilter_length w.1 w.2]
      _ ≤ (T : ℝ) := meanLen_le_bound P
  -- Step 4: Combine via concavity over `agePairs T`
  have hC_nonneg : 0 ≤ 1 + (1 - q)⁻¹ := by
    have : 0 < 1 - q := by linarith
    positivity
  have hcard_real : ((agePairs T).card : ℝ) = (2 * (1 + Nat.log 2 T) - 1 : ℝ) := by
    rw [card_agePairs]
    have hge1 : 1 ≤ 2 * (1 + Nat.log 2 T) := by omega
    rw [Nat.cast_sub hge1]
    push_cast
    ring
  calc
    ∑ h : NeWord n T, f h
        = ∑ p ∈ agePairs T, ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastAgePair h.1 = p), f h := hpart_p
    _ ≤ ∑ p ∈ agePairs T, (1 + (1 - q)⁻¹) * (B : ℝ) ^ (1 - E) * (uOf p) ^ E :=
          Finset.sum_le_sum hbound_p
    _ = (1 + (1 - q)⁻¹) * (B : ℝ) ^ (1 - E) * ∑ p ∈ agePairs T, (uOf p) ^ E :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + (1 - q)⁻¹) * (B : ℝ) ^ (1 - E) *
          (((agePairs T).card : ℝ) ^ (1 - E) * (∑ p ∈ agePairs T, uOf p) ^ E) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg hC_nonneg (Real.rpow_nonneg (le_of_lt hB_pos) _))
          exact sum_rpow_le_card_rpow_mul_sum_rpow (agePairs T) uOf
            (fun p _ => Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (Nat.cast_nonneg _))
            hE0 hE1
    _ ≤ (1 + (1 - q)⁻¹) * (B : ℝ) ^ (1 - E) *
          (((agePairs T).card : ℝ) ^ (1 - E) * (T : ℝ) ^ E) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg hC_nonneg (Real.rpow_nonneg (le_of_lt hB_pos) _))
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          exact Real.rpow_le_rpow
            (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (Nat.cast_nonneg _))
            hsum_u (le_of_lt hE0)
    _ = (1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
          ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E := by
          rw [hcard_real]
          have h2D_nonneg : (0 : ℝ) ≤ (2 * (1 + Nat.log 2 T) - 1 : ℝ) := by
            have : (0 : ℝ) ≤ (Nat.log 2 T : ℝ) := Nat.cast_nonneg _
            linarith
          rw [Real.mul_rpow (le_of_lt hB_pos) h2D_nonneg]
          ring

/-- Reflected Lemma 7 (`flow_bound_from_geom_right`): same bound when allocations `a` are supported
    on right extensions `hasWeakRight h s`. -/
theorem flow_bound_from_geom_right {n T B : ℕ} {E : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hB : 1 ≤ B)
    (hE : (13 : ℝ) / 25 < E ∧ E ≤ 2 / 3)
    (hG : ∀ {m' : ℕ} (Q : WordLaw n m'),
      geomCount Q ≤ (n : ℝ) ^ (2 * E - 1) * (meanLen Q) ^ E)
    (P : WordLaw n T)
    (f : NeWord n T → ℝ)
    (hf_nonneg : ∀ h, 0 ≤ f h)
    (hf_le : ∀ h, f h ≤ min (rMassWeak P h) (lMassWeak P h) / (n : ℝ))
    (a : NeWord n T → Word n T → ℝ)
    (ha_nonneg : ∀ h s, 0 ≤ a h s)
    (ha_supp : ∀ h s, ¬ hasWeakRight h s → a h s = 0)
    (ha_sum : ∀ h, ∑ s : Word n T, a h s = f h)
    (ha_cap : ∀ (s : Word n T) (c : Fin n),
      ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c), a h s ≤
        (B : ℝ) * (n : ℝ) * P.prob s) :
    ∑ h : NeWord n T, f h ≤
      (1 + (1 - (2 : ℝ) ^ (-(E - 1 / 2)))⁻¹) *
        ((B : ℝ) * (2 * (1 + Nat.log 2 T) - 1 : ℝ)) ^ (1 - E) * (T : ℝ) ^ E := by
  let reflNe : NeWord n T ≃ NeWord n T :=
    { toFun := fun h => ⟨h.1.map Fin.rev, by simpa using h.2.1, by simpa using h.2.2⟩
      invFun := fun h => ⟨h.1.map Fin.rev, by simpa using h.2.1, by simpa using h.2.2⟩
      left_inv := fun ⟨w, _, _⟩ => by ext; simp [List.map_map]
      right_inv := fun ⟨w, _, _⟩ => by ext; simp [List.map_map] }
  let reflW : Word n T ≃ Word n T :=
    { toFun := reflectWord
      invFun := reflectWord
      left_inv := fun ⟨w, _⟩ => by ext; simp [reflectWord, List.map_map]
      right_inv := fun ⟨w, _⟩ => by ext; simp [reflectWord, List.map_map] }
  have hlast_refl : ∀ h : NeWord n T, lastSym (reflNe h) = (lastSym h).rev := by
    intro h
    simp [lastSym, reflNe, List.getLast_map]
  have hrev_comp : (Fin.rev (n := n)) ∘ Fin.rev = id := funext Fin.rev_rev
  have hweak_swap : ∀ (h : NeWord n T) (w : Word n T),
      hasWeakLeft h w ↔ hasWeakRight (reflNe h) (reflW w) := by
    intro h w
    constructor
    · rintro ⟨s, hw, hle⟩
      refine ⟨s.map Fin.rev, ?_, ?_⟩
      · simp [reflW, reflectWord, reflNe, hw, List.map_append]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [hlast_refl]
        exact Fin.rev_le_rev.mpr (hle y hy)
    · rintro ⟨s, hw, hge⟩
      refine ⟨s.map Fin.rev, ?_, ?_⟩
      · have h1 := congrArg (List.map Fin.rev) hw
        simpa [reflW, reflectWord, reflNe, List.map_append, List.map_map, hrev_comp] using h1
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        have hy' := hge y hy
        rw [hlast_refl] at hy'
        rw [← Fin.rev_rev y] at hy'
        exact Fin.rev_le_rev.mp hy'
  have hreflNe_invol : ∀ h, reflNe (reflNe h) = h := reflNe.left_inv
  have hreflW_invol : ∀ w, reflW (reflW w) = w := reflW.left_inv
  have hweak_swap_R : ∀ (h : NeWord n T) (w : Word n T),
      hasWeakRight h w ↔ hasWeakLeft (reflNe h) (reflW w) := by
    intro h w
    have h1 := (hweak_swap (reflNe h) (reflW w)).symm
    rwa [hreflNe_invol h, hreflW_invol w] at h1
  have hrMass_refl : ∀ h : NeWord n T, rMassWeak (reflectLaw P) h = lMassWeak P (reflNe h) := by
    intro h
    unfold rMassWeak lMassWeak reflectLaw
    dsimp only
    refine Finset.sum_bij (fun w _ => reflW w) ?_ ?_ ?_ ?_
    · intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (hweak_swap_R h w).mp (Finset.mem_filter.mp hw).2
    · intro w₁ _ w₂ _ heq; exact reflW.injective heq
    · intro w hw
      refine ⟨reflW w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hreflW_invol w⟩
      have h1 : hasWeakLeft (reflNe h) (reflW (reflW w)) := by
        rw [hreflW_invol w]
        exact (Finset.mem_filter.mp hw).2
      exact (hweak_swap_R h (reflW w)).mpr h1
    · intro _ _; rfl
  have hlMass_refl : ∀ h : NeWord n T, lMassWeak (reflectLaw P) h = rMassWeak P (reflNe h) := by
    intro h
    unfold rMassWeak lMassWeak reflectLaw
    dsimp only
    refine Finset.sum_bij (fun w _ => reflW w) ?_ ?_ ?_ ?_
    · intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (hweak_swap h w).mp (Finset.mem_filter.mp hw).2
    · intro w₁ _ w₂ _ heq; exact reflW.injective heq
    · intro w hw
      refine ⟨reflW w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hreflW_invol w⟩
      have h1 : hasWeakRight (reflNe h) (reflW (reflW w)) := by
        rw [hreflW_invol w]
        exact (Finset.mem_filter.mp hw).2
      exact (hweak_swap h (reflW w)).mpr h1
    · intro _ _; rfl
  let f' : NeWord n T → ℝ := fun h => f (reflNe h)
  let a' : NeWord n T → Word n T → ℝ := fun h s => a (reflNe h) (reflW s)
  have hsum_eq : ∑ h : NeWord n T, f h = ∑ h : NeWord n T, f' h :=
    (Equiv.sum_comp reflNe f).symm
  rw [hsum_eq]
  refine flow_bound_from_geom hn hT hB hE hG (reflectLaw P) f'
    (fun h => hf_nonneg (reflNe h)) ?_ a'
    (fun h s => ha_nonneg (reflNe h) (reflW s)) ?_ ?_ ?_
  · intro h
    rw [hrMass_refl, hlMass_refl, min_comm]
    exact hf_le (reflNe h)
  · intro h s hnot
    refine ha_supp (reflNe h) (reflW s) fun hwr => hnot ((hweak_swap h s).mpr hwr)
  · intro h
    exact (Equiv.sum_comp reflW (fun s => a (reflNe h) s)).trans (ha_sum (reflNe h))
  · intro s c
    have hbij :
        ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c), a' h s =
          ∑ h ∈ Finset.univ.filter (fun h : NeWord n T => lastSym h = c.rev), a h (reflW s) := by
      refine Finset.sum_bij (fun h _ => reflNe h) ?_ ?_ ?_ ?_
      · intro h hh
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hlast_refl, (Finset.mem_filter.mp hh).2]
      · intro h₁ _ h₂ _ heq; exact reflNe.injective heq
      · intro h hh
        refine ⟨reflNe h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, reflNe.right_inv h⟩
        have h1 := (Finset.mem_filter.mp hh).2
        rw [hlast_refl, h1, Fin.rev_rev]
      · intro _ _; rfl
    rw [hbij]
    exact ha_cap (reflW s) c.rev

end CalibLean
