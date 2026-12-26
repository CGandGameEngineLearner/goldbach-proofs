import Mathlib

namespace Conjectures.SampleCompression.PentagonProperRateAux

open scoped BigOperators
open Finset Filter Topology

/-- The 10 concepts of the pentagon class on `Fin 5`. -/
def row (i : Fin 10) (x : Fin 5) : Bool :=
  Nat.testBit (![3,6,11,12,13,17,21,22,24,26] i : ℕ) x.val

def HSet : Set (Fin 5 → Bool) := Set.range row

/-- Proper/improper sample compression budget predicate (matches target). -/
def budget (X : Type) (H : Set (X → Bool)) (p : Bool) (n k : ℕ) : Prop :=
  ∃ D : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool,
    (p = true → ∀ T, ∀ i, (fun x => D T (i,x)) ∈ H) ∧
    ∀ S : Finset ((Fin n × X) × Bool),
      (∃ h : Fin n → X → Bool, (∀ i, h i ∈ H) ∧
        ∀ i x b, ((i,x),b) ∈ S → h i x = b) →
      ∃ T : Finset ((Fin n × X) × Bool), T ⊆ S ∧ T.card ≤ k ∧
        ∀ y b, (y,b) ∈ S → D T y = b

def optimal (X : Type) (H : Set (X → Bool)) (p : Bool) (k : ℕ → ℕ) : Prop :=
  ∀ n, budget X H p n (k n) ∧ ∀ a, budget X H p n a → k n ≤ a

/-! ## Part 0: Structural depth-8 binary-tree `decide` helpers (zero `maxRecDepth`) -/

def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, P => P lo
  | d + 1, lo, P => allPow2 d lo P && allPow2 d (lo + 2 ^ d) P

lemma allPow2_spec (d : ℕ) : ∀ (lo : ℕ) (P : ℕ → Bool),
    allPow2 d lo P = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → P k = true := by
  induction d with
  | zero =>
    intro lo P hall k hlo hhi
    have hk : k = lo := by omega
    subst hk; exact hall
  | succ d ih =>
    intro lo P hall k hlo hhi
    simp only [allPow2, Bool.and_eq_true] at hall
    rw [Nat.pow_succ] at hhi
    by_cases hlt : k < lo + 2 ^ d
    · exact ih lo P hall.1 k hlo hlt
    · exact ih (lo + 2 ^ d) P hall.2 k (by omega) (by omega)

def sumPow2 : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, lo, f => f lo
  | d + 1, lo, f => sumPow2 d lo f + sumPow2 d (lo + 2 ^ d) f

lemma sumPow2_eq_Ico (d : ℕ) : ∀ (lo : ℕ) (f : ℕ → ℕ),
    sumPow2 d lo f = ∑ k ∈ Finset.Ico lo (lo + 2 ^ d), f k := by
  induction d with
  | zero =>
    intro lo f
    simp [sumPow2]
  | succ d ih =>
    intro lo f
    simp only [sumPow2, ih]
    have hmid : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
    rw [Finset.sum_Ico_consecutive f (Nat.le_add_right lo (2 ^ d))
      (Nat.le_add_right (lo + 2 ^ d) (2 ^ d)), hmid]

lemma sumPow2_eq_fin {d N : ℕ} (hN : N ≤ 2 ^ d) (f : Fin N → ℕ) :
    sumPow2 d 0 (fun k => if h : k < N then f ⟨k, h⟩ else 0) = ∑ x : Fin N, f x := by
  rw [sumPow2_eq_Ico, zero_add, Nat.Ico_zero_eq_range]
  have hsub : (∑ k ∈ Finset.range (2 ^ d), if h : k < N then f ⟨k, h⟩ else 0) =
      ∑ k ∈ Finset.range N, if h : k < N then f ⟨k, h⟩ else 0 := by
    symm
    apply Finset.sum_subset (Finset.range_mono hN)
    intro k _ hk
    rw [Finset.mem_range] at hk
    exact dite_eq_right_iff.mpr fun h => absurd h hk
  rw [hsub]
  symm
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr x.isLt
  · intro x₁ _ x₂ _ h; exact Fin.ext h
  · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
  · intro x _; simp [x.isLt]

lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

/-! ## Part 1: Fekete subadditivity and existence of optimal `k` and limit `r` -/

lemma card_le_five_mul {n : ℕ} {S : Finset ((Fin n × Fin 5) × Bool)}
    (hS : ∃ h : Fin n → Fin 5 → Bool, (∀ i, h i ∈ HSet) ∧
      ∀ i x b, ((i,x),b) ∈ S → h i x = b) :
    S.card ≤ 5 * n := by
  classical
  rcases hS with ⟨h, _, hh⟩
  have hsub : S ⊆ Finset.univ.image (fun p : Fin n × Fin 5 => (p, h p.1 p.2)) := by
    intro q hq
    rcases q with ⟨⟨i, x⟩, b⟩
    refine Finset.mem_image.mpr ⟨(i, x), Finset.mem_univ _, ?_⟩
    simp [hh i x b hq]
  calc S.card
      ≤ (Finset.univ.image (fun p : Fin n × Fin 5 => (p, h p.1 p.2))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n × Fin 5)).card := Finset.card_image_le
    _ = 5 * n := by simp [Nat.mul_comm]

lemma budget_five_mul (n : ℕ) : budget (Fin 5) HSet true n (5 * n) := by
  classical
  let RealP (T : Finset ((Fin n × Fin 5) × Bool)) : Prop :=
    ∃ f : Fin n → Fin 5 → Bool, (∀ i, f i ∈ HSet) ∧
      ∀ i x b, ((i,x),b) ∈ T → f i x = b
  let D : Finset ((Fin n × Fin 5) × Bool) → (Fin n × Fin 5) → Bool := fun T p =>
    if h : RealP T then h.choose p.1 p.2 else row 0 p.2
  refine ⟨D, ?_, ?_⟩
  · intro _ T i
    by_cases h : RealP T
    · have hfun : (fun x => D T (i, x)) = h.choose i := by
        funext x; simp only [D, h, ↓reduceDIte]
      rw [hfun]
      exact h.choose_spec.1 i
    · have hfun : (fun x => D T (i, x)) = row 0 := by
        funext x; simp only [D, h, ↓reduceDIte]
      rw [hfun]
      exact ⟨0, rfl⟩
  · intro S hS
    have hS' : RealP S := hS
    refine ⟨S, Subset.rfl, card_le_five_mul hS, ?_⟩
    intro y b hy
    rcases y with ⟨i, x⟩
    change (if h : RealP S then h.choose i x else row 0 x) = b
    simp only [hS', ↓reduceDIte]
    exact hS'.choose_spec.2 i x b hy

noncomputable def kOpt (n : ℕ) : ℕ := by
  classical
  exact Nat.find ⟨5 * n, budget_five_mul n⟩

lemma kOpt_optimal : optimal (Fin 5) HSet true kOpt := by
  classical
  intro n
  exact ⟨Nat.find_spec ⟨5 * n, budget_five_mul n⟩, fun a ha => Nat.find_min' _ ha⟩

lemma budget_add {m n km kn : ℕ}
    (hm : budget (Fin 5) HSet true m km)
    (hn : budget (Fin 5) HSet true n kn) :
    budget (Fin 5) HSet true (m + n) (km + kn) := by
  classical
  rcases hm with ⟨Dm, hDm_prop, hDm_cov⟩
  rcases hn with ⟨Dn, hDn_prop, hDn_cov⟩
  let e := finSumFinEquiv (m := m) (n := n)
  let projL (T : Finset ((Fin (m + n) × Fin 5) × Bool)) :
      Finset ((Fin m × Fin 5) × Bool) :=
    T.biUnion fun q => match e.symm q.1.1 with
      | Sum.inl i => {((i, q.1.2), q.2)}
      | Sum.inr _ => ∅
  let projR (T : Finset ((Fin (m + n) × Fin 5) × Bool)) :
      Finset ((Fin n × Fin 5) × Bool) :=
    T.biUnion fun q => match e.symm q.1.1 with
      | Sum.inl _ => ∅
      | Sum.inr j => {((j, q.1.2), q.2)}
  let D : Finset ((Fin (m + n) × Fin 5) × Bool) → (Fin (m + n) × Fin 5) → Bool :=
    fun T p => match e.symm p.1 with
      | Sum.inl i => Dm (projL T) (i, p.2)
      | Sum.inr j => Dn (projR T) (j, p.2)
  have hmemL : ∀ {T i x b}, ((i, x), b) ∈ projL T ↔ ((e (Sum.inl i), x), b) ∈ T := by
    intro T i x b
    simp only [projL, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨⟨u, x'⟩, b'⟩, hq, hmem⟩
      cases hcase : e.symm u with
      | inl i' =>
        rw [hcase] at hmem
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨rfl, rfl⟩, rfl⟩
        have hu : e (Sum.inl i) = u := by
          simpa using congrArg e hcase.symm
        simpa [hu] using hq
      | inr j' =>
        rw [hcase] at hmem; simp at hmem
    · intro hq
      refine ⟨((e (Sum.inl i), x), b), hq, ?_⟩
      simp
  have hmemR : ∀ {T j x b}, ((j, x), b) ∈ projR T ↔ ((e (Sum.inr j), x), b) ∈ T := by
    intro T j x b
    simp only [projR, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨⟨u, x'⟩, b'⟩, hq, hmem⟩
      cases hcase : e.symm u with
      | inl i' =>
        rw [hcase] at hmem; simp at hmem
      | inr j' =>
        rw [hcase] at hmem
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨rfl, rfl⟩, rfl⟩
        have hu : e (Sum.inr j) = u := by
          simpa using congrArg e hcase.symm
        simpa [hu] using hq
    · intro hq
      refine ⟨((e (Sum.inr j), x), b), hq, ?_⟩
      simp
  refine ⟨D, ?_, ?_⟩
  · intro _ T u
    cases hcase : e.symm u with
    | inl i =>
      have hfun : (fun x => D T (u, x)) = (fun x => Dm (projL T) (i, x)) := by
        funext x; simp [D, hcase]
      rw [hfun]; exact hDm_prop rfl (projL T) i
    | inr j =>
      have hfun : (fun x => D T (u, x)) = (fun x => Dn (projR T) (j, x)) := by
        funext x; simp [D, hcase]
      rw [hfun]; exact hDn_prop rfl (projR T) j
  · intro S hS
    rcases hS with ⟨h, hhH, hhS⟩
    have hSL : ∃ hL : Fin m → Fin 5 → Bool, (∀ i, hL i ∈ HSet) ∧
        ∀ i x b, ((i, x), b) ∈ projL S → hL i x = b := by
      refine ⟨fun i => h (e (Sum.inl i)), fun i => hhH _, fun i x b hb => ?_⟩
      exact hhS _ _ _ (hmemL.mp hb)
    have hSR : ∃ hR : Fin n → Fin 5 → Bool, (∀ j, hR j ∈ HSet) ∧
        ∀ j x b, ((j, x), b) ∈ projR S → hR j x = b := by
      refine ⟨fun j => h (e (Sum.inr j)), fun j => hhH _, fun j x b hb => ?_⟩
      exact hhS _ _ _ (hmemR.mp hb)
    rcases hDm_cov (projL S) hSL with ⟨TL, hTL_sub, hTL_card, hTL_cov⟩
    rcases hDn_cov (projR S) hSR with ⟨TR, hTR_sub, hTR_card, hTR_cov⟩
    let injL (q : (Fin m × Fin 5) × Bool) : (Fin (m + n) × Fin 5) × Bool :=
      ((e (Sum.inl q.1.1), q.1.2), q.2)
    let injR (q : (Fin n × Fin 5) × Bool) : (Fin (m + n) × Fin 5) × Bool :=
      ((e (Sum.inr q.1.1), q.1.2), q.2)
    let T := TL.image injL ∪ TR.image injR
    have hprojL_T : projL T = TL := by
      ext ⟨⟨i, x⟩, b⟩
      rw [hmemL]
      simp only [T, Finset.mem_union, Finset.mem_image, injL, injR, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨⟨i', x'⟩, b'⟩, hi', ⟨hi, rfl⟩, rfl⟩ | ⟨⟨⟨j', x'⟩, b'⟩, _, ⟨hj, _⟩, _⟩)
        · have : i' = i := by
            have := e.injective hi
            simpa using this
          subst this; exact hi'
        · have := e.injective hj
          simp at this
      · intro hi
        exact Or.inl ⟨((i, x), b), hi, ⟨rfl, rfl⟩, rfl⟩
    have hprojR_T : projR T = TR := by
      ext ⟨⟨j, x⟩, b⟩
      rw [hmemR]
      simp only [T, Finset.mem_union, Finset.mem_image, injL, injR, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨⟨i', x'⟩, b'⟩, _, ⟨hi, _⟩, _⟩ | ⟨⟨⟨j', x'⟩, b'⟩, hj', ⟨hj, rfl⟩, rfl⟩)
        · have := e.injective hi
          simp at this
        · have : j' = j := by
            have := e.injective hj
            simpa using this
          subst this; exact hj'
      · intro hj
        exact Or.inr ⟨((j, x), b), hj, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨T, ?_, ?_, ?_⟩
    · intro q hq
      simp only [T, Finset.mem_union, Finset.mem_image] at hq
      rcases hq with ⟨⟨⟨i, x⟩, b⟩, hi, rfl⟩ | ⟨⟨⟨j, x⟩, b⟩, hj, rfl⟩
      · exact hmemL.mp (hTL_sub hi)
      · exact hmemR.mp (hTR_sub hj)
    · have h1 : T.card ≤ (TL.image injL).card + (TR.image injR).card :=
        Finset.card_union_le _ _
      have h2 : (TL.image injL).card ≤ TL.card := Finset.card_image_le
      have h3 : (TR.image injR).card ≤ TR.card := Finset.card_image_le
      omega
    · intro y b hy
      rcases y with ⟨u, x⟩
      cases hcase : e.symm u with
      | inl i =>
        have hu : e (Sum.inl i) = u := by simpa using congrArg e hcase.symm
        have hmem : ((i, x), b) ∈ projL S := hmemL.mpr (by simpa [hu] using hy)
        simp only [D, hcase, hprojL_T]
        exact hTL_cov (i, x) b hmem
      | inr j =>
        have hu : e (Sum.inr j) = u := by simpa using congrArg e hcase.symm
        have hmem : ((j, x), b) ∈ projR S := hmemR.mpr (by simpa [hu] using hy)
        simp only [D, hcase, hprojR_T]
        exact hTR_cov (j, x) b hmem

lemma kOpt_subadditive : Subadditive (fun n => (kOpt n : ℝ)) := by
  intro m n
  have h : kOpt (m + n) ≤ kOpt m + kOpt n :=
    (kOpt_optimal (m + n)).2 _ (budget_add (kOpt_optimal m).1 (kOpt_optimal n).1)
  show (kOpt (m + n) : ℝ) ≤ (kOpt m : ℝ) + (kOpt n : ℝ)
  exact_mod_cast h

lemma kOpt_tendsto_lim :
    Filter.Tendsto (fun n : ℕ => (kOpt n : ℝ) / n) Filter.atTop (nhds kOpt_subadditive.lim) := by
  apply kOpt_subadditive.tendsto_lim
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  positivity

/-! ## Part 2: Base-3 encoding `Fin 243` for realizable single-coordinate samples -/

def digit3 (s : Fin 243) (x : Fin 5) : ℕ := (s.val / 3 ^ x.val) % 3

def card3 (s : Fin 243) : ℕ :=
  (Finset.univ.filter fun x : Fin 5 => digit3 s x ≠ 0).card

def card3Fast (t : Fin 243) : ℕ :=
  ((List.finRange 5).filter fun x : Fin 5 => decide (digit3 t x ≠ 0)).length

lemma card3Fast_eq (t : Fin 243) : card3Fast t = card3 t := by
  unfold card3Fast card3
  have hnodup : (List.finRange 5).Nodup := List.nodup_finRange 5
  have h1 : (Finset.univ.filter fun x : Fin 5 => digit3 t x ≠ 0) =
      ((List.finRange 5).filter fun x : Fin 5 => decide (digit3 t x ≠ 0)).toFinset := by
    ext x; simp
  rw [h1, List.toFinset_card_of_nodup (hnodup.filter _)]

lemma card3_zero : card3 0 = 0 := by decide

def sub3 (t s : Fin 243) : Bool :=
  (List.finRange 5).all fun x =>
    decide (digit3 t x = 0 ∨ digit3 t x = digit3 s x)

def compat3 (s : Fin 243) (h : Fin 10) : Bool :=
  (List.finRange 5).all fun x =>
    decide (digit3 s x = 0 ∨ digit3 s x = if row h x then 2 else 1)

def isReal3 (s : Fin 243) : Bool :=
  (List.finRange 10).any fun h => compat3 s h

def toFinset3 (s : Fin 243) : Finset (Fin 5 × Bool) :=
  Finset.univ.filter fun p : Fin 5 × Bool =>
    digit3 s p.1 = if p.2 then 2 else 1

def ofFinset3Val (S : Finset (Fin 5 × Bool)) : ℕ :=
  ∑ x : Fin 5, (if (x, true) ∈ S then 2 else if (x, false) ∈ S then 1 else 0) * 3 ^ x.val

lemma ofFinset3Val_lt (S : Finset (Fin 5 × Bool)) : ofFinset3Val S < 243 := by
  have hle : ofFinset3Val S ≤ ∑ x : Fin 5, 2 * 3 ^ x.val := by
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> omega
  have hsum : (∑ x : Fin 5, 2 * 3 ^ x.val) = 242 := by decide
  omega

def ofFinset3 (S : Finset (Fin 5 × Bool)) : Fin 243 :=
  ⟨ofFinset3Val S, ofFinset3Val_lt S⟩

lemma digit3_sum (f : Fin 5 → ℕ) (hf : ∀ x, f x < 3) (x : Fin 5) :
    ((∑ y : Fin 5, f y * 3 ^ y.val) / 3 ^ x.val) % 3 = f x := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4
  have hsum : (∑ y : Fin 5, f y * 3 ^ y.val) =
      f 0 + 3 * (f 1 + 3 * (f 2 + 3 * (f 3 + 3 * f 4))) := by
    rw [Fin.sum_univ_five]
    have v0 : (0 : Fin 5).val = 0 := rfl
    have v1 : (1 : Fin 5).val = 1 := rfl
    have v2 : (2 : Fin 5).val = 2 := rfl
    have v3 : (3 : Fin 5).val = 3 := rfl
    have v4 : (4 : Fin 5).val = 4 := rfl
    rw [v0, v1, v2, v3, v4]
    ring
  rw [hsum]
  fin_cases x <;> dsimp <;> omega

lemma digit3_ofFinset3 (S : Finset (Fin 5 × Bool)) (x : Fin 5) :
    digit3 (ofFinset3 S) x =
      if (x, true) ∈ S then 2 else if (x, false) ∈ S then 1 else 0 := by
  unfold digit3 ofFinset3 ofFinset3Val
  dsimp only
  apply digit3_sum
  intro y; split_ifs <;> omega

lemma toFinset3_ofFinset3 {S : Finset (Fin 5 × Bool)}
    (hcons : ∀ x, ¬((x, true) ∈ S ∧ (x, false) ∈ S)) :
    toFinset3 (ofFinset3 S) = S := by
  ext ⟨x, b⟩
  simp only [toFinset3, Finset.mem_filter, Finset.mem_univ, true_and, digit3_ofFinset3]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ht : (x, true) ∈ S
    · have hf : (x, false) ∉ S := fun h => hcons x ⟨ht, h⟩
      simp [ht, hf]
    · by_cases hf : (x, false) ∈ S <;> simp [ht, hf]
  · simp only [↓reduceIte]
    by_cases ht : (x, true) ∈ S
    · simp [ht]
    · by_cases hf : (x, false) ∈ S <;> simp [ht, hf]

lemma ofFinset3_toFinset3 (s : Fin 243) : ofFinset3 (toFinset3 s) = s := by
  apply Fin.ext
  have hlt : s.val < 243 := s.isLt
  have hdig : ∀ x : Fin 5,
      (if (x, true) ∈ toFinset3 s then 2 else if (x, false) ∈ toFinset3 s then 1 else 0) =
        digit3 s x := by
    intro x
    simp only [toFinset3, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
      Bool.false_eq_true]
    have hd : digit3 s x < 3 := Nat.mod_lt _ (by omega)
    split_ifs <;> omega
  show ofFinset3Val (toFinset3 s) = s.val
  unfold ofFinset3Val
  simp_rw [hdig]
  rw [Fin.sum_univ_five]
  unfold digit3
  have v0 : (0 : Fin 5).val = 0 := rfl
  have v1 : (1 : Fin 5).val = 1 := rfl
  have v2 : (2 : Fin 5).val = 2 := rfl
  have v3 : (3 : Fin 5).val = 3 := rfl
  have v4 : (4 : Fin 5).val = 4 := rfl
  rw [v0, v1, v2, v3, v4]
  omega

lemma card3_eq_toFinset3_card (s : Fin 243) : card3 s = (toFinset3 s).card := by
  unfold card3 toFinset3
  symm
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro ⟨x, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    cases b <;> simp_all
  · intro ⟨x₁, b₁⟩ h₁ ⟨x₂, b₂⟩ h₂ hxeq
    dsimp only at hxeq
    subst hxeq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    cases b₁ <;> cases b₂ <;> simp_all
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hd : digit3 s x < 3 := Nat.mod_lt _ (by omega)
    by_cases h2 : digit3 s x = 2
    · exact ⟨(x, true), by simp [h2], rfl⟩
    · have h1 : digit3 s x = 1 := by omega
      exact ⟨(x, false), by simp [h1], rfl⟩

lemma sub3_iff (t s : Fin 243) : sub3 t s = true ↔ toFinset3 t ⊆ toFinset3 s := by
  simp only [sub3, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    Finset.subset_iff, toFinset3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h ⟨x, b⟩ ht
    rcases h x with h0 | heq
    · cases b <;> simp_all
    · rw [← heq]; exact ht
  · intro h x
    have hd : digit3 t x < 3 := Nat.mod_lt _ (by omega)
    by_cases h0 : digit3 t x = 0
    · exact Or.inl h0
    · by_cases h2 : digit3 t x = 2
      · right; have := @h (x, true) (by simp [h2]); simpa [h2] using this.symm
      · have h1 : digit3 t x = 1 := by omega
        right; have := @h (x, false) (by simp [h1]); simpa [h1] using this.symm

lemma compat3_iff (s : Fin 243) (h : Fin 10) :
    compat3 s h = true ↔ ∀ x b, (x, b) ∈ toFinset3 s → row h x = b := by
  simp only [compat3, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    toFinset3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc x b hx
    rcases hc x with h0 | heq
    · cases b <;> simp_all
    · rw [hx] at heq
      cases b <;> cases hr : row h x <;> simp_all
  · intro hc x
    have hd : digit3 s x < 3 := Nat.mod_lt _ (by omega)
    by_cases h0 : digit3 s x = 0
    · exact Or.inl h0
    · by_cases h2 : digit3 s x = 2
      · right; have := hc x true (by simp [h2]); simp [h2, this]
      · have h1 : digit3 s x = 1 := by omega
        right; have := hc x false (by simp [h1]); simp [h1, this]

lemma isReal3_iff (s : Fin 243) :
    isReal3 s = true ↔ ∃ h : Fin 10, ∀ x b, (x, b) ∈ toFinset3 s → row h x = b := by
  simp only [isReal3, List.any_eq_true, List.mem_finRange, true_and, compat3_iff]

lemma ofFinset3_compat {S : Finset (Fin 5 × Bool)} {h : Fin 10}
    (hS : ∀ x b, (x, b) ∈ S → row h x = b) :
    toFinset3 (ofFinset3 S) = S ∧ compat3 (ofFinset3 S) h = true := by
  have hcons : ∀ x, ¬((x, true) ∈ S ∧ (x, false) ∈ S) := by
    rintro x ⟨ht, hf⟩
    have h1 := hS x true ht
    have h2 := hS x false hf
    rw [h1] at h2; cases h2
  have heq := toFinset3_ofFinset3 hcons
  refine ⟨heq, (compat3_iff _ _).mpr ?_⟩
  rw [heq]; exact hS

/-! ## Depth-5 exact sub-sample summation over `{t : Fin 243 | sub3 t s = true}` -/

def sumSubAux (s : Fin 243) : ℕ → ℕ → (ℕ → ℤ) → ℤ
  | 0, acc, f => f acc
  | i + 1, acc, f =>
    let d := (s.val / 3 ^ i) % 3
    if d = 0 then sumSubAux s i acc f
    else sumSubAux s i acc f + sumSubAux s i (acc + d * 3 ^ i) f

lemma sumSubAux_eq_filter (s : Fin 243) (f : Fin 243 → ℤ) :
    sumSubAux s 5 0 (fun k => if h : k < 243 then f ⟨k, h⟩ else 0) =
    ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t s = true), f t := by
  let g (k : ℕ) : ℤ := if h : k < 243 then f ⟨k, h⟩ else 0
  have hgen : ∀ (i : ℕ) (hi : i ≤ 5) (acc : ℕ) (hacc : acc < 243)
      (hlo : ∀ j < i, (acc / 3 ^ j) % 3 = 0),
      sumSubAux s i acc g =
      ∑ t ∈ Finset.univ.filter (fun t : Fin 243 =>
        (∀ x : Fin 5, x.val < i → digit3 t x = 0 ∨ digit3 t x = digit3 s x) ∧
        (∀ x : Fin 5, i ≤ x.val → digit3 t x = (acc / 3 ^ x.val) % 3)), f t := by
    intro i
    induction i with
    | zero =>
      intro _ acc hacc _
      unfold sumSubAux
      have hsing : (Finset.univ.filter fun t : Fin 243 =>
          (∀ x : Fin 5, x.val < 0 → digit3 t x = 0 ∨ digit3 t x = digit3 s x) ∧
          (∀ x : Fin 5, 0 ≤ x.val → digit3 t x = (acc / 3 ^ x.val) % 3)) = {⟨acc, hacc⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Nat.not_lt_zero, false_implies, implies_true, Nat.zero_le, Fin.ext_iff]
        constructor
        · intro h
          have h0 := h 0 trivial; have h1 := h 1 trivial; have h2 := h 2 trivial
          have h3 := h 3 trivial; have h4 := h 4 trivial
          have v0 : (0 : Fin 5).val = 0 := rfl
          have v1 : (1 : Fin 5).val = 1 := rfl
          have v2 : (2 : Fin 5).val = 2 := rfl
          have v3 : (3 : Fin 5).val = 3 := rfl
          have v4 : (4 : Fin 5).val = 4 := rfl
          unfold digit3 at h0 h1 h2 h3 h4
          rw [v0] at h0; rw [v1] at h1; rw [v2] at h2; rw [v3] at h3; rw [v4] at h4
          have ht := t.isLt
          omega
        · intro heq x _
          subst heq; rfl
      rw [hsing, Finset.sum_singleton]
      simp [g, hacc]
    | succ i ih =>
      intro hi acc hacc hlo
      unfold sumSubAux
      have hi5 : i < 5 := by omega
      let d := (s.val / 3 ^ i) % 3
      have hd_lt : d < 3 := Nat.mod_lt _ (by omega)
      have hacc_i : (acc / 3 ^ i) % 3 = 0 := hlo i (Nat.lt_succ_self i)
      let xi : Fin 5 := ⟨i, hi5⟩
      have hdi : digit3 s xi = d := rfl
      by_cases hd0 : d = 0
      · change (if d = 0 then sumSubAux s i acc g
          else sumSubAux s i acc g + sumSubAux s i (acc + d * 3 ^ i) g) = _
        rw [ite_eq_left_iff.mpr (fun h => absurd hd0 h)]
        rw [ih (by omega) acc hacc (fun j hj => hlo j (by omega))]
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => ?_, fun x hx => h2 x (by omega)⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
          · exact h1 x hlt
          · left
            have hx_eq : x = xi := Fin.ext heq
            rw [hx_eq, h2 xi (le_refl i), hacc_i]
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => h1 x (by omega), fun x hx => ?_⟩
          rcases eq_or_lt_of_le hx with heq | hlt
          · have hx_eq : x = xi := Fin.ext heq.symm
            rw [hx_eq, hacc_i]
            rcases h1 xi (Nat.lt_succ_self i) with h0 | hs
            · exact h0
            · rw [hs, hdi, hd0]
          · exact h2 x hlt
      · change (if d = 0 then sumSubAux s i acc g
          else sumSubAux s i acc g + sumSubAux s i (acc + d * 3 ^ i) g) = _
        rw [ite_eq_right_iff.mpr (fun h => absurd h hd0)]
        have hacc_add_lt : acc + d * 3 ^ i < 243 := by
          have hd_le2 : d ≤ 2 := by omega
          have hmul : d * 3 ^ i ≤ 2 * 3 ^ i := Nat.mul_le_mul_right _ hd_le2
          have h2 : acc + 2 * 3 ^ i < 243 := by
            interval_cases i <;> omega
          omega
        have hlo_add : ∀ j < i, ((acc + d * 3 ^ i) / 3 ^ j) % 3 = 0 := by
          intro j hj
          have hmul : 3 * 3 ^ j ∣ d * 3 ^ i := by
            have h1 : 3 ^ (j + 1) ∣ 3 ^ i := Nat.pow_dvd_pow 3 (by omega)
            rw [Nat.pow_succ, Nat.mul_comm] at h1
            exact dvd_mul_of_dvd_right h1 d
          rcases hmul with ⟨q, hq⟩
          rw [hq, show acc + 3 * 3 ^ j * q = acc + (3 * q) * 3 ^ j by ring,
            Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
          exact hlo j (by omega)
        have hhi_add : ∀ j : Fin 5, i < j.val →
            ((acc + d * 3 ^ i) / 3 ^ j.val) % 3 = (acc / 3 ^ j.val) % 3 := by
          intro j hj
          have hd_le2 : d ≤ 2 := by omega
          have hmul : d * 3 ^ i ≤ 2 * 3 ^ i := Nat.mul_le_mul_right _ hd_le2
          interval_cases i <;> fin_cases j <;> dsimp at hj ⊢ <;> omega
        have hi_add : ((acc + d * 3 ^ i) / 3 ^ i) % 3 = d := by
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mod, hacc_i, zero_add,
            Nat.mod_mod, Nat.mod_eq_of_lt hd_lt]
        rw [ih (by omega) acc hacc (fun j hj => hlo j (by omega)),
            ih (by omega) (acc + d * 3 ^ i) hacc_add_lt hlo_add]
        rw [← Finset.sum_union]
        · congr 1; ext t
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · refine ⟨fun x hx => ?_, fun x hx => h2 x (by omega)⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
              · exact h1 x hlt
              · left; rw [show x = xi from Fin.ext heq, h2 xi le_rfl, hacc_i]
            · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
                · exact h1 x hlt
                · right; rw [show x = xi from Fin.ext heq, h2 xi le_rfl, hi_add, hdi]
              · rw [h2 x (by omega), hhi_add x hx]
          · rintro ⟨h1, h2⟩
            rcases h1 xi (Nat.lt_succ_self i) with h0 | hd_eq
            · left
              refine ⟨fun x hx => h1 x (by omega), fun x hx => ?_⟩
              rcases eq_or_lt_of_le hx with heq | hlt
              · rw [show x = xi from Fin.ext heq.symm, h0, hacc_i]
              · exact h2 x hlt
            · right
              refine ⟨fun x hx => h1 x (by omega), fun x hx => ?_⟩
              rcases eq_or_lt_of_le hx with heq | hlt
              · rw [show x = xi from Fin.ext heq.symm, hd_eq, hdi, hi_add]
              · rw [h2 x hlt, hhi_add x hlt]
        · rw [Finset.disjoint_left]
          intro t h₁ h₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have e1 := h₁.2 xi le_rfl
          have e2 := h₂.2 xi le_rfl
          rw [hacc_i] at e1
          rw [hi_add] at e2
          exact hd0 (e2.symm.trans e1)
  have h5 := hgen 5 le_rfl 0 (by omega) (fun j _ => by simp)
  rw [h5]
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub3, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq]
  exact ⟨fun ⟨h1, _⟩ x => h1 x x.isLt, fun h => ⟨fun x _ => h x, fun x hx => absurd x.isLt (not_lt.mpr hx)⟩⟩

/-! ## Part 3: Exact numerical `Real.log` brackets at `z0 = 8617 / 50000` -/

noncomputable def z0 : ℝ := 8617 / 50000

noncomputable def Qpoly (z : ℝ) : ℝ := (2 + 10 * z + 20 * z ^ 2 + 10 * z ^ 3) / 15

noncomputable def r0 : ℝ :=
  (10 * z0 + 40 * z0 ^ 2 + 30 * z0 ^ 3) / (2 + 10 * z0 + 20 * z0 ^ 2 + 10 * z0 ^ 3)

lemma z0_pos : 0 < z0 := by norm_num [z0]
lemma z0_lt_one : z0 < 1 := by norm_num [z0]
lemma Qpoly_pos {z : ℝ} (hz : 0 ≤ z) : 0 < Qpoly z := by
  unfold Qpoly; positivity

lemma r0_bounds : (70159 / 100000 : ℝ) < r0 ∧ r0 < (701598 / 1000000 : ℝ) := by
  constructor <;> norm_num [r0, z0]

lemma exp_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 8) :
    (∑ m ∈ Finset.range 9, x ^ m / (m.factorial : ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤ (∑ m ∈ Finset.range 9, x ^ m / (m.factorial : ℝ)) + 1 / 10 ^ 10 := by
  constructor
  · exact Real.sum_le_exp_of_nonneg hx0 9
  · have hbd := Real.exp_bound (x := x) (n := 9) (by rw [abs_of_nonneg hx0]; linarith) (by omega)
    have h1 : Real.exp x - ∑ m ∈ Finset.range 9, x ^ m / (m.factorial : ℝ) ≤
        |x| ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ))) :=
      (le_abs_self _).trans hbd
    have h2 : |x| ^ 9 ≤ (1 / 8 : ℝ) ^ 9 := by
      rw [abs_of_nonneg hx0]
      gcongr
    have h3 : (1 / 8 : ℝ) ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ))) ≤ 1 / 10 ^ 10 := by
      norm_num [Nat.factorial]
    have h4 : |x| ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ))) ≤
        (1 / 8 : ℝ) ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ))) := by
      gcongr
    linarith

lemma log_lt_of_exp_quarter_lt {y v mid : ℝ} (hv : 0 < v) (hy0 : 0 ≤ y) (hy2 : y ≤ 2)
    (h1 : ((∑ m ∈ Finset.range 9, (y / 16) ^ m / (m.factorial : ℝ)) + 1 / 10 ^ 10) ^ 4 < mid)
    (h2 : mid ^ 4 < v⁻¹) :
    Real.log v < -y := by
  have hx := (exp_taylor_bounds (x := y / 16) (by linarith) (by linarith)).2
  have hexp4 : Real.exp (y / 4) < mid := by
    have hpow : (Real.exp (y / 16)) ^ 4 = Real.exp (y / 4) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hpow]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le hx 4) h1
  have hexp_y : Real.exp y < v⁻¹ := by
    have hpow : (Real.exp (y / 4)) ^ 4 = Real.exp y := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hpow]
    exact lt_trans (pow_lt_pow_left₀ hexp4 (Real.exp_pos _).le (by norm_num)) h2
  have hlt : v < Real.exp (-y) := by
    rw [Real.exp_neg, lt_inv_comm₀ hv (Real.exp_pos y)]
    exact hexp_y
  exact (Real.log_lt_iff_lt_exp hv).mpr hlt

lemma lt_log_of_exp_quarter_gt {y v mid : ℝ} (hv : 0 < v) (hmid : 0 ≤ mid) (hy0 : 0 ≤ y) (hy2 : y ≤ 2)
    (h1 : mid < (∑ m ∈ Finset.range 9, (y / 16) ^ m / (m.factorial : ℝ)) ^ 4)
    (h2 : v⁻¹ < mid ^ 4) :
    -y < Real.log v := by
  have hx := (exp_taylor_bounds (x := y / 16) (by linarith) (by linarith)).1
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range 9, (y / 16) ^ m / (m.factorial : ℝ) := by
    apply Finset.sum_nonneg; intro m _; positivity
  have hexp4 : mid < Real.exp (y / 4) := by
    have hpow : (Real.exp (y / 16)) ^ 4 = Real.exp (y / 4) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hpow]
    exact lt_of_lt_of_le h1 (pow_le_pow_left₀ hsum_nn hx 4)
  have hexp_y : v⁻¹ < Real.exp y := by
    have hpow : (Real.exp (y / 4)) ^ 4 = Real.exp y := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hpow]
    exact lt_trans h2 (pow_lt_pow_left₀ hexp4 hmid (by norm_num))
  have hgt : Real.exp (-y) < v := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos y) hv]
    exact hexp_y
  exact (Real.lt_log_iff_exp_lt hv).mpr hgt

lemma log_z0_gt : (-17582861 / 10000000 : ℝ) < Real.log z0 := by
  have := lt_log_of_exp_quarter_gt (y := 17582861 / 10000000) (v := z0)
    (mid := 155204205 / 100000000) z0_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [z0])
  linarith

lemma log_z0_lt : Real.log z0 < (-17582860 / 10000000 : ℝ) := by
  have := log_lt_of_exp_quarter_lt (y := 17582860 / 10000000) (v := z0)
    (mid := 1552042028 / 1000000000) z0_pos (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [z0])
  linarith

lemma log_Q0_gt : (-12336058 / 10000000 : ℝ) < Real.log (Qpoly z0) := by
  have := lt_log_of_exp_quarter_gt (y := 12336058 / 10000000) (v := Qpoly z0)
    (mid := 136124733 / 100000000) (Qpoly_pos z0_pos.le) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Qpoly, z0])
  linarith

lemma log_Q0_lt : Real.log (Qpoly z0) < (-12336056 / 10000000 : ℝ) := by
  have := log_lt_of_exp_quarter_lt (y := 12336056 / 10000000) (v := Qpoly z0)
    (mid := 136124730 / 100000000) (Qpoly_pos z0_pos.le) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Qpoly, z0])
  linarith

lemma lower_log_gap :
    Real.log (Qpoly z0) < (70159 / 100000 : ℝ) * Real.log z0 := by
  have h1 := log_Q0_lt
  have h2 := log_z0_gt
  linarith

lemma upper_log_gap :
    (27 / 10000000 : ℝ) ≤ Real.log (Qpoly z0) - r0 * Real.log z0 := by
  have h1 := log_Q0_gt
  have h2 := log_z0_lt
  have hr : (7015972 / 10000000 : ℝ) < r0 := by norm_num [r0, z0]
  have hr2 : r0 < (701598 / 1000000 : ℝ) := r0_bounds.2
  nlinarith

/-! ## Part 4: Lower bound `70159 / 100000 < r` via 30-sample witness `A30` -/

def A30List : List (Fin 243) :=
  [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨14, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩,
   ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨42, by omega⟩, ⟨47, by omega⟩, ⟨59, by omega⟩,
   ⟨61, by omega⟩, ⟨65, by omega⟩, ⟨66, by omega⟩, ⟨72, by omega⟩, ⟨84, by omega⟩,
   ⟨88, by omega⟩, ⟨90, by omega⟩, ⟨101, by omega⟩, ⟨110, by omega⟩, ⟨126, by omega⟩,
   ⟨136, by omega⟩, ⟨141, by omega⟩, ⟨164, by omega⟩, ⟨166, by omega⟩, ⟨177, by omega⟩,
   ⟨181, by omega⟩, ⟨183, by omega⟩, ⟨195, by omega⟩, ⟨198, by omega⟩, ⟨216, by omega⟩]

def A30Finset : Finset (Fin 243) := A30List.toFinset

lemma A30List_nodup : A30List.Nodup := by decide

lemma A30_card : A30Finset.card = 30 := by
  unfold A30Finset
  rw [List.toFinset_card_of_nodup A30List_nodup]
  rfl

lemma A30_real : ∀ s ∈ A30Finset, isReal3 s = true := by
  intro s hs
  have hall : A30List.all isReal3 = true := by decide
  rw [List.all_eq_true] at hall
  exact hall s (List.mem_toFinset.mp hs)

def M30 (t : Fin 243) : ℕ :=
  (List.finRange 10).foldl (fun acc h =>
    max acc (if compat3 t h then (A30List.filter fun s => sub3 t s && compat3 s h).length else 0)) 0

lemma le_foldl_max {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
    ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max init (f b)) with ⟨h1, h2⟩
    refine ⟨(le_max_left init (f b)).trans h1, ?_⟩
    rintro a (rfl | ha)
    · exact (le_max_right init (f a)).trans h1
    · exact h2 a ha

lemma count_A30_le_M30 (t : Fin 243) (h : Fin 10) (hc : compat3 t h = true) :
    (A30Finset.filter fun s => sub3 t s = true ∧ compat3 s h = true).card ≤ M30 t := by
  have hlen : (A30Finset.filter fun s => sub3 t s = true ∧ compat3 s h = true).card =
      (A30List.filter fun s => sub3 t s && compat3 s h).length := by
    unfold A30Finset
    have h1 : (A30List.toFinset.filter fun s => sub3 t s = true ∧ compat3 s h = true) =
        (A30List.filter fun s => sub3 t s && compat3 s h).toFinset := by
      ext s
      simp [Bool.and_eq_true]
    rw [h1, List.toFinset_card_of_nodup (A30List_nodup.filter _)]
  rw [hlen]
  have hle := (le_foldl_max (List.finRange 10) (fun h' =>
    if compat3 t h' then (A30List.filter fun s => sub3 t s && compat3 s h').length else 0) 0).2 h
    (List.mem_finRange h)
  simpa [M30, hc] using hle

lemma M30_sum_by_card_fast :
    (sumPow2 8 0 fun k => if h : k < 243 then
      if isReal3 ⟨k, h⟩ && decide (card3Fast ⟨k, h⟩ = 0) then M30 ⟨k, h⟩ else 0 else 0) = 4 ∧
    (sumPow2 8 0 fun k => if h : k < 243 then
      if isReal3 ⟨k, h⟩ && decide (card3Fast ⟨k, h⟩ = 1) then M30 ⟨k, h⟩ else 0 else 0) = 20 ∧
    (sumPow2 8 0 fun k => if h : k < 243 then
      if isReal3 ⟨k, h⟩ && decide (card3Fast ⟨k, h⟩ = 2) then M30 ⟨k, h⟩ else 0 else 0) = 40 ∧
    (sumPow2 8 0 fun k => if h : k < 243 then
      if isReal3 ⟨k, h⟩ && decide (card3Fast ⟨k, h⟩ = 3) then M30 ⟨k, h⟩ else 0 else 0) = 20 ∧
    (sumPow2 8 0 fun k => if h : k < 243 then
      if isReal3 ⟨k, h⟩ && decide (card3Fast ⟨k, h⟩ = 4) then M30 ⟨k, h⟩ else 0 else 0) = 0 ∧
    (sumPow2 8 0 fun k => if h : k < 243 then
      if isReal3 ⟨k, h⟩ && decide (card3Fast ⟨k, h⟩ = 5) then M30 ⟨k, h⟩ else 0 else 0) = 0 := by
  decide

lemma M30_sum_by_card_d (d : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = d), M30 t) =
    sumPow2 8 0 (fun k => if h : k < 243 then
      if isReal3 ⟨k, h⟩ && decide (card3Fast ⟨k, h⟩ = d) then M30 ⟨k, h⟩ else 0 else 0) := by
  rw [sumPow2_eq_fin (by omega : 243 ≤ 2 ^ 8)
    (fun t : Fin 243 => if isReal3 t && decide (card3Fast t = d) then M30 t else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext t
  simp [Bool.and_eq_true, card3Fast_eq]

lemma card3_le_five (t : Fin 243) : card3 t ≤ 5 := by
  unfold card3
  calc (Finset.univ.filter fun x : Fin 5 => digit3 t x ≠ 0).card
      ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
    _ = 5 := by simp

lemma M30_poly_sum (z : ℝ) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true),
      (M30 t : ℝ) * z ^ (card3 t)) = 30 * Qpoly z := by
  have hpart : ∀ f : Fin 243 → ℝ,
      (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true), f t) =
      ∑ d ∈ Finset.range 6,
        ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = d), f t := by
    intro f
    symm
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hr, _⟩; exact hr
      · intro hr; exact ⟨card3 t, Nat.lt_succ_of_le (card3_le_five t), hr, rfl⟩
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.2.symm.trans h₂.2.2)
  rw [hpart]
  have hstep : ∀ d ∈ Finset.range 6,
      (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = d),
        (M30 t : ℝ) * z ^ (card3 t)) =
      ((∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = d),
        M30 t : ℕ) : ℝ) * z ^ d := by
    intro d _
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_filter] at ht
    rw [ht.2.2]
  rw [Finset.sum_congr rfl hstep]
  rcases M30_sum_by_card_fast with ⟨h0, h1, h2, h3, h4, h5⟩
  have e0 : (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = 0), M30 t) = 4 :=
    (M30_sum_by_card_d 0).trans h0
  have e1 : (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = 1), M30 t) = 20 :=
    (M30_sum_by_card_d 1).trans h1
  have e2 : (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = 2), M30 t) = 40 :=
    (M30_sum_by_card_d 2).trans h2
  have e3 : (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = 3), M30 t) = 20 :=
    (M30_sum_by_card_d 3).trans h3
  have e4 : (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = 4), M30 t) = 0 :=
    (M30_sum_by_card_d 4).trans h4
  have e5 : (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => isReal3 t = true ∧ card3 t = 5), M30 t) = 0 :=
    (M30_sum_by_card_d 5).trans h5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e0, e1, e2, e3, e4, e5,
    Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, Qpoly]
  ring

/-- Pack a tuple of base-3 samples `s : Fin n → Fin 243` into `Finset ((Fin n × Fin 5) × Bool)`. -/
def packTuple {n : ℕ} (s : Fin n → Fin 243) : Finset ((Fin n × Fin 5) × Bool) :=
  Finset.univ.biUnion fun i : Fin n =>
    (toFinset3 (s i)).image fun p => ((i, p.1), p.2)

lemma mem_packTuple {n : ℕ} (s : Fin n → Fin 243) (i : Fin n) (x : Fin 5) (b : Bool) :
    ((i, x), b) ∈ packTuple s ↔ (x, b) ∈ toFinset3 (s i) := by
  simp only [packTuple, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨x', b'⟩, hmem, ⟨rfl, rfl⟩, rfl⟩; exact hmem
  · intro hmem; exact ⟨i, (x, b), hmem, ⟨rfl, rfl⟩, rfl⟩

lemma packTuple_card {n : ℕ} (s : Fin n → Fin 243) :
    (packTuple s).card = ∑ i : Fin n, card3 (s i) := by
  unfold packTuple
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective]
    · exact (card3_eq_toFinset3_card (s i)).symm
    · intro p₁ p₂ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.2 h.2
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q h₁ h₂
    simp only [Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨p₁, _, rfl⟩
    rcases h₂ with ⟨p₂, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    exact hij heq.1.1.symm

def unpackSlice {n : ℕ} (T : Finset ((Fin n × Fin 5) × Bool)) (i : Fin n) :
    Finset (Fin 5 × Bool) :=
  Finset.univ.filter fun p : Fin 5 × Bool => ((i, p.1), p.2) ∈ T

lemma packTuple_unpack {n : ℕ} {T : Finset ((Fin n × Fin 5) × Bool)}
    {h : Fin n → Fin 10} (hT : ∀ i x b, ((i, x), b) ∈ T → row (h i) x = b) :
    packTuple (fun i => ofFinset3 (unpackSlice T i)) = T ∧
    ∀ i, compat3 (ofFinset3 (unpackSlice T i)) (h i) = true := by
  have hslice : ∀ i, toFinset3 (ofFinset3 (unpackSlice T i)) = unpackSlice T i ∧
      compat3 (ofFinset3 (unpackSlice T i)) (h i) = true := by
    intro i
    apply ofFinset3_compat
    intro x b hmem
    simp only [unpackSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hT i x b hmem
  refine ⟨?_, fun i => (hslice i).2⟩
  ext ⟨⟨i, x⟩, b⟩
  rw [mem_packTuple, (hslice i).1]
  simp [unpackSlice]

lemma prod_sum_piFinset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset α) (f : ι → α → ℝ) :
    (∑ g ∈ Fintype.piFinset s, ∏ i : ι, f i (g i)) = ∏ i : ι, ∑ a ∈ s i, f i a := by
  exact (Finset.prod_univ_sum s f).symm

lemma lower_bound_per_n {n k : ℕ} (hb : budget (Fin 5) HSet true n k) :
    z0 ^ k ≤ (Qpoly z0) ^ n := by
  classical
  rcases hb with ⟨D, hD_prop, hD_cov⟩
  have hD_idx : ∀ T : Fin n → Fin 243, ∃ f : Fin n → Fin 10,
      ∀ i x, D (packTuple T) (i, x) = row (f i) x := by
    intro T
    have hi : ∀ i : Fin n, ∃ j : Fin 10, row j = fun x => D (packTuple T) (i, x) :=
      fun i => hD_prop rfl (packTuple T) i
    choose f hf using hi
    exact ⟨f, fun i x => (congrFun (hf i) x).symm⟩
  choose fD hfD using hD_idx
  let RealT : Finset (Fin 243) := Finset.univ.filter fun t => isReal3 t = true
  let A_n : Finset (Fin n → Fin 243) := Fintype.piFinset (fun _ : Fin n => A30Finset)
  let Real_n : Finset (Fin n → Fin 243) := Fintype.piFinset (fun _ : Fin n => RealT)
  have hcov_S : ∀ S ∈ A_n, ∃ T ∈ Real_n,
      (∀ i, sub3 (T i) (S i) = true) ∧
      (∑ i : Fin n, card3 (T i)) ≤ k ∧
      (∀ i, compat3 (S i) (fD T i) = true) := by
    intro S hS
    have hSA : ∀ i, S i ∈ A30Finset := fun i => Fintype.mem_piFinset.mp hS i
    have hreal : ∀ i, ∃ j : Fin 10, ∀ x b, (x, b) ∈ toFinset3 (S i) → row j x = b :=
      fun i => (isReal3_iff (S i)).mp (A30_real (S i) (hSA i))
    choose hs hhs using hreal
    have hpack_real : ∃ h : Fin n → Fin 5 → Bool, (∀ i, h i ∈ HSet) ∧
        ∀ i x b, ((i, x), b) ∈ packTuple S → h i x = b := by
      refine ⟨fun i => row (hs i), fun i => ⟨hs i, rfl⟩, fun i x b hb => ?_⟩
      exact hhs i x b ((mem_packTuple S i x b).mp hb)
    rcases hD_cov (packTuple S) hpack_real with ⟨Tfin, hTsub, hTcard, hTcov⟩
    have hTreal : ∀ i x b, ((i, x), b) ∈ Tfin → row (hs i) x = b := by
      intro i x b hb
      exact hhs i x b ((mem_packTuple S i x b).mp (hTsub hb))
    let T : Fin n → Fin 243 := fun i => ofFinset3 (unpackSlice Tfin i)
    rcases packTuple_unpack hTreal with ⟨hTpack, hTcomp⟩
    have hTR : T ∈ Real_n := by
      rw [Fintype.mem_piFinset]
      intro i
      simp only [RealT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isReal3_iff (T i)).mpr ⟨hs i, (compat3_iff _ _).mp (hTcomp i)⟩
    have hsub_i : ∀ i, sub3 (T i) (S i) = true := by
      intro i
      rw [sub3_iff]
      intro ⟨x, b⟩ hxb
      have h1 : ((i, x), b) ∈ packTuple T := (mem_packTuple T i x b).mpr hxb
      rw [hTpack] at h1
      exact (mem_packTuple S i x b).mp (hTsub h1)
    have hcard_i : (∑ i : Fin n, card3 (T i)) ≤ k := by
      rw [← packTuple_card T, hTpack]; exact hTcard
    have hcomp_i : ∀ i, compat3 (S i) (fD T i) = true := by
      intro i
      rw [compat3_iff]
      intro x b hxb
      have h1 := hTcov (i, x) b ((mem_packTuple S i x b).mpr hxb)
      rw [← hTpack, hfD T i x] at h1
      exact h1
    exact ⟨T, hTR, hsub_i, hcard_i, hcomp_i⟩
  have h1 : (A_n.card : ℝ) * z0 ^ k ≤
      ∑ S ∈ A_n, ∑ T ∈ Real_n,
        if (∀ i, sub3 (T i) (S i) = true ∧ compat3 (S i) (fD T i) = true)
        then z0 ^ (∑ i : Fin n, card3 (T i)) else 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro S hS
    rcases hcov_S S hS with ⟨T, hTR, hsub, hcard, hcomp⟩
    have hle : z0 ^ k ≤ z0 ^ (∑ i : Fin n, card3 (T i)) :=
      pow_le_pow_of_le_one z0_pos.le z0_lt_one.le hcard
    have hsingle : (if (∀ i, sub3 (T i) (S i) = true ∧ compat3 (S i) (fD T i) = true)
        then z0 ^ (∑ i : Fin n, card3 (T i)) else 0) ≤
        ∑ T' ∈ Real_n,
          if (∀ i, sub3 (T' i) (S i) = true ∧ compat3 (S i) (fD T' i) = true)
          then z0 ^ (∑ i : Fin n, card3 (T' i)) else 0 :=
      Finset.single_le_sum (f := fun T' =>
        if (∀ i, sub3 (T' i) (S i) = true ∧ compat3 (S i) (fD T' i) = true)
        then z0 ^ (∑ i : Fin n, card3 (T' i)) else 0)
        (fun T' _ => by split_ifs <;> positivity [z0_pos]) hTR
    have hcond : ∀ i, sub3 (T i) (S i) = true ∧ compat3 (S i) (fD T i) = true :=
      fun i => ⟨hsub i, hcomp i⟩
    have hif : (if (∀ i, sub3 (T i) (S i) = true ∧ compat3 (S i) (fD T i) = true)
        then z0 ^ (∑ i : Fin n, card3 (T i)) else 0) = z0 ^ (∑ i : Fin n, card3 (T i)) :=
      ite_eq_left_iff.mpr fun hn => absurd hcond hn
    rw [hif] at hsingle
    exact hle.trans hsingle
  rw [Finset.sum_comm] at h1
  have h2 : (∑ T ∈ Real_n, ∑ S ∈ A_n,
      if (∀ i, sub3 (T i) (S i) = true ∧ compat3 (S i) (fD T i) = true)
      then z0 ^ (∑ i : Fin n, card3 (T i)) else 0) ≤
      ∑ T ∈ Real_n, ∏ i : Fin n, ((M30 (T i) : ℝ) * z0 ^ (card3 (T i))) := by
    apply Finset.sum_le_sum
    intro T _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hfilter_eq : (A_n.filter fun S => ∀ i, sub3 (T i) (S i) = true ∧ compat3 (S i) (fD T i) = true) =
        Fintype.piFinset (fun i : Fin n =>
          A30Finset.filter fun s => sub3 (T i) s = true ∧ compat3 s (fD T i) = true) := by
      ext S
      simp only [Finset.mem_filter, A_n, Fintype.mem_piFinset]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [hfilter_eq, Fintype.card_piFinset, Nat.cast_prod]
    have hprod_le : (∏ i : Fin n,
        ((A30Finset.filter fun s => sub3 (T i) s = true ∧ compat3 s (fD T i) = true).card : ℝ)) ≤
        ∏ i : Fin n, (M30 (T i) : ℝ) := by
      apply real_prod_le_prod
      · intro i _; exact Nat.cast_nonneg _
      · intro i _
        by_cases hcompat : compat3 (T i) (fD T i) = true
        · exact_mod_cast count_A30_le_M30 (T i) (fD T i) hcompat
        · have hempty : (A30Finset.filter fun s => sub3 (T i) s = true ∧ compat3 s (fD T i) = true) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro s hs
            simp only [Finset.mem_filter] at hs
            apply hcompat
            rw [compat3_iff]
            intro x b hxb
            exact (compat3_iff s (fD T i)).mp hs.2.2 x b ((sub3_iff (T i) s).mp hs.2.1 hxb)
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          exact Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right hprod_le (pow_nonneg z0_pos.le _)
  have h3 : (∑ T ∈ Real_n, ∏ i : Fin n, ((M30 (T i) : ℝ) * z0 ^ (card3 (T i)))) =
      (30 * Qpoly z0) ^ n := by
    rw [prod_sum_piFinset (fun _ : Fin n => RealT) (fun _ t => (M30 t : ℝ) * z0 ^ (card3 t))]
    simp only [RealT, M30_poly_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hAcard : (A_n.card : ℝ) = (30 : ℝ) ^ n := by
    have : A_n.card = 30 ^ n := by
      simp [A_n, Fintype.card_piFinset, A30_card]
    exact_mod_cast this
  have hcomb : (30 : ℝ) ^ n * z0 ^ k ≤ (30 : ℝ) ^ n * (Qpoly z0) ^ n := by
    rw [← mul_pow, ← h3, ← hAcard]
    exact h1.trans h2
  exact le_of_mul_le_mul_left hcomb (by positivity)

lemma rate_lower_bound : (70159 / 100000 : ℝ) < kOpt_subadditive.lim := by
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Qpoly z0) / Real.log z0 ≤ (kOpt n : ℝ) / n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpow := lower_bound_per_n (kOpt_optimal n).1
    have hlog : Real.log (z0 ^ kOpt n) ≤ Real.log ((Qpoly z0) ^ n) :=
      Real.log_le_log (pow_pos z0_pos _) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlogz_neg : Real.log z0 < 0 := Real.log_neg z0_pos z0_lt_one
    rw [le_div_iff₀ hn_pos]
    rw [div_mul_eq_mul_div, div_le_iff_of_neg hlogz_neg]
    linarith
  have hlim_ge : Real.log (Qpoly z0) / Real.log z0 ≤ kOpt_subadditive.lim :=
    ge_of_tendsto kOpt_tendsto_lim hle
  have hlogz_neg : Real.log z0 < 0 := Real.log_neg z0_pos z0_lt_one
  have hstrict : (70159 / 100000 : ℝ) < Real.log (Qpoly z0) / Real.log z0 := by
    rw [lt_div_iff_of_neg hlogz_neg]
    exact lower_log_gap
  exact lt_of_lt_of_le hstrict hlim_ge

/-! ## Part 5: Explicit 1-parameter proper distribution `pDist(u, t, h)` and polynomial bounds -/

def firstNonzero (t : Fin 243) : Fin 5 :=
  if digit3 t 0 ≠ 0 then 0
  else if digit3 t 1 ≠ 0 then 1
  else if digit3 t 2 ≠ 0 then 2
  else if digit3 t 3 ≠ 0 then 3
  else 4

def firstDigit (t : Fin 243) (d : ℕ) : Fin 5 :=
  if digit3 t 0 = d then 0
  else if digit3 t 1 = d then 1
  else if digit3 t 2 = d then 2
  else if digit3 t 3 = d then 3
  else 4

def rowWeight (h : Fin 10) : ℕ :=
  ((List.finRange 5).filter fun x : Fin 5 => row h x).length

def a20 (t : Fin 243) (h : Fin 10) : ℤ :=
  if compat3 t h = false then 0
  else
    let c := card3Fast t
    if c = 0 then 2
    else if c = 1 then
      let x := firstNonzero t
      if row h ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ = false ∧
         row h ⟨(x.val + 4) % 5, Nat.mod_lt _ (by omega)⟩ = false
      then 0 else 5
    else
      let v := ((List.finRange 10).filter fun h2 : Fin 10 => compat3 t h2).length
      if c = 2 ∧ v = 3 then
        let x0 := firstDigit t 1
        let x1 := firstDigit t 2
        let diff := (x1.val + 5 - x0.val) % 5
        if diff = 1 ∨ diff = 4 then
          let x_mid : Fin 5 := ⟨(2 * x1.val + 4 * x0.val) % 5, Nat.mod_lt _ (by omega)⟩
          let x_opp : Fin 5 := ⟨(2 * x0.val + 4 * x1.val) % 5, Nat.mod_lt _ (by omega)⟩
          if row h x_mid = true ∧ row h x_opp = true then 0 else 10
        else
          let x_bet : Fin 5 := ⟨(3 * (x0.val + x1.val)) % 5, Nat.mod_lt _ (by omega)⟩
          if rowWeight h = 2 ∧ row h x_bet = true then 0 else 10
      else
        (20 / v : ℕ)

def b20 (t : Fin 243) (h : Fin 10) : ℤ :=
  if compat3 t h = false then 0
  else if card3Fast t = 1 then
    let x := firstNonzero t
    if row h ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ = false ∧
       row h ⟨(x.val + 4) % 5, Nat.mod_lt _ (by omega)⟩ = false
    then 20 else -5
  else 0

lemma ab20_compat_zero (t : Fin 243) (h : Fin 10) (hc : compat3 t h = false) :
    a20 t h = 0 ∧ b20 t h = 0 := by
  simp [a20, b20, hc]

lemma ab20_nonneg_check :
    allPow2 8 0 (fun k => if hk : k < 243 then
      let t : Fin 243 := ⟨k, hk⟩
      !isReal3 t || (List.finRange 10).all fun h => decide (0 ≤ a20 t h ∧ 0 ≤ a20 t h + b20 t h)
    else true) = true := by decide

lemma ab20_nonneg (t : Fin 243) (ht : isReal3 t = true) (h : Fin 10) :
    0 ≤ a20 t h ∧ 0 ≤ a20 t h + b20 t h := by
  have hk := allPow2_spec 8 0 _ ab20_nonneg_check t.val (Nat.zero_le _) (by omega)
  simp only [t.isLt, ↓reduceDIte, ht, Bool.not_true, Bool.false_or, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq] at hk
  exact hk h

lemma ab20_sum_check :
    allPow2 8 0 (fun k => if hk : k < 243 then
      let t : Fin 243 := ⟨k, hk⟩
      !isReal3 t ||
      (decide (((List.finRange 10).map fun h => a20 t h).sum = 20) &&
       decide (((List.finRange 10).map fun h => b20 t h).sum = 0))
    else true) = true := by decide

lemma list_finRange_sum_eq {N : ℕ} (f : Fin N → ℤ) :
    ((List.finRange N).map f).sum = ∑ x : Fin N, f x := by
  have hnodup : (List.finRange N).Nodup := List.nodup_finRange N
  have huniv : (List.finRange N).toFinset = Finset.univ := by ext x; simp
  rw [← huniv, List.sum_toFinset _ hnodup]

lemma ab20_sum (t : Fin 243) (ht : isReal3 t = true) :
    (∑ h : Fin 10, a20 t h) = 20 ∧ (∑ h : Fin 10, b20 t h) = 0 := by
  have hk := allPow2_spec 8 0 _ ab20_sum_check t.val (Nat.zero_le _) (by omega)
  simp only [t.isLt, ↓reduceDIte, ht, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, list_finRange_sum_eq] at hk
  exact hk

def coeffA0Fast (s : Fin 243) (d : Fin 6) : ℤ :=
  sumSubAux s 5 0 fun k => if hk : k < 243 then
    let t : Fin 243 := ⟨k, hk⟩
    if card3Fast t = d.val then
      ((List.finRange 10).map fun h => if compat3 s h then a20 t h else 0).sum
    else 0
  else 0

def coeffA1Fast (s : Fin 243) (d : Fin 6) : ℤ :=
  sumSubAux s 5 0 fun k => if hk : k < 243 then
    let t : Fin 243 := ⟨k, hk⟩
    if card3Fast t = d.val then
      ((List.finRange 10).map fun h => if compat3 s h then a20 t h + b20 t h else 0).sum
    else 0
  else 0

def coeffA0 (s : Fin 243) (d : Fin 6) : ℤ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t s = true ∧ card3 t = d.val),
    ∑ h ∈ Finset.univ.filter (fun h : Fin 10 => compat3 s h = true), a20 t h

def coeffA1 (s : Fin 243) (d : Fin 6) : ℤ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t s = true ∧ card3 t = d.val),
    ∑ h ∈ Finset.univ.filter (fun h : Fin 10 => compat3 s h = true), (a20 t h + b20 t h)

lemma coeffA0Fast_eq (s : Fin 243) (d : Fin 6) : coeffA0Fast s d = coeffA0 s d := by
  unfold coeffA0Fast
  rw [sumSubAux_eq_filter s (fun t =>
    if card3Fast t = d.val then
      ((List.finRange 10).map fun h => if compat3 s h then a20 t h else 0).sum
    else 0)]
  simp_rw [card3Fast_eq, list_finRange_sum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  unfold coeffA0
  congr 1; ext t
  simp [Finset.mem_filter]

lemma coeffA1Fast_eq (s : Fin 243) (d : Fin 6) : coeffA1Fast s d = coeffA1 s d := by
  unfold coeffA1Fast
  rw [sumSubAux_eq_filter s (fun t =>
    if card3Fast t = d.val then
      ((List.finRange 10).map fun h => if compat3 s h then a20 t h + b20 t h else 0).sum
    else 0)]
  simp_rw [card3Fast_eq, list_finRange_sum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  unfold coeffA1
  congr 1; ext t
  simp [Finset.mem_filter]

lemma coeffA_props_check :
    allPow2 8 1 (fun k => if hk : k < 243 then
      let s : Fin 243 := ⟨k, hk⟩
      !isReal3 s ||
      (decide (2 ≤ coeffA0Fast s 0 ∧ 2 ≤ coeffA1Fast s 0) &&
       (List.finRange 6).all (fun d => decide (d = 1 ∨ coeffA0Fast s d = coeffA1Fast s d)) &&
       decide (-40 ≤ coeffA1Fast s 1 - coeffA0Fast s 1 ∧ coeffA1Fast s 1 - coeffA0Fast s 1 ≤ 40) &&
       decide (((List.finRange 6).map (coeffA0Fast s)).sum ≤ 360 ∧
               ((List.finRange 6).map (coeffA1Fast s)).sum ≤ 360) &&
       (List.finRange 6).all (fun d => decide (0 ≤ coeffA0Fast s d ∧ 0 ≤ coeffA1Fast s d)) &&
       decide (((List.finRange 6).map fun d => coeffA0Fast s d * (5 : ℤ) ^ (5 - d.val)).sum ≤ 2 * 20 * 5 ^ 5 ∧
               ((List.finRange 6).map fun d => coeffA1Fast s d * (5 : ℤ) ^ (5 - d.val)).sum ≤ 2 * 20 * 5 ^ 5))
    else true) = true := by decide

lemma coeffA_props (s : Fin 243) (hs : isReal3 s = true) (hs0 : s.val ≠ 0) :
    (2 ≤ coeffA0 s 0 ∧ 2 ≤ coeffA1 s 0) ∧
    (∀ d : Fin 6, d ≠ 1 → coeffA0 s d = coeffA1 s d) ∧
    (-40 ≤ coeffA1 s 1 - coeffA0 s 1 ∧ coeffA1 s 1 - coeffA0 s 1 ≤ 40) ∧
    ((∑ d : Fin 6, coeffA0 s d) ≤ 360 ∧ (∑ d : Fin 6, coeffA1 s d) ≤ 360) ∧
    (∀ d : Fin 6, 0 ≤ coeffA0 s d ∧ 0 ≤ coeffA1 s d) ∧
    ((∑ d : Fin 6, coeffA0 s d * (5 : ℤ) ^ (5 - d.val)) ≤ 2 * 20 * 5 ^ 5 ∧
     (∑ d : Fin 6, coeffA1 s d * (5 : ℤ) ^ (5 - d.val)) ≤ 2 * 20 * 5 ^ 5) := by
  have hk := allPow2_spec 8 1 _ coeffA_props_check s.val (by omega) (by omega)
  simp only [s.isLt, ↓reduceDIte, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    list_finRange_sum_eq, coeffA0Fast_eq, coeffA1Fast_eq] at hk
  rcases hk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, fun d hd => (h2 d).resolve_left hd, h3, h4, h5, h6⟩

lemma coeffA_templates_check :
    allPow2 8 1 (fun k => if hk : k < 243 then
      let s : Fin 243 := ⟨k, hk⟩
      !isReal3 s ||
      decide ((10 ≤ coeffA0Fast s 0 ∧ 20 ≤ coeffA0Fast s 1 ∧ 10 ≤ coeffA1Fast s 0 ∧ 20 ≤ coeffA1Fast s 1) ∨
        (4 ≤ coeffA0Fast s 0 ∧ 20 ≤ coeffA0Fast s 1 ∧ 20 ≤ coeffA0Fast s 2 ∧
         4 ≤ coeffA1Fast s 0 ∧ 0 ≤ coeffA1Fast s 1 ∧ 20 ≤ coeffA1Fast s 2) ∨
        (2 ≤ coeffA0Fast s 0 ∧ 10 ≤ coeffA0Fast s 1 ∧ 30 ≤ coeffA0Fast s 2 ∧ 20 ≤ coeffA0Fast s 3 ∧
         2 ≤ coeffA1Fast s 0 ∧ 20 ≤ coeffA1Fast s 1 ∧ 30 ≤ coeffA1Fast s 2 ∧ 20 ≤ coeffA1Fast s 3) ∨
        (4 ≤ coeffA0Fast s 0 ∧ 10 ≤ coeffA0Fast s 1 ∧ 20 ≤ coeffA0Fast s 2 ∧
         4 ≤ coeffA1Fast s 0 ∧ 40 ≤ coeffA1Fast s 1 ∧ 20 ≤ coeffA1Fast s 2))
    else true) = true := by decide

lemma coeffA_templates (s : Fin 243) (hs : isReal3 s = true) (hs0 : s.val ≠ 0) :
    (10 ≤ coeffA0 s 0 ∧ 20 ≤ coeffA0 s 1 ∧ 10 ≤ coeffA1 s 0 ∧ 20 ≤ coeffA1 s 1) ∨
    (4 ≤ coeffA0 s 0 ∧ 20 ≤ coeffA0 s 1 ∧ 20 ≤ coeffA0 s 2 ∧
     4 ≤ coeffA1 s 0 ∧ 0 ≤ coeffA1 s 1 ∧ 20 ≤ coeffA1 s 2) ∨
    (2 ≤ coeffA0 s 0 ∧ 10 ≤ coeffA0 s 1 ∧ 30 ≤ coeffA0 s 2 ∧ 20 ≤ coeffA0 s 3 ∧
     2 ≤ coeffA1 s 0 ∧ 20 ≤ coeffA1 s 1 ∧ 30 ≤ coeffA1 s 2 ∧ 20 ≤ coeffA1 s 3) ∨
    (4 ≤ coeffA0 s 0 ∧ 10 ≤ coeffA0 s 1 ∧ 20 ≤ coeffA0 s 2 ∧
     4 ≤ coeffA1 s 0 ∧ 40 ≤ coeffA1 s 1 ∧ 20 ≤ coeffA1 s 2) := by
  have hk := allPow2_spec 8 1 _ coeffA_templates_check s.val (by omega) (by omega)
  simp only [s.isLt, ↓reduceDIte, hs, Bool.not_true, Bool.false_or, decide_eq_true_eq,
    coeffA0Fast_eq, coeffA1Fast_eq] at hk
  exact hk

/-- Proper single-coordinate probability `pDist u t h` for `u ∈ [0, 1]`. -/
noncomputable def pDist (u : ℝ) (t : Fin 243) (h : Fin 10) : ℝ :=
  ((a20 t h : ℝ) + u * (b20 t h : ℝ)) / 20

lemma pDist_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : Fin 243} (ht : isReal3 t = true)
    (h : Fin 10) : 0 ≤ pDist u t h := by
  unfold pDist
  have ⟨h0, h1⟩ := ab20_nonneg t ht h
  have h0' : (0 : ℝ) ≤ (a20 t h : ℝ) := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ (a20 t h : ℝ) + (b20 t h : ℝ) := by exact_mod_cast h1
  have hlin : (a20 t h : ℝ) + u * (b20 t h : ℝ) =
      (1 - u) * (a20 t h : ℝ) + u * ((a20 t h : ℝ) + (b20 t h : ℝ)) := by ring
  rw [hlin]
  have : 0 ≤ (1 - u) * (a20 t h : ℝ) + u * ((a20 t h : ℝ) + (b20 t h : ℝ)) := by nlinarith
  linarith

lemma pDist_compat_zero (u : ℝ) {t : Fin 243} {h : Fin 10} (hc : compat3 t h = false) :
    pDist u t h = 0 := by
  have ⟨ha, hb⟩ := ab20_compat_zero t h hc
  simp [pDist, ha, hb]

lemma pDist_sum_one (u : ℝ) {t : Fin 243} (ht : isReal3 t = true) :
    (∑ h : Fin 10, pDist u t h) = 1 := by
  unfold pDist
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  have ⟨ha, hb⟩ := ab20_sum t ht
  have ha' : (∑ h : Fin 10, (a20 t h : ℝ)) = 20 := by exact_mod_cast ha
  have hb' : (∑ h : Fin 10, (b20 t h : ℝ)) = 0 := by exact_mod_cast hb
  rw [ha', hb']; norm_num

noncomputable def qCov (u : ℝ) (t s : Fin 243) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin 10 => compat3 s h = true), pDist u t h

lemma compat3_zero (h : Fin 10) : compat3 0 h = true := by
  unfold compat3
  rw [List.all_eq_true]
  intro x _
  simp [digit3]

lemma isReal3_zero : isReal3 0 = true := by
  unfold isReal3
  rw [List.any_eq_true]
  exact ⟨0, List.mem_finRange 0, compat3_zero 0⟩

lemma qCov_empty (u : ℝ) : qCov u 0 0 = 1 := by
  unfold qCov
  have hall : (Finset.univ.filter fun h : Fin 10 => compat3 0 h = true) = Finset.univ := by
    ext h; simp [compat3_zero h]
  rw [hall]
  exact pDist_sum_one u isReal3_zero

noncomputable def cPoly (s : Fin 243) (u : ℝ) (d : Fin 6) : ℝ :=
  ((1 - u) * (coeffA0 s d : ℝ) + u * (coeffA1 s d : ℝ)) / 20

noncomputable def PPoly (s : Fin 243) (u z : ℝ) : ℝ :=
  ∑ d : Fin 6, cPoly s u d * z ^ d.val

lemma PPoly_eq_sum_qCov (s : Fin 243) (u z : ℝ) :
    PPoly s u z = ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t s = true),
      qCov u t s * z ^ (card3 t) := by
  have hpart :
      (∑ d : Fin 6,
        ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t s = true ∧ card3 t = d.val),
          qCov u t s * z ^ d.val) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t s = true),
        qCov u t s * z ^ (card3 t) := by
    have hstep : ∀ d : Fin 6,
        (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t s = true ∧ card3 t = d.val),
          qCov u t s * z ^ d.val) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t s = true ∧ card3 t = d.val),
          qCov u t s * z ^ (card3 t) := by
      intro d
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2.2]
    simp_rw [hstep]
    rw [← Finset.sum_biUnion]
    · congr 1; ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hsub, _⟩ => hsub,
        fun hsub => ⟨⟨card3 t, Nat.lt_succ_of_le (card3_le_five t)⟩, hsub, rfl⟩⟩
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (Fin.ext (h₁.2.2.symm.trans h₂.2.2))
  rw [← hpart]
  unfold PPoly
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_mul]
  congr 1
  unfold cPoly coeffA0 coeffA1 qCov pDist
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro h _
  ring

lemma cPoly_nonneg {s : Fin 243} (hs : isReal3 s = true) (hs0 : s.val ≠ 0)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (d : Fin 6) : 0 ≤ cPoly s u d := by
  have ⟨h0, h1⟩ := (coeffA_props s hs hs0).2.2.2.2.1 d
  have h0' : (0 : ℝ) ≤ (coeffA0 s d : ℝ) := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ (coeffA1 s d : ℝ) := by exact_mod_cast h1
  unfold cPoly; nlinarith

lemma PPoly_ge_tenth {s : Fin 243} (hs : isReal3 s = true) (hs0 : s.val ≠ 0)
    {u z : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz : 0 ≤ z) :
    (1 / 10 : ℝ) ≤ PPoly s u z := by
  have h0_le : cPoly s u 0 ≤ PPoly s u z := by
    have h := Finset.single_le_sum (f := fun d : Fin 6 => cPoly s u d * z ^ d.val)
      (fun d _ => mul_nonneg (cPoly_nonneg hs hs0 hu0 hu1 d) (pow_nonneg hz d.val))
      (Finset.mem_univ (0 : Fin 6))
    simpa [PPoly] using h
  have ⟨ha0, ha1⟩ := (coeffA_props s hs hs0).1
  have ha0' : (2 : ℝ) ≤ (coeffA0 s 0 : ℝ) := by exact_mod_cast ha0
  have ha1' : (2 : ℝ) ≤ (coeffA1 s 0 : ℝ) := by exact_mod_cast ha1
  have hc0 : (1 / 10 : ℝ) ≤ cPoly s u 0 := by unfold cPoly; nlinarith
  exact hc0.trans h0_le

lemma PPoly_lipschitz {s : Fin 243} (hs : isReal3 s = true) (hs0 : s.val ≠ 0)
    {u₁ u₂ z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |PPoly s u₁ z - PPoly s u₂ z| ≤ 2 * |u₁ - u₂| := by
  have hdiff : PPoly s u₁ z - PPoly s u₂ z =
      (u₁ - u₂) * ((coeffA1 s 1 : ℝ) - (coeffA0 s 1 : ℝ)) / 20 * z := by
    unfold PPoly cPoly
    rw [← Finset.sum_sub_distrib]
    have hzero : ∀ d : Fin 6, d ≠ 1 →
        (((1 - u₁) * (coeffA0 s d : ℝ) + u₁ * (coeffA1 s d : ℝ)) / 20 * z ^ d.val -
         ((1 - u₂) * (coeffA0 s d : ℝ) + u₂ * (coeffA1 s d : ℝ)) / 20 * z ^ d.val) = 0 := by
      intro d hd
      have heq : (coeffA0 s d : ℝ) = (coeffA1 s d : ℝ) := by
        exact_mod_cast (coeffA_props s hs hs0).2.1 d hd
      rw [heq]; ring
    rw [Finset.sum_eq_single 1 (fun d _ hd => hzero d hd) (by simp)]
    simp only [Fin.val_one, pow_one]
    ring
  rw [hdiff, abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20),
    abs_of_nonneg hz0]
  have ⟨hb1, hb2⟩ := (coeffA_props s hs hs0).2.2.1
  have hb1' : (-40 : ℝ) ≤ (coeffA1 s 1 : ℝ) - (coeffA0 s 1 : ℝ) := by exact_mod_cast hb1
  have hb2' : (coeffA1 s 1 : ℝ) - (coeffA0 s 1 : ℝ) ≤ 40 := by exact_mod_cast hb2
  have habs : |(coeffA1 s 1 : ℝ) - (coeffA0 s 1 : ℝ)| ≤ 40 := abs_le.mpr ⟨hb1', hb2'⟩
  have h1 : |u₁ - u₂| * |(coeffA1 s 1 : ℝ) - (coeffA0 s 1 : ℝ)| / 20 ≤ |u₁ - u₂| * 40 / 20 := by
    gcongr
  have h2 : |u₁ - u₂| * 40 / 20 = 2 * |u₁ - u₂| := by ring
  nlinarith [abs_nonneg (u₁ - u₂)]

lemma PPoly_template_lower {s : Fin 243} (hs : isReal3 s = true) (hs0 : s.val ≠ 0)
    {u z : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz : 0 ≤ z) :
    (1 / 2 + z ≤ PPoly s u z) ∨
    (1 / 5 + (1 - u) * z + z ^ 2 ≤ PPoly s u z) ∨
    (1 / 10 + (1 / 2 + u / 2) * z + 3 / 2 * z ^ 2 + z ^ 3 ≤ PPoly s u z) ∨
    (1 / 5 + (1 / 2 + 3 / 2 * u) * z + z ^ 2 ≤ PPoly s u z) := by
  have hsum_ge : ∀ a0 a1 a2 a3 : ℝ,
      a0 ≤ cPoly s u 0 → a1 ≤ cPoly s u 1 → a2 ≤ cPoly s u 2 → a3 ≤ cPoly s u 3 →
      a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 ≤ PPoly s u z := by
    intro a0 a1 a2 a3 h0 h1 h2 h3
    unfold PPoly
    rw [Fin.sum_univ_six]
    have v0 : (0 : Fin 6).val = 0 := rfl
    have v1 : (1 : Fin 6).val = 1 := rfl
    have v2 : (2 : Fin 6).val = 2 := rfl
    have v3 : (3 : Fin 6).val = 3 := rfl
    have v4 : (4 : Fin 6).val = 4 := rfl
    have v5 : (5 : Fin 6).val = 5 := rfl
    rw [v0, v1, v2, v3, v4, v5]
    have h4 := mul_nonneg (cPoly_nonneg hs hs0 hu0 hu1 4) (pow_nonneg hz 4)
    have h5 := mul_nonneg (cPoly_nonneg hs hs0 hu0 hu1 5) (pow_nonneg hz 5)
    have h0' : a0 ≤ cPoly s u 0 * z ^ 0 := by simpa using h0
    have h1' : a1 * z ≤ cPoly s u 1 * z ^ 1 := by simpa using mul_le_mul_of_nonneg_right h1 hz
    have h2' : a2 * z ^ 2 ≤ cPoly s u 2 * z ^ 2 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hz 2)
    have h3' : a3 * z ^ 3 ≤ cPoly s u 3 * z ^ 3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hz 3)
    linarith
  rcases coeffA_templates s hs hs0 with
    ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h02, h10, h11, h12⟩ |
    ⟨h00, h01, h02, h03, h10, h11, h12, h13⟩ | ⟨h00, h01, h02, h10, h11, h12⟩
  · left
    have h0 : (1 / 2 : ℝ) ≤ cPoly s u 0 := by
      unfold cPoly
      have : (10 : ℝ) ≤ coeffA0 s 0 := by exact_mod_cast h00
      have : (10 : ℝ) ≤ coeffA1 s 0 := by exact_mod_cast h10
      nlinarith
    have h1 : (1 : ℝ) ≤ cPoly s u 1 := by
      unfold cPoly
      have : (20 : ℝ) ≤ coeffA0 s 1 := by exact_mod_cast h01
      have : (20 : ℝ) ≤ coeffA1 s 1 := by exact_mod_cast h11
      nlinarith
    have := hsum_ge (1 / 2) 1 0 0 h0 h1 (cPoly_nonneg hs hs0 hu0 hu1 2) (cPoly_nonneg hs hs0 hu0 hu1 3)
    linarith
  · right; left
    have h0 : (1 / 5 : ℝ) ≤ cPoly s u 0 := by
      unfold cPoly
      have : (4 : ℝ) ≤ coeffA0 s 0 := by exact_mod_cast h00
      have : (4 : ℝ) ≤ coeffA1 s 0 := by exact_mod_cast h10
      nlinarith
    have h1 : (1 - u : ℝ) ≤ cPoly s u 1 := by
      unfold cPoly
      have : (20 : ℝ) ≤ coeffA0 s 1 := by exact_mod_cast h01
      have : (0 : ℝ) ≤ coeffA1 s 1 := by exact_mod_cast h11
      nlinarith
    have h2 : (1 : ℝ) ≤ cPoly s u 2 := by
      unfold cPoly
      have : (20 : ℝ) ≤ coeffA0 s 2 := by exact_mod_cast h02
      have : (20 : ℝ) ≤ coeffA1 s 2 := by exact_mod_cast h12
      nlinarith
    have := hsum_ge (1 / 5) (1 - u) 1 0 h0 h1 h2 (cPoly_nonneg hs hs0 hu0 hu1 3)
    linarith
  · right; right; left
    have h0 : (1 / 10 : ℝ) ≤ cPoly s u 0 := by
      unfold cPoly
      have : (2 : ℝ) ≤ coeffA0 s 0 := by exact_mod_cast h00
      have : (2 : ℝ) ≤ coeffA1 s 0 := by exact_mod_cast h10
      nlinarith
    have h1 : (1 / 2 + u / 2 : ℝ) ≤ cPoly s u 1 := by
      unfold cPoly
      have : (10 : ℝ) ≤ coeffA0 s 1 := by exact_mod_cast h01
      have : (20 : ℝ) ≤ coeffA1 s 1 := by exact_mod_cast h11
      nlinarith
    have h2 : (3 / 2 : ℝ) ≤ cPoly s u 2 := by
      unfold cPoly
      have : (30 : ℝ) ≤ coeffA0 s 2 := by exact_mod_cast h02
      have : (30 : ℝ) ≤ coeffA1 s 2 := by exact_mod_cast h12
      nlinarith
    have h3 : (1 : ℝ) ≤ cPoly s u 3 := by
      unfold cPoly
      have : (20 : ℝ) ≤ coeffA0 s 3 := by exact_mod_cast h03
      have : (20 : ℝ) ≤ coeffA1 s 3 := by exact_mod_cast h13
      nlinarith
    simpa using hsum_ge (1 / 10) (1 / 2 + u / 2) (3 / 2) 1 h0 h1 h2 h3
  · right; right; right
    have h0 : (1 / 5 : ℝ) ≤ cPoly s u 0 := by
      unfold cPoly
      have : (4 : ℝ) ≤ coeffA0 s 0 := by exact_mod_cast h00
      have : (4 : ℝ) ≤ coeffA1 s 0 := by exact_mod_cast h10
      nlinarith
    have h1 : (1 / 2 + 3 / 2 * u : ℝ) ≤ cPoly s u 1 := by
      unfold cPoly
      have : (10 : ℝ) ≤ coeffA0 s 1 := by exact_mod_cast h01
      have : (40 : ℝ) ≤ coeffA1 s 1 := by exact_mod_cast h11
      nlinarith
    have h2 : (1 : ℝ) ≤ cPoly s u 2 := by
      unfold cPoly
      have : (20 : ℝ) ≤ coeffA0 s 2 := by exact_mod_cast h02
      have : (20 : ℝ) ≤ coeffA1 s 2 := by exact_mod_cast h12
      nlinarith
    have := hsum_ge (1 / 5) (1 / 2 + 3 / 2 * u) 1 0 h0 h1 h2 (cPoly_nonneg hs hs0 hu0 hu1 3)
    linarith

/-! ## Part 6: Pointwise lower bound `∀ z ∈ (0, 1], ∃ u ∈ [0, 1], ∀ s ≠ 0, log P - r0 log z ≥ δ` -/

lemma Qpoly_global_min {z : ℝ} (hz : 0 < z) :
    Real.log (Qpoly z0) - r0 * Real.log z0 ≤ Real.log (Qpoly z) - r0 * Real.log z := by
  let D0 : ℝ := 2 + 10 * z0 + 20 * z0 ^ 2 + 10 * z0 ^ 3
  have hD0 : 0 < D0 := by unfold D0; positivity [z0_pos]
  let w : Fin 4 → ℝ := ![2 / D0, 10 * z0 / D0, 20 * z0 ^ 2 / D0, 10 * z0 ^ 3 / D0]
  let y : Fin 4 → ℝ := fun k => (z / z0) ^ k.val
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := by
    intro k _
    fin_cases k <;> simp [w] <;> positivity [z0_pos, hD0]
  have hw_sum : ∑ k : Fin 4, w k = 1 := by
    rw [Fin.sum_univ_four]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hne : D0 ≠ 0 := hD0.ne'
    field_simp [hne]
    unfold D0; ring
  have hy_nn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ y k := by
    intro k _; positivity [hz, z0_pos]
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ w y hw_nn hw_sum hy_nn
  have v0 : (0 : Fin 4).val = 0 := rfl
  have v1 : (1 : Fin 4).val = 1 := rfl
  have v2 : (2 : Fin 4).val = 2 := rfl
  have v3 : (3 : Fin 4).val = 3 := rfl
  have hlhs : ∏ k : Fin 4, y k ^ w k = (z / z0) ^ r0 := by
    have h1 : ∀ k : Fin 4, y k ^ w k = (z / z0) ^ ((k.val : ℝ) * w k) := by
      intro k
      unfold y
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity [hz, z0_pos])]
    simp_rw [h1]
    rw [← Real.rpow_sum_of_pos (by positivity [hz, z0_pos])]
    congr 1
    rw [Fin.sum_univ_four, v0, v1, v2, v3]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, r0, D0]
    have hne : (2 + 10 * z0 + 20 * z0 ^ 2 + 10 * z0 ^ 3 : ℝ) ≠ 0 := hD0.ne'
    field_simp [hne]
    ring
  have hrhs : ∑ k : Fin 4, w k * y k = Qpoly z / Qpoly z0 := by
    rw [Fin.sum_univ_four]
    simp only [w, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      v0, v1, v2, v3, pow_zero, pow_one, Qpoly, D0]
    have hne : (2 + 10 * z0 + 20 * z0 ^ 2 + 10 * z0 ^ 3 : ℝ) ≠ 0 := hD0.ne'
    have hz0ne : z0 ≠ 0 := z0_pos.ne'
    field_simp [hne, hz0ne]
  rw [hlhs, hrhs] at ham
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hz z0_pos) r0) ham
  rw [Real.log_rpow (div_pos hz z0_pos), Real.log_div hz.ne' z0_pos.ne',
    Real.log_div (Qpoly_pos hz.le).ne' (Qpoly_pos z0_pos.le).ne'] at hlog
  linarith

lemma rpow_seven_tenths_le_tangent {z c C : ℝ} (hz : 0 < z) (hc : 0 < c) (hC : 0 ≤ C)
    (hCpow : c ^ 7 ≤ C ^ 10) :
    z ^ (7 / 10 : ℝ) ≤ C * (3 / 10 + 7 / 10 * (z / c)) := by
  have hc_rpow : c ^ (7 / 10 : ℝ) ≤ C := by
    have h1 : (c ^ (7 / 10 : ℝ)) ^ (10 : ℕ) ≤ C ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      have h7 : (7 / 10 : ℝ) * (10 : ℕ) = (7 : ℕ) := by norm_num
      rw [h7, Real.rpow_natCast]
      exact hCpow
    exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) hC h1
  have ham := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 3 / 10) (w₂ := 7 / 10) (p₁ := 1) (p₂ := z / c)
    (by norm_num) (by norm_num) (by norm_num) (div_nonneg hz.le hc.le) (by norm_num)
  rw [Real.one_rpow, one_mul, mul_one] at ham
  have hmul : z ^ (7 / 10 : ℝ) = c ^ (7 / 10 : ℝ) * (z / c) ^ (7 / 10 : ℝ) := by
    rw [Real.div_rpow hz.le hc.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc _).ne']
  rw [hmul]
  have h1 : c ^ (7 / 10 : ℝ) * (z / c) ^ (7 / 10 : ℝ) ≤
      c ^ (7 / 10 : ℝ) * (3 / 10 + 7 / 10 * (z / c)) :=
    mul_le_mul_of_nonneg_left ham (Real.rpow_nonneg hc.le _)
  have h2 : c ^ (7 / 10 : ℝ) * (3 / 10 + 7 / 10 * (z / c)) ≤
      C * (3 / 10 + 7 / 10 * (z / c)) :=
    mul_le_mul_of_nonneg_right hc_rpow (by positivity [hz, hc])
  exact h1.trans h2

lemma rpow_r0_le_seven_tenths {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    z ^ r0 ≤ z ^ (7 / 10 : ℝ) := by
  have hr : (7 / 10 : ℝ) ≤ r0 := by linarith [r0_bounds.1]
  exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1 hr

lemma log_one_zero_one_ge : (27 / 10000000 : ℝ) ≤ Real.log (101 / 100) := by
  have hlt : Real.exp (27 / 10000000 : ℝ) ≤ 101 / 100 := by
    have hbd := (exp_taylor_bounds (x := 27 / 10000000) (by norm_num) (by norm_num)).2
    have hnum : (∑ m ∈ Finset.range 9, (27 / 10000000 : ℝ) ^ m / (m.factorial : ℝ)) + 1 / 10 ^ 10 ≤
        101 / 100 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hbd.trans hnum
  exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 101 / 100)).mpr hlt

lemma exists_u_pointwise {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ s : Fin 243, isReal3 s = true → s.val ≠ 0 →
        (27 / 10000000 : ℝ) ≤ Real.log (PPoly s u z) - r0 * Real.log z := by
  by_cases hlo : z ≤ 1 / 10
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, fun s hs hs0 => ?_⟩
    have ht := rpow_seven_tenths_le_tangent (c := 1 / 10) (C := 1 / 5) hz0 (by norm_num)
      (by norm_num) (by norm_num)
    have hrp := (rpow_r0_le_seven_tenths hz0 hz1).trans ht
    have hP : (101 / 100 : ℝ) * z ^ r0 ≤ PPoly s 1 z := by
      have hlin : (101 / 100 : ℝ) * ((1 / 5 : ℝ) * (3 / 10 + 7 / 10 * (z / (1 / 10)))) ≤
          PPoly s 1 z := by
        rcases PPoly_template_lower hs hs0 (by norm_num) le_rfl hz0.le with h | h | h | h
        · nlinarith
        · nlinarith
        · nlinarith
        · nlinarith
      nlinarith
    have hlog := Real.log_le_log (by positivity [Real.rpow_pos_of_pos hz0 r0]) hP
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hz0 r0).ne', Real.log_rpow hz0] at hlog
    linarith [log_one_zero_one_ge]
  · push Not at hlo
    by_cases hhi : z ≤ 4 / 10
    · let u : ℝ := 1 / (15 * z) + 1 / 3 - z / 3 - 2 * z ^ 2 / 3
      have hu0 : 0 ≤ u := by
        have h1 : 1 / (15 * z) ≥ 1 / 6 := by
          rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        unfold u; nlinarith
      have hu1 : u ≤ 1 := by
        have h1 : 1 / (15 * z) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        unfold u; nlinarith
      refine ⟨u, ⟨hu0, hu1⟩, fun s hs hs0 => ?_⟩
      have hzu : z * u = 1 / 15 + z / 3 - z ^ 2 / 3 - 2 * z ^ 3 / 3 := by
        unfold u; field_simp [hz0.ne']
      have hPQ : Qpoly z ≤ PPoly s u z := by
        rcases PPoly_template_lower hs hs0 hu0 hu1 hz0.le with h | h | h | h
        · unfold Qpoly; nlinarith
        · unfold Qpoly; nlinarith [hzu]
        · unfold Qpoly; nlinarith [hzu]
        · unfold Qpoly; nlinarith [hzu]
      have hlog : Real.log (Qpoly z) ≤ Real.log (PPoly s u z) :=
        Real.log_le_log (Qpoly_pos hz0.le) hPQ
      linarith [Qpoly_global_min hz0, upper_log_gap]
    · push Not at hhi
      refine ⟨0, ⟨le_rfl, by norm_num⟩, fun s hs hs0 => ?_⟩
      have ht := rpow_seven_tenths_le_tangent (c := 1 / 2) (C := 62 / 100) hz0 (by norm_num)
        (by norm_num) (by norm_num)
      have hrp := (rpow_r0_le_seven_tenths hz0 hz1).trans ht
      have hP : (101 / 100 : ℝ) * z ^ r0 ≤ PPoly s 0 z := by
        have hlin : (101 / 100 : ℝ) * ((62 / 100 : ℝ) * (3 / 10 + 7 / 10 * (z / (1 / 2)))) ≤
            PPoly s 0 z := by
          rcases PPoly_template_lower hs hs0 le_rfl (by norm_num) hz0.le with h | h | h | h
          · nlinarith
          · nlinarith
          · nlinarith
          · nlinarith
        nlinarith
      have hlog := Real.log_le_log (by positivity [Real.rpow_pos_of_pos hz0 r0]) hP
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hz0 r0).ne', Real.log_rpow hz0] at hlog
      linarith [log_one_zero_one_ge]

end Conjectures.SampleCompression.PentagonProperRateAux
