import Mathlib

namespace PentagonRateProof

open Filter Topology

def rowCode : Fin 10 → Fin 32 :=
  ![3, 6, 11, 12, 13, 17, 21, 22, 24, 26]

def rowFn (i : Fin 10) (x : Fin 5) : Bool :=
  Nat.testBit (![3, 6, 11, 12, 13, 17, 21, 22, 24, 26] i : ℕ) x.val

def Budget (n k : ℕ) : Prop :=
  ∃ D : Finset ((Fin n × Fin 5) × Bool) → (Fin n × Fin 5) → Bool,
    (false = true → ∀ T, ∀ i, (fun x => D T (i, x)) ∈ Set.range rowFn) ∧
    ∀ S : Finset ((Fin n × Fin 5) × Bool),
      (∃ h : Fin n → Fin 5 → Bool, (∀ i, h i ∈ Set.range rowFn) ∧
        ∀ i x b, ((i, x), b) ∈ S → h i x = b) →
      ∃ T : Finset ((Fin n × Fin 5) × Bool), T ⊆ S ∧ T.card ≤ k ∧
        ∀ y b, (y, b) ∈ S → D T y = b

lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hale : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hsle : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hale (ih hs0 hsle) (Finset.prod_nonneg hs0) (ha0.trans hale)

lemma prod_le_one_of_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_of_nonneg h0 h1

lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contOn_finset_sum {α ι : Type*} [TopologicalSpace α] {t : Set α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma budget_trivial (n : ℕ) : Budget n (5 * n) := by
  classical
  refine ⟨fun T y => decide ((y, true) ∈ T), fun h => Bool.noConfusion h, ?_⟩
  intro S ⟨h, _, hS⟩
  refine ⟨S, Finset.Subset.refl _, ?_, ?_⟩
  · have hsub : S ⊆ Finset.univ.image (fun p : Fin n × Fin 5 => (p, h p.1 p.2)) := by
      intro ⟨⟨i, x⟩, b⟩ hmem
      refine Finset.mem_image.mpr ⟨(i, x), Finset.mem_univ _, ?_⟩
      have hb := hS i x b hmem
      simp [hb]
    calc S.card ≤ (Finset.univ.image (fun p : Fin n × Fin 5 => (p, h p.1 p.2))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n × Fin 5)).card := Finset.card_image_le
      _ = 5 * n := by simp [Fintype.card_prod]; ring
  · intro ⟨i, x⟩ b hmem
    have hb := hS i x b hmem
    cases b
    · simp only [decide_eq_false_iff_not]
      intro hmem'
      have hb' := hS i x true hmem'
      rw [hb] at hb'
      exact Bool.noConfusion hb'
    · simp [hmem]

noncomputable def optK (n : ℕ) : ℕ :=
  @Nat.find (Budget n) (Classical.decPred _) ⟨5 * n, budget_trivial n⟩

lemma optK_spec (n : ℕ) : Budget n (optK n) :=
  @Nat.find_spec (Budget n) (Classical.decPred _) ⟨5 * n, budget_trivial n⟩

lemma optK_min (n a : ℕ) (ha : Budget n a) : optK n ≤ a :=
  @Nat.find_min' (Budget n) (Classical.decPred _) ⟨5 * n, budget_trivial n⟩ a ha

lemma budget_add {m n km kn : ℕ} (hm : Budget m km) (hn : Budget n kn) :
    Budget (m + n) (km + kn) := by
  classical
  rcases hm with ⟨Dm, _, hDm⟩
  rcases hn with ⟨Dn, _, hDn⟩
  let splitL (A : Finset ((Fin (m + n) × Fin 5) × Bool)) : Finset ((Fin m × Fin 5) × Bool) :=
    Finset.univ.filter fun p : (Fin m × Fin 5) × Bool => ((Fin.castAdd n p.1.1, p.1.2), p.2) ∈ A
  let splitR (A : Finset ((Fin (m + n) × Fin 5) × Bool)) : Finset ((Fin n × Fin 5) × Bool) :=
    Finset.univ.filter fun p : (Fin n × Fin 5) × Bool => ((Fin.natAdd m p.1.1, p.1.2), p.2) ∈ A
  let D (T : Finset ((Fin (m + n) × Fin 5) × Bool)) (y : Fin (m + n) × Fin 5) : Bool :=
    if h : y.1.val < m then Dm (splitL T) (⟨y.1.val, h⟩, y.2)
    else Dn (splitR T) (⟨y.1.val - m, by omega⟩, y.2)
  refine ⟨D, fun h => Bool.noConfusion h, ?_⟩
  intro S ⟨h, hh, hS⟩
  have hL : ∃ h1 : Fin m → Fin 5 → Bool, (∀ i, h1 i ∈ Set.range rowFn) ∧
      ∀ i x b, ((i, x), b) ∈ splitL S → h1 i x = b := by
    refine ⟨fun i => h (Fin.castAdd n i), fun i => hh _, ?_⟩
    intro i x b hm'
    simp only [splitL, Finset.mem_filter, Finset.mem_univ, true_and] at hm'
    exact hS _ _ _ hm'
  have hR : ∃ h2 : Fin n → Fin 5 → Bool, (∀ i, h2 i ∈ Set.range rowFn) ∧
      ∀ i x b, ((i, x), b) ∈ splitR S → h2 i x = b := by
    refine ⟨fun i => h (Fin.natAdd m i), fun i => hh _, ?_⟩
    intro i x b hm'
    simp only [splitR, Finset.mem_filter, Finset.mem_univ, true_and] at hm'
    exact hS _ _ _ hm'
  rcases hDm (splitL S) hL with ⟨Tm, hTmSub, hTmCard, hTmOk⟩
  rcases hDn (splitR S) hR with ⟨Tn, hTnSub, hTnCard, hTnOk⟩
  let TL : Finset ((Fin (m + n) × Fin 5) × Bool) :=
    Tm.image fun p => ((Fin.castAdd n p.1.1, p.1.2), p.2)
  let TR : Finset ((Fin (m + n) × Fin 5) × Bool) :=
    Tn.image fun p => ((Fin.natAdd m p.1.1, p.1.2), p.2)
  refine ⟨TL ∪ TR, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hqL | hqR
    · rcases Finset.mem_image.mp hqL with ⟨p, hp, rfl⟩
      have hp' := hTmSub hp
      simp only [splitL, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      exact hp'
    · rcases Finset.mem_image.mp hqR with ⟨p, hp, rfl⟩
      have hp' := hTnSub hp
      simp only [splitR, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      exact hp'
  · have h1 : (TL ∪ TR).card ≤ TL.card + TR.card := Finset.card_union_le TL TR
    have h2 : TL.card ≤ Tm.card := Finset.card_image_le
    have h3 : TR.card ≤ Tn.card := Finset.card_image_le
    omega
  · have hspL : splitL (TL ∪ TR) = Tm := by
      ext ⟨⟨i, x⟩, b⟩
      simp only [splitL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        TL, TR, Finset.mem_image]
      constructor
      · rintro (⟨⟨⟨j, y⟩, c⟩, hmem, heq⟩ | ⟨⟨⟨j, y⟩, c⟩, _, heq⟩)
        · have hij : j = i := Fin.ext (congrArg (fun z : (Fin (m + n) × Fin 5) × Bool => z.1.1.val) heq)
          have hxy : y = x := congrArg (fun z : (Fin (m + n) × Fin 5) × Bool => z.1.2) heq
          have hbc : c = b := congrArg Prod.snd heq
          subst hij; subst hxy; subst hbc; exact hmem
        · exfalso
          have := congrArg (fun z : (Fin (m + n) × Fin 5) × Bool => z.1.1.val) heq
          dsimp at this; omega
      · intro hmem; exact Or.inl ⟨((i, x), b), hmem, rfl⟩
    have hspR : splitR (TL ∪ TR) = Tn := by
      ext ⟨⟨i, x⟩, b⟩
      simp only [splitR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        TL, TR, Finset.mem_image]
      constructor
      · rintro (⟨⟨⟨j, y⟩, c⟩, _, heq⟩ | ⟨⟨⟨j, y⟩, c⟩, hmem, heq⟩)
        · exfalso
          have := congrArg (fun z : (Fin (m + n) × Fin 5) × Bool => z.1.1.val) heq
          dsimp at this; omega
        · have hij : j = i := by
            have := congrArg (fun z : (Fin (m + n) × Fin 5) × Bool => z.1.1.val) heq
            dsimp at this; exact Fin.ext (by omega)
          have hxy : y = x := congrArg (fun z : (Fin (m + n) × Fin 5) × Bool => z.1.2) heq
          have hbc : c = b := congrArg Prod.snd heq
          subst hij; subst hxy; subst hbc; exact hmem
      · intro hmem; exact Or.inr ⟨((i, x), b), hmem, rfl⟩
    intro ⟨i, x⟩ b hmem
    dsimp [D]
    split_ifs with hi
    · rw [hspL]
      apply hTmOk (⟨i.val, hi⟩, x) b
      simp only [splitL, Finset.mem_filter, Finset.mem_univ, true_and]
      have : Fin.castAdd n ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [this]; exact hmem
    · rw [hspR]
      apply hTnOk (⟨i.val - m, by omega⟩, x) b
      simp only [splitR, Finset.mem_filter, Finset.mem_univ, true_and]
      have : Fin.natAdd m ⟨i.val - m, by omega⟩ = i := Fin.ext (by dsimp; omega)
      rw [this]; exact hmem

noncomputable def optKR (n : ℕ) : ℝ := (optK n : ℝ)

lemma optKR_subadditive : Subadditive optKR := by
  intro m n
  dsimp [optKR]
  exact_mod_cast optK_min (m + n) (optK m + optK n) (budget_add (optK_spec m) (optK_spec n))

lemma optKR_bddBelow : BddBelow (Set.range fun n : ℕ => optKR n / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def hEval (h : Fin 32) (x : Fin 5) : Bool :=
  Nat.testBit h.val x.val

lemma hEval_rowCode (i : Fin 10) (x : Fin 5) : hEval (rowCode i) x = rowFn i x := by
  revert i x; decide +kernel

def hCode (f : Fin 5 → Bool) : Fin 32 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
   (if f 3 then 8 else 0) + (if f 4 then 16 else 0), by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> decide⟩

lemma hEval_hCode (f : Fin 5 → Bool) (x : Fin 5) : hEval (hCode f) x = f x := by
  fin_cases x <;> cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;>
    cases h3 : f 3 <;> cases h4 : f 4 <;>
    simp [hEval, hCode, h0, h1, h2, h3, h4] <;> decide

lemma hCode_hEval (h : Fin 32) : hCode (hEval h) = h := by
  revert h; decide +kernel

def digit3 (s : Fin 243) (x : Fin 5) : Fin 3 :=
  ⟨(s.val / 3 ^ x.val) % 3, Nat.mod_lt _ (by decide)⟩

def mkS (d : Fin 5 → Fin 3) : Fin 243 :=
  ⟨(d 0).val + 3 * (d 1).val + 9 * (d 2).val + 27 * (d 3).val + 81 * (d 4).val, by
    have := (d 0).isLt; have := (d 1).isLt; have := (d 2).isLt
    have := (d 3).isLt; have := (d 4).isLt; omega⟩

lemma digit3_mkS (d : Fin 5 → Fin 3) (x : Fin 5) : digit3 (mkS d) x = d x := by
  have h0 := (d 0).isLt; have h1 := (d 1).isLt; have h2 := (d 2).isLt
  have h3 := (d 3).isLt; have h4 := (d 4).isLt
  fin_cases x <;> ext <;> dsimp [digit3, mkS] <;> omega

lemma mkS_digit3 (s : Fin 243) : mkS (digit3 s) = s := by
  ext; dsimp [mkS, digit3]; have := s.isLt; omega

lemma eq_of_digit3 {s t : Fin 243} (h : ∀ x, digit3 s x = digit3 t x) : s = t := by
  rw [← mkS_digit3 s, ← mkS_digit3 t]; congr 1; funext x; exact h x

def sEval (s : Fin 243) (x : Fin 5) : Option Bool :=
  match (digit3 s x).val with
  | 1 => some false
  | 2 => some true
  | _ => none

def optToFin3 : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def sCode (f : Fin 5 → Option Bool) : Fin 243 :=
  mkS (fun x => optToFin3 (f x))

lemma sEval_sCode (f : Fin 5 → Option Bool) (x : Fin 5) : sEval (sCode f) x = f x := by
  dsimp [sEval, sCode]
  rw [digit3_mkS]
  cases f x with
  | none => rfl
  | some b => cases b <;> rfl

lemma eq_of_sEval {s t : Fin 243} (h : ∀ x, sEval s x = sEval t x) : s = t := by
  apply eq_of_digit3
  intro x
  have hx := h x
  dsimp [sEval] at hx
  have h1 := (digit3 s x).isLt
  have h2 := (digit3 t x).isLt
  ext
  rcases hv1 : (digit3 s x).val with _ | _ | _ | k1 <;>
    rcases hv2 : (digit3 t x).val with _ | _ | _ | k2 <;>
    simp [hv1, hv2] at hx ⊢ <;> omega

def sSub (t s : Fin 243) : Bool :=
  (List.finRange 5).all fun x =>
    match (digit3 t x).val with
    | 0 => true
    | d => (digit3 s x).val == d

def sCompat (s : Fin 243) (h : Fin 32) : Bool :=
  (List.finRange 5).all fun x =>
    match (digit3 s x).val with
    | 1 => !hEval h x
    | 2 => hEval h x
    | _ => true

def sReal (s : Fin 243) : Bool :=
  (List.finRange 10).any fun i => sCompat s (rowCode i)

def sSz (s : Fin 243) : ℕ :=
  ((List.finRange 5).filter fun x => (digit3 s x).val != 0).length

lemma sSz_le_five (s : Fin 243) : sSz s ≤ 5 := by
  dsimp [sSz]
  calc ((List.finRange 5).filter _).length ≤ (List.finRange 5).length := List.length_filter_le _ _
    _ = 5 := by simp

lemma sSz_zero : sSz 0 = 0 := by decide

lemma sSub_iff (t s : Fin 243) :
    sSub t s = true ↔ ∀ x b, sEval t x = some b → sEval s x = some b := by
  simp only [sSub, List.all_eq_true, List.mem_finRange, true_implies, sEval]
  constructor
  · intro h x b ht
    have hx := h x
    have hlt := (digit3 t x).isLt
    rcases hv : (digit3 t x).val with _ | _ | _ | k
    · rw [hv] at ht; simp at ht
    · rw [hv] at ht hx; simp at ht hx; simp [hx, ht]
    · rw [hv] at ht hx; simp at ht hx; simp [hx, ht]
    · omega
  · intro h x
    have hlt := (digit3 t x).isLt
    rcases hv : (digit3 t x).val with _ | _ | _ | k
    · rfl
    · have hs := h x false (by simp [hv])
      have hlt2 := (digit3 s x).isLt
      rcases hv2 : (digit3 s x).val with _ | _ | _ | k2
      · rw [hv2] at hs; simp at hs
      · simp
      · rw [hv2] at hs; simp at hs
      · omega
    · have hs := h x true (by simp [hv])
      have hlt2 := (digit3 s x).isLt
      rcases hv2 : (digit3 s x).val with _ | _ | _ | k2
      · rw [hv2] at hs; simp at hs
      · rw [hv2] at hs; simp at hs
      · simp
      · omega
    · omega

lemma sCompat_iff (s : Fin 243) (h : Fin 32) :
    sCompat s h = true ↔ ∀ x b, sEval s x = some b → hEval h x = b := by
  simp only [sCompat, List.all_eq_true, List.mem_finRange, true_implies, sEval]
  constructor
  · intro hc x b hs
    have hx := hc x
    have hlt := (digit3 s x).isLt
    rcases hv : (digit3 s x).val with _ | _ | _ | k
    · rw [hv] at hs; simp at hs
    · rw [hv] at hs hx; simp at hs hx; subst hs; exact hx
    · rw [hv] at hs hx; simp at hs hx; subst hs; exact hx
    · omega
  · intro hc x
    have hlt := (digit3 s x).isLt
    rcases hv : (digit3 s x).val with _ | _ | _ | k
    · rfl
    · have := hc x false (by simp [hv]); simp [this]
    · have := hc x true (by simp [hv]); simp [this]
    · omega

lemma sReal_iff (s : Fin 243) :
    sReal s = true ↔ ∃ h : Fin 5 → Bool, h ∈ Set.range rowFn ∧ ∀ x b, sEval s x = some b → h x = b := by
  simp only [sReal, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨rowFn i, ⟨i, rfl⟩, fun x b hxb => ?_⟩
    rw [← hEval_rowCode i x]
    exact (sCompat_iff s (rowCode i)).mp hi x b hxb
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    refine ⟨i, (sCompat_iff s (rowCode i)).mpr fun x b hxb => ?_⟩
    rw [hEval_rowCode i x]
    exact hi x b hxb

lemma sSub_zero (t : Fin 243) : sSub t 0 = true ↔ t = 0 := by
  revert t; decide +kernel

lemma sSub_refl (s : Fin 243) : sSub s s = true := by
  revert s; decide +kernel

def toSample {n : ℕ} (S : Fin n → Fin 243) : Finset ((Fin n × Fin 5) × Bool) :=
  Finset.univ.filter fun p => sEval (S p.1.1) p.1.2 = some p.2

lemma mem_toSample {n : ℕ} (S : Fin n → Fin 243) (i : Fin n) (x : Fin 5) (b : Bool) :
    ((i, x), b) ∈ toSample S ↔ sEval (S i) x = some b := by
  simp [toSample]

lemma toSample_injective {n : ℕ} : Function.Injective (@toSample n) := by
  intro S1 S2 h
  funext i
  apply eq_of_sEval
  intro x
  cases h1 : sEval (S1 i) x with
  | none =>
    cases h2 : sEval (S2 i) x with
    | none => rfl
    | some b =>
      have hm : ((i, x), b) ∈ toSample S2 := (mem_toSample S2 i x b).mpr h2
      rw [← h, mem_toSample] at hm
      rw [h1] at hm; simp at hm
  | some b =>
    have hm : ((i, x), b) ∈ toSample S1 := (mem_toSample S1 i x b).mpr h1
    rw [h, mem_toSample] at hm
    exact hm.symm

lemma toSample_realizable {n : ℕ} (S : Fin n → Fin 243) (hS : ∀ i, sReal (S i) = true) :
    ∃ h : Fin n → Fin 5 → Bool, (∀ i, h i ∈ Set.range rowFn) ∧
      ∀ i x b, ((i, x), b) ∈ toSample S → h i x = b := by
  choose h hh hok using fun i => (sReal_iff (S i)).mp (hS i)
  exact ⟨h, hh, fun i x b hm => hok i x b ((mem_toSample S i x b).mp hm)⟩

lemma card_sEval_eq_sSz (s : Fin 243) :
    (Finset.univ.filter fun q : Fin 5 × Bool => sEval s q.1 = some q.2).card = sSz s := by
  revert s; decide +kernel

lemma card_toSample {n : ℕ} (S : Fin n → Fin 243) :
    (toSample S).card = ∑ i : Fin n, sSz (S i) := by
  have h1 : toSample S = Finset.univ.biUnion fun i : Fin n =>
      (Finset.univ.filter fun q : Fin 5 × Bool => sEval (S i) q.1 = some q.2).image
        fun q => ((i, q.1), q.2) := by
    ext ⟨⟨i, x⟩, b⟩
    simp [toSample]
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective]
    · exact card_sEval_eq_sSz (S i)
    · intro ⟨x1, b1⟩ ⟨x2, b2⟩ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1.2 heq.2
  · intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨q1, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨q2, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    exact hij heq.1.1.symm

lemma exists_of_realizable_sample {n : ℕ} (S : Finset ((Fin n × Fin 5) × Bool))
    (hreal : ∃ h : Fin n → Fin 5 → Bool, (∀ i, h i ∈ Set.range rowFn) ∧
      ∀ i x b, ((i, x), b) ∈ S → h i x = b) :
    ∃ S' : Fin n → Fin 243, (∀ i, sReal (S' i) = true) ∧ toSample S' = S := by
  classical
  rcases hreal with ⟨h, hh, hS⟩
  let f (i : Fin n) (x : Fin 5) : Option Bool :=
    if ((i, x), false) ∈ S then some false
    else if ((i, x), true) ∈ S then some true
    else none
  refine ⟨fun i => sCode (f i), ?_, ?_⟩
  · intro i
    rw [sReal_iff]
    refine ⟨h i, hh i, ?_⟩
    intro x b hb
    rw [sEval_sCode] at hb
    dsimp [f] at hb
    split_ifs at hb with h0 h1
    · simp only [Option.some.injEq] at hb; subst hb; exact hS i x false h0
    · simp only [Option.some.injEq] at hb; subst hb; exact hS i x true h1
  · ext ⟨⟨i, x⟩, b⟩
    rw [mem_toSample, sEval_sCode]
    dsimp [f]
    split_ifs with h0 h1
    · constructor
      · intro hb; simp only [Option.some.injEq] at hb; subst hb; exact h0
      · intro hm
        have hb0 := hS i x false h0
        have hbb := hS i x b hm
        rw [hb0] at hbb; simp [hbb]
    · constructor
      · intro hb; simp only [Option.some.injEq] at hb; subst hb; exact h1
      · intro hm
        cases b
        · exact (h0 hm).elim
        · rfl
    · constructor
      · intro hb; simp at hb
      · intro hm
        cases b
        · exact (h0 hm).elim
        · exact (h1 hm).elim

lemma exists_sub_toSample {n : ℕ} (S : Fin n → Fin 243)
    (T : Finset ((Fin n × Fin 5) × Bool)) (hTS : T ⊆ toSample S) :
    ∃ T' : Fin n → Fin 243, (∀ i, sSub (T' i) (S i) = true) ∧ toSample T' = T := by
  classical
  let f (i : Fin n) (x : Fin 5) : Option Bool :=
    if ((i, x), false) ∈ T then some false
    else if ((i, x), true) ∈ T then some true
    else none
  refine ⟨fun i => sCode (f i), ?_, ?_⟩
  · intro i
    rw [sSub_iff]
    intro x b hb
    rw [sEval_sCode] at hb
    dsimp [f] at hb
    split_ifs at hb with h0 h1
    · simp only [Option.some.injEq] at hb; subst hb
      exact (mem_toSample S i x false).mp (hTS h0)
    · simp only [Option.some.injEq] at hb; subst hb
      exact (mem_toSample S i x true).mp (hTS h1)
  · ext ⟨⟨i, x⟩, b⟩
    rw [mem_toSample, sEval_sCode]
    dsimp [f]
    split_ifs with h0 h1
    · constructor
      · intro hb; simp only [Option.some.injEq] at hb; subst hb; exact h0
      · intro hm
        have h1' := (mem_toSample S i x false).mp (hTS h0)
        have h2' := (mem_toSample S i x b).mp (hTS hm)
        rw [h1'] at h2'; simp only [Option.some.injEq] at h2'; simp [h2']
    · constructor
      · intro hb; simp only [Option.some.injEq] at hb; subst hb; exact h1
      · intro hm
        cases b
        · exact (h0 hm).elim
        · rfl
    · constructor
      · intro hb; simp at hb
      · intro hm
        cases b
        · exact (h0 hm).elim
        · exact (h1 hm).elim

lemma toSample_subset_of_sSub {n : ℕ} {T S : Fin n → Fin 243}
    (h : ∀ i, sSub (T i) (S i) = true) : toSample T ⊆ toSample S := by
  intro ⟨⟨i, x⟩, b⟩ hm
  rw [mem_toSample] at hm ⊢
  exact (sSub_iff (T i) (S i)).mp (h i) x b hm

def permD5 (g : Fin 10) (x : Fin 5) : Fin 5 :=
  if g.val < 5 then ⟨(x.val + g.val) % 5, Nat.mod_lt _ (by decide)⟩
  else ⟨(5 - x.val + (g.val - 5)) % 5, Nat.mod_lt _ (by decide)⟩

def permD5Inv (g : Fin 10) (y : Fin 5) : Fin 5 :=
  if g.val < 5 then ⟨(y.val + (5 - g.val)) % 5, Nat.mod_lt _ (by decide)⟩
  else ⟨(5 - y.val + (g.val - 5)) % 5, Nat.mod_lt _ (by decide)⟩

lemma permD5_inv_left (g : Fin 10) (x : Fin 5) : permD5Inv g (permD5 g x) = x := by
  revert g x; decide +kernel

lemma permD5_inv_right (g : Fin 10) (y : Fin 5) : permD5 g (permD5Inv g y) = y := by
  revert g y; decide +kernel

lemma permD5Inv_comp (g1 g2 : Fin 10) :
    ∃ g3 : Fin 10, ∀ y : Fin 5, permD5Inv g2 (permD5Inv g1 y) = permD5Inv g3 y := by
  revert g1 g2; decide +kernel

def actS (g : Fin 10) (s : Fin 243) : Fin 243 :=
  mkS (fun y => digit3 s (permD5Inv g y))

def actH (g : Fin 10) (h : Fin 32) : Fin 32 :=
  hCode (fun y => hEval h (permD5Inv g y))

lemma digit3_actS (g : Fin 10) (s : Fin 243) (y : Fin 5) :
    digit3 (actS g s) y = digit3 s (permD5Inv g y) :=
  digit3_mkS _ y

lemma hEval_actH (g : Fin 10) (h : Fin 32) (y : Fin 5) :
    hEval (actH g h) y = hEval h (permD5Inv g y) :=
  hEval_hCode _ y

lemma actS_comp (g1 g2 : Fin 10) :
    ∃ g3 : Fin 10, ∀ s : Fin 243, actS g1 (actS g2 s) = actS g3 s := by
  rcases permD5Inv_comp g1 g2 with ⟨g3, hg3⟩
  refine ⟨g3, fun s => eq_of_digit3 fun y => ?_⟩
  rw [digit3_actS, digit3_actS, digit3_actS, hg3]

lemma actS_actH_comp (g1 g2 : Fin 10) :
    ∃ g3 : Fin 10, (∀ s : Fin 243, actS g1 (actS g2 s) = actS g3 s) ∧
      (∀ h : Fin 32, actH g1 (actH g2 h) = actH g3 h) := by
  rcases permD5Inv_comp g1 g2 with ⟨g3, hg3⟩
  refine ⟨g3, fun s => eq_of_digit3 fun y => ?_, fun h => ?_⟩
  · rw [digit3_actS, digit3_actS, digit3_actS, hg3]
  · rw [← hCode_hEval (actH g1 (actH g2 h)), ← hCode_hEval (actH g3 h)]
    congr 1; funext y; rw [hEval_actH, hEval_actH, hEval_actH, hg3]

lemma actS_actH_inv (g : Fin 10) :
    ∃ g' : Fin 10, (∀ s : Fin 243, actS g' (actS g s) = s) ∧
      (∀ h : Fin 32, actH g' (actH g h) = h) ∧
      (∀ s : Fin 243, actS g (actS g' s) = s) ∧
      (∀ h : Fin 32, actH g (actH g' h) = h) := by
  have hex : ∀ g : Fin 10, ∃ g' : Fin 10,
      (∀ y : Fin 5, permD5Inv g (permD5Inv g' y) = y) ∧
      (∀ y : Fin 5, permD5Inv g' (permD5Inv g y) = y) := by decide +kernel
  rcases hex g with ⟨g', h1, h2⟩
  refine ⟨g', fun s => eq_of_digit3 fun y => ?_, fun h => ?_,
    fun s => eq_of_digit3 fun y => ?_, fun h => ?_⟩
  · rw [digit3_actS, digit3_actS, h1]
  · rw [← hCode_hEval (actH g' (actH g h))]; nth_rw 2 [← hCode_hEval h]
    congr 1; funext y; rw [hEval_actH, hEval_actH, h1]
  · rw [digit3_actS, digit3_actS, h2]
  · rw [← hCode_hEval (actH g (actH g' h))]; nth_rw 2 [← hCode_hEval h]
    congr 1; funext y; rw [hEval_actH, hEval_actH, h2]

lemma actS_bijective (g : Fin 10) : Function.Bijective (actS g) := by
  rcases actS_actH_inv g with ⟨g', h1, _, h2, _⟩
  exact Function.bijective_iff_has_inverse.mpr ⟨actS g', h1, h2⟩

lemma actH_bijective (g : Fin 10) : Function.Bijective (actH g) := by
  rcases actS_actH_inv g with ⟨g', _, h1, _, h2⟩
  exact Function.bijective_iff_has_inverse.mpr ⟨actH g', h1, h2⟩

lemma sSub_actS (g : Fin 10) (t s : Fin 243) : sSub (actS g t) (actS g s) = sSub t s := by
  apply Bool.eq_iff_iff.mpr
  simp only [sSub, List.all_eq_true, List.mem_finRange, true_implies, digit3_actS]
  constructor
  · intro h x; have := h (permD5 g x); rwa [permD5_inv_left] at this
  · intro h y; exact h (permD5Inv g y)

lemma sCompat_act (g : Fin 10) (s : Fin 243) (h : Fin 32) :
    sCompat (actS g s) (actH g h) = sCompat s h := by
  apply Bool.eq_iff_iff.mpr
  simp only [sCompat, List.all_eq_true, List.mem_finRange, true_implies, digit3_actS, hEval_actH]
  constructor
  · intro hc x; have := hc (permD5 g x); rwa [permD5_inv_left] at this
  · intro hc y; exact hc (permD5Inv g y)

lemma sSz_eq_sum (a : Fin 243) :
    sSz a = ∑ x : Fin 5, if (digit3 a x).val != 0 then 1 else 0 := by
  revert a; decide +kernel

lemma sSz_actS (g : Fin 10) (s : Fin 243) : sSz (actS g s) = sSz s := by
  rw [sSz_eq_sum, sSz_eq_sum]
  refine Fintype.sum_equiv ⟨permD5Inv g, permD5 g, permD5_inv_right g, permD5_inv_left g⟩ _ _ fun y => ?_
  simp [digit3_actS]

lemma rowCode_actH (g : Fin 10) (i : Fin 10) :
    ∃ j : Fin 10, actH g (rowCode i) = rowCode j := by
  revert g i; decide +kernel

lemma sReal_actS (g : Fin 10) (s : Fin 243) : sReal (actS g s) = sReal s := by
  apply Bool.eq_iff_iff.mpr
  simp only [sReal, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    rcases actS_actH_inv g with ⟨g', _, _, _, hg2⟩
    rcases rowCode_actH g' i with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [← sCompat_act g s (rowCode j), ← hj, hg2]
    exact hi
  · rintro ⟨i, hi⟩
    rcases rowCode_actH g i with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [← hj, sCompat_act]
    exact hi

def canonS (s : Fin 243) : ℕ :=
  (List.finRange 10).foldl (fun acc g => min acc (actS g s).val) 243

def canonPairCode (t : Fin 243) (h : Fin 32) : ℕ :=
  (List.finRange 10).foldl (fun acc g => min acc ((actS g t).val * 32 + (actH g h).val)) (243 * 32)

lemma foldl_min_le_init (f : Fin 10 → ℕ) (init : ℕ) :
    ∀ l : List (Fin 10), l.foldl (fun acc g => min acc (f g)) init ≤ init
  | [] => le_rfl
  | x :: xs => (foldl_min_le_init f (min init (f x)) xs).trans (min_le_left _ _)

lemma foldl_min_le_mem (f : Fin 10 → ℕ) (init : ℕ) :
    ∀ (l : List (Fin 10)) (g : Fin 10), g ∈ l → l.foldl (fun acc x => min acc (f x)) init ≤ f g
  | [], _, h => by simp at h
  | x :: xs, g, h => by
    simp only [List.foldl_cons, List.mem_cons] at h ⊢
    rcases h with rfl | hmem
    · exact (foldl_min_le_init f (min init (f g)) xs).trans (min_le_right _ _)
    · exact foldl_min_le_mem f (min init (f x)) xs g hmem

lemma le_foldl_min (f : Fin 10 → ℕ) (init b : ℕ) :
    ∀ l : List (Fin 10), b ≤ init → (∀ g ∈ l, b ≤ f g) →
      b ≤ l.foldl (fun acc x => min acc (f x)) init
  | [], hi, _ => hi
  | x :: xs, hi, hf => by
    simp only [List.foldl_cons]
    exact le_foldl_min f (min init (f x)) b xs (le_min hi (hf x (List.mem_cons_self ..)))
      fun g hg => hf g (List.mem_cons_of_mem x hg)

lemma canonS_act (g : Fin 10) (s : Fin 243) : canonS (actS g s) = canonS s := by
  dsimp [canonS]
  apply le_antisymm
  · refine le_foldl_min _ _ _ _ (foldl_min_le_init _ _ _) fun g1 _ => ?_
    rcases actS_actH_inv g with ⟨g', hg', _, _, _⟩
    rcases actS_comp g1 g' with ⟨g2, hg2⟩
    have h1 := foldl_min_le_mem (fun x => (actS x (actS g s)).val) 243 (List.finRange 10) g2
      (List.mem_finRange g2)
    rw [← hg2 (actS g s), hg'] at h1
    exact h1
  · refine le_foldl_min _ _ _ _ (foldl_min_le_init _ _ _) fun g1 _ => ?_
    rcases actS_comp g1 g with ⟨g2, hg2⟩
    have h1 := foldl_min_le_mem (fun x => (actS x s).val) 243 (List.finRange 10) g2
      (List.mem_finRange g2)
    rw [← hg2 s] at h1
    exact h1

lemma canonPairCode_act (g : Fin 10) (t : Fin 243) (h : Fin 32) :
    canonPairCode (actS g t) (actH g h) = canonPairCode t h := by
  dsimp [canonPairCode]
  apply le_antisymm
  · refine le_foldl_min _ _ _ _ (foldl_min_le_init _ _ _) fun g1 _ => ?_
    rcases actS_actH_inv g with ⟨g', hts, hhs, _, _⟩
    rcases actS_actH_comp g1 g' with ⟨g2, hg2s, hg2h⟩
    have h1 := foldl_min_le_mem (fun x => (actS x (actS g t)).val * 32 + (actH x (actH g h)).val)
      (243 * 32) (List.finRange 10) g2 (List.mem_finRange g2)
    rw [← hg2s (actS g t), ← hg2h (actH g h), hts, hhs] at h1
    exact h1
  · refine le_foldl_min _ _ _ _ (foldl_min_le_init _ _ _) fun g1 _ => ?_
    rcases actS_actH_comp g1 g with ⟨g2, hg2s, hg2h⟩
    have h1 := foldl_min_le_mem (fun x => (actS x t).val * 32 + (actH x h).val)
      (243 * 32) (List.finRange 10) g2 (List.mem_finRange g2)
    rw [← hg2s t, ← hg2h h] at h1
    exact h1

def orbReps : Fin 26 -> Fin 243 := ![0,1,2,4,5,8,10,11,13,14,16,17,20,23,32,35,38,41,44,47,50,52,62,71,125,152]
def wOrb : Fin 26 -> Nat := ![0,0,0,0,0,3,1,0,3,2,3,1,0,0,1,1,0,1,1,2,1,0,1,1,0,0]
def mOrb : Fin 26 -> Nat := ![20,12,12,8,8,8,8,6,5,4,5,2,6,2,2,3,2,1,1,4,1,0,3,1,0,0]
def qLookup (k : Fin 6) (c : Nat) : Nat := match k.val with
| 0 => match c with | 3 => 10882036 | 11 => 8747589 | 15 => 248289 | 31 => 610430 | 32 => 1187542 | 34 => 470767 | 44 => 81745190 | 54 => 8062867 | 75 => 3967771 | 77 => 92064458 | 140 => 50000000 | 169 => 98597010 | 185 => 1402990 | 259 => 40281838 | 267 => 59718162 | 344 => 100000000 | 363 => 1587034 | 369 => 21593429 | 371 => 4488449 | 377 => 72331088 | 440 => 100000000 | 465 => 100000000 | 538 => 100000000 | 563 => 100000000 | 653 => 50000000 | 765 => 100000000 | 1025 => 58584655 | 1029 => 41415345 | 1123 => 100000000 | 1235 => 100000000 | 1329 => 100000000 | 1411 => 100000000 | 1525 => 100000000 | 1621 => 100000000 | 1670 => 100000000 | 1995 => 100000000 | 2283 => 100000000 | 4003 => 100000000 | 4875 => 100000000 | _ => 0
| 1 => match c with | 0 => 611730 | 3 => 10349876 | 11 => 8908906 | 15 => 618872 | 38 => 6744214 | 42 => 9450 | 44 => 77116032 | 50 => 6797022 | 54 => 1289809 | 75 => 10034550 | 77 => 79930900 | 140 => 50000000 | 169 => 100000000 | 259 => 65464553 | 267 => 34535447 | 344 => 58580999 | 346 => 41419001 | 369 => 8613744 | 377 => 91386256 | 440 => 100000000 | 465 => 100000000 | 538 => 100000000 | 547 => 39050753 | 571 => 60949247 | 653 => 50000000 | 741 => 50030968 | 765 => 49969032 | 1029 => 30814957 | 1041 => 69185043 | 1123 => 100000000 | 1219 => 50000000 | 1329 => 100000000 | 1411 => 100000000 | 1525 => 100000000 | 1621 => 100000000 | 1670 => 100000000 | 1995 => 100000000 | 2283 => 100000000 | 4003 => 100000000 | 4875 => 100000000 | _ => 0
| 2 => match c with | 0 => 693832 | 1 => 24965 | 3 => 10036875 | 11 => 9303275 | 15 => 484756 | 31 => 56813 | 38 => 8749691 | 44 => 75773450 | 50 => 6727168 | 67 => 259187 | 71 => 175744 | 75 => 10308009 | 77 => 76576147 | 83 => 602971 | 87 => 667501 | 140 => 50000000 | 169 => 100000000 | 259 => 67403259 | 267 => 32596741 | 344 => 46583961 | 346 => 53416039 | 369 => 6648148 | 377 => 93351852 | 440 => 100000000 | 465 => 100000000 | 538 => 100000000 | 563 => 43935095 | 571 => 56064905 | 653 => 50000000 | 765 => 100000000 | 1025 => 29152759 | 1029 => 70847241 | 1123 => 100000000 | 1217 => 99999318 | 1235 => 682 | 1329 => 100000000 | 1411 => 100000000 | 1525 => 100000000 | 1621 => 100000000 | 1670 => 100000000 | 1995 => 100000000 | 2283 => 100000000 | 4003 => 100000000 | 4875 => 100000000 | _ => 0
| 3 => match c with | 0 => 768440 | 3 => 9999715 | 5 => 101519 | 11 => 8984934 | 15 => 760144 | 38 => 8613417 | 42 => 31159 | 44 => 73056922 | 50 => 8543386 | 54 => 555270 | 67 => 1726351 | 75 => 11216276 | 77 => 74114746 | 140 => 50000000 | 169 => 100000000 | 259 => 65378209 | 267 => 34621791 | 344 => 67420611 | 346 => 32579389 | 369 => 4481447 | 377 => 95518553 | 440 => 100000000 | 465 => 100000000 | 538 => 100000000 | 571 => 100000000 | 653 => 50000000 | 741 => 56131703 | 765 => 43868297 | 1029 => 100000000 | 1123 => 100000000 | 1217 => 43878626 | 1235 => 56121374 | 1329 => 100000000 | 1411 => 100000000 | 1525 => 100000000 | 1621 => 100000000 | 1670 => 100000000 | 1995 => 100000000 | 2283 => 100000000 | 4003 => 100000000 | 4875 => 100000000 | _ => 0
| 4 => match c with | 3 => 10117975 | 7 => 1032652 | 11 => 7636581 | 15 => 1212792 | 34 => 3998168 | 38 => 11878534 | 44 => 51629623 | 50 => 15632979 | 54 => 491997 | 75 => 18174062 | 77 => 63651876 | 132 => 27550349 | 140 => 22449651 | 161 => 48572987 | 173 => 21569135 | 177 => 17511474 | 185 => 12346404 | 259 => 93807092 | 263 => 3096454 | 328 => 26287110 | 344 => 46012303 | 346 => 1413477 | 361 => 26760163 | 377 => 73239837 | 416 => 100000000 | 457 => 61356119 | 473 => 38643881 | 522 => 50000000 | 563 => 100000000 | 653 => 50000000 | 741 => 100000000 | 1029 => 100000000 | 1127 => 50000000 | 1217 => 32415627 | 1235 => 67584373 | 1329 => 100000000 | 1411 => 100000000 | 1509 => 100000000 | 1621 => 100000000 | 1686 => 100000000 | 1999 => 49287029 | 2015 => 1425942 | 2283 => 100000000 | 4003 => 100000000 | 4875 => 100000000 | _ => 0
| 5 => match c with | 0 => 7331750 | 1 => 2699467 | 3 => 5000000 | 11 => 5000000 | 15 => 5834183 | 62 => 100000000 | 95 => 100000000 | 128 => 100000000 | 185 => 100000000 | 267 => 85377234 | 271 => 7311383 | 320 => 100000000 | 371 => 2037354 | 379 => 97962646 | 416 => 100000000 | 473 => 100000000 | 514 => 100000000 | 563 => 100000000 | 671 => 100000000 | 765 => 100000000 | 1025 => 8831085 | 1029 => 91168915 | 1127 => 50000000 | 1235 => 100000000 | 1329 => 100000000 | 1411 => 100000000 | 1511 => 100000000 | 1621 => 100000000 | 1686 => 100000000 | 2015 => 100000000 | 2283 => 100000000 | 4003 => 100000000 | 4875 => 100000000 | _ => 0
| _ => 0
def qPolyRow (k : Fin 6) (oi : Fin 25) : List Nat := match k.val with
| 0 => match oi.val with | 0 => [50389575,100000000,0,0,0,0] | 1 => [49610425,100000000,0,0,0,0] | 2 => [21764072,166806998,100000000,0,0,0] | 3 => [28625503,112628730,100000000,0,0,0] | 4 => [20984922,7935542,100000000,0,0,0] | 5 => [19629625,20383886,100000000,0,0,0] | 6 => [30759950,93775828,100000000,0,0,0] | 7 => [10882036,86249350,200000000,100000000,0,0] | 8 => [10882036,82215957,243924517,100000000,0,0] | 9 => [8747589,109131726,197194020,100000000,0,0] | 10 => [19877914,15998409,107478473,100000000,0,0] | 11 => [18850475,192064458,100000000,0,0,0] | 12 => [17743467,208190192,100000000,100000000,0,0] | 13 => [19629625,20564272,101587034,100000000,0,0] | 14 => [11130325,81745190,237107770,100000000,0,0] | 15 => [21764072,163490380,152163756,100000000,0,0] | 16 => [10882036,82215957,221593429,258584655,100000000,0] | 17 => [10882036,81745190,216179672,400000000,100000000,0] | 18 => [8995878,104095096,223918122,100000000,0,0] | 19 => [8747589,112157963,150184044,241415345,100000000,0] | 20 => [19629625,24061276,203174068,0,100000000,0] | 21 => [9854597,100000000,159718162,100000000,0,0] | 22 => [8995878,108062867,161305196,300000000,100000000,0] | 23 => [10882036,81745190,283468696,400000000,500000000,100000000] | 24 => [8747589,116125734,162892230,400000000,400000000,100000000] | _ => []
| 1 => match oi.val with | 0 => [50098042,100000000,0,0,0,0] | 1 => [49901958,100000000,0,0,0,0] | 2 => [21311482,167739392,100000000,0,0,0] | 3 => [28786560,106095754,100000000,0,0,0] | 4 => [21115398,20069100,100000000,0,0,0] | 5 => [19870512,29680990,100000000,0,0,0] | 6 => [30227530,95194055,100000000,0,0,0] | 7 => [10961606,90604460,158580999,100000000,0,0] | 8 => [10349876,83879146,250000000,100000000,0,0] | 9 => [8908906,96123462,241419001,100000000,0,0] | 10 => [19877654,28103123,100000000,100000000,0,0] | 11 => [19674428,179930900,100000000,0,0,0] | 12 => [18436684,189307540,100000000,100000000,0,0] | 13 => [19258782,32909068,100000000,100000000,0,0] | 14 => [10968748,77116032,265464553,100000000,0,0] | 15 => [20699752,167720492,117227488,100000000,0,0] | 16 => [10349876,90604460,167194743,319185043,100000000,0] | 17 => [10349876,83860246,224078297,289050753,100000000,0] | 18 => [9527778,91264709,241386256,100000000,0,0] | 19 => [8908906,99351540,191419001,280845925,100000000,0] | 20 => [19258782,36137146,200000000,216471592,100000000,0] | 21 => [10146650,100000000,134535447,100000000,0,0] | 22 => [9527778,101289809,134535447,310918279,100000000,0] | 23 => [10349876,90604460,241273040,716471592,500000000,100000000] | 24 => [8908906,102579618,175954448,400000000,400000000,100000000] | _ => []
| 2 => match oi.val with | 0 => [49995623,100000000,0,0,0,0] | 1 => [50004377,100000000,0,0,0,0] | 2 => [20842477,169046282,100000000,0,0,0] | 3 => [29153146,102795946,100000000,0,0,0] | 4 => [20851231,25361826,100000000,0,0,0] | 5 => [20108877,30953718,100000000,0,0,0] | 6 => [29886746,96795740,100000000,0,0,0] | 7 => [10780637,93272832,146583961,100000000,0,0] | 8 => [10061840,84958072,250000000,100000000,0,0] | 9 => [9328240,90030483,253416039,100000000,0,0] | 10 => [19824906,31330299,100000000,100000000,0,0] | 11 => [20117631,175454802,100000000,0,0,0] | 12 => [19091306,180495480,100000000,100000000,0,0] | 13 => [19365115,34793746,100000000,100000000,0,0] | 14 => [10521631,79184256,267403259,100000000,0,0] | 15 => [20098715,170167627,113296296,100000000,0,0] | 16 => [10061840,93532019,153232109,329152077,100000000,0] | 17 => [10036875,85820230,224051407,243935777,100000000,0] | 18 => [9788031,87903145,243351852,100000000,0,0] | 19 => [9303275,93611324,203416039,270847241,100000000,0] | 20 => [19340150,38633774,200000000,0,100000000,0] | 21 => [10329600,98527167,132596741,100000000,0,0] | 22 => [9788031,97859666,132596741,356064905,100000000,0] | 23 => [10036875,93791206,227283516,400000000,500000000,100000000] | 24 => [9303275,97192165,186012780,400000000,400000000,100000000] | _ => []
| 3 => match oi.val with | 0 => [49802154,100000000,0,0,0,0] | 1 => [50197846,100000000,0,0,0,0] | 2 => [20869389,163402996,100000000,0,0,0] | 3 => [28932765,105355875,100000000,0,0,0] | 4 => [21265081,25885254,100000000,0,0,0] | 5 => [19956127,35486464,100000000,0,0,0] | 6 => [29846027,96925746,100000000,0,0,0] | 7 => [10768155,90283756,167420611,100000000,0,0] | 8 => [10101234,83459008,250000000,100000000,0,0] | 9 => [9187972,92374376,232579389,100000000,0,0] | 10 => [19744793,35053941,100000000,100000000,0,0] | 11 => [20351819,170662044,100000000,0,0,0] | 12 => [18831531,180315970,100000000,100000000,0,0] | 13 => [19086168,39854546,100000000,100000000,0,0] | 14 => [10759859,76509624,265378209,100000000,0,0] | 15 => [19999430,166793380,108962894,100000000,0,0] | 16 => [9999715,92010107,171902058,243878626,100000000,0] | 17 => [9999715,85123041,219859656,256121374,100000000,0] | 18 => [9846597,85917451,245518553,100000000,0,0] | 19 => [9086453,95016107,182579389,356131703,100000000,0] | 20 => [18984649,44222628,200000000,0,100000000,0] | 21 => [10505222,96547298,134621791,100000000,0,0] | 22 => [9745078,97102568,134621791,343868297,100000000,0] | 23 => [9999715,93736458,241761714,400000000,500000000,100000000] | 24 => [8984934,97657838,167201180,400000000,400000000,100000000] | _ => []
| 4 => match oi.val with | 0 => [48905183,100000000,0,0,0,0] | 1 => [51094817,100000000,0,0,0,0] | 2 => [21268602,135012650,100000000,0,0,0] | 3 => [27636581,114319613,100000000,0,0,0] | 4 => [23458236,36348124,100000000,0,0,0] | 5 => [17754556,71999692,100000000,0,0,0] | 6 => [31150627,82174216,100000000,0,0,0] | 7 => [10117975,83383027,198586523,100000000,0,0] | 8 => [11150627,67506325,228430865,100000000,0,0] | 9 => [7636581,103898164,141697721,100000000,0,0] | 10 => [20000000,48718655,126761424,100000000,0,0] | 11 => [19944190,163651876,100000000,0,0,0] | 12 => [16485954,180268849,143138270,100000000,0,0] | 13 => [17754556,62546271,166557514,100000000,0,0] | 14 => [13396071,51629623,246479674,100000000,0,0] | 15 => [21268602,127016314,44899302,100000000,0,0] | 16 => [10117975,79384859,210833525,32415627,100000000,0] | 17 => [11150627,63508157,222450912,256228254,100000000,0] | 18 => [9882025,82317935,183915539,100000000,0,0] | 19 => [7636581,98442911,121311910,350000000,100000000,0] | 20 => [17754556,61089186,176255820,0,100000000,0] | 21 => [10062165,100000000,100000000,100000000,0,0] | 22 => [8849373,100491997,121569135,49287029,100000000,0] | 23 => [10117975,75386691,219741645,0,400000000,100000000] | 24 => [7636581,100983994,144551747,0,500000000,100000000] | _ => []
| 5 => match oi.val with | 0 => [48963801,100000000,0,0,0,0] | 1 => [51036199,100000000,0,0,0,0] | 2 => [25430151,0,100000000,0,0,0] | 3 => [23533650,100000000,100000000,0,0,0] | 4 => [27502549,200000000,100000000,0,0,0] | 5 => [25430151,0,100000000,0,0,0] | 6 => [23533650,100000000,100000000,0,0,0] | 7 => [17730684,0,300000000,100000000,0,0] | 8 => [7699467,0,100000000,100000000,0,0] | 9 => [7699467,0,0,100000000,0,0] | 10 => [15834183,100000000,292688617,100000000,0,0] | 11 => [27502549,200000000,100000000,0,0,0] | 12 => [15834183,100000000,0,100000000,0,0] | 13 => [12699467,0,0,100000000,0,0] | 14 => [10834183,100000000,200000000,100000000,0,0] | 15 => [12699467,0,4074708,100000000,0,0] | 16 => [7699467,0,0,8831085,100000000,0] | 17 => [5000000,0,104074708,350000000,100000000,0] | 18 => [10834183,100000000,197962646,100000000,0,0] | 19 => [5000000,0,0,91168915,100000000,0] | 20 => [10000000,0,85377234,0,100000000,0] | 21 => [16668366,300000000,300000000,100000000,0,0] | 22 => [10834183,100000000,190651263,100000000,100000000,0] | 23 => [5000000,0,0,0,400000000,100000000] | 24 => [5000000,0,85377234,0,500000000,100000000] | _ => []
| _ => []
def qPolyTab (k : Fin 6) (oi : Fin 25) (j : Fin 6) : Nat := (qPolyRow k oi).getD j.val 0


def orbIdx (s : Fin 243) : Fin 26 :=
  match (List.finRange 26).find? (fun oi => (orbReps oi).val == canonS s) with
  | some oi => oi
  | none => 0

lemma orbIdx_act (g : Fin 10) (s : Fin 243) : orbIdx (actS g s) = orbIdx s := by
  dsimp [orbIdx]; rw [canonS_act]

lemma exists_sym_orbRep (s : Fin 243) (hs : sReal s = true) :
    ∃ g : Fin 10, actS g s = orbReps (orbIdx s) := by
  revert s hs; decide +kernel

lemma orbIdx_zero_iff (s : Fin 243) (hs : sReal s = true) :
    orbIdx s = 0 ↔ s = 0 := by
  revert s hs; decide +kernel

lemma exp_lower_of_pow16 {y q : ℝ} (hy : |y / 16| ≤ 1) (hq0 : 0 ≤ q)
    (hq : q ≤ (∑ m ∈ Finset.range 8, (y / 16) ^ m / (m.factorial : ℝ)) -
      |y / 16| ^ 8 * ((9 : ℝ) / (40320 * 8))) :
    q ^ 16 ≤ Real.exp y := by
  have hb := Real.exp_bound hy (n := 8) (by norm_num)
  have hfact : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  have h1 : q ≤ Real.exp (y / 16) := by
    have hlow := (abs_le.mp hb).1
    norm_num [hfact] at hlow hq ⊢
    linarith
  calc q ^ 16 ≤ (Real.exp (y / 16)) ^ 16 := pow_le_pow_left₀ hq0 h1 16
    _ = Real.exp ((16 : ℕ) * (y / 16)) := (Real.exp_nat_mul (y / 16) 16).symm
    _ = Real.exp y := by congr 1; ring

lemma exp_upper_of_pow16 {y q : ℝ} (hy : |y / 16| ≤ 1)
    (hq : (∑ m ∈ Finset.range 8, (y / 16) ^ m / (m.factorial : ℝ)) +
      |y / 16| ^ 8 * ((9 : ℝ) / (40320 * 8)) ≤ q) :
    Real.exp y ≤ q ^ 16 := by
  have hb := Real.exp_bound hy (n := 8) (by norm_num)
  have hfact : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  have h1 : Real.exp (y / 16) ≤ q := by
    have hhi := (abs_le.mp hb).2
    norm_num [hfact] at hhi hq ⊢
    linarith
  calc Real.exp y = Real.exp ((16 : ℕ) * (y / 16)) := by congr 1; ring
    _ = (Real.exp (y / 16)) ^ 16 := Real.exp_nat_mul (y / 16) 16
    _ ≤ q ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le h1 16

def lbW (s : Fin 243) : ℕ :=
  if sReal s then wOrb (orbIdx s) else 0

def lbM (t : Fin 243) : ℕ :=
  if sReal t then mOrb (orbIdx t) else 0

lemma lbW_act (g : Fin 10) (s : Fin 243) : lbW (actS g s) = lbW s := by
  dsimp [lbW]; rw [sReal_actS, orbIdx_act]

lemma lbW_sum : (∑ s : Fin 243, lbW s) = 160 := by
  rw [Fin.sum_univ_def]; decide +kernel

lemma lbW_cov_rep (oi : Fin 26) (h : Fin 32)
    (hc : sCompat (orbReps oi) h = true) :
    ((List.finRange 243).map fun s =>
      if sSub (orbReps oi) s && sCompat s h then lbW s else 0).sum ≤ mOrb oi := by
  revert oi h hc; decide +kernel

lemma lbW_cov_le (t : Fin 243) (ht : sReal t = true) (h : Fin 32)
    (hc : sCompat t h = true) :
    (∑ s : Fin 243, if sSub t s && sCompat s h then lbW s else 0) ≤ lbM t := by
  rcases exists_sym_orbRep t ht with ⟨g, hg⟩
  have h1 : (∑ s : Fin 243, if sSub t s && sCompat s h then lbW s else 0) =
      ∑ s : Fin 243, if sSub (actS g t) s && sCompat s (actH g h) then lbW s else 0 := by
    refine Fintype.sum_equiv (Equiv.ofBijective (actS g) (actS_bijective g)) _ _ fun s => ?_
    simp [sSub_actS, sCompat_act, lbW_act]
  rw [h1, hg, Fin.sum_univ_def]
  have hc' : sCompat (orbReps (orbIdx t)) (actH g h) = true := by
    rw [← hg, sCompat_act]; exact hc
  simpa [lbM, ht] using lbW_cov_rep (orbIdx t) (actH g h) hc'

lemma lbM_poly_sum (j : Fin 6) :
    (∑ t : Fin 243, if sSz t == j.val then lbM t else 0) =
      ![20, 120, 290, 220, 40, 0] j := by
  rw [Fin.sum_univ_def]; revert j; decide +kernel

noncomputable def xLB : ℝ := 132757 / 1000000
noncomputable def FLB : ℝ :=
  1 / 8 + 3 / 4 * xLB + 29 / 16 * xLB ^ 2 + 11 / 8 * xLB ^ 3 + 1 / 4 * xLB ^ 4

lemma lb_sum_M_x :
    (∑ t : Fin 243, (lbM t : ℝ) * xLB ^ (sSz t)) = 160 * FLB := by
  have hpart : (∑ t : Fin 243, (lbM t : ℝ) * xLB ^ (sSz t)) =
      ∑ j : Fin 6, (∑ t : Fin 243, if sSz t == j.val then (lbM t : ℝ) else 0) * xLB ^ j.val := by
    have h1 : ∀ t : Fin 243, (lbM t : ℝ) * xLB ^ (sSz t) =
        ∑ j : Fin 6, (if sSz t == j.val then (lbM t : ℝ) else 0) * xLB ^ j.val := by
      intro t
      have hlt : sSz t < 6 := Nat.lt_succ_of_le (sSz_le_five t)
      rw [Finset.sum_eq_single ⟨sSz t, hlt⟩]
      · simp
      · intro j _ hj
        have hne : (sSz t == j.val) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq; exact hj (Fin.ext heq.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hpart]
  have hterm : ∀ j : Fin 6,
      (∑ t : Fin 243, if sSz t == j.val then (lbM t : ℝ) else 0) =
        ((![20, 120, 290, 220, 40, 0] j : ℕ) : ℝ) := by
    intro j
    rw [← lbM_poly_sum j, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases (sSz t == j.val) <;> simp
  simp_rw [hterm]
  rw [Fin.sum_univ_six]
  dsimp [FLB, xLB]
  ring

lemma budget_lower_bound {n k : ℕ} (hn : 0 < n) (hb : Budget n k) :
    Real.log FLB / Real.log xLB ≤ (k : ℝ) / n := by
  classical
  rcases hb with ⟨D, _, hD⟩
  let Dcode (T : Fin n → Fin 243) (i : Fin n) : Fin 32 :=
    hCode (fun x => D (toSample T) (i, x))
  have hx0 : 0 < xLB := by dsimp [xLB]; norm_num
  have hx1 : xLB < 1 := by dsimp [xLB]; norm_num
  have h160 : (160 : ℝ) ^ n = ∑ S : Fin n → Fin 243, ∏ i : Fin n, (lbW (S i) : ℝ) := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (s : Fin 243) => (lbW s : ℝ))]
    have hs : (∑ s : Fin 243, (lbW s : ℝ)) = 160 := by exact_mod_cast lbW_sum
    simp [hs]
  have hcov : ∀ S : Fin n → Fin 243, (∀ i, sReal (S i) = true) →
      ∃ T : Fin n → Fin 243, (∀ i, sReal (T i) = true) ∧ (∑ i, sSz (T i) ≤ k) ∧
        (∀ i, sSub (T i) (S i) = true) ∧ (∀ i, sCompat (S i) (Dcode T i) = true) := by
    intro S hSr
    rcases hD (toSample S) (toSample_realizable S hSr) with ⟨T0, hT0sub, hT0card, hT0ok⟩
    rcases exists_sub_toSample S T0 hT0sub with ⟨T, hTsub, rfl⟩
    refine ⟨T, ?_, ?_, hTsub, ?_⟩
    · intro i
      rcases (sReal_iff (S i)).mp (hSr i) with ⟨h, hh, hok⟩
      exact (sReal_iff (T i)).mpr ⟨h, hh, fun x b hm => hok x b ((sSub_iff _ _).mp (hTsub i) x b hm)⟩
    · rw [← card_toSample T]; exact hT0card
    · intro i
      rw [sCompat_iff]
      intro x b hx
      dsimp [Dcode]
      rw [hEval_hCode]
      exact hT0ok (i, x) b ((mem_toSample S i x b).mpr hx)
  let goodT : Finset (Fin n → Fin 243) :=
    Finset.univ.filter fun T => (∀ i, sReal (T i) = true) ∧ ∑ i, sSz (T i) ≤ k
  have hstep1 : (160 : ℝ) ^ n ≤ ∑ T ∈ goodT, ∏ i : Fin n, (lbM (T i) : ℝ) := by
    rw [h160]
    have hpt : ∀ S : Fin n → Fin 243,
        (∏ i : Fin n, (lbW (S i) : ℝ)) ≤
        ∑ T ∈ goodT, if (∀ i, sSub (T i) (S i) = true ∧ sCompat (S i) (Dcode T i) = true)
          then ∏ i : Fin n, (lbW (S i) : ℝ) else 0 := by
      intro S
      have hSnn : (0 : ℝ) ≤ ∏ i : Fin n, (lbW (S i) : ℝ) :=
        Finset.prod_nonneg fun i _ => Nat.cast_nonneg (lbW (S i))
      by_cases hSr : ∀ i, sReal (S i) = true
      · rcases hcov S hSr with ⟨T, hTr, hTk, hTsub, hTcmp⟩
        have hTmem : T ∈ goodT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTr, hTk⟩
        refine le_trans ?_ (Finset.single_le_sum (fun T' _ => ?_) hTmem)
        · simp [hTsub, hTcmp]
        · split_ifs
          · exact hSnn
          · exact le_rfl
      · push Not at hSr
        rcases hSr with ⟨i0, hi0⟩
        have h0 : lbW (S i0) = 0 := by dsimp [lbW]; simp [hi0]
        have hprod0 : (∏ i : Fin n, (lbW (S i) : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [h0])
        rw [hprod0]
        exact Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact le_rfl
          · exact le_rfl
    calc (∑ S : Fin n → Fin 243, ∏ i : Fin n, (lbW (S i) : ℝ))
        ≤ ∑ S : Fin n → Fin 243, ∑ T ∈ goodT,
            if (∀ i, sSub (T i) (S i) = true ∧ sCompat (S i) (Dcode T i) = true)
            then ∏ i : Fin n, (lbW (S i) : ℝ) else 0 :=
          Finset.sum_le_sum fun S _ => hpt S
      _ = ∑ T ∈ goodT, ∑ S : Fin n → Fin 243,
            if (∀ i, sSub (T i) (S i) = true ∧ sCompat (S i) (Dcode T i) = true)
            then ∏ i : Fin n, (lbW (S i) : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ T ∈ goodT, ∏ i : Fin n, (lbM (T i) : ℝ) := by
          refine Finset.sum_le_sum fun T hTm => ?_
          have hTr : ∀ i, sReal (T i) = true := (Finset.mem_filter.mp hTm).2.1
          have hfact : (∑ S : Fin n → Fin 243,
              if (∀ i, sSub (T i) (S i) = true ∧ sCompat (S i) (Dcode T i) = true)
              then ∏ i : Fin n, (lbW (S i) : ℝ) else 0) =
              ∏ i : Fin n, ∑ s : Fin 243,
                if sSub (T i) s && sCompat s (Dcode T i) then (lbW s : ℝ) else 0 := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hcond : ∀ i, sSub (T i) (S i) = true ∧ sCompat (S i) (Dcode T i) = true
            · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
              refine Finset.prod_congr rfl fun i _ => ?_
              have := hcond i
              simp [this.1, this.2]
            · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]
              push Not at hcond
              rcases hcond with ⟨i0, hi0⟩
              symm
              refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
              cases h1' : sSub (T i0) (S i0)
              · simp
              · have h2' : sCompat (S i0) (Dcode T i0) = false := by
                  cases h3' : sCompat (S i0) (Dcode T i0)
                  · rfl
                  · exact (hi0 h1' h3').elim
                simp [h2']
          rw [hfact]
          refine prod_le_prod_of_nonneg (fun i _ => Finset.sum_nonneg fun s _ => by
              split_ifs; exact Nat.cast_nonneg _; exact le_rfl) fun i _ => ?_
          by_cases hct : sCompat (T i) (Dcode T i) = true
          · have hle := lbW_cov_le (T i) (hTr i) (Dcode T i) hct
            have hcast : (∑ s : Fin 243, if sSub (T i) s && sCompat s (Dcode T i) then (lbW s : ℝ) else 0) =
                ((∑ s : Fin 243, if sSub (T i) s && sCompat s (Dcode T i) then lbW s else 0 : ℕ) : ℝ) := by
              rw [Nat.cast_sum]
              refine Finset.sum_congr rfl fun s _ => by cases (sSub (T i) s && sCompat s (Dcode T i)) <;> simp
            rw [hcast]
            exact_mod_cast hle
          · have hzero : ∀ s : Fin 243, (sSub (T i) s && sCompat s (Dcode T i)) = false := by
              intro s
              cases h1' : sSub (T i) s
              · rfl
              · cases h2' : sCompat s (Dcode T i)
                · rfl
                · exfalso; apply hct
                  rw [sCompat_iff]
                  intro x b htx
                  exact (sCompat_iff s (Dcode T i)).mp h2' x b ((sSub_iff _ _).mp h1' x b htx)
            simp [hzero]
  have hstep2 : (160 : ℝ) ^ n * xLB ^ k ≤ (160 * FLB) ^ n := by
    calc (160 : ℝ) ^ n * xLB ^ k
        ≤ (∑ T ∈ goodT, ∏ i : Fin n, (lbM (T i) : ℝ)) * xLB ^ k :=
          mul_le_mul_of_nonneg_right hstep1 (pow_nonneg hx0.le k)
      _ = ∑ T ∈ goodT, (∏ i : Fin n, (lbM (T i) : ℝ)) * xLB ^ k := Finset.sum_mul ..
      _ ≤ ∑ T ∈ goodT, (∏ i : Fin n, (lbM (T i) : ℝ)) * xLB ^ (∑ i : Fin n, sSz (T i)) := by
          refine Finset.sum_le_sum fun T hTm => ?_
          have hTk : ∑ i, sSz (T i) ≤ k := (Finset.mem_filter.mp hTm).2.2
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1.le hTk)
            (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ ≤ ∑ T : Fin n → Fin 243, (∏ i : Fin n, (lbM (T i) : ℝ)) * xLB ^ (∑ i : Fin n, sSz (T i)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun T =>
            mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg hx0.le _)
      _ = ∑ T : Fin n → Fin 243, ∏ i : Fin n, ((lbM (T i) : ℝ) * xLB ^ (sSz (T i))) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ = (∑ t : Fin 243, (lbM t : ℝ) * xLB ^ (sSz t)) ^ n := by
          rw [← Fintype.prod_sum (fun (_ : Fin n) (t : Fin 243) => (lbM t : ℝ) * xLB ^ (sSz t)),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (160 * FLB) ^ n := by rw [lb_sum_M_x]
  have hpow : xLB ^ k ≤ FLB ^ n := by
    rw [mul_pow] at hstep2
    have hpos : (0 : ℝ) < (160 : ℝ) ^ n := by positivity
    exact le_of_mul_le_mul_left hstep2 hpos
  have hlog : (k : ℝ) * Real.log xLB ≤ (n : ℝ) * Real.log FLB := by
    have h1 := Real.log_le_log (pow_pos hx0 k) hpow
    rwa [Real.log_pow, Real.log_pow] at h1
  have hlogx_neg : Real.log xLB < 0 := Real.log_neg hx0 hx1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn_pos, div_mul_eq_mul_div, div_le_iff_of_neg hlogx_neg]
  linarith

lemma lb_ratio_gt : (66748 : ℝ) / 100000 < Real.log FLB / Real.log xLB := by
  have hLF : Real.log FLB < -13478168 / 10000000 := by
    rw [Real.log_lt_iff_lt_exp (by dsimp [FLB, xLB]; norm_num)]
    have h1 : (919211951 / 1000000000 : ℝ) ^ 16 ≤ Real.exp (-13478168 / 10000000) := by
      apply exp_lower_of_pow16
      · norm_num
      · norm_num
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
    have h2 : FLB < (919211951 / 1000000000 : ℝ) ^ 16 := by
      dsimp [FLB, xLB]; norm_num
    linarith
  have hLx : (-20192349 / 10000000 : ℝ) < Real.log xLB := by
    rw [Real.lt_log_iff_exp_lt (by dsimp [xLB]; norm_num)]
    have h1 : Real.exp (-20192349 / 10000000) ≤ (881436619 / 1000000000 : ℝ) ^ 16 := by
      apply exp_upper_of_pow16
      · norm_num
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
    have h2 : (881436619 / 1000000000 : ℝ) ^ 16 < xLB := by
      dsimp [xLB]; norm_num
    linarith
  have hLx_neg : Real.log xLB < 0 := Real.log_neg (by dsimp [xLB]; norm_num) (by dsimp [xLB]; norm_num)
  rw [lt_div_iff_of_neg hLx_neg]
  nlinarith

def bernScale (c : ℤ) (b : List ℤ) : List ℤ := b.map (c * ·)
def bernAdd (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

def bernMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | [c], b => bernScale c b
  | c :: cs, b => bernAdd (bernScale c b ++ List.replicate cs.length 0) (0 :: bernMul cs b)

def bernPow (a : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => bernMul (bernPow a k) a

def bernEval (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | [c] => (c : ℝ)
  | c :: cs => (c : ℝ) * (1 - t) ^ cs.length + t * bernEval t cs

lemma bernScale_length (c : ℤ) (b : List ℤ) : (bernScale c b).length = b.length := by
  simp [bernScale]

lemma bernAdd_length (a b : List ℤ) : (bernAdd a b).length = min a.length b.length := by
  simp [bernAdd]

lemma bernMul_length : ∀ (a b : List ℤ), a ≠ [] → b ≠ [] →
    (bernMul a b).length = a.length + b.length - 1
  | [], _, ha, _ => (ha rfl).elim
  | [c], b, _, hb => by
    simp only [bernMul, bernScale_length, List.length_singleton]
    have : 1 ≤ b.length := List.length_pos_iff.mpr hb
    omega
  | c :: d :: ds, b, _, hb => by
    have ih := bernMul_length (d :: ds) b (List.cons_ne_nil _ _) hb
    simp only [bernMul, bernAdd_length, List.length_append, bernScale_length,
      List.length_replicate, List.length_cons] at ih ⊢
    omega

lemma bernMul_ne_nil {a b : List ℤ} (ha : a ≠ []) (hb : b ≠ []) : bernMul a b ≠ [] := by
  rw [← List.length_pos_iff, bernMul_length a b ha hb]
  have h1 := List.length_pos_iff.mpr ha
  have h2 := List.length_pos_iff.mpr hb
  omega

lemma bernPow_ne_nil {a : List ℤ} (ha : a ≠ []) : ∀ k, bernPow a k ≠ []
  | 0 => List.cons_ne_nil _ _
  | k + 1 => bernMul_ne_nil (bernPow_ne_nil ha k) ha

lemma bernPow_length {a : List ℤ} (ha : a ≠ []) :
    ∀ k, (bernPow a k).length = k * (a.length - 1) + 1
  | 0 => by simp [bernPow]
  | k + 1 => by
    have ih := bernPow_length ha k
    have hmul := bernMul_length (bernPow a k) a (bernPow_ne_nil ha k) ha
    have ha1 : 1 ≤ a.length := List.length_pos_iff.mpr ha
    dsimp [bernPow]
    rw [hmul, ih, Nat.succ_mul]
    omega

lemma bernEval_nonneg (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ l : List ℤ, (∀ x ∈ l, 0 ≤ x) → 0 ≤ bernEval t l
  | [], _ => le_rfl
  | [c], h => by dsimp [bernEval]; exact_mod_cast h c (by simp)
  | c :: d :: ds, h => by
    dsimp [bernEval]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h c (by simp)
    have hrest : 0 ≤ bernEval t (d :: ds) :=
      bernEval_nonneg t ht0 ht1 (d :: ds) fun x hx => h x (by simp [hx])
    exact add_nonneg (mul_nonneg hc (pow_nonneg (by linarith) _)) (mul_nonneg ht0 hrest)

lemma bernEval_scale (t : ℝ) (c : ℤ) : ∀ b : List ℤ,
    bernEval t (bernScale c b) = (c : ℝ) * bernEval t b
  | [] => by simp [bernScale, bernEval]
  | [x] => by simp [bernScale, bernEval]
  | x :: y :: ys => by
    have ih := bernEval_scale t c (y :: ys)
    simp only [bernScale, List.map_cons, bernEval, List.length_map, List.length_cons,
      Int.cast_mul] at ih ⊢
    rw [ih]; ring

lemma bernEval_add (t : ℝ) : ∀ (a b : List ℤ), a.length = b.length →
    bernEval t (bernAdd a b) = bernEval t a + bernEval t b
  | [], [], _ => by simp [bernAdd, bernEval]
  | [x], [y], _ => by simp [bernAdd, bernEval]
  | x :: x' :: xs, y :: y' :: ys, hlen => by
    have hxs : xs.length = ys.length := by simp at hlen; omega
    have ih := bernEval_add t (x' :: xs) (y' :: ys) (by simp [hxs])
    simp only [bernAdd, List.zipWith_cons_cons, bernEval, List.length_zipWith,
      List.length_cons, Int.cast_add] at ih ⊢
    rw [ih, hxs, min_self]; ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

lemma zipWith_sub_eq_add_scale : ∀ (a b : List ℤ),
    List.zipWith (· - ·) a b = bernAdd a (bernScale (-1) b)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [bernAdd, bernScale, List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨by ring, zipWith_sub_eq_add_scale xs ys⟩

lemma bernEval_sub (t : ℝ) (a b : List ℤ) (hlen : a.length = b.length) :
    bernEval t (List.zipWith (· - ·) a b) = bernEval t a - bernEval t b := by
  rw [zipWith_sub_eq_add_scale, bernEval_add t a (bernScale (-1) b) (by rw [bernScale_length, hlen]),
    bernEval_scale]
  push_cast; ring

lemma bernEval_append_zero (t : ℝ) : ∀ b : List ℤ, b ≠ [] →
    bernEval t (b ++ [0]) = (1 - t) * bernEval t b
  | [], h => (h rfl).elim
  | [x], _ => by simp [bernEval]; ring
  | x :: y :: ys, _ => by
    have ih := bernEval_append_zero t (y :: ys) (List.cons_ne_nil _ _)
    simp only [List.cons_append, bernEval, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih, pow_succ]; ring

lemma bernEval_append_zeros (t : ℝ) (b : List ℤ) (hb : b ≠ []) :
    ∀ k : ℕ, bernEval t (b ++ List.replicate k 0) = (1 - t) ^ k * bernEval t b
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ', ← List.append_assoc, bernEval_append_zero _ _ (by simp [hb]),
      bernEval_append_zeros t b hb k, pow_succ']
    ring

lemma bernEval_cons_zero (t : ℝ) : ∀ b : List ℤ, b ≠ [] →
    bernEval t (0 :: b) = t * bernEval t b
  | [], h => (h rfl).elim
  | x :: xs, _ => by simp [bernEval]

lemma bernEval_mul (t : ℝ) : ∀ (a b : List ℤ), a ≠ [] → b ≠ [] →
    bernEval t (bernMul a b) = bernEval t a * bernEval t b
  | [], _, ha, _ => (ha rfl).elim
  | [c], b, _, _ => by simp [bernMul, bernEval, bernEval_scale]
  | c :: d :: ds, b, _, hb => by
    have ih := bernEval_mul t (d :: ds) b (List.cons_ne_nil _ _) hb
    have hne : bernMul (d :: ds) b ≠ [] := bernMul_ne_nil (List.cons_ne_nil _ _) hb
    have hlen : (bernScale c b ++ List.replicate (d :: ds).length 0).length =
        (0 :: bernMul (d :: ds) b).length := by
      rw [List.length_append, bernScale_length, List.length_replicate,
        List.length_cons (a := (0 : ℤ)), bernMul_length (d :: ds) b (List.cons_ne_nil _ _) hb]
      have := List.length_pos_iff.mpr hb
      simp; omega
    dsimp only [bernMul]
    rw [bernEval_add t _ _ hlen, bernEval_append_zeros t _ (by simp [bernScale, hb]),
      bernEval_scale, bernEval_cons_zero t _ hne, ih]
    dsimp [bernEval]; ring

lemma bernEval_pow (t : ℝ) (a : List ℤ) (ha : a ≠ []) :
    ∀ k : ℕ, bernEval t (bernPow a k) = (bernEval t a) ^ k
  | 0 => by simp [bernPow, bernEval]
  | k + 1 => by
    rw [bernPow, bernEval_mul t _ _ (bernPow_ne_nil ha k) ha, bernEval_pow t a ha k, pow_succ]

lemma bernEval_one_one (t : ℝ) : bernEval t [1, 1] = 1 := by
  simp [bernEval]

def bernElev (a : List ℤ) (d : ℕ) : List ℤ :=
  bernMul a (bernPow [1, 1] d)

lemma bernElev_length {a : List ℤ} (ha : a ≠ []) (d : ℕ) :
    (bernElev a d).length = a.length + d := by
  rw [bernElev, bernMul_length a _ ha (bernPow_ne_nil (List.cons_ne_nil _ _) d),
    bernPow_length (List.cons_ne_nil _ _) d]
  simp

lemma bernEval_elev (t : ℝ) (a : List ℤ) (ha : a ≠ []) (d : ℕ) :
    bernEval t (bernElev a d) = bernEval t a := by
  rw [bernElev, bernEval_mul t _ _ ha (bernPow_ne_nil (List.cons_ne_nil _ _) d),
    bernEval_pow t _ (List.cons_ne_nil _ _) d, bernEval_one_one, one_pow, mul_one]

def qInt (k : Fin 6) (t : Fin 243) (h : Fin 32) : ℕ :=
  if sReal t && sCompat t h then qLookup k (canonPairCode t h) else 0

lemma qInt_act (k : Fin 6) (g : Fin 10) (t : Fin 243) (h : Fin 32) :
    qInt k (actS g t) (actH g h) = qInt k t h := by
  dsimp [qInt]; rw [sReal_actS, sCompat_act, canonPairCode_act]

lemma qInt_sum_rep (k : Fin 6) (oi : Fin 26) :
    ((List.finRange 32).map fun h => qInt k (orbReps oi) h).sum = 100000000 := by
  revert k oi; decide +kernel

lemma qInt_sum_eq (k : Fin 6) (t : Fin 243) (ht : sReal t = true) :
    (∑ h : Fin 32, qInt k t h) = 100000000 := by
  rcases exists_sym_orbRep t ht with ⟨g, hg⟩
  have h1 : (∑ h : Fin 32, qInt k t h) = ∑ h : Fin 32, qInt k (actS g t) h := by
    refine Fintype.sum_equiv (Equiv.ofBijective (actH g) (actH_bijective g)) _ _ fun h => ?_
    exact (qInt_act k g t h).symm
  rw [h1, hg, Fin.sum_univ_def]
  exact qInt_sum_rep k (orbIdx t)

def qCoeffInt (k : Fin 6) (s : Fin 243) (j : Fin 6) : ℕ :=
  ∑ t : Fin 243,
    if sSub t s && (sSz t == j.val) then
      ∑ h : Fin 32, if sCompat s h then qInt k t h else 0
    else 0

lemma qCoeffInt_act (k : Fin 6) (g : Fin 10) (s : Fin 243) (j : Fin 6) :
    qCoeffInt k (actS g s) j = qCoeffInt k s j := by
  dsimp [qCoeffInt]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective (actS g) (actS_bijective g)) _ _ fun t => ?_
  simp only [Equiv.ofBijective_apply, sSub_actS, sSz_actS]
  cases (sSub t s && (sSz t == j.val))
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    refine Fintype.sum_equiv (Equiv.ofBijective (actH g) (actH_bijective g)) _ _ fun h => ?_
    simp only [Equiv.ofBijective_apply, sCompat_act, qInt_act]

def qPolyFast (s : Fin 243) : List (List ℕ) :=
  let ts := (List.finRange 243).filter fun t => sSub t s
  let hs := (List.finRange 32).filter fun h => sCompat s h
  let pairs := ts.flatMap fun t =>
    let sz := sSz t
    hs.map fun h => (sz, canonPairCode t h)
  (List.finRange 6).map fun k =>
    (List.finRange 6).map fun j =>
      (pairs.map fun p => if p.1 == j.val then qLookup k p.2 else 0).sum

lemma qPolyFast_eq_tab :
    (List.finRange 25).map (fun oi => qPolyFast (orbReps oi.succ)) =
      (List.finRange 25).map (fun oi =>
        (List.finRange 6).map fun k => (List.finRange 6).map fun j => qPolyTab k oi j) := by
  decide +kernel

lemma list_map_finRange_eq {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : (List.finRange n).map f = (List.finRange n).map g) (i : Fin n) : f i = g i := by
  have := congrArg (fun l => l[i.val]?) h
  simpa using this

lemma list_sum_map_filter {α : Type*} (p : α → Bool) (f : α → ℕ) :
    ∀ l : List α, ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp [list_sum_map_filter p f xs]

lemma list_sum_flatMap {α : Type*} (f : α → List ℕ) :
    ∀ l : List α, (l.flatMap f).sum = (l.map fun x => (f x).sum).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons,
      list_sum_flatMap f xs]

lemma orbReps_real (oi : Fin 26) : sReal (orbReps oi) = true := by
  revert oi; decide +kernel

lemma qCoeffInt_eq_tab (k : Fin 6) (oi : Fin 25) (j : Fin 6) :
    qCoeffInt k (orbReps oi.succ) j = qPolyTab k oi j := by
  have h1 := list_map_finRange_eq qPolyFast_eq_tab oi
  have h2 := list_map_finRange_eq h1 k
  have h3 := list_map_finRange_eq h2 j
  rw [← h3]
  set s := orbReps oi.succ
  have hs : sReal s = true := orbReps_real oi.succ
  dsimp only [qCoeffInt]
  rw [Fin.sum_univ_def, List.map_flatMap, list_sum_flatMap, list_sum_map_filter]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  by_cases hsub : sSub t s = true
  · simp only [hsub, Bool.true_and, ↓reduceIte, List.map_map, Function.comp_def,
      list_sum_map_filter]
    by_cases hsz : (sSz t == j.val) = true
    · simp only [hsz, ↓reduceIte, Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun h _ => ?_
      by_cases hcmp : sCompat s h = true
      · simp only [hcmp, ↓reduceIte, qInt]
        have ht_real : sReal t = true := by
          rcases (sReal_iff s).mp hs with ⟨fh, hfh, hok⟩
          exact (sReal_iff t).mpr ⟨fh, hfh, fun x b hm => hok x b ((sSub_iff t s).mp hsub x b hm)⟩
        have ht_cmp : sCompat t h = true := by
          rw [sCompat_iff]
          intro x b hm
          exact (sCompat_iff s h).mp hcmp x b ((sSub_iff t s).mp hsub x b hm)
        simp [ht_real, ht_cmp]
      · simp [hcmp]
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte, ite_self]
      symm
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨h, _, rfl⟩
      rfl
  · simp [hsub]

lemma qPolyTab_zero_ge (k : Fin 6) (oi : Fin 25) :
    5000000 ≤ qPolyTab k oi 0 := by
  revert k oi; decide +kernel

def segData : Fin 6 → Fin 6 × Fin 6 × ℤ × ℤ :=
  ![(0, 0, 0, 480000),
    (0, 1, 480000, 503000),
    (1, 2, 503000, 510135),
    (2, 3, 510135, 518000),
    (3, 4, 518000, 580000),
    (4, 5, 580000, 1000000)]

def segTerm (kL kR : Fin 6) (ua ub : ℤ) (oi : Fin 25) (j : Fin 6) : List ℤ :=
  let scale : ℤ := 510135 * (10 : ℤ) ^ (90 - 18 * j.val)
  let cL : ℤ := (qPolyTab kL oi j : ℤ) * scale
  let cR : ℤ := (qPolyTab kR oi j : ℤ) * scale
  let u3j := bernElev (bernPow [ua, ub] (3 * j.val)) (15 - 3 * j.val)
  bernAdd (bernScale cL u3j ++ [0]) (0 :: bernScale cR u3j)

def segLHS (seg : Fin 6) (oi : Fin 25) : List ℤ :=
  let (kL, kR, ua, ub) := segData seg
  (List.finRange 6).foldl (fun acc j => bernAdd acc (segTerm kL kR ua ub oi j)) (List.replicate 17 0)

def segRHS (seg : Fin 6) : List ℤ :=
  let (_, _, ua, ub) := segData seg
  let aConst : ℤ := 9975303 * 510135
  let lin : List ℤ := [aConst + 24697 * ua, aConst + 24697 * ub]
  let rhsMul : ℤ := 1000001 * 99833908 * (10 : ℤ) ^ 65
  bernScale rhsMul (bernElev (bernMul (bernPow [ua, ub] 2) lin) 13)

def segDiff (seg : Fin 6) (oi : Fin 25) : List ℤ :=
  List.zipWith (· - ·) (segLHS seg oi) (segRHS seg)

lemma segDiff_nonneg (seg : Fin 6) (oi : Fin 25) :
    (segDiff seg oi).all (fun z => decide (0 ≤ z)) = true := by
  revert seg oi; decide +kernel


end PentagonRateProof
