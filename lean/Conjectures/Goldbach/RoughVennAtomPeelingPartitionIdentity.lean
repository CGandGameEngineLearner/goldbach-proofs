import Mathlib

open Finset

/-- Eliminate coordinates in descending order. Coordinates may occur in
several later factors. Only the conditional sum of each factor on its
own block is needed, and the bounds can vary with the block. -/
private lemma ordered_blocks {ι V α : Type*} [LinearOrder ι] [Fintype ι]
    [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (rank : V → ι) (F : ι → (V → α) → ℝ) (B : ι → ℝ)
    (pos : ∀ i, 0 ≤ B i) (nonneg : ∀ i x, 0 ≤ F i x)
    (fixed : ∀ i (x y : V → α), (∀ v, rank v ≤ i → x v = y v) → F i x = F i y)
    (cap : ∀ i (y : V → α), ∑ x ∈ (univ : Finset (V → α)).filter
      (fun x => ∀ v, rank v ≠ i → x v = y v), F i x ≤ B i) :
    ∑ x : V → α, ∏ i, F i x ≤ ∏ i, B i := by
  classical
  cases isEmpty_or_nonempty (V → α) with
  | inl h =>
    rw [univ_eq_empty,sum_empty]
    exact prod_nonneg fun i _ => pos i
  | inr h =>
    obtain ⟨a⟩ := h
    let U (s : Finset ι) := (univ : Finset (V → α)).filter
      (fun x => ∀ v, rank v ∉ s → x v = a v)
    have bound (s : Finset ι) : ∑ x ∈ U s, ∏ i ∈ s, F i x ≤ ∏ i ∈ s, B i := by
      induction s using Finset.induction_on_max with
      | empty =>
        have e : U ∅ = {a} := by
          ext x
          simp [U,funext_iff]
        simp [e]
      | insert i s top ih =>
        have out : i ∉ s := fun hi => (lt_irrefl i) (top _ hi)
        let r := fun (x : V → α) v => if rank v = i then a v else x v
        have ok (x) (hx : x ∈ U (insert i s)) : r x ∈ U s := by
          refine mem_filter.mpr ⟨mem_univ _,fun v hv => ?_⟩
          dsimp only [r]
          split
          · rfl
          next ne => exact (mem_filter.mp hx).2 v (by simp [ne,hv])
        rw [←sum_fiberwise_of_maps_to ok,prod_insert out]
        apply le_trans _ (mul_le_mul_of_nonneg_left ih (pos i))
        rw [mul_sum]
        refine sum_le_sum fun y _ => ?_
        let block := (U (insert i s)).filter (fun x => r x = y)
        have agree (x) (hx : x ∈ block) (v) (ne : rank v ≠ i) : x v = y v := by
          have e := congrFun (mem_filter.mp hx).2 v
          simpa only [r,ite_eq_right ne] using e
        have small : ∑ x ∈ block, F i x ≤ B i := by
          apply le_trans _ (cap i y)
          exact sum_le_sum_of_subset_of_nonneg
            (fun x hx => mem_filter.mpr ⟨mem_univ _,agree x hx⟩) (fun x _ _ => nonneg _ x)
        apply le_trans _ (mul_le_mul_of_nonneg_right small
          (prod_nonneg (fun j _ => nonneg j y) : 0 ≤ ∏ j ∈ s, F j y))
        rw [sum_mul]
        apply le_of_eq
        refine sum_congr rfl fun x hx => ?_
        rw [prod_insert out]
        congr 1
        exact prod_congr rfl fun j hj => fixed j x y fun v hv =>
          agree x hx v (ne_of_lt (hv.trans_lt (top j hj)))
    simpa [U] using bound univ

theorem Conjectures.Goldbach.RoughVennAtomPeelingPartitionIdentity : (by
  classical
  exact
    ∀ (j : ℕ), 2 ≤ j →
      let Atoms : Finset (Finset (Fin j)) :=
        (Finset.univ : Finset (Finset (Fin j))).filter Finset.Nonempty
      let U : Fin j → Finset (Finset (Fin j)) := fun i =>
        Atoms.filter (fun S => i ∈ S ∧ ∀ l : Fin j, l ∈ S → i ≤ l)
      (Atoms.card = 2 ^ j - 1 ∧
       (∀ i : Fin j, (U i).card = 2 ^ (j - 1 - i.1)) ∧
       (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → Disjoint (U i₁) (U i₂)) ∧
       ((Finset.univ : Finset (Fin j)).biUnion U = Atoms)) ∧
      (∀ i : Fin j,
        (∀ S ∈ U i, ∀ l : Fin j, l < i → l ∉ S) ∧
        (∀ S ∈ Atoms, i ∈ S → (S ∈ U i ∨ ∃ l : Fin j, l < i ∧ S ∈ U l))) ∧
      (∀ (α : Type) [Fintype α] (F : Fin j → ({S : Finset (Fin j) // S.Nonempty} → α) → ℝ) (B : ℝ),
        0 ≤ B →
        (∀ i x, 0 ≤ F i x) →
        (∀ i x y, (∀ S : {S : Finset (Fin j) // S.Nonempty}, i ∈ S.1 → x S = y S) →
          F i x = F i y) →
        (∀ (i : Fin j) (y : {S : Finset (Fin j) // S.Nonempty} → α),
          ∑ x ∈ (Finset.univ : Finset ({S : Finset (Fin j) // S.Nonempty} → α)).filter
            (fun x => ∀ S : {S : Finset (Fin j) // S.Nonempty}, S.1 ∉ U i → x S = y S),
            F i x ≤ B) →
        ∑ x : ({S : Finset (Fin j) // S.Nonempty} → α), ∏ i : Fin j, F i x ≤ B ^ j)) := by
  classical
  intro j _ A U
  have char (i) (s : Finset (Fin j)) :
      s ∈ U i ↔ i ∈ s ∧ ∀ a ∈ s, i ≤ a := by
    simp only [U,A,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨⟨i,h.1⟩,h⟩⟩
  have base {s : Finset (Fin j)} (h : s.Nonempty) : s ∈ U (s.min' h) :=
    (char _ _).mpr ⟨min'_mem s h,fun a ha => min'_le s a ha⟩
  have eq {s i} (hs : s ∈ U i) {l} (hl : s ∈ U l) : i = l := by
    obtain ⟨hi,a⟩ := (char i s).mp hs
    obtain ⟨hx,b⟩ := (char l s).mp hl
    exact le_antisymm (a _ hx) (b _ hi)
  refine ⟨⟨?_,?_,fun i l ne => Finset.disjoint_left.mpr fun _ h h' => ne (eq h h'),?_⟩,?_,?_⟩
  · have e : A = univ.erase ∅ := by ext; simp [A,nonempty_iff_ne_empty]
    rw [e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset,Fintype.card_fin]
  · intro i
    have e : U i = (Ioi i).powerset.image (insert i) := by
      ext s
      rw [char,mem_image]
      constructor
      · rintro ⟨h,g⟩
        refine ⟨s.erase i,mem_powerset.mpr ?_,insert_erase h⟩
        intro l hl
        obtain ⟨ne,m⟩ := mem_erase.mp hl
        exact mem_Ioi.mpr ((g l m).lt_of_ne ne.symm)
      rintro ⟨t,ht,rfl⟩
      refine ⟨mem_insert_self _ _,?_⟩
      intro a ha
      rcases mem_insert.mp ha with rfl|h
      · exact le_rfl
      exact (mem_Ioi.mp (mem_powerset.mp ht h)).le
    have no (s : Finset (Fin j)) (h : s ∈ (Ioi i).powerset) : i ∉ s :=
      fun z => (lt_irrefl i) (mem_Ioi.mp (mem_powerset.mp h z))
    rw [e,card_image_of_injOn,card_powerset,Fin.card_Ioi]
    intro s hs t ht e
    simpa [no s hs,no t ht] using congrArg (fun u : Finset (Fin j) => u.erase i) e
  · ext s
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,hu⟩ => (mem_filter.mp hu).1,
      fun hs => ⟨_,mem_univ _,base (mem_filter.mp hs).2⟩⟩
  · intro i
    refine ⟨fun s hs l less hl => (not_le.mpr less) (((char _ _).mp hs).2 _ hl) ,?_⟩
    intro s hs hi
    have ne := (mem_filter.mp hs).2
    rcases (min'_le s i hi).eq_or_lt with q|q
    · exact .inl (q ▸ base ne)
    exact .inr ⟨_,q,base ne⟩
  intro α _ F B pos nn fixed cap
  let r := fun s : {S : Finset (Fin j) // S.Nonempty} => s.val.min' s.property
  have u (s) (i) : r s = i ↔ s.val ∈ U i :=
    ⟨fun e => e ▸ base s.property,fun h => eq (base s.property) h⟩
  have h := ordered_blocks r F (fun _ => B) (fun _ => pos) nn
    (fun i x y a => fixed i x y fun s m => a s (min'_le _ i m))
    (fun i y => by simpa only [ne_eq,u] using cap i y)
  simpa using h
