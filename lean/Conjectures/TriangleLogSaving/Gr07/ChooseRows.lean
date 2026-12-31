import Conjectures.TriangleLogSaving.Gr05.Stage

-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GL05 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Uses our GR05 Stage, adapting the translate exclusion from our GL06 Supply and GR05 Thin.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace OrbitH
open Crown

private theorem selectGrid {m : ℕ} (hm : 1 ≤ m) (s : Fin 9 → Finset ℕ)
    (D : Finset ℤ) (hd : D.card ≤ 120) (hs : ∀ i : Fin 9, 200000*(if i.val < 4 then m else 1) ≤ (s i).card)
    (A : Finset (Fin 9 × Fin m)) (ha : ∀ j ∈ A, j.1.val < 4 ∨ j.2.val = 0) :
    ∃ f : Fin 9 × Fin m → ℕ, (∀ i ∈ A, f i ∈ s i.1) ∧
      (A.image f).card = A.card ∧ spaced (A.image f) D := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image A (fun j => j.1.val) h
      let B := A.erase i
      obtain ⟨f,hf,hc,hsp⟩ := ih B (erase_ssubset hi)
        (fun j hj => ha j (mem_erase.mp hj).2)
      let C := B.image f
      let g := fun t : ℕ × (ℤ × ℤ) => ((t.1:ℤ)+t.2.2-t.2.1).toNat
      let W := C ×ˢ (D ×ˢ D)
      let t := if i.1.val < 4 then m else 1
      have ht : 1 ≤ t := by unfold t; split <;> omega
      have hb : C.card ≤ 9*t := by
        rw [show C.card = B.card from hc]
        unfold t
        split
        · simpa using card_le_univ B
        next haux =>
          have sub : B ⊆ (univ : Finset (Fin 9)) ×ˢ ({⟨0,hm⟩} : Finset (Fin m)) := by
            intro j hj
            have hj' := (mem_erase.mp hj).2
            have he : i.1.val ≤ j.1.val := hmin j hj'
            have := ha j hj'
            exact mem_product.mpr ⟨mem_univ _,mem_singleton.mpr (Fin.ext (by dsimp; omega))⟩
          simpa using card_le_card sub
      have small : (C ∪ W.image g).card < (s i.1).card := by
        calc
          _ ≤ C.card + (W.image g).card := card_union_le _ _
          _ ≤ C.card + W.card := Nat.add_le_add_left card_image_le _
          _ = C.card + C.card*(D.card*D.card) := by unfold W; rw [card_product,card_product]
          _ ≤ 9*t + 9*t*(120*120) := by gcongr
          _ < 200000*t := by omega
          _ ≤ _ := hs _
      obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card small
      have hn : x ∉ C := fun t => hout (mem_union_left _ t)
      have he (y : ℕ) (hy : y ∈ C) (a : ℤ) (ha : a ∈ D) (b : ℤ) (hb : b ∈ D)
          (e : (x:ℤ)+a = y+b) : False := by
        apply hout
        apply mem_union_right
        refine mem_image.mpr ⟨(y,a,b),mem_product.mpr ⟨hy,mem_product.mpr ⟨ha,hb⟩⟩,?_⟩
        change ((y:ℤ)+b-a).toNat = x
        rw [← e,add_sub_cancel_right,Int.toNat_natCast]
      let u := Function.update f i x
      have hu (j) (hj : j ∈ B) : u j = f j := Function.update_of_ne (mem_erase.mp hj).1 _ _
      have ei : insert i B = A := insert_erase hi
      have eu : A.image u = insert x C := by
        rw [← ei,image_insert,image_congr hu]
        simp [u,C]
      refine ⟨u,?_,?_,?_⟩
      · rw [← ei]
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa [u] using hx
        rw [hu j hj]
        exact hf j hj
      · rw [eu,card_insert_of_notMem hn,show C.card = B.card from hc]
        exact card_erase_add_one hi
      · rw [eu]
        intro y hy z hz a ha b hb e
        rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
        · rfl
        · exact (he z hz' a ha b hb e).elim
        · exact (he y hy' b hb a ha e.symm).elim
        · exact hsp y hy' z hz' a ha b hb e
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => 0,by simp,by simp,by simp [spaced]⟩

theorem chooseRows (m : ℕ) (hm : 1 ≤ m) (s : Fin 9 → Finset ℕ)
    (D : Finset ℤ) (hd : D.card ≤ 120)
    (hs : ∀ i : Fin 9, 200000*(if i.val < 4 then m else 1) ≤ (s i).card) :
    ∃ U : Fin 4 → Finset ℕ, ∃ Y : Fin 5 → ℕ, (∀ i, U i ⊆ s i.castSucc.castSucc.castSucc.castSucc.castSucc) ∧
      (∀ i, (U i).card = m) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i, Y i ∈ s (Fin.natAdd 4 i)) ∧ Function.Injective Y ∧
      Disjoint (univ.biUnion U) (univ.image Y) ∧
      spaced ((univ.biUnion U) ∪ univ.image Y) D := by
  let A := univ.filter fun j : Fin 9 × Fin m => j.1.val < 4 ∨ j.2.val = 0
  obtain ⟨f,hf,hc,hsp⟩ := selectGrid hm s D hd hs A (fun _ hj => (mem_filter.mp hj).2)
  have inj := card_image_iff.mp hc
  let l (i : Fin 4) := i.castSucc.castSucc.castSucc.castSucc.castSucc
  have left (i : Fin 4) (k : Fin m) : (l i,k) ∈ A :=
    mem_filter.mpr ⟨mem_univ _, Or.inl i.isLt⟩
  have right (i : Fin 5) : (Fin.natAdd 4 i, (⟨0,hm⟩ : Fin m)) ∈ A :=
    mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩
  let U (i : Fin 4) := univ.image fun k => f (l i,k)
  let Y (i : Fin 5) := f (Fin.natAdd 4 i,⟨0,hm⟩)
  have memU {i a} (ha : a ∈ U i) : ∃ k, f (l i,k) = a := by simpa [U] using ha
  refine ⟨U,Y,?_,?_,?_,fun i => hf _ (right i),?_,?_,?_⟩
  · intro i a ha
    obtain ⟨k,rfl⟩ := memU ha
    exact hf _ (left i k)
  · intro i
    have hi : Function.Injective (fun k : Fin m => f (l i,k)) :=
      fun k t e => congrArg Prod.snd (inj (left i k) (left i t) e)
    simp [U,card_image_of_injective _ hi]
  · intro i j hij
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨k,rfl⟩ := memU ha
    obtain ⟨t,ht⟩ := memU hb
    exact hij (Fin.ext (congrArg (fun p => p.1.val) (inj (left i k) (left j t) ht.symm)))
  · intro i j he
    have hh := congrArg (fun p => p.1.val) (inj (right i) (right j) he)
    apply Fin.ext
    simpa using hh
  · apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    obtain ⟨k,rfl⟩ := memU hi
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    have hh := congrArg (fun p => p.1.val) (inj (right j) (left i k) hj)
    simp [l] at hh
    omega
  · have sub : univ.biUnion U ∪ univ.image Y ⊆ A.image f := by
      intro a ha
      rcases mem_union.mp ha with h|h
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        obtain ⟨k,rfl⟩ := memU hi
        exact mem_image_of_mem _ (left i k)
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (right j)
    exact fun x hx y hy => hsp x (sub hx) y (sub hy)

end OrbitH
