import Conjectures.TriangleLogSaving.Gr05.Stage

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem thinExtend (D : Finset ℤ) (hd : D.card ≤ 5)
    (S A : Finset ℕ) (ha : A ⊆ S) (hs : spaced A D) :
    ∃ B ⊆ S, A ⊆ B ∧ spaced B D ∧ S.card ≤ 26*B.card := by
  let F := S.powerset.filter fun B => A ⊆ B ∧ spaced B D
  have hA : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr ha,Subset.rfl,hs⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image F card ⟨A,hA⟩
  obtain ⟨hb,hab,hsep⟩ := mem_filter.mp hB
  have hbs := mem_powerset.mp hb
  refine ⟨B,hbs,hab,hsep,?_⟩
  let g := fun t : ℕ × (ℤ × ℤ) => ((t.1:ℤ)+t.2.2-t.2.1).toNat
  let W := B ×ˢ (D ×ˢ D)
  have hc : S ⊆ B ∪ W.image g := by
    intro x hx
    by_contra h
    have hxB : x ∉ B := fun h' => h (mem_union_left _ h')
    have he (y : ℕ) (hy : y ∈ B) (a : ℤ) (ha : a ∈ D) (b : ℤ) (hb : b ∈ D)
        (e : (x:ℤ)+a = y+b) : False := by
      apply h
      apply mem_union_right
      refine mem_image.mpr ⟨(y,a,b),mem_product.mpr ⟨hy,mem_product.mpr ⟨ha,hb⟩⟩,?_⟩
      change ((y:ℤ)+b-a).toNat = x
      rw [← e,add_sub_cancel_right,Int.toNat_natCast]
    have hi : spaced (insert x B) D := by
      intro y hy z hz a ha b hb e
      rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
      · rfl
      · exact (he z hz' a ha b hb e).elim
      · exact (he y hy' b hb a ha e.symm).elim
      · exact hsep y hy' z hz' a ha b hb e
    have h' := hmax (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hbs),
      hab.trans (subset_insert _ _),hi⟩)
    rw [card_insert_of_notMem hxB] at h'
    omega
  calc
    _ ≤ (B ∪ W.image g).card := card_le_card hc
    _ ≤ B.card + (W.image g).card := card_union_le _ _
    _ ≤ B.card + W.card := Nat.add_le_add_left card_image_le _
    _ = B.card + B.card*(D.card*D.card) := by unfold W; rw [card_product,card_product]
    _ ≤ B.card + B.card*(5*5) := by gcongr
    _ = _ := by ring

theorem thin (D : Finset ℤ) (hd : D.card ≤ 5) (S R : Finset ℕ) (a : ℕ) (hr : R ⊆ S) (ha : a ∉ S) :
    ∃ C ⊆ S, spaced (insert a C) D ∧ S.card ≤ 26*(C.card+1) ∧ R.card ≤ 26*((C ∩ R).card+1) := by
  have h0 : spaced {a} D := by
    intro x hx y hy _ _ _ _ _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  obtain ⟨B,hb,haB,hsp,hbnd⟩ := thinExtend D hd (insert a R) {a}
    (singleton_subset_iff.mpr (mem_insert_self _ _)) h0
  obtain ⟨T,ht,hbt,hst,hbound⟩ := thinExtend D hd (insert a S) B
    (hb.trans (insert_subset_insert a hr)) hsp
  have hat := hbt (singleton_subset_iff.mp haB)
  let C := T.erase a
  have hc : C ⊆ S := by
    intro x hx
    obtain ⟨hne,hxt⟩ := mem_erase.mp hx
    exact (mem_insert.mp (ht hxt)).resolve_left hne
  have he : insert a C = T := insert_erase hat
  have hsub : B ⊆ insert a (C ∩ R) := by
    intro x hx
    by_cases h : x = a
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨mem_erase.mpr ⟨h,hbt hx⟩,
      (mem_insert.mp (hb hx)).resolve_left h⟩))
  refine ⟨C,hc,he.symm ▸ hst,?_,?_⟩
  · rw [← he,card_insert_of_notMem (show a ∉ C from notMem_erase _ _)] at hbound
    exact (card_le_card (subset_insert a S)).trans hbound
  · have h := card_le_card hsub
    rw [card_insert_of_notMem (fun hx => ha (hc (mem_inter.mp hx).1))] at h
    exact (card_le_card (subset_insert a R)).trans (hbnd.trans (Nat.mul_le_mul_left _ h))

end Crown
