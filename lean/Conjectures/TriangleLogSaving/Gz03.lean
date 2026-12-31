import Conjectures.TriangleLogSaving.Gz03.Diff

open ZDiff Finset
set_option maxHeartbeats 400000 in

theorem Conjectures.TriangleLogSaving.Gz03 : (open scoped Classical in
let R := fun (S : Finset ℕ) (d : ℕ) => (S.filter fun x => x+d ∈ S).card
let cong := fun S T : Finset ℕ => ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
∀ S T : Finset ℕ, S.card = T.card → ¬ cong S T →
 (∀ d : ℕ, 0 < d → R S d = R T d) →
 let W := S ∩ T
 let r := (S \ T).card
 ∀ M J : ℕ, (∀ d : ℕ, 0 < d → R W d ≤ M) →
   (∀ a : ℕ, ((W ×ˢ W).filter fun xy => xy.1+xy.2=a).card ≤ J) →
   W.card ≤ r*(M+J) + r*(r-1)) := by
  classical
  intro read cong S T hcard hn hr W r M J hm hj
  have hA : ∃ a ∈ S, a ∉ T := by
    by_contra! h
    have e := eq_of_subset_of_card_le (show S ⊆ T from fun x hx => h x hx) hcard.ge
    apply hn
    refine ⟨0,1,.inl rfl,?_⟩
    intro x
    simp [e]
  obtain ⟨a,ha,hat⟩ := hA
  let B := T \ S
  have hb : B.card = r := by
    have h1 := card_sdiff_add_card_inter T S
    have h2 := card_sdiff_add_card_inter S T
    rw [inter_comm T S] at h1
    unfold B r
    omega
  let D (b : ℕ) := ((W ×ˢ W).filter fun p => (p.2:ℤ)-p.1=(b:ℤ)-a).image Prod.fst
  let A (b : ℕ) := ((W ×ˢ W).filter fun p => p.1+p.2=b+a).image Prod.fst
  let E := B.offDiag.image (fun p => a+p.2-p.1)
  have hD (b : ℕ) (h : b ∈ B) : (D b ∪ A b).card ≤ M + J := by
    have hne : b ≠ a := fun e => hat (e ▸ (mem_sdiff.mp h).1)
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (diffBound W M hm ((b:ℤ)-a) (by omega)))
      (card_image_le.trans (hj (b+a))))
  have hE : E.card ≤ r*(r-1) := by
    refine card_image_le.trans ?_
    rw [offDiag_card,hb,Nat.mul_sub_one]
  refine le_trans (b := ((B.biUnion fun b => D b ∪ A b) ∪ E).card) (card_le_card ?_) ?_
  · intro w hw
    have haw : w ≠ a := fun e => hat (e ▸ (mem_inter.mp hw).2)
    obtain ⟨x,hx,y,hy,hxy,hnew⟩ := newPair S T W rfl hr a w (mem_sdiff.mpr ⟨ha,hat⟩) hw
    by_cases hxs : x ∈ S
    · have hyb : y ∈ B := mem_sdiff.mpr ⟨hy,hnew.resolve_left (not_not.mpr hxs)⟩
      refine mem_union.mpr (.inl (mem_biUnion.mpr ⟨y,hyb,mem_union.mpr (.inr ?_)⟩))
      exact mem_image.mpr ⟨(w,x),mem_filter.mpr
        ⟨mem_product.mpr ⟨hw,mem_inter.mpr ⟨hxs,hx⟩⟩,by dsimp;omega⟩,rfl⟩
    have hxb : x ∈ B := mem_sdiff.mpr ⟨hx,hxs⟩
    by_cases hys : y ∈ S
    · refine mem_union.mpr (.inl (mem_biUnion.mpr ⟨x,hxb,mem_union.mpr (.inl ?_)⟩))
      exact mem_image.mpr ⟨(w,y),mem_filter.mpr
        ⟨mem_product.mpr ⟨hw,mem_inter.mpr ⟨hys,hy⟩⟩,by dsimp;omega⟩,rfl⟩
    · have hyb : y ∈ B := mem_sdiff.mpr ⟨hy,hys⟩
      exact mem_union.mpr (.inr (mem_image.mpr ⟨(x,y),
        mem_offDiag.mpr ⟨hxb,hyb,show x ≠ y by omega⟩,by dsimp;omega⟩))
  · have z := card_biUnion_le_card_mul B (fun b => D b ∪ A b) (M+J) hD
    rw [hb] at z
    exact (card_union_le _ _).trans (Nat.add_le_add z hE)
