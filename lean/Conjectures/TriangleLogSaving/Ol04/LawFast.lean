import Conjectures.TriangleLogSaving.Ol04.LawFold

namespace OL.Law
open Finset

/- Each checked point set meets every retained row evenly. Their four
membership bits separate the ten candidate points from all others. -/
private def tests : List ℕ := [
  2789537408301750190283037158032815547542380867693633,
  854511022334472566183128897256579202273630455150090,
  2063601801628052184547496431593899081823338441778896,
  1947006162945369443858205634890126033527866820221024]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem checks :
    tests.all (fun w => !fast full w &&
      (List.range 175).all (fun j => fast (R j) w == (decide (j ∈ L) && w.testBit 0))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem screen :
    ∀ x ∈ D, x ∉ X → tests.any (fun w => w.testBit x != w.testBit 0) = true := by
  decide +kernel

open scoped Classical

private theorem test_law {w : ℕ} (hw : w ∈ tests) : view w ∈ laws ∧
    ∀ i ∈ L, dot (R i) w = w.testBit 0 := by
  have h := List.all_eq_true.mp checks w hw
  simp only [fast_eq,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range,beq_iff_eq] at h
  have sub : view w ⊆ D := filter_subset _ _
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,?_,?_⟩,?_⟩
  · have e := (dot_spec sub full_eq (view_eq w)).mp h.1
    rwa [inter_eq_right.mpr sub] at e
  · intro U hU
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hU
    obtain ⟨hj,hL⟩ := mem_sdiff.mp hj
    apply (dot_spec sub (R_eq j hj) (view_eq w)).mp
    rw [h.2 j (mem_range.mp hj),decide_eq_false hL,Bool.false_and]
  · intro i hi
    rw [h.2 i (mem_range.mp (slotI hi)),decide_eq_true hi,Bool.true_and]

theorem only_options {i x : ℕ} (hi : i ∈ L) (hx : x ∈ D) (hn : x ∉ r i)
    (hok : ok (insert x (r i))) : x ∈ opts i := by
  refine List.mem_filter.mpr ⟨?_,?_⟩
  · by_contra hx'
    obtain ⟨w,hw,hd⟩ := List.any_eq_true.mp (screen x hx hx')
    obtain ⟨hW,hslot⟩ := test_law hw
    have he := dot_spec (filter_subset _ _) (R_eq i (slotI hi)) (view_eq w)
    rw [hslot _ hi] at he
    have hvalid := hok _ hW
    by_cases hxw : x ∈ view w
    · have h1 := (view_eq _ _ hx).mpr hxw
      rw [h1] at hd
      have h0 : w.testBit 0 = false := Bool.eq_false_iff.mpr (Ne.symm (bne_iff_ne.mp hd))
      have heq : insert x (r i) ∩ view w = insert x (r i ∩ view w) := by
        ext y
        by_cases hy : y = x <;> simp [hy,hxw]
      rw [heq,card_insert_of_notMem (fun hm => hn (mem_inter.mp hm).1),Nat.even_iff] at hvalid
      have hg := he.mp h0
      change Even (r i ∩ view w).card at hg
      rw [Nat.even_iff] at hg
      omega
    · have h0 := Bool.eq_false_iff.mpr (fun h => hxw ((view_eq _ _ hx).mp h))
      rw [h0] at hd
      have heq : insert x (r i) ∩ view w = r i ∩ view w := by
        ext y
        by_cases hy : y = x <;> simp [hy,hxw]
      rw [heq] at hvalid
      exact (bne_iff_ne.mp hd) (he.mpr hvalid).symm
  · rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun he => hn ((R_eq i (slotI hi) x hx).mp he))

end OL.Law
