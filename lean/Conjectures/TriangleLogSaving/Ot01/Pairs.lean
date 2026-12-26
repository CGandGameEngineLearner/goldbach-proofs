import Conjectures.TriangleLogSaving.Ot01.PairTest

namespace OT01
open Finset
open scoped Classical

namespace Exclusion

/- Adapt OR03.Sweep.read_mark and no_four (Or03.CellRules) to two
   retained rows and two additional cuts. OK01 supplies the strictly
   positive mass, including when the four cuts have been complemented. -/
private lemma vanish {C : Finset ℕ} {m : ℕ → ℝ} {f : Bool}
    (h : ∑ x ∈ D, K.bmSign (K.bmFlip (mark C) f) x * m x = 0) :
    lin C m = 0 := by
  have eq : lin C m = ∑ x ∈ D, K.bmSign (mark C) x * m x := by
    unfold lin K.lin
    refine sum_congr rfl fun x _ => ?_
    simp [K.bmSign,mem_mark,ite_mul]
  rw [eq]
  cases f
  · exact h
  · have h' : ∑ x ∈ D, K.bmSign (mark C) x * m x =
        -(∑ x ∈ D, K.bmSign (K.bmFlip (mark C) true) x * m x) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => ?_
      have e : x < 171 := mem_range.mp hx
      have flip : (K.bmFlip (mark C) true).testBit x = !((mark C).testBit x) := by
        change (mark C ^^^ (2^171-1)).testBit x = _
        rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true e, Bool.xor_true]
      cases b : (mark C).testBit x <;> simp [K.bmSign, flip, b]
    rw [h',h,neg_zero]

private lemma impossible {H : Finset (Finset ℕ)} (hv : valid H) (hf : free (B ∪ H))
    {C U : Finset ℕ} (hc : C ∈ H) (hu : U ∈ H) (ne : mark C ≠ mark U)
    {z : ℕ × ℕ × ℕ} (hz : z ∈ plans)
    (yes : conflict (mark C) (mark U) z = true) : False := by
  obtain ⟨i,j,t⟩ := z
  obtain ⟨hi,hj,ij⟩ := legal _ hz
  unfold conflict at yes
  obtain ⟨m,hm,a,b,c,d⟩ := K.bmBalanced yes
  have hc' : C ∉ B := (hv _ hc).1.2.1
  have hu' : U ∉ B := (hv _ hu).1.2.1
  have ri : r i ∈ B := mem_image_of_mem r hi
  have rj : r j ∈ B := mem_image_of_mem r hj
  have hi' : lin (r i) m = 0 := (row_eq hi).symm ▸ K.bmLin c
  have hj' : lin (r j) m = 0 := (row_eq hj).symm ▸ K.bmLin d
  have sub : ({U,r i,r j} : Finset (Finset ℕ)) ⊆ B ∪ H :=
    insert_subset (mem_union_right _ hu) (insert_subset (mem_union_left _ ri)
      (singleton_subset_iff.mpr (mem_union_left _ rj)))
  have size : ({U,r i,r j} : Finset (Finset ℕ)).card = 3 := by
    exact card_eq_three.mpr ⟨U,r i,r j, fun h => hu' (h.symm ▸ ri),
      fun h => hu' (h.symm ▸ rj),fun h => ij.ne (row_inj hi hj h),rfl⟩
  have miss : C ∉ ({U,r i,r j} : Finset (Finset ℕ)) := by
    simp only [mem_insert,mem_singleton]
    rintro (e|e|e)
    · exact ne (congrArg mark e)
    · exact hc' (e.symm ▸ ri)
    · exact hc' (e.symm ▸ rj)
  have bad : insert C {U,r i,r j} ∈ quads (B ∪ H) := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨insert_subset (mem_union_right _ hc) sub,?_⟩,m,hm,?_⟩
    · rw [card_insert_of_notMem miss,size]
    · intro Z hZ
      simp only [mem_insert,mem_singleton] at hZ
      rcases hZ with rfl|rfl|rfl|rfl
      · exact vanish a
      · exact vanish b
      · exact hi'
      · exact hj'
  unfold free at hf
  rw [hf] at bad
  exact notMem_empty _ bad

end Exclusion

open Exclusion

theorem pair_rule {H : Finset (Finset ℕ)} (hv : valid H) (hf : free (B ∪ H))
    {C U : Finset ℕ} (hc : C ∈ H) (hu : U ∈ H) :
    compatible (mark C) (mark U) = true := by
  rw [compatible,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true']
  by_cases h : mark C = mark U
  · exact .inl h
  right
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨z,hz,yes⟩ := List.any_eq_true.mp e
  exact impossible hv hf hc hu h hz yes

end OT01
