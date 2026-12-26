import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.PairTest

namespace OT03
open Finset
open scoped Classical

namespace Exclusion

private lemma direction {xs : List (ℕ × ℕ)} (all : scan xs = true)
    {x y : ℕ × ℕ} (hx : x ∈ xs) (hy : y ∈ xs) :
    check x y = true ∨ check y x = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [scan, Bool.and_eq_true, List.all_eq_true] at all
    rcases List.mem_cons.mp hx with h|h
    · subst x
      rcases List.mem_cons.mp hy with g|g
      · subst y
        exact .inl (by simp [check])
      · exact .inl (all.1 y g)
    · rcases List.mem_cons.mp hy with g|g
      · subst y
        exact .inr (all.1 x h)
      · exact ih all.2 h g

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

private lemma one_way {H : Finset (Finset ℕ)} (hv : valid H) (hf : free (B ∪ H))
    {C U : Finset ℕ} (hc : C ∈ H) (hu : U ∈ H) {k l : ℕ} (ne : k ≠ l)
    (h : check (mark C,k) (mark U,l) = true) :
    (k = 3 ∨ k = 4 ∨ k = 5) ∧ (l = 3 ∨ l = 4 ∨ l = 5) ∧
      ∃ i ∈ finals, flag (mark C) i = false ∧ flag (mark U) i = false := by
  simp only [check, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at h
  rcases h with ((h | yes) | ⟨e,z,hz,w⟩)
  · exact (ne h).elim
  · simp only [allowed, light, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      List.any_eq_true, Bool.not_eq_true'] at yes
    obtain ⟨⟨a,b⟩,i,hi,u,v⟩ := yes
    exact ⟨or_assoc.mp a,or_assoc.mp b,i,by simpa [finals] using hi,u,v⟩
  · exact (impossible hv hf hc hu e hz w).elim

end Exclusion

open Exclusion

theorem pair_rule {H : Finset (Finset ℕ)} (hv : valid H) (hf : free (B ∪ H))
    {C U : Finset ℕ} (hc : C ∈ H) (hu : U ∈ H) {k l : ℕ}
    (h : (mark C,k) ∈ special) (h' : (mark U,l) ∈ special) (ne : k ≠ l) :
    (k = 3 ∨ k = 4 ∨ k = 5) ∧ (l = 3 ∨ l = 4 ∨ l = 5) ∧
      ∃ i ∈ finals, flag (mark C) i = false ∧ flag (mark U) i = false := by
  rcases direction complete h h' with a | a
  · exact one_way hv hf hc hu ne a
  obtain ⟨u,v,i,hi,d,e⟩ := one_way hv hf hu hc ne.symm a
  exact ⟨v,u,i,hi,e,d⟩

end OT03
