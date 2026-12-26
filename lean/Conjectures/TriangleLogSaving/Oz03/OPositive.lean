import Conjectures.TriangleLogSaving.Oz03.OBase

namespace Z3
open Finset OV03 PairErasure OW02 OZ01

namespace Positive

/- All rows have a common point and each has a private point.
   First raise the mass of each row to 56 independently. Then add
   the excess of the total over 112 at the common point. -/

def Fits (Q : Rows) : Prop :=
  ∀ C ∈ Q, C ⊆ D ∧ 50 ∈ C ∧ C.card ≤ 56 ∧
    ∃ x ∈ C, ∀ U ∈ Q, x ∈ U → U = C

private instance (Q : Rows) : Decidable (Fits Q) := by
  unfold Fits
  infer_instance

private lemma observe {C : Finset ℕ} (hc : C ⊆ D) (m : ℕ → ℝ) :
    obs C m = (∑ i ∈ D, m i) - 2 * ∑ i ∈ C, m i := by
  have sub : D.filter (fun i => i ∈ C) = C := by
    ext i
    rw [mem_filter, and_iff_right_of_imp (fun h => hc h)]
  unfold obs
  rw [← sub, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [sub]
  by_cases hi : i ∈ C <;> simp [hi]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma bisect {Q : Rows} (h : Fits Q) :
    ∃ m : ℕ → ℝ, Pos m ∧ ∀ C ∈ Q, obs C m = 0 := by
  classical
  choose! p hp using fun C (hc : C ∈ Q) => (h C hc).2.2.2
  let δ := fun C : Finset ℕ => (56 : ℝ) - C.card
  let f := fun i : ℕ => 1 + ∑ C ∈ Q, if i = p C then δ C else 0
  have large (i) : 1 ≤ f i := by
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro C hc
    split
    · exact sub_nonneg.mpr (by exact_mod_cast (h C hc).2.2.1)
    · exact le_rfl
  have same (C : Finset ℕ) (hc : C ∈ Q) : ∑ i ∈ C, f i = 56 := by
    unfold f
    rw [sum_add_distrib, sum_comm (s := C) (t := Q)]
    have sum : (∑ U ∈ Q, ∑ i ∈ C, if i = p U then δ U else 0) = δ C := by
      rw [sum_eq_single_of_mem C hc]
      · simp [(hp C hc).1]
      intro U hu ne
      have hn : p U ∉ C := fun hi => ne ((hp U hu).2 C hc hi).symm
      simp [hn]
    rw [sum]
    simp [δ]
  let t := (∑ i ∈ D, f i) - 112
  have ht : 0 ≤ t := by
    have hb := sum_le_sum (s := D) (fun i _ => large i)
    rw [sum_const, show D.card = 171 from card_range _, nsmul_eq_mul] at hb
    norm_num at hb
    exact sub_nonneg.mpr (le_trans (by norm_num : (112:ℝ) ≤ 171) hb)
  let m := fun i : ℕ => f i + if i = 50 then t else 0
  have inc (U : Finset ℕ) (hu : 50 ∈ U) :
      ∑ i ∈ U, m i = (∑ i ∈ U, f i) + t := by
    simp [m, sum_add_distrib, hu]
  refine ⟨m, ?_, ?_⟩
  · intro i _
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (large i))
      (by split <;> first | exact ht | exact le_rfl)
  · intro C hc
    rw [observe (h C hc).1, inc D (by decide), inc C (h C hc).2.1, same C hc]
    unfold t
    ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma four :
    ∀ b ∈ range 3, ∀ k ∈ OZ03Ext.pool b, ∀ U ∈ adjRows (OZ03Ext.pack b k),
      U ∈ leftRows ∪ rightRows ∧ (insert U (OZ03Ext.pack b k)).card = 4 ∧
        Fits (insert U (OZ03Ext.pack b k)) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
lemma five : ∀ Q ∈ extra5, Q.card = 5 ∧ Fits Q := by
  decide +kernel

lemma old {C : Finset ℕ} (h : C ∈ leftRows ∪ rightRows) : C ∈ M := by
  rcases mem_union.mp h with hh | hh
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hh
    have sub : leftIds ⊆ I := by decide
    exact mem_image_of_mem row (sub hi)
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hh
    have sub : rightIds ⊆ I := by decide
    exact mem_image_of_mem row (sub hi)

end Positive

theorem extra_lower {H : Rows} (h : H ∈ OZ03Ext.ready3) (combo : H ∈ OZ03Ext.combos) :
    extra4 H ⊆ OU02.quads (M ∪ H) := by
  classical
  obtain ⟨b, hb, mem⟩ := mem_biUnion.mp combo
  obtain ⟨k, hk, rfl⟩ := mem_image.mp mem
  intro Q hQ
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hQ
  obtain ⟨old, size, fits⟩ := Positive.four b hb k hk U hU
  obtain ⟨m, pm, hz⟩ := Positive.bisect fits
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, size⟩, m, pm, hz⟩
  exact insert_subset (mem_union_left _ (Positive.old old)) (fun _ hu => mem_union_right _ hu)

theorem five_lower : extra5 ⊆ five := by
  classical
  intro Q hQ
  obtain ⟨size, fits⟩ := Positive.five Q hQ
  obtain ⟨m, pm, hz⟩ := Positive.bisect fits
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, size⟩, m, pm, hz⟩
  obtain ⟨⟨U, V⟩, hp, rfl⟩ := mem_image.mp hQ
  obtain ⟨hu, hv⟩ := mem_product.mp hp
  have old : ({U, V} : Rows) ⊆ M := insert_subset
    (Positive.old (mem_union_left _ hu)) (singleton_subset_iff.mpr
      (Positive.old (mem_union_right _ hv)))
  exact union_subset (fun _ hx => mem_union_right _ hx) (fun _ hx => mem_union_left _ (old hx))

end Z3
