import Conjectures.TriangleLogSaving.Oh04.Separation

namespace OI
open OE Finset
open scoped Classical

lemma lin_flip (U : Finset ℕ) (w : ℕ → ℝ) : lin (D \ U) w = -lin U w := by
  unfold lin
  rw [← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro i hi
  by_cases e : i ∈ U <;> simp [hi,e]

private lemma row_only {A B C : Finset ℕ} (pa : ∃ i ∈ A, i ∉ B ∧ i ∉ C) :
    A ≠ B ∧ A ≠ C := by
  obtain ⟨i,h,u,v⟩ := pa
  exact ⟨fun e => u (e ▸ h),fun e => v (e ▸ h)⟩

set_option maxRecDepth 8000 in
theorem forced {a b c : ℕ} {U : Finset ℕ} (hu : U ∈ pool)
    (ha : a ∈ keep) (hb : b ∈ keep) (hc : c ∈ keep)
    (side : Finset ℕ) (hs : side = U ∨ side = OE.D \ U)
    (pa : ∃ i ∈ OE.row a, i ∉ OE.row b ∧ i ∉ OE.row c)
    (pb : ∃ i ∈ OE.row b, i ∉ OE.row c ∧ i ∉ OE.row a)
    (pc : ∃ i ∈ OE.row c, i ∉ OE.row a ∧ i ∉ OE.row b)
    (hx : ∃ x ∈ side, x ∈ OE.row a ∧ x ∈ OE.row b ∧ x ∈ OE.row c)
    (hy : ∃ y ∈ OE.D, y ∉ side ∧ y ∉ OE.row a ∧ y ∉ OE.row b ∧ y ∉ OE.row c) :
    Cases (OE.row a) (OE.row b) (OE.row c) side := by
  obtain ⟨hU,_,_,hno,hv⟩ := mem_filter.mp hu
  have ss : side ⊆ D := by
    rcases hs with e|e
    · rw [e]; exact mem_powerset.mp hU
    · rw [e]; exact sdiff_subset
  refine separation (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
    ss pa pb pc hx hy ?_
  rintro ⟨m, hm, ra, rb, rc, rs⟩
  have rU : lin U m = 0 := by
    rcases hs with e|e
    · rwa [e] at rs
    · rw [e,lin_flip,neg_eq_zero] at rs
      exact rs
  have aa : row a ∈ old := mem_image_of_mem row ha
  have ab : row b ∈ old := mem_image_of_mem row hb
  have ac : row c ∈ old := mem_image_of_mem row hc
  have ua : U ≠ row a := by rintro rfl; exact hno aa
  have ub : U ≠ row b := by rintro rfl; exact hno ab
  have uc : U ≠ row c := by rintro rfl; exact hno ac
  apply hv
  refine ⟨{U,row a,row b,row c}, mem_powersetCard.mpr ⟨?_,?_⟩,m,hm,?_⟩
  · intro V hV
    simp only [mem_insert,mem_singleton] at hV
    rcases hV with rfl|rfl|rfl|rfl <;> simp [aa,ab,ac]
  · simp [ua,ub,uc,(row_only pa).1,(row_only pa).2,(row_only pb).1]
  · simp [rU,ra,rb,rc]
end OI
