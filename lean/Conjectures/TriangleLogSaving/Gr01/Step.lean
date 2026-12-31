import Conjectures.TriangleLogSaving.Gr01.Core

namespace GR
open Finset

theorem step (P E C H : Finset ℤ) (f g w : ℤ → ℝ)
    (hw : ∀ z ∈ E, 0 ≤ w z) (hw0 : ∀ z ∉ E, w z = 0)
    (he : ∀ z : ℤ, (∑ j ∈ C, f j * (if z-j ∈ P then (1:ℝ) else 0)) =
      ∑ j ∈ H, g j * w (z-j))
    (F : Node → Finset ℤ) (p : ℤ) (a : Node) (hf : fits P E p a) :
    (∃ v : ℤ → ℝ, (∀ z ∈ a.2, 0 ≤ v z) ∧ (∀ z ∉ a.2, v z = 0) ∧
      ∀ z ∈ F a, (∑ j ∈ C, f j * (if z-j ∈ a.1 then (1:ℝ) else 0)) =
        ∑ j ∈ H, g j * v (z-j)) ∨
    (∃ b ∈ nextX C F a ∪ nextY H F a, fits P E p b) := by
  by_cases h : ∃ b ∈ nextX C F a ∪ nextY H F a, fits P E p b
  · exact Or.inr h
  left
  refine ⟨fun z => if z ∈ a.2 then w (p+z) else 0, ?_, ?_, ?_⟩
  · intro z hz
    simp only [if_pos hz]
    exact hw _ (hf.2 _ hz)
  · intro z hz
    exact if_neg hz
  intro z hz
  refine Eq.trans ?_ ((he (p+z)).trans ?_)
  · apply sum_congr rfl
    intro j hj
    have em : z-j ∈ a.1 ↔ p+z-j ∈ P := by
      rw [add_sub_assoc]
      refine ⟨hf.1 _, ?_⟩
      intro hp
      by_contra hn
      apply h
      refine ⟨(insert (z-j) a.1, a.2), mem_union.mpr (.inl ?_), ?_, hf.2⟩
      · exact mem_image.mpr ⟨(z,j), mem_filter.mpr ⟨mem_product.mpr ⟨hz,hj⟩, hn⟩, rfl⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl|hl
        · exact hp
        · exact hf.1 l hl
    simp only [em]
  · apply sum_congr rfl
    intro j hj
    rw [add_sub_assoc]
    by_cases hn : z-j ∈ a.2
    · simp only [if_pos hn]
    simp only [if_neg hn]
    congr 1
    apply hw0
    intro hp
    apply h
    refine ⟨(a.1, insert (z-j) a.2), mem_union.mpr (.inr ?_), hf.1, ?_⟩
    · exact mem_image.mpr ⟨(z,j), mem_filter.mpr ⟨mem_product.mpr ⟨hz,hj⟩, hn⟩, rfl⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact hp
      · exact hf.2 l hl

end GR
