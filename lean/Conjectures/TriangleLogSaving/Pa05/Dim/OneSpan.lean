import Conjectures.TriangleLogSaving.Pa05.Dim.Upper
import Conjectures.TriangleLogSaving.Pa05.Dim.Response

/- SPDX-License-Identifier: Apache-2.0
   Exact generator list for each single augmentation. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical

theorem one_span (k : ℕ) (hk : k < 42) (hc : criterion k)
    (out : fix k ∉ M)
    (free : ∀ F ∈ (insert (fix k) M).powersetCard 4,
      ¬ ∃ m, pos m ∧ ∀ U ∈ F, sc m U = 0) :
    one k = Submodule.span ℝ (vector k '' (↑(lit k) : Set ℕ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro a ha
    obtain ⟨x,y,hx,hy,same,rfl⟩ := ha
    by_cases he : ∀ i ∈ D, x i = y i
    · have hz : obs x y = 0 := by
        funext i
        rw [obs,Pi.zero_apply,sub_eq_zero]
        exact sum_congr rfl fun j hj => by rw [he j hj]
      rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨n,hn,t,h⟩ := upper_direction k hk hc out free (read_fix hc) x y hx hy same he
    rw [h]
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨n,hn,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,rfl⟩
    exact in_space hc hn

end CollisionSpan
