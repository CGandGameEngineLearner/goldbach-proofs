import Mathlib
import Conjectures.TriangleLogSaving.Os04.Fit
import Conjectures.TriangleLogSaving.Os04.LocalSet
import Conjectures.TriangleLogSaving.Os04.Sample

namespace F
open Finset
open scoped Classical

theorem axis_unique {C U : Finset ℕ} {i : ℕ} (hc : C ∈ E) (hu : U ∈ E)
    (ha : Axis C i) (hb : Axis U i) : C = U := by
  have hv' := (mem_filter.mp hc).2.1.2.2
  have hu' := (mem_filter.mp hu).2.1.2.2
  have hh := flip_card (V := paint (extra i)) (filter_subset _ _)
  rcases ha.2 with h1|h1 <;> rcases hb.2 with h2|h2
  · exact h1.trans h2.symm
  · rw [h1] at hv'
    rw [h2] at hu'
    omega
  · rw [h1] at hv'
    rw [h2] at hu'
    omega
  exact h1.trans h2.symm

theorem choices_ok {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ} (hs : H ⊆ E)
    (ha : Encodes H a) {A : Finset (Finset ℕ)} (hA : A ⊆ H)
    (hw : A.image a ∈ choices) : A ∈ book := by
  obtain ⟨k,hk,hk'⟩ := mem_image.mp hw
  refine mem_image.mpr ⟨k,hk,?_⟩
  have match_row {j : ℕ} {C : Finset ℕ} (hj : j ∈ range 2) (hc : C ∈ A)
      (e : ref k j = a C) : showrow k j = C := by
    have hg := refAxis (mem_range.mp hk) (lt_trans (mem_range.mp hj) (by decide : 2 < 10))
    rw [e] at hg
    exact axis_unique (sample_sub (mem_range.mp hk) (couple_sub k (mem_image_of_mem _ hj)))
      (hs (hA hc)) hg (ha.2 _ (hA hc))
  ext C
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have t : ref k j ∈ indexes k := mem_image_of_mem _ hj
    rw [hk'] at t
    obtain ⟨U,hU,e⟩ := mem_image.mp t
    exact (match_row hj hU e.symm).symm ▸ hU
  intro hc
  have t := mem_image_of_mem a hc
  rw [← hk'] at t
  obtain ⟨j,hj,e⟩ := mem_image.mp t
  exact mem_image.mpr ⟨j,hj,match_row hj hc e⟩
end F
