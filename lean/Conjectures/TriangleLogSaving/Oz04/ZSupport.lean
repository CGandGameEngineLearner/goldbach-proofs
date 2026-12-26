import Mathlib

namespace Z4
open Finset

theorem four_sum {I : Finset ℕ} {i j k e : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (he : e ∈ I)
    (ij : i ≠ j) (ik : i ≠ k) (ie : i ≠ e)
    (jk : j ≠ k) (je : j ≠ e) (ke : k ≠ e)
    (f g : ℕ → ℝ)
    (hs : ∀ a ∈ I, a ≠ e → f a ≠ 0 → a ∈ ({i,j,k} : Finset ℕ))
    (hz : ∑ a ∈ I, f a * g a = 0) :
    f i * g i + f j * g j + f k * g k + f e * g e = 0 := by
  have sub : ({i,j,k,e} : Finset ℕ) ⊆ I := by
    exact insert_subset_iff.mpr ⟨hi,insert_subset_iff.mpr
      ⟨hj,insert_subset_iff.mpr ⟨hk,singleton_subset_iff.mpr he⟩⟩⟩
  have zero : ∑ a ∈ ({i,j,k,e} : Finset ℕ), f a * g a = 0 := by
    refine (sum_subset sub ?_).trans hz
    intro a ha out
    simp only [mem_insert,mem_singleton,not_or] at out
    have hfa : f a = 0 := by
      by_contra h
      have m := hs a ha out.2.2.2 h
      simp [out.1,out.2.1,out.2.2.1] at m
    rw [hfa,zero_mul]
  simpa [ij,ik,ie,jk,je,ke,add_assoc] using zero

end Z4
