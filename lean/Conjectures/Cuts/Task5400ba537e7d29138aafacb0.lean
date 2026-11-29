import Mathlib

namespace Conjectures.Cuts.Task5400ba537e7d29138aafacb0_aux

/-- The range of a difference of linear maps is contained in the sum of the ranges. -/
private lemma range_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (f g : (n → ℝ) →ₗ[ℝ] (m → ℝ)) :
    LinearMap.range (f - g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
  rintro _ ⟨v, rfl⟩
  have h1 : f v ∈ LinearMap.range f := ⟨v, rfl⟩
  have h2 : -(g v) ∈ LinearMap.range g := ⟨-v, by rw [map_neg]⟩
  have h3 : (f - g) v = f v + -(g v) := by simp [sub_eq_add_neg]
  rw [h3]
  exact Submodule.add_mem_sup h1 h2

/-- Subadditivity of matrix rank. -/
lemma rank_sub_le {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  have h : (A - B).mulVecLin = A.mulVecLin - B.mulVecLin := by
    ext v i
    simp [Matrix.mulVecLin]
  rw [h]
  refine le_trans (Submodule.finrank_mono (range_sub_le A.mulVecLin B.mulVecLin)) ?_
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- The all-ones matrix has rank at most one. -/
lemma rank_ones_le (p q : ℕ) :
    (Matrix.of fun (_ : Fin p) (_ : Fin q) => (1 : ℝ)).rank ≤ 1 := by
  have h : (Matrix.of fun (_ : Fin p) (_ : Fin q) => (1 : ℝ)) =
      Matrix.vecMulVec (fun _ : Fin p => (1 : ℝ)) (fun _ : Fin q => (1 : ℝ)) := by
    ext i j
    simp [Matrix.vecMulVec]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

end Conjectures.Cuts.Task5400ba537e7d29138aafacb0_aux

theorem Conjectures.Cuts.Task5400ba537e7d29138aafacb0 :
    ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),
      (Matrix.of fun (x4 : Fin x1) (x5 : Fin x2) => (1 : ℝ) - x3 x4 x5).rank ≤
        x3.rank + (1 : ℕ) := by
  intro x1 x2 x3
  have hC : (Matrix.of fun (x4 : Fin x1) (x5 : Fin x2) => (1 : ℝ) - x3 x4 x5) =
      (Matrix.of fun (_ : Fin x1) (_ : Fin x2) => (1 : ℝ)) - x3 := by
    ext i j
    simp
  rw [hC]
  have h1 := Conjectures.Cuts.Task5400ba537e7d29138aafacb0_aux.rank_sub_le
    (Matrix.of fun (_ : Fin x1) (_ : Fin x2) => (1 : ℝ)) x3
  have h2 := Conjectures.Cuts.Task5400ba537e7d29138aafacb0_aux.rank_ones_le x1 x2
  omega
