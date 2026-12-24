import Mathlib

open Finset

theorem Conjectures.Goldbach.Cond2GramLayers : (∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (n k : ℕ) (e : OrthonormalBasis (Fin n) ℝ E) (T : E →ₗ[ℝ] F),
  (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    Matrix.det (Matrix.of fun i j : s => Inner.inner ℝ (T (e i)) (T (e j)))) =
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ∏ i ∈ s, T.singularValues i.val ^ 2) := by
  intro E F _ _ _ _ _ _ n k e T
  have hn : Module.finrank ℝ E = n := by simp [Module.finrank_eq_card_basis e.toBasis]
  by_cases hk : k ≤ Fintype.card (Fin n)
  · let B := (LinearMap.adjoint T).comp T
    let A := LinearMap.toMatrix e.toBasis e.toBasis B
    let d := fun i : Fin n => T.singularValues i.val ^ 2
    have he : ∀ i j, A i j = inner ℝ (T (e i)) (T (e j)) := by
      intro i j
      unfold A
      rw [LinearMap.toMatrix_apply]
      change (e.repr (B (e j))) i = _
      rw [e.repr_apply_apply]
      exact T.adjoint_inner_right _ _
    have hc : A.charpoly = (Matrix.diagonal d).charpoly := by
      rw [LinearMap.charpoly_toMatrix, T.isSymmetric_adjoint_comp_self.charpoly_eq hn,
        Matrix.charpoly_diagonal]
      simp [d, T.sq_singularValues_fin hn]
    have hh := congrArg (fun p : Polynomial ℝ => p.coeff (Fintype.card (Fin n) - k)) hc
    rw [Matrix.charpoly_coeff_eq_sum_minors _ k hk,
      Matrix.charpoly_coeff_eq_sum_minors _ k hk] at hh
    refine Eq.trans ?_ ((mul_left_cancel₀ (by exact pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) hh).trans ?_)
    · refine sum_congr rfl fun s _ => congrArg Matrix.det ?_
      ext a b
      exact (he a b).symm
    · refine sum_congr rfl fun s _ => ?_
      rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
      exact Finset.prod_attach s d
  · rw [powersetCard_eq_empty.mpr (by rw [card_univ]; omega), sum_empty, sum_empty]
