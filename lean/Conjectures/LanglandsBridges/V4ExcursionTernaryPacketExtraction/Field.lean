import Mathlib

theorem ETP.extend (l d : ℕ) [Fact l.Prime] (k : Type) [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    (B : Subalgebra (Padic l) k) [FiniteDimensional (Padic l) B]
    (x : Fin d → k) (i : Fin d) :
    ∃ B' : Subalgebra (Padic l) k, FiniteDimensional (Padic l) B' ∧
      ∀ A : Matrix (Fin d) (Fin d) k, (∀ i j, A i j ∈ B) → A.mulVec x i / x i ∈ B' := by
  let u := fun j => x j / x i
  let C := Algebra.adjoin (Padic l) (Set.range u)
  haveI : Module.Finite (Padic l) C :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range u)
      (fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
  refine ⟨B ⊔ C, Subalgebra.finite_sup B C, ?_⟩
  intro A hA
  change (∑ j, A i j * x j) / x i ∈ (B ⊔ C)
  rw [Finset.sum_div]
  apply Subalgebra.sum_mem
  intro j _
  rw [mul_div_assoc]
  have hj : u j ∈ C := Algebra.subset_adjoin ⟨j,rfl⟩
  exact (B ⊔ C).mul_mem ((show B ≤ B ⊔ C from le_sup_left) (hA i j))
    ((show C ≤ B ⊔ C from le_sup_right) hj)
