import Mathlib

open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.Type2FiniteCorrelationDispersion_aux

theorem gram_identity {ι κ : Type*} (u : Finset ι) (v : Finset κ) (z : κ → ι → ℂ) :
    (∑ i ∈ u, (∑ j ∈ v, z j i) * conj (∑ j ∈ v, z j i)) =
      ∑ j ∈ v, ∑ k ∈ v, ∑ i ∈ u, z j i * conj (z k i) := by
  classical
  simp only [map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem energy_le_of_correlation {ι κ : Type*} (u : Finset ι) (v : Finset κ)
    (z : κ → ι → ℂ) (G : κ → κ → ℝ)
    (hG : ∀ j ∈ v, ∀ k ∈ v, ‖∑ i ∈ u, z j i * conj (z k i)‖ ≤ G j k) :
    (∑ i ∈ u, ‖∑ j ∈ v, z j i‖ ^ 2) ≤ ∑ j ∈ v, ∑ k ∈ v, G j k := by
  have hid : ((∑ i ∈ u, ‖∑ j ∈ v, z j i‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ v, ∑ k ∈ v, ∑ i ∈ u, z j i * conj (z k i) := by
    rw [← gram_identity u v z]
    push_cast
    simp only [Complex.mul_conj']
  have hnn : 0 ≤ (∑ i ∈ u, ‖∑ j ∈ v, z j i‖ ^ 2) := by positivity
  calc
    (∑ i ∈ u, ‖∑ j ∈ v, z j i‖ ^ 2) =
        ‖((∑ i ∈ u, ‖∑ j ∈ v, z j i‖ ^ 2 : ℝ) : ℂ)‖ :=
      (Complex.norm_of_nonneg hnn).symm
    _ = ‖∑ j ∈ v, ∑ k ∈ v, ∑ i ∈ u, z j i * conj (z k i)‖ := by rw [hid]
    _ ≤ ∑ j ∈ v, ‖∑ k ∈ v, ∑ i ∈ u, z j i * conj (z k i)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ v, ∑ k ∈ v, G j k := by
      apply Finset.sum_le_sum
      intro j hj
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hG j hj k hk)

end Conjectures.Goldbach.Type2FiniteCorrelationDispersion_aux

namespace Conjectures.Goldbach

/-- Finite dispersion bound with an entrywise bound on the Gram matrix.
In the Type-II band pair, index the rows by products of the first two completed
frequencies and the columns by the third frequency. Take G to bound the resulting
short-coefficient correlations between columns. -/
theorem Type2FiniteCorrelationDispersion {ι κ : Type*} (u : Finset ι) (v : Finset κ)
    (a : ι → ℂ) (z : κ → ι → ℂ) (G : κ → κ → ℝ)
    (hG : ∀ j ∈ v, ∀ k ∈ v, ‖∑ i ∈ u, z j i * conj (z k i)‖ ≤ G j k) :
    ‖∑ i ∈ u, a i * (∑ j ∈ v, z j i)‖ ^ 2 ≤
      (∑ i ∈ u, ‖a i‖ ^ 2) * (∑ j ∈ v, ∑ k ∈ v, G j k) := by
  have hnorm : ‖∑ i ∈ u, a i * (∑ j ∈ v, z j i)‖ ≤
      ∑ i ∈ u, ‖a i‖ * ‖∑ j ∈ v, z j i‖ := by
    simpa only [norm_mul] using
      (norm_sum_le u fun i => a i * (∑ j ∈ v, z j i))
  calc
    _ ≤ (∑ i ∈ u, ‖a i‖ * ‖∑ j ∈ v, z j i‖) ^ 2 := by
      gcongr
    _ ≤ (∑ i ∈ u, ‖a i‖ ^ 2) * (∑ i ∈ u, ‖∑ j ∈ v, z j i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq u _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Type2FiniteCorrelationDispersion_aux.energy_le_of_correlation u v z G hG)
      (by positivity)

end Conjectures.Goldbach
