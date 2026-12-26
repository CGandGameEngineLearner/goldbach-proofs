import Mathlib

theorem Conjectures.MolsTen.CrdtVectorClockMergeBound : ∀ (n : ℕ) (a b c : Fin n → ℕ), (∀ i, a i ≤ c i) → (∀ i, b i ≤ c i) → ∑ i, max (a i) (b i) ≤ ∑ i, c i ∧ ∑ i, max (a i) (b i) = ∑ i, max (b i) (a i) ∧ ∀ i, max (a i) (max (a i) (b i)) = max (a i) (b i) := by
  intro n a b c ha hb
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_le_sum fun i _ => max_le (ha i) (hb i)
  · exact Finset.sum_congr rfl fun i _ => max_comm _ _
  · intro i
    omega
