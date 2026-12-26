import Mathlib

theorem Conjectures.GeneralizedRamanujan.LocalCancellation : (by
  classical
  exact ∀ (G : Type) [CommGroup G] (U : Subgroup G) (s : Finset ℕ) (i : ℕ) (a b : ℕ → G), i ∈ s → (∏ j ∈ s, a j) / (∏ j ∈ s, b j) ∈ U → (∀ j ∈ s, j ≠ i → a j / b j ∈ U) → a i / b i ∈ U) := by
  intro G _ U s i a b hi hs h
  have k : (∏ j ∈ s.erase i, a j / b j) ∈ U := U.prod_mem
    (fun j hj => h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  rw [← Finset.prod_div_distrib] at hs
  rw [← Finset.mul_prod_erase _ (fun j => a j / b j) hi] at hs
  simpa using U.div_mem hs k
