import Mathlib
import Conjectures.CenterManuscripts.PrimeResidueSupply
import Conjectures.CenterManuscripts.PrimeSharedDenominator.Core

theorem Conjectures.CenterManuscripts.PrimeSharedDenominator : (by
  classical
  exact let l := fun i : ℕ => Nat.nth Nat.Prime (i+1); ∀ W : ℕ → Prop, REPred W → Set.Infinite {i | ¬ W i} → ∃ (b : ℕ → ℕ) (S : Set ℕ), Computable b ∧ StrictMono b ∧ ComputablePred (fun q => q ∈ S) ∧ S.Infinite ∧ (∀ i, Nat.Prime (b i) ∧ b i % l i = 1 ∧ b i ∉ S ∧ ¬ ∃ x : ZMod (b i), x^(l i) = 2) ∧ (∀ q ∈ S, Nat.Prime q ∧ Odd q ∧ ∀ i, ¬ W i → ∃ x : ZMod (b i), x^(l i) = q) ∧ ∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K), Module.Finite ℤ O → (∀ x : K, ∃ d : ℕ, 0 < d ∧ (d:K)*x ∈ O) → let ok := fun m : ℕ => Odd m ∧ ∀ i, b i ∣ m → W i ∨ l i ∣ Module.finrank ℚ K; let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S); (∀ m : ℕ, 0 < m → ((∃ x ∈ L, ∃ y ∈ L, (2+m*x)*y=1) ↔ ok m)) ∧ ∀ F : Finset ℕ, F.Nonempty → (∀ m ∈ F, 0 < m ∧ ok m) → Set.Infinite {q : ℕ | q ∈ S ∧ ∀ m ∈ F, ∃ x ∈ O, ∃ y : K, y ∉ O ∧ (q:K)*y ∈ O ∧ (2+m*x)*y=1}) := by
  intro l W hW hW_inf
  obtain ⟨b, S, hb_comp, hb_mono, hS_comp, hS_inf, hb_props, hS_props, hSupply⟩ :=
    Conjectures.CenterManuscripts.PrimeResidueSupply W hW hW_inf
  refine ⟨b, S, hb_comp, hb_mono, hS_comp, hS_inf, hb_props, hS_props, ?_⟩
  intro K _ _ O hfin hspan
  exact PSD.primeSharedDenominator_of_supply W b S hb_props hS_props hSupply K O hfin hspan
