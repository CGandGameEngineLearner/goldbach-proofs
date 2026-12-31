-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib

open Filter
open scoped Classical

noncomputable section
namespace GeneralLinearForms.EisensteinSums

def VandermondeMomentUniqueness : Prop := (∀ (ι : Type) (s : Finset ι) (x a : ι → ℂ), Set.InjOn x s → (∀ k : ℕ, ∑ i ∈ s, x i ^ k * a i = 0) → ∀ i ∈ s, a i = 0) ∧
  ∀ a b : Multiset ℂ, 0 ∉ a + b → (∀ j : ℕ, 0 < j → (a.map (· ^ j)).sum = (b.map (· ^ j)).sum) → a = b

def sm {X P : Type} (φ : X → P → ℂ) (m : Multiset X) : P → ℂ := (m.map φ).sum
end GeneralLinearForms.EisensteinSums
