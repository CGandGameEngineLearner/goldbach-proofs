import Mathlib

namespace Conjectures.Goldbach.LocalizedPrimeWeightExtraction_aux

def primeSupport (w : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ¬ Nat.Prime k → w k = 0

noncomputable def localizedConvolution (n : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  Finset.sum I (fun p => w p * w (n - p))

def localizedPrimePair (n : ℕ) (I : Finset ℕ) (p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p ∈ I ∧ p + q = n

theorem exists_localizedPrimePair_of_pos (n : ℕ) (I : Finset ℕ) (w : ℕ → ℝ)
    (hsupport : primeSupport w) (hpos : 0 < localizedConvolution n I w) :
    ∃ p q : ℕ, localizedPrimePair n I p q := by
  by_contra hnone
  have hz : localizedConvolution n I w = 0 := by
    unfold localizedConvolution
    apply Finset.sum_eq_zero
    intro p hp
    by_cases hprime : Nat.Prime p
    · have hcomposite : ¬ Nat.Prime (n - p) := by
        intro hq
        have hle : p ≤ n := by
          have := hq.pos
          omega
        exact hnone ⟨p, n - p, hprime, hq, hp, by omega⟩
      rw [hsupport _ hcomposite, mul_zero]
    · rw [hsupport _ hprime, zero_mul]
  exact (ne_of_gt hpos) hz

end Conjectures.Goldbach.LocalizedPrimeWeightExtraction_aux

theorem Conjectures.Goldbach.LocalizedPrimeWeightExtraction :
    let primeSupport := fun (w : ℕ → ℝ) => ∀ k : ℕ, ¬ Nat.Prime k → w k = 0
    let localizedConvolution := fun (n : ℕ) (I : Finset ℕ) (w : ℕ → ℝ) =>
      Finset.sum I (fun p => w p * w (n - p))
    let localizedPrimePair := fun (n : ℕ) (I : Finset ℕ) (p q : ℕ) =>
      Nat.Prime p ∧ Nat.Prime q ∧ p ∈ I ∧ p + q = n
    ∀ (n : ℕ) (I : Finset ℕ) (w : ℕ → ℝ),
      primeSupport w → 0 < localizedConvolution n I w →
        ∃ p q : ℕ, localizedPrimePair n I p q := by
  dsimp only
  intro n I w hsupport hpos
  change Conjectures.Goldbach.LocalizedPrimeWeightExtraction_aux.primeSupport w at hsupport
  change 0 < Conjectures.Goldbach.LocalizedPrimeWeightExtraction_aux.localizedConvolution n I w at hpos
  change ∃ p q : ℕ,
    Conjectures.Goldbach.LocalizedPrimeWeightExtraction_aux.localizedPrimePair n I p q
  exact Conjectures.Goldbach.LocalizedPrimeWeightExtraction_aux.exists_localizedPrimePair_of_pos
    n I w hsupport hpos
