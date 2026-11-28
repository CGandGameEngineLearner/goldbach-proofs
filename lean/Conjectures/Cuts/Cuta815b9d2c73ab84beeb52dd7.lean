import Mathlib

-- child 1 zh: 对 X^(1/2)<q≤X^(3/5) 内所有素因子均≤X^(3/10) 的模数，控制最坏既约类误差的总和。
-- child 1 en: Bound the summed worst reduced-class error for X^(1/2)<q≤X^(3/5) when every prime factor of q is at most X^(3/10).
-- child 2 zh: 在同一区间内，控制含有唯一一个超过 X^(3/10) 的素因子的模数的最坏既约类误差总和。
-- child 2 en: Bound the summed worst reduced-class error in the same interval for moduli with a prime factor above X^(3/10), which is necessarily unique.

theorem Conjectures.Cuts.Cuta815b9d2c73ab84beeb52dd7 :
    let moduli := fun X : ℕ =>
      Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊
    let large := fun X q : ℕ =>
      decide (0 < (q.primeFactors.filter (fun p => X ^ 3 < p ^ 10)).card)
    let err := fun X q a : ℕ =>
      |(∑ k ∈ Finset.Icc 1 X with k % q = a % q,
        (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) - (X : ℝ) / (q.totient : ℝ)|
    (∀ A : ℝ, 0 < A → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ X : ℕ, N ≤ X → ∃ B : ℕ → ℝ,
        (∀ q ∈ (moduli X).filter (fun q => ¬large X q = true),
          ∀ a : ℕ, a.Coprime q → err X q a ≤ B q) ∧
        (∑ q ∈ (moduli X).filter (fun q => ¬large X q = true), B q)
          ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A) →
    (∀ A : ℝ, 0 < A → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ X : ℕ, N ≤ X → ∃ B : ℕ → ℝ,
        (∀ q ∈ (moduli X).filter (fun q => large X q = true),
          ∀ a : ℕ, a.Coprime q → err X q a ≤ B q) ∧
        (∑ q ∈ (moduli X).filter (fun q => large X q = true), B q)
          ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A) →
    ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ X : ℕ, N ≤ X → ∃ B : ℕ → ℝ,
        (∀ q ∈ moduli X, ∀ a : ℕ, a.Coprime q → err X q a ≤ B q) ∧
        (∑ q ∈ moduli X, B q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  classical
  intro moduli large err hSmooth hLarge A hA
  obtain ⟨Cₛ, Nₛ, hCₛ, hs⟩ := hSmooth A hA
  obtain ⟨Cₗ, Nₗ, hCₗ, hl⟩ := hLarge A hA
  refine ⟨Cₛ + Cₗ, max Nₛ Nₗ, add_pos hCₛ hCₗ, ?_⟩
  intro X hX
  obtain ⟨Bₛ, hsPoint, hsSum⟩ := hs X ((le_max_left Nₛ Nₗ).trans hX)
  obtain ⟨Bₗ, hlPoint, hlSum⟩ := hl X ((le_max_right Nₛ Nₗ).trans hX)
  refine ⟨fun q => if large X q = true then Bₗ q else Bₛ q, ?_, ?_⟩
  · intro q hq a ha
    by_cases h : large X q = true
    · simpa only [if_pos h] using hlPoint q (Finset.mem_filter.mpr ⟨hq, h⟩) a ha
    · simpa only [if_neg h] using hsPoint q (Finset.mem_filter.mpr ⟨hq, h⟩) a ha
  · rw [Finset.sum_ite]
    calc
      _ ≤ Cₗ * (X : ℝ) / Real.log (X : ℝ) ^ A +
          Cₛ * (X : ℝ) / Real.log (X : ℝ) ^ A :=
        add_le_add hlSum hsSum
      _ = _ := by ring
