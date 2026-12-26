import Mathlib
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation
import Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound
import Conjectures.TwinPrimes.Bgp212PolymathTypeIii.Finish

theorem Conjectures.TwinPrimes.Bgp212PolymathTypeIii : (by
  classical
  exact
    let AsympEq (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y
    let IsCoefficientSequence (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
      ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l
    let LocatedAtScale (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N
    let dconv (α β : ℕ → ℂ) : ℕ → ℂ :=
      fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)
    let sumError (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
      (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
        (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n
    let CoprimeBelow (a : ℕ) (x : ℝ) : Prop :=
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → Nat.Coprime a p
    let HasEquidistribution (x : ℝ) (D : Finset ℕ) (f : ℕ → ℂ) (a : ℕ) (A C : ℝ) : Prop :=
      ∑ d ∈ D with Squarefree d, ‖sumError f d a‖ ≤ C * x / (Real.log x) ^ A
    let moduliRange (x ω : ℝ) : Finset ℕ :=
      Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * ω)⌋₊
    let IsSmoothAtScale (c C : ℝ) (b : ℕ → ℝ) (m : ℕ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
        (∀ t : ℝ, ψ t ≠ 0 → t ∈ Set.Icc c C) ∧
        (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ b j * (Real.log N) ^ m j) ∧
        ∀ n : ℕ, α n = ψ ((n : ℝ) / N)
    let moduliIII (x ω δ : ℝ) : Finset ℕ :=
      {d ∈ moduliRange x ω | ∃ r : ℕ, r ∣ d ∧
          x ^ (1 / 3 + 4 * δ / 3 - 4 * ω / 3 - δ) < r ∧ r < x ^ (1 / 3 + 4 * δ / 3 - 4 * ω / 3)}
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi),
      ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 12), ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ δ ∈ Set.Ioo 0 (1 / 4 + ω),
      ∀ θ > (0 : ℝ),
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ x ≥ (3 : ℝ), ∀ α ψ₁ ψ₂ ψ₃ : ℕ → ℂ,
      ∀ M ≥ (1 : ℝ), ∀ N₁ ≥ (1 : ℝ), ∀ N₂ ≥ (1 : ℝ), ∀ N₃ ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α →
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₁ → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₂ → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₃ →
      LocatedAtScale scaleLo scaleHi α M →
      IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₁ N₁ → IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₂ N₂ → IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₃ N₃ →
      AsympEq asympLo asympHi (M * N₁ * N₂ * N₃) x →
      asympLo * x ^ (1 - κ) ≤ N₁ * N₂ →
      asympLo * x ^ (1 - κ) ≤ N₁ * N₃ →
      asympLo * x ^ (1 - κ) ≤ N₂ * N₃ →
      asympLo * x ^ (1 - 2 * κ) ≤ N₁ → N₁ ≤ asympHi * x ^ κ →
      asympLo * x ^ (1 - 2 * κ) ≤ N₂ → N₂ ≤ asympHi * x ^ κ →
      asympLo * x ^ (1 - 2 * κ) ≤ N₃ → N₃ ≤ asympHi * x ^ κ →
      28 * ω + 9 * κ + 8 * δ + θ ≤ 4 →
      CoprimeBelow a x →
      HasEquidistribution x (moduliIII x ω δ) (dconv (dconv (dconv α ψ₁) ψ₂) ψ₃) a A C) := by
  exact BgpSingle.finish Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound
    Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation
