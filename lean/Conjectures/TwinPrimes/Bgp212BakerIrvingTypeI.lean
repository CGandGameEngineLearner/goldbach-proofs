import Mathlib
import Conjectures.TwinPrimes.Bgp212BakerIrvingTypeI.Short
import Conjectures.TwinPrimes.Bgp212BakerIrvingTypeI.Middle
import Conjectures.TwinPrimes.Bgp212BakerIrvingTypeI.Long

-- Combine the three scale ranges with a common threshold and constant.
theorem Conjectures.TwinPrimes.Bgp212BakerIrvingTypeI : (by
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
    let moduliI (x ω N δ ε : ℝ) : Finset ℕ :=
      if N ≤ (Real.sqrt x) then
          {d ∈ moduliRange x ω | ∃ r : ℕ, r ∣ d ∧ N * x ^ (- δ - 3 * ε) < r ∧ r < N * x ^ (- 3 * ε)}
        else if N ≤ x ^ (1 / 2 + 2 * ω + ε) then
          {d ∈ moduliRange x ω |
            ∃ r : ℕ, r ∣ d ∧ N⁻¹ * x ^ (1 - δ - 3 * ε) < r ∧ r < N⁻¹ * x ^ (1 - 3 * ε)}
        else
          moduliRange x ω
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ > (0 : ℝ),
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ ≤ γ₂ →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ δ > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N →
      AsympEq asympLo asympHi (M * N) x → IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow β N →
      x ^ γ₁ ≤ N → N ≤ x ^ γ₂ →
      (N ≤ (Real.sqrt x) → 3 * (Real.log N / Real.log x) - 12 * ω - 3 * δ ≥ 1 + θ) →
      ((Real.sqrt x) < N → N ≤ x ^ (1 / 2 + 2 * ω + ε) → 68 * ω + 14 * δ ≤ 1 - θ) →
      CoprimeBelow a x →
      HasEquidistribution x (moduliI x ω N δ ε) (dconv α β) a A C) := by
  classical
  intro AsympEq IsCoefficientSequence LocatedAtScale dconv sumError CoprimeBelow
    HasEquidistribution moduliRange IsSmoothAtScale moduliI
  intro W k l c C lo hi B m S E hc hcC hlo hhi ω hω θ hθ γ₁ γ₂ hγ₁ hγ₁₂
  obtain ⟨eS,heS,hS⟩ := BI212.Short W k l c C lo hi B m S E hc hcC hlo hhi
    ω hω θ hθ γ₁ γ₂ hγ₁ hγ₁₂
  obtain ⟨eM,heM,hM⟩ := BI212.Middle W k l c C lo hi B m S E hc hcC hlo hhi
    ω hω θ hθ γ₁ γ₂ hγ₁ hγ₁₂
  obtain ⟨eL,heL,hL⟩ := BI212.Long W k l c C lo hi B m S E hc hcC hlo hhi
    ω hω θ hθ γ₁ γ₂ hγ₁ hγ₁₂
  refine ⟨min eS (min eM eL), lt_min heS (lt_min heM heL), ?_⟩
  intro ε he A hA
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp he.2
  obtain ⟨e₃,e₄⟩ := lt_min_iff.mp e₂
  obtain ⟨CS,bS⟩ := hS ε ⟨he.1,e₁⟩ A hA
  obtain ⟨CM,bM⟩ := hM ε ⟨he.1,e₃⟩ A hA
  obtain ⟨CL,bL⟩ := hL ε ⟨he.1,e₄⟩ A hA
  let K := max CS (max CM CL)
  refine ⟨K, ?_⟩
  intro δ hδ x hx f g M hm N hn a hf hg lf lg hmn sm gl gu hs hmid ha
  have hx0 : 0 ≤ x := by linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ x)
  have enlarge (D : ℝ) (hD : D ≤ K) : D*x/(Real.log x)^A ≤ K*x/(Real.log x)^A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD hx0) (Real.rpow_nonneg hlog A)
  by_cases h : N ≤ Real.sqrt x
  · exact le_trans (bS δ hδ x hx f g M hm N hn a hf hg lf lg hmn sm gl gu hs hmid h ha)
      (enlarge CS (le_max_left _ _))
  by_cases h' : N ≤ x^(1/2 + 2*ω + ε)
  · exact le_trans (bM δ hδ x hx f g M hm N hn a hf hg lf lg hmn sm gl gu hs hmid
      (lt_of_not_ge h) h' ha) (enlarge CM ((le_max_left _ _).trans (le_max_right _ _)))
  exact le_trans (bL δ hδ x hx f g M hm N hn a hf hg lf lg hmn sm gl gu hs hmid
    (lt_of_not_ge h') ha) (enlarge CL ((le_max_right _ _).trans (le_max_right _ _)))
