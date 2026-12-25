module

public import Conjectures.EmberEdisonNumberTheory.BoundedPrimeGaps212.Gap212.Definitions

@[expose] public noncomputable section

def inlineTypeIIPolymath : Prop := by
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
    let HasSiegelWalfisz (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
          ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
            (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
          S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
    let moduliIIa (x ω N δ ε : ℝ) : Finset ℕ :=
      {d ∈ moduliRange x ω | ∃ r : ℕ, r ∣ d ∧ N * x ^ (- δ - 3 * ε) < r ∧ r < N * x ^ (-3 * ε)}
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ > (0 : ℝ),
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ ≤ γ₂ → γ₂ ≤ 1 / 2 →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ δ > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N →
      AsympEq asympLo asympHi (M * N) x → HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N →
      x ^ γ₁ ≤ N → N ≤ x ^ γ₂ →
      24 * ω + 7 * δ - 5 * (Real.log N / Real.log x) + θ ≤ -2 →
      8 * ω + 3 * δ - (Real.log N / Real.log x) + θ ≤ 0 →
      CoprimeBelow a x →
      HasEquidistribution x (moduliIIa x ω N δ ε) (dconv α β) a A C
theorem sameTypeIIPolymath : Gap212.TypeIIPolymath ↔ inlineTypeIIPolymath := by
  dsimp only [inlineTypeIIPolymath]
  unfold Gap212.TypeIIPolymath
  constructor
  · intro h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt
    exact h ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩
  · intro h K
    obtain ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩ := K
    exact h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt

def inlineTypeIbPolymath : Prop := by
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
    let HasSiegelWalfisz (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
          ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
            (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
          S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
    let moduliIIb (x ω N δ ε : ℝ) : Finset ℕ :=
      {d ∈ moduliRange x ω | ∃ r u : ℕ, r ∣ d ∧ u ∣ d / r ∧
          N * x ^ (- 3 * ε - δ) < (r : ℝ) ∧ (r : ℝ) < N * x ^ (- 3 * ε) ∧
          N⁻¹ * x ^ (1 / 2 - 2 * ω - 6 * ε - δ) < u ∧ u < N⁻¹ * x ^ (1 / 2 - 2 * ω - 6 * ε)}
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ > (0 : ℝ),
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ ≤ γ₂ → γ₂ ≤ 1 / 2 →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ δ > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N →
      AsympEq asympLo asympHi (M * N) x → HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N →
      x ^ γ₁ ≤ N → N ≤ x ^ γ₂ →
      24 * ω + 7 * δ - 3 * (Real.log N / Real.log x) + θ ≤ -1 →
      8 * ω + 3 * δ - (Real.log N / Real.log x) + θ ≤ 0 →
      CoprimeBelow a x →
      HasEquidistribution x (moduliIIb x ω N δ ε) (dconv α β) a A C
theorem sameTypeIbPolymath : Gap212.TypeIbPolymath ↔ inlineTypeIbPolymath := by
  dsimp only [inlineTypeIbPolymath]
  unfold Gap212.TypeIbPolymath
  constructor
  · intro h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt
    exact h ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩
  · intro h K
    obtain ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩ := K
    exact h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt

def inlineTypeIBakerIrving : Prop := by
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
      HasEquidistribution x (moduliI x ω N δ ε) (dconv α β) a A C
theorem sameTypeIBakerIrving : Gap212.TypeIBakerIrving ↔ inlineTypeIBakerIrving := by
  dsimp only [inlineTypeIBakerIrving]
  unfold Gap212.TypeIBakerIrving
  constructor
  · intro h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt
    exact h ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩
  · intro h K
    obtain ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩ := K
    exact h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt

def inlineTypeIStadlmann : Prop := by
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
    let HasSiegelWalfisz (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
          ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
            (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
          S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
    let moduliIIc (x ω N δ ε : ℝ) : Finset ℕ :=
      {d ∈ moduliRange x ω | ∃ r u d₁ : ℕ, r ∣ d ∧ u ∣ d / r ∧ d₁ ∣ r ∧
          N * x ^ (- 3 * ε - δ) < (r : ℝ) ∧ (r : ℝ) < N * x ^ (- 3 * ε) ∧
          N⁻¹ * x ^ (1 - 6 * ε - δ) / (d : ℝ) < (u : ℝ) ∧ (u : ℝ) < N⁻¹ * x ^ (1 - 6 * ε) / (d : ℝ) ∧
          (r : ℝ) ^ 2 * N⁻¹ * x ^ (2 - 52 * ε - δ) / (d : ℝ) ^ 4 < (d₁ : ℝ) ∧
            (d₁ : ℝ) < (r : ℝ) ^ 2 * N⁻¹ * x ^ (2 - 52 * ε) / (d : ℝ) ^ 4}
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ > (0 : ℝ),
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ ≤ γ₂ → γ₂ ≤ 1 / 2 →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ δ > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N →
      AsympEq asympLo asympHi (M * N) x → HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N →
      x ^ γ₁ ≤ N → N ≤ x ^ γ₂ →
      8 * ω + 4 * δ + 2 * (Real.log N / Real.log x) + θ ≤ 1 →
      32 * ω + 10 * δ - (Real.log N / Real.log x) + θ ≤ 0 →
      48 * ω + 16 * δ - 4 * (Real.log N / Real.log x) + θ ≤ -1 →
      CoprimeBelow a x →
      HasEquidistribution x (moduliIIc x ω N δ ε) (dconv α β) a A C
theorem sameTypeIStadlmann : Gap212.TypeIStadlmann ↔ inlineTypeIStadlmann := by
  dsimp only [inlineTypeIStadlmann]
  unfold Gap212.TypeIStadlmann
  constructor
  · intro h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt
    exact h ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩
  · intro h K
    obtain ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩ := K
    exact h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt

def inlineTypeIIIPolymath : Prop := by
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
      HasEquidistribution x (moduliIII x ω δ) (dconv (dconv (dconv α ψ₁) ψ₂) ψ₃) a A C
theorem sameTypeIIIPolymath : Gap212.TypeIIIPolymath ↔ inlineTypeIIIPolymath := by
  dsimp only [inlineTypeIIIPolymath]
  unfold Gap212.TypeIIIPolymath
  constructor
  · intro h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt
    exact h ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩
  · intro h K
    obtain ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩ := K
    exact h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt

def inlineBilinearBombieriVinogradov : Prop := by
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
    let HasSiegelWalfisz (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
          ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
            (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
          S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ξ > (0 : ℝ), ∀ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ C : ℝ,
      ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ),
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N → AsympEq asympLo asympHi (M * N) x →
      x ^ ξ ≤ M → x ^ ξ ≤ N →
      (HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow α M ∨ HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N) →
      ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) / (Real.log x) ^ B⌋₊,
        (({a ∈ Finset.range q | Nat.Coprime a q}.sup
          fun a ↦ ‖sumError (dconv α β) q a‖₊ : NNReal) : ℝ) ≤ C * x / (Real.log x) ^ A
theorem sameBilinearBombieriVinogradov : Gap212.BilinearBombieriVinogradov ↔ inlineBilinearBombieriVinogradov := by
  dsimp only [inlineBilinearBombieriVinogradov]
  unfold Gap212.BilinearBombieriVinogradov
  constructor
  · intro h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt
    exact h ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩
  · intro h K
    obtain ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩ := K
    exact h coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt

def inlineGap212Certificate : Prop := by
  classical
  exact
    let δ : ℝ := 41 / 2500
    let ε : ℝ := 1 / 125
    let n : ℕ := 1
    let A (i : Fin (n + 1)) : ℝ := (i.val : ℝ) * (53 / 200) - 1 / 125
    let gap212Cap (m : ℕ) : ℝ :=
      if m = 0 then 0
        else if m = 1 then 777 / 5000
        else if m = 2 then 794 / 5000
        else if m = 3 then 875 / 5000
        else if m = 4 then 917 / 5000
        else if m = 5 then 953 / 5000
        else if m = 6 then 983 / 5000
        else if m = 7 then 1016 / 5000
        else if m = 8 then 1042 / 5000
        else if m = 9 then 1063 / 5000
        else 1081 / 5000
    let B (_ : Fin n) (m : ℕ) : ℝ := gap212Cap m
    let large (k : ℕ) (t : Fin k → ℝ) : Finset (Fin k) :=
      {i ∈ Finset.univ | δ < t i}
    let stratum (k : ℕ) (j : Fin n) : Set (Fin k → ℝ) :=
      {t | (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ i, t i) ∈ Set.Ico (A j.castSucc + ε) (A j.succ + ε) ∧
        ∑ i ∈ large k t, t i ≤ B j (large k t).card}
    let T (k : ℕ) : Set (Fin k → ℝ) :=
      ⋃ j : Fin n, stratum k j
    let Iint (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
      ∫ t in T k, F t ^ 2
    let Jregion (m : ℕ) (j j' : Fin n) : Set ((Fin m → ℝ) × ℝ × ℝ) :=
      {q | (∑ i, q.1 i) ≤ max (A j.succ - ε) (A j'.succ - ε) ∧
        (∑ i, q.1 i) + q.2.1 ∈ Set.Icc (A j.castSucc + ε) (A j.succ + ε) ∧
        (∑ i, q.1 i) + q.2.2 ∈ Set.Icc (A j'.castSucc + ε) (A j'.succ + ε)}
    let Jint (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
      ∑ j : Fin n, ∑ j' : Fin n,
        ∫ q in Jregion m j j', F (Fin.snoc q.1 q.2.1) * F (Fin.snoc q.1 q.2.2)
    let Kregion (m : ℕ) (j j' : Fin n) : Set (Fin (m + 1) → ℝ) :=
      {t | max (A j.succ - ε) (A j'.succ - ε) < ∑ i, Fin.init t i ∧
        (∑ i, t i) ∈ Set.Icc (A j.castSucc + ε) (A j.succ + ε)}
    let Kint (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
      ∑ j : Fin n, ∑ j' : Fin n, ∫ t in Kregion m j j', F t ^ 2
    ∃ F : (Fin (44 + 1) → ℝ) → ℝ,
      (∀ (σ : Equiv.Perm (Fin (44 + 1))) (t : Fin (44 + 1) → ℝ), F (t ∘ σ) = F t) ∧
      MeasureTheory.MemLp F 2 (MeasureTheory.volume.restrict (T (44 + 1))) ∧
      (∀ t, t ∉ T (44 + 1) → F t = 0) ∧
      0 < Iint (44 + 1) F ∧
      Iint (44 + 1) F < (44 + 1 : ℝ) * (1 - 0) * Jint 44 F - (44 + 1 : ℝ) * 0 * Kint 44 F
theorem sameGap212Certificate : Gap212.Gap212Certificate ↔ inlineGap212Certificate := by
  dsimp only [inlineGap212Certificate]
  rfl

def inlineGap212HarmanReduction : Prop := by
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
    let IsSmoothAtScale (c C : ℝ) (b : ℕ → ℝ) (m : ℕ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
        (∀ t : ℝ, ψ t ≠ 0 → t ∈ Set.Icc c C) ∧
        (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ b j * (Real.log N) ^ m j) ∧
        ∀ n : ℕ, α n = ψ ((n : ℝ) / N)
    let HasSiegelWalfisz (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
          ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
            (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
          S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
    let slack : ℝ :=
      1 / 10 ^ 10
    let dyadic (x : ℝ) : Finset ℕ :=
      Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
    let primeIndicator : ℕ → ℂ :=
      fun n ↦ if n.Prime then 1 else 0
    let primeInterval (x : ℝ) (n : ℕ) : ℂ :=
      if n ∈ dyadic x then primeIndicator n else 0
    let δ : ℝ := 41 / 2500
    let ε : ℝ := 1 / 125
    let n : ℕ := 1
    let A (i : Fin (n + 1)) : ℝ := (i.val : ℝ) * (53 / 200) - 1 / 125
    let gap212Cap (m : ℕ) : ℝ :=
      if m = 0 then 0
        else if m = 1 then 777 / 5000
        else if m = 2 then 794 / 5000
        else if m = 3 then 875 / 5000
        else if m = 4 then 917 / 5000
        else if m = 5 then 953 / 5000
        else if m = 6 then 983 / 5000
        else if m = 7 then 1016 / 5000
        else if m = 8 then 1042 / 5000
        else if m = 9 then 1063 / 5000
        else 1081 / 5000
    let B (_ : Fin n) (m : ℕ) : ℝ := gap212Cap m
    let Qgen (x : ℝ) (j j' : Fin n) (m m' : ℕ) (ε₀ : ℝ) : Set ℕ :=
      {q | ∃ (e e' : ℕ) (f : Fin m → ℕ) (f' : Fin m' → ℕ),
        q = e * e' * (∏ i, f i) * (∏ i, f' i) ∧ 1 ≤ q ∧ (q : ℝ) ≤ x ∧
        ((∏ i, f i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * B j m) ∧
        ((∏ i, f' i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * B j' m') ∧
        ((e * ∏ i, f i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * (A j.succ - ε)) ∧
        ((e' * ∏ i, f' i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * (A j'.succ + ε)) ∧
        (∀ r : ℕ, r.Prime → r ∣ e * e' → (r : ℝ) < x ^ δ) ∧
        (∀ i, x ^ δ ≤ (f i : ℝ)) ∧ (∀ i, x ^ δ ≤ (f' i : ℝ))}
    let Qstar (x ε₀ : ℝ) : Set ℕ :=
      ⋃ j : Fin n, ⋃ j' : Fin n,
        ⋃ m ∈ Finset.Iic ⌊1 / δ⌋₊, ⋃ m' ∈ Finset.Iic ⌊1 / δ⌋₊, Qgen x j j' m m' ε₀
    let HasEquidistributionOverQstar (x ε₀ : ℝ) (f : ℕ → ℂ)
        (a : ℕ) (A C : ℝ) : Prop :=
      HasEquidistribution x {q ∈ Finset.Icc 1 ⌊x⌋₊ | q ∈ Qstar x ε₀} f a A C
    (∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi),
      ∀ ε₀ > (0 : ℝ), ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ x ≥ (3 : ℝ), ∀ f : ℕ → ℂ, ∀ a : ℕ,
      let TypeI (x ξ₁ : ℝ) (f : ℕ → ℂ) : Prop :=
        ∃ α β : ℕ → ℂ, ∃ M ≥ (1 : ℝ), ∃ N ≥ (1 : ℝ),
          f = dconv α β ∧
          IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α ∧ IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β ∧
          LocatedAtScale scaleLo scaleHi α M ∧ LocatedAtScale scaleLo scaleHi β N ∧
          AsympEq asympLo asympHi (M * N) x ∧ IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow β N ∧
          x ^ (ξ₁ - slack) ≤ N
      let TypeII (x ξ₂ : ℝ) (f : ℕ → ℂ) : Prop :=
        ∃ α β : ℕ → ℂ, ∃ M ≥ (1 : ℝ), ∃ N ≥ (1 : ℝ),
          f = dconv α β ∧
          IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α ∧ IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β ∧
          LocatedAtScale scaleLo scaleHi α M ∧ LocatedAtScale scaleLo scaleHi β N ∧
          AsympEq asympLo asympHi (M * N) x ∧ HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow α M ∧ HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N ∧
          x ^ (ξ₂ - slack) ≤ N ∧ N ≤ x ^ (1 - ξ₂ + slack)
      let TypeIII (x ξ₃ : ℝ) (f : ℕ → ℂ) : Prop :=
        ∃ α ψ₁ ψ₂ ψ₃ : ℕ → ℂ,
          ∃ M ≥ (1 : ℝ), ∃ N₁ ≥ (1 : ℝ), ∃ N₂ ≥ (1 : ℝ), ∃ N₃ ≥ (1 : ℝ),
          f = dconv (dconv (dconv α ψ₁) ψ₂) ψ₃ ∧
          IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α ∧ IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₁ ∧
          IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₂ ∧ IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₃ ∧
          LocatedAtScale scaleLo scaleHi α M ∧
          IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₁ N₁ ∧ IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₂ N₂ ∧ IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₃ N₃ ∧
          AsympEq asympLo asympHi (M * N₁ * N₂ * N₃) x ∧
          x ^ (1 - 2 * ξ₃ - slack) ≤ N₁ ∧ N₁ ≤ x ^ (ξ₃ + slack) ∧
          x ^ (1 - 2 * ξ₃ - slack) ≤ N₂ ∧ N₂ ≤ x ^ (ξ₃ + slack) ∧
          x ^ (1 - 2 * ξ₃ - slack) ≤ N₃ ∧ N₃ ≤ x ^ (ξ₃ + slack) ∧
          x ^ (1 - ξ₃ - slack) ≤ N₁ * N₂ ∧
          x ^ (1 - ξ₃ - slack) ≤ N₁ * N₃ ∧
          x ^ (1 - ξ₃ - slack) ≤ N₂ * N₃
      (TypeI x (19 / 50) f ∨ TypeII x (2 / 5) f ∨ TypeIII x (2 / 5) f) → CoprimeBelow a x →
        HasEquidistributionOverQstar x ε₀ f a A C) →
      ∀ ε₀ > (0 : ℝ), ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ x ≥ (3 : ℝ), ∀ a : ℕ, CoprimeBelow a x →
      HasEquidistributionOverQstar x ε₀ (primeInterval x) a A C
theorem sameGap212HarmanReduction : Gap212.Gap212HarmanReduction ↔ inlineGap212HarmanReduction := by
  dsimp only [inlineGap212HarmanReduction]
  unfold Gap212.Gap212HarmanReduction Gap212.HarmanReduction
  constructor
  · intro h hAnte
    exact h (by
      intro K
      obtain ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩ := K
      exact hAnte coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt)
  · intro h hAnte
    exact h (by
      intro coeffConst coeffFstPow coeffSndPow scaleLo scaleHi asympLo asympHi smoothConst smoothPow siegelWalfiszConst siegelWalfiszPow hslo hslt halo halt
      exact hAnte ⟨coeffConst, coeffFstPow, coeffSndPow, scaleLo, scaleHi, asympLo, asympHi, smoothConst, smoothPow, siegelWalfiszConst, siegelWalfiszPow, hslo, hslt, halo, halt⟩)

