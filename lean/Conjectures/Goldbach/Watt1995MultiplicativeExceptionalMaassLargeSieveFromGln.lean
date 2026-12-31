import Functoriality.SmallRank.Assembly.MainTheorems.SelbergRamanujan
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.WattPascadi

theorem Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieveFromGln :
letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 < B j) →
  ∃ C_bound : ℝ, 0 < C_bound ∧
    ∀ (R S N₁ N₂ C D : ℝ),
      1 ≤ R → 1 ≤ S → 1 ≤ N₁ → 1 ≤ N₂ → 1 ≤ C → 1 ≤ D →
      ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
      ∀ (w : ℕ → ℕ → ℂ) (ψ₁ ψ₂ : ℝ → ℂ) (Φ : ℕ → ℕ → ℝ → ℝ → ℝ → ℂ),
        (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ₁ t = 0) →
        (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ₂ t = 0) →
        (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ₁) ∧
          ∀ t : ℝ, ‖iteratedDeriv j ψ₁ t‖ ≤ B j) →
        (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ₂) ∧
          ∀ t : ℝ, ‖iteratedDeriv j ψ₂ t‖ ≤ B j) →
        (∀ r s : ℕ, ∀ x y z : ℝ,
          (x < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < x ∨
           y < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < y ∨
           z < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < z) → Φ r s x y z = 0) →
        (let Φ₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₃ x y z => iteratedDeriv j₃ (fun z' => Φ r s x y z') z;
         let Φ₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₂ j₃ x y z => iteratedDeriv j₂ (fun y' => Φ₃ r s j₃ x y' z) y;
         let Φ₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₁ j₂ j₃ x y z => iteratedDeriv j₁ (fun x' => Φ₂ r s j₂ j₃ x' y z) x;
         (∀ r s j₃ x y, Differentiable ℝ (fun z => Φ₃ r s j₃ x y z)) ∧
         (∀ r s j₂ j₃ x z, Differentiable ℝ (fun y => Φ₂ r s j₂ j₃ x y z)) ∧
         (∀ r s j₁ j₂ j₃ y z, Differentiable ℝ (fun x => Φ₁ r s j₁ j₂ j₃ x y z)) ∧
         (∀ r s j₁ j₂ j₃,
           Continuous (fun p : ℝ × ℝ × ℝ => Φ₁ r s j₁ j₂ j₃ p.1 p.2.1 p.2.2) ∧
           ∀ x y z : ℝ, ‖Φ₁ r s j₁ j₂ j₃ x y z‖ ≤ B (j₁ + j₂ + j₃))) →
        (let γ : ℕ → ℂ := fun n =>
           ∑ u ∈ n.divisors, ψ₁ ((u : ℝ) / N₁) * ψ₂ (((n / u : ℕ) : ℝ) / N₂);
         ‖∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
           ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
             w r s *
               ∑ n ∈ Finset.Icc 1 ⌊3 * N₁ * N₂⌋₊,
                 γ n *
                   ∑ c ∈ Finset.Icc 1 ⌊3 * C⌋₊,
                     ∑ d ∈ (Finset.Icc 1 ⌊3 * D⌋₊).filter
                       (fun d : ℕ => Nat.Coprime (r * d) (s * c)),
                       (let m_sc : ℕ := s * c;
                        let rd_val : ℕ := r * d;
                        Φ r s ((n : ℝ) / (N₁ * N₂)) ((d : ℝ) / D) ((c : ℝ) / C) *
                          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                            (((sgn * (n : ℤ) * ((ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ) : ℤ) : ℤ) : ℂ) /
                              (m_sc : ℂ))))‖ ≤
         C_bound * ((R * S * N₁ * N₂ * C * D) ^ ε) *
           Real.sqrt (∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
             ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
               ‖w r s‖ ^ 2) *
           Real.sqrt (N₁ * N₂) *
           Real.sqrt (D ^ 2 * (N₁ * N₂) * R +
             ((1 + (C ^ 2) / (R ^ 2 * S *
               max (1 : ℝ) (((R * S) ^ 2) / ((N₁ * N₂) ^ ((3 : ℝ) / 2))))) ^ ((7 : ℝ) / 32)) *
               C * S * (C + D * R) * (R * S + N₁ * N₂))) :=
  WattLocal.watt1995_of_selberg Maass.selberg
