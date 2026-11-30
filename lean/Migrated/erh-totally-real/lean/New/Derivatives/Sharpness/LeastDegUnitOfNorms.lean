import New.Derivatives.Sharpness.GeometricSuppliers

/-!
# Integral series and least-degree unit monomials from norm bounds

A power series over `ℂ_[p]` all of whose coefficients have norm `≤ 1` is the image of a power
series over the valuation ring `New.valRingCp p`. If moreover one coefficient `α` has norm `1` and
every other coefficient of degree `≤ α.degree` has norm `< 1`, the integral series satisfies
`ERH.GeometricSuppliers.IsLeastDegUnitModMax` at `α`.

These lemmas produce the hypotheses `hN` and `hunit` of
`ERH.GeometricSuppliers.firstExit_of_cubicalFrame` from norm statements on coefficients.

## Main results

* `ERH.GeometricSuppliers.exists_integral_series_of_norm_le`: the integral series.
* `ERH.GeometricSuppliers.exists_isLeastDegUnitModMax_of_norms`: one series, one monomial.
* `ERH.GeometricSuppliers.exists_family_isLeastDegUnitModMax`: a family of series, with the
  monomial `Z_τ ^ p` for the series of index `π τ`.
* `ERH.GeometricSuppliers.exists_family_isLeastDegUnitModMax_pow_one`: the same with the exponent
  written `p ^ 1`.
-/

namespace ERH.GeometricSuppliers

/-- A power series over `ℂ_[p]` whose coefficients all have norm `≤ 1` is the image of a power
series over the valuation ring, with the same coefficients. -/
theorem exists_integral_series_of_norm_le {Φ : Type} [Fintype Φ] {p : ℕ} [Fact p.Prime]
    (S : MvPowerSeries Φ ℂ_[p]) (h1 : ∀ a, ‖MvPowerSeries.coeff a S‖ ≤ 1) :
    ∃ N : MvPowerSeries Φ (New.valRingCp p),
      N.map (algebraMap (New.valRingCp p) ℂ_[p]) = S ∧
      ∀ a, ((MvPowerSeries.coeff a N : New.valRingCp p) : ℂ_[p]) = MvPowerSeries.coeff a S := by
  refine ⟨fun a ↦ ⟨MvPowerSeries.coeff a S, New.mem_valRingCp.2 (h1 a)⟩, ?_, fun a ↦ rfl⟩
  ext a
  exact (MvPowerSeries.coeff_map _ _ _).trans rfl

/-- A power series over `ℂ_[p]` with integral coefficients, a coefficient `α` of norm `1`, and all
other coefficients of degree `≤ α.degree` of norm `< 1`, is the image of an integral series with
least-degree unit monomial `α`. -/
theorem exists_isLeastDegUnitModMax_of_norms {Φ : Type} [Fintype Φ] {p : ℕ} [Fact p.Prime]
    (S : MvPowerSeries Φ ℂ_[p]) (α : Φ →₀ ℕ) (h1 : ∀ a, ‖MvPowerSeries.coeff a S‖ ≤ 1)
    (h2 : ‖MvPowerSeries.coeff α S‖ = 1)
    (h3 : ∀ β : Φ →₀ ℕ, β.degree ≤ α.degree → β ≠ α → ‖MvPowerSeries.coeff β S‖ < 1) :
    ∃ N : MvPowerSeries Φ (New.valRingCp p),
      N.map (algebraMap (New.valRingCp p) ℂ_[p]) = S ∧ IsLeastDegUnitModMax N α := by
  obtain ⟨N, hN, hc⟩ := exists_integral_series_of_norm_le S h1
  refine ⟨N, hN, ?_, fun β hβ hne ↦ ?_⟩
  · rw [hc]
    exact h2
  · rw [hc]
    exact h3 β hβ hne

/-- The family version, in the shape of the hypotheses `hN` and `hunit` of
`firstExit_of_cubicalFrame`: a family of series over `ℂ_[p]` with integral coefficients such that,
for every `τ ∈ B`, the series of index `π τ` has the coefficient of `Z_τ ^ p` of norm `1` and all
other coefficients of degree `≤ p` of norm `< 1`, is the image of a family of integral series
with least-degree unit monomial `Z_τ ^ p` at the index `π τ`. -/
theorem exists_family_isLeastDegUnitModMax {Φ : Type} [Fintype Φ] {p : ℕ} [Fact p.Prime]
    (S : Φ → MvPowerSeries Φ ℂ_[p]) (h1 : ∀ j a, ‖MvPowerSeries.coeff a (S j)‖ ≤ 1)
    (B : Finset Φ) (π : Φ → Φ)
    (h2 : ∀ τ ∈ B, ‖MvPowerSeries.coeff (Finsupp.single τ p) (S (π τ))‖ = 1)
    (h3 : ∀ τ ∈ B, ∀ β : Φ →₀ ℕ, β.degree ≤ (Finsupp.single τ p).degree →
      β ≠ Finsupp.single τ p → ‖MvPowerSeries.coeff β (S (π τ))‖ < 1) :
    ∃ N : Φ → MvPowerSeries Φ (New.valRingCp p),
      (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) = S j) ∧
      ∀ τ ∈ B, IsLeastDegUnitModMax (N (π τ)) (Finsupp.single τ p) := by
  choose N hN hc using fun j ↦ exists_integral_series_of_norm_le (S j) (h1 j)
  refine ⟨N, hN, fun τ hτ ↦ ⟨?_, fun β hβ hne ↦ ?_⟩⟩
  · rw [hc]
    exact h2 τ hτ
  · rw [hc]
    exact h3 τ hτ β hβ hne

/-- `exists_family_isLeastDegUnitModMax` with the exponent of the monomial written `p ^ 1` in the
hypotheses, as the producer states it. -/
theorem exists_family_isLeastDegUnitModMax_pow_one {Φ : Type} [Fintype Φ] {p : ℕ} [Fact p.Prime]
    (S : Φ → MvPowerSeries Φ ℂ_[p]) (h1 : ∀ j a, ‖MvPowerSeries.coeff a (S j)‖ ≤ 1)
    (B : Finset Φ) (π : Φ → Φ)
    (h2 : ∀ τ ∈ B, ‖MvPowerSeries.coeff (Finsupp.single τ (p ^ 1)) (S (π τ))‖ = 1)
    (h3 : ∀ τ ∈ B, ∀ β : Φ →₀ ℕ, β.degree ≤ (Finsupp.single τ (p ^ 1)).degree →
      β ≠ Finsupp.single τ (p ^ 1) → ‖MvPowerSeries.coeff β (S (π τ))‖ < 1) :
    ∃ N : Φ → MvPowerSeries Φ (New.valRingCp p),
      (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) = S j) ∧
      ∀ τ ∈ B, IsLeastDegUnitModMax (N (π τ)) (Finsupp.single τ p) := by
  simp only [pow_one] at h2 h3
  exact exists_family_isLeastDegUnitModMax S h1 B π h2 h3

end ERH.GeometricSuppliers
