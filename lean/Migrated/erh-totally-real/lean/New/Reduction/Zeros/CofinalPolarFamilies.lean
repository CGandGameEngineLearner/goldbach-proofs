import New.Reduction.Zeros.HeckeThetaFold

/-!
# Cofinal auxiliary moduli suffice for the analytic endpoint

This is a quantifier reduction, not a construction of the arithmetic input.
The modulus and residue class are fixed before the universal prime-generator family.
No comparison of the CM fields attached to different parameters is asserted.
-/

open Complex Filter Nat Real Set MeasureTheory Topology NumberField New

namespace ERH

/-- A fixed-modulus instance of the existing polar-family criterion. -/
structure FixedModulusPolarFamily
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (q₀ : ℕ) [NeZero q₀] where
  hq₀ : 8 * discrRad k * abelianConductor k ∣ q₀
  δ₀ : 𝓞 k
  hδ₀_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ₀ : k)).re
  hδ₀_8 : (8 : 𝓞 k) ∣ δ₀ + 1
  hδ₀_cop : IsCoprime δ₀ (q₀ : 𝓞 k)
  polar : ∀ {β : ℝ}, 1 / 2 < β → ∀ (δ : 𝓞 k)
      (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
      (_hδ_prime : (Ideal.span {δ}).absNorm.Prime)
      (_hδ_discr : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
      (hδ_cong : (q₀ : 𝓞 k) ∣ δ - δ₀),
      let h8q : 8 ∣ q₀ :=
        ((dvd_mul_right 8 (discrRad k)).trans (dvd_mul_right _ (abelianConductor k))).trans hq₀
      let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
      ∃ (u : ℝ → ℝ) (r : ℂ → ℂ),
        IsPolar u r ∧
        r 1 = 0 ∧
        (∀ s : ℂ, s ≠ 1 → r s =
          (((∑ ξ : DirichletCharacter ℂ q₀,
                analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s : ℕ) : ℂ) -
            ((∑ ξ : DirichletCharacter ℂ q₀,
                analyticOrderNatAt
                  (New.entireRayHeckeL k
                    (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                      (New.normRayClassChar k ξ) η)) s : ℕ) : ℂ)) /
          (φ q₀ : ℝ) / (s * (1 - s))) ∧
        ∀ᶠ v : ℝ in atTop, u v ≤ Real.exp ((β - 1) * v)

/-- A fixed auxiliary modulus divisible by the character modulus suffices.
This uses the existing fixed-modulus criterion and the proved change-of-level identity. -/
theorem nonvanishing_of_fixedModulusPolarFamily
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {q₀ : ℕ} [NeZero q₀] (A : FixedModulusPolarFamily k q₀)
    (q : ℕ) [NeZero q] (hqq₀ : q ∣ q₀) (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 := by
  by_cases hρ_ge : 1 ≤ ρ.re
  · exact New.entireNormHeckeL_ne_zero_of_re_gt k χ (by linarith)
  have hρ_ne : ρ ≠ 1 := fun h1 ↦ hρ_ge (by simp [h1])
  obtain ⟨β, hβ, hβρ⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < ρ.re := exists_between hρ
  have h_induced := New.LFunction_ne_zero_of_primeRemainder_le k
    (ERH.target1_choice_of_d k) A.hq₀ A.hδ₀_pos A.hδ₀_8 A.hδ₀_cop hβ
    (A.polar hβ) (χ.changeLevel hqq₀) hρ_ne hβρ
  obtain ⟨-, h_change⟩ := ERH.entireNormHeckeL_changeLevel_eq_mul_prod k hqq₀ χ
  rw [h_change ρ] at h_induced
  exact left_ne_zero_of_mul h_induced

/-- Divisibility-cofinal good moduli preserve the full norm-character ERH target.
The supplied polar family must cover every admissible prime generator at its chosen
modulus; a modulus chosen separately after each generator does not satisfy this input. -/
theorem main_of_cofinal_polar_families
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (Good : ℕ → Prop)
    (hcofinal : ∀ (q : ℕ), q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good q₀)
    (hfamily : ∀ (q₀ : ℕ) [NeZero q₀], Good q₀ → Nonempty (FixedModulusPolarFamily k q₀))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 := by
  obtain ⟨q₀, hq₀, hqq₀, hgood⟩ := hcofinal q (NeZero.ne q)
  let : NeZero q₀ := ⟨hq₀.ne'⟩
  obtain ⟨A⟩ := hfamily q₀ hgood
  exact nonvanishing_of_fixedModulusPolarFamily k A q hqq₀ χ hρ

end ERH
