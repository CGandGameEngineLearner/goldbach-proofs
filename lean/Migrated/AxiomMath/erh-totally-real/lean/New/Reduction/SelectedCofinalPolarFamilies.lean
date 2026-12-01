import New.Reduction.PointwiseOneSidedBound
import New.Reduction.Zeros.CofinalPolarFamilies

/-!
# From selected principal-ray data to cofinal polar families

The good auxiliary modulus is fixed before the prime generator is selected.
This file does not construct the arithmetic regular-family supplier.
-/

open Complex Filter Nat Real Set MeasureTheory Topology NumberField New

namespace ERH

/-- Real-variable tails restricted to one working modulus give its polar family. -/
noncomputable def fixedModulusPolarFamily_of_parameter_tails
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (q₀ : ℕ) [NeZero q₀]
    (hq₀ : 18480 * discrRad k * abelianConductor k ∣ q₀)
    (h_tail : ∀ P : Parameters k, P.q₀ = q₀ → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ y : ℝ in atTop, primeRemainderRay k P.quadChar P.q₀ y ≤ y ^ (-1 / 2 + ε)) :
    FixedModulusPolarFamily k q₀ := by
  have h16 : 16 ∣ q₀ :=
    ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans
      ((dvd_mul_right _ _).trans hq₀)
  have h8 : 8 * discrRad k * abelianConductor k ∣ q₀ :=
    (mul_dvd_mul_right (mul_dvd_mul_right (by decide : 8 ∣ 18480) _) _).trans hq₀
  let d₀ : ℕ := q₀ / 2 - 1
  have hd₀_pos : 0 < d₀ := by
    obtain ⟨m, hm⟩ := h16
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact absurd (by simpa using hm) (NeZero.ne q₀)
      · exact hpos
    dsimp [d₀]
    omega
  have hδ₀_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (((d₀ : ℕ) : 𝓞 k) : k)).re := fun ψ ↦ by
    have hval : ((((d₀ : ℕ) : 𝓞 k) : k)) = (d₀ : k) := by simp
    rw [hval, map_natCast]
    simpa using Nat.cast_pos (α := ℝ).2 hd₀_pos
  have hδ₀_8 : (8 : 𝓞 k) ∣ ((d₀ : ℕ) : 𝓞 k) + 1 := by
    obtain ⟨m, hm⟩ := h16
    refine ⟨(m : 𝓞 k), ?_⟩
    have hnat : d₀ + 1 = 8 * m := by
      have : q₀ ≠ 0 := NeZero.ne q₀
      dsimp [d₀]
      omega
    exact_mod_cast hnat
  have hδ₀_cop : IsCoprime ((d₀ : ℕ) : 𝓞 k) (q₀ : 𝓞 k) := by
    obtain ⟨m, hm⟩ := h16
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact absurd (by simpa using hm) (NeZero.ne q₀)
      · exact hpos
    have hcop_nat : d₀.Coprime q₀ := by
      have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by dsimp [d₀]; omega)).coprime_two_right
      have h_eq : q₀ = 2 * (d₀ + 1) := by dsimp [d₀]; omega
      rw [h_eq]
      exact h_two.mul_right (by simp)
    have h_ic : IsCoprime (d₀ : ℤ) (q₀ : ℤ) := by exact_mod_cast hcop_nat
    obtain ⟨a, b, hab⟩ := h_ic
    refine ⟨(a : 𝓞 k), (b : 𝓞 k), ?_⟩
    exact_mod_cast hab
  refine ⟨h8, (d₀ : 𝓞 k), hδ₀_pos, hδ₀_8, hδ₀_cop, ?_⟩
  intro β hβ δ hδ_pos hδ_prime _ hδ_cong
  let P : Parameters k :=
    { q₀ := q₀
      δ := δ
      dvd_q₀ := hq₀
      δ_totPos := hδ_pos
      norm_δ_prime := hδ_prime
      q₀_dvd_and_not_dvd := q₀_dvd_and_not_dvd_of_cong (NeZero.pos q₀) h16 hδ_pos hδ_cong }
  have hm : Ideal.span {P.δ} ≠ ⊥ := fun h ↦ by
    have hp := P.norm_δ_prime
    rw [h, Ideal.absNorm_bot] at hp
    exact hp.ne_zero rfl
  have hη_le (I : Ideal (NumberField.RingOfIntegers k)) : ‖P.quadChar I‖ ≤ 1 :=
    (quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ I).2
  have hη_im (v : FinPlace k) : (P.quadChar v.asIdeal).im = 0 :=
    (quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ v.asIdeal).1
  have h_polar := isPolar_primeRemainderRay (k := k) (η := P.quadChar) (q := q₀)
    hm hη_le hη_im P.not_isPrincipal_mul_quadChar
  have h_one_sided : ∀ᶠ y : ℝ in atTop, primeRemainderRay k P.quadChar q₀ y ≤ y ^ (β - 1) := by
    have h_exp : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
    rw [h_exp]
    exact h_tail P rfl (sub_pos.2 hβ)
  refine ⟨fun v ↦ primeRemainderRay k P.quadChar q₀ (Real.exp v), _, h_polar, by simp,
    fun s _ ↦ ?_, ?_⟩
  · simp only [Parameters.quadChar, Finset.sum_sub_distrib, Nat.cast_sum, Complex.ofReal_natCast]
  · filter_upwards [tendsto_exp_atTop.eventually h_one_sided] with v hv
    rwa [mul_comm, Real.exp_mul]

/-- The selected-principal-ray supplier is required only at good moduli.
The proof constructs the exact polar family and descends to the original character modulus. -/
theorem main_of_cofinal_selected_principal_ray
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : Parameters k, P.SourceProfile)
    (h_div : ∀ P : Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : Parameters k, P.HasIntegralVacuum)
    (h_lw : ERH.LowerWitness S)
    (Good : ℕ → Prop)
    (hcofinal : ∀ (q : ℕ), q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good q₀)
    (hmod : ∀ q₀ : ℕ, Good q₀ → 18480 * discrRad k * abelianConductor k ∣ q₀)
    (h_selected : ∀ (P : Parameters k), Good P.q₀ →
      let B := galoisClosureC P.F
      let : Algebra P.F B := (toGaloisClosureC P.F P.F.val.toRingHom).toRingHom.toAlgebra
      let : Algebra (↥B) Ω := (Ω.fieldEmb B).toAlgebra
      ∃ C : ℕ, ∀ (D : Data P), D.src = S P →
        PrincipalRayPairSpec P B D.towerExp D.logB (D.levelPrime 0) (D.levelPrime 1) D.piMBar →
        (C : ℝ) ≤ D.logX →
        ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile ∧
          ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 := by
  refine main_of_cofinal_polar_families k Good hcofinal (fun q₀ _ hgood ↦ ?_) q χ hρ
  refine ⟨fixedModulusPolarFamily_of_parameter_tails k q₀ (hmod q₀ hgood) ?_⟩
  intro P hP ε hε
  let B := galoisClosureC P.F
  let : Algebra P.F B := (toGaloisClosureC P.F P.F.val.toRingHom).toRingHom.toAlgebra
  let : Algebra (↥B) Ω := (Ω.fieldEmb B).toAlgebra
  exact eventually_primeRemainderRay_le_rpow_of_principal_ray_selected P S B
    (h_div P) (h_vac P) h_lw (h_selected P (hP.symm ▸ hgood)) hε

end ERH
