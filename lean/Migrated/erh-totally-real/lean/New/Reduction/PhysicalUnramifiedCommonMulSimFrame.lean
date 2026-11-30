import New.Derivatives.Divisibility.AuxPrimeUnramifiedFormalGroup
import New.Reduction.PhysicalAuxiliaryCartierFactors

noncomputable section
open New New.Raynaud NumberField MvPowerSeries Finset
open ERH.AuxPrimeMarked ERH.AuxPrimeDieudonne ERH.AuxPrimeUnramifiedFormalGroup
open scoped Classical
namespace ERH.JointStageRealization
variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Multiplication and every norm similitude hold on one normalized frame of the actual physical theta face. -/
theorem physicalUnramifiedCommonMulSimFrame (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let eU := unramWordMarkEquiv P s
    let θ := MvPowerSeries.rename eU.symm (MvPowerSeries.killCompl (ramBlockEmb P s false)
      (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)))
    ∃ (t : P.Φ s → ℂ_[P.d])
      (ϖ_u : valRingCp P.d)
      (cc_u : (unramWord P s).Mark → valRingCp P.d)
      (Nl_u N'_u Y_unram : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
      (Fc : MvPowerSeries (unramWord P s).Mark ℂ_[P.d])
      (U_mul : (MvPowerSeries (unramWord P s).Mark (valRingCp P.d))ˣ)
      (D H₀ : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)),
      (∀ τ, ‖t τ‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) ∧
      (‖(ϖ_u : ℂ_[P.d])‖ ^ AuxPrimeMarked.denom P s = (P.d : ℝ)⁻¹) ∧
      (∀ y, ‖(cc_u y : ℂ_[P.d])‖ = 1) ∧
      (∀ y, t (eU y).val = ((cc_u y * ϖ_u ^ AuxPrimeMarked.numer P s (eU y).val : valRingCp P.d) : ℂ_[P.d])) ∧
      (∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree < 2 → coeff d (N'_u y) = 0) ∧
      (∀ y, Nl_u y = -MvPowerSeries.X ((unramWord P s).predMark y) ^ P.d ^ (unramWord P s).predExp y +
        (P.d : valRingCp P.d) • N'_u y) ∧
      (∀ (η : auxFullTorus P s) y,
        rescale (fun j : (unramWord P s).Mark ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
            (seriesToCp (Nl_u y)) =
          (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) • seriesToCp (Nl_u y)) ∧
      (∀ y, constantCoeff (Y_unram y) = 0) ∧
      (∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
        coeff d (Y_unram y) = coeff d (MvPowerSeries.X y : MvPowerSeries _ (valRingCp P.d))) ∧
      (∀ (η : auxFullTorus P s) y,
        rescale (fun j : (unramWord P s).Mark ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
            (seriesToCp (Y_unram y)) =
          (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) • seriesToCp (Y_unram y)) ∧
      (∀ y, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (seriesToCp (Y_unram y)) =
        (P.d : ℂ_[P.d]) • (seriesToCp (Y_unram y) +
          (seriesToCp (Nl_u y)).subst (fun j ↦ seriesToCp (Y_unram j)))) ∧
      constantCoeff Fc = 1 ∧
      Fc.subst (fun j ↦ seriesToCp (Y_unram j)) = rescale (fun j ↦ t (eU j).val) θ ∧
      (∀ Yc : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark ℂ_[P.d],
        (∀ j, constantCoeff (Yc j) = 0) →
        (∀ j (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
          coeff d (Yc j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) →
        (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (Yc j) =
          (P.d : ℂ_[P.d]) • (Yc j + (seriesToCp (Nl_u j)).subst Yc)) →
        (MvPowerSeries.rename (Equiv.prodPUnit (unramWord P s).Mark).symm θ).rescale
            (fun x : (unramWord P s).Mark × Unit ↦ t (eU x.1).val) =
          MvPowerSeries.rename (Equiv.prodPUnit (unramWord P s).Mark).symm (Fc.subst Yc)) ∧
      constantCoeff (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) = 1 ∧
      (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) =
        D ^ P.d + (P.d : valRingCp P.d) • H₀ ∧
      (rescale (fun _ ↦ (P.d : ℂ_[P.d])) Fc).subst
          (fun j ↦ seriesToCp (MvPowerSeries.X j + Nl_u j)) =
        Fc ^ P.d ^ 2 *
          rescale (fun j ↦ t (eU j).val)
            (seriesToCp (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d))) ∧
      (∀ (η : auxFullTorus P s) (z : (ZMod P.d)ˣ),
        (∀ j : P.Φ s, ¬‖ιₚ (Φ j (P.rE s))‖ < 1 →
          embAuxTorusWeight P s (Φ j) η *
            embAuxTorusWeight P s ((starRingEnd ℂ).comp (Φ j)) η = teichmullerZMod P.d z) →
        ∃ V : MvPowerSeries (unramWord P s).Mark (valRingCp P.d), constantCoeff V = 1 ∧
          rescale (fun j : (unramWord P s).Mark ↦
              (embAuxTorusWeight P s (Φ (unramWordMarkEquiv P s j).val) η : ℂ_[P.d])) (mvLogOf Fc) =
            (teichmullerZMod P.d z : ℂ_[P.d]) • mvLogOf Fc + mvLogOf (seriesToCp V)) := by
  intro R eU θ
  let t := (physicalAuxiliaryCartierFactors P s).choose
  obtain ⟨Y, Fc, _, strict, Fc₁, reading, sim, ϖ, c, N, N', A, D, H₀, rad, unit, scale,
    low, nonlin, nEq, yEq, recur, allReadings, A₁, power, mul⟩ := physicalUnramifiedCommonCartierFrame P s
  have y₀ (j) : constantCoeff (Y j) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, strict j 0 (by simp), coeff_zero_X]
  exact ⟨t, ϖ, c, N, N', Y, Fc, A, D, H₀, (physicalAuxiliaryCartierFactors P s).choose_spec.1,
    rad, unit, scale, low, nonlin, nEq, y₀, strict, yEq, recur, Fc₁, reading, allReadings, A₁, power, mul, sim⟩

end ERH.JointStageRealization
