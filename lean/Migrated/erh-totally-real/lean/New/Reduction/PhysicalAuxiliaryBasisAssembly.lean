import New.Reduction.PhysicalAuxiliaryCartierFactors
import New.Reduction.PhysicalAuxiliaryResidual
import New.Derivatives.Divisibility.AuxPrimeUnramifiedCartier

/-! # The physical auxiliary basis from the unramified formal parameters -/

noncomputable section

open New New.Raynaud MvPowerSeries NumberField
open ERH.AuxPrimeMarked ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

namespace ERH.JointStageRealization

/-- Extend the two scale functions along complementary coordinate inclusions. -/
private theorem joinBlockScales {I M : Type} {p : ℕ} [Fact p.Prime]
    (b : I → Bool) (e : M ≃ Row b false) (ρ : I → ℝ)
    (t₁ : I → ℂ_[p]) (h₁ : ∀ i, ‖t₁ i‖ = ρ i)
    (t₀ : M → ℂ_[p]) (h₀ : ∀ y, ‖t₀ y‖ = ρ (e y).val) :
    ∃ t : I → ℂ_[p], (∀ i, ‖t i‖ = ρ i) ∧
      (fun i : Row b true ↦ t i.val) = (fun i ↦ t₁ i.val) ∧
      (fun i : Row b false ↦ t i.val) = (fun i ↦ t₀ (e.symm i)) := by
  let t (i : I) := if h : b i = false then t₀ (e.symm ⟨i, h⟩) else t₁ i
  refine ⟨t, ?_, funext (fun i ↦ by simp [t, i.property]), funext (fun i ↦ by simp [t, i.property])⟩
  intro i
  by_cases h : b i = false
  · let a : Row b false := ⟨i, h⟩
    simpa only [t, dite_eq_left h, e.apply_symm_apply] using h₀ (e.symm a)
  · simpa only [t, dite_eq_right h] using h₁ i

/-- On the selected bottom stage the unramified formal-parameter input supplies the
remaining block of the signed auxiliary basis. Its scales can be chosen independently
of the physical ramified Cartier scales since their restrictions live on disjoint rows. -/
theorem physicalAuxBasis_of_unramifiedParameters {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (exists_physical P s).choose
    let U := R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)
    let word := unramWord P s
    let e := unramWordMarkEquiv P s
    let θ := killCompl (ramBlockEmb P s false) U
    (IsEmpty (UnramEmb P s) ∨ Nonempty (NativeFormalParamInputs P.d word
      (rename (Equiv.prodPUnit word.Mark).symm (rename e.symm θ)))) →
      (canonicalCMStage P s).chart.HasCanonicalAuxBasis R.model.s_upper := by
  intro R U word e θ supplied
  let θr := killCompl (ramBlockEmb P s true) U
  obtain ⟨t₀, radius, _, ⟨W₁, Ξ₁, c₁, d₁, _, zero₁, factor₁, rows₁⟩, _⟩ :=
    physicalAuxiliaryCartierFactors P s
  obtain ⟨r, hr⟩ := exists_complex_scales P s
  obtain ⟨D, inside, read, _⟩ := physicalAuxiliarySignedDisk P s r (fun j ↦ (hr j).2)
  let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
  obtain ⟨residual, split, integral⟩ := physicalAuxiliaryBlockResidual P s
  obtain ⟨oneB, normalize, _⟩ := physicalAuxiliaryFrame_readings P s
  change (rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ = U at normalize
  change B.map ιₚ = rename rowVar (killCompl (ramBlockEmb P s true) _) *
    rename rowVar (killCompl (ramBlockEmb P s false) _) * residual at split
  rw [normalize] at split
  refine ⟨r, B, D, canonicalCMStage_originIdx P s, fun j ↦ (hr j).2, inside, read, ?_⟩
  rcases supplied with empty | nonempty
  · have : IsEmpty (UnramEmb P s) := empty
    have : IsEmpty (Row (ramBlock P s) false) := (unramWordMarkEquiv P s).symm.isEmpty
    refine ⟨t₀, θr, W₁, Ξ₁, c₁, d₁, θ, 1, 0, residual, radius, zero₁, factor₁, rows₁, by simp,
      ?_, ?_, integral t₀ (fun j ↦ (radius j).le), split⟩
    · have hU : constantCoeff U = 1 := by
        change constantCoeff B = 1 at oneB
        rw [← normalize, oneB, inv_one, one_smul, constantCoeff_map, constantCoeff_rename, oneB, map_one]
      have hθ : constantCoeff θ = 1 := by
        change coeff 0 (killCompl _ U) = 1
        rw [coeff_killCompl, Finsupp.embDomain_zero]
        exact hU
      have hexp : expSubst (0 : MvPowerSeries (Row (ramBlock P s) false) ℂ_[P.d]) = 1 := by
        simpa using expSubst_nsmul (g := (0 : MvPowerSeries (Row (ramBlock P s) false) ℂ_[P.d])) (by simp) 0
      rw [map_zero, smul_zero, hexp, map_one, mul_one]
      ext d
      obtain rfl : d = 0 := Subsingleton.elim _ _
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_rescale_mv, hθ]
      simp
    · refine ⟨fun y ↦ (empty.false y).elim, fun y ↦ (empty.false y).elim, fun y ↦ (empty.false y).elim,
        0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      simp only [map_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      exact dvd_zero _
  · obtain ⟨F⟩ := nonempty
    obtain ⟨W₀, Ξ₀, zero₀, factor₀, rows₀⟩ :=
      AuxPrimeUnramified.exists_unramified_block_of_formalParamInputs word e F
    obtain ⟨t, ht, ram, unram⟩ := joinBlockScales (ramBlock P s) e
      (fun j ↦ (P.d : ℝ) ^ (-((numer P s j : ℝ) / denom P s))) t₀ radius
      (fun y ↦ (F.t y : ℂ_[P.d])) (fun y ↦ (F.ht_norm y).trans
        (congrArg (fun v : ℝ ↦ (P.d : ℝ) ^ (-v)) (unramWord_radius_eq P s y)))
    refine ⟨t, θr, W₁, Ξ₁, c₁, d₁, θ, W₀, Ξ₀, residual, ht, zero₁, ?_, rows₁, zero₀, ?_, rows₀,
      integral t (fun j ↦ (ht j).le), split⟩
    · rw [ram]
      exact factor₁
    · rw [unram]
      exact factor₀

end ERH.JointStageRealization
