import New.Derivatives.Vacuum.PhysicalSplitUnit
import New.Derivatives.Divisibility.CMCartier
import New.Reduction.Zeros.SplitPrimeWindows

/-! # Rigidification and cubical Cartier suppliers for the physical Hermitian frame -/

noncomputable section

open New New.Raynaud NumberField MvPowerSeries Filter

namespace ERH.ThetaModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} {s : ℕ}

private theorem ordinaryFrameChart_constantCoeff_subst_zero {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ τ : Type} [Fintype σ] [Fintype τ] {f : MvPowerSeries σ ℂ_[p]} {T : σ → MvPowerSeries τ ℂ_[p]}
    (hT : ∀ i, constantCoeff (T i) = 0) :
    constantCoeff (f.subst T) = constantCoeff f := by
  have hsub : constantCoeff ((f - C (constantCoeff f)).subst T) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hT) hT (by
      rw [map_sub, constantCoeff_C, sub_self])
  have heq : (f - C (constantCoeff f)).subst T = f.subst T - C (constantCoeff f) := by
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero hT), map_sub]
    congr 1
    exact AlgHom.commutes (substAlgHom (hasSubst_of_constantCoeff_zero hT)) (constantCoeff f)
  rw [heq, map_sub, constantCoeff_C, sub_eq_zero] at hsub
  exact hsub

private theorem ordinaryFrameChart_map_constantCoeff_eq_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : AlgebraicGeometry.Scheme.{0}}
    {C : ERH.VacuumDescent.CubicalFibreModel B} {R : Type} [CommRing R] (ι : R →+* ℂ_[p])
    (U : MvPowerSeries σ R) {T : σ → MvPowerSeries σ ℂ_[p]}
    (A : ERH.VacuumDescent.OrdinaryFrameChart C (U.map ι) T) :
    ι (constantCoeff U) = 1 := by
  rw [← constantCoeff_map, A.pullback, ordinaryFrameChart_constantCoeff_subst_zero A.centered,
    A.frame_zero]

private theorem ordinaryFrameChart_exists_integral_frame {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : AlgebraicGeometry.Scheme.{0}}
    {C : ERH.VacuumDescent.CubicalFibreModel B}
    {U : MvPowerSeries σ ℂ_[p]} {T : σ → MvPowerSeries σ ℂ_[p]}
    (A : ERH.VacuumDescent.OrdinaryFrameChart C U T) (hp2 : p ≠ 2) :
    ∃ F : MvPowerSeries σ (valRingCp p), IsUnit F ∧ A.frame = seriesToCp F := by
  have hP := congrArg constantCoeff A.addition
  rw [ordinaryFrameChart_constantCoeff_subst_zero A.add_zero, map_mul, map_mul, constantCoeff_rename,
    constantCoeff_rename, A.frame_zero, one_mul, one_mul] at hP
  have hP0 : constantCoeff A.poincare = 1 := Subtype.ext (by simpa [seriesToCp] using hP.symm)
  have htwo : IsUnit (2 : valRingCp p) := isUnit_integer_iff_norm_eq_one.mpr <| by
    change ‖(2 : ℂ_[p])‖ = 1
    simpa using (hp.out.coprime_iff_not_dvd.2 (fun h ↦ hp2
      ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))).norm_natCast_eq_one ℂ_[p]
  have hnd : constantCoeff (C.normalizedDoubling A.formalPoint A.charts A.lands) = 1 := by
    simp only [ERH.VacuumDescent.CubicalFibreModel.normalizedDoubling, map_mul, constantCoeff_C]
    exact Units.inv_mul _
  exact LevelPrimeJetImage.isUnit_series_of_poincare_and_cubical_unit
    htwo A.frame_zero A.add_zero hP0 A.addition hnd A.doubling

/-- The ordinary charts of the primitive model construction fix the origin in its
coefficient field. A single split prime suffices, regardless of the target reading. -/
theorem constantCoeff_of_ordinaryCharts (M : ERH.ThetaModel P s)
    {B : AlgebraicGeometry.Scheme.{0}} (C : ERH.VacuumDescent.CubicalFibreModel B)
    (charts : ∀ (l : ℕ) [Fact l.Prime] [PadicPlace l], SplitsCompletely (P.E s) l →
      Nonempty (ERH.VacuumDescent.OrdinaryFrameChart C (M.U.map (ιₚ.comp M.K.val.toRingHom))
        (fun j ↦ (M.X j).map (ιₚ.comp M.K.val.toRingHom)))) :
    constantCoeff M.U = 1 := by
  let G := galoisClosureC (P.E s)
  obtain ⟨W, hW, hwin⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (exists_split_prime_modEq_one_log_mem G 1)).exists
  obtain ⟨l, hl, _, hsp, _⟩ := hwin 1 (by simpa using hW) W (by simp)
  let : Fact l.Prime := ⟨hl⟩
  let : PadicPlace l := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl l)) (algebraMap ℚ ℂ).injective
    (algebraMap ℚ (PadicAlgCl l)).injective).choose⟩
  have hE := SplitsCompletely.of_algHom hl (toGaloisClosureC (P.E s) (Φ (P.basePlaceE s))) hsp
  obtain ⟨A⟩ := charts l hE
  let ι := ιₚ.comp M.K.val.toRingHom
  exact ι.injective ((ordinaryFrameChart_map_constantCoeff_eq_one ι M.U A).trans (map_one ι).symm)

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The physical inputs to the accepted Cartier criterion, at a fixed unramified reading. -/
def HasCMCartierBounds (M : ERH.ThetaModel P s)
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) : Prop :=
  ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1 ∧
  let u := (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)
  (∃ C : CMCartierParameters (P.E s) p hu, C.HasMultiplicationBounds u) ∧
  CMRadiusIntegral (P.E s) p (cmOffCharacterFrame (P.E s) p hu u) ∧
  ∀ τ, CMRadiusIntegral (P.E s) p ((M.X τ).map (ιₚ.comp M.K.val.toRingHom))

/-- The normalized physical theta frame as a unit over the `p`-adic coefficient field. -/
def goodPrimeFrame (M : ERH.ThetaModel P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (MvPowerSeries (P.Φ s) ℂ_[p])ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [MvPowerSeries.constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
    exact isUnit_one) : IsUnit ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))).unit

private theorem goodPrimeFrame_val (M : ERH.ThetaModel P s) :
    (M.goodPrimeFrame p).val = (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom) :=
  IsUnit.unit_spec _

/-- Physical inputs on a single unscaled integral chart. Only the comparison units
(addition, ternary cube, CM similitudes) and the point coordinates are required to extend
regularly to this chart; the Hermitian frame itself need not be integral. -/
def HasGoodPrimeCubicalChart (M : ERH.ThetaModel P s)
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) : Prop :=
  ∃ C : CMCartierParameters (P.E s) p hu,
    CubicalMultiplication.HasIntegralAddition C.chartLog ∧
    CubicalMultiplication.HasIntegralCube C.chartLog C.chartLog_zero (M.goodPrimeFrame p) ∧
    (∀ γ, (cmLieSimQuotient (P.E s) p hu (M.goodPrimeFrame p).val γ).subst C.chartLog ∈ seriesToCp.range) ∧
    ∀ τ, (((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).subst C.chartLog) ∈ seriesToCp.range

variable {hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1}

private theorem normU_eq (M : ERH.ThetaModel P s) (h : constantCoeff M.U = 1) :
    thetaModelNormU P M = M.U := by simp [thetaModelNormU, h]

/-- Construct the good-prime Cartier bounds on the model's own normalized frame from its
regular cubical comparisons (without requiring the frame itself to be integral). -/
theorem HasCMCartierBounds.of_cubicalChart (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (hc : M.HasGoodPrimeCubicalChart hu)
    (h₀ : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1) :
    M.HasCMCartierBounds hu := by
  obtain ⟨C, hadd, hcube, hsim, hX⟩ := hc
  have h : MvPowerSeries.constantCoeff (M.goodPrimeFrame p).val = 1 := by
    rw [goodPrimeFrame_val, MvPowerSeries.constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
  refine ⟨h₀, ⟨C, ?_⟩, ?_, fun τ ↦ C.radiusIntegral_of_regular _ (hX τ)⟩
  · rw [← M.goodPrimeFrame_val (p := p)]
    exact C.hasMultiplicationBounds_of_cube hp3 _ h hadd hcube (C.doubling_of_similitudes hp3 _ h hcube hsim)
  · rw [← M.goodPrimeFrame_val (p := p)]
    exact (cmLieSimQuotient_integral_iff_offCharacter _ _ _ hp3 _ h).mp
      (fun γ ↦ C.radiusIntegral_of_regular _ (hsim γ))

/-- For the ordinary charts of the primitive family the unnormalized physical series
can be used throughout, including at primes where the available chart is nonordinary. -/
theorem HasCMCartierBounds.of_splitCharts (M : ERH.ThetaModel P s)
    {B : AlgebraicGeometry.Scheme.{0}} (C : ERH.VacuumDescent.CubicalFibreModel B)
    (charts : ∀ (l : ℕ) [Fact l.Prime] [PadicPlace l], SplitsCompletely (P.E s) l →
      Nonempty (ERH.VacuumDescent.OrdinaryFrameChart C (M.U.map (ιₚ.comp M.K.val.toRingHom))
        (fun j ↦ (M.X j).map (ιₚ.comp M.K.val.toRingHom))))
    (hm : ∃ D : CMCartierParameters (P.E s) p hu, D.HasMultiplicationBounds (M.U.map (ιₚ.comp M.K.val.toRingHom)))
    (hf : CMRadiusIntegral (P.E s) p (cmOffCharacterFrame (P.E s) p hu (M.U.map (ιₚ.comp M.K.val.toRingHom))))
    (hx : ∀ τ, CMRadiusIntegral (P.E s) p ((M.X τ).map (ιₚ.comp M.K.val.toRingHom))) :
    M.HasCMCartierBounds hu := by
  have h := M.constantCoeff_of_ordinaryCharts C charts
  exact ⟨by simp [h], by simpa only [normU_eq M h] using And.intro hm (And.intro hf hx)⟩

/-- An integral rigidified local frame in the model coordinates supplies the origin
and all similitude witnesses. This applies without a split or ordinary reduction hypothesis. -/
theorem HasCMCartierBounds.of_integralPullback (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (F : MvPowerSeries (P.Φ s) (valRingCp p)) (hF₀ : constantCoeff F = 1)
    (hU : M.U.map (ιₚ.comp M.K.val.toRingHom) =
      (seriesToCp F).subst (fun j ↦ (M.X j).map (ιₚ.comp M.K.val.toRingHom)))
    (hm : ∃ D : CMCartierParameters (P.E s) p hu, D.HasMultiplicationBounds (M.U.map (ιₚ.comp M.K.val.toRingHom)))
    (hx : ∀ τ, CMRadiusIntegral (P.E s) p ((M.X τ).map (ιₚ.comp M.K.val.toRingHom))) :
    M.HasCMCartierBounds hu := by
  let ι := ιₚ.comp M.K.val.toRingHom
  let Xp i := (M.X i).map ι
  have hX₀ i : constantCoeff (Xp i) = 0 := by
    change constantCoeff ((M.X i).map ι) = 0
    rw [constantCoeff_map, M.hX₀, map_zero]
  have hmapped : constantCoeff (M.U.map ι) = 1 := by
    rw [hU]
    have hFc : constantCoeff (seriesToCp F) = 1 := congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) hF₀
    exact constantCoeff_subst_of_one hFc hX₀
  have hor : constantCoeff M.U = 1 := ι.injective (by simpa only [map_one, constantCoeff_map] using hmapped)
  obtain ⟨D, hD⟩ := hm
  let t i := (D.scale i : ℂ_[p])
  have ht i : rescale t (Xp i) ∈ seriesToCp.range := (D.radiusIntegral_iff _ _ _ _).mp (hx i)
  choose T hT using ht
  have hT0 i : constantCoeff (T i) = 0 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp (T i)) = 0
    rw [hT, constantCoeff_rescale_mv, hX₀ i]
  have hint : CMRadiusIntegral (P.E s) p (M.U.map ι) := by
    apply (D.radiusIntegral_iff _ _ _ _).mpr
    rw [hU, rescale_subst_eq _ (hasSubst_of_constantCoeff_zero hX₀)]
    refine ⟨F.subst T, ?_⟩
    rw [map_subst (hasSubst_of_constantCoeff_zero hT0)]
    congr 1
    funext i
    exact hT i
  refine ⟨by simp [hor], ?_⟩
  simp only [normU_eq M hor]
  exact ⟨⟨D, hD⟩, cmOffCharacterFrame_integral_of_radius _ p hu hp3 _ hmapped hint, hx⟩

/-- At an odd prime where the rigidified Poincaré and doubling comparisons are
available, only multiplication and the coordinate radii remain in the pattern criterion. -/
theorem HasCMCartierBounds.of_ordinaryChart (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    {B : AlgebraicGeometry.Scheme.{0}} {C : ERH.VacuumDescent.CubicalFibreModel B}
    (A : ERH.VacuumDescent.OrdinaryFrameChart C (M.U.map (ιₚ.comp M.K.val.toRingHom))
      (fun j ↦ (M.X j).map (ιₚ.comp M.K.val.toRingHom)))
    (hm : ∃ D : CMCartierParameters (P.E s) p hu, D.HasMultiplicationBounds (M.U.map (ιₚ.comp M.K.val.toRingHom)))
    (hx : ∀ τ, CMRadiusIntegral (P.E s) p ((M.X τ).map (ιₚ.comp M.K.val.toRingHom))) :
    M.HasCMCartierBounds hu := by
  obtain ⟨F, _, hF⟩ := ordinaryFrameChart_exists_integral_frame A (by omega)
  have hF₀ : constantCoeff F = 1 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp F) = 1
    rw [← hF, A.frame_zero]
  exact of_integralPullback M hp3 F hF₀ (by rw [A.pullback, hF]) hm hx

/-- A rigidified section and regular coordinates in the same integral Cartier chart
supply the entire physical pattern. The reduction of multiplication through relative
Frobenius replaces the multiplication-quotient estimate. -/
theorem HasCMCartierBounds.of_integralCartierChart (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (D : CMCartierParameters (P.E s) p hu) (hD : D.HasIntegralMultiplication)
    (F : MvPowerSeries (P.Φ s) (valRingCp p)) (hF₀ : constantCoeff F = 1)
    (hU : M.U.map (ιₚ.comp M.K.val.toRingHom) = (seriesToCp F).subst D.unscaledChart)
    (hX : ∀ i, ∃ X : MvPowerSeries (P.Φ s) (valRingCp p),
      (M.X i).map (ιₚ.comp M.K.val.toRingHom) = (seriesToCp X).subst D.unscaledChart) :
    M.HasCMCartierBounds hu := by
  let ι := ιₚ.comp M.K.val.toRingHom
  have hFc : constantCoeff (seriesToCp F) = 1 := congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) hF₀
  have h₀ : constantCoeff (M.U.map ι) = 1 := by
    rw [hU]
    exact constantCoeff_subst_of_one hFc D.unscaledChart_zero
  have hor : constantCoeff M.U = 1 := ι.injective (by simpa only [map_one, constantCoeff_map] using h₀)
  refine ⟨by simp [hor], ?_⟩
  simp only [normU_eq M hor]
  refine ⟨⟨D, D.hasMultiplicationBounds_of_integralFrame _ h₀ F hF₀ ?_ hD⟩,
    cmOffCharacterFrame_integral_of_radius _ p hu hp3 _ h₀ ?_, ?_⟩
  · rw [hU, D.frame_subst_unscaledChart]
  · rw [hU]
    exact D.radiusIntegral_subst_unscaledChart F
  · intro i
    obtain ⟨X, h⟩ := hX i
    rw [h]
    exact D.radiusIntegral_subst_unscaledChart X

/-- The existing endpoint's good-prime projection, including its dependent coordinate estimate. -/
theorem HasCMCartierBounds.cmField_inputs {M : ERH.ThetaModel P s} (hp3 : 3 ≤ p)
    (h : M.HasCMCartierBounds hu) :
    ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1 ∧
    ∃ G : CMFieldPatternInputs (P.E s) p hu hp3
        (rename (Equiv.prodPUnit (P.Φ s)).symm ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))),
      ∀ τ, ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun j ↦ (G.t j : ℂ_[p])) ∈ seriesToCp.range := by
  refine ⟨h.1, (exists_cmFieldPatternInputs_iff_offCharacter _ _ _ _ _ ?_ _).mpr h.2⟩
  rw [constantCoeff_map, constantCoeff_thetaModelNormU, map_one]

end ERH.ThetaModel
