import New.Derivatives.Vacuum.MarkedScaledHeight

/-! # Reciprocity and the height of the same marked tangent frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space New.Arakelov Matrix
open ERH.IntrinsicWeil
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}
  {S : MarkedPrincipalCMStage P s TM.K} {U : S.principal.group.left.Opens}
  {w : P.Φ s → Γ(S.principal.group.left,U)}
local notation "I" => P.Φ s
local notation "Eₛ" => P.E s

namespace PolarizedReading

variable {η η' : TM.K →+* ℂ} {Z Z' : Matrix (P.Φ s) (P.Φ s) ℂ} {t t' : P.Φ s → ℂ}
  (R : S.PolarizedReading (TM := TM) w η Z t) (R' : S.PolarizedReading (TM := TM) w η' Z' t')

/-- Differential in the two normalized exponentials of the marked stage.
It takes the lifted group homomorphism between these fixed covering spaces. -/
def tangentMap (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
    (Over.pullback (complexBase η')).obj S.principal.group) [IsAdditive f] : (I → ℂ) →L[ℂ] (I → ℂ) :=
  (R'.periods.uniformisation.universal ((IsAddMonHom.addMonoidHom f _).comp R.periods.uniformisation.expMap)
    ((R.periods.uniformisation.holomorphicAt 0).comp_hom f.left)).choose

theorem exp_tangentMap (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
    (Over.pullback (complexBase η')).obj S.principal.group) [IsAdditive f] (z : I → ℂ) :
    R'.periods.uniformisation.expMap (R.tangentMap R' f z) = R.periods.uniformisation.expMap z ≫ f :=
  (R'.periods.uniformisation.universal ((IsAddMonHom.addMonoidHom f _).comp R.periods.uniformisation.expMap)
    ((R.periods.uniformisation.holomorphicAt 0).comp_hom f.left)).choose_spec z

/-- Polarized pullback gives the component ratio directly on the finite-extension
table, including the field-of-definition change of the two tangent matrices. -/
theorem scaleRatio (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶ (Over.pullback (complexBase η')).obj S.principal.group)
    [IsAdditive f] (q : ℕ)
    (polar : Pic.pull f.left (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass =
      q • (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass)
    (i j : I) (a : ℂ) (axis : R.tangentMap R' f (Pi.single i 1) = Pi.single j a) :
    ‖a‖ ^ 2 * ‖t' j‖ ^ 2 = q * ‖t i‖ ^ 2 := by
  let u := R.periods.uniformisation
  let v := R'.periods.uniformisation
  let Q := R.tangentMap R' f
  have lat (l : I → ℂ) (hl : l ∈ u.lattice) : Q l ∈ v.lattice := by
    apply (v.eq_zero_iff _).mpr
    rw [R.exp_tangentMap R' f,(u.eq_zero_iff _).mp hl,AddMonObj.zero_comp]
  obtain ⟨d,J,N,cls,gen⟩ := powers.conjugateGeneratedPower S.parallelogram η'
  obtain ⟨χ',θ',⟨C'⟩⟩ := R'.weil.thetaCoords_lieForm R'.calibrated gen cls
  have pulled : (N.pull f.left).picClass = ((d+1)*q) •
      (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass := by
    rw [← Pic.pull_picClass,cls,map_nsmul,polar,smul_smul]
  obtain ⟨χ,θ,⟨C⟩⟩ := R.weil.thetaCoords_lieForm R.calibrated (gen.pull f.left) pulled
  have forms := ((C'.pull Q (fun z ↦ congrArg Over.Hom.left (R.exp_tangentMap R' f z)) lat).riemannForm_eq_of_isFrame
    C (LineBundle.IsIsomorphic.refl _).choose_spec u.holomorphicAt u.atGeneric_add_of_mem).1
  let x : I → ℂ := Pi.single i 1
  have eqn := congrArg (fun B : LinearMap.BilinForm ℝ (I → ℂ) ↦ B x (Complex.I • x)) forms
  change ((d+1) • R'.weil.lieForm).riemannForm (Q x) (Q (Complex.I • x)) =
    (((d+1)*q) • R.weil.lieForm).riemannForm x (Complex.I • x) at eqn
  simp only [map_nsmul,LinearMap.smul_apply,nsmul_eq_mul,Nat.cast_mul,mul_assoc] at eqn
  have h := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) eqn
  rw [map_smul,show Q x = Pi.single j a from axis] at h
  have comp := congrArg (Real.pi * ·) h
  rw [R'.weil.lieForm_axis, mul_left_comm] at comp
  change _ = q * (Real.pi * R.weil.lieForm.riemannForm (Pi.single i 1) (Complex.I • Pi.single i 1)) at comp
  rw [R.weil.lieForm_axis, R.scale_eq, R'.scale_eq] at comp
  simpa using comp

end PolarizedReading

/-- Data built by the raw conjugation proof; the finite field, the scales,
their inverse derivatives and the calibrated readings are chosen together. -/
structure ScaledReciprocity (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} (w : I → Γ(S.principal.group.left,U)) where
  field : IntermediateField ℚ ℂ
  [numberField : NumberField field]
  extendsModel : TM.K ≤ field
  matrix : GL I field
  scale : (field →ₐ[ℚ] ℂ) → I → ℂ
  native : ∀ x : I → ℂ, matrix.val.map field.val *ᵥ x =
    S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1)
  nonzero : ∀ ρ i, scale ρ i ≠ 0
  reading : ∀ ρ : field →ₐ[ℚ] ℂ, S.PolarizedReading (TM := TM) w (ρ.comp (IntermediateField.inclusion extendsModel)).toRingHom
    (matrix.val.map ρ) (scale ρ)
  period : ∀ ρ : field →ₐ[ℚ] ℂ, IsPeriodDatum S.principal.group w (ρ.comp (IntermediateField.inclusion extendsModel)).toRingHom
    (diagonal (scale ρ) * (matrix.val.map ρ)⁻¹) 1
  raw : RawOneSidedCMThetaConjugation P s TM.s_upper field (fun η i ↦ Real.log (‖scale η i‖ ^ 2))

attribute [instance] ScaledReciprocity.numberField

/-- The period table and the calibrated charts of the same comparison. -/
theorem exists_scaledReciprocity_with_calibratedCharts (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m) :
    ∃ C : S.ScaledReciprocity (TM := TM) w,
      S.HasCalibratedCharts (TM := TM) powers C.field C.scale := by
  obtain ⟨F, hF, le, B, t, basis, nt, reading, per, charts⟩ :=
    S.exists_calibratedCharts_and_periodDatum powers vac hw
  refine ⟨⟨F, le, B, t, basis, nt, fun ρ ↦ (reading ρ).some, per, charts.raw vac⟩, charts⟩

/-- Construct the calibrated frame in any algebraic Lie coordinates of the actual
marked stage from its consecutive theta powers and native generator. -/
def scaledReciprocity (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m) :
    S.ScaledReciprocity (TM := TM) w :=
  (S.exists_scaledReciprocity_with_calibratedCharts powers vac hw).choose

/-- The signed conjugate charts belonging to the chosen reciprocity table. -/
theorem scaledReciprocity_calibratedCharts (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m) :
    let C := S.scaledReciprocity powers vac hw
    S.HasCalibratedCharts (TM := TM) powers C.field C.scale :=
  (S.exists_scaledReciprocity_with_calibratedCharts powers vac hw).choose_spec

/-- The model's log scale table, with the determinant correction in the same
algebraic coordinates as the raw translated jets. -/
theorem ScaledReciprocity.detHeight (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m) :
    ∑ i : I, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i‖ ^ 2)) =
      2 * faltingsHeight S.principal.group + 2 * MarkedCotangent.coordinateLatticeDegree (A := S.principal.group) w +
      (2 / Module.finrank ℚ R.field) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| := by
  let := S.action
  exact MarkedCotangent.sum_avg_of_scaledPeriodDatum powers.relativeDimension (restrictLieChart hw)
    R.extendsModel R.matrix R.scale R.nonzero R.period

/-- A comparison between marked axes, with a common field of definition
for its tangent multiplier. The maps act on the two indicated embeddings
of the original model and pull back its original theta line. -/
def ScaledReciprocity.HasAxisComparisons (R : S.ScaledReciprocity (TM := TM) w) (i j : I) : Prop :=
  ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
      (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (q : ℕ) (a : L),
    q ≠ 0 ∧ a ≠ 0 ∧ |(Algebra.norm ℚ a : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L ∧
    ∀ emb : L →ₐ[ℚ] ℂ,
      let ρ := emb.comp (IntermediateField.inclusion le)
      let ρ' := (r emb).comp (IntermediateField.inclusion le)
      let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      ∃ f : (Over.pullback (complexBase η)).obj S.principal.group ⟶ (Over.pullback (complexBase η')).obj S.principal.group,
        ∃ _ : IsAdditive f,
          Pic.pull f.left (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass =
            q • (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass ∧
          (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) = Pi.single j (emb a)

/-- A polarized comparison whose tangent multiplier has the prescribed norm
identifies the two component averages in the raw reciprocity table. -/
theorem ScaledReciprocity.equal_average (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    {i j : I} (h : R.HasAxisComparisons i j) :
    avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ j‖ ^ 2)) =
      avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i‖ ^ 2)) := by
  obtain ⟨L,hL,le,r,q,a,hq,ha,hn,geom⟩ := h
  let inc := IntermediateField.inclusion le
  let μ (v : I) (ρ : R.field →ₐ[ℚ] ℂ) := Real.log (‖R.scale ρ v‖ ^ 2)
  have pt (emb : L →ₐ[ℚ] ℂ) : Real.log (‖emb a‖ ^ 2) + μ j ((r emb).comp inc) =
      Real.log q + μ i (emb.comp inc) := by
    obtain ⟨f,add,pol,axis⟩ := geom emb
    have eqn := (R.reading (emb.comp inc)).scaleRatio (R.reading ((r emb).comp inc))
      powers f q pol i j (emb a) axis
    simpa only [μ,Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr ((map_ne_zero emb).mpr ha)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (R.nonzero _ _))),Real.log_mul (Nat.cast_ne_zero.mpr hq)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (R.nonzero _ _)))] using congrArg Real.log eqn
  have eqn := congrArg (avgOverComplexEmbs L) (funext pt)
  change avgOverComplexEmbs L ((fun e ↦ Real.log (‖e a‖ ^ 2)) + fun e ↦ μ j ((r e).comp inc)) =
    avgOverComplexEmbs L ((fun _ ↦ Real.log (q : ℝ)) + fun e ↦ μ i (e.comp inc)) at eqn
  have reindex : avgOverComplexEmbs L (fun e ↦ μ j ((r e).comp inc)) =
      avgOverComplexEmbs L (fun e ↦ μ j (e.comp inc)) :=
    congrArg (· / (Module.finrank ℚ L : ℝ)) (Equiv.sum_comp r (fun e ↦ μ j (e.comp inc)))
  rw [avgOverComplexEmbs_add,avgOverComplexEmbs_add,avgOverComplexEmbs_const,reindex,
    ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq ha,avgOverComplexEmbs_comap le (μ j),
    avgOverComplexEmbs_comap le (μ i)] at eqn
  have logNorm := congrArg Real.log hn
  rw [Real.log_pow,Real.log_pow] at logNorm
  have hf : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have cancel : 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ a : ℝ)| = Real.log q := by
    field_simp [hf]
    simpa only [Nat.cast_ofNat,mul_comm] using logNorm
  exact add_left_cancel (cancel ▸ eqn)

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage
