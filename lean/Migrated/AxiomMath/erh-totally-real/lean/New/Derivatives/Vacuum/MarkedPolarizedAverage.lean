import New.Derivatives.Vacuum.MarkedPolarizedTangent
import New.Derivatives.Vacuum.YuanZhangMarkedBridge

/-! # Change of the marked component height under a polarized comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Arakelov
open scoped Classical
namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}
  (S : MarkedPrincipalCMStage P s TM.K)
  (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
  {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)}
  {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
  (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
  (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)

/-- The tangent of a polarized algebraic morphism on a marked eigenline
reads the ratio of the two physical squared scales. -/
theorem scaleRatio_of_polarizedHom
    (η η' : TM.K →+* ℂ)
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶ (Over.pullback (complexBase η')).obj S.principal.group)
    [IsAdditive f] (q : ℕ)
    (polar : Pic.pull f.left (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass =
      q • (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass)
    (i j : P.Φ s) (a : ℂ) (axis : (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i 1) = Pi.single j a) :
    ‖a‖ ^ 2 * ‖(S.reciprocityWeil powers hw dual η').scale j‖ ^ 2 =
      q * ‖(S.reciprocityWeil powers hw dual η).scale i‖ ^ 2 := by
  let W := S.reciprocityWeil powers hw dual η
  let V := S.reciprocityWeil powers hw dual η'
  have h := S.reciprocityWeil_polarizedHom powers hw dual η η' f q polar (Pi.single i 1) (Complex.I • Pi.single i 1)
  rw [map_smul,axis] at h
  have tgt := V.lieForm_axis j a
  have src := W.lieForm_axis i 1
  rw [← tgt]
  change _ = q * ‖W.scale i‖ ^ 2
  exact (congrArg (Real.pi * ·) h).trans (by rw [mul_left_comm,src]; simp)

/-- After any common finite extension, an embedding-wise family of polarized
comparisons computes the difference of the component averages. The whole
finite correction is the norm of the scalar on the algebraic tangent. -/
theorem avg_log_scale_sub_of_polarizedHom
    {L : IntermediateField ℚ ℂ} [NumberField L] (extK : TM.K ≤ L)
    (perm : Equiv.Perm (L →ₐ[ℚ] ℂ)) (q : ℕ) (hq : q ≠ 0) (a : L) (ha : a ≠ 0) (i j : P.Φ s)
    (geom : ∀ emb : L →ₐ[ℚ] ℂ,
      let η := (emb.comp (IntermediateField.inclusion extK)).toRingHom
      let η' := ((perm emb).comp (IntermediateField.inclusion extK)).toRingHom
      ∃ (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶ (Over.pullback (complexBase η')).obj S.principal.group),
        IsAdditive f ∧ Pic.pull f.left (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass =
          q • (S.principal.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass ∧
        (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i 1) = Pi.single j (emb a)) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (r : P.Φ s) := Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale r‖ ^ 2)
    avgOverComplexEmbs TM.K (fun η ↦ μ η j) - avgOverComplexEmbs TM.K (fun η ↦ μ η i) =
      Real.log q - 2 / Module.finrank ℚ L * Real.log |(Algebra.norm ℚ a : ℝ)| := by
  intro μ
  let inc := IntermediateField.inclusion extK
  let ℓ (e : L →ₐ[ℚ] ℂ) := Real.log (‖e a‖ ^ 2)
  have pos (η : TM.K →ₐ[ℚ] ℂ) (v : P.Φ s) : (S.reciprocityWeil powers hw dual η.toRingHom).scale v ≠ 0 := by
    let W := S.reciprocityWeil powers hw dual η.toRingHom
    let := W.weil
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero ((S.reciprocityPeriods powers hw dual η.toRingHom).val.vector_ne v)
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr W.correction.ne_zero))) (scaleIdele_fst_ne_zero _))
  have point (e : L →ₐ[ℚ] ℂ) : ℓ e + μ ((perm e).comp inc) j = Real.log q + μ (e.comp inc) i := by
    obtain ⟨f,add,polar,axis⟩ := geom e
    have eqn := S.scaleRatio_of_polarizedHom powers hw dual _ _ f q polar i j (e a) axis
    simpa only [ℓ,μ,Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr ((map_ne_zero e).mpr ha)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (pos _ _))),Real.log_mul (Nat.cast_ne_zero.mpr hq)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (pos _ _)))] using congrArg Real.log eqn
  have h := congrArg (avgOverComplexEmbs L) (funext point)
  change avgOverComplexEmbs L (ℓ + fun e ↦ μ ((perm e).comp inc) j) =
    avgOverComplexEmbs L ((fun _ ↦ Real.log (q : ℝ)) + fun e ↦ μ (e.comp inc) i) at h
  have reindex : avgOverComplexEmbs L (fun e ↦ μ ((perm e).comp inc) j) =
      avgOverComplexEmbs L (fun e ↦ μ (e.comp inc) j) :=
    congrArg (· / (Module.finrank ℚ L : ℝ)) (Equiv.sum_comp perm (fun e ↦ μ (e.comp inc) j))
  rw [avgOverComplexEmbs_add,avgOverComplexEmbs_add,avgOverComplexEmbs_const,reindex,
    ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq ha] at h
  rw [← avgOverComplexEmbs_comap extK (fun e ↦ μ e j),← avgOverComplexEmbs_comap extK (fun e ↦ μ e i)]
  linarith

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage
