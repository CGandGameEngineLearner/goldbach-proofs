import New.Derivatives.Vacuum.MarkedConjugateSignedLine

/-! # CM reciprocity on the marked integral stage of the physical model -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov New.Space
open ERH.IntrinsicWeil
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}

private abbrev integerAction {K : Type} [Field K] [NumberField K]
    (Y : Over (Spec (of (𝓞 K)))) [IsAbelianScheme Y] : ModuleObj ℤ Y := inferInstance

/-- Restricting a CM Lie chart to the integers uses the same local functions
and the integral multiples of the identity on its tangent space. -/
theorem restrictLieChart {K : Type} [Field K] [NumberField K]
    {Y : Over (Spec (of (𝓞 K)))} [IsAbelianScheme Y] {R : Type} [Ring R] [ModuleObj R Y]
    {I : Type} [Fintype I] {U : Y.left.Opens} {w : I → Γ(Y.left,U)} {m : R → Matrix I I (of K)}
    (hw : IsLieChart Y (genericBase K) U w m) :
    letI := integerAction Y
    IsLieChart Y (genericBase K) U w (fun n : ℤ ↦ m n) := by
  refine ⟨hw.1,?_⟩
  intro C φ t ht
  obtain ⟨origin,act⟩ := hw.2 ht
  refine ⟨origin,?_⟩
  intro D ψ inst y hy
  refine ⟨fun n ↦ ?_,(act hy).2⟩
  simpa only [Int.cast_smul_eq_zsmul] using (act hy).1 (n : R)

/-- Supply the raw single-automorphism action and its determinant reading
from one integral stage. The model's action and its compatibility with the
native exponential are already fields of that stage. The period ideal and diagonal exponential
are constructed from those data at each coefficient embedding. -/
theorem MarkedPrincipalCMStage.raw_and_detHeight
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    (bottom : BottomCMModelFamily P) {U : S.principal.group.left.Opens}
    {w : P.Φ s → Γ(S.principal.group.left,U)} {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → TM.K) ∈ lieLattice S.principal.group w)
    (index_eq : 2 * Real.log ((Submodule.span (𝓞 TM.K) (Set.range fun i : P.Φ s ↦
      (Pi.single i 1 : P.Φ s → TM.K))).toAddSubgroup.relIndex (lieLattice S.principal.group w).toAddSubgroup : ℝ) /
      Module.finrank ℚ TM.K = MarkedCotangent.stageDiscrCorrection P s)
    (stage : faltingsHeight S.principal.group = (Module.finrank P.F (P.E s) : ℝ) * bottom.height P.vacuumBottomCMType) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (i : P.Φ s) := Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale i‖ ^ 2)
    (∀ (η : TM.K →ₐ[ℚ] ℂ) i, (S.reciprocityWeil powers hw dual η.toRingHom).scale i ≠ 0) ∧
      RawOneSidedCMThetaConjugation P s TM.s_upper TM.K μ ∧
      ∑ i : P.Φ s, avgOverComplexEmbs TM.K (fun emb ↦ μ emb i) =
        2 * (Module.finrank P.F (P.E s) : ℝ) * bottom.height P.vacuumBottomCMType +
        MarkedCotangent.stageDiscrCorrection P s := by
  let := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let G := S.geometricChart
  have hG : G.IsCMMarked := S.cm_marked
  let Q (η : TM.K →ₐ[ℚ] ℂ) := (S.reciprocityWeil powers hw dual η.toRingHom).signed
    (S.reciprocityWeil_signedDivisor powers hw dual η.toRingHom)
  let B (η : TM.K →ₐ[ℚ] ℂ) := (Q η).embeddingChart
  have hB (η : TM.K →ₐ[ℚ] ℂ) : letI := (B η).weil; (B η).fibre.IsCMMarked := (Q η).cm
  intro μ
  obtain ⟨hn,marked⟩ := markedConjugateSections_of_embeddingCharts G hG
    powers.relativeDimension hw dual B hB
  have scale (η : TM.K →ₐ[ℚ] ℂ) (i : P.Φ s) :
      (B η).tangentScale w i = (S.reciprocityWeil powers hw dual η.toRingHom).scale i :=
    (Q η).tangentScale i
  simpa only [scale, μ] using
    And.intro hn (And.intro (IntrinsicWeil.rawOneSidedCMThetaConjugation_of_marked_sections TM S.parallelogram
    G TM.K _ S.principal.isSection vac powers marked)
      (marked.detHeight bottom (restrictLieChart hw) dual integ index_eq stage))

end ERH.VacuumDescent.CubicalFibreModel
