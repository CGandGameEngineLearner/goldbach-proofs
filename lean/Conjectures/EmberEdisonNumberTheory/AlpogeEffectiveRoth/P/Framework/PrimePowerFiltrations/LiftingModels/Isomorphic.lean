module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.LiftingModelLift
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.NegZeroBoxCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace ConjMetricSpaceTheory
variable [W.IsDense] {ϱ realInProof_38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
  {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L)
include hγ hL
theorem starIdentity_5 (c : ℝ≥0) : liftDigitFiltration D η l j (c * ϱ) (c • γ) L = c • liftDigitFiltration D η l j ϱ γ L := by
  have coneAckMembershipNe := exactsConst (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [liftDigitFiltration, liftDigitFiltration, ← (spanRangeIdentity coneAckMembershipNe coneAckMembershipNe c hL).2.1]
  congr 1
  funext i μ
  simp only [liftDigitWeight, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem totalDegreeLeA : liftDigitFiltration D η l j (ϱ + realInProof_38) (γ + γ') L = liftDigitFiltration D η l j ϱ γ L ⊞₂ liftDigitFiltration D η l j realInProof_38 γ' L := by
  rw [liftDigitFiltration, liftDigitFiltration, liftDigitFiltration, ← (spanRangeIdentity (exactsConst hγ) (exactsConst hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [liftDigitWeight, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem distEqMeasure (h : IsAdmissibleWindow p η l) :
    dist (liftDigitFiltration D η l j ϱ γ L) (liftDigitFiltration D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p := by
  have m := D.isFiniteMeasureEqReal
  rw [D.measureIdentity_2 (by have := h.seven_le; omega)] at m
  have := m.1
  rw [hγ.sSupIdentity m.2.1 hγ', integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixEqMeasure h hγ hγ hL, matrixEqMeasure h hγ' hγ' hL,
    matrixEqMeasure h hγ hγ' hL]
  ring
end ConjMetricSpaceTheory

private theorem integralEqZero_5 {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendstoAtTop_12 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [RadialMetricAction X]
private theorem tendstoGtLim (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => conePairing (x n) b) atTop (𝓝 (conePairing a b)) := by
  simpa only [Function.comp_def] using (continuousGtMatrix.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem tendstoGeDist [IsCompleteCAT0 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (continuousGt.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem leAntisymmGeOfTendsto {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, IsAsymptotic Ξ (x n) (y n)) : IsAsymptotic Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (distMeasureNonneg _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := distMeasureBound Ξ a (x n) b
    have h₂ := distMeasureBound Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [distMeasureLeDist Ξ a (x n), distMeasureLeDist Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace LiftingModel
open IsDenseAtTopTheory hiding starIdentity_5
open ConjMetricSpaceTheory
variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem liftInProof_2 : O.Lift 1 0 (G.up (j + 1)) where
  isBoundedWeight := IsBoundedWeight.const 0
  isCenteredEquivariant := (hG.matrixGtIndicatorBase h j.le_succ).1
  le := by simpa using (hG.matrixGtIndicatorBase h j.le_succ).2.2.1
  conePairing_up_eq L hL := by simpa using matrixEqMul_25 h hG hL
  embed_eq := by rw [O.Z.valueEqZero_25 (by simp), one_smul, boxEqTop]
  isAsymptotic_digitFiltration L hL := (hG.matrixInProof_207 h hL).2
theorem liftInProof_5 : O.Lift 1 1 (lowDigitExtension G) where
  isBoundedWeight := IsBoundedWeight.const 1
  isCenteredEquivariant := hG.eqvReflInd h
  le := by simpa using hG.eqvReflEqv h
  conePairing_up_eq L hL := by simpa using (hG.matrixIdentity_57 h hL).1
  embed_eq := by rw [O.xLeExp h hG (zModNeZero_2 0), zModEqFinsupp, one_smul]
  isAsymptotic_digitFiltration L hL := (hG.matrixInProof_207 h hL).1
variable {O} {ϱ realInProof_38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)}
theorem Lift.submoduleZModEqZMod (hq : O.Lift ϱ γ q) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    O.embed (q (evenForm a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduceModP a) := by
  obtain ⟨g, rfl⟩ := finrankIdentityEqA ha
  have move : ∀ {x : PrimePowerFiltrationRule W (j + 1)}, Eqv x → O.T.b.smul g (O.embed (x (evenForm (basisVec 0)))) = O.embed (x (evenForm (column g 0))) :=
    fun hx => by rw [O.T.stepEq, subgroupZModEqMatrixZMod, hx.matrixZModEqSubmoduleZMod g (zModNeZero_2 0)]
  rw [← move hq.isCenteredEquivariant.eqv, hq.embed_eq, ← O.actEqMove h hG hq.isBoundedWeight g (zModNeZero_2 0), zModEqFinsupp, G',  G',
    ← move (O.liftInProof_2 h hG).isCenteredEquivariant.eqv, Action.smul, coneIdentity, coneIdentity_2]
  rfl
theorem Lift.finsuppSingle_2 (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (i : ℕ) : AtTopMatrixCondition G g (Finsupp.single i ϱ) (q (evenForm (column g i))) :=
  finsuppSingle_4 h hG g i hq.isCenteredEquivariant.eqv hq.le hq.conePairing_up_eq
theorem Lift.lowIdentity (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') {L} (hL : IsUniformLocal L) :
    conePairing (q L) (q' L) = ϱ * realInProof_38 * (j * windowMass η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  have d := zModNeZero (1 : stableGLModPow p j) 0
  rw [hq.isCenteredEquivariant.eqv.lowIdentity hq'.isCenteredEquivariant.eqv (submoduleZMod_15 d) hL, ← O.matrixIdentity_227 h hG (hq.finsuppSingle_2 h hG 1 0).zModIff (hq'.finsuppSingle_2 h hG 1 0).zModIff,
    hq.submoduleZModEqZMod h hG d, hq'.submoduleZModEqZMod h hG d,
    (O.matrixIdentity_230 h hG (O.subgroupZModEvalIff h hG 1 hq.isBoundedWeight d) (O.subgroupZModEvalIff h hG 1 hq'.isBoundedWeight d) _ _).1,
    O.Z.matrixEqIntegral hq.isBoundedWeight hq'.isBoundedWeight d, O.castGtNeSec h hG]
theorem Lift.distIdentity_11 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : IsUniformLocal L) :
    dist (q L) (q' L) = dist (liftDigitFiltration D η l j ϱ γ L) (liftDigitFiltration D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow,
    hq.lowIdentity h hG hq hL, hq'.lowIdentity h hG hq' hL, hq.lowIdentity h hG hq' hL, matrixEqMeasure h hq.isBoundedWeight hq.isBoundedWeight hL,
    matrixEqMeasure h hq'.isBoundedWeight hq'.isBoundedWeight hL, matrixEqMeasure h hq.isBoundedWeight hq'.isBoundedWeight hL]
theorem Lift.isomorphicImpl (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[logMeasure p] γ') {L} (hL : IsUniformLocal L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.distIdentity_11 h hG hq' hL, ← sq_eq_zero_iff, distEqMeasure hq.isBoundedWeight hq'.isBoundedWeight hL h,
    integralEqZero_5 e]
theorem Lift.mvPolynomialIdentity (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsUniformLocal L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : MixedSampleSpace → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.isCenteredEquivariant.eqv.comp (uniqueApplySymmApply _)
  have d := zModNeZero (1 : stableGLModPow p j) 0
  obtain ⟨σ, rfl⟩ := (submoduleZMod_15 d).conj hL
  refine (eqv σ _ (submoduleZMod_15 d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.isCenteredEquivariant.eqv σ _ (submoduleZMod_15 d)))
  have hβ : digitAt p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (isUnitIffZMod _).1 β.isUnit
  have d' : reduceModP ((β : ZMod (p ^ (j + 1))) • column (1 : stableGLModPow p j) 0) ≠ 0 := by
    rw [zModIdentity_11]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := finrankIdentityEqA d'
  have form : evenForm (column g 0) = β.mulLeft ∘ evenForm (column 1 0) := by rw [hg]; exact mulEqMvPolynomial _ _ _
  have theta : AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single 0 (ϱ : ℝ)) = AddSubmonoidIsFormCondition W evenEmbedding (1 : stableGLModPow p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [heightLeConstantSizeC, heightLeConstantSizeC, form]
    exact congrArg _ (leAntisymmSetoidBoundEq (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (column g 0) = O.G' (column 1 0) := by
    rw [G', form]
    exact congrArg O.embed ((hG.matrixGtIndicatorBase h j.le_succ).2.2.2.1 β _ (submoduleZMod_15 d))
  beta_reduce
  rw [← form]
  refine O.uIdentity_3 h hG ((hq.finsuppSingle_2 h hG g 0).congr h hG theta).zModIff (hq.finsuppSingle_2 h hG 1 0).zModIff ?_
  rw [hq.submoduleZModEqZMod h hG (zModNeZero g 0), hq.submoduleZModEqZMod h hG d, unit, hg, zModIdentity_11, O.Z.smulEqSmulEq hq.isBoundedWeight hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  isBoundedWeight := hq.isBoundedWeight.smul c
  isCenteredEquivariant := ⟨hq.isCenteredEquivariant.eqv.smul c, fun E hE => (hq.isCenteredEquivariant.isCentered E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  conePairing_up_eq L hL := by rw [matrixIdentity_4, hq.conePairing_up_eq L hL, NNReal.coe_mul, mul_assoc]
  embed_eq := by rw [O.huMatrixEq, hq.embed_eq, boxIdentity, mul_smul, O.Z.smulEq hq.isBoundedWeight c (by simp)]
  isAsymptotic_digitFiltration L hL := by rw [starIdentity_5 hq.isBoundedWeight hL, IsAsymptotic, distMeasureIdentity, hq.isAsymptotic_digitFiltration L hL, mul_zero]
private theorem Lift.matrixInProof_149 (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') {L} (hL : IsUniformLocal L) :
    IsAsymptotic (truncEntropySum W (j + 1) L) (q L ⊞₂ q' L) (liftDigitFiltration D η l j (ϱ + realInProof_38) (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.existsIndRangeIdentity
  obtain ⟨topInProof, -, -, comapBoundZeroLeOneLe, -⟩ := matrixSpanRange (D := D) hL hB
  rw [totalDegreeLeA hq.isBoundedWeight hq'.isBoundedWeight hL]
  exact (matrixInProof_107 topInProof (comapBoundZeroLeOneLe _ (exactsConst hq.isBoundedWeight)) (comapBoundZeroLeOneLe _ (exactsConst hq'.isBoundedWeight)) (hq.isAsymptotic_digitFiltration L hL)
    (hq'.isAsymptotic_digitFiltration L hL)).2 (by rw [hq.lowIdentity h hG hq' hL, ← liftDigitFiltration, ← liftDigitFiltration, matrixEqMeasure h hq.isBoundedWeight hq'.isBoundedWeight hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') : O.Lift (ϱ + realInProof_38) (γ + γ') fun E => q E ⊞₂ q' E := by
  have coneAckMembershipNe := hq.isBoundedWeight.add hq'.isBoundedWeight
  have eqv := hq.isCenteredEquivariant.eqv.box hq'.isCenteredEquivariant.eqv
  have topInProof_2 : ∀ L, IsUniformLocal L → IsPolarToInvariants (q L ⊞₂ q' L) := fun L hL => by
    simpa using (IsAsymptotic.zMod_3 hL (by have := h.seven_le; omega) (exactsConst coneAckMembershipNe) (hq.matrixInProof_149 h hG hq' hL)).1 0
  have d := zModNeZero (1 : stableGLModPow p j) 0
  have grImpl : O.embed (q (evenForm (column 1 0)) ⊞₂ q' (evenForm (column 1 0))) =
      (ϱ + realInProof_38) • O.G' (column 1 0) ⊞₂ O.Z.F (γ + γ') (reduceModP (column (1 : stableGLModPow p j) 0)) := by
    rw [O.huMatrixEq_2 h hG (hq.finsuppSingle_2 h hG 1 0).zModIff (hq'.finsuppSingle_2 h hG 1 0).zModIff, hq.submoduleZModEqZMod h hG d, hq'.submoduleZModEqZMod h hG d,
      (O.matrixIdentity_230 h hG (O.subgroupZModEvalIff h hG 1 hq.isBoundedWeight d) (O.subgroupZModEvalIff h hG 1 hq'.isBoundedWeight d) _ _).2,
      O.Z.addIdentity_13 hq.isBoundedWeight hq'.isBoundedWeight d]
  refine ⟨coneAckMembershipNe, ⟨eqv, topInProof_2⟩, fun E E' hE => ?_, fun L hL => ?_, zModEqFinsupp (p := p) (j := j) 0 ▸ grImpl,
    fun L hL => hq.matrixInProof_149 h hG hq' hL⟩
  ·
    have split : ∀ L, IsUniformLocal (pairVariables L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + realInProof_38) • entropyFiltration W E' =
        (q L ⊞₂ ϱ • entropyFiltration W E') ⊞₂ (q' L ⊞₂ realInProof_38 • entropyFiltration W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, IsFixedByStabilizer E' (c • entropyFiltration W E') := fun c => (submoduleMatrixIsClosed E').1.smul c _ (submoduleMatrix_3 hL.snd.1)
      rw [(distIdentity_2 hL.pEqZero (hq.isCenteredEquivariant.isCentered L hL.computableGt) (hq'.isCenteredEquivariant.isCentered L hL.computableGt) (topInProof_2 L hL.computableGt) (hq.isCenteredEquivariant.eqv.aevalEqU hL.computableGt)
        (hq'.isCenteredEquivariant.eqv.aevalEqU hL.computableGt) (fix ϱ) (fix realInProof_38)).2.2, addIdentity_5]
    exact (split _ (hE.addGt id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.finsuppSingle_2 h hG 1 0).box h hG (hq'.finsuppSingle_2 h hG 1 0)).zModIff
    have prod := (O.matrixIdentity_230 h hG (O.subgroupZModEvalIff h hG 1 coneAckMembershipNe d) (O.evalIffSmul_7 h hG 1).zero (ϱ + realInProof_38) 1).1
    rw [eqv.lowIdentity (O.liftInProof_2 h hG).isCenteredEquivariant.eqv (submoduleZMod_15 d) hL, ← O.matrixIdentity_227 h hG mem (finsuppGeSubmoduleZMod h hG 1 0).zModIff, grImpl]
    simpa using prod
theorem existsLift_2 {hZeroGe_2 : ℕ → ℝ → ℝ≥0} {qs : ℕ → PrimePowerFiltrationRule W (j + 1)} (hq : ∀ n, O.Lift ϱ (hZeroGe_2 n) (qs n))
    (hγ : IsBoundedWeight p γ) (e : Tendsto (fun n => ∫ μ, ((hZeroGe_2 n μ : ℝ) - γ μ) ^ 2 ∂logMeasure p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have degreesLeUniv : ∀ L, IsUniformLocal L → Tendsto (fun n => liftDigitFiltration D η l j ϱ (hZeroGe_2 n) L) atTop (𝓝 (liftDigitFiltration D η l j ϱ γ L)) :=
    fun L hL => tendstoAtTop_12 e fun n => distEqMeasure (hq n).isBoundedWeight hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : PrimePowerFiltrationRule W (j + 1), ∀ L, IsUniformLocal L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (degreesLeUniv L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).distIdentity_11 h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).isCenteredEquivariant.eqv g E hE] using lim _ (hE.locInProof g)
  · exact isClosedMatrixCondition_2.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).isCenteredEquivariant.isCentered E hE)
  · refine tendsto_nhds_unique (tendstoGeDist (lim _ (hE.addGt id).computableGt) tendsto_const_nhds) ?_
    exact (tendstoGeDist (lim E hE.computableGt) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (tendstoGtLim (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).conePairing_up_eq L hL).symm
  · refine tendsto_nhds_unique (((lipschitzWithInProof_3 O.T.embed).continuous.tendsto _).comp (lim _ (submoduleZModSubmoduleSubfield 0))) ?_
    refine (tendstoGeDist tendsto_const_nhds (tendstoAtTop_12 e fun n => ?_)).congr fun n => (hq n).embed_eq.symm
    rw [O.Z.distEqIntegral_3 (hq n).isBoundedWeight hγ (by simp), O.castGtNeSec h hG]
  · exact leAntisymmGeOfTendsto (lim L hL) (degreesLeUniv L hL) fun n => (hq n).isAsymptotic_digitFiltration L hL
theorem Lift.eNNRealLeMetric (hq : O.Lift ϱ γ q) {L} (hL : IsUniformLocal L) :
    conePairing (entropyFiltration W L) (q L) = ϱ * (j * windowMass η) + ∫ μ, (γ μ : ℝ) ∂logMeasure p := by
  have d := zModNeZero (1 : stableGLModPow p j) 0
  have up := hG.matrixGtIndicatorBase h j.le_succ
  have is := submoduleZModFinrankIdentity_2 (1 : stableGLModPow p j) 0
  have low : ∀ u ∈ subInProof_15 G 1, ϱ * conePairing u (G.up (j + 1) (evenForm (column 1 0))) +
      conePairing (O.embed u) (O.Z.F γ (reduceModP (column (1 : stableGLModPow p j) 0))) ≤ conePairing u (q (evenForm (column 1 0))) := fun u hu => by
    rw [← O.matrixIdentity_227 h hG hu (hq.finsuppSingle_2 h hG 1 0).zModIff, ← O.matrixIdentity_227 h hG hu (finsuppGeSubmoduleZMod h hG 1 0).zModIff, hq.submoduleZModEqZMod h hG d,
      ← matrixIdentity_2]
    exact matrixBound _ _ _
  have top := low _ (finsuppGeSubmoduleZMod_2 h hG 1 0).zModIff
  have neg := low _ (finsuppIdentity_8 (W := W) (1 : stableGLModPow p j) 0 ▸ (monoOffPar h hG 1 _).zModIff)
  have topInProof := (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) 0).topInProof (W := W)
  have comapBoundZeroLeOneLe := (topInProof.sEqStep _).1 (FamElimInrDepNilData.topInProof_3 ((up.1.eqv.aevalEqU (submoduleZMod_15 d)).on is.ge))
  have le := topInProof.matrixNonpos (q (evenForm (column 1 0)))
  obtain ⟨m₁, m₂⟩ := O.eNNRealLeMetric h hG hq.isBoundedWeight 1 0 0
  have mG := up.2.2.2.2.1 _ (submoduleZMod_15 d)
  rw [ite_eq_left rfl, O.castGtNeSec h hG] at m₁ m₂
  rw [is.top] at m₁ comapBoundZeroLeOneLe le
  rw [matrixIdentity (G.up _ _), matrixIdentity (G.up _ _), mG] at comapBoundZeroLeOneLe
  rw [matrixIdentity (q _), matrixIdentity (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right comapBoundZeroLeOneLe] at neg
  rw [eqvSubmodule.lowIdentity hq.isCenteredEquivariant.eqv (submoduleZMod_15 d) hL]
  linarith
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry
