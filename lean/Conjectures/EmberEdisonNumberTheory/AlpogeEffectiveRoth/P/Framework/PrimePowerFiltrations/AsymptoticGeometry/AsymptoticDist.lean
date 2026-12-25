module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.OfApply
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.BoxHxEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.MeasureIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.SubalgebraEndTopIntIdemData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def asymptoticDist (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)
def IsAsymptotic (Ξ x y : M.F) : Prop := asymptoticDist Ξ x y = 0
def differenceMeasure (x y : M.F) : Measure ℝ := (L2Filtration.jointRankMeasure x y).map fun q => q.1 - q.2

theorem distIdentity_6 (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := FiniteMassSubmoduleSystem.distIdentity_62 h t
private theorem matrixIdentity_1121 {N : FiniteMassSubmoduleSystem.{0} K} {d : FiniteMassSubmoduleSystem.LaxHom M N} {u u' : M.F}
    (e : dist (d.mapFiltration u) (d.mapFiltration u') = dist u u') : conePairing (d.mapFiltration u) (d.mapFiltration u') = conePairing u u' := by
  rw [conePairing, conePairing, e, d.matrixIdentityEq_3, d.matrixIdentityEq_3]
private theorem matrixIdentity_1274 {N : FiniteMassSubmoduleSystem.{0} K} {d : FiniteMassSubmoduleSystem.LaxHom M N} {V : M.F} {V' : N.F} (grImpl : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d V V')
    (u u' : M.F) (t : ℝ≥0) : conePairing (d.mapFiltration u) (d.mapFiltration (u' ⊞₂ t • V)) = conePairing (d.mapFiltration u) (d.mapFiltration u') + t * conePairing u V := by
  rw [grImpl.matrixIdentityLowIdentityEq, grImpl.topInProof.matrixIdentity_151 (grImpl.comapBound u') (grImpl.comapBound u), grImpl.lowIdentity]
private theorem matrixBound_59 (u V : M.F) (s : ℝ≥0) : conePairing (u ⊞₂ s • V) V = conePairing u V + s * radius V ^ 2 := by
  obtain ⟨N, d, V', grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M V
  rw [← grImpl.lowIdentity, matrixIdentity, matrixIdentity_1274 grImpl, matrixIdentity, grImpl.lowIdentity, matrixEqPow]
private theorem matrixIdentity_1315 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    conePairing (u ⊞₂ s • V) (u' ⊞₂ t • V) = conePairing u u' + t * conePairing u V + s * conePairing u' V + s * t * radius V ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, d, V', grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M V
    refine (d.matrixNonpos _ _).trans_eq ?_
    rw [matrixIdentity_1274 grImpl, matrixIdentity, matrixIdentity_1274 grImpl, matrixIdentity, matrixIdentity_1121 (grImpl.distIdentity_6 h), matrixBound_59]
    ring
  · refine le_of_eq_of_le ?_ (CastLEProdNonnegTheory.matrixBound_24 u (s • V) u' (t • V))
    rw [matrixIdentity_2, matrixIdentity_4, matrixIdentity_9, matrixEqPow, matrixIdentity V u']
    ring
theorem addIdentity_130 (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have sq : radius ((u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V)) ^ 2 = radius ((u ⊞₂ u') ⊞₂ (s + t) • V) ^ 2 := by
    simp only [powEqMatrix, matrixIdentity_1315 h, matrixIdentity_2, valuationIdentity_3, matrixIdentity _ V, h, NNReal.coe_add]
    ring
  refine (wIdentity ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 sq).ge ?_).symm
  have h₁ := CastLEProdNonnegTheory.matrixBound_24 (u ⊞₂ u') ((s + t) • V) u (s • V)
  have h₂ := CastLEProdNonnegTheory.matrixBound_24 (u ⊞₂ u') ((s + t) • V) u' (t • V)
  have h₃ := matrixBound u u u'
  have h₄ := matrixBound u' u u'
  rw [matrixEqPow, matrixIdentity _ (_ ⊞₂ _)] at h₃ h₄
  rw [matrixIdentity u' u] at h₄
  rw [sq]
  simp only [powEqMatrix, matrixIdentity_2, matrixIdentity_4, matrixEqPow, valuationIdentity_3, matrixIdentity _ V, h, NNReal.coe_add] at h₁ h₂ ⊢
  linarith
theorem measureIdentity_17 (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    differenceMeasure (u ⊞₂ V) (u' ⊞₂ V) = differenceMeasure u u' := by
  obtain ⟨N, d, V', grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M V
  have law : ∀ x y : M.F, dist (d.mapFiltration x) (d.mapFiltration y) = dist x y → L2Filtration.jointRankMeasure x y = L2Filtration.jointRankMeasure (d.mapFiltration x) (d.mapFiltration y) :=
    fun x y e => (L2Filtration.distEq _ _ _ (matrixIdentity_1121 e).le).symm
  have box : ∀ x, d.mapFiltration (x ⊞₂ V) = d.mapFiltration x ⊞₂ d.mapFiltration V := fun x => d.continuousContinuousEq (grImpl.lowIdentity x)
  have e : dist (d.mapFiltration (u ⊞₂ V)) (d.mapFiltration (u' ⊞₂ V)) = dist (u ⊞₂ V) (u' ⊞₂ V) := by
    rw [box, box, grImpl.topInProof.distBound (grImpl.comapBound u) (grImpl.comapBound u'), grImpl.distIdentity_6 h, ← distIdentity_6 V u u' h 1, one_smul]
  rw [differenceMeasure, differenceMeasure, law _ _ e, law _ _ (grImpl.distIdentity_6 h), box, box]
  exact CastLEProdNonnegTheory.measureIdentity_24 grImpl.topInProof (grImpl.comapBound u) (grImpl.comapBound u')
theorem addIdentity_28 (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  L2Filtration.addIdentity_144 x V s t
theorem distIdentity_39 {𝒦 setInProof_5 : Set M.F} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (midInProof_3 : SmulBoxSpanDisjointUnionRightData setInProof_5) (h : ∀ x ∈ 𝒦, ∀ y ∈ setInProof_5, conePairing x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨CastLEProdNonnegTheory.distIdentity_69 spanInProof_19 midInProof_3 h hx hx' hy hy', CastLEProdNonnegTheory.matrixIdentity_301 spanInProof_19 midInProof_3 h hx hx' hy hy', CastLEProdNonnegTheory.boxHxEq spanInProof_19 midInProof_3 h hx hx' hy hy'⟩
private theorem matrixIdentity_1056 (x x' : M.F) (a c : ℝ≥0) :
    conePairing x' (a • x ⊞₂ c • x) = conePairing x' (a • x) + conePairing x' (c • x) := by
  simp only [addIdentity_5, matrixIdentity_2, NNReal.coe_add, add_mul]
private theorem addIdentity_961 (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [addIdentity_130 x' _ _ (matrixIdentity_1056 x x' a c), addIdentity_5]
theorem smulBoxIdentityGe (x x' : M.F) : SmulBoxMatrixInfixlData {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} where
  zero := ⟨0, 0, by simp⟩
  smul := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [boxIdentity, mul_smul, mul_smul]⟩
  box := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, addIdentity_961 x x' a b c d⟩
  add := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [addIdentity_961, matrixIdentity_1315 (matrixIdentity_1056 x x' _ _), matrixIdentity_4, matrixIdentity_2, NNReal.coe_add]
    ring
theorem matrixEqZero_58 {u x x' : M.F} (h : conePairing u x = 0) (h' : conePairing u x' = 0) (h'' : conePairing u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) :
    conePairing u (a • x ⊞₂ b • x') = 0 := by
  have nonneg : ∀ c d : ℝ≥0, 0 ≤ conePairing u (c • x ⊞₂ d • x') := fun c d => by
    simpa [matrixIdentity_2, h, h'] using matrixBound u (c • x) (d • x')
  have sum := matrixBound u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [addIdentity_961, add_comm b a, ← boxIdentity, matrixIdentity_2] at sum
  linarith [nonneg a b, nonneg b a, mul_nonpos_of_nonneg_of_nonpos (a + b).coe_nonneg h'']

theorem distIdentity_28 {N : FiniteMassSubmoduleSystem.{0} K} {d : FiniteMassSubmoduleSystem.LaxHom M N} {Ξ : M.F} {hyInProof_2 : N.F} (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d Ξ hyInProof_2) (x y : M.F) :
    asymptoticDist Ξ x y = dist (d.mapFiltration x) (d.mapFiltration y) := (h.distIdentity_59 x y).symm
private theorem distMeasureLeDist_2 (Ξ x y : M.F) (t : ℝ≥0) : asymptoticDist Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t
theorem tendstoGeDist_2 (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (asymptoticDist Ξ x y)) :=
  tendsto_atTop_ciInf (antitoneGeDist Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
theorem distMeasureNonneg (Ξ x y : M.F) : 0 ≤ asymptoticDist Ξ x y := le_ciInf fun _ => dist_nonneg
theorem distMeasureLeDist (Ξ x y : M.F) : asymptoticDist Ξ x y ≤ dist x y := by simpa using distMeasureLeDist_2 Ξ x y 0
theorem distMeasureIdentity_2 (Ξ x y : M.F) : asymptoticDist Ξ x y = asymptoticDist Ξ y x := iInf_congr fun _ => dist_comm _ _
theorem distMeasureBound (Ξ x y z : M.F) : asymptoticDist Ξ x z ≤ asymptoticDist Ξ x y + asymptoticDist Ξ y z := by
  obtain ⟨N, d, hyInProof_2, grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  simp only [distIdentity_28 grImpl, dist_triangle]
theorem distMeasureIdentity (Ξ x y : M.F) (c : ℝ≥0) : asymptoticDist Ξ (c • x) (c • y) = c * asymptoticDist Ξ x y := by
  obtain ⟨N, d, hyInProof_2, grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  simp only [distIdentity_28 grImpl, d.continuousContinuousEq_2, RadialMetricAction.distIdentity]
theorem leAntisymmTransEq_2 {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : IsAsymptotic Ξ x y :=
  le_antisymm ((distMeasureLeDist_2 Ξ x y t).trans_eq (dist_eq_zero.2 h)) (distMeasureNonneg Ξ x y)
private theorem iffDistIdentityDistEqZero {N : FiniteMassSubmoduleSystem.{0} K} {d : FiniteMassSubmoduleSystem.LaxHom M N} {Ξ : M.F} {hyInProof_2 : N.F} (grImpl : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d Ξ hyInProof_2)
    {x y : M.F} : IsAsymptotic Ξ x y ↔ d.mapFiltration x = d.mapFiltration y := by rw [IsAsymptotic, distIdentity_28 grImpl, dist_eq_zero]
theorem IsAsymptotic.castGtNeSec {Ξ x y : M.F} (h : IsAsymptotic Ξ x y) : x.rankMeasure = y.rankMeasure ∧ radius x = radius y ∧ conePairing Ξ x = conePairing Ξ y := by
  obtain ⟨N, d, hyInProof_2, grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  have e := (iffDistIdentityDistEqZero grImpl).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.matrixEq_2, e, d.matrixEq_2]
  · rw [← d.matrixIdentityEq_3, e, d.matrixIdentityEq_3]
  · rw [matrixIdentity, ← grImpl.lowIdentity, e, grImpl.lowIdentity, matrixIdentity]
theorem iffDistMeasureHy {x y : M.F} : IsAsymptotic 0 x y ↔ x = y := by simp [IsAsymptotic, asymptoticDist]
section finrankIdentityLowRange
variable {Ξ hyInProof_2 : M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2)
include powerSeriesCoeff_13
theorem distMeasureEqDist {y y' : M.F} (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (hy' : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y') : asymptoticDist Ξ y y' = dist y y' := by
  simp only [asymptoticDist, (powerSeriesCoeff_13.smul _).distBound (powerSeriesCoeff_13.smulStepCondition hy _) (powerSeriesCoeff_13.smulStepCondition hy' _), ciInf_const]
private theorem matrixIdentity_1321 {N : FiniteMassSubmoduleSystem.{0} K} {d : FiniteMassSubmoduleSystem.LaxHom M N} {V' : N.F} (grImpl : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d Ξ V') {y y' : M.F}
    (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (hy' : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y') : conePairing (d.mapFiltration y) (d.mapFiltration y') = conePairing y y' :=
  matrixIdentity_1121 ((distIdentity_28 grImpl y y').symm.trans (distMeasureEqDist powerSeriesCoeff_13 hy hy'))
theorem matrixBound_28 {x y u : M.F} (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (hu : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 u) :
    conePairing x u ≤ conePairing y u + asymptoticDist Ξ x y * radius u := by
  obtain ⟨N, d, V', grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  have evalBoundInProof := matrixLeDist (d.mapFiltration u) (d.mapFiltration x) (d.mapFiltration y)
  rw [matrixIdentity_1321 powerSeriesCoeff_13 grImpl hu hy, d.matrixIdentityEq_3, ← distIdentity_28 grImpl, matrixIdentity u y] at evalBoundInProof
  linarith [d.matrixNonpos u x, matrixIdentity u x]
theorem matrixInProof_107 {x x' y y' : M.F} (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (hy' : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y') (h : IsAsymptotic Ξ x y) (h' : IsAsymptotic Ξ x' y') :
    conePairing x x' ≤ conePairing y y' ∧ (conePairing y y' ≤ conePairing x x' → IsAsymptotic Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V', grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  rw [iffDistIdentityDistEqZero grImpl] at h h' ⊢
  have comapBoundZeroLeOneLe := matrixIdentity_1321 powerSeriesCoeff_13 grImpl hy hy'
  have e : conePairing (d.mapFiltration x) (d.mapFiltration x') = conePairing y y' := by rw [h, h', comapBoundZeroLeOneLe]
  refine ⟨(d.matrixNonpos x x').trans_eq e, fun le => ?_⟩
  rw [d.continuousContinuousEq (le_antisymm (e.trans_le le) (d.matrixNonpos x x')), d.continuousContinuousEq comapBoundZeroLeOneLe, h, h']
theorem grpOverBound_2 {x y : ℕ → M.F} (hy : ∀ i, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (y i)) (h : ∀ i, IsAsymptotic Ξ (x i) (y i)) (N : ℕ) :
    radius (grpOver x N) ^ 2 + asymptoticDist Ξ (grpOver x N) (grpOver y N) ^ 2 ≤ radius (grpOver y N) ^ 2 := by
  obtain ⟨N', d, V', grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  have e : ∀ i, d.mapFiltration (x i) = d.mapFiltration (y i) := fun i => (iffDistIdentityDistEqZero grImpl).1 (h i)
  have map : d.mapFiltration (grpOver y N) = grpOver (fun i => d.mapFiltration (y i)) N :=
    grpOverIdentity_6 powerSeriesCoeff_13.smulStepCondition_2 (fun u hu u' hu' => (distIdentity_28 grImpl u u').symm.trans (distMeasureEqDist powerSeriesCoeff_13 hu hu')) hy N
  have pos : (0 : ℝ) < N + 1 := by positivity
  have var := distBound_36 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.mapFiltration (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.mapFiltration (grpOver x N))
  have evalBoundInProof : ∑ i ∈ Finset.range (N + 1), dist (d.mapFiltration (grpOver x N)) (d.mapFiltration (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (grpOver x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← distIdentity_28 grImpl]
    exact pow_le_pow_left₀ (distMeasureNonneg _ _ _) (distMeasureLeDist _ _ _) 2
  have hx := (grpOverMembership x N).2.1
  have hy' := (grpOverMembership (fun i => d.mapFiltration (y i)) N).2.1
  simp only [← e, d.matrixIdentityEq_3] at hy'
  simp only [e] at hy'
  rw [← grpOver, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hy', ← map, ← distIdentity_28 grImpl,
    d.matrixIdentityEq_3] at var
  linarith [div_le_div_of_nonneg_right evalBoundInProof pos.le]
end finrankIdentityLowRange
theorem leAntisymmLeOfLeOfEq {Ξ V V₁ V₂ x x' : M.F} (h : IsAsymptotic Ξ x x') (o₁ : L2Filtration.IsOpposite V V₁) (o₂ : L2Filtration.IsOpposite V V₂)
    (k₁ : L2Filtration.PairingsCancelOnSteps V V₁ x) (k₁' : L2Filtration.PairingsCancelOnSteps V V₁ Ξ) (k₂ : L2Filtration.PairingsCancelOnSteps V V₂ x') (k₂' : L2Filtration.PairingsCancelOnSteps V V₂ Ξ) :
    IsAsymptotic (Ξ ⊞₂ V) x x' := by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (distMeasureLeDist_2 _ x x' t).trans ?_) h) (distMeasureNonneg _ _ _)
  rw [boxIdentity, ← (o₁.smul t).elimShiftEq (o₁.smulStepCondition k₁ t) (o₁.smulStepCondition (o₁.smulStep k₁' t) t),
    ← (o₂.smul t).elimShiftEq (o₂.smulStepCondition k₂ t) (o₂.smulStepCondition (o₂.smulStep k₂' t) t)]
  simpa using distBound (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem submoduleSystemSub_7 {a b b' : M.F} (h : L2Filtration.IsOpposite a b) (h' : L2Filtration.IsOpposite a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, L2Filtration.PairingsCancelOnSteps a b (x i) ∧ L2Filtration.PairingsCancelOnSteps a b' (x i))
    (hy : ∀ k, L2Filtration.PairingsCancelOnSteps a b (y k) ∧ L2Filtration.PairingsCancelOnSteps a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleSystem.Sub.columnImage (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    FiniteMassSubmoduleSystem.rank (M := M) ((⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleSystem.Sub.columnImage (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  CastLEProdNonnegTheory.submoduleSystemSub_7 h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end ArithmeticProofFramework.ResidueGeometry
