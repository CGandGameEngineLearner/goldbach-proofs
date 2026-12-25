module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.SupUnivEqISupInfUnivEqIInf
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
open RadialMetricAction
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{0} K} {M' : FiniteMassSubmoduleSystem.{0} K}
  {U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M M'} {C : ℝ}

theorem stepIff_3 {x : ∀ i, (M i).F} {y : M'.F} :
    StepIciData U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.idealInclusion fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => SubmoduleSystem.submoduleSystemProductSubmodules fun i => (x i).step b) fun _ _ => SubmoduleSystem.iffInlIffSubmoduleSystem, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => SubmoduleSystem.submoduleSystemProductSubmodules (M := fun i => (M i).toSubmoduleSystem) fun i => (x i).step b :=
    funext fun b => SubmoduleSystem.Sub.ext fun w => (hA b w).trans SubmoduleSystem.iffInlIffSubmoduleSystem.symm
  exact h a

theorem StepIciData.isomorphicImpl {x : ∀ i, (M i).F} {y y' : M'.F} (h : StepIciData U x y) (h' : StepIciData U x y') : y = y' :=
  L2Filtration.ext (funext fun a => (stepIff_3.1 h a).trans (stepIff_3.1 h' a).symm)

theorem ofForallLamIdentity {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).LowStepFtopData R) : FilterDistCondition 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).lamIdentity_2, dist_self]; exact hε.le⟩

theorem filterBound_2 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, FilterDistCondition 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).truncate A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [L2Filtration.distBound_80 (x j i) (Finset.le_sup (f := A) hj)]

theorem FilterDistCondition.evalEqZero {x y : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε := by
  obtain ⟨A, hA⟩ := filterBound_2 Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem FilterDistCondition.filterLeB (hC : ∀ i, (M i).mass ≤ C) {x : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), radius (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).truncate A) _).trans (add_le_add hi ?_)⟩
  exact ((L2Filtration.lowIteEqLeft (x i) A).mulBoundInProof_97 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem FilterDistCondition.existsIntMeasurable (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M M') (hC : ∀ i, (M i).mass ≤ C) {x : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) :
    ∃ y, StepIciData U x y := by
  obtain ⟨lim, h⟩ := (U.subInProof_110 hC).filterEqLim C hC
  exact ⟨lim x, stepIff_3.2 (h x x (hx.evalEqZero hx)).2.2⟩

theorem StepIciData.tendstoGtLim (hC : ∀ i, (M i).mass ≤ C) {x x' : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) (hx' : FilterDistCondition 𝒰 x')
    {y y' : M'.F} (h : StepIciData U x y) (h' : StepIciData U x' y') :
    Tendsto (fun i => conePairing (x i) (x' i)) 𝒰 (𝓝 (conePairing y y')) := by
  obtain ⟨lim, hlim⟩ := (U.subInProof_110 hC).filterEqLim C hC
  rw [h.isomorphicImpl (stepIff_3.2 (hlim x x (hx.evalEqZero hx)).2.2), h'.isomorphicImpl (stepIff_3.2 (hlim x' x' (hx'.evalEqZero hx')).2.2),
    (hlim x x' (hx.evalEqZero hx')).1]
  obtain ⟨B, hB⟩ := hx.filterLeB hC
  obtain ⟨B', hB'⟩ := hx'.filterLeB hC
  refine tendstoTendstoGt 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (matrixLeMul _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (valueNonneg _) ((valueNonneg _).trans hi.1)

theorem StepIciData.filterLeDist (hC : ∀ i, (M i).mass ≤ C) {x x' : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) (hx' : FilterDistCondition 𝒰 x')
    {y y' : M'.F} (h : StepIciData U x y) (h' : StepIciData U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.tendstoGtLim hC hx hx h).add (h'.tendstoGtLim hC hx' hx' h')).sub
    ((h.tendstoGtLim hC hx hx' h').const_mul 2)).sqrt
  simp only [matrixEqPow, ← integrableOnEqIoi, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem StepIciData.smul {x : ∀ i, (M i).F} {y : M'.F} (h : StepIciData U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    StepIciData U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine stepIff_3.2 fun a => ?_
  simp only [L2Filtration.stepBoundInProof hc]
  rw [stepIff_3.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem stepIff_2 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.idealInclusion fun i => (x i).step a) = y.step a) :
    StepIciData U x y := stepIff_3.2 fun a => by simpa only [h] using y.left a

theorem StepIciData.idealInclusionEqIio {x : ∀ i, (M i).F} {y : M'.F} (h : StepIciData U x y) {R : ℕ} (hx : ∀ i, IsIntegerStepWithin (x i) R) (a : ℝ) :
    (U.idealInclusion fun i => (x i).step a) = y.step a := by
  rw [stepIff_3.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.monotoneIdealInclusion fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.monotoneIdealInclusion fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem StepIciData.mulGeValuation {x : ∀ i, (M i).F} {y : M'.F} (h : StepIciData U x y) {R : ℕ} (hx : ∀ i, IsIntegerStepWithin (x i) R) :
    IsIntegerStepWithin y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.idealInclusionEqIio hx, ← h.idealInclusionEqIio hx]
    exact congrArg U.idealInclusion (funext fun i => (hx i).1 a)
  · rw [← h.idealInclusionEqIio hx, ← U.idealInclusionEqTop]
    exact congrArg U.idealInclusion (funext fun i => (hx i).2.1)
  · rw [← h.idealInclusionEqIio hx, ← U.clsEqBot]
    exact congrArg U.idealInclusion (funext fun i => (hx i).2.2)

section CMFieldPropertiesImpl
variable {k : ℕ} {D : ∀ i, Data (M i) k} {D' : Data M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.idealInclusion fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem idealInclusionIdentity_28 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.idealInclusion fun i => piSubspace fun j => A j i) = piSubspace fun j => U.idealInclusion (A j) := by
  simp only [piSubspace, U.idealInclusionIdentity_15]
  exact iInf_congr fun j => U.idealInclusionIdentity_6 _ (A j)

include hg hR hz
theorem idealInclusionIdentity_26 (e : ℕ) : (U.idealInclusion fun i => (D i).sections e) = D'.sections e := by
  simp only [Data.sections, hg, hR, U.idealInclusionIdentity_15, U.idealInclusionIdentity_4, idealInclusionIdentity_28, hz]
theorem idealInclusionIdentity_24 (e e' : ℕ) : (U.idealInclusion fun i => (D i).generatedSections e e') = D'.generatedSections e e' := by
  simp only [Data.generatedSections, U.idealInclusionIdentity_16, U.idealInclusionIdentity_4, idealInclusionIdentity_26 hg hR hz]
theorem idealInclusionIdentity_27 (e e' : ℕ) : (U.idealInclusion fun i => (D i).saturatedHullFamily e e') = D'.saturatedHullFamily e e' := by
  have key : ∀ i, (D i).saturatedHullFamily e e' = ((D i).generatedSections (min e (2 * D'.sumR + 1)) (e' + 2 * D'.sumR)).comap
      (polyMulMatrix D'.vanishingPoly e' (e' + 2 * D'.sumR)) := fun i => by
    have h₁ : (D i).sumR = D'.sumR := by rw [Data.sumR, hR, Data.sumR]
    have h₂ : (D i).vanishingPoly = D'.vanishingPoly := by rw [Data.vanishingPoly, hg, hR, Data.vanishingPoly]
    rw [Data.saturatedHullFamily, h₂, h₁]
  simp only [key, U.idealInclusionIdentity_6, idealInclusionIdentity_24 hg hR hz]
  rfl
theorem idealInclusionEqStep [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.idealInclusion fun i => ((D i).saturatedFiltration.fiber p).step a) = (D'.saturatedFiltration.fiber p).step a := by
  have idx : ∀ i, (D i).sectionCoeffCountAt a = D'.sectionCoeffCountAt a := fun i => by rw [Data.sectionCoeffCountAt, Data.sumR, hR, Data.sectionCoeffCountAt, Data.sumR]
  simp only [Data.stepIdentity_4, idx, Data.isSaturatedIdentity _ _ hp, U.idealInclusionIdentity_4, idealInclusionIdentity_27 hg hR hz]
end CMFieldPropertiesImpl

end ArithmeticProofFramework.BinaryForms
