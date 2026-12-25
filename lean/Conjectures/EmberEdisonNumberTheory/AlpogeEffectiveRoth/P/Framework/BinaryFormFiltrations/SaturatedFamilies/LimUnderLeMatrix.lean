module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.BotValBotGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section PadicValIntPureTheory
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 limInProof_3 : SaturatedFamily M) (c c' : SaturatedFiltration M)
include hg
variable [Infinite K]
omit hg in
theorem SaturatedFiltration.tendstoGtMatrix_7 :
    Tendsto (fun s : OnePoint K => conePairing (c.fiber (homogeneousCoords s)) (c'.fiber (homogeneousCoords s))) cofinite (𝓝 (c.limUnderCofinite c')) :=
  c.matrixLimUnderEqEq c' ▸ c.tendstoGtMatrix_5 c'
omit hg in
theorem SaturatedFiltration.matrixBound_73 {p : K × K} (hp : p ≠ 0) : c.limUnderCofinite c' ≤ conePairing (c.fiber p) (c'.fiber p) := by
  rw [c.matrixLimUnderEqEq, ← one_mul (c.valEq c')]
  exact (oneMulGt hp).mulLeMatrix_3 (fun _ => rfl) fun _ => rfl
omit hg in
theorem SaturatedFiltration.powIdentity_8 {p : K × K} (hp : p ≠ 0) : c.limUnderCofinite c = radius (c.fiber p) ^ 2 := by
  rw [c.matrixLimUnderEqEq, ← one_mul (c.valEq c)]
  exact (oneMulGt hp).mulEqPow_7 fun _ => rfl
theorem SaturatedFiltration.mulLeMatrix_7 (q : ℕ) : q * c.limUnderCofinite c' ≤ conePairing (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q) :=
  c.matrixLimUnderEqEq c' ▸ (constIdentityMulIdentityGt hg q).mulLeMatrix_3 (fun _ => rfl) fun _ => rfl
theorem SaturatedFiltration.powEqMul_10 (q : ℕ) : radius (c.supportMemIdeal g hg q) ^ 2 = q * c.limUnderCofinite c :=
  c.matrixLimUnderEqEq c ▸ ((constIdentityMulIdentityGt hg q).mulEqPow_7 fun _ => rfl).symm
private theorem SaturatedFiltration.mulIdentity_662 (q : ℕ) : radius (c.supportMemIdeal g hg q) = √q * √(c.limUnderCofinite c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.powEqMul_10 hg, Real.sqrt_sq (valueNonneg _)]
private theorem SaturatedFiltration.distLeMul_61 (q : ℕ) : dist (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q) ≤ √q * c.matrixStep c' := by
  rw [SaturatedFiltration.matrixStep, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [integrableOnEqIoi, c.powEqMul_10 hg, c'.powEqMul_10 hg]
  linarith [SaturatedFiltration.mulLeMatrix_7 hg c c' q]
omit hg in
theorem SaturatedFiltration.tendstoGtMatrix_15 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r) := c.tendstoGtMatrix_10 z
theorem SaturatedFiltration.addBound_8 (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (rangeStep_10.aLeB_12 (rangeStep_10.tendstoGtAtTop_17 r) (c.tendstoGtAtTop_33 hg z _) fun q => ?_)
  have := matrixBound (c.supportMemIdeal g hg q) (subInProof_25 z q) (subInProof_42 fun _ => z')
  rw [SaturatedFiltration.botValBotGt, distDistIdentityGt, matrixIdentity, matrixIdentity (subInProof_25 z q)]
  linarith [c.mulLeMatrix_5 hg hr q]
set_option linter.unusedSectionVars false in
theorem SaturatedFiltration.matrixBound_3 (z : M.F) : c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) := by
  have hp : onePointMatrix g ≠ 0 := fun h => hg (by
    rw [onePointMatrix, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (SaturatedFamily.const S).isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement ((SaturatedFamily.const S).fiber (onePointMatrix g))) z := fun S => by
    rw [SaturatedFamily.constEqMatrix_2 hg, SaturatedFamily.constEqS]
  have bot : conePairing (L2Filtration.ofLatticeElement ((SaturatedFamily.const ⊥).fiber (onePointMatrix g))) z = 0 := by rw [SaturatedFamily.constEqS, L2Filtration.botEqZero, matrixEqZero_2]
  rw [c.integralCongrAeFilterUpwardsEq (by rw [SaturatedFamily.constEqMatrix_2 hg, L2Filtration.topIdentity_3]), matrixIdentity,
    (oneMulGt hp).matrixIdentity_270 (c := c) (fun _ => rfl)]
  exact c.integralMonoTopLe ((const _).trans bot) bot (const _) fun a => (c.step a).matrixBound_3 hg z
theorem SaturatedFiltration.subLeDist_7 (z z' : M.F) :
    (c.isIntegralToSubring g z - c.isIntegralToSubring g z') - (c'.isIntegralToSubring g z - c'.isIntegralToSubring g z') ≤ dist z z' * c.matrixStep c' := by
  refine rangeStep_10.aLeB_12 (u := fun q => c.botValBotGt hg z' z q - c'.botValBotGt hg z' z q) ?_ (rangeStep_10.tendstoGtAtTop_17 _) fun q => ?_
  · simpa only [sub_div] using (c.tendstoGtAtTop_33 hg z' z).sub (c'.tendstoGtAtTop_33 hg z' z)
  have := (matrixLeDist_3 (subInProof_25 z q) (subInProof_25 z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (SaturatedFiltration.distLeMul_61 hg c c' q) dist_nonneg)
  rw [distIdentity_40, rangeStep_10.mulIdentity_361] at this
  rw [SaturatedFiltration.botValBotGt, SaturatedFiltration.botValBotGt]
  linarith
theorem SaturatedFiltration.subLeDist (z z' : M.F) : c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) := by
  refine rangeStep_10.aLeB_12 (c.tendstoGtAtTop_33 hg z' z) (rangeStep_10.tendstoGtAtTop_17 _) fun q => ?_
  rw [SaturatedFiltration.botValBotGt, matrixIdentity, matrixIdentity (subInProof_25 z' q), ← rangeStep_10.mulIdentity_361, ← distIdentity_40, ← c.mulIdentity_662 hg, mul_comm]
  exact matrixLeDist _ _ _
set_option linter.unusedSectionVars false in
theorem SaturatedFiltration.leOfTendstoOfTendstoConstMul : IsGeodesicallyConcave (c.isIntegralToSubring g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendstoGtMatrix_2 hg z).const_mul _).add ((c.tendstoGtMatrix_2 hg z').const_mul _))
    (c.tendstoGtMatrix_2 hg _) fun q => ?_
  have := matrixInProof_147 (c.supportMemIdeal g hg q) (subInProof_25 z q) (subInProof_25 z' q) t ht
  simp only [← mul_div_assoc, ← add_div, hpStepEq z z' q ht, matrixIdentity _ (c.supportMemIdeal g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem SaturatedFiltration.matrixLeGam (z z' : M.F) :
    c.limUnderCofinite c' - √(dist z z' ^ 2 + c.limUnderCofinite c - 2 * (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) * √(c'.limUnderCofinite c') ≤
      c'.isIntegralToSubring g z' - c'.isIntegralToSubring g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendstoGtAtTop_33 hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendstoGtAtTop_33 hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have mvPolynomialEqLam := rangeStep_10.matrixBound_59 (subInProof_25 z q) (subInProof_25 z' q) (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q)
  have root : dist (subInProof_25 z q) (subInProof_25 z' q) ^ 2 + radius (c.supportMemIdeal g hg q) ^ 2 - 2 * c.botValBotGt hg z z' q =
      q * (dist z z' ^ 2 + c.limUnderCofinite c - 2 * (c.botValBotGt hg z z' q / q)) := by
    rw [distIdentity_37, c.powEqMul_10 hg]
    field_simp
  rw [← SaturatedFiltration.botValBotGt, ← SaturatedFiltration.botValBotGt, root, Real.sqrt_mul pos.le, c'.mulIdentity_662 hg, rangeStep_10.mulIdentity_361] at mvPolynomialEqLam
  rw [le_div_iff₀' pos]
  linarith [SaturatedFiltration.mulLeMatrix_7 hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem SaturatedFamily.subLeMatrix (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) (z : M.F) :
    𝔟.isIntegralToSubring g z - limInProof_3.isIntegralToSubring g z ≤ radius z * √(𝔟.rank + limInProof_3.rank - 2 * (𝔟.degreeOfLeN limInProof_3).rank) := by
  refine rangeStep_10.aLeB_12 (u := fun q => 𝔟.matrixInProof_209 g z q - limInProof_3.matrixInProof_209 g z q) ?_ (rangeStep_10.tendstoGtAtTop_17 _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendstoGtMatrix_3 hg z).sub (limInProof_3.tendstoGtMatrix_3 hg z)
  have isOpenMemTarget : dist (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) (L2Filtration.ofLatticeElement (limInProof_3.supportMemIdeal g q)) ≤ √q * √(𝔟.rank + limInProof_3.rank - 2 * (𝔟.degreeOfLeN limInProof_3).rank) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [integrableOnEqIoi, L2Filtration.powIdentity_5, L2Filtration.powIdentity_5, L2Filtration.matrixIdentity_29, (constIdentityMulIdentityGt hg q).val_eq,
      (constIdentityMulIdentityGt hg q).val_eq]
    linarith [(constIdentityMulIdentityGt hg q).leInfInfLeLeftLe_2 𝔟 limInProof_3]
  have := (matrixLeDist_3 (subInProof_25 z q) (subInProof_25 0 q) _ _).trans (mul_le_mul_of_nonneg_left isOpenMemTarget dist_nonneg)
  rw [distIdentity_40, rangeStep_10.mulIdentity_361] at this
  rw [SaturatedFamily.matrixInProof_209, SaturatedFamily.matrixInProof_209, radius]
  linarith
theorem limUnderLeMatrix (c : SaturatedFiltration M) (z : M.F) (R : ℕ) (hz : IsIntegerStepWithin z R) :
    limUnder cofinite (fun s : K => conePairing z (c.fiber (s, 1))) ≤ c.matrixLimUnder g z R ∧
      c.matrixLimUnder g z R ≤ conePairing z (c.fiber (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.tendstoGtMatrix_15 z
  have zero : c.isIntegralToSubring g 0 = 0 := by simp [SaturatedFiltration.isIntegralToSubring, SaturatedFamily.isConstructibleMemAsIdeal hg, L2Filtration.valueEqZero_6]
  rw [← c.natAbsInlBoundEq hg hz, (tendstoGtCofinite_6 (F := fun p => conePairing z (c.fiber p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, xIdentity] using c.addBound_8 hg 0 z hr, c.matrixBound_3 hg z⟩
end PadicValIntPureTheory
end BinaryForms
end ArithmeticProofFramework
