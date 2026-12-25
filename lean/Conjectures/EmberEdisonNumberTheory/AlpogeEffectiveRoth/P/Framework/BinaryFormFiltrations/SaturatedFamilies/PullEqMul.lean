module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.NatAbsInlBound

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
theorem distDistIdentityGt (z z' : M.F) (q : ℕ) : subInProof_25 (z ⊞₂ z') q = subInProof_25 z q ⊞₂ subInProof_42 fun _ => z' := by
  simp only [subInProof_25, stepIdentitySumIdentityGt, L2Filtration.natAbsIdentity_2]
theorem distIdentity_37 (z z' : M.F) (q : ℕ) : dist (subInProof_25 z q) (subInProof_25 z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [distIdentity_40, mul_pow, Real.sq_sqrt q.cast_nonneg]
theorem hpStepEq (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    subInProof_25 (geodesicPoint z z' t) q = geodesicPoint (subInProof_25 z q) (subInProof_25 z' q) t := by
  simp only [subInProof_25, subLeSubIffGt _ _ ht, lipschitzDistEqEq (L2Filtration.isometryGtNatAbs _) z z' ht]
theorem SaturatedFiltration.stepHpEq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fiber p).rankMeasure = (c.fiber p').rankMeasure :=
  L2Filtration.measureExtOfIciEq _ fun a => (L2Filtration.rankMeasure_Ici_eq_val_step _ a).trans (((c.step a).tendstoNhdsUniqueEq hp').trans ((c.step a).tendstoNhdsUniqueEq hp).symm)
theorem SaturatedFiltration.valueNonneg_33 : 0 ≤ c.ringHomEqSupport := integral_nonneg fun a => (c.step a).valueNonneg_33
include hg
theorem SaturatedFamily.tendstoGtMatrix_2 (z : M.F) : Tendsto (fun q : ℕ => (conePairing (subInProof_25 z q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) -
    conePairing (subInProof_25 (0 : M.F) q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))) / q) atTop (𝓝 (𝔟.isIntegralToSubring g z)) := 𝔟.tendstoGtMatrix_3 hg z
theorem SaturatedFiltration.tendstoGtMatrix_2 (z : M.F) : Tendsto (fun q : ℕ => (conePairing (subInProof_25 z q) (c.supportMemIdeal g hg q) -
    conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q)) / q) atTop (𝓝 (c.isIntegralToSubring g z)) := by
  simpa only [(c.integrableEqStep_2 hg z _).2, integral_div] using c.tendstoGtStep_8 hg z
theorem SaturatedFamily.natAbsInlBoundEq {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : 𝔟.isIntegralToSubring g z = 𝔟.matrixLimUnder g z R :=
  𝔟.stepIdentityIntervalIntegralEq hg hz
theorem SaturatedFiltration.natAbsInlBoundEq {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : c.isIntegralToSubring g z = c.matrixLimUnder g z R := by
  simp only [SaturatedFiltration.isIntegralToSubring, SaturatedFiltration.matrixLimUnder, SaturatedFamily.natAbsInlBoundEq hg _ hz]
theorem SaturatedFamily.natAbsIdentity_8 (z : M.F) :
    𝔟.isIntegralToSubring g z = ∫ θ in (0 : ℝ)..1, 𝔟.isIntegralToSubring g ((z.shift θ).discretize 1 0 one_pos) := 𝔟.integralIdentity_12 hg z
theorem SaturatedFamily.isConstructibleMemAsIdeal : 𝔟.isIntegralToSubring g 0 = 0 := 𝔟.valueEqZero_313 hg
theorem SaturatedFamily.natAbsEqAdd_2 (z : M.F) (a : ℝ) : 𝔟.isIntegralToSubring g (z.shift a) = 𝔟.isIntegralToSubring g z + a * 𝔟.rank :=
  𝔟.addIdentity_260 hg hg (𝔟.matrixIdentity_352 hg z a)
theorem SaturatedFamily.constEqMatrix_2 (S : M.Sub Unit) (z : M.F) : (SaturatedFamily.const S).isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement S) z := by
  have := (SaturatedFamily.const S).addIdentity_260 hg hg (z := 0) (z' := z) (m := conePairing (L2Filtration.ofLatticeElement S) z) fun q => by
    rw [SaturatedFamily.constEqMatrix_3 hg, SaturatedFamily.matrixEqZero_32, zero_add]
  rwa [SaturatedFamily.isConstructibleMemAsIdeal hg, zero_add] at this
theorem SaturatedFamily.stepLeOfTendstoOfTendstoLe {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' :=
  𝔟.leOfTendstoOfTendstoDivLeDivOfLe hg h
theorem SaturatedFamily.subBound_11 (hConstBound : limInProof_3 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.isIntegralToSubring g z - limInProof_3.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' - limInProof_3.isIntegralToSubring g z' := by
  have := le_of_tendsto_of_tendsto' ((limInProof_3.tendstoGtMatrix_3 hg z').sub (limInProof_3.tendstoGtMatrix_3 hg z))
    ((𝔟.tendstoGtMatrix_3 hg z').sub (𝔟.tendstoGtMatrix_3 hg z)) fun q => by
      simpa only [← sub_div] using div_le_div_of_nonneg_right (𝔟.matrixBound_94 limInProof_3 hConstBound h q) q.cast_nonneg
  linarith
theorem SaturatedFamily.addIdentityHgEq {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.isIntegralToSubring g' z = 𝔟.isIntegralToSubring g z := by
  simpa using 𝔟.addIdentity_260 hg hg' (m := 0) fun q => by rw [𝔟.matrixIdentity_298 hg hg' h, zero_mul, add_zero]
theorem SaturatedFamily.matrixIdentity_154 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z := by
  have rk : FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)) = 𝔟.rank := 𝔟.tendstoNhdsUniqueEq fun h => hg (by
    rw [onePointMatrix, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have mvPolynomialPolynomial_4 := 𝔟.matrixIdentity_317 hg (z := z.shift (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.natAbsEqAdd_2 hg, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentityEq, FiniteMassSubmoduleSystem.subCardEq, rk] at mvPolynomialPolynomial_4
  exact add_right_cancel mvPolynomialPolynomial_4
set_option linter.unusedSectionVars false in
theorem SaturatedFamily.algebraMapIdentity_34 (γ : GL (Fin 2) K) (z : M.F) : (𝔟.algebraMapInProof_7 γ).isIntegralToSubring (g * γ) z = 𝔟.isIntegralToSubring g z := by
  simp only [SaturatedFamily.isIntegralToSubring, SaturatedFamily.algebraMapIdentity_41]
theorem SaturatedFamily.monotoneZeroLeOneEq {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (z : M.F) :
    (𝔟.hom φ).isIntegralToSubring g (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) = 𝔟.isIntegralToSubring g z := by
  simpa using 𝔟.addIdentity_260 hg hg (m := 0) fun q => by rw [𝔟.appMatrix_3 φ hφ, zero_mul, add_zero]
omit hg in
theorem SaturatedFamily.pullEqMul (Λ : Frobenius K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).isIntegralToSubring (toZeroMatrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.isIntegralToSubring (toZeroMatrix (Λ.up 1 s)) z := by
  have det : ∀ v : OnePoint K, (toZeroMatrix v).det ≠ 0 := fun v => by rw [matrixEqOne_2]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendstoGtMatrix_3 (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos))
    (((𝔟.tendstoGtMatrix_3 (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, 𝔟.pullEqMatrix, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]
end PadicValIntPureTheory
end BinaryForms
end ArithmeticProofFramework
