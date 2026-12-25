module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory

section contInProof_2
variable {L : Type*} [CompleteRankLattice L]

theorem ioiDegBound_4 {f g k : L → ℝ} (pairIdentity : f ⊥ = 0) (g0Impl : g ⊥ = 0) (mvPolynomialInProof : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : L2Filtration L} (hx : (Set.range x.step).Finite) :
    L2Filtration.integratedDegree f x - L2Filtration.integratedDegree g x ≤ L2Filtration.integratedDegree k x := by
  have hf := ValBotLintegralLiminfLeTheory.integrableGtStep_10 pairIdentity hx
  have hg := ValBotLintegralLiminfLeTheory.integrableGtStep_10 g0Impl hx
  have hk := ValBotLintegralLiminfLeTheory.integrableGtStep_10 mvPolynomialInProof hx
  rw [ValBotLintegralLiminfLeTheory.degIdentity_2 hf, ValBotLintegralLiminfLeTheory.degIdentity_2 hg, ValBotLintegralLiminfLeTheory.degIdentity_2 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end contInProof_2

variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace OnePointSubmonoidEndSubGenData
variable {j : ℕ} {s : OnePoint K} {c : TopIntSmulSubData M} {F : submonoidEnd_2 Λ M →o M.Sub Unit} (hF : OnePointSubmonoidEndSubGenData j s c F)
include hF

private theorem submonoidEndLeMatrix_5 (y : M.F) (i : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.isIntegralToSubring s y (submonoidEnd_2.gen Λ (j + i) 𝔟 h) - submonoidEnd_2.isIntegralToSubring s ((Λ.Q j)⁻¹ • c.z) (submonoidEnd_2.gen Λ (j + i) 𝔟 h) ≤
      conePairing (L2Filtration.ofLatticeElement (F (submonoidEnd_2.gen Λ (j + i) 𝔟 h))) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.starPos j).ne'
    rw [← mul_smul]
    congr 1
    simp only [Frobenius.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have valueNonnegPolynomialLe : ∀ w, (c.smul (Λ.q ^ i)).valueNonnegPolynomialLe.mapFiltration w = c.valueNonnegPolynomialLe.mapFiltration w := fun w =>
    L2Filtration.ext (funext fun a => hF.smulIdentity_7 i _)
  have count := 𝔟.subLeMatrix_2 (matrixNeZero_3 (Λ.down (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [valueNonnegPolynomialLe, smulIdentity_3, smulIdentity_2, scale, scale, FiniteMassSubmoduleSystem.LaxHom.mapFiltration, L2Filtration.lipschitzWithMkOneEq, ← boxIdentity, matrixIdentity_2] at count
  rw [submonoidEnd_2.genIdentity_4, submonoidEnd_2.genIdentity_4, hF.gen, SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.starPos _))]
  exact count

theorem submonoidEndLeMatrix (y : M.F) (x : submonoidEnd_2 Λ M) : submonoidEnd_2.isIntegralToSubring s y x - submonoidEnd_2.isIntegralToSubring s ((Λ.Q j)⁻¹ • c.z) x ≤
    conePairing (L2Filtration.ofLatticeElement (F x)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (RealValuedLattice.cBound_5 (xMembership_9 j)
    (f := fun x => submonoidEnd_2.isIntegralToSubring s y x - submonoidEnd_2.isIntegralToSubring s z x - conePairing (L2Filtration.ofLatticeElement (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < radius y + radius z + radius w + 1 := by linarith [valueNonneg y, valueNonneg z, valueNonneg w]
    refine ⟨(ε / (radius y + radius z + radius w + 1)) ^ 2, by positivity, fun x' isOpenMemTarget => ?_⟩
    have root : √(RealValuedLattice.rankDistance x x') ≤ ε / (radius y + radius z + radius w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, isOpenMemTarget.le⟩
    have h₁ := submonoidEnd_2.subLeMatrix s y x x'
    have h₂ := submonoidEnd_2.subLeMatrix s z x' x
    have h₃ := (abs_le.1 (L2Filtration.matrixTopIdentity (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.rankBound x x')) (valueNonneg w)
    rw [RealValuedLattice.supCommInfCommEq] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (RealValuedLattice.rankDistance x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.submonoidEndLeMatrix_5 y i 𝔟 h)

theorem subLeMatrix (y : M.F) (ξ : submonoidEnd Λ M) : submonoidEnd.isIntegralToSubring s y ξ - submonoidEnd.isIntegralToSubring s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    conePairing (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z') (L2Filtration.mapRankPreserving F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (submonoidEnd.isIntegralToSubring s u : submonoidEnd Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨radius u, valueNonneg u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (submonoidEnd.subLeDist_5 ξ η s u)).continuous
  refine L2Filtration.dense_finiteRange.induction (P := fun ξ => submonoidEnd.isIntegralToSubring s y ξ - submonoidEnd.isIntegralToSubring s z ξ ≤
    conePairing w (L2Filtration.mapRankPreserving F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (continuousGtMatrix.comp (continuous_const.prodMk (L2Filtration.lipschitzWithInProof F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, submonoidEnd_2.isIntegralToSubring s u (⊤ : submonoidEnd_2 Λ M) = u.firstMoment := fun u => by rw [← submonoidEnd_2.subEqTop_4, submonoidEnd_2.matrixIdentity_50, L2Filtration.topIdentity_3]
  have bot : ∀ u : M.F, submonoidEnd_2.isIntegralToSubring s u (⊥ : submonoidEnd_2 Λ M) = 0 := fun u => by
    rw [← submonoidEnd_2.subEqBot_7, submonoidEnd_2.matrixIdentity_50, L2Filtration.botEqZero, matrixEqZero_2]
  have meanInProof : y.firstMoment = z.firstMoment + w.firstMoment := by
    have law : (c.valueNonnegPolynomialLe.mapFiltration y).firstMoment = y.firstMoment := by rw [L2Filtration.firstMoment, FiniteMassSubmoduleSystem.LaxHom.matrixEq_2, L2Filtration.firstMoment]
    rw [hw, L2Filtration.addIdentity, (c.topInProof.smul _).eNNRealLeBall, law]
    ring
  have le := ioiDegBound_4 (k := fun x => conePairing (L2Filtration.ofLatticeElement (F x)) w) (bot y) (bot z)
    (by rw [hF.numberFieldEqOne, L2Filtration.botEqZero, matrixEqZero_2]) (by rw [top, top, hF.top, L2Filtration.topIdentity_3, meanInProof, add_sub_cancel_left])
    (hF.submonoidEndLeMatrix y) hξ
  rw [matrixIdentity, L2Filtration.degIdentityTopIdentityGt]
  simpa only [submonoidEnd.isIntegralToSubring, L2Filtration.integratedDegree, L2Filtration.stepIdentity_2, hF.top] using le
end OnePointSubmonoidEndSubGenData

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
