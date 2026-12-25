module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.MulExpect
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.AppSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.SumLeData2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

theorem spanLeCard {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  simpa [radius] using distBound x y 0 0

theorem distBound_65 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : radius x ≤ dist x y + radius y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} {L : SubBoundedLatticeHomData M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : L2Filtration L.S}

abbrev completionIdentity (L : SubBoundedLatticeHomData M hM) (ν : ι → K) (z : ι → M.F) (ξ : L2Filtration L.S) : ℝ :=
  mulExpect fun i => dist (z i) (L.evalIdentity_14 (ν i) ξ)

omit [Nonempty ι] in
theorem subalgebraEndEqCompletionIdentity (z : ι → M.F) (ξ : L2Filtration L.S) : L.subalgebraEnd_2 ν ϑ z ξ = completionIdentity L ν z ξ ^ 2 / 2 + ϑ * (L.stepSub_2 ξ).toReal := by
  rw [powIdentity_94, SubBoundedLatticeHomData.subalgebraEnd_2]

theorem completionIdentityLeToReal (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (hValuePos_4 : 0 ≤ ϑ) (hz : ∀ i, radius (z i) ≤ m) :
    completionIdentity L ν z ξ ≤ m ∧ ϑ * (L.stepSub_2 ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (valueNonneg _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, radius (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (valueNonneg _) (hz i) 2
  have en := h.subalgebraEndLeIntegralClosure
  rw [subalgebraEndEqCompletionIdentity] at en
  have dg : 0 ≤ ϑ * (L.stepSub_2 ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (completionIdentity L ν z ξ)]⟩

theorem mBound_10 (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (hValuePos_4 : 0 ≤ ϑ) (hz : ∀ i, radius (z i) ≤ m) : radius ξ ≤ m := by
  have hm : 0 ≤ m := (valueNonneg _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, conePairing (z i) (L.evalIdentity_14 (ν i) ξ)) ≤ m * radius ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (matrixLeMul _ _).trans <| by
      rw [L.evalIdentityIdentity_11]
      exact mul_le_mul_of_nonneg_right (hz i) (valueNonneg _)
  have self := h.powIdentity_53
  have dg : 0 ≤ ϑ * (L.stepSub_2 ξ).toReal := by positivity
  rw [SubBoundedLatticeHomData.matrixEvalIdentity] at self
  nlinarith [valueNonneg ξ]

theorem distBound_147 (hν : UnivFilterCondition ν π) (hR : 0 ≤ R) (hξ : StepCondition ξ R) (hζ : StepCondition ζ R) (h₁ : L.stepSub_2 ξ ≠ ∞)
    (h₂ : L.stepSub_2 ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal))) ≤ ε ^ 2) :
    mulExpect (fun i => dist (L.evalIdentity_14 (ν i) (ξ ⊞₂ ζ)) (L.evalIdentity_14 (ν i) ξ ⊞₂ L.evalIdentity_14 (ν i) ζ)) ≤ ε := by
  refine aBound_2 hε₀ ((Finset.expect_le_expect fun i _ => L.distLeMatrix_7 (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.matrixLeToReal hν hR hξ hζ h₁ h₂]

theorem toRealDistinct (hξ : StepCondition ξ R) (hζ : StepCondition ζ R) (h₁ : L.stepSub_2 ξ ≠ ∞) (h₂ : L.stepSub_2 ζ ≠ ∞) :
    L.stepSub_2 (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.stepSub_2 (ξ ⊞₂ ζ)).toReal ≤ (L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.stepSubBound_2 hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.stepSubBound_2 hξ hζ)

theorem aevalEqZero_3 {x : ι → M.F} {χ mvPolynomialInProof_1018 : L2Filtration L.S} {β : ℝ} (hν : UnivFilterCondition ν π) (hValuePos_4 : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, radius (z i) ≤ m) (hχ : StepCondition χ R) (fin : L.stepSub_2 χ ≠ ∞) (hx : ∀ i, dist (x i) (L.evalIdentity_14 (ν i) χ) ≤ β)
    (h₀ : L.StepSubSubalgebraEndCondition ν ϑ z mvPolynomialInProof_1018) (stepCondition_30 : StepCondition mvPolynomialInProof_1018 R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolynomialInProof_1018).toReal))) ≤ ε ^ 2) :
    L.subalgebraEnd_2 ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ mvPolynomialInProof_1018) ≤
      L.subalgebraEnd_2 ν ϑ z mvPolynomialInProof_1018 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.stepSub_2 χ).toReal := by
  have triImpl : completionIdentity L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ mvPolynomialInProof_1018) ≤ completionIdentity L ν z mvPolynomialInProof_1018 + (β + ε) := by
    refine (addBound_106 hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (distBound_147 hν hR hχ stepCondition_30 fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (x i ⊞₂ z i) (L.evalIdentity_14 (ν i) (χ ⊞₂ mvPolynomialInProof_1018)) (L.evalIdentity_14 (ν i) χ ⊞₂ L.evalIdentity_14 (ν i) mvPolynomialInProof_1018),
      distBound (x i) (z i) (L.evalIdentity_14 (ν i) χ) (L.evalIdentity_14 (ν i) mvPolynomialInProof_1018), hx i]
  have sq := pow_le_pow_left₀ (valueNonneg_81 _) triImpl 2
  have cross := mul_le_mul_of_nonneg_right (completionIdentityLeToReal h₀ hValuePos_4 hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (toRealDistinct hχ stepCondition_30 fin h₀.1).2 hValuePos_4
  rw [subalgebraEndEqCompletionIdentity, subalgebraEndEqCompletionIdentity]
  linarith

theorem distLePow_14 {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ mvPolynomialInProof_1018 : L2Filtration L.S} {β : ℝ} (hν : UnivFilterCondition ν π) (hR : 0 ≤ R)
    (hχ : StepCondition χ R) (fin : L.stepSub_2 χ ≠ ∞) (stepCondition_30 : StepCondition mvPolynomialInProof_1018 R) (hStepSubDistinct : L.stepSub_2 mvPolynomialInProof_1018 ≠ ∞) (hm : radius mvPolynomialInProof_1018 ≤ m)
    (hx : ∀ i, dist (L.evalIdentity_14 (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.evalIdentity_14 c₀ χ) x₀ ≤ β)
    (supportIdentity : ∀ i, conePairing (L.evalIdentity_14 (ν i) mvPolynomialInProof_1018) (x i) = 0) (matrixEvalIdentity_6 : conePairing (L.evalIdentity_14 c₀ mvPolynomialInProof_1018) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolynomialInProof_1018).toReal))) ≤ ε ^ 2) :
    dist (L.evalIdentity_14 c₀ (χ ⊞₂ mvPolynomialInProof_1018)) (L.evalIdentity_14 c₀ χ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.evalIdentity_14 c χ) y ≤ β → conePairing (L.evalIdentity_14 c mvPolynomialInProof_1018) y = 0 →
      |conePairing (L.evalIdentity_14 c χ) (L.evalIdentity_14 c mvPolynomialInProof_1018)| ≤ m * β := fun c y hy h0 => by
    have := matrixLeDist_2 (L.evalIdentity_14 c mvPolynomialInProof_1018) (L.evalIdentity_14 c χ) y
    rw [h0, sub_zero, matrixIdentity, L.evalIdentityIdentity_11] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((valueNonneg _).trans hm))
  have drop := L.matrixLeToReal hν hR hχ stepCondition_30 fin hStepSubDistinct
  have low : -(m * β) - conePairing χ mvPolynomialInProof_1018 ≤ 𝔼 i, (conePairing (L.evalIdentity_14 (ν i) χ) (L.evalIdentity_14 (ν i) mvPolynomialInProof_1018) - conePairing χ mvPolynomialInProof_1018) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (supportIdentity i))).1]
  linarith [L.distLeMatrix_7 c₀ χ mvPolynomialInProof_1018, (abs_le.1 (small _ _ hx₀ matrixEvalIdentity_6)).2]

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
