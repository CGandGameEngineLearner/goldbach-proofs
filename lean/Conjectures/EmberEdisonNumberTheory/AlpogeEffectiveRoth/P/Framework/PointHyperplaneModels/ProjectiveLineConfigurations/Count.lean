module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.FinitePlaceLeInfinitePlace
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.LogHeightLeFinrank
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem ComputableIrreducibleCondition.sumIdentity_158 (P : ComputableIrreducibleCondition p M) : P.AddSubmonoidIsFormCondition.firstMoment = P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment :=
  CoeffConditionEvalEvalCondition.sumIdentity_158 P P.onePointInfty_5
theorem ComputableIrreducibleCondition.sumIdentity_128 (P : ComputableIrreducibleCondition p M) : ∑ j, (P.onePointOnePoint j).firstMoment + ∑ a, ∑ b, (P.onePointInfty_2 a b).firstMoment =
    (p + 1) * (P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment) := CoeffConditionEvalEvalCondition.sumIdentity_128 P
theorem ComputableIrreducibleCondition.countImpl (P : ComputableIrreducibleCondition p M) : ∑ j, radius (P.onePointOnePoint j) ^ 2 + ∑ a, ∑ b, radius (P.onePointInfty_2 a b) ^ 2 -
    p * (radius P.c.z ^ 2 + ∑ j, ∑ a, radius (P.z j a) ^ 2) ≤ radius P.AddSubmonoidIsFormCondition ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.finitePlaceLeInfinitePlace.and P.logHeightLeFinrank_3).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.sumIdentity_158
  have hP := P.sumIdentity_128
  simp only [onePoint_11, onePoint_10, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.onePointInfty_2 a b).firstMoment =
      (p + 1) * (P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment) - ∑ j, (P.onePointOnePoint j).firstMoment := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem finsuppEqAdd (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z
    let valuationBound_151 : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'
    ∑ j, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)) ^ 2 + ∑ a, ∑ b, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b)) ^ 2 -
        p * (radius z₀ ^ 2 + ∑ j, ∑ a, radius (z j a) ^ 2) ≤
      radius (frobeniusLimit p (onePoint_7 p K) (onePoint_6 p fun j => (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)).subInProof_12 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • valuationBound_151) ^ 2 := CoeffConditionEvalEvalCondition.lhsLeRhs ComputableIrreducibleCondition.countImpl ComputableIrreducibleCondition.onePointInfty_5 f c z s
end ArithmeticProofFramework.ResidueGeometry
