module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace CoeffConditionEvalEvalCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem leftInverseInvFunInjective (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : onePoint_6 p y (onePointEmbedding p t) = y t :=
  congrArg y (Function.leftInverse_invFun (onePointEmbedding p).injective t)

theorem sumIdentity_77 (g : OnePoint K → ℝ) : ∑ v ∈ onePoint_7 p K, g v = ∑ t, g (onePointEmbedding p t) := Finset.sum_map ..

theorem sumEqOnePoint (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g

theorem onePointEqAdd_5 (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sumEqOnePoint, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem onePointEqSum (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift : ∀ s b : ZMod p, ∑ a, g s (a + s * b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s : ZMod p) => g s (a + s * _)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, sumEqOnePoint, mul_add]

variable [Infinite K]

theorem onePointEqSum_2 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStepWithin (y t) R) (s : OnePoint K) :
    (onePointData (onePoint_7 p K) (onePoint_6 p y) R s).firstMoment = ∑ t, (y t).firstMoment := by
  have lab : ∀ v, (dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R).z v = onePoint_6 p y ((onePoint_7 p K).equivFin.symm v).1 := fun v =>
    (hy _).zIdentity
  rw [onePointData, Data.sumIdentity_3 _ (valueNeZero_4 s)]
  simp only [lab]
  rw [(onePoint_7 p K).equivFin.symm.sum_comp fun v => (onePoint_6 p y v.1).firstMoment,
    Finset.sum_coe_sort _ fun v => (onePoint_6 p y v).firstMoment, sumIdentity_77]
  simp only [leftInverseInvFunInjective]

omit [Infinite K] in
theorem stepIdentityEq_3 (b : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : TopIntSmulSubData M) (s : OnePoint K) :
    (b.subInProof_12 g hg c).firstMoment = (b.fiber (homogeneousCoords s)).firstMoment := by
  simp only [L2Filtration.stepIdentity_7, SaturatedFiltration.subInProof_12, SaturatedFiltration.fiber, IsL2Filtration.stepEqApp, FiniteMassSubmoduleSystem.subCardEq, SaturatedFamily.swapIdentityEq hg,
    SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_4 s)]

variable (P : ComputableIrreducibleCondition p M)

theorem sumIdentity_435 (j : OnePoint (ZMod p)) : (P.onePointOnePoint j).firstMoment = P.c.z.firstMoment + ∑ a, (P.z j a).firstMoment :=
  (onePointEqSum_2 (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (sumEqOnePoint _)

theorem onePointIdentity_46 (a b : ZMod p) :
    (P.onePointInfty_2 a b).firstMoment = (P.z OnePoint.infty b).firstMoment + ∑ s : ZMod p, (P.z s (a + s * b)).firstMoment :=
  (onePointEqSum_2 (fun t => by cases t <;> exact P.int _ _) _).trans (sumEqOnePoint _)

theorem valueEqZero_89 (j : OnePoint (ZMod p)) : (P.H j).firstMoment = P.c.z.firstMoment + ∑ a, (P.z j a).firstMoment :=
  (stepIdentityEq_3 _ _ _ OnePoint.infty).trans (sumIdentity_435 P j)

theorem sumIdentity_158 (hH : ∀ j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R)) :
    P.AddSubmonoidIsFormCondition.firstMoment = P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment := by
  rw [ComputableIrreducibleCondition.AddSubmonoidIsFormCondition, L2Filtration.addIdentity, onePointEqSum_2 hH, L2Filtration.mulIdentity_2]
  simp only [valueEqZero_89, Finset.sum_add_distrib, onePointEqAdd_5, NNReal.coe_natCast]
  linear_combination p * P.c.topInProof.addEqZero_3

theorem sumIdentity_128 : ∑ j, (P.onePointOnePoint j).firstMoment + ∑ a, ∑ b, (P.onePointInfty_2 a b).firstMoment =
    (p + 1) * (P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment) := by
  simp only [sumIdentity_435, onePointIdentity_46]
  rw [onePointEqSum fun j a => (P.z j a).firstMoment, Finset.sum_add_distrib, onePointEqAdd_5]
  ring

end CoeffConditionEvalEvalCondition
end ArithmeticProofFramework.ResidueGeometry
