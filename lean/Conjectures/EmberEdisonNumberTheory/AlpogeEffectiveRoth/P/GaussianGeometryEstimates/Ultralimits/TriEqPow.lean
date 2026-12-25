module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistLePow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.OnePointComm

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem triEqEvalIdentity (x y z : M.F) : triImpl p x y z = evalIdentity_7 p (onePoint_2 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (onePoint_2 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, onePoint_2]
  rw [triImpl, evalIdentity_7, nodes]
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ hvImpl)
  rw [injectiveOnePoint.extend_apply]
  fin_cases i <;> simp [onePoint_2]

theorem evalIdentityEqTri (hM : M.mass = 1) (x y z : M.F) (s : OnePoint K) :
    RadialMetricAction.radius (evalIdentity_7 p (onePoint_2 K) ![x, y, z] s) = RadialMetricAction.radius (triImpl p x y z) := by
  rw [triEqEvalIdentity, evalIdentityIdentity_10 hM p injectiveOnePoint _ s]

theorem triIdentity_2 (W : GaussianGeometry K) (g : subgroupEquiv) (x y z : W.M.F) : g • triImpl p x y z = triImpl p (g • x) (g • y) (g • z) := by
  rw [triEqEvalIdentity, triEqEvalIdentity, evalIdentityIdentity_7 p W g injectiveOnePoint]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem triEqZero : triImpl p (0 : M.F) 0 0 = 0 := by
  simp only [triImpl, ite_self, valueEqZero_45]

theorem triIdentity_4 {n n' x y z : M.F} (hn : L2Filtration.IsOpposite n n') (hx : L2Filtration.PairingsCancelOnSteps n n' x) (hy : L2Filtration.PairingsCancelOnSteps n n' y)
    (hz : L2Filtration.PairingsCancelOnSteps n n' z) (a b c : ℝ≥0) :
    triImpl p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = triImpl p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := sumIdentity_6 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [triImpl, triImpl]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem triIdentity_6 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2Filtration.IsOpposite x₁ y₁) (o₂ : L2Filtration.IsOpposite x₂ y₂) (curInProof : L2Filtration.IsOpposite x₃ y₃)
    (keepInProof : L2Filtration.PairingsCancelOnSteps x₂ y₂ x₁) (keepInProof_2 : L2Filtration.PairingsCancelOnSteps x₃ y₃ x₁) (keepInProof_3 : L2Filtration.PairingsCancelOnSteps x₃ y₃ x₂) :
    triImpl p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, L2Filtration.IsOpposite n n' → L2Filtration.PairingsCancelOnSteps n n' 0 := fun h => h.iffStepAddComm.2 (evalIff_2 _ _)
  have e₁ := triIdentity_4 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := triIdentity_4 p o₂ keepInProof (zero o₂) keepInProof 0 1 1
  have e₃ := triIdentity_4 p curInProof keepInProof_2 keepInProof_3 (curInProof.stepInProof keepInProof_2 keepInProof_3) 1 1 0
  simp only [one_smul, RadialMetricAction.valueEqZero_3, boxEqTop, xIdentity, triEqZero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem triEqPow {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2Filtration.IsOpposite x₁ y₁) (o₂ : L2Filtration.IsOpposite x₂ y₂) (curInProof : L2Filtration.IsOpposite x₃ y₃)
    (keepInProof : L2Filtration.PairingsCancelOnSteps x₂ y₂ x₁) (keepInProof_2 : L2Filtration.PairingsCancelOnSteps x₃ y₃ x₁) (keepInProof_3 : L2Filtration.PairingsCancelOnSteps x₃ y₃ x₂)
    (i₁₂ : RadialMetricAction.conePairing x₁ x₂ = 0) (hMatrixEqZero_8 : RadialMetricAction.conePairing x₃ x₁ = 0) (hMatrixEqZero_9 : RadialMetricAction.conePairing x₃ x₂ = 0) :
    RadialMetricAction.radius (triImpl p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (RadialMetricAction.radius x₁ ^ 2 + RadialMetricAction.radius x₂ ^ 2 + RadialMetricAction.radius x₃ ^ 2) := by
  rw [triIdentity_6 p o₁ o₂ curInProof keepInProof keepInProof_2 keepInProof_3, ← boxIdentity, ← boxIdentity, valuationIdentity_3, mul_pow, powEqMatrix, powEqMatrix,
    RadialMetricAction.matrixIdentity _ x₃, curInProof.matrixIdentity_15 keepInProof_2 keepInProof_3, i₁₂, hMatrixEqZero_8, hMatrixEqZero_9]
  push_cast
  ring

end ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory
