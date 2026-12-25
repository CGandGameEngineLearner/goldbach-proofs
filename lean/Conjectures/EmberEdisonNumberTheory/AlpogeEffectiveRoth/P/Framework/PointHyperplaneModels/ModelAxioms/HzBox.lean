module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsOpposite
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L] {n n' m m' x z : L2Filtration L} (h : IsOpposite n n')
include h

theorem addMonoidAlgebraEqSupport : radius n' = radius n := (matrixIdentity_21 h).1
theorem evalIffAeval (hz : PairingsCancelOnSteps n n' z) : IdealIndRenameBindData n n' z := h.iffStepAddComm.1 hz
theorem comapBoundHA (hz : 0 ≤ conePairing z n + conePairing z n') : PairingsCancelOnSteps n n' z := (h.sEqStep z).2 (le_antisymm (h.matrixNonpos z) hz)
theorem matrixIdentity_61 (hz : PairingsCancelOnSteps n n' z) : conePairing z n' = -conePairing z n := eq_neg_of_add_eq_zero_right (h.evalIffAeval hz)
theorem matrixIdentity_151 (hx : PairingsCancelOnSteps n n' x) (hz : PairingsCancelOnSteps n n' z) (t : ℝ≥0) :
    conePairing z (x ⊞₂ t • n) = conePairing z x + t * conePairing z n := by
  rw [(h.smul t).matrixBound (h.smulStepCondition hx t) (h.smulStepCondition hz t), matrixIdentity_2]
theorem box (hm : IsOpposite m m') (h₁ : PairingsCancelOnSteps n n' m) (h₂ : PairingsCancelOnSteps n n' m') : IsOpposite (m ⊞₂ n) (m' ⊞₂ n') :=
  (matrixIdentityHnEq h hm (h.evalIffAeval h₁) (h.evalIffAeval h₂)).1
theorem boxHz (hm : IsOpposite m m') (h₁ : PairingsCancelOnSteps n n' m) (h₂ : PairingsCancelOnSteps n n' m') (hz : PairingsCancelOnSteps n n' z)
    (hz' : PairingsCancelOnSteps m m' z) : PairingsCancelOnSteps (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).iffStepAddComm.2 ((matrixIdentityHnEq h hm (h.evalIffAeval h₁) (h.evalIffAeval h₂)).2 z (h.evalIffAeval hz) (hm.evalIffAeval hz'))

end ArithmeticProofFramework.L2Filtration.IsOpposite
