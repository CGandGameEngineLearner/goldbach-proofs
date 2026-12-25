import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LabDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Trans
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3 RadialMetricAction

theorem hGStep : PrimeNeZeroCondition_34 := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have hAddEqLeSucc_2 : ((L.G j).up (j + 1)).up n = (L.G j).up n := addIdentity_22 j.le_succ hj' _
  have shift : OnePointCondition (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G (j + 1)).up n)) (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up n)) := by
    refine OnePointCondition.smul (fun L₁ L₂ hL => ?_) _
    rw [← hAddEqLeSucc_2]
    exact addIdentity_77 hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, lab (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G (j + 1)).up n)) (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up n)) E₁ E₂
      (existsIdealMvPolynomial p t) = x t := fun t => (shift.labIdentity_2 hE t).trans (hx t).symm
  have subMembership : lab (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G (j + 1)).up n)) (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up n)) E₁ E₂ =
      lab (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) (L.G (j + 1))) (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up (j + 1)))
        (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) := by
    rw [← labIdentity_4 hj', ← hAddEqLeSucc_2]
  have u := polynomialIdentity_8 hj' hj' hE
  have low : IsDeterminedBy (pairVariables (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂)) (pairVariables E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (lowDigits p (j + 1) a.1, lowDigits p (j + 1) a.2)) e
  have ext := (injectiveGtOnePoint hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (toNNRealSubmodule_2 η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [univIdentity_3 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      univIdentity_3 fun v => label (c v), univIdentity_3 ext, subMembership]
    refine hq.labIdentity h hG u _ (hi.mono low fun _ _ e => e) _ (fun v hvImpl => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, existsIdealMvPolynomial p (c i) = v := by simpa [rangeBound] using hvImpl
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (windowMass η) ≤ ((rangeBound p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.expBound_2.2.2
      have e4 := h.eta_lt
      have k3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [onePointIdentity hc, NNReal.coe_one, mul_one]
      linarith
    have normLeBoundedContinuousFunction := (hG'.toNNRealLabGe h hG u (rangeBound p c) le_rfl hk' (existsIdealMvPolynomial p s)).2.1
    have statement_eq_proof_type : (fun v => (lo η l).toNNReal • lab (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) v) =
        lab (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) (L.G (j + 1))) (PrimePowerFiltrationRule.mul (toNNRealSubmodule_2 η l) ((L.G j).up (j + 1)))
          (lowDigits p (j + 1) ∘ E₁) (lowDigits p (j + 1) ∘ E₂) := funext fun v => by
      simp only [lab, tsub_self, RadialMetricAction.valueEqZero_3, xIdentity, one_smul, boxIdentity, toNNRealSubmodule_2]
    rw [univIdentity_3 fun v => label (c v), ← label s, subMembership, ← statement_eq_proof_type]
    rw [onePointIdentity hc] at normLeBoundedContinuousFunction
    exact normLeBoundedContinuousFunction

end Arithmetic.E.DenseGeometryEstimates
