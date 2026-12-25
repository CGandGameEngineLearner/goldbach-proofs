import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

theorem hGGHspan : FactorialConditionMonicCondition := by
  intro hspecInProof d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero_2.2 fun I hI => ?_
  have hdegImpl : D p K I Q ∈ submoduleDep p dep K 1 N := depIffSupport.2 fun a ha =>
    (depIffSupport.1 (depMembership I hQ) a ha).trans (sub_le_self _ (degreeNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticExplicitInequalities d n M) →
      D p K I Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => depIffSupport_5.2 fun a ha => by
    have h1 := depIffSupport_5.1 (depMembership_14 I (hω ω h)) a ha
    have h2 : asIdealEqP p (valuationLtOne_2 T) a ≤ asIdealEqP p 1 a := supportIdentitySumLeSumLe (fun l => by unfold valuationLtOne_2; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (ArithmeticAllDegreesFormCondition.xiImpl p n K dep Ξ) (D p K I Q) ∈ submoduleDep p (depInProof d n) K 1 (M * θ) :=
    depIffSupport.2 fun a ha => (depIffSupport.1 (ArithmeticAllDegreesFormCondition.depMemMul hn powerSeriesCoeff_13 hdegImpl) a ha).trans hN
  have h0 := hspecInProof d n M p hp K θ _ hθ hsub fun ω h => ArithmeticAllDegreesFormCondition.depMembership_17 hn ω (hind ω h)
  rw [← ArithmeticAllDegreesFormCondition.evalIdentity_45 hn z, h0, map_zero]

end Arithmetic.WittCoordinateVanishing
