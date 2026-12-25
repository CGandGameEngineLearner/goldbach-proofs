import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

theorem hcInjective : PrimeNeZeroCondition_33 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have hEImpl : IsUniformLocal (lowDigits p j ∘ E) := hE.comp (polynomialIdentityZMod hj)
  have hi' : Indep (lowDigits p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (lowDigits p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := hEImpl.rangeIdentity hi'
  have hG := L.good j
  have eqvRefl : IsCenteredEquivariant (offWindowDigitFiltration D η l j) := spanRange_5 fun _ => (IsBoundedWeight.const 1).intermediateFieldGt (indicatorBase_2 (p := p) η l).1
  obtain ⟨topInProof, topInProof_2, on, -⟩ := aevalIdentity_5 ⟨hG.isCenteredEquivariant.isCentered _ hEImpl, (hG.isCenteredEquivariant.eqv.aevalEqU hEImpl).on hB.ge⟩
    ⟨eqvRefl.isCentered _ hEImpl, (eqvRefl.eqv.aevalEqU hEImpl).on hB.ge⟩ ((hG.injectiveNotMemRange h hEImpl).1.trans hB.top.symm)
  have keep := mulIdentity_245 p hc' topInProof (fun v => (matrixIdentity_58 topInProof ⟨hG.isCenteredEquivariant.isCentered _ hEImpl, (hG.isCenteredEquivariant.eqv.aevalEqU hEImpl).on hB.ge⟩
    ⟨topInProof_2, on⟩ ((hy v).existsMvPolynomialAeval hZ')).1) α s
  simp only [PrimePowerFiltrationRule.up, boxMidIdentityEq (α • _), boxMidIdentityEq (((k : ℝ≥0) * α) • _)]
  exact keep

end Arithmetic.E.DenseGeometryEstimates
