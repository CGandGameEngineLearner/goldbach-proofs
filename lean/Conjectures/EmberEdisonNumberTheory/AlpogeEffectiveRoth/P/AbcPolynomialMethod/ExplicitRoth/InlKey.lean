import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.CoeffNeZero

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem inlKey_2 : PrimeMvPolynomialCondition_52 := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := coeffNeZero_9 p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : wittVectorSubfield_2 p n F = eval₂Hom
      (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))))
      (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p))
          (MvPolynomial.map (Int.castRingHom (WittVector p (ResidueGeometry.PrimeFieldClosure p))) F) := by
    rw [wittVectorSubfield_2, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hallImpl : wittVectorSubfield_2 p n F = ∏ i, wittVectorSubfield p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [wittVectorSubfield]
  rw [hallImpl]

end ExplicitBounds.RothTheorem
