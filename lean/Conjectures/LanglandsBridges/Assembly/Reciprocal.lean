import Conjectures.LanglandsBridges.Assembly.TwoCharts
open Polynomial
noncomputable section
namespace DanusWeil.Places
variable (k : Type) [Field k]
def flipHom : RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (aeval (RatFunc.X⁻¹ : RatFunc k)) (by
    have hin : Transcendental k (RatFunc.X⁻¹ : RatFunc k) := by
      intro h
      exact RatFunc.transcendental_X (by simpa using h.inv)
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero (fun h =>
      nonZeroDivisors.ne_zero hx ((transcendental_iff_injective.mp hin)
        (h.trans (map_zero _).symm))))

theorem flip_X : flipHom k RatFunc.X = RatFunc.X⁻¹ := by
  unfold flipHom
  generalize_proofs _ _ h
  have e := RatFunc.liftAlgHom_apply_div (K := k) (S := k) (aeval (RatFunc.X⁻¹ : RatFunc k)) h X 1
  rw [RatFunc.algebraMap_X,map_one,div_one,aeval_X,map_one,div_one] at e
  exact e

theorem flip_twice (x : RatFunc k) : flipHom k (flipHom k x) = x := by
  let a := IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)
  have h : (flipHom k).comp ((flipHom k).comp a) = a := by
    apply Polynomial.algHom_ext
    change flipHom k (flipHom k (algebraMap (Polynomial k) (RatFunc k) X)) = _
    rw [RatFunc.algebraMap_X,flip_X,map_inv₀,flip_X,inv_inv]
    exact RatFunc.algebraMap_X.symm
  apply RatFunc.induction_on x
  intro p q _
  rw [map_div₀,map_div₀]
  exact congrArg₂ HDiv.hDiv (DFunLike.congr_fun h p) (DFunLike.congr_fun h q)
def flip : RatFunc k ≃ₐ[k] RatFunc k :=
  AlgEquiv.ofAlgHom (flipHom k) (flipHom k)
    (AlgHom.ext (flip_twice k)) (AlgHom.ext (flip_twice k))
variable (F : Type) [Field F] [Algebra (RatFunc k) F]
@[instance_reducible] def invAlg : Algebra (RatFunc k) F :=
  ((algebraMap (RatFunc k) F).comp (flip k).toRingEquiv.toRingHom).toAlgebra
@[instance_reducible] def invPoly : Algebra (Polynomial k) F :=
  ((algebraMap (RatFunc k) F).comp ((flip k).toRingEquiv.toRingHom.comp
    (algebraMap (Polynomial k) (RatFunc k)))).toAlgebra

theorem inv_tower :
    letI := invPoly k F
    letI := invAlg k F
    IsScalarTower (Polynomial k) (RatFunc k) F :=
  @IsScalarTower.of_algebraMap_eq (Polynomial k) (RatFunc k) F _ _ _ _ (invAlg k F) (invPoly k F) (fun _ => rfl)
theorem inv_coordinate :
    @algebraMap (Polynomial k) F _ _ (invPoly k F) X =
      (algebraMap (RatFunc k) F RatFunc.X)⁻¹ := by
  change algebraMap (RatFunc k) F (flipHom k (algebraMap (Polynomial k) (RatFunc k) X)) = _
  rw [RatFunc.algebraMap_X,flip_X,map_inv₀]
variable [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
omit [Algebra.IsSeparable (RatFunc k) F] in
theorem inverse_finite :
    letI := invAlg k F
    FunctionField k F := by
  have e : (@algebraMap (RatFunc k) F _ _ (invAlg k F)).comp (flip k).symm.toRingEquiv.toRingHom =
      (RingEquiv.refl F).toRingHom.comp (algebraMap (RatFunc k) F) := by
    ext x
    exact congrArg (algebraMap (RatFunc k) F) ((flip k).apply_symm_apply x)
  exact @Module.Finite.of_equiv_equiv (RatFunc k) F (RatFunc k) F _ _ _ _ _ (invAlg k F) (flip k).symm.toRingEquiv (RingEquiv.refl F) e inferInstance
omit [FunctionField k F] in
theorem inverse_separable :
    letI := invAlg k F
    Algebra.IsSeparable (RatFunc k) F := by
  have e : (@algebraMap (RatFunc k) F _ _ (invAlg k F)).comp (flip k).symm.toRingEquiv.toRingHom =
      (RingEquiv.refl F).toRingHom.comp (algebraMap (RatFunc k) F) := by
    ext x
    exact congrArg (algebraMap (RatFunc k) F) ((flip k).apply_symm_apply x)
  exact @Algebra.IsSeparable.of_equiv_equiv (RatFunc k) F (RatFunc k) F _ _ _ _ _ (invAlg k F) (flip k).symm.toRingEquiv (RingEquiv.refl F) e inferInstance

structure Atlas (k F : Type) [Field k] [Field F] where
  R : Type
  [ring : CommRing R]
  [dedekind : IsDedekindDomain R]
  [algebra : Algebra R F]
  [fractions : IsFractionRing R F]
  [constants : Algebra k R]
  [ft : Algebra.FiniteType k R]

def reciprocalChart : Atlas k F := by
  have ht := inv_tower k F
  have hf := inverse_finite k F
  have hs := inverse_separable k F
  letI := invPoly k F
  letI := invAlg k F
  let O := FunctionField.ringOfIntegers k F
  letI : Algebra k O :=
    ((algebraMap (Polynomial k) O).comp (algebraMap k (Polynomial k))).toAlgebra
  have : IsScalarTower k (Polynomial k) O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k O := Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
  exact { R := O }
#print axioms reciprocalChart
end DanusWeil.Places
