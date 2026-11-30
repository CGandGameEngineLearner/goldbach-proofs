import Lib.Shimura.WeakNeron.TorsionDegree.FiniteKernel
import Lib.Shimura.WeakNeron.TorsionDegree.FiniteEndomorphism

/-! # Prime-to-characteristic torsion in multiplicative group notation -/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace New.WeakNeron.TorsionDegree

/-- The given commutative group law written additively. -/
@[reducible] def additiveGroup {S : Scheme.{0}} (B : Over S) [GrpObj B] [IsCommMonObj B] : AddObj B where
  zero := MonObj.one
  add := MonObj.mul
  zero_add := MonObj.one_mul B
  add_zero := MonObj.mul_one B
  add_assoc := MonObj.mul_assoc B
  neg := GrpObj.inv
  left_neg := GrpObj.left_inv B
  right_neg := GrpObj.right_inv B
  add_comm := IsCommMonObj.mul_comm B

theorem point_nsmul_eq_pow {S : Scheme.{0}} {B T : Over S} [GrpObj B] [IsCommMonObj B]
    (x : T ⟶ B) (m : ℕ) : letI := additiveGroup B; m • x = x ^ m := by
  let := additiveGroup B
  induction m with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, pow_succ,ih]; rfl

/-- In any proper smooth commutative group, the rational points killed by an
invertible integer form a finite set. -/
theorem finite_pow_torsion {k : Type} [Field k] {B : Over (Spec (.of k))} [GrpObj B]
    [IsCommMonObj B] [IsProper B.hom] {a m : ℕ}
    (hd : SmoothOfRelativeDimension a B.hom) (hm : (m : k) ≠ 0) :
    Finite {b : 𝟙_ _ ⟶ B // b ^ m = 1} := by
  let := additiveGroup B
  obtain ⟨D,j,h,hfin,_⟩ := exists_finite_torsion_ring hd hm
  exact Finite.of_equiv {b : 𝟙_ _ ⟶ B // m • b = 0} (Equiv.subtypeEquivRight fun b ↦ by
    rw [point_nsmul_eq_pow b m]
    rfl)

/-- Prime-to-characteristic multiplication on a proper smooth connected commutative
group over an algebraically closed field is finite, étale and surjective. -/
theorem finite_etale_surjective_pow {k : Type} [Field k] [IsAlgClosed k]
    {B : Over (Spec (.of k))} [GrpObj B] [IsCommMonObj B] [IsProper B.hom]
    [GeometricallyConnected B.hom] {a m : ℕ}
    (hd : SmoothOfRelativeDimension a B.hom) (hm : (m : k) ≠ 0) :
    IsFinite (𝟙 B ^ m).left ∧ Etale (𝟙 B ^ m).left ∧ Surjective (𝟙 B ^ m).left := by
  let := additiveGroup B
  let f := 𝟙 B ^ m
  have ef : m • 𝟙 B = f := point_nsmul_eq_pow (𝟙 B) m
  have := hd.smooth
  have : ConnectedSpace B.left := GeometricallyConnected.connectedSpace_of_subsingleton B.hom
  have : IsIntegral B.left := ProperTorsion.isIntegral_of_smooth_field_of_connectedSpace (k := k) B.hom
  have : IsFinite f.left := ef ▸ isFinite_nsmul hd hm
  have : FormallyUnramified f.left := ef ▸ Variety.formallyUnramified_nsmul_of_dimension hd hm
  have hom (n : ℕ) : IsMonHom (𝟙 B ^ n) := by
    induction n with
    | zero => exact inferInstanceAs (IsMonHom (toUnit B ≫ η[B]))
    | succ n ih => rw [pow_succ]; exact inferInstanceAs (IsMonHom (lift (𝟙 B ^ n) (𝟙 B) ≫ μ[B]))
  have : IsMonHom f := hom m
  obtain ⟨_,hs⟩ := flat_and_surjective_of_isFinite_grpEnd k B f
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  exact ⟨inferInstance, Etale.of_formallyUnramified_of_flat f.left, hs⟩

end New.WeakNeron.TorsionDegree
