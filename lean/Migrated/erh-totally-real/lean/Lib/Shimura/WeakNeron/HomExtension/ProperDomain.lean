import Lib.Shimura.WeakNeron.Birational.GenericExtension
import Lib.Shimura.WeakNeron.Group.LocalPoints
import Lib.Shimura.AbelianScheme.CubeAbelianGeometry
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # The domain of a generic morphism into a proper model over a DVR -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
namespace New.WeakNeron.HomExtension

/-- Properness extends a point over a fraction field to a point over the valuation ring,
with the prescribed map to the base. -/
theorem lift_point {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field L]
    [Algebra V L] [IsFractionRing V L] {X S : Scheme.{0}} (q : X ⟶ S) [IsProper q]
    (x : Spec (.of L) ⟶ X) (s : Spec (.of V) ⟶ S)
    (h : x ≫ q = specMap (algebraMap V L) ≫ s) :
    ∃ t : Spec (.of V) ⟶ X, t ≫ q = s ∧ specMap (algebraMap V L) ≫ t = x := by
  have e : ValuativeCriterion.Existence q := by
    have u : UniversallyClosed q := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at u
    exact u.1
  obtain ⟨t, h₁, h₂⟩ := (e { R := V, K := L, commSq := ⟨h⟩, .. }).exists_lift
  exact ⟨t, h₂, h₁⟩

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {A B : Over (Spec (.of K))}

omit [IsFractionRing R K] in
theorem lifting_of_proper (N : Model R B) [IsProper N.Y.hom] :
    HasWeakNeronLifting (fun _ : Unit => N) := by
  intro V L _ _ _ _ _ _ _ _ a ha
  obtain ⟨t, ht, he⟩ := lift_point N.Y.hom (a ≫ N.j) (specMap (algebraMap R V)) (by
    rw [Category.assoc, N.j_hom, ha, ← Spec.map_comp]; rfl)
  exact ⟨(), t, ht, he⟩

omit [IsFractionRing R K] in
theorem irreducible_special (M : Model R A) [GeometricallyIntegral M.Y.hom] : M.Irr := by
  let r := specMap (IsLocalRing.residue R)
  let i := pullback.fst M.Y.hom r
  have : IsIntegral (pullback M.Y.hom r) :=
    GeometricallyIntegral.geometrically_isIntegral r i _ (.of_hasPullback _ _)
  have h : IsIrreducible (Set.range i) := by
    simpa using (IrreducibleSpace.isIrreducible_univ ↥(pullback M.Y.hom r)).image i i.continuous.continuousOn
  change IsIrreducible (M.Y.hom ⁻¹' {IsLocalRing.closedPoint R})
  rw [← LocalPoints.range_fst_residue]
  exact h

/-- The generic map extends near some point of the special fibre. -/
theorem exists_special_domain (M : Model R A) [GeometricallyIntegral M.Y.hom]
    (N : Model R B) [IsProper N.Y.hom] (f : A ⟶ B) : ∃ y ∈ M.sp, DefAt M N f y := by
  have : IsIntegral A.left := GeometricallyIntegral.geometrically_isIntegral
    (specMap (algebraMap R K)) M.j A.hom (GI.isPullback_j M)
  obtain ⟨_, x, hx, hd⟩ := exists_defAt_of_weakNeron_map _ _ (lifting_of_proper N) M (irreducible_special M) f
  exact ⟨x, hx, hd⟩

end New.WeakNeron.HomExtension
