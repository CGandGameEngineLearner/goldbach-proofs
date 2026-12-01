import Lib.General.Geometry.ProjectiveSpace
import Lib.General.Geometry.SeparatedModelCoefficients

/-! # Proper ambient schemes for affine arithmetic charts

Choose finitely many integral generators and put them in homogeneous coordinates
with first coordinate one. The affine chart maps by an immersion into a proper
scheme over its base. This supplies the charts for descending properness by
Chow's lemma. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
namespace New.ModelDescent

/-- An affine scheme of finite type over an arithmetic base has an immersion into
a scheme proper over that base. -/
private theorem exists_arithmetic_ambient {k : Type} [CommRing k] [Algebra.FiniteType ℤ k]
    {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (P : Scheme.{0}) (s : P ⟶ Spec (.of k)) (i : X ⟶ P),
      Variety.HasProjEmbedding s ∧ IsImmersion i ∧ i ≫ s = f := by
  classical
  let B := Γ(X, ⊤)
  let b : CommRingCat.of k ⟶ B := Spec.preimage (X.isoSpec.inv ≫ f)
  have hb : Spec.map b = X.isoSpec.inv ≫ f := Spec.map_preimage _
  let := b.hom.toAlgebra
  have ft : LocallyOfFiniteType (Spec.map b) := by rw [hb]; infer_instance
  have : Algebra.FiniteType k B := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft
  have finiteB : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := k) inferInstance inferInstance
  obtain ⟨t, ht⟩ := finiteB.out
  let v : Option t → B := fun j ↦ j.elim 1 Subtype.val
  obtain ⟨φ, hv⟩ := ProjSpace.exists_hom_mul_coordSection_eq (v := v) (i := none)
    (show IsUnit (v none) from isUnit_one)
  have hsur : Function.Surjective φ := by
    have htop : (⊤ : Subalgebra ℤ B) ≤ φ.hom.toIntAlgHom.range := by
      rw [← ht, Algebra.adjoin_le_iff]
      intro x hx
      exact ⟨ProjSpace.coordSection none (some (⟨x, hx⟩ : t)), by simpa [v] using hv (some ⟨x, hx⟩)⟩
    exact fun x ↦ htop (Algebra.mem_top : x ∈ (⊤ : Subalgebra ℤ B))
  have hφ : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hsur
  let c := (ProjSpace.isAffineOpen_chart (none : Option t)).fromSpec
  have hc : IsOpenImmersion c := (ProjSpace.isAffineOpen_chart (none : Option t)).isOpenImmersion_fromSpec
  have hj : IsImmersion (Spec.map φ ≫ c) :=
    IsImmersion.isImmersion_iff_exists.mpr ⟨_, Spec.map φ, c, hφ, hc, rfl⟩
  let j := X.isoSpec.hom ≫ Spec.map φ ≫ c
  let p : ProjSpace (Option t) ⨯ Spec (.of k) ⟶ Spec (.of k) := prod.snd
  have emb : Variety.HasProjEmbedding p := ⟨isProjEmbedding_projSpace (κ := Option t) (S := Spec (.of k))⟩
  have : IsImmersion j := @IsImmersion.comp _ _ _ X.isoSpec.hom (Spec.map φ ≫ c) inferInstance hj
  have hcomp : IsImmersion (prod.lift j f ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
  exact ⟨_, p, prod.lift j f, emb, IsImmersion.of_comp _ prod.fst, prod.lift_snd _ _⟩

/-- Relative affine space embeds in a proper scheme by base changing the
compactification of integral affine space. Its closed finite-type subschemes
then embed by immersion. -/
theorem exists_affine_projective_ambient {k : Type} [CommRing k] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (P : Scheme.{0}) (q : P ⟶ Spec (.of k)) (j : X ⟶ P),
      Variety.HasProjEmbedding q ∧ IsImmersion j ∧ j ≫ q = f := by
  classical
  let B := Γ(X, ⊤)
  let b : CommRingCat.of k ⟶ B := Spec.preimage (X.isoSpec.inv ≫ f)
  have hb : Spec.map b = X.isoSpec.inv ≫ f := Spec.map_preimage _
  let := b.hom.toAlgebra
  have ft : LocallyOfFiniteType (Spec.map b) := by rw [hb]; infer_instance
  have : Algebra.FiniteType k B := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k B›
  let P := MvPolynomial (Fin n) ℤ
  let u := specMap (algebraMap ℤ k)
  let v := specMap (algebraMap ℤ P)
  have : LocallyOfFiniteType v := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℤ P))
  obtain ⟨Q,q,j,hq,hj,hjq⟩ := exists_arithmetic_ambient v
  let j' : pullback u v ⟶ pullback u q :=
    pullback.lift (pullback.fst u v) (pullback.snd u v ≫ j) (by rw [Category.assoc, hjq, pullback.condition])
  have h : IsPullback (pullback.snd u v) j' j (pullback.snd u q) := by
    apply IsPullback.of_bot _ (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback u q).flip
    rw [show j' ≫ pullback.fst u q = pullback.fst u v from pullback.lift_fst _ _ _, hjq]
    exact (IsPullback.of_hasPullback u v).flip
  have : IsImmersion j' := MorphismProperty.of_isPullback h hj
  let θ := (φ.comp (MvPolynomial.algebraTensorAlgEquiv ℤ k).toAlgHom).toRingHom
  have hθ : Function.Surjective θ := hφ.comp (MvPolynomial.algebraTensorAlgEquiv ℤ k).surjective
  let c := Spec.map (CommRingCat.ofHom θ) ≫ (pullbackSpecIso ℤ k P).inv
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom θ)) := IsClosedImmersion.spec_of_surjective _ hθ
  have hc : IsClosedImmersion c := IsClosedImmersion.comp _ _
  let a := X.isoSpec.hom ≫ c ≫ j'
  have : IsImmersion a := inferInstanceAs (IsImmersion (X.isoSpec.hom ≫ c ≫ j'))
  let z := pullback.fst u q
  have hcz : c ≫ pullback.fst u v = Spec.map b := by
    rw [show c = _ from rfl, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    congr 1
    ext x
    exact (φ.comp (MvPolynomial.algebraTensorAlgEquiv ℤ k).toAlgHom).commutes x
  have hf : a ≫ z = f := by
    change (X.isoSpec.hom ≫ c ≫ j') ≫ pullback.fst u q = f
    rw [Category.assoc, Category.assoc, show j' ≫ pullback.fst u q = _ from pullback.lift_fst _ _ _,
      hcz, hb, Iso.hom_inv_id_assoc]
  obtain ⟨hQ⟩ := hq
  exact ⟨_,z,a,⟨hQ.of_isPullback (IsPullback.of_hasPullback u q).flip⟩,inferInstance,hf⟩

/-- The projective ambient of a finite-type affine chart is proper over the base. -/
theorem exists_affine_proper_ambient {k : Type} [CommRing k] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (P : Scheme.{0}) (q : P ⟶ Spec (.of k)) (j : X ⟶ P),
      IsProper q ∧ IsImmersion j ∧ j ≫ q = f := by
  obtain ⟨P,q,j,_,hi,hj⟩ := exists_affine_projective_ambient f
  exact ⟨P,q,j,inferInstance,hi,hj⟩

end New.ModelDescent
