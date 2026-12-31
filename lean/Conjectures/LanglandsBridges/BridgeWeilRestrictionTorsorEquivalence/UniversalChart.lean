import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Points

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace WRT

set_option maxHeartbeats 400000 in
theorem affinePull {Y : Scheme.{0}} {B : Type} [CommRing B] (f : Spec (.of B) ⟶ Y)
    (A : Over Y) [Smooth A.hom] [IsAffineHom A.hom] (s : Spec (.of B) ⟶ A.left)
    (hs : s ≫ A.hom = f) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra B C) (_ : Algebra.Smooth B C)
      (_ : Module.FaithfullyFlat B C) (v : Spec (.of C) ⟶ A.left),
      IsPullback (Spec.map (CommRingCat.ofHom (algebraMap B C))) v f A.hom := by
  let T := pullback f A.hom
  let p := pullback.fst f A.hom
  haveI : IsAffine T := isAffine_of_isAffineHom p
  let C := CommRingCat.of Γ(T, ⊤)
  let e : Spec C ≅ T := T.isoSpec.symm
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (e.hom ≫ p)
  have he : Smooth (Spec.map φ) := by rw [hφ]; infer_instance
  have hsur : Surjective (Spec.map φ) := by
    let r : Spec (.of B) ⟶ T := pullback.lift (𝟙 _) s (by simpa using hs.symm)
    have hr : (r ≫ e.inv) ≫ Spec.map φ = 𝟙 _ := by
      rw [hφ, Category.assoc, Iso.inv_hom_id_assoc]
      exact pullback.lift_fst .. 
    rw [surjective_iff]
    exact fun x => ⟨(r ≫ e.inv) x, by rw [← Scheme.Hom.comp_apply, hr]; rfl⟩
  have hff := (flat_and_surjective_SpecMap_iff φ).mp ⟨inferInstance, hsur⟩
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at he
  letI : Algebra B C := φ.hom.toAlgebra
  refine ⟨C, inferInstance, inferInstance, RingHom.smooth_algebraMap.mp he,
    RingHom.faithfullyFlat_algebraMap_iff.mp hff, e.hom ≫ pullback.snd f A.hom, ?_⟩
  change IsPullback (Spec.map φ) _ _ _
  refine IsPullback.of_iso_pullback ⟨?_⟩ e hφ.symm rfl
  rw [hφ, Category.assoc, Category.assoc]
  exact congrArg (fun z => e.hom ≫ z) pullback.condition

variable {Y : Scheme.{0}} {R B C D : Type} [CommRing R] [CommRing B] [CommRing C]
    [CommRing D] [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C] [Algebra R D]

theorem liftPoint (g : Spec (.of R) ⟶ Y) (A : Over Y)
    (v : sp g C ⟶ A)
    (hp : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap B C))) v.left
      (sp g B).hom A.hom)
    (φ : B →ₐ[R] D) (y : sp g D ⟶ A) :
    ∃! k : C →ₐ[R] D, (∀ b, k (algebraMap B C b) = φ b) ∧ sm g k ≫ v = y := by
  let w := (sm g φ).left
  have hw : w ≫ (sp g B).hom = y.left ≫ A.hom := (Over.w (sm g φ)).trans (Over.w y).symm
  obtain ⟨k,hk⟩ := Spec.map_surjective (hp.lift w y.left hw)
  have he : CommRingCat.ofHom (algebraMap B C) ≫ k = CommRingCat.ofHom φ.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, hk]
    exact hp.lift_fst w y.left hw
  have hke (b : B) : k.hom (algebraMap B C b) = φ b :=
    congrArg (fun l => CommRingCat.Hom.hom l b) he
  let a : C →ₐ[R] D :=
    { k.hom with
      commutes' := fun r => by
        change k.hom (algebraMap R C r) = _
        rw [IsScalarTower.algebraMap_apply R B C, hke, φ.commutes] }
  refine ⟨a, ⟨hke, ?_⟩, ?_⟩
  · apply Over.OverMorphism.ext
    change Spec.map k ≫ v.left = _
    rw [hk]
    exact hp.lift_snd w y.left hw
  · rintro a' ⟨h₁,h₂⟩
    have he' : CommRingCat.ofHom a'.toRingHom = k := by
      apply Spec.map_injective
      rw [hk]
      apply hp.hom_ext
      · refine Eq.trans ?_ (hp.lift_fst w y.left hw).symm
        rw [← Spec.map_comp]
        have h : CommRingCat.ofHom (algebraMap B C) ≫ CommRingCat.ofHom a'.toRingHom =
            CommRingCat.ofHom φ.toRingHom := by
          ext b
          exact h₁ b
        rw [h]
        rfl
      · exact (congrArg Over.Hom.left h₂).trans (hp.lift_snd w y.left hw).symm
    exact AlgHom.ext fun x => congrArg (fun l => CommRingCat.Hom.hom l x) he'

end WRT
