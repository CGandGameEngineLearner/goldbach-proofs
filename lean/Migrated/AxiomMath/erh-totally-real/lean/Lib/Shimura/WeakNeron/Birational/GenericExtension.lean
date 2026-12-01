import Lib.Shimura.WeakNeron.Birational.Calculus
import Lib.Shimura.AbelianScheme.CubeDvrExtension
import Lib.General.Algebra.RegularLocal.RegularSmooth

/-! # Extending the generic identification into a weak Néron family -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
namespace New.WeakNeron
set_option backward.isDefEq.respectTransparency false

theorem fromSpecStalk_comp {X : Scheme.{0}} {B : CommRingCat.{0}} (p : X ⟶ Spec B) (x : X) :
    X.fromSpecStalk x ≫ p =
      Spec.map ((Scheme.ΓSpecIso B).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x trivial) := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, ← cancel_epi (Scheme.ΓSpecIso B).inv,
    ← Scheme.ΓSpecIso_inv_naturality]
  simp

theorem isDominant_fromSpecStalk (X : Scheme.{0}) [IsIntegral X] (x : X) : IsDominant (X.fromSpecStalk x) := by
  refine ⟨?_⟩
  have h : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec X).specializes trivial
  have h2 : Dense ({genericPoint X} : Set X) := by
    rw [dense_iff_closure_eq]; exact genericPoint_spec X
  exact h2.mono (Set.singleton_subset_iff.2 h)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {A : Over (Spec (.of K))}

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

omit [IsFractionRing R K] in
theorem isIntegral_special_fibre (N : Model R A) (hN : N.Irr) :
    IsIntegral (pullback N.Y.hom (specMap (IsLocalRing.residue R))) := by
  have := N.smooth
  have hs := IsPullback.of_hasPullback N.Y.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  set i := pullback.fst N.Y.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) with hi
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : IsClosedImmersion i := by rw [hi]; infer_instance
  let q := pullback.snd N.Y.hom (specMap (IsLocalRing.residue R))
  have : Smooth q := inferInstanceAs (Smooth (pullback.snd _ _))
  have (x : ↥(pullback N.Y.hom (specMap (IsLocalRing.residue R)))) :=
    RegularLocal.isDomain_stalk_of_smooth_field q x
  have := isReduced_of_isReduced_stalk (pullback N.Y.hom (specMap (IsLocalRing.residue R)))
  have hr : Set.range i = N.sp := Set.ext fun x => CubePerf.DvrExt.mem_range_special hs x
  have : IrreducibleSpace ↥(pullback N.Y.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
    have h1 : IrreducibleSpace (Set.range i) := by
      rw [hr]; exact Subtype.irreducibleSpace hN
    exact i.isClosedEmbedding.isEmbedding.toHomeomorph.symm.surjective.irreducibleSpace
      i.isClosedEmbedding.isEmbedding.toHomeomorph.symm.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced _

omit [IsFractionRing R K] in
theorem exists_dvr_point (N : Model R A) [IsIntegral N.Y.left] (hN : N.Irr) {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ y ∈ N.sp, IsDiscreteValuationRing (N.Y.left.presheaf.stalk y) ∧
      Irreducible (((Scheme.ΓSpecIso (.of R)).inv ≫ N.Y.hom.appTop ≫
        N.Y.left.presheaf.germ ⊤ y trivial).hom ϖ) := by
  let i := pullback.fst N.Y.hom (specMap (IsLocalRing.residue R))
  have := N.smooth
  have hs := IsPullback.of_hasPullback N.Y.hom (specMap (IsLocalRing.residue R))
  have hr : Set.range i = N.sp := Set.ext fun x => CubePerf.DvrExt.mem_range_special hs x
  have := isIntegral_special_fibre N hN
  exact ⟨i (genericPoint _), hr.le ⟨_, rfl⟩, CubePerf.DvrExt.isDiscreteValuationRing_stalk_generic hϖ hs⟩

/-- Any generic morphism into a weak Néron family extends on an open meeting
the irreducible special fibre of a smooth source model. -/
theorem exists_defAt_of_weakNeron_map {B : Over (Spec (.of K))} [IsIntegral A.left]
    (I : Type) (M : I → Model R B) (hM : HasWeakNeronLifting M)
    (N : Model R A) (hN : N.Irr) (f : A ⟶ B) : ∃ i, ∃ y ∈ N.sp, DefAt N (M i) f y := by
  have := N.smooth
  have hK := GI.isPullback_j N
  have : IsIntegral N.Y.left := CubePerf.DvrExt.isIntegral_of_generic_fibre hK
  have : IsOpenImmersion N.j := CubePerf.DvrExt.isOpenImmersion_generic hK
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨y, hy, hd, hi⟩ := exists_dvr_point N hN hϖ
  let ψ := (Scheme.ΓSpecIso (.of R)).inv ≫ N.Y.hom.appTop ≫ N.Y.left.presheaf.germ ⊤ y trivial
  let R' : Type := N.Y.left.presheaf.stalk y
  let K' : Type := FractionRing R'
  let : Algebra R R' := ψ.hom.toAlgebra
  let s : Spec (.of R') ⟶ N.Y.left := N.Y.left.fromSpecStalk y
  have hs : s ≫ N.Y.hom = specMap (algebraMap R R') := fromSpecStalk_comp N.Y.hom y
  have hi' : Irreducible (algebraMap R R' ϖ) := hi
  have := CubePerf.DvrExt.isLocalization_away (K := K) hϖ
  have hu : IsUnit (((algebraMap R' K').comp (algebraMap R R')) ϖ) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective R' K')).2 hi'.ne_zero).isUnit
  let k : K →+* K' := IsLocalization.Away.lift ϖ hu
  have hk : specMap k ≫ specMap (algebraMap R K) = specMap ((algebraMap R' K').comp (algebraMap R R')) := by
    rw [← Spec.map_comp, ← IsLocalization.Away.lift_comp ϖ (S := K) hu]; rfl
  have hw : (specMap (algebraMap R' K') ≫ s) ≫ N.Y.hom = specMap k ≫ specMap (algebraMap R K) := by
    rw [hk, Category.assoc, hs, ← Spec.map_comp]; rfl
  let a := hK.lift _ _ hw
  have ha : a ≫ N.j = specMap (algebraMap R' K') ≫ s := hK.lift_fst _ _ _
  have ha' : a ≫ A.hom = specMap k := hK.lift_snd _ _ _
  obtain ⟨i, b, hb, hb'⟩ := hM R' K' (by
    rw [hϖ.maximalIdeal_eq, hi'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]) (a ≫ f.left)
    (by rw [Category.assoc, Over.w_assoc, ← Category.assoc, ha', hk])
  have := (M i).smooth
  have := (M i).sep
  obtain ⟨U, hU, g, h₁, h₂⟩ := spread_out_of_isGermInjective' N.Y.hom (M i).Y.hom (x := y) b (hb.trans hs.symm)
  refine ⟨i, y, hy, U, g, hU, h₂, ?_⟩
  let t : Spec (.of R') ⟶ U.toScheme := U.fromSpecStalkOfMem y hU
  have ht : t ≫ U.ι = s := Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  have hP := isPullback_morphismRestrict N.j U
  have hc : a ≫ N.j = (specMap (algebraMap R' K') ≫ t) ≫ U.ι := by rw [ha, Category.assoc, ht]
  let c := hP.lift _ _ hc.symm
  have hc₁ : c ≫ (N.j ⁻¹ᵁ U).ι = a := hP.lift_snd _ _ _
  have hc₂ : c ≫ (N.j ∣_ U) = specMap (algebraMap R' K') ≫ t := hP.lift_fst _ _ _
  have : IsDominant s := isDominant_fromSpecStalk _ _
  have : IsSchemeTheoreticallyDominant (specMap (algebraMap R' K')) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective R' K')
  have : IsDominant (c ≫ (N.j ⁻¹ᵁ U).ι ≫ N.j) := by
    rw [← Category.assoc, hc₁, ha]; infer_instance
  have : IsDominant c := IsDominant.of_comp_of_isOpenImmersion c ((N.j ⁻¹ᵁ U).ι ≫ N.j)
  refine ext_of_isDominant_of_isSeparated (M i).Y.hom ?_ c ?_
  · simp only [Category.assoc, h₂, Model.j_hom, Over.w_assoc]
    rw [morphismRestrict_ι_assoc, Model.j_hom]
  · rw [← Category.assoc, hc₂, ← Category.assoc, hc₁, ← Category.assoc a, ← hb', Category.assoc]
    exact congrArg _ h₁.symm

theorem exists_defAt_of_weakNeron (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (A : Over (Spec (.of K))) [IsIntegral A.left] (I : Type) (M : I → Model R A) (hM : HasWeakNeronLifting M) (N : Model R A) (hN : N.Irr) : ∃ i, ∃ y ∈ N.sp, DefAt N (M i) (𝟙 A) y := by
  exact exists_defAt_of_weakNeron_map I M hM N hN (𝟙 A)

end New.WeakNeron
