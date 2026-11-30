import Lib.Shimura.WeakNeron.ProperModelPrereqs
import Lib.Shimura.WeakNeron.TorsionPolarization.ChowFunctions
import Lib.Shimura.WeakNeron.TorsionPolarization.FrameDescent
import Lib.Shimura.WeakNeron.TorsionPolarization.GeometricallyIntegral
import Lib.Shimura.AbelianScheme.CubeFromPerf
import Lib.Shimura.AbelianScheme.CubeFrameModification
import Lib.Shimura.WeakNeron.TorsionDegree.AbelianBound

/-! # The field cube from global sections on a projective Chow modification

The square of the specified field group has a normal total space, so global functions descend
from its birational projective modification. This continues to hold on its constant family
over every affine chart and after every scalar extension. Matrices computing the sections
of the line and its dual on the constant projective family supply the frame tests. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
namespace New.WeakNeron.TorsionPolarization
open CubePerf

/-- The flat projective perfect-complex statement over a Noetherian affine base. -/
def FlatProjectivePerf : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (.of R))
    [Flat f] [Variety.HasProjEmbedding f] {ι : Type} (L : LineBundle Y ι), Nonempty (Perf f L)

/-- Universal section matrices only on constant integral projective varieties, with base
a smooth Noetherian integral affine scheme over the ground field. -/
def ConstantProjectiveSectionMatrix : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Algebra k R] [Algebra.Smooth k R]
    (Y₀ : Scheme.{0}) [IsIntegral Y₀] (f₀ : Y₀ ⟶ Spec (.of k)) [Variety.HasProjEmbedding f₀]
    {Y : Scheme.{0}} {p : Y ⟶ Y₀} {f : Y ⟶ Spec (.of R)},
    IsPullback p f f₀ (specMap (algebraMap k R)) →
      ∀ {ι : Type} (L : LineBundle Y ι), Nonempty (SectionMatrix f L)

private theorem flat_over_field {k : Type} [Field k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) :
    Flat f := by
  have : IsZariskiLocalAtSource @Flat := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) Y.affineCover).2 fun i ↦ ?_
  let a := (Spec.preimage (Y.affineCover.f i ≫ f)).hom
  have e : Spec.map (CommRingCat.ofHom a) = Y.affineCover.f i ≫ f := Spec.map_preimage _
  apply (congrArg (fun m ↦ Flat m) e).mp
  have hflat {C : Type} [CommRing C] (a : k →+* C) : a.Flat := by
    let := a.toAlgebra
    exact (inferInstance : Module.Flat k C)
  exact Flat.SpecMap_iff.mpr (hflat a)

private theorem exists_square_baseChange {S T : Scheme.{0}} (b : T ⟶ S) (A : Over S) :
    ∃ p : ((Over.pullback b).obj A ⊗ (Over.pullback b).obj A).left ⟶ (A ⊗ A).left,
      IsPullback p ((Over.pullback b).obj A ⊗ (Over.pullback b).obj A).hom (A ⊗ A).hom b := by
  let F := Over.pullback b
  let u := (Functor.LaxMonoidal.μ F A A).left
  refine ⟨u ≫ pullback.fst (A ⊗ A).hom b, ?_⟩
  have hw := Over.w (Functor.LaxMonoidal.μ F A A)
  have : IsIso u := (Over.forget T).map_isIso (Functor.LaxMonoidal.μ F A A)
  rw [← hw]
  exact (IsPullback.of_hasPullback (A ⊗ A).hom b).of_iso (asIso u).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [u,F]) (by simp [u,F]) (by simp) (by simp)

/-- A universal matrix for sections on a constant projective family and its dual
suffices for the theorem of the cube on every abelian variety over the ground field. -/
theorem field_cube_of_constantProjectiveSectionMatrix (hM : ConstantProjectiveSectionMatrix)
    (k : Type) [Field k] [IsAlgClosed k] : TheoremOfTheCube (Spec (.of k)) := by
  intro A _ c
  let G := A ⊗ A
  have : IsIntegral G.left := IsAbelianScheme.isIntegral_over_field G
  obtain ⟨Y,_,π,hpr,_,hemb,U,i,_,_,hi⟩ := Prereqs.exists_birational_projective_cover G.hom
  have hπ (V : G.left.Opens) : IsIso (π.app V) :=
    isIso_app_of_normal_stalks π i hi (fun x ↦ by
      have := RegularLocal.isRegularLocalRing_stalk_of_smooth G.hom x
      exact RegularLocal.IsRegularLocalRing.isIntegrallyClosed _) V
  have hgeom : GeometricallyIntegral (π ≫ G.hom) := geometricallyIntegral_of_algClosed _
  apply cubeLaw_of_frameLocusTest A _ globalFns c
  intro R _ j _ κ L
  rcases subsingleton_or_nontrivial R with hs | hn
  · exact FrameLocusTest.of_subsingleton _ _
  have : IsIntegral A.left := IsAbelianScheme.isIntegral_over_field A
  have : IsDomain R := (affine_isIntegral_iff (.of R)).mp (isIntegral_of_isOpenImmersion j)
  let b := j ≫ A.hom
  let α := (Spec.preimage b).hom
  have eb : Spec.map (CommRingCat.ofHom α) = b := Spec.map_preimage b
  let _ := α.toAlgebra
  have : Algebra.Smooth k R := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom α)).mp
    rw [eb]
    infer_instance
  let B := (Over.pullback b).obj A
  let X := B ⊗ B
  obtain ⟨p,hp⟩ := exists_square_baseChange b A
  have hs : IsPullback p X.hom G.hom (Spec.map (CommRingCat.ofHom α)) := by
    rw [eb]
    exact hp
  let a := pullback.fst π p
  let u := pullback.snd π p
  have hu : IsPullback a u π p := IsPullback.of_hasPullback _ _
  have hY := hu.paste_vert hs
  have : Variety.HasProjEmbedding (u ≫ X.hom) := by
    obtain ⟨hN⟩ := hemb
    exact ⟨hN.of_isPullback hY⟩
  have : GeometricallyIntegral (u ≫ X.hom) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) hY hgeom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsNoetherianRing R := isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian j)
  exact FrameLocusTest.of_modification X.hom L u
    (.of_sectionMatrix _ _ (hM k R Y _ hY (L.pull u)) (hM k R Y _ hY (L.pull u).inv))
    (hasFrame_iff_of_field_modification hs hu hπ L)

/-- The full projective perfect-complex input supplies the section matrices on constant
families by flat base change from the ground field. -/
theorem constantProjectiveSectionMatrix_of_flatProjectivePerf (hPerf : FlatProjectivePerf) :
    ConstantProjectiveSectionMatrix := by
  intro k _ _ R _ _ _ _ _ Y₀ _ f₀ emb Y p f h ι L
  obtain ⟨hN⟩ := emb
  have : Variety.HasProjEmbedding f := ⟨hN.of_isPullback h⟩
  have : Flat f := MorphismProperty.of_isPullback (P := @Flat) h (flat_over_field f₀)
  exact (hPerf R Y f L).map Perf.toSectionMatrix

/-- The prime-to-characteristic torsion bound for proper groups follows from the universal
section matrices on these constant projective varieties. -/
theorem abelianTorsionDegree_of_constantProjectiveSectionMatrix (hM : ConstantProjectiveSectionMatrix) :
    ProperTorsion.AbelianTorsionDegree :=
  TorsionDegree.abelianTorsionDegree_of_field_cube (fun k _ _ ↦ field_cube_of_constantProjectiveSectionMatrix hM k)

/-- Flat projective perfect complexes supply the field cube. -/
theorem field_cube_of_flatProjectivePerf (hPerf : FlatProjectivePerf)
    (k : Type) [Field k] [IsAlgClosed k] : TheoremOfTheCube (Spec (.of k)) :=
  field_cube_of_constantProjectiveSectionMatrix (constantProjectiveSectionMatrix_of_flatProjectivePerf hPerf) k

/-- The prime-to-characteristic count on the actual abelian quotient follows from the same
single projective cohomology statement. -/
theorem abelianTorsionDegree_of_flatProjectivePerf (hPerf : FlatProjectivePerf) :
    ProperTorsion.AbelianTorsionDegree :=
  TorsionDegree.abelianTorsionDegree_of_field_cube (fun k _ _ ↦ field_cube_of_flatProjectivePerf hPerf k)

end New.WeakNeron.TorsionPolarization
