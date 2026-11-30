import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw
import Lib.Shimura.WeakNeron.TorsionPolarization.FlatFunctions

/-! # Descent of line-bundle frames along a modification

An isomorphism on the sections of every open descends frame coordinates and their
transition law. For a modification of a scheme over a field this continues to hold
over every scalar extension of a constant family, since the composite scalar map
from the field is flat.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.CubePerf

namespace New.WeakNeron.TorsionPolarization

variable {X Y X₀ Y₀ : Scheme.{0}} {ι : Type}

private theorem app_restrict (u : Y ⟶ X) {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
    (u.app V).hom (rs X h s) = rs Y (u.preimage_mono h) ((u.app U).hom s) := by
  exact congrArg (fun q ↦ q.hom s) (u.naturality (homOfLE h).op)

private theorem app_transUnit (L : LineBundle X ι) (u : Y ⟶ X) (i j : ι) :
    (u.app (L.opens i ⊓ L.opens j)).hom (transUnit L i j).val =
      (transUnit (L.pull u) i j).val := by
  rw [Scheme.Hom.app_eq_appLE]
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  rw [PointFn.ofSection_appLE u _ _ ht]
  exact (ofSection_transUnit L i j (landsIn_preimage.1 ht)).trans
    (ofSection_transUnit (L.pull u) i j ht).symm

/-- A morphism inducing an isomorphism on the functions of each open detects global frames. -/
theorem hasFrame_pull_iff_of_isIso_app (L : LineBundle X ι) (u : Y ⟶ X)
    (h : ∀ V, IsIso (u.app V)) : HasFrame (L.pull u) ↔ HasFrame L := by
  constructor
  · intro H
    obtain ⟨t,ht⟩ := (hasFrame_iff_exists_unitSec _).1 H
    let e (i : ι) := (asIso (u.app (L.opens i))).commRingCatIsoToRingEquiv
    let s (i : ι) : Γ(X, L.opens i)ˣ := Units.map (e i).symm.toMonoidHom (t i)
    have liftVal (i : ι) : (u.app (L.opens i)).hom (s i).val = (t i).val :=
      (e i).apply_symm_apply _
    refine (hasFrame_iff_exists_unitSec _).2 ⟨s, fun i j ↦ ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (u.app (L.opens i ⊓ L.opens j))).1
    rw [map_mul, app_restrict, app_restrict, app_transUnit, liftVal, liftVal]
    exact ht i j
  · rintro ⟨s,hs⟩
    exact ⟨_,hs.pull u⟩

/-- Frame detection for a modification of a constant family over a field is preserved
after every further scalar extension, including non-flat extensions of the chart ring. -/
theorem hasFrame_iff_of_field_modification {k R : Type} [Field k] [CommRing R]
    {i : k →+* R} {f₀ : X₀ ⟶ Spec (.of k)} {p : X ⟶ X₀} {f : X ⟶ Spec (.of R)}
    {π : Y₀ ⟶ X₀} {a : Y ⟶ Y₀} {u : Y ⟶ X} [QuasiCompact π] [QuasiSeparated π]
    (hs : IsPullback p f f₀ (Spec.map (CommRingCat.ofHom i))) (hu : IsPullback a u π p)
    (hπ : ∀ V, IsIso (π.app V)) (L : LineBundle X ι) :
    ∀ (A : Type) [CommRing A] (g : R →+* A),
      HasFrame (L.pull (pullback.fst f (Spec.map (CommRingCat.ofHom g)))) ↔
        HasFrame ((L.pull u).pull (pullback.fst (u ≫ f) (Spec.map (CommRingCat.ofHom g)))) := by
  intro A _ g
  let b := Spec.map (CommRingCat.ofHom g)
  let v : pullback (u ≫ f) b ⟶ pullback f b :=
    pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  have hv : IsPullback (pullback.fst (u ≫ f) b) v u (pullback.fst f b) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (.of_hasPullback f b)
    rw [pullback.lift_snd]
    exact .of_hasPullback _ _
  have hb : Flat (b ≫ Spec.map (CommRingCat.ofHom i)) := by
    dsimp only [b]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    let _ := (g.comp i).toAlgebra
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat k A)))
  have : Flat (pullback.fst f b ≫ p) := MorphismProperty.of_isPullback (P := @Flat)
    ((IsPullback.of_hasPullback f b).paste_horiz hs).flip hb
  have h := (hasFrame_pull_iff_of_isIso_app (L.pull (pullback.fst f b)) v
    (isIso_app_of_flat_baseChange (hv.paste_horiz hu) hπ)).symm
  rwa [← LineBundle.pull_comp, ← hv.w, LineBundle.pull_comp] at h

end New.WeakNeron.TorsionPolarization
