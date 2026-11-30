import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw

/-! # Universal coordinates of sections on a constant family -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

namespace New.WeakNeron.TorsionPolarization
open CubePerf

variable {R S : Type} [CommRing R] [CommRing S] {Y Z : Scheme} {ι : Type}

/-- Sections whose pullbacks form a basis over each marked affine base change. -/
structure UniversalSectionBasis (f : Y ⟶ Spec (.of R)) (L : LineBundle Y ι) where
  rank : ℕ
  basisSection : Fin rank → Sec L
  coord {A : Type} [CommRing A] (g : R →+* A) {Y' : Scheme} {π : Y' ⟶ Y}
    {f' : Y' ⟶ Spec (.of A)} :
    IsPullback π f' f (specMap g) → ∀ s : Sec (L.pull π),
    ∃! c : Fin rank → A, ∀ i, s.f i =
      ∑ j, cst f' (π ⁻¹ᵁ L.opens i) (c j) * (π.app (L.opens i)).hom ((basisSection j).f i)

variable {L : LineBundle Y ι} {f : Y ⟶ Spec (.of R)} {f' : Z ⟶ Spec (.of S)}

/-- Restriction on an inverse image commutes with pulling a regular function. -/
theorem pullRestriction (π : Z ⟶ Y) {U V : Y.Opens} (h : U ≤ V) (a : Γ(Y,V)) :
    (π.app U).hom (rs Y h a) = rs Z (π.preimage_mono h) ((π.app V).hom a) :=
  congrArg (fun q ↦ q.hom a) (π.naturality (homOfLE h).op)

/-- Pulling a line bundle pulls its transition units on the corresponding double opens. -/
theorem pullTransition (π : Z ⟶ Y) (L : LineBundle Y ι) (i j : ι) :
    (transUnit (L.pull π) i j).val =
      (π.app (L.opens i ⊓ L.opens j)).hom (transUnit L i j).val := by
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  have ht' : LandsIn t (π ⁻¹ᵁ (L.opens i ⊓ L.opens j)) := ht
  rw [ofSection_transUnit (L.pull π) i j ht]
  have e := PointFn.ofSection_appLE π le_rfl (transUnit L i j).val ht'
  rw [← Scheme.Hom.app_eq_appLE] at e
  exact (ofSection_transUnit L i j (landsIn_preimage.1 ht')).symm.trans e.symm

/-- Pullback of a sheaf section in its given local trivializations. -/
def pullSheafSection (π : Z ⟶ Y) (s : Sec L) : Sec (L.pull π) where
  f i := (π.app (L.opens i)).hom (s.f i)
  compat i j := by
    rw [pullTransition]
    exact (pullRestriction π (U := L.opens i ⊓ L.opens j) inf_le_left _).symm.trans <| by
      rw [s.compat, map_mul, pullRestriction π (U := L.opens i ⊓ L.opens j) inf_le_right]
      rfl

/-- A universal basis over the ground ring remains universal over every marked base change. -/
def UniversalSectionBasis.pull (B : UniversalSectionBasis f L) {g : R →+* S} {π : Z ⟶ Y}
    (h : IsPullback π f' f (specMap g)) : UniversalSectionBasis f' (L.pull π) where
  rank := B.rank
  basisSection j := pullSheafSection π (B.basisSection j)
  coord := by
    intro A _ φ W q t ht s
    have hc := ht.paste_horiz h
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hc
    have H := B.coord (φ.comp g) hc s
    simp only [Scheme.Hom.comp_app, CommRingCat.hom_comp, RingHom.comp_apply] at H
    exact H

end New.WeakNeron.TorsionPolarization
