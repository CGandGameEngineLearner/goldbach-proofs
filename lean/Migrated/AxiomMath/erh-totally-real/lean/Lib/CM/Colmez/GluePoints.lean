import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Points of a scheme glue along a standard cover of an affine scheme

Let `R` be a ring and `f j` elements of `R` generating the unit ideal, `S j` a localisation of
`R` away from `f j`. A family of points `y j : Spec (S j) ⟶ X` of a scheme `X` that agree on
every common target (for every ring `D` with maps `S i ⟶ D`, `S j ⟶ D` that agree on `R`) comes
from exactly one point `Spec R ⟶ X` (`New.exists_unique_point_of_span_eq_top`). The same over a
base scheme (`New.exists_unique_over_point_of_span_eq_top`).

No separatedness of `X` is used: the opens `Spec (S j)` cover `Spec R`
(`PrimeSpectrum.localization_away_comap_range`), their pairwise fibre products are affine, and
morphisms glue along an open cover (`Scheme.Cover.glueMorphisms`).

Used for the Lie lattice of a group scheme over the integers of a number field (`R = 𝓞 K[ε]`):
tangent vectors given on the members of a standard cover glue to a tangent vector.
-/

namespace New

open CategoryTheory AlgebraicGeometry CommRingCat Limits

variable {R : Type} [CommRing R] {J : Type} (f : J → R)
  (S : J → Type) [∀ j, CommRing (S j)] [∀ j, Algebra R (S j)]
  [∀ j, IsLocalization.Away (f j) (S j)]

/-- The open cover of `Spec R` by the spectra of localisations `S j` of `R` away from elements
`f j` that generate the unit ideal. -/
noncomputable abbrev awayCover (hf : Ideal.span (Set.range f) = ⊤) : (Spec (of R)).OpenCover :=
  Scheme.Cover.mkOfCovers J (fun j ↦ Spec (of (S j)))
    (fun j ↦ Spec.map (ofHom (algebraMap R (S j))))
    (fun x ↦ by
      have hx : ∃ j, f j ∉ x.asIdeal := by
        by_contra! hc
        exact x.2.ne_top (by rwa [← top_le_iff, ← hf, Ideal.span_le, Set.range_subset_iff])
      obtain ⟨j, hj⟩ := hx
      have hr := PrimeSpectrum.localization_away_comap_range (S j) (f j)
      obtain ⟨y, hy⟩ := (eq_iff_iff.mp congr(x ∈ $hr)).mpr hj
      exact ⟨j, y, hy⟩)
    (fun j ↦ IsOpenImmersion.of_isLocalization (f j))

/-- **Points glue along a standard cover.** If `f j` generate the unit ideal of `R` and `S j`
is a localisation of `R` away from `f j`, then points `y j : Spec (S j) ⟶ X` that agree on every
common target come from exactly one point `Spec R ⟶ X`. -/
theorem exists_unique_point_of_span_eq_top (X : Scheme) (hf : Ideal.span (Set.range f) = ⊤)
    (y : ∀ j, Spec (of (S j)) ⟶ X)
    (h : ∀ (i j : J) (D : CommRingCat) (a : of (S i) ⟶ D) (b : of (S j) ⟶ D),
      ofHom (algebraMap R (S i)) ≫ a = ofHom (algebraMap R (S j)) ≫ b →
        Spec.map a ≫ y i = Spec.map b ≫ y j) :
    ∃! Y : Spec (of R) ⟶ X, ∀ j, Spec.map (ofHom (algebraMap R (S j))) ≫ Y = y j := by
  let 𝒰 := awayCover f S hf
  have hglue : ∀ i j : J,
      pullback.fst (Spec.map (ofHom (algebraMap R (S i)))) (Spec.map (ofHom (algebraMap R (S j)))) ≫
        y i = pullback.snd (Spec.map (ofHom (algebraMap R (S i))))
          (Spec.map (ofHom (algebraMap R (S j)))) ≫ y j := by
    intro i j
    generalize hφ : Spec.map (ofHom (algebraMap R (S i))) = φ
    generalize hψ : Spec.map (ofHom (algebraMap R (S j))) = ψ
    rw [← cancel_epi (pullback φ ψ).isoSpec.inv]
    have ha := Spec.map_preimage ((pullback φ ψ).isoSpec.inv ≫ pullback.fst φ ψ)
    have hb := Spec.map_preimage ((pullback φ ψ).isoSpec.inv ≫ pullback.snd φ ψ)
    rw [← Category.assoc, ← Category.assoc, ← ha, ← hb]
    apply h
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ha, hb, Category.assoc, Category.assoc, hφ, hψ]
    exact congrArg _ pullback.condition
  refine ⟨𝒰.glueMorphisms y hglue, fun j ↦ 𝒰.ι_glueMorphisms y hglue j, fun Y hY ↦ ?_⟩
  refine 𝒰.hom_ext _ _ fun j ↦ ?_
  rw [𝒰.ι_glueMorphisms y hglue j]
  exact hY j

/-- **Points over a base glue along a standard cover.** The statement of
`exists_unique_point_of_span_eq_top` for points of a scheme `X` over a base `B`, over a fixed
`b : Spec R ⟶ B`. -/
theorem exists_unique_over_point_of_span_eq_top {B : Scheme} (X : Over B)
    (hf : Ideal.span (Set.range f) = ⊤) (b : Spec (of R) ⟶ B)
    (y : ∀ j, Over.mk (Spec.map (ofHom (algebraMap R (S j))) ≫ b) ⟶ X)
    (h : ∀ (i j : J) (D : CommRingCat) (a : of (S i) ⟶ D) (c : of (S j) ⟶ D),
      ofHom (algebraMap R (S i)) ≫ a = ofHom (algebraMap R (S j)) ≫ c →
        Spec.map a ≫ (y i).left = Spec.map c ≫ (y j).left) :
    ∃! Y : Over.mk b ⟶ X, ∀ j,
      (Over.homMk (Spec.map (ofHom (algebraMap R (S j)))) :
        Over.mk (Spec.map (ofHom (algebraMap R (S j))) ≫ b) ⟶ Over.mk b) ≫ Y = y j := by
  obtain ⟨Y, hY, hYu⟩ := exists_unique_point_of_span_eq_top f S X.left hf (fun j ↦ (y j).left) h
  have hbase : Y ≫ X.hom = b := by
    refine (awayCover f S hf).hom_ext _ _ fun (j : J) ↦ ?_
    change Spec.map (ofHom (algebraMap R (S j))) ≫ Y ≫ X.hom = _
    rw [← Category.assoc, hY j]
    exact Over.w (y j)
  refine ⟨Over.homMk Y hbase, fun j ↦ Over.OverMorphism.ext (hY j), fun Z hZ ↦ ?_⟩
  refine Over.OverMorphism.ext (hYu Z.left fun j ↦ ?_)
  exact congrArg CommaMorphism.left (hZ j)

end New
