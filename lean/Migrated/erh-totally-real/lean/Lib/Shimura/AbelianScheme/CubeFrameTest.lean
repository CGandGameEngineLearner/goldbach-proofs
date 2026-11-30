import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw

/-! The field locus and the finitely generated local ideal that detect fibrewise trivializations
of a line bundle. Both constructions are invariant under pullback which reflects frames after
every scalar extension. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace New.CubePerf

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}

/-- Field points at which a base change admits a frame. -/
def frameFibreLocus (f : X ⟶ Spec (.of R)) (L : LineBundle X ι) : Set (PrimeSpectrum R) :=
  {p : PrimeSpectrum R |
    ∃ (K : Type) (_ : Field K) (g : R →+* K) (X' : Scheme.{0}) (π : X' ⟶ X)
      (f' : X' ⟶ Spec (.of K)), RingHom.ker g = p.asIdeal ∧
        IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) ∧ HasFrame (L.pull π)}

/-- An ideal, locally finitely generated, representing the frame test at an already trivial
field fibre, universally in the affine test algebra. -/
def HasSeesawIdeal (f : X ⟶ Spec (.of R)) (L : LineBundle X ι) : Prop :=
  ∀ {K : Type} [Field K] (g₀ : R →+* K) {X₀ : Scheme.{0}} {π₀ : X₀ ⟶ X}
    {f₀ : X₀ ⟶ Spec (.of K)}, IsPullback π₀ f₀ f (Spec.map (CommRingCat.ofHom g₀)) →
    Function.Bijective f₀.appTop.hom → HasFrame (L.pull π₀) →
    ∃ (r : R) (I : Ideal R), g₀ r ≠ 0 ∧ I.FG ∧
      ∀ (R' : Type) [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
        (f' : X' ⟶ Spec (.of R')), IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) →
          IsUnit (g r) → (HasFrame (L.pull π) ↔ I ≤ RingHom.ker g)

/-- The two triviality tests used by the theorem of the cube. -/
structure FrameLocusTest (f : X ⟶ Spec (.of R)) (L : LineBundle X ι) : Prop where
  closed : IsClosed (frameFibreLocus f L)
  seesaw : HasSeesawIdeal f L

/-- A universal section matrix for the line and one for its dual give both frame tests. -/
theorem FrameLocusTest.of_sectionMatrix (f : X ⟶ Spec (.of R)) (L : LineBundle X ι)
    [IsProper f] [GeometricallyIntegral f] [Surjective f]
    (hL : Nonempty (SectionMatrix f L)) (hD : Nonempty (SectionMatrix f L.inv)) : FrameLocusTest f L where
  closed := isClosed_trivLocus_of_sectionMatrix f L hL hD
  seesaw := fun {_} _ g {_ _ _} h hb ht ↦ seesaw_of_sectionMatrix f L hL g h hb ht

/-- The empty affine base has empty field locus and no field points at which to test seesaw. -/
theorem FrameLocusTest.of_subsingleton [Subsingleton R] (f : X ⟶ Spec (.of R)) (L : LineBundle X ι) :
    FrameLocusTest f L where
  closed := isClosed_discrete _
  seesaw := fun {_} _ g ↦ (zero_ne_one ((map_zero g).symm.trans
    ((congrArg g (Subsingleton.elim 0 1)).trans (map_one g)))).elim

/-- A perfect-complex presentation of the line and its dual gives both tests. -/
theorem FrameLocusTest.of_perf (f : X ⟶ Spec (.of R)) (L : LineBundle X ι)
    [IsProper f] [GeometricallyIntegral f] [Surjective f]
    (hL : Nonempty (Perf f L)) (hD : Nonempty (Perf f L.inv)) : FrameLocusTest f L :=
  .of_sectionMatrix f L (hL.map Perf.toSectionMatrix) (hD.map Perf.toSectionMatrix)

end New.CubePerf
