import Lib.Shimura.AbelianScheme.CubeGlobalFns

/-! Transfer the fibre-trivial locus and the seesaw ideal along a modification reflecting
frames universally. The perfect complexes then need only exist on the modification. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace New.CubePerf

variable {R : Type} [CommRing R] {X Y S T X' : Scheme.{0}} {ι : Type}

private theorem frame_of_comp {Z Z' : Scheme.{0}} (L : LineBundle X ι) (π : Z ⟶ X)
    (a : Z' ⟶ Z) (b : Z' ⟶ X) (e : a ≫ π = b) (h : HasFrame (L.pull π)) :
    HasFrame (L.pull b) := by
  subst b
  obtain ⟨u,hu⟩ := h
  exact ⟨fun i ↦ (u i).pull a, ⟨fun i ↦ (hu.1.1 i).pull a, fun i j A t hi hj ↦
    hu.1.2 i j A (t ≫ a) hi hj⟩, fun i A t hi ↦ hu.2 i A (t ≫ a) hi⟩

private theorem hasFrame_iff_canonical (L : LineBundle X ι) {p : X ⟶ S} {b : T ⟶ S}
    {π : X' ⟶ X} {p' : X' ⟶ T} (h : IsPullback π p' p b) :
    HasFrame (L.pull π) ↔ HasFrame (L.pull (pullback.fst p b)) :=
  ⟨frame_of_comp L π _ _ h.isoPullback_inv_fst, frame_of_comp L _ _ _ h.isoPullback_hom_fst⟩

private theorem mem_frameFibreLocus (f : X ⟶ Spec (.of R)) (L : LineBundle X ι) (p : PrimeSpectrum R) :
    p ∈ frameFibreLocus f L ↔
      ∃ (F : Type) (_ : Field F) (g : R →+* F), RingHom.ker g = p.asIdeal ∧
        HasFrame (L.pull (pullback.fst f (Spec.map (CommRingCat.ofHom g)))) := by
  constructor
  · rintro ⟨F,_,g,_,_,_,hg,hpb,ht⟩
    exact ⟨F,_,g,hg,(hasFrame_iff_canonical L hpb).1 ht⟩
  · rintro ⟨F,_,g,hg,ht⟩
    exact ⟨F,_,g,_,_,_,hg,IsPullback.of_hasPullback _ _,ht⟩

/-- A morphism `u` of schemes over the affine base that detects frames after every extension of
scalars transfers the field locus and its representing seesaw ideal from the source. -/
theorem FrameLocusTest.of_modification (f : X ⟶ Spec (.of R)) (L : LineBundle X ι) (u : Y ⟶ X)
    [IsProper (u ≫ f)] [GeometricallyIntegral (u ≫ f)]
    (T : FrameLocusTest (u ≫ f) (L.pull u))
    (href : ∀ (A : Type) [CommRing A] (g : R →+* A),
      HasFrame (L.pull (pullback.fst f (Spec.map (CommRingCat.ofHom g)))) ↔
        HasFrame ((L.pull u).pull (pullback.fst (u ≫ f) (Spec.map (CommRingCat.ofHom g))))) :
    FrameLocusTest f L where
  closed := by
    suffices frameFibreLocus f L = frameFibreLocus (u ≫ f) (L.pull u) by rw [this]; exact T.closed
    ext p
    rw [mem_frameFibreLocus, mem_frameFibreLocus]
    constructor
    · rintro ⟨F,_,g,hg,ht⟩
      exact ⟨F,_,g,hg,(href F g).1 ht⟩
    · rintro ⟨F,_,g,hg,ht⟩
      exact ⟨F,_,g,hg,(href F g).2 ht⟩
  seesaw := by
    intro K _ g₀ X₀ π₀ f₀ h₀ _ ht
    let b := Spec.map (CommRingCat.ofHom g₀)
    let p := u ≫ f
    have hp := IsPullback.of_hasPullback p b
    have : IsIso (pullback.snd p b).appTop := GlobalFnsProof.isIso_appTop_of_field _
    obtain ⟨r,I,hr,hI,H⟩ := T.seesaw g₀ hp (ConcreteCategory.bijective_of_isIso _)
      ((href K g₀).1 ((hasFrame_iff_canonical L h₀).1 ht))
    refine ⟨r,I,hr,hI,fun A _ g X' π f' h hunit ↦ ?_⟩
    exact (hasFrame_iff_canonical L h).trans ((href A g).trans
      (H A g _ _ _ (IsPullback.of_hasPullback _ _) hunit))

end New.CubePerf
