import AmbientOccurrence122
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (S : BundleOperators k I J Λ B)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W}
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

open GRPoint WordComparison Conjectures.GeneralizedRamanujan


variable (P : DegreeSetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

theorem ambient_label_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : ∀ s : GlobalLabel F ℓ ι B, AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s →
      (∃ a, UnitRoots (labelAction s (frobFamily Y a))) ∧
      ∀ w ∈ ExceptionalPlaces s Y, ∀ (t : TameSystem (Y w).place ℓ) X,
        WDRestriction s (Y w).place t X → TensorBoundary X)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let Z := {s : GlobalLabel F ℓ ι B | AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧ EveryLocalTempered G π ∧
    (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧
    (∀ s ∈ Z, ∀ w, ∀ t : TameSystem (Y w).place ℓ,
      FullDegreeAgreement P.d C (Y w).place s t (Y w).param) ∧
    ∀ w, CoherentTransport (Y w).place Z := by
  let L := levelSystem I J P.Λ R stable
  let A := fun K => wordOperator (L K)
  have e := fun s : GlobalLabel F ℓ ι B =>
    ambient_occurs_iff I J P.Λ R P.hr P.hc P.hu P.hz s L (level_action I J P.Λ R stable eqv)
  have b : BoundaryData I J P A Y ι := fun s hs => hb s ((e s).mpr hs)
  obtain ⟨hne,hfin,ht,_,hall,_,he,_,_,_,_,hcoh⟩ :=
    ambient_only_agreement I J P torus Y R stable eqv cover b axes laws support hi h0 hℓ
  have hZ : {s : GlobalLabel F ℓ ι B | AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s} =
      {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s} :=
    Set.ext e
  dsimp only
  rw [hZ]
  exact ⟨hne,hfin,he,ht,hall,hcoh⟩

#print axioms ambient_label_agreement
