import CopySpectrum174

namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

theorem cover_weight_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : ∀ s : GlobalLabel F ℓ ι B, AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s →
      (∃ a, ‖LinearMap.det (labelAction s (frobFamily Y a))‖ = 1) ∧
      ∀ w ∈ ExceptionalPlaces s Y, CoverWeight s (Y w).place)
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

  apply scalar_label_agreement I J P torus Y R stable eqv cover _ axes laws support hi h0 hℓ
  intro s hs
  obtain ⟨hd,hw⟩ := hb s hs
  exact ⟨good_anchor s k (fun w => (Y w).place) hd hw,
    fun w he t X hx => raw_bound_tensor s (Y w).place t X hx
      (cover_bound s (Y w).place (hw w he))⟩
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- PurityAgreement125
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

theorem ll_de_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∀ s : GlobalLabel F ℓ ι B, AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s →
      ∃ a, UnitRoots (labelAction s (frobFamily Y a)))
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

  apply cover_weight_agreement I J P torus Y R stable eqv cover _ axes laws support hi h0 hℓ
  intro s hs
  obtain ⟨a,ha⟩ := good s hs
  have hp := label_open s k (fun w => (Y w).place) ll a ha
  exact ⟨⟨a,unit_det ha⟩,fun w _ => open_cover_weight s (fun w => (Y w).place) de hp w⟩
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- LocalPurityAgreement125
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

theorem local_purity_agreement (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∀ s : GlobalLabel F ℓ ι B, AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s →
      ∃ a, UnitRoots (labelAction s (frobFamily Y a)))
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

  exact ll_de_agreement I J P Conjectures.GeneralizedRamanujan.SemisimpleTorusConjugacy
    Y R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- WindowRead127
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J P.Λ K.group) (absoluteGaloisGroup F) B.G B.J n)

theorem window_degree (Y : LocalChoice C π v) (K : BundleLevel G.group.adelic)
    (s : GlobalLabel F ℓ ι B)
    (occ : AppearsAt k I J P.Λ P.hr P.hc P.hu P.hz (fun M => wordOperator (L M)) s K)
    (rel : OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : SectorSupport B (L K)) (hi : SmoothIrreducible π)
    (hw : HasBundleWindow P.d I J P.Λ P.hr P.hc P.hu P.hz (placeLevels I J P.Λ L D Y.place) Y) :
    DegreeWords P.d Y.place s Y.param := by
  intro b hb
  have ht := Y.graph.word_test Y.laws Y.localFactor.1
  have e := (reading_iff_words Y.localFactor.1 (G.group.level v) (level_compact_open k G.group v).1
    (level_compact_open k G.group v).2 Y.center Y.param).mp ht
  let i := globalizeWord (B := B) Y.place b
  let c := localScalar Y.center Y.localFactor.1 P.d b
  have h (x : fixedSpace (twistAction π P.η) K.group) :
      wordOperator (L K) i (embedCusp k I J P.Λ K.group P.hr P.hc P.hu P.hz K.op x) =
      c • embedCusp k I J P.Λ K.group P.hr P.hc P.hu P.hz K.op x := by
    have h₁ := level_word P.d I J P.Λ P.hr P.hc P.hu P.hz (placeLevels I J P.Λ L D Y.place)
      Y hw hi K b hb x
    have h₂ := induced_word B Y.place D (L K) rel ha b
    exact (LinearMap.congr_fun h₂.symm _).trans h₁
  exact (scalar_at_occurrence occ.2.2 rel.commute i c h).trans
    (congrFun e (P.d.degreeWord Y.place (Reynolds.based_orbit D).generates b))
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- Occurrence127
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J P.Λ K.group) (absoluteGaloisGroup F) B.G B.J n)

attribute [local instance] SmoothModule.add SmoothModule.linear

theorem occurrence_degree (Y : LocalChoice C π v) (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ScalarComparison P.d I J P.Λ Y (placeAmbient I J P.Λ R D Y.place))
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (h0 : GenericUnitaryCusp G k π)
    (s : GlobalLabel F ℓ ι B) (hs : AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s) :
    DegreeWords P.d Y.place s Y.param := by
  obtain ⟨K,occ⟩ := (ambient_occurs_iff I J P.Λ R P.hr P.hc P.hu P.hz s L act).mp hs
  let _ := occ.2.1
  have rel := restrict_relations (wordOperator R) B.sub ι (L K)
    (intoAmbient I J P.Λ K) (ambient_injective I J P.Λ K)
    (ambient_transition I J P.Λ L R act K) laws
  have ha := restrict_sector B (L K) R (intoAmbient I J P.Λ K)
    (ambient_injective I J P.Λ K) (ambient_transition I J P.Λ L R act K) support
  apply window_degree I J P L Y K s occ rel ha h0.1.1
  obtain ⟨_,_,U,_,x,hx⟩ := occ.2.2
  have nx : x ≠ 0 := by intro h;rw [h,map_zero,map_zero] at hx;exact hx rfl
  let L' := placeLevels I J P.Λ L D Y.place
  let R' := placeAmbient I J P.Λ R D Y.place
  let a := place_action I J P.Λ L R D Y.place act
  have tr := (scalar_compare_iff P.d I J P.Λ Y R' a.2).mp cover
  let hD := trace_to_deep P.d I J P.Λ Y R' P.discrete tr
  let hU := (deep_cover_iff P.d I J P.Λ L' Y R' a).mp hD
  let hC := (unit_cover_iff P.d I J P.Λ L' Y R' a).mp hU
  exact window_from_cover P.d I J P.Λ P.hr P.hc P.hu P.hz L' Y R'
    a ((cell_cover_iff P.d I J P.Λ Y R').mp hC) (P.norm.1.generic h0).1.1 K x nx
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- SphericalAgreement127
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

theorem spherical_agreement (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, SphericalTriple (Y a).place (Y a).param)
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

  obtain ⟨a,ha⟩ := good
  apply local_purity_agreement I J P Y R stable eqv cover ll de _ axes laws support hi h0 hℓ
  intro s hs
  have e := occurrence_degree I J P (levelSystem I J P.Λ R stable) (Y a) R
    (level_action I J P.Λ R stable eqv) (cover a) laws support h0 s hs
  exact ⟨a,word_anchor P.d (Y a).place C (Y a).param s (Y a).open_orbit ha e⟩
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- SplitAgreement128
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

theorem split_satake_agreement (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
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

  apply spherical_agreement I J P Y R stable eqv cover ll de _ axes laws support hi h0 hℓ
  obtain ⟨a,hz,hi',hb⟩ := good
  let Q := (Y a).param
  have ht := compact_bthree Q (Y a).open_orbit hz hi' hb
  refine ⟨a,hz,Q,pure_zero_of_unramified_spectrum Q hz ht,1,B.J.one_mem,?_⟩
  intro w
  rw [one_mul,inv_one,mul_one]
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- PaperEquiv129
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J P.Λ K.group) (absoluteGaloisGroup F) B.G B.J n)

attribute [local instance] SmoothModule.add SmoothModule.linear

theorem paper_equiv (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B) (act : AmbientAction I J P.Λ L R) :
    PaperConclusion I J P.Λ P.hr P.hc P.hu P.hz (fun K => wordOperator (L K)) ι P.d.element
      (fun w => (Y w).place) (fun w => (Y w).param) ↔
    (let Z := {s : GlobalLabel F ℓ ι B | AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s}
     EveryLocalTempered G π ∧ Z.Nonempty ∧ (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧
       ∀ s ∈ Z, ∀ w, ∀ t : TameSystem (Y w).place ℓ,
         FullDegreeAgreement P.d C (Y w).place s t (Y w).param) := by
  have e : {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz
      (fun K => wordOperator (L K)) s} =
      {s | AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s} :=
    Set.ext fun s => (ambient_occurs_iff I J P.Λ R P.hr P.hc P.hu P.hz s L act).symm
  unfold PaperConclusion BundleParameterConclusion
  dsimp only
  rw [e]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun s => forall_congr' fun _ => forall_congr' fun w =>
    forall_congr' fun t => (full_iff_twisted P.d (Y w).place C (Y w).param s t).symm
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- PaperConsequence129
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

theorem paper_consequence (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    PaperConclusion I J P.Λ P.hr P.hc P.hu P.hz
      (fun K => wordOperator (levelSystem I J P.Λ R stable K)) ι P.d.element
      (fun w => (Y w).place) (fun w => (Y w).param) := by
  obtain ⟨ne,_,ht,htame,hfull,_⟩ :=
    split_satake_agreement I J P Y R stable eqv cover ll de good axes laws support hi h0 hℓ
  apply (paper_equiv I J P _ Y R (level_action I J P.Λ R stable eqv)).mpr
  exact ⟨ht,ne,htame,hfull⟩
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- FSEquiv130
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (A : BundleOperators k I J P.Λ B)

variable (fs : ∀ w, LeviFSAt C (Y w).place)

theorem fs_equiv (hir : SmoothIrreducible π) (hfs : FSCompatible Y fs) :
    FSConclusion I J P.Λ P.hr P.hc P.hu P.hz A ι C P.d
      (fun w => (Y w).place) fs (fun w => (Y w).order) ↔
    PaperConclusion I J P.Λ P.hr P.hc P.hu P.hz A ι P.d.element
      (fun w => (Y w).place) (fun w => (Y w).param) := by
  constructor
  · rintro ⟨ht,hz,htame,_,hh⟩
    exact ⟨ht,hz,htame,fun s hs w => hh s hs w _ (hfs w).2.1⟩
  rintro ⟨ht,hz,htame,hh⟩
  refine ⟨ht,hz,htame,fun w => ⟨_,(hfs w).2.1⟩,?_⟩
  intro s hs w Q hq t
  have hq' := FSAssignment.read (fs w) (Y w).order Q (Y w).centers (hfs w).1 π hq
  have hm := (Y w).compare_v1 hir Q hq' ((hfs w).2.2 Q hq)
  apply matching_transport s (Y w).place t (Y w).param Q _ _ hm (hh s hs w t)
  intro g hg
  exact (P.d.neutral_commute (Reynolds.based_orbit D).generates g hg).zpow_left _
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- FSConsequence130
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

theorem fs_consequence (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (fs : ∀ w, LeviFSAt C (Y w).place) (hfs : FSCompatible Y fs)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    FSConclusion I J P.Λ P.hr P.hc P.hu P.hz
      (fun K => wordOperator (levelSystem I J P.Λ R stable K)) ι C P.d
      (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  apply (fs_equiv I J P Y _ fs h0.1.1 hfs).mpr
  exact paper_consequence I J P Y R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- CenterConsequence133
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem center_consequence (K₀ : BundleLevel G.group.adelic)
    (geom : ∀ w, LeviSeparation C (Y w).place) (hop : V1Open Y)
    (supply : ∀ w, SquareCenterSupply (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  have comp := ambient_compatible I J P.Λ _ R (level_action I J P.Λ R stable eqv)
  obtain ⟨A,hA,uniq⟩ := cusp_glue k I J P.Λ K₀ _ comp
  choose f hf using fun w => family_from_completion (Y w).centers (supply w)
  refine ⟨A,⟨hA,⟨f,hf⟩,?_⟩,fun A' h => uniq A' h.1⟩
  intro fs h
  have hfs := center_compatible Y geom hop fs h
  apply (cusp_equiv I J P.Λ P.hr P.hc P.hu P.hz _ A _ ι C P.d _ fs _
    (fun _ _ _ => rfl) hA).mpr
  exact fs_consequence I J P Y fs hfs R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- LeviConsequence135
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem levi_consequence (K₀ : BundleLevel G.group.adelic)
    (hop : V1Open Y)
    (supply : ∀ w, SquareCenterSupply (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  exact center_consequence I J P Y K₀ (fun w => separation_from_radical Reynolds.dual_levi_radical C (Y w).place)
    hop supply R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- CompactConsequence136
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem compact_consequence (K₀ : BundleLevel G.group.adelic)
    (hop : V1Open Y)
    (models : ∀ w, LeviModels C (Y w).place)
    (approx : ∀ w, SquarePureApprox (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  exact levi_consequence I J P Y K₀ hop
    (fun w => square_approx_supply _ (models w) (approx w)) R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- PackedConsequence138
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem packed_consequence (K₀ : BundleLevel G.group.adelic)
    (hop : V1Open Y)
    (bounds : ∀ w, LeviBound C (Y w).place)
    (approx : ∀ w, SquarePureApprox (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  exact compact_consequence I J P Y K₀ hop (fun w => models_of_uniform (bounds w))
    approx R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- PolarConsequence139
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem polar_consequence (K₀ : BundleLevel G.group.adelic)
    (hop : V1Open Y)
    (polar : ∀ w, LeviPolar C (Y w).place)
    (approx : ∀ w, SquarePureApprox (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  exact packed_consequence I J P Y K₀ hop (fun w => bound_of_polar (polar w))
    approx R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- P2Consequence149
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem pure_closure_consequence (K₀ : BundleLevel G.group.adelic)
    (hop : V1Open Y)
    (approx : ∀ w, SquarePureApprox (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  exact polar_consequence I J P Y K₀ hop (fun w => PinForm.CompactLie.general_polar C (Y w).place)
    approx R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- SelectionConsequence151
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem selection_consequence (K₀ : BundleLevel G.group.adelic)
    (hop : V1Open Y)
    (samples : ∀ w, SquareSampling (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  exact pure_closure_consequence I J P Y K₀ hop (fun w => samples_approx _ (samples w))
    R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- TensorConsequence173
namespace ResearchSupport.Defs.Ramanujan.C3.AllCopies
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

variable (P : CopySetup k D π)
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem tensor_selection_consequence (K₀ : BundleLevel G.group.adelic)
    (hop : V1Open Y)
    (periods : ∀ w, SquareTensors (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  exact selection_consequence I J P Y K₀ hop (fun w => tensor_sampling k _ (periods w))
    R stable eqv cover ll de good axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

#print axioms ResearchSupport.Defs.Ramanujan.C3.AllCopies.tensor_selection_consequence
