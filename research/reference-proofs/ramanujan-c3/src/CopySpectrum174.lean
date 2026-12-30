import CopyLevels174
-- Normalized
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

structure CopySetup (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (D : BasedDual G B r) (π : G.group.adelic →* End ℂ V) where
  η : G.group.adelic →* ℂˣ
  norm : CenterNormalization k π η
  d : DualDegreeData k D η
  Λ : CenterLattice G.group k
  discrete : DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup)
  hz : Λ.subgroup ≤ (twistAction π η).ker
  e : V →ₗ[ℂ] ℂ
  hne : e ≠ 0
  hr : RationalEval k (twistAction π η) e
  hc : CompactModuloCenter G k (twistAction π η) e
  hu : Cuspidal G k (twistAction π η) e
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- BundleCriterion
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

theorem agreements_tempered (torus : SemisimpleGoal) (roots : FullLeviGoal)
    (transfer : TransportGoal) (bound : PureBoundGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (A : BundleOperators k I J P.Λ B)
    (ne : ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s)
    (ht : ∀ w, Nonempty (TameSystem (Y w).place ℓ))
    (h0 : GenericUnitaryCusp G k π)
    (hp : RestrictionPure I J P.Λ P.hr P.hc P.hu P.hz A Y ι) :
    AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ↔
    EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧ EveryLocalTempered G π := by
  have eq := presentations_iff I J P.Λ P.d P.hr P.hc P.hu P.hz A Y hp ht
  refine ⟨fun h => ⟨eq.mp h,h,?_⟩,fun h => h.2.1⟩
  have pure := pure_presentations I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ne ht hp (eq.mp h)
  intro w U _ _ τ hτ
  exact every_factor k transfer h0.1.1 (Y w).localFactor hτ
    (zero_tempered k transfer (levi_geometry_of_roots torus roots k C (Y w).place)
      (Y w).localFactor.1 (graph_zero bound (Y w).graph (pure w).1))
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- BoundaryCriterion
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

def BoundaryData (A : BundleOperators k I J P.Λ B)
    (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w) (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∀ (s : GlobalLabel F ℓ ι B), AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s →
    (∃ a, UnitRoots (labelAction s (frobFamily Y a))) ∧
    ∀ w ∈ ExceptionalPlaces s Y, ∀ (t : TameSystem (Y w).place ℓ) R,
      WDRestriction s (Y w).place t R → TensorBoundary R

theorem boundary_data_purity (hcft : UnramifiedImageInput) (A : BundleOperators k I J P.Λ B)
    (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (hb : BoundaryData I J P A Y ι) :
    RestrictionPure I J P.Λ P.hr P.hc P.hu P.hz A Y ι := by
  intro s hs w t R hr
  obtain ⟨⟨a,ha⟩,hm⟩ := hb s hs
  by_cases h : UnitRoots (labelAction s (frobFamily Y w))
  · exact (good_restriction s _ t R hr h).2
  exact tensor_restriction s (Y w).place t R k D (fun v => (Y v).place) hcft
    (Y a).place ha hr (hm w h t R hr)

theorem boundary_criterion (hcft : UnramifiedImageInput) (torus : SemisimpleGoal) (roots : FullLeviGoal) (transfer : TransportGoal) (bound : PureBoundGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (hf : BundleFinite (G := G) k I J P.Λ)
    (rels : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    (compat : BundleCompatible k I J P.Λ (fun K => wordOperator (L K)))
    (hecke : BundleHecke k I J P.Λ (fun K => wordOperator (L K))) :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧
      ∀ H : BundleLevel G.group.adelic,
        ∃ K : BundleLevel G.group.adelic, K.group ≤ H.group ∧
          (∃ x : fixedSpace (twistAction π P.η) K.group, x ≠ 0) ∧

          ∃ l : List (PlaceWord Y), l.length ≤ finrank ℂ (fixedSpace (twistAction π P.η) K.group) ∧
            ∀ x : fixedSpace (twistAction π P.η) K.group, x ≠ 0 →
              BoundaryData I J P A Y ι →
              (CheckWords I J P.Λ P.d P.hr P.hc P.hu P.hz A Y K l x ↔
                EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
                AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
                EveryLocalTempered G π) := by
  let A := fun K => wordOperator (L K)
  have hπ := (P.norm.1.generic h0).1
  have b := finite_levels_any_copy I J P.Λ P.d P.hr P.hc P.hu P.hz L C hf
    rels ha hi h0 hπ P.hne hℓ compat hecke
  have ht (w : Ramanujan.Place F) := TameKummerTower F k w (Y w).place ℓ hℓ
  exact ⟨b.1,b.2.1,ht,fun H => (b.2.2 H).imp (fun K hK =>
    ⟨hK.1,hK.2.1,(sample_words I J P.Λ P.d P.hr P.hc P.hu P.hz A Y K hf hπ
       (rels K).commute).imp (fun l hl =>
       ⟨hl.1,fun x hx hu =>
         let hp := boundary_data_purity I J P hcft A Y hu
         (hl.2 x).trans ((across_all I J P.Λ P.d P.hr P.hc P.hu P.hz A Y K hf
         (rels K).commute hp x (hK.2.2 x hx)).trans
          (agreements_tempered I J P torus roots transfer bound Y A b.1 ht h0 hp))⟩)⟩)⟩
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- TransportAgreement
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

theorem transport_agreement (hcft : UnramifiedImageInput) (torus : SemisimpleGoal) (roots : FullLeviGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (L K)) Y ι)
    (hf : BundleFinite (G := G) k I J P.Λ)
    (rels : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryLocalTempered G π := by
  have compat := ambient_compatible I J P.Λ L R act
  have hecke := ambient_hecke I J P.Λ L R act
  obtain ⟨hz,hf',ht,h⟩ := boundary_criterion I J P L hcft torus roots UnitaryTransport.tempered_transport PureComparison.pure_intertwiner_bound Y hf
    rels ha hi h0 hℓ compat hecke
  refine ⟨hz,hf',ht,?_⟩
  obtain ⟨_,H,_⟩ := hz
  obtain ⟨K,_,⟨x,hx⟩,l,_,e⟩ := h H
  have hw (w : Ramanujan.Place F) :=
    let L' := placeLevels I J P.Λ L D (Y w).place
    let R' := placeAmbient I J P.Λ R D (Y w).place
    let a := place_action I J P.Λ L R D (Y w).place act
    let hD := trace_to_deep P.d I J P.Λ (Y w) R' P.discrete (cover w)
    let hU := (deep_cover_iff P.d I J P.Λ L' (Y w) R' a).mp hD
    let hC := (unit_cover_iff P.d I J P.Λ L' (Y w) R' a).mp hU
    window_from_cover P.d I J P.Λ P.hr P.hc P.hu P.hz L' (Y w) R'
      a ((cell_cover_iff P.d I J P.Λ (Y w) R').mp hC) (P.norm.1.generic h0).1.1 K x hx
  exact (e x hx hb).mp
    (check_induced P.d I J P.Λ P.hr P.hc P.hu P.hz L Y rels ha h0.1.1 hf hw K l x)
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- CommunityAgreement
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

theorem community_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (L K)) Y ι)
    (hf : BundleFinite (G := G) k I J P.Λ)
    (rels : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      Whittaker.SimultaneousPinned k G π ∧ EveryLocalTempered G π ∧ FactorModels Y ∧
      EveryFactorAgreement I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι := by
  obtain ⟨hn,hf',ht,hp,ha',he⟩ := transport_agreement I J P L
    Conjectures.GeneralizedRamanujan.UnramifiedGeometricImage torus
    Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots Y R act cover hb hf rels ha hi h0 hℓ
  have hw := Whittaker.simultaneous h0
  have axes := Whittaker.simultaneous_axes hw
  have geo := Whittaker.simultaneous_geometry (Whittaker.simultaneous_traces axes)
  exact ⟨hn,hf',ht,hp,ha',Whittaker.simultaneous_pinned geo,he,models_at_places Y h0,
    every_factor_agrees I J P.Λ P.d P.hr P.hc P.hu P.hz _ Y h0.1.1 hp⟩
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- FlagsAgreement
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

theorem flags_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (L K)) Y ι)
    (hf : BundleFinite (G := G) k I J P.Λ)
    (rels : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      Whittaker.SimultaneousPinned k G π ∧ EveryLocalTempered G π ∧ FactorModels Y ∧
      EveryFactorAgreement I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryIntrinsicInertia I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryUniformFlags I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι := by

  obtain ⟨hn,hf',ht,hp,ha',hw,he,hm,htot⟩ := community_agreement I J P L torus Y R
    act cover hb hf rels ha hi h0 hℓ
  exact ⟨hn,hf',ht,hp,ha',hw,he,hm,htot,
    intrinsic_from_agreement I J P.Λ P.d P.hr P.hc P.hu P.hz _ Y htot,
    flags_from_agreement I J P.Λ P.d P.hr P.hc P.hu P.hz _ Y htot⟩
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- AmbientAgreement117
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

theorem ambient_flags_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (L K)) Y ι)
    (hf : BundleFinite (G := G) k I J P.Λ)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      Whittaker.SimultaneousPinned k G π ∧ EveryLocalTempered G π ∧ FactorModels Y ∧
      EveryFactorAgreement I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryIntrinsicInertia I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryUniformFlags I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι := by

  have rels : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι := by
    intro K
    let _ := hf K
    exact restrict_relations (wordOperator R) B.sub ι (L K)
      (intoAmbient I J P.Λ K) (ambient_injective I J P.Λ K)
      (ambient_transition I J P.Λ L R act K) laws
  have ha : ∀ K, SectorSupport B (L K) := by
    intro K
    exact restrict_sector B (L K) R (intoAmbient I J P.Λ K)
      (ambient_injective I J P.Λ K) (ambient_transition I J P.Λ L R act K) support
  exact flags_agreement I J P L torus Y R act cover hb hf rels ha hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- ReducedAgreement118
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

theorem reduced_flags_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (L K)) Y ι)
    (hrd : BundleReduction (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      Whittaker.SimultaneousPinned k G π ∧ EveryLocalTempered G π ∧ FactorModels Y ∧
      EveryFactorAgreement I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryIntrinsicInertia I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryUniformFlags I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι := by

  exact ambient_flags_agreement I J P L torus Y R act cover hb
    (reduction_finite (G := G) k P.Λ I J hrd) laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- AxisAgreement119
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

theorem axis_flags_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (L K)) Y ι)
    (axes : Reduction.AxisBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      Whittaker.SimultaneousPinned k G π ∧ EveryLocalTempered G π ∧ FactorModels Y ∧
      EveryFactorAgreement I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryIntrinsicInertia I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryUniformFlags I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι := by

  exact reduced_flags_agreement I J P L torus Y R act cover hb
    (Reduction.axis_bundle_reduction (G := G) k P.Λ I J axes) laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- RationalAgreement120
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

theorem rational_flags_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (L K)) Y ι)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      Whittaker.SimultaneousPinned k G π ∧ EveryLocalTempered G π ∧ FactorModels Y ∧
      EveryFactorAgreement I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryIntrinsicInertia I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryUniformFlags I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι := by

  exact axis_flags_agreement I J P L torus Y R act cover hb
    (Reduction.rational_bundle_axes (G := G) k P.Λ I J axes) laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- CoherentAgreement121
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

theorem coherent_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (L K)) Y ι)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      Whittaker.SimultaneousPinned k G π ∧ EveryLocalTempered G π ∧ FactorModels Y ∧
      EveryFactorAgreement I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryIntrinsicInertia I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryUniformFlags I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      ∀ w, CoherentTransport (Y w).place Z := by
  obtain ⟨hne,hfin,ht,hp,hall,hw,he,hm,hfac,hin,hflag⟩ :=
    rational_flags_agreement I J P L torus Y R act cover hb axes laws support hi h0 hℓ
  refine ⟨hne,hfin,ht,hp,hall,hw,he,hm,hfac,hin,hflag,?_⟩
  intro w
  obtain ⟨t⟩ := ht w
  apply common_target _ t (P.d.shiftedWeil (Y w).place C (Reynolds.based_orbit D).generates (Y w).param.r) (Y w).param.N
  intro i
  obtain ⟨X,⟨hx,⟨g,hg,hr,hn⟩,_⟩,_⟩ := hall i.val i.property w t
  exact ⟨X,g,hx,hg,hr,hn⟩
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- AmbientOnly122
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

theorem ambient_only_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (hb : BoundaryData I J P (fun K => wordOperator (levelSystem I J P.Λ R stable K)) Y ι)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    let A := fun K => wordOperator (levelSystem I J P.Λ R stable K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧

      EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      Whittaker.SimultaneousPinned k G π ∧ EveryLocalTempered G π ∧ FactorModels Y ∧
      EveryFactorAgreement I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryIntrinsicInertia I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      EveryUniformFlags I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
      ∀ w, CoherentTransport (Y w).place Z := by

  exact coherent_agreement I J P (levelSystem I J P.Λ R stable) torus Y R
    (level_action I J P.Λ R stable eqv) cover hb axes laws support
    ((trace_generators_iff I J P.Λ R stable).mp hi) h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- DirectAgreement122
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
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies

-- ScalarAgreement123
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

theorem scalar_label_agreement (torus : SemisimpleGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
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

  have covers : ∀ w, TraceComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place) := by
    intro w
    have h := place_action I J P.Λ _ R D (Y w).place (level_action I J P.Λ R stable eqv)
    exact (scalar_compare_iff P.d I J P.Λ (Y w) _ h.2).mp (cover w)
  exact ambient_label_agreement I J P torus Y R stable eqv covers hb axes laws support hi h0 hℓ
end
end ResearchSupport.Defs.Ramanujan.C3.AllCopies


#print axioms ResearchSupport.Defs.Ramanujan.C3.AllCopies.scalar_label_agreement
