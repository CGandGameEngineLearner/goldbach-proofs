import TraceComparison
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
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J P.Λ K.group) (absoluteGaloisGroup F) B.G B.J n)



theorem trace_agreement (hcft : UnramifiedImageInput) (torus : SemisimpleGoal) (roots : FullLeviGoal) (transfer : TransportGoal) (bound : PureBoundGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ∀ w, TraceComparison P.d I J P.Λ (Y w) R)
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
  obtain ⟨hz,hf',ht,h⟩ := boundary_criterion I J P L hcft torus roots transfer bound Y hf
    rels ha hi h0 hℓ compat hecke
  refine ⟨hz,hf',ht,?_⟩
  obtain ⟨_,H,_⟩ := hz
  obtain ⟨K,_,⟨x,hx⟩,l,_,e⟩ := h H
  have hw (w : Ramanujan.Place F) := window_from_cover P.d I J P.Λ P.hr P.hc P.hu P.hz L (Y w) R
    act ((cell_cover_iff P.d I J P.Λ (Y w) R).mp ((unit_cover_iff P.d I J P.Λ L (Y w) R act).mp ((deep_cover_iff P.d I J P.Λ L (Y w) R act).mp (trace_to_deep P.d I J P.Λ (Y w) R P.discrete (cover w))))) (P.norm.1.generic h0).1.1 K x hx
  exact (e x hx hb).mp (check_from_windows P.d I J P.Λ P.hr P.hc P.hu P.hz L Y h0.1.1 hf hw K l x)
