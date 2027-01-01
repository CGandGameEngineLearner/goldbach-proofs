import Family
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

variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J n)

theorem all_place_criterion (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (red : GeomReductive (neutral B))
    (esc : EscapeAll (G := G) k I J Λ)
    (rels : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (h0 : GenericUnitaryCusp G k π)
    (hπ : SmoothAdmissibleUnitary (twistAction π η)) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)
    (hg : GloballyGeneric G k (twistAction π η) e)
    (compat : BundleCompatible k I J Λ (fun K => wordOperator (L K)))
    (hecke : BundleHecke k I J Λ (fun K => wordOperator (L K))) :
    let A := fun K => wordOperator (L K)
    let Z := {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J Λ hr hc hu hz A s}
    Z.Nonempty ∧ (GlobalLabel.values '' Z).Finite ∧
      (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧
      ∀ H : BundleLevel G.group.adelic,
        ∃ K : BundleLevel G.group.adelic, K.group ≤ H.group ∧
          (∃ x : fixedSpace (twistAction π η) K.group, x ≠ 0) ∧
          ∀ x : fixedSpace (twistAction π η) K.group, x ≠ 0 →
            RestrictionPure I J Λ hr hc hu hz A Y ι →
            (AcrossPlaces I J Λ d hr hc hu hz A Y K x ↔
              AllAgreements I J Λ d hr hc hu hz A Y ι) := by
  obtain ⟨ne,fin,H⟩ := one_vector_all_places I J Λ d hr hc hu hz L C red esc rels ha hi h0 hπ
    hne hℓ hg compat hecke
  refine ⟨ne,fin,fun w => TameKummerTower F k w (Y w).place ℓ hℓ,fun M => ?_⟩
  obtain ⟨K,hK,hx,ht⟩ := H M
  exact ⟨K,hK,hx,fun x hx hp => across_all I J Λ d hr hc hu hz _ Y K
    (finite_by_points k I J Λ esc) (rels K).commute hp x (ht x hx)⟩
