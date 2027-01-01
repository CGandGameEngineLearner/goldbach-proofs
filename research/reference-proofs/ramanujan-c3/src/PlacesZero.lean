import GraphZero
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

theorem finite_zero_criterion (bound : PureBoundGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (red : GeomReductive (neutral B))
    (esc : EscapeAll (G := G) k I J P.Λ)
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
              RestrictionPure I J P.Λ P.hr P.hc P.hu P.hz A Y ι →
              (CheckWords I J P.Λ P.d P.hr P.hc P.hu P.hz A Y K l x ↔
                EveryPresentation I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
                (∀ w, PureZero (Y w).param ∧
                  ZeroStandard (Y w).leg (Y w).order (Y w).factor (Y w).param ∧
                  ∀ (legs : LeviLegFamily C (Y w).place) (o : NormalizedOrders F)
                    (R : LocalWD (Y w).place.frame (localDual B (Y w).place)),
                    LeviWordLaws legs o (Y w).center → LocalInductionGraph legs o (Y w).factor R →
                    R.openOrbit → PureZero R ∧ ZeroStandard legs o (Y w).factor R)) := by
  have b := finite_pure_criterion I J P L Y red esc rels ha hi h0 hℓ compat hecke
  exact ⟨b.1,b.2.1,b.2.2.1,fun H => (b.2.2.2 H).imp (fun K hK =>
    ⟨hK.1,hK.2.1,hK.2.2.imp (fun _ hl =>
      ⟨hl.1,fun x hx hp => (hl.2 x hx hp).trans
        ⟨fun hm => ⟨hm.1,fun w => ⟨(hm.2 w).1,graph_zero bound (Y w).graph (hm.2 w).1,
          fun l o R a g u => ⟨(hm.2 w).2 l o R a g u,
            graph_zero bound g ((hm.2 w).2 l o R a g u)⟩⟩⟩,
         fun hm => ⟨hm.1,fun w => ⟨(hm.2 w).1,fun l o R a g u =>
            ((hm.2 w).2.2 l o R a g u).1⟩⟩⟩⟩)⟩)⟩
