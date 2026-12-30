import DetEverywhere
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
  have b := finite_levels I J P.Λ P.d P.hr P.hc P.hu P.hz L C hf
    rels ha hi h0 hπ P.hne hℓ P.hg compat hecke
  have ht (w : Ramanujan.Place F) := TameKummerTower F k w (Y w).place ℓ hℓ
  exact ⟨b.1,b.2.1,ht,fun H => (b.2.2 H).imp (fun K hK =>
    ⟨hK.1,hK.2.1,(sample_words I J P.Λ P.d P.hr P.hc P.hu P.hz A Y K hf hπ
       (rels K).commute).imp (fun l hl =>
       ⟨hl.1,fun x hx hu =>
         let hp := boundary_data_purity I J P hcft A Y hu
         (hl.2 x).trans ((across_all I J P.Λ P.d P.hr P.hc P.hu P.hz A Y K hf
         (rels K).commute hp x (hK.2.2 x hx)).trans
          (agreements_tempered I J P torus roots transfer bound Y A b.1 ht h0 hp))⟩)⟩)⟩
