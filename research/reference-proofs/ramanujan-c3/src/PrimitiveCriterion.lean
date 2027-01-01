import PrimitiveRadius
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



def PrimitiveData (A : BundleOperators k I J P.Λ B)
    (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w) (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∀ (s : GlobalLabel F ℓ ι B), AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s →
    (∃ a, UnitRoots (labelAction s (frobFamily Y a))) ∧
    ∀ w ∈ ExceptionalPlaces s Y, ∀ (t : TameSystem (Y w).place ℓ) R,
      WDRestriction s (Y w).place t R →
        ∀ L : Submodule ℂ (Fin m → ℂ), SimpleBlock (labelAction s) L →
          PrimitiveRadius (U := L) (Y w).place R

theorem primitive_data_purity (hcft : UnramifiedImageInput) (A : BundleOperators k I J P.Λ B)
    (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (hb : PrimitiveData I J P A Y ι) :
    RestrictionPure I J P.Λ P.hr P.hc P.hu P.hz A Y ι := by
  intro s hs w t R hr
  obtain ⟨⟨a,ha⟩,hm⟩ := hb s hs
  have hf := geometric_det_of_unramified s k (fun v => (Y v).place) hcft
  apply radius_restriction_pure s Y k hf a ha _ w t R hr
  intro u hu t' R' h
  obtain ⟨j,hj,hz,_⟩ := h.2
  refine ⟨j,hj,hz,?_⟩
  intro L hL
  exact primitive_radius_suffices s (Y u).place t' R' hL.1 h (based_completion D _ R')
    j hz (hm u hu t' R' h L hL)

theorem primitive_criterion (hcft : UnramifiedImageInput) (torus : SemisimpleGoal) (roots : FullLeviGoal) (transfer : TransportGoal) (bound : PureBoundGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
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
              PrimitiveData I J P A Y ι →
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
         let hp := primitive_data_purity I J P hcft A Y hu
         (hl.2 x).trans ((across_all I J P.Λ P.d P.hr P.hc P.hu P.hz A Y K hf
         (rels K).commute hp x (hK.2.2 x hx)).trans
          (agreements_tempered I J P torus roots transfer bound Y A b.1 ht h0 hp))⟩)⟩)⟩
