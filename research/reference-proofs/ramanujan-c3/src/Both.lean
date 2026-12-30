import LocalTempered
import EveryFactor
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

def EveryLocalTempered (G : QuasiSplitModel F n) (π : G.group.adelic →* End ℂ V) : Prop :=
  ∀ w : Ramanujan.Place F, ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (τ : G.group.localPoints w →* End ℂ U), LocalFactor G π w τ → TemperedAt G w τ

theorem finite_tempered_criterion (transfer : TransportGoal) (bound : PureBoundGoal) (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (geometry : ∀ w, LeviGeometry C (Y w).place)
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
                AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι ∧
                EveryLocalTempered G π) := by
  have b := finite_zero_criterion I J P L bound Y red esc rels ha hi h0 hℓ compat hecke
  refine ⟨b.1,b.2.1,b.2.2.1,fun H => ?_⟩
  obtain ⟨K,hK,ex,l,hl,a⟩ := b.2.2.2 H
  refine ⟨K,hK,ex,l,hl,fun x hx hp => ?_⟩
  have eq := presentations_iff I J P.Λ P.d P.hr P.hc P.hu P.hz
    (fun K => wordOperator (L K)) Y hp b.2.2.1
  constructor
  · intro h
    obtain ⟨hm,hz⟩ := (a x hx hp).mp h
    refine ⟨hm,eq.mpr hm,?_⟩
    intro w U _ _ τ hτ
    exact every_factor k transfer h0.1.1 (Y w).localFactor hτ
      (zero_tempered k transfer (geometry w) (Y w).localFactor.1 (hz w).2.1)
  · intro h
    have pure := pure_presentations I J P.Λ P.d P.hr P.hc P.hu P.hz
      (fun K => wordOperator (L K)) Y b.1 b.2.2.1 hp h.1
    exact (a x hx hp).mpr ⟨h.1,fun w => ⟨(pure w).1,graph_zero bound (Y w).graph (pure w).1,
      fun l o R a g u => ⟨(pure w).2 l o R a g u,
        graph_zero bound g ((pure w).2 l o R a g u)⟩⟩⟩
