import PeriodInput
import Criterion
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


structure DegreeSetup (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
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
  hg : GloballyGeneric G k (twistAction π η) e

theorem degree_setup (D : BasedDual G B r) (h0 : GenericUnitaryCusp G k π) :
    Nonempty (DegreeSetup k D π) ∧ ∀ η, CenterNormalization k π η →
      ∃ P : DegreeSetup k D π, P.η = η := by
  have a : ∀ η, CenterNormalization k π η → ∃ P : DegreeSetup k D π, P.η = η := by
    intro η hn
    obtain ⟨Λ,hz,hd⟩ := GRPeriods.periods_of_local G k π (GRPeriods.local_linear G) η hn
    obtain ⟨d⟩ := hn.1.dual_data D
    obtain ⟨_,e,he,hr,hc,hu,hg⟩ := hn.1.generic h0
    exact ⟨⟨η,hn,d,Λ,hd,hz,e,he,hr,hc,hu,hg⟩,rfl⟩
  obtain ⟨η,hn⟩ := GRPeriods.normalization_of_local G k π (GRPeriods.local_linear G) h0
  exact ⟨⟨(a η hn).choose⟩,a⟩

variable (P : DegreeSetup k D π)
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J P.Λ K.group) (absoluteGaloisGroup F) B.G B.J n)

theorem normalized_criterion (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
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
          ∀ x : fixedSpace (twistAction π P.η) K.group, x ≠ 0 →
            RestrictionPure I J P.Λ P.hr P.hc P.hu P.hz A Y ι →
            (AcrossPlaces I J P.Λ P.d P.hr P.hc P.hu P.hz A Y K x ↔
              AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι) := by
  exact all_place_criterion I J P.Λ P.d P.hr P.hc P.hu P.hz L Y red esc rels ha hi h0
    (P.norm.1.generic h0).1 P.hne hℓ P.hg compat hecke
