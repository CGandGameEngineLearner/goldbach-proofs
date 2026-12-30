import FactorGraph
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



variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

def FactorModels : Prop :=
  ∀ w : Ramanujan.Place F,
    (∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
      (σ : G.group.localPoints w →* End ℂ X), LocalFactor G π w σ) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      (σ : G.group.localPoints w →* End ℂ X), LocalFactor G π w σ →
      Whittaker.LocalWitness G w σ ∧
      LocalInductionGraph (Y w).leg (Y w).order σ (Y w).param

omit [IsTopologicalGroup G.group.adelic] in
theorem models_at_places (h0 : GenericUnitaryCusp G k π) : FactorModels Y := by
  intro w
  refine ⟨Conjectures.GeneralizedRamanujan.CuspidalLocalFactor k F n G V π h0 w,?_⟩
  intro X _ _ σ hs
  exact ⟨Whittaker.local_witness h0 hs,Whittaker.transfer_graph h0.1.1 (Y w).localFactor hs
    (Y w).graph⟩

def EveryFactorAgreement (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∀ (s : GlobalLabel F ℓ ι B), AppearsSomewhere k I J Λ hr hc hu hz S s →
    ∀ (w : Ramanujan.Place F) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      (σ : G.group.localPoints w →* End ℂ X), LocalFactor G π w σ →
      ∀ (l : LeviLegFamily C (Y w).place) (ord : NormalizedOrders F)
        (R : LocalWD (Y w).place.frame (localDual B (Y w).place)),
        LeviWordLaws l ord (Y w).center → LocalInductionGraph l ord σ R →
        R.openOrbit → Matches (Y w).param R ∧
          ∀ t : TameSystem (Y w).place ℓ, FullDegreeAgreement d C (Y w).place s t R

theorem every_factor_agrees (hπ : SmoothIrreducible π)
    (hp : EveryPresentation I J Λ d hr hc hu hz S Y ι) :
    EveryFactorAgreement I J Λ d hr hc hu hz S Y ι := by
  intro s hs w X _ _ σ hv l ord R law graph orbit
  exact (hp s hs w).2 l ord R law
    (Whittaker.transfer_graph hπ hv (Y w).localFactor graph) orbit
