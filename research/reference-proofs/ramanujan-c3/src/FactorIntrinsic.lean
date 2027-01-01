import IntrinsicInertia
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

def EveryIntrinsicInertia (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∀ (s : GlobalLabel F ℓ ι B), AppearsSomewhere k I J Λ hr hc hu hz S s →
    ∀ (w : Ramanujan.Place F) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      (σ : G.group.localPoints w →* End ℂ X), LocalFactor G π w σ →
      ∀ (l : LeviLegFamily C (Y w).place) (ord : NormalizedOrders F)
        (R : LocalWD (Y w).place.frame (localDual B (Y w).place)),
        LeviWordLaws l ord (Y w).center → LocalInductionGraph l ord σ R →
        R.openOrbit → Matches (Y w).param R ∧
          ∀ t : TameSystem (Y w).place ℓ, IntrinsicInertia d C (Y w).place s t R


theorem intrinsic_from_agreement (h : EveryFactorAgreement I J Λ d hr hc hu hz S Y ι) :
    EveryIntrinsicInertia I J Λ d hr hc hu hz S Y ι := by
  intro s hs w X _ _ σ hv l ord R law graph orbit
  obtain ⟨hm,hf⟩ := h s hs w X σ hv l ord R law graph orbit
  exact ⟨hm,fun t => intrinsic_inertia hf⟩

#print axioms intrinsic_from_agreement
