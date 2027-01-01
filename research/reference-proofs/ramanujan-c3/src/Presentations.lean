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


variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (K : BundleLevel G.group.adelic)


def EveryPresentation (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∀ (s : GlobalLabel F ℓ ι B), AppearsSomewhere k I J Λ hr hc hu hz S s →
    ∀ w, ProjectedComparison (Y w).center I J Λ d hr hc hu hz S (Y w).localFactor s ∧
      ∀ (legs : LeviLegFamily C (Y w).place) (o : NormalizedOrders F)
        (R : LocalWD (Y w).place.frame (localDual B (Y w).place)),
        LeviWordLaws legs o (Y w).center → LocalInductionGraph legs o (Y w).factor R →
        R.openOrbit → Matches (Y w).param R ∧
          ∀ t : TameSystem (Y w).place ℓ, FullDegreeAgreement d C (Y w).place s t R

theorem presentations_iff (hp : RestrictionPure I J Λ hr hc hu hz S Y ι)
    (ht : ∀ w, Nonempty (TameSystem (Y w).place ℓ)) :
    AllAgreements I J Λ d hr hc hu hz S Y ι ↔
      EveryPresentation I J Λ d hr hc hu hz S Y ι := by
  constructor
  · intro h s hs w
    obtain ⟨t⟩ := ht w
    exact (all_choices_iff (Y w).center I J Λ d hr hc hu hz S (Y w).localFactor
      (Y w).laws (Y w).graph (Y w).open_orbit t (fun a ha => hp a ha w)).mp
      (fun a ha => h a ha w t) s hs
  · intro h s hs w
    exact ((h s hs w).2 (Y w).leg (Y w).order (Y w).param (Y w).laws
      (Y w).graph (Y w).open_orbit).2
