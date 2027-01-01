import UndoShift
import FinitePresentations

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



theorem pure_presentations
    (hne : ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s)
    (ht : ∀ w, Nonempty (TameSystem (Y w).place ℓ))
    (hp : RestrictionPure I J Λ hr hc hu hz S Y ι)
    (hm : EveryPresentation I J Λ d hr hc hu hz S Y ι) :
    ∀ w, PureZero (Y w).param ∧
      ∀ (legs : LeviLegFamily C (Y w).place) (o : NormalizedOrders F)
        (R : LocalWD (Y w).place.frame (localDual B (Y w).place)),
        LeviWordLaws legs o (Y w).center → LocalInductionGraph legs o (Y w).factor R →
        R.openOrbit → PureZero R := by
  obtain ⟨s,hs⟩ := hne
  intro w
  obtain ⟨t⟩ := ht w
  have a (R : LocalWD (Y w).place.frame (localDual B (Y w).place))
      (h : FullDegreeAgreement d C (Y w).place s t R) : PureZero R := by
    obtain ⟨P,⟨hw,⟨g,_,hr',hn⟩,_⟩,_⟩ := h
    exact d.pure_unshift _ C P R (hp s hs w t P hw) g hr' hn
  exact ⟨a _ ((presentations_iff I J Λ d hr hc hu hz S Y hp ht).mpr hm s hs w t),
    fun L o R h g e => a R (((hm s hs w).2 L o R h g e).2 t)⟩
