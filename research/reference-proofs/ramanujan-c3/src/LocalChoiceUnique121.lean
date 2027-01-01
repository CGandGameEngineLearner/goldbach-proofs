import ChoiceUnique121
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



attribute [local instance] SmoothModule.add SmoothModule.linear


theorem local_choice_unique (A : BundleOperators k I J P.Λ B)
    (Y Y' : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (hne : ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J P.Λ P.hr P.hc P.hu P.hz A s)
    (ht : ∀ w, Nonempty (TameSystem (Y w).place ℓ))
    (h : AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y ι)
    (h' : AllAgreements I J P.Λ P.d P.hr P.hc P.hu P.hz A Y' ι)
    (w : Ramanujan.Place F) (e : (Y w).place = (Y' w).place) :
    Matches (Y w).param (e.symm ▸ (Y' w).param) := by
  obtain ⟨s,hs⟩ := hne
  obtain ⟨t⟩ := ht w
  apply degree_agreement_unique P.d C _ s t _ _ (h s hs w t)
  have aux := h' s hs w
  generalize (Y' w).param = Q at aux ⊢
  generalize (Y' w).place = p' at e Q aux ⊢
  cases e
  exact aux t

#print axioms local_choice_unique
