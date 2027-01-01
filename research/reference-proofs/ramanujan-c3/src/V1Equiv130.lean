import V1Compare130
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

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)
    (A : BundleOperators k I J P.Λ B)

def V1Open : Prop :=
  ∀ w, ∀ Q, V1Assignment (Y w).centers (Y w).order Q π → Q.openOrbit

theorem v1_equiv (hir : SmoothIrreducible π) (hop : V1Open Y) :
    V1Conclusion I J P.Λ P.hr P.hc P.hu P.hz A ι C P.d
      (fun w => (Y w).place) (fun w => (Y w).centers) (fun w => (Y w).order) ↔
    PaperConclusion I J P.Λ P.hr P.hc P.hu P.hz A ι P.d.element
      (fun w => (Y w).place) (fun w => (Y w).param) := by
  constructor
  · rintro ⟨ht,hz,htame,_,hh⟩
    exact ⟨ht,hz,htame,fun s hs w => hh s hs w _ (Y w).assigned⟩
  rintro ⟨ht,hz,htame,hh⟩
  refine ⟨ht,hz,htame,fun w => ⟨_,(Y w).assigned⟩,?_⟩
  intro s hs w Q hq t
  have hm := (Y w).compare_v1 hir Q hq (hop w Q hq)
  apply matching_transport s (Y w).place t (Y w).param Q _ _ hm (hh s hs w t)
  intro g hg
  exact (P.d.neutral_commute (Reynolds.based_orbit D).generates g hg).zpow_left _

#print axioms v1_equiv
