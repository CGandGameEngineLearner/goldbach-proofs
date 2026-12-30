import Orbit176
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



variable (K₀ : BundleLevel G.group.adelic)
    (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
      End ℂ (cuspUnion k I J Λ K₀))


variable (p : ∀ w : Ramanujan.Place F, PlaceLift w)
    (T : ∀ w, LeviCentersAt C (p w)) (o : Ramanujan.Place F → NormalizedOrders F)
    (h : FullComparison I J Λ d hz K₀ A ι p T o)
include h

theorem assignment_one_orbit (w) :
    ∃ Q, V1Assignment (T w) (o w) Q π ∧
      ∀ R, V1Assignment (T w) (o w) R π → Matches Q R := by
  obtain ⟨_,⟨s,hs⟩,hu,hq,he⟩ := h
  obtain ⟨Q,hQ⟩ := hq w
  obtain ⟨t⟩ := hu w
  obtain ⟨X,⟨_,hm⟩,_⟩ := he s hs w t
  exact ⟨Q,hQ,fun R hR => exact_same_orbit d C (p w) (hm Q hQ) (hm R hR)⟩

theorem all_label_transport (w) :
    CoherentTransport (p w) {s : GlobalLabel F ℓ ι B | AllCopyLabel I J Λ hz K₀ A s} := by
  obtain ⟨_,_,hu,hq,he⟩ := h
  obtain ⟨Q,hQ⟩ := hq w
  obtain ⟨t⟩ := hu w
  apply common_target _ t (d.shiftedWeil (p w) C (Reynolds.based_orbit D).generates Q.r) Q.N
  intro i
  obtain ⟨X,⟨hw,hm⟩,_⟩ := he i.val i.property w t
  obtain ⟨g,hg,hr,hn⟩ := hm Q hQ
  refine ⟨X,g,hw,hg,fun a => ?_,hn⟩
  apply Subtype.ext
  have e := hr a
  rw [← zpow_mul] at e
  exact e
#print axioms assignment_one_orbit
#print axioms all_label_transport
