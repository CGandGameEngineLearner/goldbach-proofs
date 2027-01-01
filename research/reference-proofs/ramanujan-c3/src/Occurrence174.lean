import EveryCopy174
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
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)


variable (K₀ : BundleLevel G.group.adelic)
    (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
      End ℂ (cuspUnion k I J P.Λ K₀))

def OccursForRepresentation (s : GlobalLabel F ℓ ι B) : Prop :=
  ∃ e' : V →ₗ[ℂ] ℂ, e' ≠ 0 ∧
  ∃ (hr' : RationalEval k (twistAction π P.η) e')
    (hc' : CompactModuloCenter G k (twistAction π P.η) e')
    (hu' : Cuspidal G k (twistAction π P.η) e'),
    CuspOccurs I J P.Λ (cuspIn k I J P.Λ K₀) A hr' hc' hu' P.hz s

def RepresentationConclusion (ι : PadicAlgCl ℓ ≃+* ℂ)
    (fs : ∀ w, LeviFSAt C (Y w).place) : Prop :=
  let Z := {s : GlobalLabel F ℓ ι B | OccursForRepresentation I J P K₀ A s}
  EveryLocalTempered G π ∧ Z.Nonempty ∧
  (∀ w, Nonempty (TameSystem (Y w).place ℓ)) ∧
  (∀ w, ∃ Q, FSAssignment (fs w) (Y w).order Q π) ∧
  ∀ s ∈ Z, ∀ w, ∀ Q, FSAssignment (fs w) (Y w).order Q π →
    ∀ t : TameSystem (Y w).place ℓ,
      TwistedMatch s (Y w).place t (P.d.element ^ (placeDegree k w : ℤ)) (fun a => (Q.r a).val) Q.N
#print axioms OccursForRepresentation
#print axioms RepresentationConclusion

theorem union_of_copies (fs : ∀ w, LeviFSAt C (Y w).place)
    (h : ∀ e' : V →ₗ[ℂ] ℂ, e' ≠ 0 →
      ∀ (hr' : RationalEval k (twistAction π P.η) e')
        (hc' : CompactModuloCenter G k (twistAction π P.η) e')
        (hu' : Cuspidal G k (twistAction π P.η) e'),
      CuspConclusion I J P.Λ hr' hc' hu' P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order)) :
    RepresentationConclusion I J P Y K₀ A ι fs := by
  obtain ⟨ht,⟨s,hs⟩,htame,ha,_⟩ := h P.e P.hne P.hr P.hc P.hu
  refine ⟨ht,⟨s,P.e,P.hne,P.hr,P.hc,P.hu,hs⟩,htame,ha,?_⟩
  rintro s' ⟨e',hne,hr',hc',hu',hs'⟩
  exact (h e' hne hr' hc' hu').2.2.2.2 s' hs'
#print axioms union_of_copies
