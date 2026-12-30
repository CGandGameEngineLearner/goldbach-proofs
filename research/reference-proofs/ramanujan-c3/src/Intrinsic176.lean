import Uniform176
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

def AllCopyLabel (s : GlobalLabel F ℓ ι B) : Prop :=
  ∃ e' : V →ₗ[ℂ] ℂ, e' ≠ 0 ∧
  ∃ (hr' : RationalEval k (twistAction π η) e')
    (hc' : CompactModuloCenter G k (twistAction π η) e')
    (hu' : Cuspidal G k (twistAction π η) e'),
    CuspOccurs I J Λ (cuspIn k I J Λ K₀) A hr' hc' hu' hz s

def FullComparison (ι : PadicAlgCl ℓ ≃+* ℂ)
    (p : ∀ w : Ramanujan.Place F, PlaceLift w)
    (T : ∀ w, LeviCentersAt C (p w)) (o : Ramanujan.Place F → NormalizedOrders F) : Prop :=
  let Z := {s : GlobalLabel F ℓ ι B | AllCopyLabel I J Λ hz K₀ A s}
  EveryLocalTempered G π ∧ Z.Nonempty ∧
  (∀ w, Nonempty (TameSystem (p w) ℓ)) ∧
  (∀ w, ∃ Q, V1Assignment (T w) (o w) Q π) ∧
  ∀ s ∈ Z, ∀ w, ∀ t : TameSystem (p w) ℓ,
    ∃! X, WDRestriction s (p w) t X ∧
      ∀ Q, V1Assignment (T w) (o w) Q π →
        ExactLocalAgreement (p w) (d.element ^ (placeDegree k w : ℤ)) X Q
#print axioms FullComparison
#print axioms AllCopyLabel
