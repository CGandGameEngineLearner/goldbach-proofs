import CuspOccurs131
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {η : G.group.adelic →* ℂˣ}
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  {X : Submodule ℂ (I.I → G.group.adelic → ℂ)}
  (j : ∀ K : BundleLevel G.group.adelic, CuspidalBundle k I J Λ K.group →ₗ[ℂ] X)
  (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J → End ℂ X)
  (S : BundleOperators k I J Λ B)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)


variable {r : ℕ} {D : BasedDual G B r} (C : PinnedAction D)
    (d : DualDegreeData k D η)
    (p : ∀ w : Ramanujan.Place F, PlaceLift w)
    (T : ∀ w, LeviFSAt C (p w)) (o : Ramanujan.Place F → NormalizedOrders F)

def CuspConclusion : Prop :=
  let Z := {s : GlobalLabel F ℓ ι B | CuspOccurs I J Λ j A hr hc hu hz s}
  (∀ w : Ramanujan.Place F, ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (τ : G.group.localPoints w →* End ℂ U), LocalFactor G π w τ → TemperedAt G w τ) ∧
  Z.Nonempty ∧
  (∀ w, Nonempty (TameSystem (p w) ℓ)) ∧
  (∀ w, ∃ Q, FSAssignment (T w) (o w) Q π) ∧
  ∀ s ∈ Z, ∀ w, ∀ Q, FSAssignment (T w) (o w) Q π →
    ∀ t : TameSystem (p w) ℓ,
      TwistedMatch s (p w) t (d.element ^ (placeDegree k w : ℤ)) (fun a => (Q.r a).val) Q.N

theorem cusp_equiv (ev : ∀ K x i, (j K x).val i = (x i).val)
    (res : ∀ w K y, A w (j K y) = j K (S K w y)) :
    CuspConclusion I J Λ hr hc hu hz j A ι C d p T o ↔
    FSConclusion I J Λ hr hc hu hz S ι C d p T o := by
  have eq : {s : GlobalLabel F ℓ ι B | CuspOccurs I J Λ j A hr hc hu hz s} =
      {s : GlobalLabel F ℓ ι B | AppearsSomewhere k I J Λ hr hc hu hz S s} :=
    Set.ext fun s => cusp_occurs_iff I J Λ j A hr hc hu hz s S ev res
  unfold CuspConclusion FSConclusion
  rw [eq]

#print axioms cusp_equiv
