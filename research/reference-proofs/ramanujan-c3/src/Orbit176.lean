import Comparison176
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



omit [IsTopologicalGroup G.group.adelic] in
theorem exact_same_orbit (C : PinnedAction D) (p : PlaceLift v)
    {X Q R : LocalWD p.frame (localDual B p)}
    (hq : ExactLocalAgreement p (d.element ^ (placeDegree k v : ℤ)) X Q)
    (hr : ExactLocalAgreement p (d.element ^ (placeDegree k v : ℤ)) X R) :
    Matches Q R := by
  obtain ⟨a,ha,ea,na⟩ := hq
  obtain ⟨b,hb,eb,nb⟩ := hr
  refine ⟨b*a⁻¹,B.J.mul_mem hb (B.J.inv_mem ha),?_,?_⟩
  · intro w
    let c := (d.element ^ (placeDegree k v : ℤ)) ^ (p.frame.degree w).toAdd
    let g := b*a⁻¹
    have hc : Commute c g.val :=
      ((d.commutes C (Reynolds.based_orbit D).generates g).zpow_left _).zpow_left _
    apply Subtype.ext
    change g.val * (Q.r w).val * g.val⁻¹ = (R.r w).val
    apply mul_left_cancel (a := c)
    rw [← mul_assoc,← mul_assoc,hc.eq,mul_assoc g.val c,← ea w,← eb w]
    change (b.val * a.val⁻¹) * (a.val * (X.r w).val * a.val⁻¹) * (b.val * a.val⁻¹)⁻¹ = _
    group
  · change Integration.conjMap (b.val * a.val⁻¹) Q.N = _
    rw [← Integration.conj_mul,← na,conjugate_cancel,nb]
#print axioms exact_same_orbit
