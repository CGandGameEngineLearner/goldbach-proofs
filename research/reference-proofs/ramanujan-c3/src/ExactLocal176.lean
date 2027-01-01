import FiniteCopies174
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



def ExactLocalAgreement (p : PlaceLift v) (z : (End ℂ (Fin m → ℂ))ˣ)
    (X Q : LocalWD p.frame (localDual B p)) : Prop :=
  ∃ g : B.G, g.val ∈ B.J ∧
    (∀ a : p.weil, g.val * (X.r a).val * g.val⁻¹ =
      z ^ (p.frame.degree a).toAdd * (Q.r a).val) ∧
    Integration.conjMap g.val X.N = Q.N

omit [IsTopologicalGroup G.group.adelic] in
theorem exact_local_iff (C : PinnedAction D) (s : GlobalLabel F ℓ ι B)
    (p : PlaceLift v) (t : TameSystem p ℓ)
    (Q : LocalWD p.frame (localDual B p)) :
    TwistedMatch s p t (d.element ^ (placeDegree k v : ℤ)) (fun w => (Q.r w).val) Q.N ↔
      ∃ X, WDRestriction s p t X ∧ ExactLocalAgreement p
        (d.element ^ (placeDegree k v : ℤ)) X Q := by
  constructor
  · intro h
    obtain ⟨X,⟨hw,⟨g,hg,hr,hn⟩,_⟩,_⟩ := (full_iff_twisted d p C Q s t).mpr h
    refine ⟨X,hw,g,hg,fun a => ?_,hn⟩
    rw [← zpow_mul]
    exact congrArg Subtype.val (hr a)
  · rintro ⟨X,hw,g,hg,hr,hn⟩
    have hf : FullMatchAt s p t X := by
      refine ⟨X,hw,1,B.J.one_mem,by simp,?_⟩
      simp [Integration.conjMap]
    refine (twist_match_iff s p t X _ _ _ g⁻¹ (B.J.inv_mem hg) ?_ ?_).mp hf
    · intro a
      rw [← hr a]
      change g.val⁻¹ * (g.val * (X.r a).val * g.val⁻¹) * (g.val⁻¹)⁻¹ = _
      group
    · rw [← hn]
      exact conjugate_cancel _ _
#print axioms exact_local_iff
