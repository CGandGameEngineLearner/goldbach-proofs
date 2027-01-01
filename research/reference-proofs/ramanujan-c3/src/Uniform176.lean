import ExactLocal176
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
theorem uniform_local_iff (C : PinnedAction D) (s : GlobalLabel F ℓ ι B)
    (p : PlaceLift v) (t : TameSystem p ℓ)
    (test : LocalWD p.frame (localDual B p) → Prop) :
    (∀ Q, test Q → TwistedMatch s p t (d.element ^ (placeDegree k v : ℤ))
      (fun w => (Q.r w).val) Q.N) ↔
    ∃! X, WDRestriction s p t X ∧
      ∀ Q, test Q → ExactLocalAgreement p (d.element ^ (placeDegree k v : ℤ)) X Q := by
  constructor
  · intro h
    let _ : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
    obtain ⟨X,hw,_⟩ := local_monodromy p t s k
    refine ⟨X,⟨hw,?_⟩,fun R hr => same_restriction s p t X R hr.1 hw⟩
    intro Q hq
    obtain ⟨R,hr,he⟩ := (exact_local_iff d C s p t Q).mp (h Q hq)
    rwa [same_restriction s p t X R hr hw] at he
  · rintro ⟨X,⟨hw,h⟩,_⟩ Q hq
    exact (exact_local_iff d C s p t Q).mpr ⟨X,hw,h Q hq⟩
#print axioms uniform_local_iff
