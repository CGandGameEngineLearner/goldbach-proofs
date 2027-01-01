import Conjugacy176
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
theorem carry_exact {s s' : GlobalLabel F ℓ ι B} {p : PlaceLift v} {t : TameSystem p ℓ}
    {X X' Q : LocalWD p.frame (localDual B p)}
    {z : (End ℂ (Fin m → ℂ))ˣ} (a : B.G)
    (ha : LabelTransport p s' s a)
    (hx : WDRestriction s p t X) (hx' : WDRestriction s' p t X')
    (he : ExactLocalAgreement p z X Q) : ExactLocalAgreement p z X' Q := by
  obtain ⟨g,hg,hr,hn⟩ := he
  obtain ⟨hw,hN⟩ := ha.2.2 t X' X hx' hx
  refine ⟨g*a,B.J.mul_mem hg ha.1,fun w => ?_,?_⟩
  · have e : a.val * (X'.r w).val * a.val⁻¹ = (X.r w).val := congrArg Subtype.val (hw w)
    rw [← hr,← e]
    change (g.val*a.val) * (X'.r w).val * (g.val*a.val)⁻¹ = _
    group
  · change Integration.conjMap (g.val * a.val) X'.N = _
    rw [← Integration.conj_mul,hN,hn]
#print axioms carry_exact
