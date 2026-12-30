import NeutralFunction
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]

  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
  (hu : Cuspidal G k π e) (hz : Λ.subgroup ≤ π.ker)

include hr hc hu hz in
theorem neutral_range (hi : SmoothIrreducible π) (K : BundleLevel G.group.adelic)
    (x : fixedSpace π K.group) (hx : x ≠ 0) :
    ∀ z : V, neutralFunction I π e z ∈ shiftSpan (bundleFunctions I J Λ) := by
  let S := (shiftSpan (bundleFunctions I J Λ)).comap (neutralFunction I π e)
  have st (a : G.group.adelic) (u : V) (h : u ∈ S) : π a u ∈ S := by
    change neutralFunction I π e (π a u) ∈ shiftSpan (bundleFunctions I J Λ)
    rw [neutral_right]
    exact shift_stable _ _ _ h
  have xx : x.val ∈ S := by
    change neutralFunction I π e x.val ∈ shiftSpan (bundleFunctions I J Λ)
    rw [← level_evaluation I J Λ hr hc hu hz K x]
    exact (show ↥(shiftSpan (bundleFunctions I J Λ)) from
      intoAmbient I J Λ K (embedCusp k I J Λ K.group hr hc hu hz K.op x)).property
  have ht := (hi.2 S st).resolve_left fun eq => hx (Subtype.ext (by rw [eq] at xx;exact xx))
  intro z
  exact (show z ∈ S by rw [ht];trivial)

include hr hc hu hz in
theorem neutral_copy (hi : SmoothIrreducible π) (K : BundleLevel G.group.adelic)
    (x : fixedSpace π K.group) (hx : x ≠ 0) :
    ∃ f : V →ₗ[ℂ] (ambientBundle I J Λ).V,
      (∀ a z, f (π a z) = (ambientBundle I J Λ).π a (f z)) ∧
      ∀ M (y : fixedSpace π M.group),
        intoAmbient I J Λ M (embedCusp k I J Λ M.group hr hc hu hz M.op y) = f y.val := by
  let f := (neutralFunction I π e).codRestrict (shiftSpan (bundleFunctions I J Λ))
    (neutral_range I J Λ hr hc hu hz hi K x hx)
  exact ⟨f,fun a z => Subtype.ext (neutral_right I a z),
    fun M y => Subtype.ext (level_evaluation I J Λ hr hc hu hz M y)⟩
