import ZeroExponent
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S : StandardLevi (G.group.localPoints v) r}
  (e : RealExponent S)


open ResearchSupport.Defs.Ramanujan.Integration


def PureBoundGoal : Prop := (
  by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V)
    (P Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B), ResearchSupport.Defs.Ramanujan.C3.PureZero P → ResearchSupport.Defs.Ramanujan.C3.PureZero Q →
    ∀ (X : Module.End ℂ V) (a : ℂ), X ≠ 0 → Q.N * X = X * P.N →
      (Q.r D.frob).val.val * X = a • (X * (P.r D.frob).val.val) → ‖a‖ ≤ 1)


variable {R : StandardLevi (G.group.localPoints v) r}
  {L : DualLeviAt C p S} {K : DualLeviAt C p R}
  {V W X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {N : NestedLevi L K}
  {π : G.group.localPoints v →* Module.End ℂ V}
  {σ : S.analytic.L →* Module.End ℂ W}
  {τ : R.analytic.L →* Module.End ℂ X}
  {T : ExcursionWord p.weil K.frame.G K.frame.J → BernsteinOperator R.analytic.L}
  {P : LocalWD p.frame K.frame}
  {o : NormalizedOrders F} {Q : LocalWD p.frame (localDual B p)}

theorem standard_zero (bound : PureBoundGoal)
    (h : StandardDatum N π σ τ T P o e Q) (hp : PureZero Q) :
    exponentElement e D p = 1 ∧
    (∀ b, ∑ i, e.power i * (pairing (e.weight i) b : ℝ) = 0) ∧
    (∀ a b, SimpleWeight S.torus S.G.borel.geom a → CorootOf S.torus a b →
      Positive S.torus S.L.geom a) ∧
    TemperedUnitary σ := by
  obtain ⟨hd,⟨dom,χ,_,_,_,hs,_⟩,U,ht,hm⟩ := h
  have h₁ := L.inc.preservesPureZero (temperedDatum_pure N σ τ T P hd).2.1
  have h₂ := (Conjectures.GeneralizedRamanujan.PureZeroTransport _ _ _ _ _ _ hm).mpr hp
  obtain ⟨hc,hn⟩ := twist_commutes e L _ U ht
  have b₁ := bound _ _ _ _ _ _ h₁ h₂
  have b₂ := bound _ _ _ _ _ _ h₂ h₁
  have he := pure_twist_trivial e L _ U ht b₁ b₂ hc hn
  have hz := exponent_zero e D p he
  refine ⟨he,hz,?_,hs⟩
  intro a b ha hb
  by_contra h
  exact (dom a b ha hb h).ne (hz b).symm
