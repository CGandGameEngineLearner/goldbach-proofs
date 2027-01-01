import StandardZero
import FinitePure
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def ZeroStandard (legs : LeviLegFamily C p) (o : NormalizedOrders F)
    (π : G.group.localPoints v →* End ℂ V) (Q : LocalWD p.frame (localDual B p)) : Prop :=
  ∃ (S R : StandardLevi (G.group.localPoints v) r)
    (L : DualLeviAt C p S) (K : DualLeviAt C p R)
    (N : NestedLevi L K) (e : RealExponent S)
    (W X : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (σ : S.analytic.L →* End ℂ W) (τ : R.analytic.L →* End ℂ X)
    (P : LocalWD p.frame K.frame),
    StandardDatum N π σ τ (legs R K).center P o e Q ∧
    exponentElement e D p = 1 ∧
    (∀ b, ∑ i, e.power i * (pairing (e.weight i) b : ℝ) = 0) ∧
    (∀ a b, SimpleWeight S.torus S.G.borel.geom a → CorootOf S.torus a b →
      Positive S.torus S.L.geom a) ∧ TemperedUnitary σ

theorem graph_zero (bound : PureBoundGoal) {legs : LeviLegFamily C p} {o : NormalizedOrders F}
    {π : G.group.localPoints v →* End ℂ V} {Q : LocalWD p.frame (localDual B p)}
    (h : LocalInductionGraph legs o π Q) (hp : PureZero Q) : ZeroStandard legs o π Q := by
  obtain ⟨S,R,L,K,N,e,W,X,w1,w2,x1,x2,σ,τ,P,ha⟩ := h
  exact ⟨S,R,L,K,N,e,W,X,w1,w2,x1,x2,σ,τ,P,ha,standard_zero e bound ha hp⟩
