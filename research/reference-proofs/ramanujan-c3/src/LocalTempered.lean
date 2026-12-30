import PowerTorus
import PlacesZero
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]


def ContainsSimples (S : StandardLevi (G.group.localPoints v) r) : Prop :=
  ∀ a b, SimpleWeight S.torus S.G.borel.geom a → CorootOf S.torus a b →
    Positive S.torus S.L.geom a

def LeviGeometry (C : PinnedAction D) (p : PlaceLift v) : Prop :=
  ∀ S : StandardLevi (G.group.localPoints v) r, DualLeviAt C p S →
    ContainsSimples S → S.G.group.geom ≤ S.L.geom ∧ PowerTorus S

theorem zero_tempered (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (transfer : TransportGoal) (geometry : LeviGeometry C p)
    {legs : LeviLegFamily C p} {o : NormalizedOrders F}
    {π : G.group.localPoints v →* End ℂ V} {Q : LocalWD p.frame (localDual B p)}
    (hp : SmoothAdmissibleUnitary π) (h : ZeroStandard legs o π Q) :
    TemperedUnitary π := by
  obtain ⟨S,R,L,K,N,e,W,X,w1,w2,x1,x2,σ,τ,P,datum,_,hz,hs,_⟩ := h
  obtain ⟨hl,ht⟩ := geometry S L hs
  obtain ⟨_,χ,hχ,hq⟩ := datum.2.1
  have hc := power_character_one ht e hz (Nat.zero_lt_of_lt p.q_gt) hχ
  obtain ⟨hK,ho⟩ := GroupModel.level_compact_open k G.group v
  exact whole_tempered S.analytic transfer (whole_levi hl) _ hK ho hp hc hq
