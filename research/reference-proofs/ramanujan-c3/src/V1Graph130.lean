import PaperConsequence129
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

abbrev LeviCentersAt :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    ExcursionWord p.weil K.frame.G K.frame.J → BernsteinOperator R.analytic.L

variable {C p} (T : LeviCentersAt C p) (o : NormalizedOrders F)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G.group.localPoints v →* End ℂ V)
  (Q : LocalWD p.frame (localDual B p))

def V1Graph : Prop :=
  ∃ (S R : StandardLevi (G.group.localPoints v) r)
    (L : DualLeviAt C p S) (K : DualLeviAt C p R)
    (N : NestedLevi L K) (e : RealExponent S)
    (W X : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (σ : S.analytic.L →* End ℂ W) (τ : R.analytic.L →* End ℂ X)
    (P : LocalWD p.frame K.frame),
    StandardDatum N π σ τ (T R K) P o e Q

def V1Assignment {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : G.group.adelic →* End ℂ U) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (τ : G.group.localPoints v →* End ℂ W),
    LocalFactor G ρ v τ ∧ V1Graph T o τ Q

#print axioms V1Graph
#print axioms V1Assignment
