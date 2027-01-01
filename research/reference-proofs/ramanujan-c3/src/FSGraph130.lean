import FSData130
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)
variable {C p} (fs : LeviFSAt C p) (o : NormalizedOrders F)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G.group.localPoints v →* End ℂ V)
  (Q : LocalWD p.frame (localDual B p))

def FSGraph : Prop :=
  ∃ (S R : StandardLevi (G.group.localPoints v) r)
    (L : DualLeviAt C p S) (K : DualLeviAt C p R)
    (N : NestedLevi L K) (e : RealExponent S)
    (W X : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (σ : S.analytic.L →* End ℂ W) (τ : R.analytic.L →* End ℂ X)
    (P : LocalWD p.frame K.frame),
    UnitaryConstituent N.lower σ (τ.comp N.forget) ∧ FSSquare fs K τ P ∧
    StandardStep L π σ (N.inc.push P) o e Q

def FSAssignment {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : G.group.adelic →* End ℂ U) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (τ : G.group.localPoints v →* End ℂ W),
    LocalFactor G ρ v τ ∧ FSGraph fs o τ Q


theorem FSGraph.read (T : LeviCentersAt C p) (hr : ReadsFS fs T) (hq : FSGraph fs o π Q) :
    V1Graph T o π Q := by
  obtain ⟨S,R,L,K,N,e,W,X,a,b,c,d,σ,τ,P,hu,hp,hs⟩ := hq
  exact ⟨S,R,L,K,N,e,W,X,a,b,c,d,σ,τ,P,⟨hu,FSSquare.read fs T K τ P hr hp⟩,hs⟩

theorem FSAssignment.read (T : LeviCentersAt C p) (hr : ReadsFS fs T)
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : G.group.adelic →* End ℂ U) (h : FSAssignment fs o Q ρ) :
    V1Assignment T o Q ρ := by
  obtain ⟨W,a,b,τ,hτ,hq⟩ := h
  exact ⟨W,a,b,τ,hτ,FSGraph.read fs o τ Q T hr hq⟩

#print axioms FSGraph.read
#print axioms FSAssignment.read
