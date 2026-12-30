import V1Conclusion130
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open WordComparison
variable {C p} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {π : G.group.adelic →* End ℂ U} (Y : LocalChoice C π v)

def LocalChoice.centers : LeviCentersAt C Y.place :=
  fun S L => (Y.leg S L).center

theorem LocalChoice.assigned : V1Assignment Y.centers Y.order Y.param π :=
  ⟨Y.W,Y.norm,Y.ip,Y.factor,Y.localFactor,Y.graph⟩

theorem LocalChoice.compare_v1 (hir : SmoothIrreducible π)
    (Q : LocalWD Y.place.frame (localDual B Y.place))
    (hq : V1Assignment Y.centers Y.order Q π) (op : Q.openOrbit) :
    Matches Q Y.param := by
  obtain ⟨W,_,_,τ,hτ,h⟩ := hq
  have g : LocalInductionGraph Y.leg Y.order τ Q := h
  exact factor_parameters hir hτ Y.localFactor Y.laws Y.laws g Y.graph op Y.open_orbit

#print axioms LocalChoice.assigned
#print axioms LocalChoice.compare_v1
