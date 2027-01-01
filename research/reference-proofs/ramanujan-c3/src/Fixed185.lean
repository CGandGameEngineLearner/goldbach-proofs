import Full181

/-! Theorem C, relative to a fixed system of local and global legs.
The systems are parameters of the statement, never existential witnesses
inside the matching predicate. No input asserting the target comparison.
Source: EDGE-Public, 02 §V1 and Appendix A, 04 §C3, revision 9eae387a. -/
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {I : PureInnerIndex G.group}
  {J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i)}
  [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

/-- Fix the leg functors before varying the representation or the label.
The global functor acts on the entire sum, for each central lattice. -/
structure FixedLegs (C : PinnedAction D) (I : PureInnerIndex G.group)
    (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
    (ι : PadicAlgCl ℓ ≃+* ℂ) (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] where
  place : ∀ v : Ramanujan.Place F, PlaceLift v
  order : NormalizedOrders F
  levi : ∀ v, LeviLegFamily C (place v)
  bundle : ∀ Λ : CenterLattice G.group k, AmbientLegs I J Λ B
  stable : ∀ Λ, PreservesLevels I J Λ (bundle Λ)
  equivariant : ∀ Λ, AmbientEquivariance I J Λ (bundle Λ)

namespace FixedLegs
variable (L : FixedLegs C I J ι k)

def centers (v : Ramanujan.Place F) : LeviCentersAt C (L.place v) :=
  fun R K => (L.levi v R K).center

def operators (Λ : CenterLattice G.group k) : BundleOperators k I J Λ B :=
  fun K => wordOperator (levelSystem I J Λ (L.bundle Λ) (L.stable Λ) K)

/-- No local parameter is selected in advance. -/
def localGraph (π : G.group.adelic →* Module.End ℂ V) (v : Ramanujan.Place F)
    (Q : LocalWD (L.place v).frame (localDual B (L.place v))) : Prop :=
  V1Assignment (L.centers v) L.order Q π

variable (P : DegreeSetup k D π)

/-- Ordinary copies vary, but the joint algebra is fixed across all copies. -/
def occurs (s : GlobalLabel F ℓ ι B) : Prop :=
  ∃ e : V →ₗ[ℂ] ℂ, e ≠ 0 ∧
    ∃ (hr : RationalEval k (twistAction π P.η) e)
      (hc : CompactModuloCenter G k (twistAction π P.η) e)
      (hu : Cuspidal G k (twistAction π P.η) e),
      AppearsSomewhere k I J P.Λ hr hc hu P.hz (L.operators P.Λ) s

def matchesAt (s : GlobalLabel F ℓ ι B) (v : Ramanujan.Place F)
    (t : TameSystem (L.place v) ℓ) : Prop :=
  ∃! X, WDRestriction s (L.place v) t X ∧
    ∀ Q, L.localGraph π v Q →
      ExactLocalAgreement (L.place v) (P.d.element ^ (placeDegree k v : ℤ)) X Q

/-- Include existence so that empty label or assignment sets cannot certify C2. -/
def formulaC2 : Prop :=
  (∃ s, L.occurs P s) ∧
  (∀ v, Nonempty (TameSystem (L.place v) ℓ)) ∧
  (∀ v, ∃ Q, L.localGraph π v Q) ∧
  ∀ s, L.occurs P s → ∀ v t, L.matchesAt P s v t

def comparison : Prop := EveryLocalTempered G π ∧ L.formulaC2 P

/-- The representation and the normalization are not fixed by the leg functors. -/
def relativeTheoremC : Prop :=
  ringChar F ≠ ℓ →
  ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : G.group.adelic →* Module.End ℂ U), GenericUnitaryCusp G k ρ →
    Nonempty (DegreeSetup k D ρ) ∧ ∀ N : DegreeSetup k D ρ, L.comparison N

end FixedLegs
end
end ResearchSupport.Defs.Ramanujan.C3
#print axioms ResearchSupport.Defs.Ramanujan.C3.FixedLegs.relativeTheoremC
