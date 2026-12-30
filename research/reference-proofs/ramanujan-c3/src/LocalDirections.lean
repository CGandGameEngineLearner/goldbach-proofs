import SingleDerived
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {E : Type} [Field E] [Algebra (RatFunc k) E] [FunctionField k E]

def directions (hD : AlgebraicDerived D U) (v : Ramanujan.Place F)
    (lift : Adeles E → U.adelic) : Set (U.localPoints v) :=
  {y | (∃ d, y = localMap hD.1 v d) ∨ ∃ x, Supported hD v (lift x) ∧ y = lift x v}

theorem directions_trivial (hr : RegularCharacter Q U ψ)
    (hD : AlgebraicDerived D U) (v : Ramanujan.Place F) (lift : Adeles E → U.adelic)
    (ht : ∀ x, ψ (lift x) = 1) :
    closure (Subgroup.closure (directions hD v lift) : Set (U.localPoints v)) ⊆
      (component v ψ).ker := by
  have hc : IsClosed ((component v ψ).ker : Set (U.localPoints v)) :=
    isClosed_eq (component_tests v hr).1 continuous_const
  apply closure_minimal _ hc
  change Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro y (⟨d,rfl⟩|⟨x,hx,rfl⟩)
  · exact (component_inclusion v (ψ := ψ) hD.1 d).trans (trivial_derived hr hD _)
  · exact (supported_eval hr hx).symm.trans (ht x)
