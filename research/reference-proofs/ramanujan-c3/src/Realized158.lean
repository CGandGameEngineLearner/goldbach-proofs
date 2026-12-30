import Disc158
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

open Field
def realized (H : Horosphere r N) : Prop :=
  ∃ (k F : Type) (_ : Field k) (_ : Finite k) (_ : Field F)
    (_ : Algebra (RatFunc k) F) (_ : FunctionField k F)
    (v : Ramanujan.Place F) (x : v.val) (hx : Irreducible x)
    (m : ℕ) (W : Weights r (Fin m)) (R : RootChart (placeDisc k v x hx) W N)
    (χ : Multiplicative (Lattice r) →* ℂˣ) (hu : ∀ a, ‖(χ a : ℂ)‖ = 1),
    H = ⟨R.contraction,R.tor,fun a => χ (Multiplicative.ofAdd a), fun a => hu (Multiplicative.ofAdd a)⟩

theorem realized_laws {H : Horosphere r N} (h : realized H) : H.Laws := by
  obtain ⟨k,F,_,_,_,_,_,v,x,hx,m,W,R,χ,hu,rfl⟩ := h
  refine ⟨R.inverse_action,?_⟩
  intro a b
  exact congrArg Units.val (map_mul χ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))

#print axioms realized_laws
