import Monomial167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


theorem eval_coordRing (f : coordRing r →ₐ[ℂ] ℂ) :
    ∃ x : SatTorus r, ∀ g : coordRing r, f g = g.val x := by
  obtain ⟨x,hx⟩ := eval_monomial f
  refine ⟨x,?_⟩
  rintro ⟨g,hg⟩
  change g ∈ laurent r at hg
  change f ⟨g,hg⟩ = g x
  induction hg using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a,rfl⟩ := ht
    exact hx a
  | zero => exact map_zero f
  | add a b ha hb ea eb =>
    change f (⟨a,ha⟩ + ⟨b,hb⟩) = a x + b x
    rw [map_add,ea,eb]
  | smul c a ha ea =>
    change f (c • (⟨a,ha⟩ : coordRing r)) = c • a x
    rw [map_smul,ea]

variable [Group W]
theorem WeylAction.eval_fixed (P : WeylAction r W) (hm : P.MonomialAction)
    (f : P.fixedRing →ₐ[ℂ] ℂ) :
    ∃ x : SatTorus r, ∀ g : P.fixedRing, f g = g.val.val x := by
  have := P.fixed_integral hm
  obtain ⟨l,hl⟩ := Resolution.extend_scalar P.fixedRing f
  obtain ⟨x,hx⟩ := eval_coordRing l
  exact ⟨x,fun g => (hl g).symm.trans (hx g.val)⟩
#print axioms WeylAction.eval_fixed
