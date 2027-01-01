import Algebraic180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]

theorem avoid (j : AlgebraicClosure k →+* K) (t : K) (S : Finset K) :
    ∃ u : K, ‖u‖ = ‖t‖ ∧ ∀ z ∈ S, ‖t‖ ≤ ‖u - z‖ := by
  let B (z : K) := {x : AlgebraicClosure k | ‖t * j x - z‖ < ‖t‖}
  have small (z : K) : (B z).Subsingleton := by
    intro x hx y hy
    by_contra h
    have hl : ‖(t * j x - z) - (t * j y - z)‖ < ‖t‖ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
      rw [norm_neg]
      exact max_lt hx hy
    rw [sub_sub_sub_cancel_right,separated j h] at hl
    exact (lt_irrefl _) hl
  have hs := (S.finite_toSet.biUnion (fun z _ => (small z).finite)).insert 0
  obtain ⟨x,hx⟩ := hs.exists_notMem
  have h0 : x ≠ 0 := fun h => hx (Or.inl h)
  refine ⟨t * j x,by rw [norm_mul,finite_constant j h0,mul_one],?_⟩
  intro z hz
  by_contra! h
  exact hx (Or.inr (Set.mem_iUnion₂.mpr ⟨z,hz,h⟩))
#print axioms avoid
