import Pair162
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

theorem paired (T : Bool → End ℂ E) (d : Bool → ℂ)
    (ha : ∀ v, ⟪T false v,v⟫_ℂ = ⟪v,T true v⟫_ℂ)
    (hp : ∀ η : ℝ, 0 < η → ∃ v, residual Finset.univ T d v < (η/3)^2 * ‖v‖^2) :
    d true = star (d false) := by
  by_contra he
  let η := ‖d true - star (d false)‖
  have ht : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  obtain ⟨v,hv⟩ := hp η ht
  have h₁ := norm_error T d v ht hv false
  have h₂ := norm_error T d v ht hv true
  have hn : 0 < ‖v‖ := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
      ((norm_nonneg _).trans_lt h₁)
  have h := (adj_error (d false) (d true) _ _ _ (ha v)).trans_lt
    (add_lt_add (mul_lt_mul_of_pos_right h₁ hn) (mul_lt_mul_of_pos_left h₂ hn))
  apply h.not_ge
  change _ ≤ η * ‖v‖^2
  linarith only [show 0 < η * ‖v‖^2 from by positivity]

#print axioms paired
