import Conjectures.TriangleLogSaving.Oy01.AuxBase

namespace OWaux
open Finset PairErasure
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
lemma scaleCenter (m d : ℕ → ℝ) (hp : Pos m) :
    ∃ z : ℕ → ℝ, (∀ x ∈ D, |d x| < z x) ∧ ∀ U, obs U m = 0 → obs U z = 0 := by
  let a := ∑ x ∈ D, |d x| / m x
  refine ⟨fun x => (a + 1) * m x, ?_, ?_⟩
  · intro x hx
    have h : |d x| / m x ≤ a := single_le_sum (f := fun y => |d y| / m y)
      (fun y hy => div_nonneg (abs_nonneg _) (hp y hy).le) hx
    have hl : |d x| / m x < a + 1 := h.trans_lt (lt_add_one a)
    exact (div_lt_iff₀ (hp x hx)).mp hl
  · intro U hu
    refine Eq.trans (b := (a + 1) * obs U m) ?_ (by rw [hu,mul_zero])
    unfold obs
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp [hx]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
lemma sameObs {w v : ℕ → ℝ} (he : eqD w v) (U : Finset ℕ) :
    obs U w = obs U v := by
  unfold obs
  apply sum_congr rfl
  intro x hx
  rw [he x hx]

end OWaux
