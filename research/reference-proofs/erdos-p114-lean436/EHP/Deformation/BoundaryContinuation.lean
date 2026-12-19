module

public import EHP.Deformation.Continuation

@[expose] public section

noncomputable section

open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- A bounded holomorphic ODE solution on a convex domain extends across
a boundary point whenever its states remain bounded near that point. -/
theorem holomorphic_ode_extends_at_boundary (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (f : ℂ → E) (U : Set ℂ)
    (hU : IsOpen U) (hconv : Convex ℝ U) (ξ : ℂ) (hξ : ξ ∈ closure U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (ε B : ℝ) (hε : 0 < ε)
    (hbound : ∀ z ∈ U ∩ ball ξ ε, ‖f z‖ ≤ B) :
    ∃ W : Set ℂ, ∃ g : ℂ → E, IsOpen W ∧ ξ ∈ W ∧
      EqOn g f (U ∩ W) ∧ ∀ z ∈ W, HasDerivAt g (V (g z)) z := by
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV (max B 0) (le_max_right _ _)
  obtain ⟨c, hcU, hdist⟩ := Metric.mem_closure_iff.mp hξ (min ε δ) (lt_min hε hδ)
  have hcε : c ∈ ball ξ ε := by
    rw [mem_ball, dist_comm]
    exact hdist.trans_le (min_le_left _ _)
  obtain ⟨G, hG0, hG⟩ := hex (f c) ((hbound c ⟨hcU, hcε⟩).trans (le_max_left _ _))
  let g : ℂ → E := fun z => G (z - c)
  have hg (z : ℂ) (hz : z ∈ ball c δ) : HasDerivAt g (V (g z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
    simpa only [g, Function.comp_def, one_smul] using!
      (hG (z - c) hz').scomp z ((hasDerivAt_id z).sub_const c)
  refine ⟨ball c δ, g, isOpen_ball, hdist.trans_le (min_le_right _ _), ?_, hg⟩
  apply holomorphic_ode_unique_at V hV g f (U ∩ ball c δ)
    (hU.inter isOpen_ball) (hconv.inter (convex_ball c δ)).isPreconnected
    c ⟨hcU, mem_ball_self hδ⟩
    (fun z hz => hg z hz.2) (fun z hz => hf z hz.1)
  simpa only [g, sub_self] using hG0

end EHP
