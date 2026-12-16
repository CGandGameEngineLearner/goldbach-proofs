module

public import EHP.Deformation.RationalFlowRegularity

@[expose] public section

noncomputable section

open Polynomial Metric Set

namespace EHP

theorem exists_polynomial_target_flow (G : ℂ[X]) (hG : G ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ z ∈ U, ‖z‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ g : ℂ → ℂ → ℂ,
      (∀ z ∈ U, g 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun s => g s z) (G.eval (g t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (g t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (g t) z ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖g t z - z‖ ≤ M * ‖t‖) := by
  obtain ⟨R, hR, M, hM, g, hg0, hg, hga, hgi, hgd, _, hclose⟩ :=
    exists_regular_rational_flow G 1 hG U hU (by intro z _; simp)
      (max B 1) (hB.trans (le_max_left _ _)) (by
        intro z hz
        simp only [eval_one, inv_one]
        exact norm_prod_le_iff.mpr ⟨(hbounded z hz).trans (le_max_left _ _),
          by simpa only [norm_one] using le_max_right B 1⟩)
  refine ⟨R, hR, M, hM, g, hg0, ?_, hga, hgi, hgd, hclose⟩
  intro z hz t ht
  simpa only [eval_one, div_one] using hg z hz t ht

end EHP
