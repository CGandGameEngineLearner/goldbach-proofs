import Main
import RSBounds.Targets

/-! Minimal GRH adapter for the Ramaré discharge: only `finiteRH_rs75`. -/

namespace TernaryGoldbach

theorem finiteRH_of_grh (A : ℝ) : RSBounds.Goals.FiniteRH A := by
  intro ρ hz h0 h1 _
  refine _root_.riemannZeta_eq_zero_re ρ hz ?_ ?_
  · rintro ⟨n, rfl⟩
    have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp [Complex.mul_re, Complex.add_re]
    rw [hre] at h0
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro h
    rw [h] at h1
    norm_num at h1

theorem finiteRH_rs75 : RSBounds.Goals.FiniteRH 1894438.5122 := finiteRH_of_grh _

end TernaryGoldbach
