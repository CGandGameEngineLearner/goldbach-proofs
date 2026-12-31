-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib

namespace Maass.Automorphic.Gap
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {B : E →L[ℝ] E} {ρ : ℝ}

theorem le_of_geometric {a t C : ℝ} (p : 0 < ρ) (q : 0 < a) (h : ∀ n : ℕ, t ^ n * a ≤ C * ρ ^ n) : t ≤ ρ := by
  by_contra! l
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt (C / a) ((one_lt_div p).2 l)
  rw [div_pow, div_lt_div_iff₀ q (pow_pos p n)] at k
  exact (h n).not_gt k

end Maass.Automorphic.Gap
