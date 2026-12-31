import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerA5
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB1e
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2

open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Unified uniform window lower bound combining Case A (`xc * Q ≤ p ≤ η * V`),
Case B1 (`η * V ≤ p ≤ V / 2 ∧ β ≤ R^{3/5}`), and
Case B2 (`η * V ≤ p ≤ V / 2 ∧ R^{3/5} ≤ β ∧ B ≤ C * Q`), following
Chapter 31 of LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

/-- **Uniform window lower bound** (`hwin_lo` for `Bridge.helix_of_window`). -/
theorem window_lower {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      xc * Q β l ≤ (p : ℝ) → Bval l (β l) p ≤ C * Q β l →
      Q β l * (pressure 0 - ε) - (1 + ε) * Bval l (β l) p ≤ Real.log (W (torus l) (β l) p) := by
  intro ε hε C hC
  obtain ⟨η, hη, hA⟩ := window_lower_A hp hβ hh hε
  have hB1 := window_lower_B1 hp hβ hh hη hε
  have hB2 := window_lower_B2 hp hβ hh hη hε hC
  filter_upwards [hA, hB1, hB2] with l hlA hlB1 hlB2 p h2p hpxc hBhi
  by_cases h1 : (p : ℝ) ≤ η * (V (torus l) : ℝ)
  · exact hlA p h2p hpxc h1
  · push Not at h1
    by_cases h2 : β l ≤ R l ^ ((3 : ℝ) / 5)
    · exact hlB1 p h2p h1.le h2
    · push Not at h2
      exact hlB2 p h2p h1.le h2.le hBhi

end FerroHelix
