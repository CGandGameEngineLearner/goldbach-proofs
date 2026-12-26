import Conjectures.TriangleLogSaving.Fb08.GrhAssembly
import Conjectures.TriangleLogSaving.Fb08.MinorControl
import Conjectures.TriangleLogSaving.Fb08.Energy
import Conjectures.TriangleLogSaving.Fb08.FourierMeans
import Conjectures.TriangleLogSaving.Fb08.Window
import Conjectures.TriangleLogSaving.Fb08.BiasPhysical
import Conjectures.TriangleLogSaving.Fb08.Density

namespace FB08
open scoped Classical

theorem solve (h : Grh) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      η*(E X).card ≤ (((E X).filter fun n => ok c n).card:ℝ) :=
  assembly bias_physical (peak_control_of_grh_F (grh_F h))
    energy_bound fourier_rows many_rows

end FB08
