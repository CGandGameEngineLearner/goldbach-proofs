import Conjectures.TriangleLogSaving.Gh08.Support
import Conjectures.TriangleLogSaving.Gh08.Box

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AreaH

open scoped Topology

theorem kernel (ε:ℝ) (he:0<ε) : ∀ᶠ x:ℕ in atTop, ∀ H:ℕ,0<H → lv x H ≤ 9/10 → |kern x H - 1/(1-lv x H)| ≤ ε := by
  obtain ⟨c,x₀,hw⟩ := weighted (ε/100) (by positivity)
  filter_upwards [small, big_y c, eventually_ge_atTop x₀] with x hx hy h0 H hh hl
  have h := abs_le.mp (hw x h0 H hh (hy H hh hl))
  have h' := convert_box x H hx.1 hh
  have hpos : 0 < 1-lv x H := by linarith
  have ht : ε/10 ≤ ε*(1-lv x H) := by nlinarith
  rw [← mul_le_mul_iff_left₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos,
      sub_mul, div_mul_cancel₀ _ hpos.ne', h']
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end AreaH
