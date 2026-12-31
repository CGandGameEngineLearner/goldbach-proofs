import Mathlib
import Conjectures.EdgePublic.GeoDesignCodeProduct.AsymptoticsC

theorem Conjectures.EdgePublic.GeoDesignCodeProduct : (by
  classical
  exact (∀ P : ℕ → ℝ → ℝ, (∀ t, P 0 t = 1) → (∀ t, P 1 t = t) →
 (∀ (l : ℕ) t, ((l:ℝ)+2)*P (l+2) t = (2*(l:ℝ)+3)*t*P (l+1) t-((l:ℝ)+1)*P l t) →

let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l*P l u
let ok := fun a : ℕ → ℝ => Summable (fun l => |a l|) ∧ 0 < a 0
let D := fun k : ℕ => sSup {r : ℝ | ∃ a, ok a ∧ r = F a 1/a 0 ∧
 (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F a u) ∧ (∀ l > k, a l ≤ 0)}
let C := fun k : ℕ => sInf {r : ℝ | ∃ a, ok a ∧ r = F a 1/a 0 ∧
 (∀ u ∈ Set.Icc (-1) 1, 1/(k:ℝ)^2 ≤ 2-2*u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)}
Filter.Tendsto (fun k : ℕ => D k*C k/(k:ℝ)^4) Filter.atTop (nhds 4))) := by
  intro P h0 h1 hrec
  exact GeoDCP.main_limit h0 h1 hrec
