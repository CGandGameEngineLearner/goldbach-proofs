module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology

namespace EHP

/-- Removal of a cutoff from a convergent family, using an error bound
uniform in the family parameter. Both limits are ordinary real limits. -/
theorem tendsto_of_uniform_cutoff (F : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (g E : ℝ → ℝ) (L R₀ : ℝ)
    (hclip : ∀ R > R₀, Tendsto (f R) atTop (𝓝 (g R)))
    (herror : ∀ R > R₀, ∀ k, |F k - f R k| ≤ E R)
    (hE : Tendsto E atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto F atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have heps : 0 < ε / 3 := by positivity
  have he := (Metric.tendsto_nhds.mp hE) (ε / 3) heps
  have hg' := (Metric.tendsto_nhds.mp hg) (ε / 3) heps
  obtain ⟨R, hR, heR, hgR⟩ := ((eventually_gt_atTop R₀).and (he.and hg')).exists
  have hf := (Metric.tendsto_nhds.mp (hclip R hR)) (ε / 3) heps
  filter_upwards [hf] with k hk
  rw [Real.dist_eq] at heR hgR hk ⊢
  rw [sub_zero] at heR
  have H := abs_sub_le (F k) (f R k) L
  have H' := abs_sub_le (f R k) (g R) L
  have Herr := herror R hR k
  have HE : E R < ε / 3 := (le_abs_self (E R)).trans_lt heR
  linarith

end EHP
