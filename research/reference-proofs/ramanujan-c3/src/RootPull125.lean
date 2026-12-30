import RootEstimate125
namespace ResearchSupport.Defs.Ramanujan.C3.DegreeRoot
open Polynomial Topology Filter
noncomputable section
variable {K : Type} [NormedField K] [IsAlgClosed K]
variable {A : Type} [Group A] [TopologicalSpace A] (δ : A →* Kˣ) (hc : Continuous (fun x => (δ x : K)))
  {d : ℕ} {f : Kˣ →* Kˣ} (hf : LocalRoot d f)

include hc in
omit [IsAlgClosed K] in
theorem diff_small (x : A) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, ‖((δ y / δ x : Kˣ) : K) - 1‖ < r := by
  have h : Continuous (fun y => ‖(δ y : K) * ((δ x)⁻¹ : Kˣ).val - 1‖) :=
    ((hc.mul continuous_const).sub continuous_const).norm
  exact h.continuousAt.eventually (gt_mem_nhds (by simpa using hr))

include hc hf in
omit [IsAlgClosed K] in
theorem continuous_pull : Continuous (fun x => (f (δ x) : K)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hn : 0 < ‖(f (δ x) : K)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  obtain ⟨r,hr,h⟩ := hf _ (div_pos he hn)
  filter_upwards [diff_small δ hc x hr] with y hy
  have e := (h _ hy).1
  rw [_root_.map_div,Units.val_div_eq_div_val,div_sub_one (Units.ne_zero _),norm_div] at e
  rw [dist_eq_norm]
  exact (div_lt_div_iff_of_pos_right hn).mp e

#print axioms continuous_pull
