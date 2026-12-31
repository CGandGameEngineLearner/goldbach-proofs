import Conjectures.TriangleLogSaving.Gh08.Pnt
import Conjectures.TriangleLogSaving.Gh08.Tent
import Conjectures.TriangleLogSaving.Gh08.Smooth
import Conjectures.TriangleLogSaving.Gh08.Ints

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace AreaH

theorem triangle (ε : ℝ) (he : 0 < ε) : ∀ᶠ x : ℕ in atTop,
    ∀ k : ℕ, x < 4*k → k ≤ x →
    |(row x k).card * (Real.log x / (x:ℝ)) - tent ((k:ℝ)/x)| ≤ ε := by
  have hd : 0 < ε/2 := by positivity
  have hlim : Tendsto (fun x : ℕ => Real.log x / (x:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (pnt _ hd),
    hlim.eventually (ge_mem_nhds hd), eventually_gt_atTop 0] with x h hsmall hx
  intro k hk hk'
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  have hl : 1/4 < (k:ℝ)/x := by
    rw [lt_div_iff₀ hp]
    linarith [show (x:ℝ) < 4*k by exact_mod_cast hk]
  have hu : (k:ℝ)/x ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hk')
  have hm := h x le_rfl (max ((k:ℝ)/x) (1-(k:ℝ)/x))
    (min (3*((k:ℝ)/x)) (2-(k:ℝ)/x)) (hl.le.trans (le_max_left _ _))
    (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith)))
    ((min_le_right _ _).trans (by linarith))
  rw [sum_const, nsmul_eq_mul] at hm
  refine (abs_sub_le _ ((ideal x k).card * (Real.log x / (x:ℝ))) _).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ Real.log x / (x:ℝ) from
    div_nonneg (Real.log_nonneg (by exact_mod_cast hx)) hp.le)]
  refine (add_le_add (mul_le_mul_of_nonneg_right (ideal_err x k hx)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hx)) hp.le)) hm).trans ?_
  linarith

theorem strip (ε : ℝ) (he : 0 < ε) : ∀ᶠ Y : ℝ in atTop,
    ∀ x : ℕ, Y ≤ x →
    |(∑ v ∈ (pool x).filter (fun (v : ℕ) => 1/4 < (v:ℝ)/Y ∧ (v:ℝ)/Y ≤ 1),
      Real.log Y / Y * tent ((v:ℝ)/Y)) - 3/8| ≤ ε := by
  obtain ⟨δ,hd,h⟩ := smooth (show (1:ℝ)/4 < 1 by norm_num) (le_refl (0:ℝ))
    (fun _ t => tent t) (by unfold tent; fun_prop) ε he
  filter_upwards [pnt δ hd, eventually_ge_atTop (1:ℝ)] with Y hp hy
  intro x hx
  have hsum := h (pool x) (fun v => (v:ℝ)/Y) (fun _ => Real.log Y / Y) (fun _ => 1)
    (fun _ _ => div_nonneg (Real.log_nonneg hy) (by linarith)) continuousOn_const
    (by intros; norm_num) (by
      intro a b ha hab hb
      simpa using hp x hx a b ha hab (by linarith))
    (1/4) 1 le_rfl (by norm_num) le_rfl 0 ⟨le_rfl, le_rfl⟩
  simpa only [one_mul, tentInt] using hsum

end AreaH
