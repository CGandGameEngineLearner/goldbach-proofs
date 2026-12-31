import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Params

namespace GPath
open Filter Topology

private lemma cut_range {d : ℕ} (hd : 3 ≤ d) (m : ℕ) : 0 < cut d m ∧ cut d m < 1 := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < (d:ℝ)/2-1 := by linarith
  have hp : 0 < 4*((d:ℝ)/2)*((m:ℝ)+3) := by positivity
  unfold cut
  refine ⟨div_pos hs hp,(div_lt_one hp).mpr ?_⟩
  nlinarith [show 0 ≤ (d:ℝ)*m by positivity]

lemma saving_pos {d : ℕ} (hd : 3 ≤ d) (m : ℕ) : 0 < saving d m := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (mul_pos (cut_range hd m).1 (lt_min zero_lt_one (by linarith))) (by norm_num)

lemma delay_ratio {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    Tendsto (fun β : ℝ => delay d m β / β) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (cut_range hd m).1).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  rw [delay, ← Real.rpow_sub_one hβ.ne', sub_right_comm, sub_self, zero_sub]

lemma delay_valid {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    ∀ᶠ β : ℝ in atTop, 1 ≤ β ∧ 1 ≤ delay d m β ∧ 2 * delay d m β < β := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (delay_ratio hd m).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with β hβ h
  refine ⟨hβ, Real.one_le_rpow hβ (sub_nonneg.mpr (cut_range hd m).2.le), ?_⟩
  have hh := (div_lt_iff₀ (zero_lt_one.trans_le hβ)).mp h
  linarith

end GPath
