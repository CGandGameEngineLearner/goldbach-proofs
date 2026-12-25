import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Filter Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyEnergyAsymptotics : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ p : Conjectures.Bsd.LowerWaveFV1.Packet, Filter.Tendsto (fun t : ℝ => S.energy p t / t) Filter.atTop (nhds 0) ∧ (∀ s t : ℝ, 0 < s → 0 < t → |S.energy p s - S.energy p t| ≤ S.C * p.δ ^ 2) ∧ (∀ t : ℝ, 0 < t → 0 ≤ S.energy p t ∧ S.energy p t ≤ (a : ℝ) * ‖p.q‖ ^ 2 + S.C * p.δ ^ 2)) := by
  intro G a S _ p
  have bd (t : ℝ) (h : 0 < t) : S.energy p t - a * ‖p.q‖ ^ 2 ∈ Set.Icc 0 (S.C * p.δ ^ 2) :=
    Sky.Basic.energy_est (S := S) p h
  have both (t : ℝ) (h : 0 < t) :
      0 ≤ S.energy p t ∧ S.energy p t ≤ a * ‖p.q‖ ^ 2 + S.C * p.δ ^ 2 := by
    have b := bd t h
    exact ⟨le_trans (by positivity) (sub_nonneg.mp b.1),by linarith only [b.2]⟩
  refine ⟨?_,?_,both⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun t : ℝ => (a * ‖p.q‖ ^ 2 + S.C * p.δ ^ 2) / t) atTop (nhds 0))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (both t ht).1 ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_le_div_of_nonneg_right (both t ht).2 ht.le
  · intro s t hs ht
    rw [abs_le]
    constructor <;> linarith only [(bd s hs).1,(bd s hs).2,(bd t ht).1,(bd t ht).2]
