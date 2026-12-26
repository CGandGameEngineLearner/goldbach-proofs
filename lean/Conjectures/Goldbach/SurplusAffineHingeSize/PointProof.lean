import Conjectures.Goldbach.SurplusAffineHingeSize.Maximum
import Conjectures.Goldbach.SurplusAffineHingeSize.Limit

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

open scoped Topology

set_option maxHeartbeats 2500000 in
theorem point_bound (hb : CosineBounds) : PointBound := by
  intro δ hd _
  obtain ⟨B,hB,h⟩ := raw_bound hb
  have hd' : 0 < δ/2 := by positivity
  refine ⟨B/(δ/2),by positivity,?_⟩
  filter_upwards [width_range] with N hn
  obtain ⟨hn,hw,hu⟩ := hn
  intro z hz hz'
  obtain ⟨a,ha⟩ := choose_max (le_trans (div_nonneg zero_le_one
    (Real.log_natCast_nonneg _)) hw) hz hz'
  have ha' (e : Finset ℕ) : a e ∈ Set.Icc (0:ℝ) 1 := ⟨hd'.le.trans (ha e).1,(ha e).2.1⟩
  have hx {e : Finset ℕ} (he : e ∈ valid N) (p : ℕ) (hp : p ∈ e) : 0 ≤ lx N p :=
    lx_nonneg hn (mem_powerset.mp (mem_filter.mp he).1 hp)
  have hv {e : Finset ℕ} (he : e ∈ valid N) : 0 ≤ wt e :=
    wt_nonneg (mem_powerset.mp (mem_filter.mp he).1)
  refine ⟨fun e => if e ∈ valid N then |cut (lx N) e (a e)| else 0,?_,?_,?_⟩
  · intro e; dsimp only; split <;> simp
  · have hl : Tendsto (fun J => ∑ e ∈ valid N, wt e * raw N J a e) atTop
        (𝓝 (∑ e ∈ valid N, wt e * rawGoal N a e)) :=
      tendsto_finsetSum _ fun e he => (raw_lim (hx he) (mem_filter.mp he).2 a (ha' e)).const_mul _
    have hu' : (∑ e ∈ valid N, wt e * rawGoal N a e) ≤ B := by
      refine le_of_tendsto hl (Eventually.of_forall fun J => ?_)
      refine le_trans ?_ (h N J hn hw hu z a ha' (fun e => (ha e).2.2.1))
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e he _ => ?_
      exact mul_nonneg (wt_nonneg (mem_powerset.mp he)) (raw_nn hn J a (mem_powerset.mp he))
    rw [le_div_iff₀' hd']
    simp only [mul_ite,mul_zero,← sum_filter]
    have hh : (Nat.primesLE N).powerset.filter (fun e => e ∈ valid N) = valid N :=
      by rw [filter_mem_eq_inter,inter_eq_right.mpr (show valid N ⊆ _ from filter_subset _ _)]
    rw [hh,mul_sum]
    refine le_trans (sum_le_sum fun e he => ?_) hu'
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (ha e).1 (abs_nonneg _)).trans (raw_ge (hx he) a (ha' e).1)) (hv he)
  · intro m hm b hlo hhi hwidth
    simp only [mem_valid hn hm, ↓reduceIte]
    exact (ha _).2.2.2 b hlo hhi hwidth
end SASH
