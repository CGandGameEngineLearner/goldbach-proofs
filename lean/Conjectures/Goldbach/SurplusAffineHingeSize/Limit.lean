import Conjectures.Goldbach.SurplusAffineHingeSize.Marked

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

open scoped Topology
def rawGoal (N : ℕ) (a : Finset ℕ → ℝ) (e : Finset ℕ) :=
  2 * |∫ t in (0:ℝ)..(a e), cut (lx N) e t| +
    ∑ p ∈ e, lx N p * |cut (lx N) (e.erase p) (a e - lx N p)|

set_option maxHeartbeats 2500000 in
lemma cut_zero {N : ℕ} {e : Finset ℕ} (hx : ∀ p ∈ e, 0 ≤ lx N p)
    {b : ℝ} (hb : b ≤ 0) : cut (lx N) e b = 0 := by
  unfold cut
  refine sum_eq_zero fun s hs => ?_
  have h : 0 ≤ ∑ p ∈ s, lx N p := sum_nonneg fun p hp => hx p (mem_powerset.mp hs hp)
  rw [max_eq_left (sub_nonpos.mpr (hb.trans h)),mul_zero]

set_option maxHeartbeats 2500000 in
lemma clip_lim {N : ℕ} {e : Finset ℕ} (hx : ∀ p ∈ e, 0 ≤ lx N p)
    (he : ∑ p ∈ e, lx N p ≤ 1) {b : ℝ} (hb : b ≤ 1) :
    Tendsto (fun J : ℕ => clip N J e b) atTop (𝓝 |cut (lx N) e b|) := by
  by_cases h : b < 0
  · simp only [clip, if_pos h, cut_zero hx h.le, abs_zero]
    exact tendsto_const_nhds
  simp only [clip, if_neg h]
  exact (part_lim hx he (b := b) ⟨not_lt.mp h,hb⟩).abs

set_option maxHeartbeats 2500000 in
lemma raw_lim {N : ℕ} {e : Finset ℕ} (hx : ∀ p ∈ e, 0 ≤ lx N p)
    (he : ∑ p ∈ e, lx N p ≤ 1) (a : Finset ℕ → ℝ) (ha : a e ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun J : ℕ => raw N J a e) atTop (𝓝 (rawGoal N a e)) := by
  refine ((integral_lim hx he ha).abs.const_mul 2).add ?_
  unfold markedSum
  refine tendsto_finsetSum _ fun p hp => Tendsto.const_mul _ (clip_lim ?_ ?_ ?_)
  · exact fun q hq => hx q (mem_of_mem_erase hq)
  · exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun q hq _ => hx q hq)).trans he
  · linarith [ha.2,hx p hp]

set_option maxHeartbeats 2500000 in
lemma raw_ge {N : ℕ} {e : Finset ℕ} (hx : ∀ p ∈ e, 0 ≤ lx N p)
    (a : Finset ℕ → ℝ) (ha : 0 ≤ a e) :
    a e * |cut (lx N) e (a e)| ≤ rawGoal N a e := by
  conv_lhs => lhs; rw [← abs_of_nonneg ha]
  rw [← abs_mul,integrated hx ha]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun p hp => ?_))
    rw [abs_mul,abs_of_nonneg (hx p hp)]
end SASH
