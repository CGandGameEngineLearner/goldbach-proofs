import Conjectures.CenterManuscripts.TreeDiameterRatio.Size

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset Filter Topology

namespace TreeRatio
noncomputable section

variable {ρ : ℝ}

structure Thin (u : SeqR) : Prop where
  nn : ∀ i, 0 ≤ u i
  sm : Summable u
  decay : Tendsto (fun i : ℕ => ((i:ℝ)+1)*u i) atTop (𝓝 0)

theorem thin_S (h : Critical ρ) : Thin (S ρ) := by
  refine ⟨s_nonneg h,s_summable h,?_⟩
  have hs := (s_summable h).hasSum.tendsto_sum_nat
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨k,hk⟩ := (hs.eventually (lt_mem_nhds
    (show (∑' i, S ρ i) - e/2 < ∑' i, S ρ i by linarith))).exists
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  have hu : (∑ _i ∈ range (n+1) \ range k, S ρ n) ≤
      ∑ i ∈ range (n+1) \ range k, S ρ i :=
    sum_le_sum fun i hi => (s_dec h).antitone (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hi).1))
  have sub : range k ⊆ range (n+1) := range_mono (by omega)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,card_range,card_range] at hu
  have hs' := (s_summable h).sum_le_tsum (range (n+1)) (fun i _ => s_nonneg h i)
  rw [← sum_sdiff sub (f := S ρ)] at hs'
  have he' : (n:ℝ)+1 ≤ 2*(↑(n+1-k) : ℝ) := by exact_mod_cast (show n+1 ≤ 2*(n+1-k) by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (s_nonneg h n))]
  linarith only [mul_le_mul_of_nonneg_right he' (s_nonneg h n),hu,hs',hk]

theorem thin_bonus (h : Critical ρ) : Thin (bonus ρ) := by
  have hp := h.pos
  have hs : Summable (bonus ρ) := by simpa using bonus_summable h 0
  refine ⟨fun _ => by unfold bonus; positivity,hs,?_⟩
  simpa only [add_mul,one_mul,pow_one,add_zero] using
    ((bonus_summable h 1).tendsto_atTop_zero.add hs.tendsto_atTop_zero)

theorem kernel_bound {u : SeqR} (h : Critical ρ) (hu : Thin u) (e : ℝ) (he : 0 < e) :
    ∀ᶠ K in atTop, ∀ n : ℕ, (∑ i ∈ range (n+1) \ range K, u i * Q ρ (n-i)) ≤ e * Q ρ n := by
  have hc := control_pos h
  let d := e/(4*control ρ)
  have hd : 0 < d := by unfold d; positivity
  have heq : 4*control ρ*d = e := mul_div_cancel₀ _ (by positivity)
  have hs := hu.sm.hasSum.tendsto_sum_nat
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hu.decay.eventually (gt_mem_nhds hd))
  filter_upwards [hs.eventually (lt_mem_nhds (show (∑' i, u i)-d < ∑' i, u i by linarith)),
    eventually_ge_atTop L] with K hk hK
  intro n
  have hp := q_pos h n
  by_cases hl : n+1 ≤ K
  · rw [sdiff_eq_empty_iff_subset.mpr (range_mono hl),sum_empty]
    positivity
  let T := range (n+1) \ range K
  have sub : range K ⊆ range (n+1) := range_mono (by omega)
  have hsum : (∑ i ∈ T, u i) ≤ d := by
    have h1 := hu.sm.sum_le_tsum (range (n+1)) (fun i _ => hu.nn i)
    rw [← sum_sdiff sub (f := u)] at h1
    unfold T
    linarith
  have hqsum : (∑ i ∈ T, Q ρ (n-i)) ≤ control ρ * ((n:ℝ)+1)*Q ρ n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (show T ⊆ range (n+1) from sdiff_subset)
      (fun i _ _ => (q_pos h (n-i)).le)) ?_
    have hr : (∑ i ∈ range (n+1), Q ρ (n-i)) = ∑ i ∈ range (n+1), Q ρ i := by
      simpa only [cv,ones,one_mul,mul_one] using congrFun (cv_comm ones (Q ρ)) n
    rw [hr]
    exact q_average h n
  have term (i : ℕ) (hi : i ∈ T) : ((n:ℝ)+1)*(u i*Q ρ (n-i)) ≤
      u i * (((n:ℝ)+1)*(2*control ρ*Q ρ n)) + 2*d*Q ρ (n-i) := by
    have hq := q_pos h (n-i)
    have hn := hu.nn i
    by_cases hb : 2*i ≤ n
    · have hz := mul_le_mul_of_nonneg_left (q_near h hb) (show 0 ≤ ((n:ℝ)+1)*u i by positivity)
      linarith only [hz,show 0 ≤ 2*d*Q ρ (n-i) by positivity]
    · have hh : ((i:ℝ)+1)*u i < d := hL i (hK.trans
        (le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h))))
      have hlo : (n:ℝ)+1 ≤ 2*((i:ℝ)+1) := by exact_mod_cast (show n+1 ≤ 2*(i+1) by omega)
      have hu' : ((n:ℝ)+1)*u i ≤ 2*d := by linarith [mul_le_mul_of_nonneg_right hlo hn]
      apply le_add_of_nonneg_of_le (by positivity)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hu' hq.le
  have hterm := sum_le_sum term
  rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum] at hterm
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  refine hterm.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hsum (by positivity))
    (mul_le_mul_of_nonneg_left hqsum (by positivity))).trans ?_
  rw [← heq]
  exact le_of_eq (by ring)

end
end TreeRatio
