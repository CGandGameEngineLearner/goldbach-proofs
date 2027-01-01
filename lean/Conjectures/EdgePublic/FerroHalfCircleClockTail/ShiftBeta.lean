import Conjectures.EdgePublic.FerroHalfCircleClockTail.Base

noncomputable section
namespace FTOD.HC
open Finset Filter Equiv Clock
open scoped Classical Topology

variable {l : ℕ}

private theorem upper_word (v : G l) (n : ℕ) :
    ∑ e : Fin n → E l, weight 0 (FSM.net (tau l) e * v) ≤
      (2*(Fintype.card (E l):ℝ))^n * weight 0 v := by
  induction n with
  | zero => simp [FSM.net]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => E l)).sum_comp,Fintype.sum_prod_type]
    refine (sum_le_sum (g:=fun _ => 2*((2*(Fintype.card (E l):ℝ))^n * weight 0 v))
      fun a _ => ?_).trans_eq ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num))
      rw [Finset.mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [FSM.snoc,mul_assoc]
      have he := swap_right_push 1 (FSM.net (tau l) e * v) a.1 (FSM.tip a)
      rw [one_mul,one_mul] at he
      rw [show tau l a * (FSM.net (tau l) e * v) = _ from he]
      exact weight_swap_le 0 _ _ _
    · rw [sum_const,card_univ,nsmul_eq_mul,pow_succ]
      ring

private theorem upper_add {t : ℝ} (ht : 0 ≤ t) (v : G l) :
    ∑ u, FSM.ww (tau l) t u * weight 0 (u*v) ≤
      Real.exp (t*(2*(Fintype.card (E l):ℝ))) * weight 0 v := by
  let f := fun u => weight 0 (u*v)
  have h : (∑ u, FSM.ww (tau l) t u * weight 0 (u*v)) = FSM.totf (tau l) t f := by
    rw [FSM.tot_eq]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h,FSM.totf,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,← tsum_mul_right]
  refine Summable.tsum_le_tsum ?_ (FSM.tot_summable _ _ _)
    ((Real.summable_pow_div_factorial _).mul_right _)
  intro n
  refine (mul_le_mul_of_nonneg_left (upper_word v n) (by positivity :
    0 ≤ t^n/(n.factorial:ℝ))).trans_eq ?_
  rw [mul_pow]
  ring

private theorem part_mono (l : ℕ) {β b : ℝ} (h : 0 < b) (hle : b ≤ β) :
    part l b 0 ≤ part l β 0 := by
  unfold part total FSM.totf
  refine Summable.tsum_le_tsum ?_ (FSM.tot_summable _ _ _) (FSM.tot_summable _ _ _)
  intro n
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => (weight_pos _ _).le)
  gcongr

theorem beta_le (l : ℕ) {β b : ℝ} (hb : 0 < β) (h : 0 < b) :
    part l b 0 ≤ Real.exp ((3*|b-β|)*V l) * part l β 0 := by
  rcases le_total b β with hle | hle
  · exact (part_mono l h hle).trans (le_mul_of_one_le_left (part_zero _ hb).le
      (Real.one_le_exp (by positivity)))
  have hs : (3*|b-β|)*V l = (b/2-β/2)*(2*(Fintype.card (E l):ℝ)) := by
    have hk : Fintype.card (E l) = V l * 3 := by simp [E]
    rw [abs_of_nonneg (sub_nonneg.mpr hle),hk]
    push_cast
    ring
  have he (a : ℝ) : part l a 0 = ∑ u, FSM.ww (tau l) (a/2) u * weight 0 u := by
    rw [part,total,FSM.tot_eq]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have ha := Clock.sum_add (tau l) (b/2-β/2) (β/2) (weight 0)
  rw [sub_add_cancel] at ha
  rw [hs,he,ha,he,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (upper_add (by linarith only [hle]) v)
    (FSM.ww_nonneg _ (by positivity) _)

theorem beta_approx {β : ℝ} (hb : 0 < β) {b a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 β)) (hb' : Tendsto b atTop (𝓝 β))
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ l in atTop, part l (a l) 0 ≤ Real.exp (d*V l) * part l (b l) 0 := by
  have hlim := (ha.sub hb').abs.const_mul 3
  rw [sub_self,abs_zero,mul_zero] at hlim
  filter_upwards [ha.eventually (lt_mem_nhds hb),hb'.eventually (lt_mem_nhds hb),
    hlim.eventually_lt_const hd] with l h1 h2 h3
  exact (beta_le _ h2 h1).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3.le (volume_pos _).le))
    (part_zero _ h2).le)

end FTOD.HC
