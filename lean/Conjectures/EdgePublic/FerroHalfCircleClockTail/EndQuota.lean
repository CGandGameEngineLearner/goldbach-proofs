import Conjectures.EdgePublic.FerroHalfCircleClockTail.Claim

noncomputable section
namespace FTOD.HC.Final
open Finset Filter Equiv Press
open scoped Classical Topology

variable {l : ℕ} {β b h t d δ ε m : ℝ}


def decay (r : ℝ) (l : ℕ) := Real.exp (-r * (V l : ℝ))

lemma decay_pos (r : ℝ) (l : ℕ) : 0 < decay r l := Real.exp_pos _

lemma decay_le {r s : ℝ} (h : s ≤ r) (l : ℕ) : decay r l ≤ decay s l :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (volume_pos l).le)

lemma decay_add (r s : ℝ) (l : ℕ) :
    decay (r+s) l = decay r l * decay s l := by
  simp only [decay,neg_add,add_mul,Real.exp_add]

lemma decay_lim (hd : 0 < d) : Tendsto (decay d) atTop (𝓝 0) := by
  have ht : Tendsto (fun l => (V l:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (f:=id) (fun n => (Nat.le_add_right n 3).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)) tendsto_id
  unfold decay
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop hd)

lemma small_tilt (hb : 0 < β) (hd : 0 < d) :
    ∃ (t r : ℝ) (k : ℕ), 0 < t ∧ t ≤ 1 ∧ 0 ≤ quota t k ∧
      r < 2 * moment β ∧
      ∀ᶠ l in atTop, press β t l - press β 0 l ≤ quota t k * r + d*t := by
  obtain ⟨P,hP,hs⟩ := has_mag hb
  obtain ⟨t,ht,ht',hval⟩ := Slope.small hs (show 0 < d/4 by positivity)
  have hop : P t - P 0 < t / 2 * (2 * moment β - d) + d*t := by
    have hh := (div_lt_iff₀ ht).mp (show (P t - P 0)/t < moment β + d/4 by
      linarith only [(abs_lt.mp hval).2])
    linarith only [hh,mul_pos hd ht]
  have hq := ((quota_lim t).mul_const (2 * moment β - d)).add_const (d*t)
  obtain ⟨k,h1,h2⟩ := ((hq.eventually (lt_mem_nhds hop)).and
    ((quota_lim t).eventually (lt_mem_nhds (half_pos ht)))).exists
  refine ⟨t,2 * moment β - d,k,ht,ht'.le,h2.le,by linarith,?_⟩
  exact (((hP t).sub (hP 0)).eventually (gt_mem_nhds h1)).mono fun _ h => le_of_lt h

open EndWindow

lemma quota_weight (h : ℝ) (k : ℕ) (σ : Perm (X l)) :
    weight 0 σ * Real.exp (quota h k * cnt univ k σ) ≤ weight h σ := by
  refine (Real.log_le_log_iff (mul_pos (weight_pos _ _) (Real.exp_pos _))
    (weight_pos _ _)).mp ?_
  rw [Real.log_mul (weight_pos _ _).ne' (Real.exp_pos _).ne',Real.log_exp, add_comm,← le_sub_iff_add_le,log_weight_eq,cnt,Finset.mul_sum]
  exact sum_le_sum fun x _ => bonus_point h k σ x

lemma quota_cut (hb : 0 < β) {r : ℝ} (k : ℕ) (hr : r < 2 * moment β) :
    ∃ (a b : ℝ), 0 < b ∧ 0 < a ∧
    ∀ᶠ l in atTop, Real.exp (b*r*V l) * total l β (fun σ => weight 0 σ * bias b k σ) ≤
      part l β 0 * decay a l := by
  obtain ⟨u,hu,hu'⟩ := exists_between (hr.trans_le (magnet_floor hb (has_mag hb) k))
  obtain ⟨b,hb',h⟩ := above_lap hb hu'
  refine ⟨b * (u-r),b,hb',mul_pos hb' (sub_pos.mpr hu),?_⟩
  filter_upwards [h] with l hl
  rw [lap_av,av] at hl
  have hz := (div_le_iff₀ (part_zero l hb)).mp hl
  refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add,mul_comm,decay]
  congr 2
  ring

end FTOD.HC.Final
