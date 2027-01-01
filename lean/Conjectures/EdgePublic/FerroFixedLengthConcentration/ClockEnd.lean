import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockBase

noncomputable section
namespace FTOD.FixedClock.Final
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


def flag (r z : ℝ) : ℝ := if r < z then 1 else 0

lemma flag_nn (r z : ℝ) : 0 ≤ flag r z := by unfold flag; split <;> norm_num

lemma flag_le (r z : ℝ) : flag r z ≤ 1 := by unfold flag; split <;> norm_num

open EndWindow in
lemma compare_point {r : ℝ} (hb : 0 < b) {k : ℕ} (hq : 0 ≤ quota t k)
    (hd : 0 < d) (ε z : ℝ) (σ : Perm (X l)) :
    weight 0 σ * flag (ε*V l) z ≤
    Real.exp ((-quota t k * r - d*ε)*V l) * (weight t σ * Real.exp (d*z)) +
      Real.exp (b*r*V l) * (weight 0 σ * bias b k σ) := by
  have h0 := weight_pos 0 σ
  have ht := weight_pos t σ
  have hp : 0 < bias b k σ := Real.exp_pos _
  by_cases hm : cnt univ k σ < r*V l
  · refine (mul_le_of_le_one_right h0.le (flag_le _ _)).trans ?_
    refine (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [bias,mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right h0.le (Real.one_le_exp (by
      linarith only [mul_lt_mul_of_pos_left hm hb]))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  unfold flag
  split
  · rename_i hz
    rw [mul_one,mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (quota_weight t k σ)
      (show 0 ≤ Real.exp ((-quota t k*r - d*ε)*V l) * Real.exp (d*z) by positivity))
    rw [mul_assoc,← Real.exp_add,← Real.exp_add]
    exact le_mul_of_one_le_right h0.le (Real.one_le_exp (by
      linarith only [mul_lt_mul_of_pos_left hz hd,
        mul_le_mul_of_nonneg_left (not_lt.mp hm) hq]))
  rw [mul_zero]
  positivity

lemma cost_part (hb : 0 < β) {r q : ℝ}
    (hpress : press β t l - press β 0 l ≤ q*r+d*ε) :
    Real.exp ((-q*r - d*(3*ε))*V l) * (part l β t * Real.exp (ε*d*V l)) ≤
    part l β 0 * decay (d*ε) l := by
  have hZ : part l β t = part l β 0 *
      Real.exp ((press β t l - press β 0 l)*V l) := by
    rw [← log_ratio _ hb,Real.exp_log (div_pos (part_pos l hb _) (part_zero _ hb))]
    field_simp [(part_zero l hb).ne']
  rw [hZ,mul_assoc,mul_left_comm,← Real.exp_add,← Real.exp_add,decay]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hpress (volume_pos l).le])) (part_zero _ hb).le

lemma abs_flag (r z : ℝ) :
    flag r |z| ≤ 1 * flag r z + 1 * flag r (-z) := by
  rw [abs_eq_max_neg]
  unfold flag
  simp only [lt_max_iff,one_mul]
  split_ifs <;> first | (exfalso; tauto) | norm_num

def cent (a c : X l → ℝ) := ∑ x, a x * c x
def clip (v c : ℝ) := max (-v) (min v c)

lemma clip_abs {v x : ℝ} (c : ℝ) (hx : |x| ≤ v) :
    |x - clip v c| ≤ |x-c| ∧ |x - clip v c| ≤ 2*v := by
  rw [abs_le] at hx
  unfold clip
  constructor
  · rw [abs_le]
    rcases le_total v c with h|h
    · rw [min_eq_left h,max_eq_right (by linarith : -v ≤ v)]
      constructor <;> linarith only [hx,h,le_abs_self (x-c),neg_le_abs (x-c)]
    rw [min_eq_right h]
    rcases le_total (-v) c with h'|h'
    · rw [max_eq_right h']
      exact ⟨neg_le.mp (neg_le_abs (x-c)),le_abs_self _⟩
    rw [max_eq_left h']
    constructor <;> linarith only [hx,h,h',le_abs_self (x-c),neg_le_abs (x-c)]
  rw [abs_le]
  have l : -v ≤ max (-v) (min v c) := le_max_left _ _
  have u : max (-v) (min v c) ≤ v := max_le (by linarith) (min_le_left _ _)
  constructor <;> linarith only [l,u,hx]

end FTOD.FixedClock.Final
