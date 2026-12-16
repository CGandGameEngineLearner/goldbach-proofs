module

public import EHP.CenteredBetaMoments
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

theorem real_log_one_sub_remainder (s:ℝ) (hs:0≤s) (hs1:s<1) :
    -Real.log (1-s)-s≤s^2/(2*(1-s)) := by
  have hn : ‖(s:ℂ)‖=s := by simp [Real.norm_eq_abs,abs_of_nonneg hs]
  have hh := Complex.norm_log_one_sub_inv_sub_self_le (z := (s:ℂ)) (by rwa [hn])
  have hp : 0<1-s := by linarith
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,
    ← Complex.ofReal_log (inv_nonneg.mpr hp.le),← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Real.log_inv,hn] at hh
  have he : s^2*(1-s)⁻¹/2=s^2/(2*(1-s)) := by field_simp
  rw [he] at hh
  exact (le_abs_self _).trans hh

theorem beta_log_generating_bound (N p s:ℝ) (hN:0≤N) (hp:0≤p) (hp1:p≤1)
    (hs:0≤s) (hs1:s<1) :
    N*Real.log (1-p*s)-N*p*Real.log (1-s)≤N*p*s^2/(2*(1-s)) := by
  have hps : p*s<1 := (mul_le_mul_of_nonneg_right hp1 hs).trans_lt (by simpa using hs1)
  have hlog := Real.log_le_sub_one_of_pos (show 0<1-p*s by linarith)
  have hrem := real_log_one_sub_remainder s hs hs1
  have h1 := mul_le_mul_of_nonneg_left hlog hN
  have h2 := mul_le_mul_of_nonneg_left hrem (mul_nonneg hN hp)
  calc
    _≤N*(1-p*s-1)-N*p*Real.log (1-s) := sub_le_sub_right h1 _
    _=N*p*(-Real.log (1-s)-s) := by ring
    _≤N*p*(s^2/(2*(1-s))) := h2
    _=_ := by ring

theorem inverse_beta_scalar_bound (m q:ℕ) (hm:223≤m) (hq:223*(q+1)≤33*m) :
    let s:ℝ := (46/5)/(m:ℝ)
    let p:ℝ := ((q:ℝ)+1)/((m:ℝ)+q+1)
    (1-p*s)^(m+q+1)/(1-s)^(q+1)-1<(1/25:ℝ) := by
  let s:ℝ := (46/5)/(m:ℝ)
  let p:ℝ := ((q:ℝ)+1)/((m:ℝ)+q+1)
  have hmR : (223:ℝ)≤m := by exact_mod_cast hm
  have hmpos : (0:ℝ)<m := by linarith
  have hqR : (223:ℝ)*((q:ℝ)+1)≤33*(m:ℝ) := by exact_mod_cast hq
  have hNp : ((m:ℝ)+q+1)*p=(q:ℝ)+1 := by dsimp only [p]; field_simp
  have hp : 0≤p := by dsimp only [p]; positivity
  have hp1 : p≤1 := by dsimp only [p]; apply (div_le_one (by positivity)).mpr; linarith
  have hs : 0≤s := by dsimp only [s]; positivity
  have hs1 : s<1 := by dsimp only [s]; apply (div_lt_one hmpos).mpr; linarith
  have hps : p*s<1 := (mul_le_mul_of_nonneg_right hp1 hs).trans_lt (by simpa using hs1)
  have hbase : 0<1-p*s := by linarith
  have hbase' : 0<1-s := by linarith
  have hbound := beta_log_generating_bound ((m:ℝ)+q+1) p s (by positivity) hp hp1 hs hs1
  rw [hNp] at hbound
  have he : ((q:ℝ)+1)*s^2/(2*(1-s))=
      ((q:ℝ)+1)*(46/5:ℝ)^2/(2*(m:ℝ)*((m:ℝ)-46/5)) := by
    dsimp only [s]
    field_simp
  rw [he] at hbound
  have hden : 0<2*(m:ℝ)*((m:ℝ)-46/5) := mul_pos (by positivity) (by linarith)
  have hsmall : ((q:ℝ)+1)*(46/5:ℝ)^2/(2*(m:ℝ)*((m:ℝ)-46/5))<(1/32:ℝ) := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [mul_nonneg (show 0≤(m:ℝ)-223 by linarith) hmpos.le]
  let B:ℝ := (1-p*s)^(m+q+1)/(1-s)^(q+1)
  have hB : 0<B := div_pos (pow_pos hbase _) (pow_pos hbase' _)
  have hlog : Real.log B<(1/32:ℝ) := by
    dsimp only [B]
    rw [Real.log_div (pow_ne_zero _ hbase.ne') (pow_ne_zero _ hbase'.ne'),Real.log_pow,Real.log_pow]
    push_cast
    exact hbound.trans_lt hsmall
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hB] at hexp
  have herr := Real.exp_bound_div_one_sub_of_interval' (x := (1/32:ℝ)) (by norm_num) (by norm_num)
  change B-1<(1/25:ℝ)
  norm_num at herr
  linarith

end EHP
