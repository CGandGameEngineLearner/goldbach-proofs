import Mathlib
/- A fixed triangular test window on the logarithmic axis. -/
noncomputable section
namespace Quarter
open MeasureTheory Complex Set
open scoped Classical

def tent (u : ℝ) : ℝ := max 0 (1/4 - |u-1/4|)
def normal := (Real.exp (1/4) - 1)^2
def win (u : ℝ) := tent u / normal
def transform (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, f u * Complex.exp (z * (u:ℂ))
def W (z : ℂ) : ℂ := transform (fun u => (win u : ℂ)) z

lemma normal_lb : 1/16 ≤ normal := by
  unfold normal
  nlinarith [Real.add_one_le_exp ((1:ℝ)/4)]

lemma normal_pos : 0 < normal := by linarith [normal_lb]

lemma win_bound (u : ℝ) : 0 ≤ win u ∧ win u ≤ 4 := by
  have hu := abs_nonneg (u-1/4)
  unfold win tent
  exact ⟨div_nonneg (le_max_left ..) normal_pos.le,
    (div_le_iff₀ normal_pos).mpr (max_le (by linarith [normal_lb]) (by linarith [normal_lb]))⟩

lemma win_cont : Continuous win := by unfold win tent; fun_prop

lemma win_out {u : ℝ} (hu : u ≤ 0 ∨ 1/2 ≤ u) : win u = 0 := by
  have h : 1/4 ≤ |u-1/4| := by
    rcases hu with h|h
    · linarith [neg_le_abs (u-1/4)]
    · linarith [le_abs_self (u-1/4)]
  rw [win,tent,max_eq_left (by linarith : 1/4-|u-1/4| ≤ 0),zero_div]

lemma win_in {u : ℝ} (hu : win u ≠ 0) : 0 < u ∧ u < 1/2 := by
  constructor
  · exact lt_of_not_ge fun h => hu (win_out (.inl h))
  · exact lt_of_not_ge fun h => hu (win_out (.inr h))

lemma W_interval (z : ℂ) :
    W z = ∫ u in (0:ℝ)..(1/2:ℝ), (win u : ℂ) * Complex.exp (z * (u:ℂ)) := by
  rw [W,transform,intervalIntegral.integral_of_le (by norm_num)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u h
  have h0 : win u = 0 := by
    by_contra hu
    exact h ⟨(win_in hu).1,(win_in hu).2.le⟩
  simp [h0]

lemma win_int (z : ℂ) :
    IntervalIntegrable (fun u : ℝ => (win u : ℂ) * Complex.exp (z * (u:ℂ))) volume 0 (1/4) ∧
    IntervalIntegrable (fun u : ℝ => (win u : ℂ) * Complex.exp (z * (u:ℂ))) volume (1/4) (1/2) := by
  have hc : Continuous (fun u : ℝ => (win u : ℂ) * Complex.exp (z * (u:ℂ))) :=
    (continuous_ofReal.comp win_cont).mul (by fun_prop)
  exact ⟨hc.intervalIntegrable ..,hc.intervalIntegrable ..⟩

lemma W_formula {z : ℂ} (hz : z ≠ 0) :
    W z = (Complex.exp (z / 4) - 1)^2 / (z^2 * (normal : ℂ)) := by
  let a := fun u : ℝ => (((u:ℂ)*z-1) * Complex.exp (z*(u:ℂ))) / (z^2*(normal:ℂ))
  let b := fun u : ℝ => (((1/2-(u:ℂ))*z+1) * Complex.exp (z*(u:ℂ))) / (z^2*(normal:ℂ))
  have hn : (normal:ℂ) ≠ 0 := ofReal_ne_zero.mpr normal_pos.ne'
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ => Complex.exp (z*(v:ℂ))) (Complex.exp (z*u)*z) u := by
    simpa using (ofRealCLM.hasDerivAt (x:=u)).const_mul z |>.cexp
  have h1 : ∀ u ∈ uIcc (0:ℝ) (1/4), HasDerivAt a ((win u:ℂ)*Complex.exp (z*u)) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have he : win u = u / normal := by
      unfold win tent
      rw [abs_of_nonpos (by linarith [hu.2]),show 1/(4:ℝ) - -(u-1/4)=u by ring,max_eq_right hu.1]
    rw [he]
    have h0 : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 u := ofRealCLM.hasDerivAt
    refine (((((h0.mul_const z).sub_const 1).mul (hd u)).div_const (z^2*(normal:ℂ)))).congr_deriv ?_
    push_cast; field_simp; ring
  have h2 : ∀ u ∈ uIcc (1/4:ℝ) (1/2), HasDerivAt b ((win u:ℂ)*Complex.exp (z*u)) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have he : win u = (1/2-u) / normal := by
      unfold win tent
      rw [abs_of_nonneg (by linarith [hu.1]),show 1/(4:ℝ) - (u-1/4)=1/2-u by ring,
        max_eq_right (by linarith [hu.2])]
    rw [he]
    have h0 : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 u := ofRealCLM.hasDerivAt
    refine (((((h0.const_sub (1/2:ℂ)).mul_const z).add_const 1).mul
      (hd u)).div_const (z^2*(normal:ℂ))).congr_deriv ?_
    push_cast; field_simp; ring
  obtain ⟨i,j⟩ := win_int z
  rw [W_interval,←intervalIntegral.integral_add_adjacent_intervals i j,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h1 i,intervalIntegral.integral_eq_sub_of_hasDerivAt h2 j]
  unfold a b
  push_cast
  rw [mul_zero,Complex.exp_zero,show z * (1/4) = z/4 by ring,
    show z * (1/2) = z/4+z/4 by ring,Complex.exp_add]
  ring

lemma W_one : W 1 = 1 := by
  rw [W_formula one_ne_zero,one_pow,one_mul,normal]
  push_cast
  have hn : (↑normal:ℂ) ≠ 0 := ofReal_ne_zero.mpr normal_pos.ne'
  unfold normal at hn
  push_cast at hn
  exact div_self hn

lemma W_bound {z : ℂ} (hz : z.re ≤ 2) : ‖W z‖ ≤ 1200 / (1 + ‖z‖)^2 := by
  have hz0 : 0 < 1 + ‖z‖ := by positivity
  by_cases h : ‖z‖ ≤ 1
  · have hnorm : ‖W z‖ ≤ 12 * |(1/2:ℝ) - 0| := by
      rw [W_interval]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [uIoc_of_le (by norm_num)] at hu
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (win_bound _).1,Complex.norm_exp,
        mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact (mul_le_mul (win_bound _).2 ((Real.exp_le_exp.mpr
        (show z.re*u ≤ 1 by nlinarith [hu.1,hu.2])).trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3))
        (by positivity) (by norm_num)).trans_eq (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    calc ‖W z‖ * (1 + ‖z‖)^2 ≤ (6:ℝ) * 2^2 := by
             norm_num at hnorm
             gcongr <;> linarith
      _ ≤ 1200 := by norm_num
  have hz' : z ≠ 0 := by rintro rfl; simp at h
  rw [W_formula hz',norm_div,norm_pow,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos normal_pos]
  have hex : ‖Complex.exp (z/4)-1‖ ≤ 4 := by
    apply (norm_sub_le ..).trans
    rw [norm_one,Complex.norm_exp,div_ofNat_re]
    linarith [Real.exp_le_exp.mpr (show z.re/4 ≤ 1 by linarith),Real.exp_one_lt_d9]
  rw [div_le_div_iff₀ (by have := normal_pos; positivity) (by positivity)]
  calc _ ≤ (4:ℝ)^2 * (2*‖z‖)^2 := by gcongr; linarith
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left normal_lb (sq_nonneg ‖z‖),sq_nonneg ‖z‖]
end Quarter
