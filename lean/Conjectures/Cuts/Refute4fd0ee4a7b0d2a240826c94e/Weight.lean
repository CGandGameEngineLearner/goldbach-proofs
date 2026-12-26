import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Tent
import Conjectures.TriangleLogSaving.Pv06.ExplicitKernel

noncomputable section
namespace Quarter
open MeasureTheory Complex Set ComplexConjugate
open scoped Classical FourierTransform
open Conjectures.TriangleLogSaving.Pv06.ExplicitKernel

def wave (X : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  (win (u - Real.log X) : ℂ) * Complex.exp ((1/2-s)*(u:ℂ))
def pulse (X : ℝ) (s : ℂ) (u : ℝ) : ℝ := (wave X s u).re
def quadr (X : ℝ) (s : ℂ) (u : ℝ) : ℝ := (wave X s u).im

def V (X : ℝ) (s z : ℂ) : ℂ :=
  Complex.exp ((z-s)*(Real.log X:ℂ)) * W (z-s)

lemma V_norm {X : ℝ} (hX : 0 < X) (s z : ℂ) :
    ‖V X s z‖ = X^(z.re-s.re) * ‖W (z-s)‖ := by
  rw [V,norm_mul,Complex.norm_exp,mul_re,sub_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    Real.rpow_def_of_pos hX,mul_comm (Real.log X)]

lemma wave_cont (X : ℝ) (s : ℂ) : Continuous (wave X s) :=
  (continuous_ofReal.comp (win_cont.comp (continuous_id.sub continuous_const))).mul
    (by fun_prop)

lemma wave_compact (X : ℝ) (s : ℂ) : HasCompactSupport (wave X s) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (Real.log X) (Real.log X+1)) isCompact_Icc
  intro u hu
  have hw : win (u - Real.log X) ≠ 0 := fun h => hu (by simp [wave,h])
  have hi := win_in hw
  exact ⟨by linarith [hi.1],by linarith [hi.2]⟩

lemma wave_early {X : ℝ} (hX : 1 ≤ X) (s : ℂ) {u : ℝ} (hu : u ≤ 0) :
    wave X s u = 0 := by
  have he := win_out (u:=u-Real.log X) (Or.inl (by linarith [Real.log_nonneg hX]))
  simp [wave,he]

lemma wave_int (X : ℝ) (s z : ℂ) :
    Integrable (fun u : ℝ => wave X s u * Complex.exp (z*(u:ℂ))) :=
  ((wave_cont X s).mul (by fun_prop)).integrable_of_hasCompactSupport (wave_compact X s).mul_right

lemma wave_transform (X : ℝ) (s z : ℂ) :
    transform (wave X s) z = V X s (z+1/2) := by
  unfold transform V W
  rw [←integral_add_right_eq_self (fun u : ℝ => _ * Complex.exp (z*(u:ℂ))) (Real.log X)]
  unfold transform
  rw [←integral_const_mul]
  apply integral_congr_ae; filter_upwards [] with u
  unfold wave
  rw [add_sub_cancel_right,ofReal_add,mul_assoc,mul_left_comm (Complex.exp _) (win u:ℂ),
     ←Complex.exp_add,←Complex.exp_add]
  congr 2
  ring

lemma wave_conj (X : ℝ) (s : ℂ) (u : ℝ) :
    conj (wave X s u) = wave X (conj s) u := by
  simp only [wave,map_mul,conj_ofReal,←Complex.exp_conj,map_sub,map_div₀,map_one,map_ofNat]

lemma pulse_identity (X : ℝ) (s : ℂ) (u : ℝ) :
    (pulse X s u:ℂ) = (2:ℂ)⁻¹ * (wave X s u + wave X (conj s) u) := by
  rw [pulse,Complex.re_eq_add_conj,wave_conj,div_eq_inv_mul]
lemma quadr_identity (X : ℝ) (s : ℂ) (u : ℝ) :
    (quadr X s u:ℂ) = (2*I:ℂ)⁻¹ * (wave X s u - wave X (conj s) u) := by
  rw [quadr,Complex.im_eq_sub_conj,wave_conj,div_eq_inv_mul]

lemma pulse_lap (X : ℝ) (s z : ℂ) :
    lap (pulse X s) z = (2:ℂ)⁻¹ * (V X s (z+1/2) + V X (conj s) (z+1/2)) := by
  unfold lap
  simp only [pulse_identity,mul_assoc,add_mul]
  rw [integral_const_mul,integral_add (wave_int ..) (wave_int ..)]
  exact congrArg ((2:ℂ)⁻¹ * ·) (congrArg₂ (·+·) (wave_transform ..) (wave_transform ..))

lemma quadr_lap (X : ℝ) (s z : ℂ) :
    lap (quadr X s) z = (2*I:ℂ)⁻¹ * (V X s (z+1/2) - V X (conj s) (z+1/2)) := by
  unfold lap
  simp only [quadr_identity,mul_assoc,sub_mul]
  rw [integral_const_mul,integral_sub (wave_int ..) (wave_int ..)]
  exact congrArg ((2*I:ℂ)⁻¹ * ·) (congrArg₂ (·-·) (wave_transform ..) (wave_transform ..))

lemma combine_physical {X : ℝ} (hX : 1 ≤ X) (s z : ℂ) :
    physicalPole (pulse X s) z + physicalPole (quadr X s) z * I = V X s z := by
  have hr : physicalPole (pulse X s) z = lap (pulse X s) (z-1/2) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    simp [pulse,wave_early hX s (le_of_not_gt hu)]
  have hi : physicalPole (quadr X s) z = lap (quadr X s) (z-1/2) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    simp [quadr,wave_early hX s (le_of_not_gt hu)]
  rw [hr,hi,pulse_lap,quadr_lap,sub_add_cancel]
  field_simp; ring

def lineCt (X : ℝ) (s : ℂ) := X^2 * 1200 * (1+|s.im|)^2

lemma line_bound {X : ℝ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 ≤ s.re) (t : ℝ) :
    ‖V X s (line t + 1/2)‖ ≤ lineCt X s / (1+|t|)^2 := by
  have hz : (line t + 1/2).re = 2 := by norm_num [line]
  have hi : (line t + 1/2 - s).im = 2*Real.pi*t - s.im := by norm_num [line]
  have hX0 : 0 < X := by linarith
  have h1 : X^((line t + 1/2).re-s.re) ≤ X^2 := by
    rw [←Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have h2 : |t| ≤ ‖line t+1/2-s‖ + |s.im| := by
    have ha := abs_im_le_norm (line t+1/2-s)
    rw [hi] at ha
    have hb := abs_add_le (2*Real.pi*t-s.im) s.im
    rw [sub_add_cancel,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hb
    nlinarith [Real.pi_gt_three,abs_nonneg t]
  have h3 : 1+|t| ≤ (1+|s.im|)*(1+‖line t+1/2-s‖) := by
    nlinarith [mul_nonneg (abs_nonneg s.im) (norm_nonneg (line t+1/2-s))]
  rw [V_norm hX0]
  refine (mul_le_mul h1 (W_bound (z:=line t+1/2-s) (by rw [sub_re,hz]; linarith))
    (norm_nonneg _) (sq_nonneg _)).trans ?_
  rw [←mul_div_assoc,lineCt,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (X^2 * 1200),
    ←mul_pow]
  have h := pow_le_pow_left₀ (by positivity) h3 2
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg X)]
end Quarter
