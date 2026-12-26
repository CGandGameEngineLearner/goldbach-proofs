import Conjectures.Goldbach.SurplusAffineHingeMove.HStretch
import Mathlib.Analysis.Real.Pi.Bounds

/- Coefficients of both translated copies on the same interval. The shift
   factor has size O(min(1, |m h|)), with the frequency sign immaterial. -/
namespace NianAffineMove.Frame
noncomputable section
open MeasureTheory

def wave (m : ℤ) (x : ℝ) : ℂ := Complex.exp (-(2:ℂ) * Real.pi * ((m:ℂ)*x) * Complex.I)
def coef (f : ℝ → ℝ) (m : ℤ) := fourierCoeffOn (zero_lt_one : (0:ℝ)<1) (fun x => (f x:ℂ)) m
def phase (m : ℤ) (b : Bool) (h : ℝ) :=
  if b then wave m (center 0) - wave m (center h) else wave m (center 0)

lemma wave_add (m : ℤ) (x y : ℝ) : wave m (x+y) = wave m x * wave m y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wave_norm (m : ℤ) (x : ℝ) : ‖wave m x‖ = 1 := by
  unfold wave
  rw [show -(2:ℂ) * Real.pi * ((m:ℂ)*x) = ((-(2:ℝ)*Real.pi*((m:ℝ)*x):ℝ):ℂ) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma wave_cont (m : ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

lemma coef_eq (f : ℝ → ℝ) (m : ℤ) : coef f m = ∫ z in (0:ℝ)..1, wave m z * (f z:ℂ) := by
  rw [coef, fourierCoeffOn_eq_integral]
  simp only [sub_zero,div_one,one_smul,smul_eq_mul]
  refine intervalIntegral.integral_congr fun z _ => ?_
  rw [fourier_coe_apply,wave]
  congr 2
  push_cast
  ring

lemma restricted {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 7/8) (m : ℤ) :
    (∫ x in (0:ℝ)-a..1-a, wave m x * (H (N^8) w x:ℂ)) = coef (H (N^8) w) m := by
  let f : ℝ → ℂ := fun x => wave m x * (H (N^8) w x:ℂ)
  have hf : Continuous f := (wave_cont _).mul (Complex.continuous_ofReal.comp (Dfun_continuous _ _))
  have left : (∫ x in (0:ℝ)-a..0, f x) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) ?_).trans (by simp)
    intro x hx
    rw [Set.uIcc_of_le (by linarith : (0:ℝ)-a ≤ 0)] at hx
    simp [f,left_zero _ _ hx.2]
  have right : (∫ x in (1:ℝ)-a..1, f x) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) ?_).trans (by simp)
    intro x hx
    rw [Set.uIcc_of_le (by linarith : (1:ℝ)-a ≤ 1)] at hx
    have hx' : 1/8 ≤ x := by linarith [hx.1]
    simp [f,right_zero hN hwN hw hx']
  rw [coef_eq]
  change (∫ x in (0:ℝ)-a..1-a, f x) = ∫ x in (0:ℝ)..1, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0-a) 0)
    (hf.intervalIntegrable 0 (1-a)),left,zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (1-a))
      (hf.intervalIntegrable (1-a) 1),right,add_zero]

lemma translated {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {h : ℝ} (hh : |h| ≤ 1) (m : ℤ) :
    coef (copy (N^8) w h) m = wave m (center h) * coef (H (N^8) w) m := by
  have ha : 0 ≤ center h := by unfold center; linarith [(abs_le.mp hh).2]
  have hb : center h ≤ 7/8 := by unfold center; linarith [(abs_le.mp hh).1]
  rw [coef_eq,← restricted hN hwN hw ha hb m,← intervalIntegral.integral_comp_sub_right
    (fun x => wave m x * (H (N^8) w x:ℂ)),← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← mul_assoc,← wave_add,add_sub_cancel]
  rfl

lemma profile_coeff {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {h : ℝ} (hh : |h| ≤ 1) (b : Bool) (m : ℤ) :
    coef (profile (N^8) w b h) m = phase m b h * coef (H (N^8) w) m := by
  have hz := translated hN hwN hw (show |(0:ℝ)| ≤ 1 by norm_num) m
  cases b
  · exact hz
  · have hf (y : ℝ) : Continuous (fun x => wave m x * (copy (N^8) w y x:ℂ)) :=
      (wave_cont m).mul (Complex.continuous_ofReal.comp (cont_copy ..))
    have ht := translated hN hwN hw hh m
    rw [coef_eq] at hz ht ⊢
    simp only [profile,phase,ite_true,Complex.ofReal_sub,mul_sub]
    rw [intervalIntegral.integral_sub ((hf 0).intervalIntegrable ..) ((hf h).intervalIntegrable ..)]
    rw [hz,ht,sub_mul]

lemma phase_bound (m : ℤ) (h : ℝ) :
    ‖phase m true h‖ ≤ min 2 ((m.natAbs:ℝ) * |h|) := by
  change ‖wave m (center 0) - wave m (center h)‖ ≤ _
  refine le_min ((norm_sub_le ..).trans (by rw [wave_norm,wave_norm];norm_num)) ?_
  rw [show center h = center 0 + (-h/8) by unfold center; ring, wave_add,
    ← mul_one_sub, norm_mul,wave_norm,one_mul]
  have he := norm_one_sub_exp_neg_two_pi_I_sq ((m:ℝ)*(-h/8))
  rw [Complex.ofReal_mul] at he
  change ‖1-wave m (-h/8)‖^2 = _ at he
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [he]
  have hs : |Real.sin (Real.pi*((m:ℝ)*(-h/8)))| ≤ (m.natAbs:ℝ)*|h|/2 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_mul,
      abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<8)]
    have hb : |(m:ℝ)| = (m.natAbs:ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hb]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (show 0 ≤ (m.natAbs:ℝ)*|h| by positivity)]
  have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hs'
  linarith only [hs']
end
end NianAffineMove.Frame
