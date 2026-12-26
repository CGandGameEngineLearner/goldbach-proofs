import Conjectures.Goldbach.SurplusAffineHingeMove.HElementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace NianAffineMove.HS
open Finset MeasureTheory
noncomputable section

/-- A moving average avoids rounding the logarithmic prime interval to a grid. -/
lemma smear (P : Finset ℕ) (w z : ℕ → ℝ) (f : ℝ → ℝ) (D K r : ℝ)
    (hD : 0 ≤ D) (hr : 0 < r) (hr' : r ≤ 1)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hz : ∀ p ∈ P, |z p| ≤ 3)
    (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    (hl : ∀ x y, |f x - f y| ≤ D * |x-y|)
    (hm : ∀ t : ℝ, (∑ p ∈ P.filter (fun p => t ∈ Set.Ioc (z p) (z p+r)), w p) ≤ K*r) :
    (∑ p ∈ P, w p * f (z p)) ≤ K * ((∫ t in (-4:ℝ)..4, f t) + 8*D*r) := by
  let I := Set.Ioc (-4:ℝ) 4
  let W := fun p => Set.Ioc (z p) (z p+r)
  let g := fun (p : ℕ) => (W p).indicator (fun _ => w p * f (z p))
  have sub (p : ℕ) (hp : p ∈ P) : W p ⊆ I := by
    intro t ht
    have h := abs_le.mp (hz p hp)
    exact ⟨by linarith [h.1,ht.1],by linarith [h.2,ht.2]⟩
  have hg (p : ℕ) (_ : p ∈ P) : IntegrableOn (g p) I volume := by
    exact (integrableOn_const (measure_Ioc_lt_top (μ:=volume) (a:=(-4:ℝ)) (b:=4)).ne).indicator
      measurableSet_Ioc
  have eq (p : ℕ) (hp : p ∈ P) : (∫ t in I, g p t) = r * (w p * f (z p)) := by
    unfold g W
    rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr (sub p hp),
      setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : z p ≤ z p+r),smul_eq_mul]
    ring
  have hi : IntegrableOn (fun t => ∑ p ∈ P, g p t) I volume :=
    integrable_finsetSum _ hg
  have hj : IntegrableOn (fun t => K*r*(f t+D*r)) I volume :=
    (continuous_const.mul (hf.add continuous_const)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hle (t : ℝ) (_ : t ∈ I) : (∑ p ∈ P, g p t) ≤ K*r*(f t+D*r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm t)
      (add_nonneg (hf0 t) (mul_nonneg hD hr.le)))
    rw [sum_filter,sum_mul]
    refine sum_le_sum fun p hp => ?_
    by_cases ht : t ∈ W p
    · rw [ite_eq_left ht]
      unfold g
      rw [Set.indicator_of_mem ht]
      have ht' : |z p-t| ≤ r := by
        exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
      have h := (le_abs_self _).trans ((hl (z p) t).trans (mul_le_mul_of_nonneg_left ht' hD))
      exact mul_le_mul_of_nonneg_left (by linarith) (hw p hp)
    · rw [ite_eq_right ht,zero_mul]
      exact (Set.indicator_of_notMem ht _).le
  have hc := setIntegral_mono_on hi hj measurableSet_Ioc hle
  have hfi : IntegrableOn f I volume := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hci : IntegrableOn (fun _ => D*r) I volume :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_finsetSum P hg, sum_congr rfl eq, ← mul_sum, integral_const_mul,
    integral_add hfi hci,setIntegral_const,smul_eq_mul] at hc
  have hiv : volume.real I = 8 := by
    unfold I
    rw [Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  rw [hiv] at hc
  rw [intervalIntegral.integral_of_le (by norm_num)]
  exact (mul_le_mul_iff_right₀ hr).mp (hc.trans_eq (by unfold I; ring))

end
end NianAffineMove.HS
