import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount

/-! Explicit weighted zero-sum tools for the BMOR tail investigation.
Community zero counting is due to lokinko. Linear-kernel bounds are adapted
from the accepted GRH progression-error proof. See the companion note for scope. -/


open Finset MeasureTheory Set
open scoped Interval

namespace GoldbachZeroSum

private theorem inverse_square_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (continuous_pow 2).continuousOn.inv₀
    (fun t ht => pow_ne_zero _ (ne_of_gt (ha.trans_le ht.1)))

private theorem inverse_square_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -t⁻¹) (f' := fun t : ℝ => (t ^ 2)⁻¹)
    (a := a) (b := b) (by
      rw [uIcc_of_le hab]
      intro t ht
      change HasDerivAt (-(fun y : ℝ => y⁻¹)) (t ^ 2)⁻¹ t
      simpa only [neg_neg] using (hasDerivAt_inv (ne_of_gt (ha.trans_le ht.1))).neg)
    (inverse_square_integrable ha hab)
  rw [hh]
  ring

private theorem tail_integral {a h b : ℝ} (hah : a ≤ h) (hhb : h ≤ b) (w : ℝ) :
    (∫ t in a..b, (Ioi h).indicator (fun t : ℝ => w * (t ^ 2)⁻¹) t) =
      ∫ t in h..b, w * (t ^ 2)⁻¹ := by
  have hset : Ioi h ∩ Ioc a b = Ioc h b := by
    ext t
    change (h < t ∧ a < t ∧ t ≤ b) ↔ h < t ∧ t ≤ b
    exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, hah.trans_lt ht.1, ht.2⟩⟩
  rw [intervalIntegral.integral_of_le (hah.trans hhb), intervalIntegral.integral_of_le hhb,
    MeasureTheory.integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hset]

/-- Finite Abel summation with exact endpoints. Strict heights in the integral allow
a zero at the upper endpoint, whose whole contribution is in the boundary term.
The weights can carry zero multiplicity. -/
theorem reciprocal_eq_boundary_add_integral {ι : Type*} (s : Finset ι) (h w : ι → ℝ)
    {T : ℝ} (hT : 1 ≤ T) (hh : ∀ i ∈ s, h i ∈ Icc (1 : ℝ) T) :
    (∑ i ∈ s, w i / h i) =
      (∑ i ∈ s, w i) / T +
        ∫ t in (1 : ℝ)..T, ∑ i ∈ s, (Ioi (h i)).indicator (fun t : ℝ => w i * (t ^ 2)⁻¹) t := by
  have hint : ∀ i ∈ s, IntervalIntegrable
      ((Ioi (h i)).indicator (fun t : ℝ => w i * (t ^ 2)⁻¹)) volume 1 T := by
    intro i _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      ((inverse_square_integrable (by norm_num) hT).const_mul (w i)))).indicator measurableSet_Ioi
  rw [intervalIntegral.integral_finsetSum hint, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hlo, hhi⟩ := hh i hi
  rw [tail_integral hlo hhi, intervalIntegral.integral_const_mul,
    inverse_square_integral ((by norm_num : (0 : ℝ) < 1).trans_le hlo) hhi]
  simp only [div_eq_mul_inv]
  ring

private theorem log_count_integral {q T A B C : ℝ} (hq : 0 < q) (hT : 1 ≤ T) :
    (∫ t in (1 : ℝ)..T, (A * t * Real.log (q * t) + B * Real.log (q * t) + C) *
      (t ^ 2)⁻¹) =
      A / 2 * ((Real.log (q * T)) ^ 2 - (Real.log q) ^ 2)
        + B * (Real.log q + 1) + C - (B * (Real.log (q * T) + 1) + C) / T := by
  let F (t : ℝ) := A / 2 * (Real.log (q * t)) ^ 2 - (B * (Real.log (q * t) + 1) + C) * t⁻¹
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt F ((A * t * Real.log (q * t) + B * Real.log (q * t) + C) * (t ^ 2)⁻¹) t := by
    have hl : HasDerivAt (fun u : ℝ => Real.log (q * u)) t⁻¹ t := by
      have hh := ((hasDerivAt_id t).const_mul q).log (mul_ne_zero hq.ne' ht.ne')
      change HasDerivAt (fun u : ℝ => Real.log (q * u)) (q * 1 / (q * t)) t at hh
      convert hh using 1
      field_simp
    have hmain := (hl.pow 2).const_mul (A / 2)
    have hsub := (((hl.add_const 1).const_mul B).add_const C).mul (hasDerivAt_inv ht.ne')
    convert hmain.sub hsub using 1
    field_simp
    ring
  have hpos (t : ℝ) (ht : t ∈ uIcc (1 : ℝ) T) : 0 < t := by
    rw [uIcc_of_le hT] at ht
    exact (by norm_num : (0 : ℝ) < 1).trans_le ht.1
  have hl : ContinuousOn (fun t : ℝ => Real.log (q * t)) (uIcc (1 : ℝ) T) :=
    (continuous_const.mul continuous_id).continuousOn.log
      (fun t ht => (mul_pos hq (hpos t ht)).ne')
  have hi : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (uIcc (1 : ℝ) T) :=
    (continuous_pow 2).continuousOn.inv₀ (fun t ht => pow_ne_zero _ (hpos t ht).ne')
  have hc : ContinuousOn
      (fun t : ℝ => (A * t * Real.log (q * t) + B * Real.log (q * t) + C) * (t ^ 2)⁻¹)
      (uIcc (1 : ℝ) T) :=
    (((continuous_const.mul continuous_id).continuousOn.mul hl).add
      (continuousOn_const.mul hl) |>.add continuousOn_const).mul hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (hpos t ht)) hc.intervalIntegrable]
  simp only [F, mul_one, inv_one, div_eq_mul_inv]
  ring

/-- A cumulative bound transfers with coefficient A/2 on the squared logarithm.
The cumulative bound includes both signs of the height and all multiplicities. -/
theorem reciprocal_le_of_count {ι : Type*} (s : Finset ι) (h w : ι → ℝ)
    {q T A B C : ℝ} (hq : 0 < q) (hT : 1 ≤ T)
    (hh : ∀ i ∈ s, h i ∈ Icc (1 : ℝ) T)
    (hbound : ∀ t ∈ Icc (1 : ℝ) T,
      (∑ i ∈ s, if h i < t then w i else 0) ≤ A * t * Real.log (q * t) + B * Real.log (q * t) + C)
    (hTbound : (∑ i ∈ s, w i) ≤ A * T * Real.log (q * T) + B * Real.log (q * T) + C) :
    (∑ i ∈ s, w i / h i) ≤
      A * Real.log (q * T) + A / 2 * ((Real.log (q * T)) ^ 2 - (Real.log q) ^ 2) +
        B * (Real.log q + 1 - T⁻¹) + C := by
  have h1pos : (0 : ℝ) < 1 := by norm_num
  have hTpos := h1pos.trans_le hT
  have hFin : IntervalIntegrable
      (fun t : ℝ => ∑ i ∈ s, (Ioi (h i)).indicator (fun t : ℝ => w i * (t ^ 2)⁻¹) t)
      volume 1 T := by
    have hh' (i : ι) (_ : i ∈ s) : IntervalIntegrable
        ((Ioi (h i)).indicator (fun t : ℝ => w i * (t ^ 2)⁻¹)) volume 1 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
        ((inverse_square_integrable h1pos hT).const_mul (w i))).indicator measurableSet_Ioi
    have he : (fun t : ℝ => ∑ i ∈ s, (Ioi (h i)).indicator
        (fun t : ℝ => w i * (t ^ 2)⁻¹) t) =
        ∑ i ∈ s, (Ioi (h i)).indicator (fun t : ℝ => w i * (t ^ 2)⁻¹) := by
      funext t
      exact (Finset.sum_apply t s (fun i => (Ioi (h i)).indicator
        (fun y : ℝ => w i * (y ^ 2)⁻¹))).symm
    rw [he]
    exact IntervalIntegrable.sum s hh'
  have hGin : IntervalIntegrable
      (fun t : ℝ => (A * t * Real.log (q * t) + B * Real.log (q * t) + C) * (t ^ 2)⁻¹)
      volume 1 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    have hl : ContinuousOn (fun t : ℝ => Real.log (q * t)) (Icc (1 : ℝ) T) :=
      (continuous_const.mul continuous_id).continuousOn.log
        (fun t ht => (mul_pos hq (h1pos.trans_le ht.1)).ne')
    have hi : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc (1 : ℝ) T) :=
      (continuous_pow 2).continuousOn.inv₀ (fun t ht => pow_ne_zero _ (h1pos.trans_le ht.1).ne')
    exact (((continuous_const.mul continuous_id).continuousOn.mul hl).add
      (continuousOn_const.mul hl) |>.add continuousOn_const).mul hi
  have hm := intervalIntegral.integral_mono_on hT hFin hGin (fun t ht => by
    have hp := mul_le_mul_of_nonneg_right (hbound t ht) (inv_nonneg.mpr (sq_nonneg t))
    convert hp using 1
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hi : h i < t <;> simp [indicator, hi])
  rw [reciprocal_eq_boundary_add_integral s h w hT hh]
  have htotal := add_le_add (div_le_div_of_nonneg_right hTbound hTpos.le) hm
  rw [log_count_integral hq hT] at htotal
  convert htotal using 1
  field_simp
  ring

/-- Low zeros cost at most their total multiplicity on top of the clipped
reciprocal sum. This includes zeros of height zero. The critical-line
condition is a premise about the supplied zeros. -/
theorem zero_reciprocal_le_of_count (S : Finset ℂ) (w : ℂ → ℝ)
    {q T A B C : ℝ} (hq : 0 < q) (hT : 1 ≤ T)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hre : ∀ z ∈ S, z.re = 1 / 2)
    (hh : ∀ z ∈ S, |z.im| ≤ T)
    (hbound : ∀ t ∈ Icc (1 : ℝ) T,
      (∑ z ∈ S, if |z.im| ≤ t then w z else 0) ≤
        A * t * Real.log (q * t) + B * Real.log (q * t) + C) :
    (∑ z ∈ S, w z / ‖z‖) ≤
      A * Real.log (q * T) + A / 2 * ((Real.log (q * T)) ^ 2 - (Real.log q) ^ 2) +
        B * (Real.log q + 1 - T⁻¹) + C + ((A + B) * Real.log q + C) := by
  let H (z : ℂ) := max 1 |z.im|
  have hh' (z : ℂ) (hz : z ∈ S) : H z ∈ Icc 1 T :=
    ⟨le_max_left .., max_le hT (hh z hz)⟩
  have htbound : (∑ z ∈ S, w z) ≤
      A * T * Real.log (q * T) + B * Real.log (q * T) + C := by
    have hsum : (∑ z ∈ S, if |z.im| ≤ T then w z else 0) = ∑ z ∈ S, w z :=
      sum_congr rfl (fun z hz => by simp [hh z hz])
    rw [← hsum]
    exact hbound T ⟨hT, le_rfl⟩
  have hcompare : ∀ (t : ℝ), (∑ z ∈ S, if H z < t then w z else 0) ≤
      ∑ z ∈ S, if |z.im| ≤ t then w z else 0 := by
    intro t
    apply sum_le_sum
    intro z hz
    by_cases hb : H z < t
    · have hzt : |z.im| ≤ t := (le_max_right 1 _).trans hb.le
      simp [hb, hzt]
    · rw [ite_eq_right hb]
      split_ifs <;> simp [hw z hz]
  have hhigh := reciprocal_le_of_count S H w hq hT hh'
    (fun t ht => (hcompare t).trans (hbound t ht)) htbound
  have hlow : (∑ z ∈ S, if |z.im| < 1 then w z else 0) ≤ (A + B) * Real.log q + C := by
    calc
      _ ≤ ∑ z ∈ S, if |z.im| ≤ 1 then w z else 0 := by
        apply sum_le_sum
        intro z hz
        by_cases hz' : |z.im| < 1
        · simp [hz', hz'.le]
        · rw [ite_eq_right hz']
          split_ifs <;> simp [hw z hz]
      _ ≤ _ := by
        have h := hbound 1 ⟨le_rfl, hT⟩
        simp only [mul_one] at h
        linarith
  calc
    _ ≤ ∑ z ∈ S, (w z / H z + if |z.im| < 1 then w z else 0) := by
      apply sum_le_sum
      intro z hz
      have hn : (1 / 2 : ℝ) ≤ ‖z‖ := (hre z hz) ▸ Complex.re_le_norm z
      by_cases h : |z.im| < 1
      · simp only [H, max_eq_left h.le, div_one, ite_eq_left h]
        calc
          _ ≤ w z / (1 / 2) := div_le_div_of_nonneg_left (hw z hz) (by norm_num) hn
          _ = _ := by ring
      · simp only [H, max_eq_right (le_of_not_gt h), ite_eq_right h, add_zero]
        exact div_le_div_of_nonneg_left (hw z hz)
          ((by norm_num : (0 : ℝ) < 1).trans_le (le_of_not_gt h)) (Complex.abs_im_le_norm z)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hhigh hlow

/-- The actual truncated Perron zero contribution on the critical line.
The count hypothesis concerns the same zero family, with its multiplicities. -/
theorem perron_zero_contribution_le_of_count (S : Finset ℂ) (w : ℂ → ℝ)
    {q T x A B C : ℝ} (hq : 0 < q) (hT : 1 ≤ T) (hx : 0 < x)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hre : ∀ z ∈ S, z.re = 1 / 2)
    (hh : ∀ z ∈ S, |z.im| ≤ T)
    (hbound : ∀ t ∈ Icc (1 : ℝ) T,
      (∑ z ∈ S, if |z.im| ≤ t then w z else 0) ≤
        A * t * Real.log (q * t) + B * Real.log (q * t) + C) :
    ‖∑ z ∈ S, (w z : ℂ) * ((x : ℂ) ^ z / z)‖ ≤
      Real.sqrt x *
        (A * Real.log (q * T) + A / 2 * ((Real.log (q * T)) ^ 2 - (Real.log q) ^ 2) +
          B * (Real.log q + 1 - T⁻¹) + C + ((A + B) * Real.log q + C)) := by
  calc
    _ ≤ ∑ z ∈ S, ‖(w z : ℂ) * ((x : ℂ) ^ z / z)‖ := norm_sum_le _ _
    _ = Real.sqrt x * ∑ z ∈ S, w z / ‖z‖ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre z hz,
        ← Real.sqrt_eq_rpow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw z hz)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (zero_reciprocal_le_of_count S w hq hT hw hre hh hbound) (Real.sqrt_nonneg x)

end GoldbachZeroSum




open Finset MeasureTheory Set
open scoped Interval

namespace GoldbachZeroSum

private theorem continuousOn_countDensity {q a b A B C : ℝ} (hq : 0 < q)
    (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => (A*t*Real.log (q*t)+B*Real.log (q*t)+C)*(t^3)⁻¹) (uIcc a b) := by
  rw [uIcc_of_le hab]
  have hl : ContinuousOn (fun t : ℝ => Real.log (q*t)) (Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.log
      (fun _ ht => (mul_pos hq (ha.trans_le ht.1)).ne')
  have hp : ContinuousOn (fun t : ℝ => (t^3)⁻¹) (Icc a b) :=
    (continuous_pow 3).continuousOn.inv₀
      (fun _ ht => pow_ne_zero _ (ha.trans_le ht.1).ne')
  exact (((continuous_const.mul continuous_id).continuousOn.mul hl).add
    (continuousOn_const.mul hl) |>.add continuousOn_const).mul hp

private theorem inverse_cube_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (t^3)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (continuous_pow 3).continuousOn.inv₀ (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')

private theorem inverse_cube_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t^3)⁻¹) = ((a^2)⁻¹ - (b^2)⁻¹)/2 := by
  let F (t : ℝ) := -(t⁻¹)^2/2
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt F ((t^3)⁻¹) t := by
    rw [uIcc_of_le hab] at ht
    have hz := (ha.trans_le ht.1).ne'
    convert (((hasDerivAt_inv hz).pow 2).neg.div_const 2) using 1
    simp only [inv_pow, Nat.reduceSub]
    field_simp [hz]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (inverse_cube_integrable ha hab)]
  dsimp [F]
  rw [inv_pow,inv_pow]
  ring

private theorem integrate_indicator {a h b : ℝ} (hah : a ≤ h) (hhb : h ≤ b) (f : ℝ → ℝ) :
    (∫ t in a..b, (Ioi h).indicator f t) = ∫ t in h..b, f t := by
  have hset : Ioi h ∩ Ioc a b = Ioc h b := by
    ext t
    change (h < t ∧ a < t ∧ t ≤ b) ↔ h < t ∧ t ≤ b
    exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, hah.trans_lt ht.1, ht.2⟩⟩
  rw [intervalIntegral.integral_of_le (hah.trans hhb), intervalIntegral.integral_of_le hhb,
    MeasureTheory.integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hset]

private theorem indicator_integrable {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : ℝ) :
    IntervalIntegrable ((Ioi h).indicator (fun t : ℝ => w*(t^3)⁻¹)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    ((inverse_cube_integrable ha hab).const_mul w))).indicator measurableSet_Ioi

/-- Exact finite partial summation for weights with inverse-square decay. -/
theorem reciprocal_sq_eq_boundary_add_integral {ι : Type*} (S : Finset ι) (H w : ι → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : ∀ i ∈ S, H i ∈ Icc a b) :
    (∑ i ∈ S, w i/(H i)^2) = (∑ i ∈ S, w i)/b^2 +
      2*(∫ t in a..b, ∑ i ∈ S, (Ioi (H i)).indicator (fun t : ℝ => w i*(t^3)⁻¹) t) := by
  rw [intervalIntegral.integral_finsetSum (fun i _ => indicator_integrable ha hab (w i)),
    sum_div, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hil, hiu⟩ := hh i hi
  rw [integrate_indicator hil hiu, intervalIntegral.integral_const_mul,
    inverse_cube_integral (ha.trans_le hil) hiu]
  simp only [div_eq_mul_inv]
  ring

private noncomputable def tailEnvelope (q A B C t : ℝ) : ℝ :=
  2*A*(Real.log (q*t)+1)/t+(B*(Real.log (q*t)+1/2)+C)/t^2

private theorem count_density_integral {q a b A B C : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hab : a ≤ b) :
    (2*(∫ t in a..b, (A*t*Real.log (q*t)+B*Real.log (q*t)+C)*(t^3)⁻¹)) =
      tailEnvelope q A B C a - tailEnvelope q A B C b := by
  let F (t : ℝ) := -(A*(Real.log (q*t)+1)*t⁻¹ +
    ((B*(Real.log (q*t)+1/2)+C)/2)*(t⁻¹)^2)
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt F ((A*t*Real.log (q*t)+B*Real.log (q*t)+C)*(t^3)⁻¹) t := by
    rw [uIcc_of_le hab] at ht
    have hp := ha.trans_le ht.1
    have hlog : HasDerivAt (fun u : ℝ => Real.log (q*u)) t⁻¹ t := by
      have h := ((hasDerivAt_id t).const_mul q).log (mul_ne_zero hq.ne' hp.ne')
      change HasDerivAt (fun u : ℝ => Real.log (q*u)) (q*1/(q*t)) t at h
      convert h using 1
      field_simp
    have hinv := hasDerivAt_inv hp.ne'
    have h1 := ((hlog.add_const 1).const_mul A).mul hinv
    have h2 := ((((hlog.add_const (1/2)).const_mul B).add_const C).div_const 2).mul (hinv.pow 2)
    convert (h1.add h2).neg using 1
    simp only [Pi.pow_apply, inv_pow, Nat.reduceSub]
    field_simp [hp.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuousOn_countDensity hq ha hab).intervalIntegrable]
  simp only [F, tailEnvelope, div_eq_mul_inv, inv_pow]
  ring

/-- For a finite subset above height a, a cumulative counting envelope with
both signs of the ordinates gives an explicit, b-independent tail estimate. -/
theorem reciprocal_sq_le_of_count {ι : Type*} (S : Finset ι) (H w : ι → ℝ)
    {q a b A B C : ℝ} (hq : 0 < q) (hqa : 1 ≤ q * a) (ha : 1 ≤ a) (hab : a ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : ∀ i ∈ S, H i ∈ Icc a b)
    (hcount : ∀ t ∈ Icc a b, (∑ i ∈ S, if H i < t then w i else 0) ≤
      A*t*Real.log (q*t)+B*Real.log (q*t)+C)
    (hbound : (∑ i ∈ S, w i) ≤ A*b*Real.log (q*b)+B*Real.log (q*b)+C) :
    (∑ i ∈ S, w i/(H i)^2) ≤
      2*A*(Real.log (q*a)+1)/a+(B*(Real.log (q*a)+1/2)+C)/a^2 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := ha'.trans_le hab

  have hI : IntervalIntegrable
      (fun t : ℝ => ∑ i ∈ S, (Ioi (H i)).indicator (fun t : ℝ => w i*(t^3)⁻¹) t)
      volume a b := by
    have he : (fun t : ℝ => ∑ i ∈ S, (Ioi (H i)).indicator
        (fun t : ℝ => w i * (t ^ 3)⁻¹) t) =
        ∑ i ∈ S, (Ioi (H i)).indicator (fun t : ℝ => w i * (t ^ 3)⁻¹) := by
      funext t
      exact (Finset.sum_apply t S (fun i => (Ioi (H i)).indicator
        (fun y : ℝ => w i * (y ^ 3)⁻¹))).symm
    rw [he]
    exact IntervalIntegrable.sum S (fun i _ => indicator_integrable (h := H i) ha' hab (w i))
  have hg : IntervalIntegrable
      (fun t : ℝ => (A*t*Real.log (q*t)+B*Real.log (q*t)+C)*(t^3)⁻¹) volume a b :=
    (continuousOn_countDensity hq ha' hab).intervalIntegrable
  have hi := intervalIntegral.integral_mono_on hab hI hg (fun t ht => by
    have hp := mul_le_mul_of_nonneg_right (hcount t ht) (inv_nonneg.mpr (pow_nonneg (ha'.le.trans ht.1) 3))
    convert hp using 1
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hp : H i < t <;> simp [indicator,hp])
  have hupper := add_le_add (div_le_div_of_nonneg_right hbound (sq_nonneg b))
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
  rw [count_density_integral hq ha' hab] at hupper
  rw [reciprocal_sq_eq_boundary_add_integral S H w ha' hab hh]
  refine hupper.trans ?_
  have hlog : 0 ≤ Real.log (q*b) := Real.log_nonneg
    (hqa.trans (mul_le_mul_of_nonneg_left hab hq.le))
  have hdiff : tailEnvelope q A B C b -
      (A*b*Real.log (q*b)+B*Real.log (q*b)+C)/b^2 =
      A*(Real.log (q*b)+2)/b+B/(2*b^2) := by
    unfold tailEnvelope
    field_simp [hb'.ne'] <;> ring
  have hnonneg : 0 ≤ A*(Real.log (q*b)+2)/b+B/(2*b^2) := by positivity
  change _ ≤ tailEnvelope q A B C a
  linarith only [hdiff, hnonneg]

end GoldbachZeroSum


open Finset Set

namespace GoldbachZeroSum

/-- Reciprocal-zero budget using a count available only from height two.
The last term includes all low zeros with their multiplicities. -/
noncomputable def lowZeroBudgetFromTwo (q A B C T : ℝ) : ℝ :=
  A * Real.log (q * T) + A / 2 * ((Real.log (q * T)) ^ 2 - (Real.log (2*q)) ^ 2) +
    B / 2 * (Real.log (2*q) + 1 - 2/T) + C / 2 +
    3 / 2 * ((2*A + B) * Real.log (2*q) + C)

/-- Rescale the existing Abel estimate by two, and charge zeros below
height two using their multiplicities and the critical-line norm bound. -/
theorem zero_reciprocal_le_of_count_from_two (S : Finset ℂ) (w : ℂ → ℝ)
    {q T A B C : ℝ} (hq : 0 < q) (hT : 2 ≤ T)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hre : ∀ z ∈ S, z.re = 1 / 2)
    (hh : ∀ z ∈ S, |z.im| ≤ T)
    (hbound : ∀ t ∈ Icc (2 : ℝ) T,
      (∑ z ∈ S, if |z.im| ≤ t then w z else 0) ≤
        A * t * Real.log (q*t) + B * Real.log (q*t) + C) :
    (∑ z ∈ S, w z / ‖z‖) ≤ lowZeroBudgetFromTwo q A B C T := by
  let H (z : ℂ) := max 1 (|z.im| / 2)
  have hh' (z : ℂ) (hz : z ∈ S) : H z ∈ Icc 1 (T/2) :=
    ⟨le_max_left .., max_le (by linarith) (by linarith [hh z hz])⟩
  have htotal : (∑ z ∈ S, w z) ≤
      (2*A) * (T/2) * Real.log ((2*q)*(T/2)) +
        B * Real.log ((2*q)*(T/2)) + C := by
    have ht := hbound T ⟨hT, le_rfl⟩
    simp only [show (2*q)*(T/2) = q*T by ring,
      show (2*A)*(T/2) = A*T by ring]
    convert ht using 1
    exact sum_congr rfl fun z hz => (if_pos (hh z hz)).symm
  have hcount (t : ℝ) (ht : t ∈ Icc 1 (T/2)) :
      (∑ z ∈ S, if H z < t then w z else 0) ≤
        (2*A)*t*Real.log ((2*q)*t) + B*Real.log ((2*q)*t) + C := by
    calc
      _ ≤ ∑ z ∈ S, if |z.im| ≤ 2*t then w z else 0 := by
        apply sum_le_sum
        intro z hz
        by_cases hz' : H z < t
        · have hzt : |z.im| ≤ 2*t := by
            have := (le_max_right 1 (|z.im|/2)).trans hz'.le
            linarith
          simp [hz', hzt]
        · rw [if_neg hz']
          split_ifs <;> simp [hw z hz]
      _ ≤ _ := by
        have hb := hbound (2*t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        convert hb using 1 <;> ring_nf
  have hhigh := reciprocal_le_of_count S H w (by positivity : 0 < 2*q)
    (by linarith : 1 ≤ T/2) hh' hcount htotal
  have hlow : (∑ z ∈ S, if |z.im| < 2 then w z else 0) ≤
      (2*A+B)*Real.log (2*q)+C := by
    calc
      _ ≤ ∑ z ∈ S, if |z.im| ≤ 2 then w z else 0 := by
        apply sum_le_sum
        intro z hz
        by_cases hz' : |z.im| < 2
        · simp [hz', hz'.le]
        · rw [if_neg hz']
          split_ifs <;> simp [hw z hz]
      _ ≤ _ := by
        convert hbound 2 ⟨le_rfl, hT⟩ using 1 <;> ring_nf
  have hcompare : (∑ z ∈ S, w z / ‖z‖) ≤
      (1/2:ℝ)*(∑ z ∈ S, w z / H z) +
        (3/2:ℝ)*(∑ z ∈ S, if |z.im| < 2 then w z else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    have hn : (1/2:ℝ) ≤ ‖z‖ := (hre z hz) ▸ Complex.re_le_norm z
    by_cases ht : |z.im| < 2
    · have hm : |z.im|/2 ≤ 1 := by linarith
      simp only [H, max_eq_left hm, div_one, if_pos ht]
      calc
        _ ≤ w z / (1/2) := div_le_div_of_nonneg_left (hw z hz) (by norm_num) hn
        _ = _ := by ring
    · have hm : 1 ≤ |z.im|/2 := by linarith [le_of_not_gt ht]
      simp only [H, max_eq_right hm, if_neg ht, mul_zero, add_zero]
      calc
        _ ≤ w z / |z.im| := div_le_div_of_nonneg_left (hw z hz)
          (by linarith [le_of_not_gt ht]) (Complex.abs_im_le_norm z)
        _ = _ := by ring
  refine hcompare.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hhigh (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left hlow (by norm_num : (0:ℝ) ≤ 3/2))).trans_eq ?_)
  unfold lowZeroBudgetFromTwo
  rw [show (2*q)*(T/2) = q*T by ring]
  ring

end GoldbachZeroSum

namespace GoldbachBMORLinearKernel

open Complex MeasureTheory Set

noncomputable section

/-- Mellin kernel of the linear average over [x,x+h]. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

/-- The kernel can also be written as an interval average of `y^s/s`. -/
theorem kernel_eq_interval {x h : ℝ} {s : ℂ} (hs : 0 < s.re) :
    kernel x h s = (∫ y in x..x+h, (y : ℂ) ^ s) / ((h : ℂ) * s) := by
  rw [integral_cpow (Or.inl (show -1 < s.re by linarith)), div_div, kernel]
  congr 1
  ring

/-- The interval form bounds the kernel by one power of the vertical denominator. -/
theorem norm_kernel_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ (x + h) ^ s.re / ‖s‖ := by
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  have hb : ∀ y ∈ uIoc x (x + h), ‖(y : ℂ) ^ s‖ ≤ (x + h) ^ s.re := by
    intro y hy
    rw [uIoc_of_le (le_add_of_nonneg_right hh.le)] at hy
    have hy0 := hx.trans hy.1
    rw [norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_rpow hy0.le hy.2 hs.le
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show x + h - x = h by ring, abs_of_pos hh] at hi
  rw [kernel_eq_interval hs, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ ≤ (x + h) ^ s.re * h / (h * ‖s‖) :=
      div_le_div_of_nonneg_right hi (mul_nonneg hh.le (norm_nonneg s))
    _ = _ := by field_simp [hh.ne', norm_ne_zero_iff.mpr h0]

/-- The difference form gives quadratic vertical decay. -/
theorem norm_kernel_le_tail {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} :
    ‖kernel x h s‖ ≤
      ((x + h) ^ (s.re + 1) + x ^ (s.re + 1)) / (h * ‖s‖ * ‖s + 1‖) := by
  rw [kernel, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_cpow_eq_rpow_re_of_pos (add_pos hx hh), norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re, Complex.one_re]


end
end GoldbachBMORLinearKernel

open Finset Set

namespace GoldbachZeroSum

noncomputable section

/-- Bound for the inverse first powers of the low zeros. The extra
multiplicity allowance also covers possible real zeros on the critical line. -/
def lowZeroBudget (q A B C T : ℝ) : ℝ :=
  A * Real.log (q * T) + A / 2 * ((Real.log (q * T)) ^ 2 - (Real.log q) ^ 2) +
    B * (Real.log q + 1 - T⁻¹) + C + ((A + B) * Real.log q + C)

/-- Bound for the inverse squares of the high ordinates. -/
def highZeroBudget (q A B C T : ℝ) : ℝ :=
  2 * A * (Real.log (q * T) + 1) / T + (B * (Real.log (q * T) + 1 / 2) + C) / T ^ 2

private theorem norm_weighted_kernel_le_low {x h w : ℝ} {z : ℂ}
    (hx : 0 < x) (hh : 0 < h) (hw : 0 ≤ w) (hre : z.re = 1 / 2) :
    ‖(w : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ ≤ Real.sqrt (x + h) * (w / ‖z‖) := by
  have hs : 0 < z.re := by rw [hre]; norm_num
  have hk := GoldbachBMORLinearKernel.norm_kernel_le hx hh hs
  rw [hre, ← Real.sqrt_eq_rpow] at hk
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  calc
    _ ≤ w * (Real.sqrt (x + h) / ‖z‖) := mul_le_mul_of_nonneg_left hk hw
    _ = _ := by ring

private theorem norm_weighted_kernel_le_high {x h w : ℝ} {z : ℂ}
    (hx : 0 < x) (hh : 0 < h) (hw : 0 ≤ w) (hre : z.re = 1 / 2) (hIm : 0 < |z.im|) :
    ‖(w : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ ≤
      (((x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) / h) * (w / |z.im| ^ 2) := by
  let M := (x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h₁ := Complex.abs_im_le_norm z
  have h₂ : |z.im| ≤ ‖z + 1‖ := by simpa using Complex.abs_im_le_norm (z + 1)
  have hden : h * |z.im| ^ 2 ≤ h * ‖z‖ * ‖z + 1‖ := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hh.le) h₂ hIm.le (by positivity)
  have hk := GoldbachBMORLinearKernel.norm_kernel_le_tail hx hh (s := z)
  rw [hre, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hk
  have hk' := hk.trans <| div_le_div_of_nonneg_left hM (by positivity) hden
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  calc
    _ ≤ w * (M / (h * |z.im| ^ 2)) := mul_le_mul_of_nonneg_left hk' hw
    _ = _ := by dsimp [M]; ring

/-- The quantitative bound for the zero term of the existing smoothed
Perron formula. This uses a cumulative count on the signed ordinates of
the same zero family, including multiplicities. The result is independent
of the height b of that finite family. -/
theorem smoothed_zero_norm_le_of_count (S : Finset ℂ) (w : ℂ → ℝ)
    {q A B C T b x h : ℝ} (hq : 0 < q) (hT : 1 ≤ T) (hqT : 1 ≤ q * T)
    (hTb : T ≤ b) (hx : 0 < x) (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hre : ∀ z ∈ S, z.re = 1 / 2)
    (hb : ∀ z ∈ S, |z.im| ≤ b)
    (hcount : ∀ t ∈ Icc (1 : ℝ) b,
      (∑ z ∈ S, if |z.im| ≤ t then w z else 0) ≤
        A * t * Real.log (q * t) + B * Real.log (q * t) + C) :
    ‖∑ z ∈ S, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ ≤
      Real.sqrt (x + h) * lowZeroBudget q A B C T +
        (((x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) / h) * highZeroBudget q A B C T := by
  let lo := S.filter (fun z => |z.im| ≤ T)
  let hi := S.filter (fun z => ¬ |z.im| ≤ T)
  let M := ((x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) / h
  have hlo (z) (hz : z ∈ lo) : z ∈ S ∧ |z.im| ≤ T := mem_filter.mp hz
  have hhi (z) (hz : z ∈ hi) : z ∈ S ∧ T < |z.im| := by
    obtain ⟨hz', ht⟩ := mem_filter.mp hz
    exact ⟨hz', lt_of_not_ge ht⟩
  have hcountLo (t : ℝ) (ht : t ∈ Icc (1 : ℝ) T) :
      (∑ z ∈ lo, if |z.im| ≤ t then w z else 0) ≤
        A * t * Real.log (q * t) + B * Real.log (q * t) + C :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => by
      split_ifs <;> simp [hw z hz])).trans (hcount t ⟨ht.1, ht.2.trans hTb⟩)
  have hcountHi (t : ℝ) (ht : t ∈ Icc T b) :
      (∑ z ∈ hi, if |z.im| < t then w z else 0) ≤
        A * t * Real.log (q * t) + B * Real.log (q * t) + C := by
    calc
      _ ≤ ∑ z ∈ hi, if |z.im| ≤ t then w z else 0 := by
        apply sum_le_sum
        intro z hz
        by_cases hz' : |z.im| < t
        · simp [hz', hz'.le]
        · rw [ite_eq_right hz']
          split_ifs <;> simp [hw z (hhi z hz).1]
      _ ≤ ∑ z ∈ S, if |z.im| ≤ t then w z else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => by
          split_ifs <;> simp [hw z hz])
      _ ≤ _ := hcount t ⟨hT.trans ht.1, ht.2⟩
  have htHi : (∑ z ∈ hi, w z) ≤ A * b * Real.log (q * b) + B * Real.log (q * b) + C := by
    calc
      _ ≤ ∑ z ∈ S, w z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => hw z hz)
      _ = ∑ z ∈ S, if |z.im| ≤ b then w z else 0 := sum_congr rfl (fun z hz => by simp [hb z hz])
      _ ≤ _ := hcount b ⟨hT.trans hTb, le_rfl⟩
  have low := zero_reciprocal_le_of_count lo w hq hT (fun z hz => hw z (hlo z hz).1)
    (fun z hz => hre z (hlo z hz).1) (fun z hz => (hlo z hz).2) hcountLo
  have high := reciprocal_sq_le_of_count hi (fun z => |z.im|) w hq hqT hT hTb hA hB
    (fun z hz => ⟨(hhi z hz).2.le, hb z (hhi z hz).1⟩) hcountHi htHi
  have hloTerm :
      ‖∑ z ∈ lo, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ ≤
        Real.sqrt (x + h) * lowZeroBudget q A B C T := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ lo, Real.sqrt (x + h) * (w z / ‖z‖) := sum_le_sum fun z hz =>
        norm_weighted_kernel_le_low hx hh (hw z (hlo z hz).1) (hre z (hlo z hz).1)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left low (Real.sqrt_nonneg _)
  have hhiTerm :
      ‖∑ z ∈ hi, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ ≤ M * highZeroBudget q A B C T := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ hi, M * (w z / |z.im| ^ 2) := sum_le_sum fun z hz =>
        norm_weighted_kernel_le_high hx hh (hw z (hhi z hz).1) (hre z (hhi z hz).1)
          ((by norm_num : (0 : ℝ) < 1).trans_le hT |>.trans (hhi z hz).2)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left high (by dsimp [M]; positivity)
  calc
    _ = ‖(∑ z ∈ lo, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z) +
        ∑ z ∈ hi, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ := by
      rw [show (∑ z ∈ lo, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z) +
          ∑ z ∈ hi, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z =
          ∑ z ∈ S, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z from sum_filter_add_sum_filter_not _ _ _]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hloTerm hhiTerm)

/-- The same kernel bound using counts valid only from height two. -/
theorem smoothed_zero_norm_le_of_count_from_two (S : Finset ℂ) (w : ℂ → ℝ)
    {q A B C T b x h : ℝ} (hq : 0 < q) (hT : 2 ≤ T) (hqT : 1 ≤ q * T)
    (hTb : T ≤ b) (hx : 0 < x) (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ z ∈ S, 0 ≤ w z) (hre : ∀ z ∈ S, z.re = 1 / 2)
    (hb : ∀ z ∈ S, |z.im| ≤ b)
    (hcount : ∀ t ∈ Icc (2 : ℝ) b,
      (∑ z ∈ S, if |z.im| ≤ t then w z else 0) ≤
        A * t * Real.log (q * t) + B * Real.log (q * t) + C) :
    ‖∑ z ∈ S, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ ≤
      Real.sqrt (x + h) * lowZeroBudgetFromTwo q A B C T +
        (((x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) / h) * highZeroBudget q A B C T := by
  let lo := S.filter (fun z => |z.im| ≤ T)
  let hi := S.filter (fun z => ¬ |z.im| ≤ T)
  let M := ((x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) / h
  have hlo (z) (hz : z ∈ lo) : z ∈ S ∧ |z.im| ≤ T := mem_filter.mp hz
  have hhi (z) (hz : z ∈ hi) : z ∈ S ∧ T < |z.im| := by
    obtain ⟨hz', ht⟩ := mem_filter.mp hz
    exact ⟨hz', lt_of_not_ge ht⟩
  have hcountLo (t : ℝ) (ht : t ∈ Icc (2 : ℝ) T) :
      (∑ z ∈ lo, if |z.im| ≤ t then w z else 0) ≤
        A * t * Real.log (q * t) + B * Real.log (q * t) + C :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => by
      split_ifs <;> simp [hw z hz])).trans (hcount t ⟨ht.1, ht.2.trans hTb⟩)
  have hcountHi (t : ℝ) (ht : t ∈ Icc T b) :
      (∑ z ∈ hi, if |z.im| < t then w z else 0) ≤
        A * t * Real.log (q * t) + B * Real.log (q * t) + C := by
    calc
      _ ≤ ∑ z ∈ hi, if |z.im| ≤ t then w z else 0 := by
        apply sum_le_sum
        intro z hz
        by_cases hz' : |z.im| < t
        · simp [hz', hz'.le]
        · rw [ite_eq_right hz']
          split_ifs <;> simp [hw z (hhi z hz).1]
      _ ≤ ∑ z ∈ S, if |z.im| ≤ t then w z else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => by
          split_ifs <;> simp [hw z hz])
      _ ≤ _ := hcount t ⟨hT.trans ht.1, ht.2⟩
  have htHi : (∑ z ∈ hi, w z) ≤ A * b * Real.log (q * b) + B * Real.log (q * b) + C := by
    calc
      _ ≤ ∑ z ∈ S, w z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => hw z hz)
      _ = ∑ z ∈ S, if |z.im| ≤ b then w z else 0 := sum_congr rfl (fun z hz => by simp [hb z hz])
      _ ≤ _ := hcount b ⟨hT.trans hTb, le_rfl⟩
  have low := zero_reciprocal_le_of_count_from_two lo w hq hT (fun z hz => hw z (hlo z hz).1)
    (fun z hz => hre z (hlo z hz).1) (fun z hz => (hlo z hz).2) hcountLo
  have high := reciprocal_sq_le_of_count hi (fun z => |z.im|) w hq hqT (by linarith : 1 ≤ T) hTb hA hB
    (fun z hz => ⟨(hhi z hz).2.le, hb z (hhi z hz).1⟩) hcountHi htHi
  have hloTerm :
      ‖∑ z ∈ lo, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ ≤
        Real.sqrt (x + h) * lowZeroBudgetFromTwo q A B C T := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ lo, Real.sqrt (x + h) * (w z / ‖z‖) := sum_le_sum fun z hz =>
        norm_weighted_kernel_le_low hx hh (hw z (hlo z hz).1) (hre z (hlo z hz).1)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left low (Real.sqrt_nonneg _)
  have hhiTerm :
      ‖∑ z ∈ hi, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ ≤ M * highZeroBudget q A B C T := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ hi, M * (w z / |z.im| ^ 2) := sum_le_sum fun z hz =>
        norm_weighted_kernel_le_high hx hh (hw z (hhi z hz).1) (hre z (hhi z hz).1)
          (by linarith [hhi z hz] : (0 : ℝ) < |z.im|)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left high (by dsimp [M]; positivity)
  calc
    _ = ‖(∑ z ∈ lo, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z) +
        ∑ z ∈ hi, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z‖ := by
      rw [show (∑ z ∈ lo, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z) +
          ∑ z ∈ hi, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z =
          ∑ z ∈ S, (w z : ℂ) * GoldbachBMORLinearKernel.kernel x h z from sum_filter_add_sum_filter_not _ _ _]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hloTerm hhiTerm)

end

end GoldbachZeroSum



namespace GoldbachZeroSum

/-- Critical-line input retained as an explicit premise. -/
abbrev CriticalLineHypothesis := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

end GoldbachZeroSum

open Finset Set

namespace GoldbachZeroSum

/-- Normalize the conductor exactly as in the verified counting theorem. -/
noncomputable def zeroCountScale (q : ℕ) : ℝ :=
  (q:ℝ) / (2*Real.pi*Real.exp 1)

noncomputable def zeroCountConstant : ℝ :=
  6.5 + (0.35:ℝ)*Real.log (2*Real.pi*Real.exp 1)

/-- Transfer the verified community count to any finite family of actual
critical-strip zeros, retaining their analytic multiplicities. -/
theorem primitive_zero_count_upper {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0)
    {t : ℝ} (ht : 2 ≤ t) :
    (∑ z ∈ S, if |z.im| ≤ t then
      (analyticOrderNatAt χ.LFunction z : ℝ) else 0) ≤
      (1/Real.pi)*t*Real.log (zeroCountScale q*t) +
        (0.35:ℝ)*Real.log (zeroCountScale q*t) + zeroCountConstant := by
  classical
  obtain ⟨Z, hZ, hc⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ t ht
  have hsub : S.filter (fun z => |z.im| ≤ t) ⊆ Z := by
    intro z hz
    obtain ⟨hzS, hzt⟩ := mem_filter.mp hz
    exact (hZ z).mpr ⟨(hS z hzS).1, (hS z hzS).2.1, hzt, (hS z hzS).2.2⟩
  have hsum : (∑ z ∈ S, if |z.im| ≤ t then
      (analyticOrderNatAt χ.LFunction z : ℝ) else 0) ≤
      ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) := by
    rw [← sum_filter, Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hqt : 0 < (q:ℝ)*t := mul_pos
    (by exact_mod_cast NeZero.pos q) (by linarith)
  have hs : zeroCountScale q*t = (q:ℝ)*t/(2*Real.pi*Real.exp 1) := by
    unfold zeroCountScale
    ring
  have hu := (abs_le.mp hc).2
  calc
    _ ≤ ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) := hsum
    _ ≤ (1/Real.pi)*t*Real.log (zeroCountScale q*t) +
        (0.35:ℝ)*Real.log (zeroCountScale q*t) + zeroCountConstant := by
      -- `hs` only occurs in the goal; `hu` already spells the quotient out.
      -- Splitting the rewrites keeps `rw` from failing on `hu`.
      rw [hs] at ⊢
      rw [Real.log_div hqt.ne' (by positivity)] at hu ⊢
      unfold zeroCountConstant
      -- `nlinarith` cannot see through the cubic term t*(log qt - log 2*pi*e)/pi.
      -- Put it in the same syntactic shape on both sides so that `linarith`
      -- treats it as a single shared atom, then finish linearly.
      have hform : (1/Real.pi) * t *
            (Real.log (↑q * t) - Real.log (2 * Real.pi * Real.exp 1)) =
          t / Real.pi * (Real.log (↑q * t) - Real.log (2 * Real.pi * Real.exp 1)) := by ring
      rw [hform] at ⊢
      linarith

/-- The low-zero reciprocal budget now uses the proved counting theorem.
The only analytic premise here places these zeros on the critical line. -/
theorem primitive_zero_reciprocal_le (hGRH : GoldbachZeroSum.CriticalLineHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (S : Finset ℂ) (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0)
    {T : ℝ} (hT : 2 ≤ T) (hh : ∀ z ∈ S, |z.im| ≤ T) :
    (∑ z ∈ S, (analyticOrderNatAt χ.LFunction z : ℝ) / ‖z‖) ≤
      lowZeroBudgetFromTwo (zeroCountScale q) (1/Real.pi) 0.35 zeroCountConstant T := by
  apply zero_reciprocal_le_of_count_from_two S
    (fun z => (analyticOrderNatAt χ.LFunction z : ℝ))
    (by unfold zeroCountScale
        exact div_pos (by exact_mod_cast NeZero.pos q) (by positivity))
    hT (fun _ _ => by positivity)
    (fun z hz => hGRH q χ z (hS z hz).1 (hS z hz).2.1 (hS z hz).2.2) hh
  exact fun t ht => primitive_zero_count_upper χ hχ S hS ht.1

/-- Explicit smoothed zero-sum bound for every primitive character,
including conductor one. No unproved counting estimate is an input. -/
theorem primitive_smoothed_zero_norm_le (hGRH : GoldbachZeroSum.CriticalLineHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (S : Finset ℂ) (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0)
    {T b x h : ℝ} (hT : 2 ≤ T) (hscale : 1 ≤ zeroCountScale q*T) (hTb : T ≤ b) (hx : 0 < x) (hh : 0 < h)
    (hb : ∀ z ∈ S, |z.im| ≤ b) :
    ‖∑ z ∈ S, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) *
        GoldbachBMORLinearKernel.kernel x h z‖ ≤
      Real.sqrt (x+h)*lowZeroBudgetFromTwo (zeroCountScale q) (1/Real.pi) 0.35 zeroCountConstant T +
        (((x+h)^(3/2:ℝ)+x^(3/2:ℝ))/h)*highZeroBudget (zeroCountScale q) (1/Real.pi) 0.35 zeroCountConstant T := by
  have h := smoothed_zero_norm_le_of_count_from_two S
    (fun z => (analyticOrderNatAt χ.LFunction z : ℝ))
    (by unfold zeroCountScale
        exact div_pos (by exact_mod_cast NeZero.pos q) (by positivity))
    hT hscale
    hTb hx hh (by positivity) (by norm_num)
    (fun _ _ => by positivity)
    (fun z hz => hGRH q χ z (hS z hz).1 (hS z hz).2.1 (hS z hz).2.2) hb
    (fun t ht => primitive_zero_count_upper χ hχ S hS ht.1)
  simpa only [Complex.ofReal_natCast] using h

end GoldbachZeroSum

#print axioms GoldbachZeroSum.zero_reciprocal_le_of_count_from_two
#print axioms GoldbachZeroSum.primitive_zero_count_upper
#print axioms GoldbachZeroSum.primitive_zero_reciprocal_le
#print axioms GoldbachZeroSum.primitive_smoothed_zero_norm_le
