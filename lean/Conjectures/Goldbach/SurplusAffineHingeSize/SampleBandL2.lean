import Conjectures.Goldbach.SurplusAffineHingeSize.Wave

/-! Fourier orthogonality on an arbitrary full period and the derivative of a band. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace SASH
namespace BandWave

def rate (m : ℕ) : ℂ := (((Real.pi/2)*(m:ℝ) : ℝ):ℂ) * Complex.I

set_option maxHeartbeats 2500000 in
lemma wave_eq (m : ℕ) (t : ℝ) : wave m t = Complex.exp (rate m * t) := by
  unfold wave rate
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2500000 in
lemma wave_period (m : ℕ) (z : ℝ) : wave m (z+2) = wave m (z-2) := by
  have hw : wave m 4 = 1 := by
    unfold wave
    convert Complex.exp_nat_mul_two_pi_mul_I m using 2
    push_cast
    ring
  rw [show z+2 = z-2+4 by ring,wave_add,hw,mul_one]

set_option maxHeartbeats 2500000 in
lemma cross (m n : ℕ) (t : ℝ) :
    wave m t * conj (wave n t) = Complex.exp ((rate m - rate n) * t) := by
  rw [wave_eq,wave_eq,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [rate,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

set_option maxHeartbeats 2500000 in
lemma rate_ne {m n : ℕ} (h : m ≠ n) : rate m - rate n ≠ 0 := by
  unfold rate
  rw [← sub_mul, ← Complex.ofReal_sub, ← mul_sub]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity)
    (sub_ne_zero.mpr (by exact_mod_cast h)))) Complex.I_ne_zero

lemma wave_cont (m : ℕ) : Continuous (wave m) := by
  unfold wave
  fun_prop

lemma diagonal (x : ℂ) : x * conj x = ((‖x‖^2 : ℝ):ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 2500000 in
lemma wave_orthogonal (z : ℝ) (m n : ℕ) :
    (∫ t in (z-2)..(z+2), wave m t * conj (wave n t)) = if m = n then 4 else 0 := by
  by_cases h : m = n
  · subst n
    simp_rw [diagonal,wave_norm]
    rw [intervalIntegral.integral_const]
    simp only [one_pow, Complex.ofReal_one, ↓reduceIte, Complex.real_smul]
    push_cast
    ring
  simp_rw [cross]
  rw [integral_exp_mul_complex (rate_ne h),← cross,← cross,
    wave_period m z,wave_period n z,sub_self,zero_div,ite_eq_right h]

set_option maxHeartbeats 2500000 in
lemma pair (z : ℝ) (c : ℕ → ℂ) (m n : ℕ) :
    (∫ t in (z-2)..(z+2), (c m * wave m t) * conj (c n * wave n t)) =
      if m = n then (4:ℂ) * ((‖c m‖^2:ℝ):ℂ) else 0 := by
  simp_rw [map_mul, mul_mul_mul_comm (c m) (wave m _) (conj (c n)) _]
  rw [intervalIntegral.integral_const_mul,wave_orthogonal]
  by_cases h : m = n
  · subst n
    simp only [↓reduceIte,diagonal]
    ring
  · simp [h]

end BandWave
open BandWave

set_option maxHeartbeats 2500000 in
theorem wave_L2 (s : Finset ℕ) (c : ℕ → ℂ) (z : ℝ) :
    (∫ t in (z-2)..(z+2), ‖∑ m ∈ s, c m * wave m t‖^2) =
      4 * ∑ m ∈ s, ‖c m‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [← diagonal,map_sum,sum_mul,mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    apply sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finsetSum]
    · simp only [pair]; simp [hm]
    · intro n _
      exact Continuous.intervalIntegrable (by
        have := wave_cont m
        have hn := wave_cont n
        fun_prop) _ _
  · intro m _
    exact Continuous.intervalIntegrable (by
      have hc := wave_cont
      fun_prop) _ _

end SASH

namespace SASH.BandWave

lemma wave_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (wave m) (rate m * wave m t) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp).const_mul (rate m)).cexp
  simpa only [Complex.ofReal_one,mul_one,← wave_eq,mul_comm (wave m t)] using h

set_option maxHeartbeats 2500000 in
lemma band_deriv (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (fun u => ∑ m ∈ s, c m * wave m u)
      (∑ m ∈ s, c m * rate m * wave m t) t := by
  apply HasDerivAt.fun_sum
  intro m _
  rw [mul_assoc]
  exact (wave_deriv m t).const_mul (c m)

lemma band_cont (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t => ∑ m ∈ s, c m * wave m t) :=
  continuous_finsetSum _ (fun m _ => continuous_const.mul (wave_cont m))

set_option maxHeartbeats 2500000 in
lemma rate_norm {m T : ℕ} (hm : m ∈ Ico T (2*T)) : ‖rate m‖ ≤ 4*(T:ℝ) := by
  unfold rate
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have h : (m:ℝ) ≤ 2*(T:ℝ) := by exact_mod_cast (mem_Ico.mp hm).2.le
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg m)]

end SASH.BandWave
