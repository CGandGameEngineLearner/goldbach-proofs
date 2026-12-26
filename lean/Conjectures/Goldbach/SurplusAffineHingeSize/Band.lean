import Conjectures.Goldbach.SurplusAffineHingeSize.Spectrum
import Conjectures.Goldbach.SurplusAffineHingeSize.EnergyCore

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

def lx (N p : ℕ) := Real.log p / Real.log N
def wt (e : Finset ℕ) := ∏ p ∈ e, v p
def size (N T : ℕ) (e : Finset ℕ) :=
  Real.sqrt (∑ m ∈ Ico T (2*T), ‖coeff m (lx N) e‖^2)

lemma wt_nonneg {N : ℕ} {e : Finset ℕ} (he : e ⊆ Nat.primesLE N) :
    0 ≤ wt e := prod_nonneg fun p hp => (Energy.v_pos (Nat.mem_primesLE.mp (he hp)).2).le

/- The trigonometric reduction follows
   AlpogeAquilaIntegratedHingeHighRankTail.Parseval. -/
set_option maxHeartbeats 2500000 in
private lemma norm_one_sub_exp_neg_two_pi_I_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(2 : ℂ) * (Real.pi : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
      4 * (Real.sin (Real.pi * θ)) ^ 2 := by
  have heq : -(2 : ℂ) * (Real.pi : ℂ) * (θ : ℂ) * Complex.I =
      ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add,
    Real.cos_neg, Real.sin_neg, zero_sub, neg_neg]
  have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.pi * θ)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
    have harg : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
    rw [harg] at h2
    linarith
  have hsc2 := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  nlinarith


set_option maxHeartbeats 2500000 in
lemma phase_sq (m N p : ℕ) :
    ‖1 - wave m (-lx N p)‖^2 =
      4*(Real.sin (Real.pi * m * Real.log p / Real.log ((N^4 : ℕ):ℝ)))^2 := by
  have he : wave m (-lx N p) =
      Complex.exp (-(2:ℂ) * Real.pi * ((m * Real.log p / Real.log ((N^4 : ℕ):ℝ) : ℝ) : ℂ) *
        Complex.I) := by
    unfold wave lx
    rw [Nat.cast_pow, Real.log_pow]
    congr 1
    push_cast
    ring
  rw [he,norm_one_sub_exp_neg_two_pi_I_sq]
  ring_nf

set_option maxHeartbeats 2500000 in
lemma amp_bound (m : ℕ) : ‖amp m‖ ≤ 16 / (m:ℝ)^2 := by
  have hu : ‖1 - 3 * wave m (-1) + 3 * wave m (-2) - wave m (-3)‖ ≤ 8 := by
    apply le_trans (norm_sub_le _ _)
    apply le_trans (add_le_add_left (norm_add_le _ _) _)
    apply le_trans (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _)
    norm_num [norm_mul,wave_norm]
  rw [amp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_div,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  have hpi : 1 ≤ Real.pi^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  refine (mul_le_mul (div_le_div_of_nonneg_right (div_le_self (by norm_num) hpi)
    (sq_nonneg _)) hu (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

def sqpart (M T : ℕ) (e : Finset ℕ) :=
  ∑ m ∈ Ico T (2*T),
    (∏ p ∈ e, 4*(Real.sin (Real.pi*m*Real.log p/Real.log M))^2)/(m:ℝ)^4

set_option maxHeartbeats 2500000 in
lemma size_le (N T : ℕ) (e : Finset ℕ) :
    size N T e ≤ 16 * Real.sqrt (sqpart (N^4) T e) := by
  have hn : 0 ≤ sqpart (N^4) T e :=
    sum_nonneg fun m _ => div_nonneg (prod_nonneg fun p _ => by positivity) (by positivity)
  rw [size,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hn,sqpart,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [coeff,norm_mul,mul_pow,norm_prod,← Finset.prod_pow]
  simp_rw [phase_sq]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (amp_bound m) 2) (prod_nonneg fun p _ => by positivity)) ?_
  exact le_of_eq (by ring)
end SASH
