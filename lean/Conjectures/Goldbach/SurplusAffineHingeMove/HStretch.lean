import Conjectures.Goldbach.SurplusAffineHingeMove.HFourier
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/- Rescaling on the real line. The support of a high-rank hinge is contained
   in [0,1]. The factor 8 gives space for both translated copies inside [0,1]
   after rescaling. In particular their Fourier coefficients have no endpoint term. -/
namespace NianAffineMove.Frame
noncomputable section
open Finset ArithmeticFunction

lemma high_two {w : ℕ} (hw : 3 ≤ w.primeFactors.card) : 2 ≤ w := by
  by_contra! hl
  have h : w = 0 ∨ w = 1 := by omega
  rcases h with rfl|rfl <;> simp at hw

lemma reflect {N w : ℕ} (hw : 3 ≤ w.primeFactors.card) (z : ℝ) :
    G N w z = H N w z := by
  have hw2 := high_two hw
  have hn : w ≠ 1 := by omega
  have hsf : ¬IsPrimePow w := by
    rw [isPrimePow_iff_card_primeFactors_eq_one]
    omega
  have hμ : (∑ d ∈ w.divisors, (moebius d : ℝ)) = 0 := by
    rw [← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta]
    simp [hn]
  have hΛ := sum_moebius_mul_log_eq (n:=w)
  rw [vonMangoldt_apply,ite_eq_right hsf,neg_zero] at hΛ
  simp only [log_apply] at hΛ
  have h₁ : (∑ d ∈ w.divisors, (moebius d : ℝ) * u N d) = 0 := by
    unfold u
    simp_rw [← mul_div_assoc]
    rw [← sum_div, hΛ,zero_div]
  apply sub_eq_zero.mp
  unfold G H
  rw [← sum_sub_distrib]
  have hpt (d : ℕ) :
      (moebius d:ℝ)*max 0 (u N d-z) - (moebius d:ℝ)*max 0 (z-u N d) =
      (moebius d:ℝ)*u N d - (moebius d:ℝ)*z := by
    rcases le_total z (u N d) with h|h
    · rw [max_eq_right (by linarith : 0 ≤ u N d-z),max_eq_left (by linarith : z-u N d ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : u N d-z ≤ 0),max_eq_right (by linarith : 0 ≤ z-u N d)]
      ring
  simp_rw [hpt]
  rw [sum_sub_distrib,← sum_mul,h₁,hμ,zero_mul,sub_zero]

lemma scale_log (N d : ℕ) : u (N^8) d = u N d/8 := by
  unfold u
  rw [Nat.cast_pow,Real.log_pow]
  norm_num
  ring

lemma left_zero (Q w : ℕ) {x : ℝ} (hx : x ≤ 0) : H Q w x = 0 := by
  unfold H
  refine sum_eq_zero fun d _ => ?_
  have hd : 0 ≤ u Q d := div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  rw [max_eq_left (sub_nonpos.mpr (hx.trans hd)),mul_zero]

lemma right_zero {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {x : ℝ} (hx : 1/8 ≤ x) : H (N^8) w x = 0 := by
  rw [← reflect hw]
  unfold G
  refine sum_eq_zero fun d hd => ?_
  have hl : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hdN := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1).trans hwN
  have hle := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
    (Nat.cast_le.mpr hdN : (d:ℝ) ≤ N)
  have hu : u N d ≤ 1 := (div_le_one hl).mpr hle
  rw [scale_log,max_eq_left (by linarith : u N d/8-x≤0),mul_zero]

def center (h : ℝ) := (4-h)/8

def copy (Q w : ℕ) (h : ℝ) (x : ℝ) := H Q w (x-center h)

def profile (Q w : ℕ) (b : Bool) (h x : ℝ) :=
  if b then copy Q w 0 x - copy Q w h x else copy Q w 0 x

lemma cont_copy (Q w : ℕ) (h : ℝ) : Continuous (copy Q w h) :=
  (Dfun_continuous _ _).comp (continuous_id.sub continuous_const)

lemma cont_profile (Q w : ℕ) (b : Bool) (h : ℝ) : Continuous (profile Q w b h) := by
  cases b
  · exact cont_copy .. 
  · exact (cont_copy ..).sub (cont_copy ..)

lemma pull {N w : ℕ} (hw : 3 ≤ w.primeFactors.card) (h x : ℝ) :
    G N w (8*x + (-4) + h) = 8 * copy (N^8) w h x := by
  rw [reflect hw]
  unfold copy H
  rw [Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [scale_log, mul_left_comm (8:ℝ),mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  unfold center
  ring_nf

lemma pull_integral {N w : ℕ} (hw : 3 ≤ w.primeFactors.card) (b : Bool) (h : ℝ) :
    (∫ t in (-4:ℝ)..4, swing b h (G N w) t) =
      64 * ∫ x in (0:ℝ)..1, |profile (N^8) w b h x| := by
  have he := intervalIntegral.smul_integral_comp_mul_add
    (a:=(0:ℝ)) (b:=1) (swing b h (G N w)) (8:ℝ) (-4)
  rw [smul_eq_mul] at he
  rw [show (8:ℝ)*0+(-4) = -4 by norm_num, show (8:ℝ)*1+(-4) = 4 by norm_num] at he
  have hpt (x : ℝ) :
      swing b h (G N w) (8*x + (-4)) = 8 * |profile (N^8) w b h x| := by
    have h0 := pull (N:=N) hw 0 x
    rw [add_zero] at h0
    cases b
    · simp only [swing,profile,Bool.false_eq_true,ite_false,h0,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    · simp only [swing,profile,ite_true,h0,pull hw,←mul_sub,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<8)]
  have ht : (∫ t in (-4:ℝ)..4, swing b h (G N w) t) =
      8 * ∫ x in (0:ℝ)..1, swing b h (G N w) (8*x+(-4)) := he.symm
  simp_rw [ht,hpt]
  rw [intervalIntegral.integral_const_mul]
  ring

end
end NianAffineMove.Frame
