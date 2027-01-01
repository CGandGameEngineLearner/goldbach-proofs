import Conjectures.TriangleLogSaving.Mv04.SieveMajor
import Conjectures.TriangleLogSaving.Mv04.SieveMass

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour.Sieve
open Outer ErdosStraus.PrimeEstimates.Mertens

variable {n q p z r m : ℕ}

set_option maxRecDepth 8000 in
lemma reserve_index (a : ℕ) (hr : 128 ≤ r) :
    (1 + r^a*(10*r)*2 + 10*r)*4 ≤ r^(a+2) := by
  have h0 : 1 ≤ r := by omega
  have h1 : r ≤ r^(a+1) := le_self_pow₀ h0 (Nat.succ_ne_zero _)
  have h2 : r^a*(10*r)*2 = 20 * r^(a+1) := by rw [pow_succ]; ring
  have h3 : 128*r^(a+1) ≤ r^(a+2) := (Nat.mul_le_mul_right _ hr).trans_eq (pow_succ' r (a+1)).symm
  omega

def reserve (r : ℕ) := 2 * (radius r ^ (10*r))^2 * 2^(10*r)

set_option maxRecDepth 8000 in
lemma reserve_le (hn : 1 ≤ n) (hr : 128 ≤ r) (hl : (r:ℝ)^562 ≤ Real.log n) :
    reserve r ^ 4 ≤ n := by
  have hidx := reserve_index 560 hr
  rw [show (560:ℕ)+2=562 by decide] at hidx
  let k := (1 + r^560*(10*r)*2 + 10*r)*4
  have hk : (k:ℝ) ≤ Real.log n :=
    (show (k:ℝ) ≤ (r:ℝ)^562 by rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hidx).trans hl
  have hu : (2:ℝ)^k ≤ n := by
    apply (Real.log_le_log_iff (by positivity) (Nat.cast_pos.mpr hn)).mp
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith only [Real.log_two_lt_d9] : Real.log 2 ≤ 1)).trans hk
  have he : reserve r ^ 4 = 2^k := by
    unfold reserve radius k
    conv_rhs =>
      rw [pow_mul,pow_add,pow_add,pow_one,pow_mul (2:ℕ) (r^560*(10*r)) 2,
        pow_mul (2:ℕ) (r^560) (10*r)]
  rw [he]
  exact_mod_cast hu

lemma radius_small (hr : 1 ≤ r) (h : reserve r ^ 4 ≤ n) : radius r ^ 3 ≤ n := by
  have hz : 1 ≤ radius r := (show 1 ≤ 2 by decide).trans (radius_two hr)
  calc
    _ ≤ radius r ^ (10*r) := Nat.pow_le_pow_right hz (by omega)
    _ ≤ (radius r ^ (10*r))^2 := le_self_pow₀ (one_le_pow₀ hz) (by decide)
    _ ≤ reserve r := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^(10*r)))
    _ ≤ reserve r ^ 4 := le_self_pow₀ (show 0 < reserve r by unfold reserve radius; positivity) (by decide)
    _ ≤ n := h

lemma boundary_le (h : reserve r ^ 4 ≤ n) (hm : 1 ≤ m) (hmn : m^4 ≤ n^3) :
    2 * ((radius r ^ (10*r) : ℕ):ℝ)^2 ≤ (n:ℝ)/m / (2:ℝ)^(10*r) := by
  have hh : reserve r * m ≤ n := by
    apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (Nat.zero_le _)
    rw [mul_pow]
    exact (Nat.mul_le_mul h hmn).trans_eq (pow_succ' n 3).symm
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^(10*r)),
    le_div_iff₀ (by positivity : 0 < (m:ℝ))]
  unfold reserve at hh
  exact_mod_cast hh

lemma poly_room (a b : ℕ) (D : ℝ) (hD : 0 < D) :
    ∀ᶠ r : ℕ in atTop, D * ((r:ℝ)^a)^b ≤ (2:ℝ)^r := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (a*b) (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually_lt_const (by positivity : (0:ℝ) < D⁻¹)] with r hr
  have h2 : (r:ℝ)^(a*b) / (2:ℝ)^r < D⁻¹ := hr
  rw [div_lt_iff₀ (by positivity : 0 < (2:ℝ)^r),← div_eq_inv_mul,
    lt_div_iff₀' hD,pow_mul] at h2
  exact h2.le

set_option maxRecDepth 8000 in
lemma prime_growth :
    ∀ᶠ r : ℕ in atTop, ∀ S ⊆ primesUpTo (radius r),
      Real.exp (4 * ∑ p ∈ S, 1/(p:ℝ)) ≤ (2:ℝ)^r := by
  obtain ⟨C,_,hh⟩ := MvPairEight.prime_budget
  filter_upwards [eventually_ge_atTop 1,poly_room 560 4 (Real.exp (4*C))
    (Real.exp_pos _)] with r hr hb
  intro S hS
  have hz := radius_two hr
  have hl : 0 < Real.log (radius r) := Real.log_pos
    (by exact_mod_cast (show 1 < radius r by omega))
  have h1 := exp_bound 4 4 hl (hh _ hz S hS) (by norm_num)
  exact h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
    (radius_log r).2 4) (Real.exp_pos _).le).trans hb)

lemma error_reduce {N E : ℝ} (hr : 2 ≤ r) (hn : 0 ≤ N) (he : E ≤ (2:ℝ)^r) :
    2*N*(E/2^(10*r)) + N/2^(10*r) ≤ N/2^(8*r) := by
  have h2 : (4:ℝ) ≤ 2^r := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
  have h3 : 2*E + 1 ≤ ((2:ℝ)^r)^2 := by nlinarith
  have hh : (2:ℝ)^(10*r) = 2^(8*r) * ((2:ℝ)^r)^2 := by
    rw [← pow_mul,← pow_add,show 8*r+r*2=10*r by omega]
  calc
    _ = N*(2*E+1)/2^(10*r) := by ring
    _ ≤ N*((2:ℝ)^r)^2/2^(10*r) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 hn) (by positivity)
    _ = _ := by rw [hh]; field_simp

end MVFour.Sieve
