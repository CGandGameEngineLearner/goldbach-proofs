module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace EHP

/-- The integer exponents 92 and 33 suffice after raising the
contraction factor to the power 256. -/
theorem large_slice_contraction (n k M : ℕ) (hn : 256≤n)
    (hk : 256*k≤33*n) (hM : 9*n≤25*M) :
    (20/29:ℝ)^M*(5/2:ℝ)^k < 1/20 := by
  have hM' : 92*n≤M*256 := by omega
  have hq := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤20/29)
    (by norm_num : (20/29:ℝ)≤1) hM'
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤5/2)
    (show k*256≤33*n by omega)
  have hcert : (20/29:ℝ)^92*(5/2:ℝ)^33 < 1/20 := by norm_num
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 256≠0)).mp
  calc
    _ = (20/29:ℝ)^(M*256)*(5/2:ℝ)^(k*256) := by rw [mul_pow,←pow_mul,←pow_mul]
    _ ≤ (20/29:ℝ)^(92*n)*(5/2:ℝ)^(33*n) :=
      mul_le_mul hq ht (by positivity) (by positivity)
    _ = ((20/29:ℝ)^92*(5/2:ℝ)^33)^n := by rw [mul_pow,←pow_mul,←pow_mul]
    _ < (1/20:ℝ)^n := (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
      (by omega : n≠0)).mpr hcert
    _ ≤ (1/20:ℝ)^256 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

theorem large_slice_growth_contraction (n k : ℕ) (hk : 256*k≤33*n) :
    (23/48:ℝ)^n*(243/20:ℝ)^k ≤ ((19/20:ℝ)*(3/4:ℝ))^n := by
  let q : ℝ := 115/171
  let t : ℝ := 243/20
  have hq0 : 0≤q := by norm_num [q]
  have ht0 : 0≤t := by norm_num [t]
  have hc : q^256*t^33≤1 := by norm_num [q,t]
  have ht := pow_le_pow_right₀ (by norm_num [t] : 1≤t) (show k*256≤33*n by omega)
  have hprod : q^n*t^k≤1 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 256≠0)).mp
    rw [one_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n 256]
    calc
      _≤q^(256*n)*t^(33*n) := mul_le_mul_of_nonneg_left ht (by positivity)
      _=(q^256*t^33)^n := by rw [mul_pow,←pow_mul,←pow_mul]
      _≤1 := pow_le_one₀ (by positivity) hc
  have he : (23/48:ℝ)=((19/20:ℝ)*(3/4))*q := by norm_num [q]
  rw [he,mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hprod

theorem large_low_part_scalar_bound (n k : ℕ) (hn : 256≤n) (hk : 256*k≤33*n) :
    (36864000:ℝ)*k*(23/48:ℝ)^n*(243/20:ℝ)^k <
      (n:ℝ)*(19/20:ℝ)^(n-1)*Real.exp (-(46/5:ℝ))/4 := by
  have hg := large_slice_growth_contraction n k hk
  have hk' : (k:ℝ)≤n := by exact_mod_cast (by omega : k≤n)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hE : Real.exp (46/5:ℝ)<(3:ℝ)^10 := by
    calc
      _ < Real.exp (10:ℝ) := Real.exp_lt_exp.mpr (by norm_num)
      _ = (Real.exp 1)^10 := by simp
      _ < _ := (pow_lt_pow_iff_left₀ (Real.exp_pos 1).le (by norm_num) (by decide : 10≠0)).mpr
        (Real.exp_one_lt_d9.trans (by norm_num))
  have hcoeff : (36864000:ℝ)*(3/4:ℝ)^n < Real.exp (-(46/5:ℝ))/4 := by
    calc
      _ ≤ (36864000:ℝ)*(3/4:ℝ)^256 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
      _ < (1/(3:ℝ)^10)/4 := by norm_num
      _ ≤ _ := by
        rw [Real.exp_neg,← one_div]
        gcongr
  have hr := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤19/20)
    (by norm_num : (19/20:ℝ)≤1) (Nat.sub_le n 1)
  calc
    _ = (36864000*(k:ℝ))*((23/48:ℝ)^n*(243/20:ℝ)^k) := by ring
    _ ≤ (36864000*(n:ℝ))*(((19/20:ℝ)*(3/4:ℝ))^n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk' (by norm_num)) hg (by positivity) (by positivity)
    _ = ((n:ℝ)*(19/20:ℝ)^n)*(36864000*(3/4:ℝ)^n) := by rw [mul_pow]; ring
    _ < ((n:ℝ)*(19/20:ℝ)^n)*(Real.exp (-(46/5:ℝ))/4) :=
      mul_lt_mul_of_pos_left hcoeff (by positivity)
    _ ≤ ((n:ℝ)*(19/20:ℝ)^(n-1))*(Real.exp (-(46/5:ℝ))/4) := by gcongr
    _ = _ := by ring

/-- The remaining bound on the critical values is geometric in the degree. -/
theorem large_critical_value_radius (n : ℕ) (hn : 256≤n) :
    (500+(n:ℝ)/4)*(19/20:ℝ)^n < 1/4 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hnR : (256:ℝ)≤n := by exact_mod_cast hn
    have hdec : (500+((n:ℝ)+1)/4)*(19/20:ℝ)≤500+(n:ℝ)/4 := by linarith
    calc
      _ = ((500+((n:ℝ)+1)/4)*(19/20:ℝ))*(19/20:ℝ)^n := by
        rw [Nat.cast_succ,pow_succ]; ring
      _ ≤ (500+(n:ℝ)/4)*(19/20:ℝ)^n := mul_le_mul_of_nonneg_right hdec (by positivity)
      _ < _ := ih

end EHP
