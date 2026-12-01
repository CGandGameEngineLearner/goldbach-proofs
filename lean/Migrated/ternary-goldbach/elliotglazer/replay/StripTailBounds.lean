import TailBudget
import RectPrincipal

open Real Finset TernaryGoldbach.Explicit
noncomputable section
namespace GoldbachEnergy.StripTail

theorem exp_integer_lower (k : ℕ) : (2.7:ℝ)^k ≤ Real.exp k := by
  rw [show (k:ℝ)=(k:ℝ)*1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) k

theorem height {N : ℝ} (hn : 0<N) (hl : 52≤Real.log N) (hu : Real.log N≤56) :
    10^20 ≤ N ∧ N ≤ 21*10^23 := by
  have l := Real.exp_le_exp.mpr hl
  have h := Real.exp_le_exp.mpr hu
  rw [Real.exp_log hn] at l h
  constructor
  · exact (show (10:ℝ)^20 ≤ 2.7^52 by norm_num).trans ((exp_integer_lower 52).trans l)
  · rw [show (56:ℝ)=(56:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul] at h
    exact h.trans ((pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 56).trans (by norm_num))

theorem product {N δ : ℝ} {q : ℕ} (hN : 0<N) (hl : 52≤Real.log N) (hu : Real.log N≤56)
    (hq : 0<q) (hqM : (q:ℝ) ≤ minorOrder N) (hd : |δ| ≤ N/(minorOrder N*q)) :
    4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ 2000000000000000 := by
  let L := Real.log N
  have h0 : 0<L := by dsimp [L]; linarith
  have hheight := height hN hl hu
  have ord : minorOrder N=4900*L^4 := by simp [minorOrder,not_lt.mpr hheight.1,L]
  have low : (52:ℝ)^4 ≤ L^4 := pow_le_pow_left₀ (by norm_num) hl 4
  have high : L^4 ≤ (56:ℝ)^4 := pow_le_pow_left₀ h0.le hu 4
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  rw [ord] at hqM hd
  have qmax : (q:ℝ) ≤ 50000000000 := by nlinarith only [hqM,high]
  have prod := (le_div_iff₀ (by positivity)).mp hd
  have pos : 0 ≤ (q:ℝ)*|δ| := mul_nonneg qpos.le (abs_nonneg _)
  have qd : (q:ℝ)*|δ| ≤ 60000000000000 := by
    nlinarith only [prod,hheight.2,mul_le_mul_of_nonneg_right low pos]
  rw [abs_of_nonneg (by positivity : 0 ≤ 8+‖twistRate δ‖)]
  nlinarith only [qmax,qd,mul_le_mul_of_nonneg_left (twist_norm_bounds δ).2 qpos.le]

theorem log_product {q d : ℕ} [NeZero d] (hd : d ≤ q) {Y : ℝ}
    (hp : 4*(q:ℝ)*(|Y|+22) ≤ 2000000000000000) : Real.log (BP d Y/0.355) ≤ 396 := by
  have h := product_log_BP hd (by norm_num) hp
  have k : Real.log (2000000000000000:ℝ) ≤ 36 := (Real.log_le_iff_le_exp (by norm_num)).mpr
    ((show (2000000000000000:ℝ) ≤ 2.7^36 by norm_num).trans (exp_integer_lower 36))
  linarith only [h,k]

#print axioms product
#print axioms log_product
end GoldbachEnergy.StripTail
