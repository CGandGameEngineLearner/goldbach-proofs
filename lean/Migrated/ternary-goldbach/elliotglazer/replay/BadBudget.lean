import RationalArcs
import BadPrimes

open Real
noncomputable section
namespace GoldbachEnergy

/-- The complete discarded non-coprime contribution, including its amplification
by the character expansion, consumes at most one millionth of N/log N. -/
theorem bad_budget {N : ℝ} (hn : 10^20 ≤ N) (q : ℕ) (hq : 0<q)
    (hmax : (q:ℝ) ≤ approximationOrder N) :
    (1+Real.sqrt q)*((Real.log q/Real.log 2)*(1+Real.log N)) ≤ 0.000001*N/Real.log N := by
  let L := Real.log N
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hL : 46 ≤ L := LeanLab.Zinoviev1997.log_1e20_ge.trans (Real.log_le_log (by norm_num) hn)
  have hLp : 0<L := by linarith
  have he := Real.pow_div_factorial_le_exp L hLp.le 32
  rw [show Real.exp L=N from Real.exp_log hn0] at he
  have hlarge : 1000000000*L^5 ≤ N := by
    have h27 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤46) hL 27
    have hfac : (1000000000:ℝ)*(32:ℕ).factorial ≤ L^27 :=
      le_trans (by norm_num [Nat.factorial]) h27
    apply le_trans _ he
    rw [le_div_iff₀ (by positivity)]
    calc _ = ((1000000000:ℝ)*(32:ℕ).factorial)*L^5 := by ring
         _ ≤ L^27*L^5 := mul_le_mul_of_nonneg_right hfac (by positivity)
         _ = _ := by ring
  change (q:ℝ) ≤ 4900*L^4 at hmax
  have hqN : (q:ℝ)≤N := hmax.trans (le_trans (by
    rw [show 1000000000*L^5 = (1000000000*L)*L^4 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hlarge)
  have hlogq : Real.log q ≤ L := Real.log_le_log (by exact_mod_cast hq) hqN
  have hs : Real.sqrt q ≤ 70*L^2 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hmax]⟩
  have hL1 : 1≤L := by linarith
  have hs' : 1+Real.sqrt q ≤ 71*L^2 := by nlinarith [(one_le_pow₀ hL1 : 1 ≤ L^2)]
  have hq' : Real.log q/Real.log 2 ≤ 2*L := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have h2 : (1:ℝ) ≤ 2*Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_right h2 hLp.le]
  change _ ≤ 0.000001*N/L
  apply (le_div_iff₀ hLp).mpr
  calc _ ≤ (71*L^2)*((2*L)*(2*L))*L := by
           have h1 : 1+Real.log N ≤ 2*L := by change 1+L ≤ 2*L; linarith
           gcongr
       _ ≤ 0.000001*N := by
           calc _ = 284*L^5 := by ring
                _ ≤ 1000*L^5 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hLp.le _)
                _ ≤ 0.000001*N := by linarith only [hlarge]

#print axioms bad_budget
end GoldbachEnergy
