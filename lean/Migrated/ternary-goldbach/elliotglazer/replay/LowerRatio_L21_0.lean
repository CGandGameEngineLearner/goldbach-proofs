import Budget
import LowerRatio_L20_0
open Real
namespace GoldbachEnergy
namespace LowerDenominators

end LowerDenominators
theorem lower_principal_ratio {N : ℝ} (hn : 2*10^19 ≤ N) (q : ℕ)
    (hq : 1.1*(Real.log N)^2 < q) : Real.log N/(q.totient:ℝ) < 0.096 := by
  have hn0 : 0 < N := lt_of_lt_of_le (by norm_num) hn
  have hL : 44 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hn0).mpr
    calc Real.exp 44 = Real.exp 1^44 := by rw [← Real.exp_nat_mul]; norm_num
         _ ≤ (2.7182818286:ℝ)^44 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le _
         _ ≤ 2*10^19 := by norm_num
         _ ≤ _ := hn
  have hqi : 2100 ≤ q := by
    by_contra! hc
    have h' : (q:ℝ) ≤ 2099 := by exact_mod_cast (show q ≤ 2099 by omega)
    nlinarith [sq_nonneg (Real.log N-44)]
  have hφ : (99:ℝ)*q < (q.totient:ℝ)^2 := by exact_mod_cast LowerDenominators.lower_phi_ratio q hqi
  have hf : (0:ℝ)<q.totient := by exact_mod_cast (Nat.totient_pos.mpr (show 0<q by omega))
  rw [div_lt_iff₀ hf]
  by_contra! hu
  have hs := sq_le_sq' (show -(Real.log N) ≤ 0.096*(q.totient:ℝ) by linarith) hu
  nlinarith

end GoldbachEnergy