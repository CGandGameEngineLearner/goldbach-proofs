import Conjectures.OddPerfect.UpwardOrderUnconditional.AbcRadical
import Conjectures.OddPerfect.UpwardOrderUnconditional.MDArithmetic

namespace UpwardOrder.Abc
open OAI.NumberTheory.ABC.Effective Polynomial
noncomputable section

theorem phi_dvd {x : ℕ} (hx : 1 < x) (d : ℕ) : MD.phiVal d x ∣ x^d - 1 := by
  have h := map_dvd (evalRingHom (x : ℤ)) (cyclotomic.dvd_X_pow_sub_one d ℤ)
  simp only [coe_evalRingHom,eval_sub,eval_pow,eval_X,eval_one] at h
  have e : (x : ℤ)^d - 1 = ((x^d - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < x)),Nat.cast_pow,Nat.cast_one]
  rw [e] at h
  exact Int.natAbs_dvd_natAbs.mpr h

theorem divisor_loss (abc : EffectiveAbc) {x d F : ℕ} (hx : 1 < x) (hd : 0 < d)
    (hf : F ∣ MD.phiVal d x) {δ : ℝ} (hδ : 0 < δ) :
    L F - L (R F) ≤ L (cutoff δ) + (1 + d*δ)*L x := by
  obtain ⟨m,hm⟩ := hf.trans (phi_dvd hx d)
  have h1 := one_lt_pow₀ hx hd.ne'
  exact power_loss abc hx hd (m := m) (by omega) hδ

theorem phi_lower {x d : ℕ} (hx : 1 < x) (hd : 1 < d) :
    (d.totient : ℝ) * (L x - L 2) ≤ L (MD.phiVal d x) := by
  have h := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hd hx.ne'
  have hp : 0 < x-1 := by omega
  have ht := lmono (pow_pos hp d.totient) h.le
  rw [lpow] at ht
  have hl := lmono (by omega : 0 < x) (by omega : x ≤ 2*(x-1))
  rw [lmul (by decide) hp] at hl
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : L x - L 2 ≤ L (x-1))
    (by positivity)) ht

theorem log_cyclotomic (abc : EffectiveAbc) {x d : ℕ} (hx : 1 < x) (hd : 1 < d)
    {ε : ℝ} (he : 0 < ε) :
    ((d.totient : ℝ) - 1 - ε)*L x ≤
      L (R (MD.phiVal d x)) + L (cutoff (ε/d)) + d.totient * L 2 := by
  have hdp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs := divisor_loss abc hx (by omega : 0 < d) dvd_rfl (div_pos he hdp)
  rw [mul_div_cancel₀ _ hdp.ne'] at hs
  linarith [phi_lower hx hd]

theorem cyclotomic_radical (abc : EffectiveAbc) {x d : ℕ} (hx : 1 < x) (hd : 1 < d)
    {ε : ℝ} (he : 0 < ε) :
    (x:ℝ) ^ ((d.totient:ℝ) - 1 - ε) ≤
      (R (MD.phiVal d x) : ℝ) * cutoff (ε/d) * (2:ℝ)^d.totient := by
  have ht : 0 < cutoff (ε/d) := pow_pos (by decide : 0 < 3) _
  have hr := rpos (MD.phiVal d x)
  have hxp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow hxp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  simpa only [L,Nat.cast_ofNat] using log_cyclotomic abc hx hd he

theorem cubic_radical (abc : EffectiveAbc) {x : ℕ} (hx : 1 < x)
    {ε : ℝ} (he : 0 < ε) :
    (x:ℝ) ^ (1-ε) ≤ (R (MD.cubic x) : ℝ) * cutoff (ε/3) * 4 := by
  have h := cyclotomic_radical abc hx (by decide : 1 < 3) he
  rw [MD.phi_three, show Nat.totient 3 = 2 by decide] at h
  norm_num at h
  exact h

theorem fifth_radical (abc : EffectiveAbc) {x : ℕ} (hx : 1 < x)
    {ε : ℝ} (he : 0 < ε) :
    (x:ℝ) ^ (3-ε) ≤ (R (MD.phiVal 5 x) : ℝ) * cutoff (ε/5) * 16 := by
  have h := cyclotomic_radical abc hx (by decide : 1 < 5) he
  rw [show Nat.totient 5 = 4 by decide] at h
  norm_num at h
  exact h

#print axioms phi_dvd
#print axioms divisor_loss
#print axioms phi_lower
#print axioms log_cyclotomic
#print axioms cyclotomic_radical
#print axioms cubic_radical
#print axioms fifth_radical
end
end UpwardOrder.Abc
