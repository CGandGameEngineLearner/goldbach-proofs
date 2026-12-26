import Conjectures.Goldbach.BwShortPrimeGrhApprox.Twists
import New.Main

-- Twist
noncomputable section
/-!
SPDX-License-Identifier: Apache-2.0
Adapt the prime-power removal in BwShortPrimeGrhApprox.Twists by the
Goldbach-Proofs contributors to characters vanishing at nonunits.
-/


namespace DM.Twist
open BWA Tw FrontierTwist Finset ArithmeticFunction

lemma gr : GR := by
  intro Q _ χ s hp hq he
  exact New.zeros_on_line New.grh Q χ s hp hq he

variable {Q X d : ℕ} {Y t : ℝ}

def primes (χ : DirichletCharacter ℂ Q) (t : ℝ) (X : ℕ) :=
  ∑ m ∈ Icc 1 X, (w m:ℂ) * χ (m : ZMod Q) * phase t m

lemma discrepancy (hX : 1 ≤ X) (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    ‖primes χ t X - mv (fun m => χ (m:ZMod Q)) X t‖ ≤
      2 * Real.sqrt X * Real.log X := by
  have hi : Icc 1 X = Ioc 0 X := by ext; simp; omega
  have h0 : vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
  unfold mv primes
  rw [Nat.range_eq_Icc_zero_sub_one _ (by omega), Nat.add_sub_cancel,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le X), h0, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_add, hi, ← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_ (Chebyshev.psi_sub_theta_le
    (by exact_mod_cast hX : 1 ≤ (X:ℝ))))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  apply sum_le_sum
  intro m hm
  by_cases hp : Nat.Prime m
  · simp [w, hp, vonMangoldt_apply_prime hp,mul_comm (χ (m:ZMod Q))]
  · simp only [w,ite_eq_right hp,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,
      norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,
      ite_eq_left hp]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)

def cost : ℝ := 4 + 98 * primTwistedConst

lemma cost_pos : 1 ≤ cost := by unfold cost; linarith [primTwistedConst_pos]

lemma est [NeZero Q] (hY : 16 ≤ Y) (hQ : (Q:ℝ) ≤ Y) (hX : 1 ≤ X)
    (hx : (X:ℝ) ≤ Y) (ht : |t| ≤ 64 * Y) (χ : DirichletCharacter ℂ Q) :
    ‖primes χ t X - (if χ = 1 then mainTw X t else 0)‖ ≤
      cost * Real.sqrt X * (Real.log Y)^2 := by
  have h1 := log_large hY
  have h2 : Real.log X ≤ (Real.log Y)^2 :=
    (Real.log_le_log (by exact_mod_cast hX : (0:ℝ) < X) hx).trans (le_self_pow₀ h1 (by decide))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mv (fun m => χ (m:ZMod Q)) X t) _).trans
    ((add_le_add (discrepancy hX χ t) (character_est gr hY hQ hX hx ht χ)).trans ?_)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*Real.sqrt X))
    le_rfl) (le_of_eq ?_)
  unfold cost
  ring

lemma phase_mul (t : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    phase t (m*n) = phase t m * phase t n := by
  rw [phase_eq_cpow t (Nat.mul_pos hm hn),phase_eq_cpow t hm,phase_eq_cpow t hn,
    Nat.cast_mul,← Complex.ofReal_natCast m,← Complex.ofReal_natCast n,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

end DM.Twist
end
