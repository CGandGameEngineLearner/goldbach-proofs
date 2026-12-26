import Mathlib
import Conjectures.Goldbach.AtgAdaptiveBudget
import Conjectures.Goldbach.AtgShortSignedDivisors
import Conjectures.Goldbach.AtgRoughPrimePowers
import Conjectures.Goldbach.AtgBoundedVaughanTransfer

open Finset Filter ArithmeticFunction

/- Source: Conjectures.Goldbach.AtgJointSignedTransfer. Apply its mass and
Vaughan estimates at each individual failure and isolate the long sum. -/
theorem Conjectures.Goldbach.RedLongTermMiss : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let ad (m : ℕ) := m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)
  let wt (m : ℕ) : ℝ := (2 - (ad m:ℝ))*(1-lam m)
  let A (n : ℕ) := ∑ p ∈ P n, wt (n-p)
  let B (n : ℕ) := ∑ p ∈ P n, l p / l n
  let T (n : ℕ) := (P n).filter fun p => om (n-p) = 3
  let loss (n : ℕ) := ((T n).filter fun p => ad (n-p) = 3).card
  let band (m : ℕ) (n : ℕ) : ℕ :=
    if m.minFac^40 ≤ n^9 then 0 else if m.minFac^4 ≤ n then 1 else 2
  let tri (n j : ℕ) := ((T n).filter fun p => band (n-p) n = j).card
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let v (n x : ℕ) := ∑ d ∈ x.divisors.filter (· ≤ cut n),
    (ArithmeticFunction.moebius d : ℝ) * (l (x/d) - ∑ e ∈ (x/d).divisors.filter (· ≤ cut n), ArithmeticFunction.vonMangoldt e)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let I₁ (n : ℕ) := ∑ x ∈ R n, v n x * lam (n-x) / l n
  let I₂ (n : ℕ) := ∑ x ∈ R n, ∑ e ∈ x.divisors.filter (cut n < ·),
    a n (x/e) * ArithmeticFunction.vonMangoldt e * lam (n-x) / l n
  let pp (n : ℕ) := ∑ x ∈ (R n).filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x
  let pair (n : ℕ) := ((P n).filter fun p => (n-p).Prime).card
  let Y (n : ℕ) := ∑ x ∈ P n, lam (n-x) * (l x/l n)
  let Z (n : ℕ) := ∑ x ∈ (P n).filter (fun x => (n-x).Prime), l x/l n
  let D (n : ℕ) := ∑ x ∈ T n, l x/l n
  let E (n : ℕ) := pp n / l n
  exact Ev fun n => pair n = 0 → 19/10*U n ≤ B n → ((T n).card:ℝ) ≤ 63/100*U n → 31/100*U n ≤ I₂ n) := by
  classical
  intro Ev W R P l U om lam ad wt A B T loss band tri cut v a I₁ I₂ pp pair Y₀ Z₀ D E
  obtain ⟨N8, h8ge, u8⟩ := Conjectures.Goldbach.AtgShortSignedDivisors
  obtain ⟨N11, h11ge, u11⟩ := Conjectures.Goldbach.AtgRoughPrimePowers
  have h12 := Conjectures.Goldbach.AtgBoundedVaughanTransfer
  change ∀ n ≥ N8, Even n → I₁ n ≤ 3/10 * U n at u8
  change ∀ n ≥ N11, Even n → pp n ≤ 2 * Real.sqrt n at u11
  change ∀ n : ℕ, 40003 ≤ n → ∀ w : ℕ → ℝ, (∀ x ∈ R n, |w x| ≤ 1) →
    |(∑ x ∈ R n, w x * (v n x + ∑ e ∈ x.divisors.filter (cut n < ·),
        a n (x/e) * ArithmeticFunction.vonMangoldt e)) - ∑ x ∈ P n, w x * l x| ≤ pp n at h12
  obtain ⟨N, uN⟩ := AtgBudget.rates 1
  refine ⟨N8+N11+N, by omega, ?_⟩
  intro n hn even hmiss hmass htrip
  specialize uN n (by omega)
  specialize u8 n (by omega) even
  specialize u11 n (by omega) even
  have big : (40003:ℝ) ≤ n := by exact_mod_cast (show 40003 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith only [big]
  have ll : 1 ≤ l n := (Real.le_log_iff_exp_le np).mpr
    (by linarith only [big,Real.exp_one_lt_d9])
  have lp : 0 < l n := by linarith only [ll]
  let Z := ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  have hZ : 1 ≤ Z := by
    unfold Z
    refine prod_induction _ (fun q : ℝ => 1 ≤ q) (fun _ _ u w => one_le_mul_of_one_le_of_one_le u w) le_rfl ?_
    intro i hi
    have hi' : (2:ℝ) < i := by exact_mod_cast (mem_filter.mp hi).2
    exact (one_le_div (by linarith only [hi'])).mpr (by linarith)
  have up : 0 ≤ U n := by
    change 0 ≤ n/(3*l n^2)*Z
    have : 0 < Z := zero_lt_one.trans_le hZ
    positivity
  have hbounds := AtgBudget.bounds n 1 Z 0 np hZ ll uN.1 uN.2 (by
    rw [zero_mul, one_mul]
    exact mul_nonneg (Real.rpow_nonneg np.le _) (zero_lt_one.trans_le hZ).le)
  have hsqrt : 2*Real.sqrt n ≤ (U n/40)*l n := hbounds.2
  have split (p : ℕ) (hp : p ∈ P n) :
      l p/l n - lam (n-p)*(l p/l n) ≤ 2*(if (n-p).Prime then 1 else 0) +
        2*(if om (n-p)=3 then 1 else 0) ∧
      4*(if (n-p).Prime then 1 else 0) - 2*(if om (n-p)=3 ∧ ad (n-p)=3 then 1 else 0) ≤
        wt (n-p) := by
    obtain ⟨hr,prime⟩ := mem_filter.mp hp
    obtain ⟨hw,hh,hmin⟩ := mem_filter.mp hr
    have hpn := mem_range.mp (mem_filter.mp hw).1
    exact AtgBudget.basic (n-p) hh (lt_of_le_of_lt (Nat.sub_le n p) hmin) _
      ((div_le_one lp).mpr (Real.log_le_log (by exact_mod_cast prime.pos)
        (by exact_mod_cast hpn.le)))
  let Y := ∑ p ∈ P n, lam (n-p)*(l p/l n)
  have mass : B n - Y ≤ 2*(pair n : ℝ) + 2*((T n).card:ℝ) := by
    have r := sum_le_sum (fun i hi => (split i hi).1)
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole] at r
    exact r
  let w := fun x => lam (n-x)
  have hw (x : ℕ) (_ : x ∈ R n) : |w x| ≤ 1 := by simp [w,lam,abs_pow]
  have V := (abs_le.mp (h12 n (by omega) w hw)).1
  have formula : (∑ x ∈ R n, w x * (v n x +
        ∑ e ∈ x.divisors.filter (cut n < ·), a n (x/e)*vonMangoldt e)) =
      (I₁ n + I₂ n)*l n := by
    unfold I₁ I₂
    rw [← sum_add_distrib,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_add,add_mul,div_mul_cancel₀ _ lp.ne']
    apply congrArg₂ (· + ·)
    · exact mul_comm _ _
    · rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro e _
      rw [div_mul_cancel₀ _ lp.ne']
      exact mul_comm _ _
  have formula' : (∑ x ∈ P n, w x*l x) = Y*l n := by
    unfold Y
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_assoc,div_mul_cancel₀ _ lp.ne']
  rw [formula,formula'] at V
  have upper : Y ≤ I₁ n + I₂ n + U n/40 := by
    apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [V,u11,hsqrt]
  rw [hmiss, Nat.cast_zero] at mass
  linarith only [mass, upper, u8, hmass, htrip, up]
