import Conjectures.Goldbach.AtgAdaptiveBudget
import Conjectures.Goldbach.AtgBoundedVaughanTransfer
import Conjectures.Goldbach.AtgRoughPrimePowers
import Conjectures.Goldbach.AtgShortSignedDivisors

-- The finite sums below adapt AtgAdaptiveBudget, Goldbach Proofs
-- (Apache-2.0, 6a2150d0d8). The long term is used with its sign intact.
open Finset ArithmeticFunction

theorem Conjectures.Goldbach.AtgSignedUpperTransfer : (by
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
  let Q03 : Prop := Ev fun n => (tri n 0:ℝ) ≤ 24/100 * U n
  let Q04 : Prop := Ev fun n => (tri n 1:ℝ) ≤ 17/100 * U n
  let Q05 : Prop := Ev fun n => (tri n 2:ℝ) ≤ 22/100 * U n
  exact (Ev fun n => 19/10 * U n ≤ B n) → Q03 → Q04 → Q05 → (Ev fun n => I₂ n ≤ U n / 8) → Ev fun n => (1/12:ℝ)*U n ≤ (pair n:ℝ)) := by
  classical
  intro Ev W R P l U om lam ad wt A B T loss band tri cut v a I₁ I₂ pp pair
  intro Q03 Q04 Q05 hB h₀ h₁ h₂ hLong
  obtain ⟨N₁, hN₁, short⟩ := Conjectures.Goldbach.AtgShortSignedDivisors
  obtain ⟨N₂, _, powers⟩ := Conjectures.Goldbach.AtgRoughPrimePowers
  obtain ⟨N₃, rates⟩ := AtgBudget.rates 0
  have balance : Ev fun n =>
      0 ≤ U n ∧ (63/40:ℝ)*U n ≤ 2*(pair n:ℝ) + I₂ n + 2*((T n).card:ℝ) := by
    obtain ⟨N₀, _, massFloor⟩ := hB
    refine ⟨N₀ + N₁ + N₂ + N₃, by omega, ?_⟩
    intro n hn even
    specialize massFloor n (by omega) even
    specialize short n (by omega) even
    specialize powers n (by omega) even
    specialize rates n (by omega)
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
    have allowance : 2 * Real.sqrt n ≤ (U n / 40) * l n :=
      (AtgBudget.bounds n 0 Z 0 np hZ ll rates.1 rates.2 (by simp)).2
    -- Only odd multiplicities one and three survive the Liouville weight.
    have step (p : ℕ) (hp : p ∈ P n) :
        l p/l n - lam (n-p)*(l p/l n) ≤ 2*(if (n-p).Prime then 1 else 0) +
          2*(if om (n-p)=3 then 1 else 0) := by
      obtain ⟨hr,prime⟩ := mem_filter.mp hp
      obtain ⟨hw,hh,hmin⟩ := mem_filter.mp hr
      have hpn := mem_range.mp (mem_filter.mp hw).1
      exact (AtgBudget.basic (n-p) hh (lt_of_le_of_lt (Nat.sub_le n p) hmin) _
        ((div_le_one lp).mpr (Real.log_le_log (by exact_mod_cast prime.pos)
          (by exact_mod_cast hpn.le)))).1
    let Y := ∑ p ∈ P n, lam (n-p)*(l p/l n)
    have mass : B n - Y ≤ 2*pair n + 2*((T n).card:ℝ) := by
      have r := sum_le_sum (fun i hi => step i hi)
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole] at r
      exact r
    -- Use the lower side of the Vaughan comparison to bound Y from above.
    let w := fun x => lam (n-x)
    have hw (x : ℕ) (_ : x ∈ R n) : |w x| ≤ 1 := by simp [w,lam,abs_pow]
    have V := (abs_le.mp (Conjectures.Goldbach.AtgBoundedVaughanTransfer n (by omega) w hw)).1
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
      linarith only [V,powers,allowance]
    exact ⟨up, by linarith only [mass,upper,short,massFloor]⟩
  obtain ⟨N, hN, lower⟩ := balance
  obtain ⟨M₀, _, b₀⟩ := h₀
  obtain ⟨M₁, _, b₁⟩ := h₁
  obtain ⟨M₂, _, b₂⟩ := h₂
  obtain ⟨M, _, long⟩ := hLong
  refine ⟨N + M₀ + M₁ + M₂ + M, by omega, ?_⟩
  intro n hn he
  obtain ⟨nonneg, bound⟩ := lower n (by omega) he
  have count : ((T n).card:ℝ) = tri n 0 + (tri n 1:ℝ) + tri n 2 :=
    AtgBudget.split_three (T n) (fun p => band (n-p) n)
      (fun p => by unfold band; split_ifs <;> norm_num)
  have pooled : ((T n).card:ℝ) ≤ 63/100 * U n := by
    linarith only [count, b₀ n (by omega) he, b₁ n (by omega) he, b₂ n (by omega) he]
  -- No lower bound on the signed long term is required.
  have strong : (19/200:ℝ) * U n ≤ (pair n:ℝ) := by
    linarith only [bound, pooled, long n (by omega) he]
  linarith only [strong, nonneg]
