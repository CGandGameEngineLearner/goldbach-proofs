import Conjectures.Goldbach.AtgAdaptiveBudget
import Conjectures.Goldbach.AtgBoundedVaughanTransfer

-- The scaling identities use the verified AtgAdaptiveBudget argument.
-- We retain both signs of the actual error and split the odd rows exactly.
open Finset ArithmeticFunction

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.RedSignedVariableMargin : (by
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
  exact ∀ h : ℕ → ℝ, (Ev fun n => 0 < h n ∧ I₁ n + I₂ n + 2*D n + E n + h n ≤ B n) → Ev fun n => h n ≤ 2*Z n ∧ 0 < pair n) := by
  classical
  intro Ev W R P l U om lam ad wt A B T loss band tri cut v a I₁ I₂ pp pair Y Z D E
  rintro h ⟨N,b,H⟩
  refine ⟨N,b,?_⟩
  intro n hn he
  obtain ⟨hh,hm⟩ := H n hn he
  have lp : 0 < l n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h12 := Conjectures.Goldbach.AtgBoundedVaughanTransfer
  have oddrows : Y n + 2*D n + 2*Z n = B n := by
    unfold Y D Z B T
    rw [sum_filter (s := P n) (p := fun p => om (n-p) = 3),sum_filter (s := P n) (p := fun p => (n-p).Prime),mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨_,hh,hmin⟩ := mem_filter.mp (mem_filter.mp hp).1
    have sz : om (n-p) ≤ 4 :=
      AtgBudget.length_lt_five _ hh (lt_of_le_of_lt (Nat.sub_le n p) hmin)
    have iff1 : (n-p).Prime ↔ om (n-p) = 1 := by
      constructor
      · intro hp'
        simp [om,Nat.primeFactorsList_prime hp']
      · intro e
        obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp e
        have prod := Nat.prod_primeFactorsList (show n-p ≠ 0 by omega)
        have prime := Nat.prime_of_mem_primeFactorsList (n:=n-p) (p:=q) (by simp [hq])
        rw [hq,List.prod_singleton] at prod
        exact prod ▸ prime
    simp only [lam,iff1]
    interval_cases om (n-p) <;> norm_num <;> ring
  let w := fun x => lam (n-x)
  have hw (x : ℕ) (_ : x ∈ R n) : |w x| ≤ 1 := by simp [w,lam,abs_pow]
  have V := h12 n (by omega) w hw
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
  have formula' : (∑ x ∈ P n, w x*l x) = Y n*l n := by
    unfold Y
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_assoc,div_mul_cancel₀ _ lp.ne']
  rw [formula,formula'] at V
  have err : |I₁ n + I₂ n + 2*D n + 2*Z n - B n| ≤ E n := by
    rw [← oddrows,show I₁ n + I₂ n + 2*D n + 2*Z n - (Y n + 2*D n + 2*Z n) =
      I₁ n + I₂ n - Y n by ring]
    unfold E
    rw [le_div_iff₀ lp]
    rwa [← sub_mul,abs_mul,abs_of_pos lp] at V
  have hb : h n ≤ 2*Z n := by linarith only [(abs_le.mp err).1,hm]
  refine ⟨hb,?_⟩
  by_contra! no
  have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero no)
  have eqZ : Z n = 0 := by unfold Z; rw [eq,sum_empty]
  linarith only [hh,hb,eqZ]
