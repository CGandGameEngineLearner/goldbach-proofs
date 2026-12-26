import Mathlib
import Conjectures.Goldbach.AtgAdaptiveBudget
import Conjectures.Goldbach.AtgBoundedVaughanTransfer
import Conjectures.Goldbach.AtgRoughPrimePowers
import Conjectures.Goldbach.AtgShortSignedDivisors

open Finset ArithmeticFunction
-- Adapted from Goldbach Proofs, AtgAdaptiveBudget (Apache-2.0,
-- 6a2150d0d8) and AtgTriplePooledTransfer. Keep all hypotheses pointwise.

private theorem bandBudget (s : Finset ℕ) (b : ℕ → ℕ) (hb : ∀ x, b x ≤ 2)
    (u : ℝ) (h : 72/100*u ≤ (s.card : ℝ)) :
    ((s.filter fun x => b x = 0).card : ℝ) ≥ 27/100*u ∨
    ((s.filter fun x => b x = 1).card : ℝ) ≥ 20/100*u ∨
    ((s.filter fun x => b x = 2).card : ℝ) ≥ 25/100*u := by
  classical
  let f (i : ℕ) := s.filter fun x => b x = i
  have hs : s ⊆ f 0 ∪ f 1 ∪ f 2 := by
    intro x hx
    simp only [f, Finset.mem_union, Finset.mem_filter, hx, true_and]
    have := hb x
    omega
  have hc : s.card ≤ (f 0).card + (f 1).card + (f 2).card :=
    (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hr : (s.card : ℝ) ≤ ((f 0).card : ℝ) + (f 1).card + (f 2).card := by
    exact_mod_cast hc
  by_contra! hn
  dsimp only [f] at hr
  linarith only [hr, h, hn.1, hn.2.1, hn.2.2]

private theorem signedMass (s : Finset ℕ) (w : ℕ → ℝ) (k : ℕ → ℕ)
    (hw : ∀ x ∈ s, w x ≤ 1) (hk : ∀ x ∈ s, k x ≤ 4 ∧ k x ≠ 1) :
    (∑ x ∈ s, w x) - (∑ x ∈ s, (-1:ℝ)^k x * w x) ≤
      2 * ((s.filter fun x => k x = 3).card : ℝ) := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ s, (if k x = 3 then (2 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      have h := hk x hx
      have ht : k x = 0 ∨ k x = 2 ∨ k x = 3 ∨ k x = 4 := by omega
      rcases ht with h0 | h2 | h3 | h4
      · norm_num [h0]
      · norm_num [h2]
      · norm_num [h3] <;> linarith only [hw x hx]
      · norm_num [h4]
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem Conjectures.Goldbach.RedMissBandSurcharge : (by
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
  exact Ev fun n => pair n = 0 → 19/10*U n ≤ B n → I₂ n ≤ U n/8 → ((tri n 0:ℝ) ≥ 27/100*U n ∨ (tri n 1:ℝ) ≥ 20/100*U n ∨ (tri n 2:ℝ) ≥ 25/100*U n)) := by
  classical
  intro Ev W R P l U om lam ad wt A B T loss band tri cut v a I₁ I₂ pp pair Y Z D E
  suffices bridge : Ev (fun n => pair n = 0 → 19/10*U n ≤ B n → I₂ n ≤ U n/8 →
      Y n ≤ I₂ n + 67/200 * U n) by
    obtain ⟨N, hN, hbridge⟩ := bridge
    refine ⟨N, hN, ?_⟩
    intro n hn he hpair hB hI
    have hY := hbridge n hn he hpair hB hI
    apply bandBudget (T n) (fun x => band (n-x) n) (by
      intro x
      dsimp only [band]
      split_ifs <;> norm_num) (U n)
    have hmass : B n - Y n ≤ 2 * ((T n).card : ℝ) := by
      apply signedMass (P n) (fun x => l x / l n) (fun x => om (n-x))
      · intro x hx
        have hxP := Finset.mem_filter.mp hx
        have hxn := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxP.1).1).1
        have hl : 0 < l n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        apply (div_le_iff₀ hl).mpr
        rw [one_mul]
        exact Real.log_le_log (by exact_mod_cast hxP.2.pos) (by exact_mod_cast hxn.le)
      · intro x hx
        have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hm : 1 < n-x := hr.1
        have hf : (n-x).minFac ^ om (n-x) ≤ n-x := by
          calc
            _ ≤ (n-x).primeFactorsList.prod := List.pow_length_le_prod _ _ (by
              intro q hq
              exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
                (Nat.dvd_of_mem_primeFactorsList hq))
            _ = _ := Nat.prod_primeFactorsList (by omega)
        constructor
        · by_contra! hbig
          have hp := (Nat.minFac_prime (show n-x ≠ 1 by omega)).pos
          have h5 := Nat.pow_le_pow_right hp (show 5 ≤ om (n-x) by omega)
          exact (not_le_of_gt hr.2) (h5.trans (hf.trans (Nat.sub_le _ _)))
        · intro hone
          have hp : (n-x).Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by
            rw [ArithmeticFunction.cardFactors_apply]
            exact hone)
          have hc : 0 < pair n := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hp⟩⟩
          exact (Nat.ne_of_gt hc) hpair
    linarith only [hmass, hB, hY, hI]
  obtain ⟨N₁, hN₁, short⟩ := Conjectures.Goldbach.AtgShortSignedDivisors
  obtain ⟨N₂, _, powers⟩ := Conjectures.Goldbach.AtgRoughPrimePowers
  obtain ⟨N₃, rates⟩ := AtgBudget.rates 0
  refine ⟨N₁ + N₂ + N₃, by omega, ?_⟩
  intro n hn even _ _ _
  have hn0 : 40003 ≤ n := by omega
  have hs : I₁ n ≤ 3/10 * U n := short n (by omega) even
  have hp : pp n ≤ 2 * Real.sqrt n := powers n (by omega) even
  have big : (40003:ℝ) ≤ n := by exact_mod_cast hn0
  have np : (0:ℝ) < n := by linarith only [big]
  have ll : 1 ≤ l n := (Real.le_log_iff_exp_le np).mpr
    (by linarith only [big,Real.exp_one_lt_d9])
  have lp : 0 < l n := by linarith only [ll]
  let F := ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  have hF : 1 ≤ F := by
    unfold F
    refine prod_induction _ (fun q : ℝ => 1 ≤ q) (fun _ _ u w => one_le_mul_of_one_le_of_one_le u w) le_rfl ?_
    intro i hi
    have hi' : (2:ℝ) < i := by exact_mod_cast (mem_filter.mp hi).2
    exact (one_le_div (by linarith only [hi'])).mpr (by linarith only [hi'])
  have up : 0 ≤ U n := by
    change 0 ≤ n/(3*l n^2)*F
    have : 0 < F := zero_lt_one.trans_le hF
    positivity
  have r := rates n (by omega)
  have allowance : 2 * Real.sqrt n ≤ (U n/40)*l n :=
    (AtgBudget.bounds n 0 F 0 np hF ll r.1 r.2 (by simp)).2
  let w := fun x => lam (n-x)
  have hw (x : ℕ) (_ : x ∈ R n) : |w x| ≤ 1 := by simp [w,lam,abs_pow]
  have V := (abs_le.mp (Conjectures.Goldbach.AtgBoundedVaughanTransfer n hn0 w hw)).1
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
  change -pp n ≤ (∑ x ∈ R n, w x * (v n x +
    ∑ e ∈ x.divisors.filter (cut n < ·), a n (x/e)*vonMangoldt e)) - ∑ x ∈ P n, w x*l x at V
  rw [formula,formula'] at V
  have upper : Y n ≤ I₁ n + I₂ n + U n/40 := by
    apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [V,hp,allowance]
  linarith only [upper,hs,up]
