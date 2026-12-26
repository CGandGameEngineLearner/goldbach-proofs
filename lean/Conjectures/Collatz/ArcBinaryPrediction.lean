import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

theorem Conjectures.Collatz.ArcBinaryPrediction : (by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let same := fun (a : ℕ → ℕ) (i l j : ℕ) =>
      ∀ r < j, a (i + r) = a (l + r);
    ∀ (K n : ℕ) (x a : ℕ → ℕ) (p : ℕ → ℕ → Bool),
      128 ≤ n → 2 * 3 ^ (n - 1) ≤ K ^ 2 → K ^ 2 < 2 * 3 ^ n →
      path (K + n - 1) x a →
      (∀ i < K, ∀ l < K, ∀ j < n, same a i l j → p i j = p l j) →
      (∀ t < K + n, x t ≤ K ^ 2) →
      let S := (Finset.range K).filter fun i => ∀ j < n, a (i + j) ≤ 2;
      let err := fun i => ((Finset.range n).filter fun j =>
        a (i + j) ≠ (if p i j then 2 else 1)).card;
      K ≤ 2 * S.card → n * S.card < 5 * (∑ i ∈ S, err i))) := by
  classical
  intro path same K n x a p hn hK hk hp hpred hcap S err hS
  have hlt (i : ℕ) (hi : i ∈ S) : i < K := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hstep (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j < n) :
      0 < a (i+j) ∧ 2 ^ a (i+j) * x (i+j+1) = 3 * x (i+j) + 1 :=
    hp.2.2.2 _ (by have := hlt i hi; omega)
  have hend : ∀ i ∈ S, ∀ l ∈ S, same a i l n → x (i+n) ≤ x (l+n) := by
    intro i hi l hl he
    let D := fun j => x (i+j) - x (l+j)
    have hd (j : ℕ) (hj : j < n) : 2 ^ a (i+j) * D (j+1) = 3 * D j := by
      dsimp [D]
      rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.mul_sub, (hstep i hi j hj).2, he j hj, (hstep l hl j hj).2, Nat.mul_sub]
      omega
    have hf (j : ℕ) (hj : j ≤ n) : 3 ^ j ∣ D j := by
      induction j with
      | zero => simp
      | succ j ih =>
        apply (((by decide : Nat.Coprime 3 2).pow_left (j+1)).pow_right (a (i+j))).dvd_of_dvd_mul_left
        rw [hd j hj, pow_succ']
        exact Nat.mul_dvd_mul_left 3 (ih (by omega))
    have hiK := hlt i hi
    have hlK := hlt l hl
    have h2 : 2 ∣ D n := by
      have := hp.2.2.1 (i+n) (by omega)
      have := hp.2.2.1 (l+n) (by omega)
      dsimp [D]
      omega
    have hdiv := ((by decide : Nat.Coprime 2 3).pow_right n).mul_dvd_of_dvd_of_dvd h2 (hf n le_rfl)
    by_contra! h
    have hs := Nat.le_of_dvd (show 0 < D n from Nat.sub_pos_of_lt h) hdiv
    have := hcap (i+n) (by omega)
    dsimp [D] at hs
    omega
  let w (i j t : ℕ) : ℕ := if t = (if p i j then 2 else 1) then 3 else 1
  let W := fun i j => w i j (a (i+j))
  have aux : ∀ k j : ℕ, j+k=n → ∀ U : Finset ℕ, U ⊆ S →
      (∀ i ∈ U, ∀ l ∈ U, same a i l j) →
      (∑ i ∈ U, ∏ r ∈ Finset.range k, W i (j+r)) ≤ 4 ^ k := by
    intro k
    induction k with
    | zero =>
      intro j hj U hu ha
      simp only [Nat.add_zero] at hj
      subst j
      have hs : U.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi l hl
        have h1 := hlt i (hu hi)
        have h2 := hlt l (hu hl)
        have he := le_antisymm (hend i (hu hi) l (hu hl) (ha i hi l hl))
          (hend l (hu hl) i (hu hi) (ha l hl i hi))
        have := hp.2.1 (show i+n ∈ Set.Iic (K+n-1) from show i+n ≤ K+n-1 by omega)
          (show l+n ∈ Set.Iic (K+n-1) from show l+n ≤ K+n-1 by omega) he
        omega
      simpa using hs
    | succ k ih =>
      intro j hj U hu ha
      obtain hem|hne := U.eq_empty_or_nonempty
      · simp [hem]
      obtain ⟨l,hl⟩ := hne
      have hjn : j < n := by omega
      have hmap : ∀ i ∈ U, a (i+j) ∈ ({1,2} : Finset ℕ) := by
        intro i hi
        have := (hstep i (hu hi) j hjn).1
        have := (Finset.mem_filter.mp (hu hi)).2 j hjn
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => a (i+j)) hmap]
      have hw : (∑ t ∈ ({1,2} : Finset ℕ), 4 ^ k * w l j t) = 4 ^ (k+1) := by
        cases hb : p l j <;> norm_num [w,hb,pow_succ] <;> ring
      refine le_trans ?_ hw.le
      apply Finset.sum_le_sum
      intro t ht
      let V := U.filter fun i => a (i+j) = t
      have hsub : V ⊆ U := Finset.filter_subset _ _
      have he : ∀ i ∈ V, a (i+j) = t := fun i hi => (Finset.mem_filter.mp hi).2
      have hi' := ih (j+1) (by omega) V (hsub.trans hu) (by
        intro i hi u h r hr
        by_cases h' : r=j
        · subst r; exact (he i hi).trans (he u h).symm
        exact ha i (hsub hi) u (hsub h) r (by omega))
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (w l j t) hi')
      rw [Finset.sum_mul]
      apply Finset.sum_congr (show _ = V from rfl)
      intro i hi
      rw [Finset.prod_range_succ', Nat.add_zero]
      congr 1
      · apply Finset.prod_congr rfl
        intro r _
        rw [show j + (r+1) = j+1+r by omega]
      · dsimp [W,w]
        rw [he i hi,hpred i (hlt i (hu (hsub hi))) l (hlt l (hu hl)) j hjn (ha i (hsub hi) l hl)]
  have hall : (∑ i ∈ S, 3 ^ (n - err i)) ≤ 4 ^ n := by
    have ha := aux n 0 (by omega) S (by rfl) (fun _ _ _ _ _ h => by omega)
    simp only [Nat.zero_add] at ha
    refine le_trans (le_of_eq ?_) ha
    apply Finset.sum_congr rfl
    intro i hi
    let P := fun j => a (i+j) = (if p i j then 2 else 1)
    have hc : ((Finset.range n).filter P).card + err i = n :=
      (Finset.card_filter_add_card_filter_not P).trans (Finset.card_range n)
    dsimp [W,w]
    rw [← Finset.prod_filter P (fun _ => 3), Finset.prod_const, show n - err i = ((Finset.range n).filter P).card by omega]
  by_contra! h
  let m := n / 5
  let C := 3 ^ (n-m)
  have hw (i : ℕ) : (m+1) * C ≤ 3 ^ (n - err i) + err i * C := by
    by_cases hi : m < err i
    · exact (Nat.mul_le_mul_right C hi).trans (Nat.le_add_left _ _)
    have hm : m ≤ n := Nat.div_le_self _ _
    have hd : m - err i + 1 ≤ 3 ^ (m - err i) :=
      Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
    have := Nat.mul_le_mul_right C hd
    have hh : 3 ^ (n - err i) = 3 ^ (m - err i) * C := by
      dsimp [C]
      rw [← pow_add, show m - err i + (n-m) = n - err i by omega]
    rw [hh]
    have he : m+1 = m - err i + 1 + err i := by omega
    rw [he, Nat.add_mul]
    exact Nat.add_le_add_right this _
  have ht := Finset.sum_le_sum (s := S) (fun i _ => hw i)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,← Finset.sum_mul] at ht
  have hlow : S.card * C ≤ 5 * 4 ^ n := by
    have h1 := Nat.mul_le_mul_right C h
    have h2 := Nat.mul_le_mul_right (S.card*C) (show n+1 ≤ 5*(m+1) by dsimp [m]; omega)
    nlinarith only [ht,hall,h1,h2]
  have hb : 3 ^ n ≤ 6 * S.card ^ 2 := by
    have he : 3 ^ n = 3 ^ (n-1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he]
    nlinarith only [hK,Nat.pow_le_pow_left hS 2]
  have hn' : (3^13)^n ≤ 6^5 * 5^10 * (4^10)^n := by
    calc
      (3^13)^n = (3^n)^5 * 3^(8*n) := by rw [← pow_mul,← pow_mul,← pow_add];congr 1;omega
      _ ≤ (6 * S.card ^ 2)^5 * C^10 := Nat.mul_le_mul (Nat.pow_le_pow_left hb 5) (by
        dsimp [C,m];rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega))
      _ = 6^5 * (S.card*C)^10 := by ring
      _ ≤ 6^5 * (5 * 4^n)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlow 10)
      _ = 6^5 * 5^10 * (4^10)^n := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 10, Nat.mul_assoc]
  have hh : ∀ k : ℕ, 128 ≤ k → 6^5 * 5^10 * (4^10)^k < (3^13)^k := by
    intro k hk'
    induction k, hk' using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      rw [pow_succ (4^10),pow_succ (3^13),← Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide)) (Nat.mul_le_mul_left _ (by decide))
  exact (hh n hn).not_ge hn'
