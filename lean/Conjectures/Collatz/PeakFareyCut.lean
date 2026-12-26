import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.Collatz.PeakFareyCut : (by
  classical
  exact (let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ m : ℕ, 2 ≤ m → ((∃ a b : ℕ, R m a b ∧ b ≤ 3 * m) ∧ (∀ a b : ℕ, (R m a b ∧ (∀ u v : ℕ, R m u v → b ≤ v)) ↔ (R m a b ∧ (∃ p q r s : ℕ, 0 < q ∧ 0 < s ∧ r * q = p * s + 1 ∧ 2 ^ p ≤ 3 ^ q ∧ (3 * m + 1) ^ s < 2 ^ r * m ^ s ∧ a = p + r ∧ b = q + s)))))) := by
  classical
  intro R m hm
  have sep (p q r s : ℕ) (hq : 0 < q) (hs : 0 < s) (hdet : r*q=p*s+1)
      (hl : 2^p ≤ 3^q) (hr : (3*m+1)^s < 2^r*m^s)
      (a b : ℕ) (hab : R m a b) : q+s ≤ b ∧ (b=q+s → a=p+r) := by
    obtain ⟨hb,ha,hb'⟩ := hab
    have h1 : p*b < a*q := by
      have ht := lt_of_le_of_lt (Nat.pow_le_pow_left hl b) (by
        rw [pow_right_comm 3 q b]
        exact Nat.pow_lt_pow_left ha hq.ne')
      rw [← pow_mul,← pow_mul] at ht
      by_contra! h
      exact ht.not_ge (Nat.pow_le_pow_right (by decide) h)
    have h2 : a*s < r*b := by
      have ht := lt_of_le_of_lt (Nat.pow_le_pow_left hb' s) (by
        rw [pow_right_comm (3*m+1) b s]
        exact Nat.pow_lt_pow_left hr hb.ne')
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm b s] at ht
      by_contra! h
      exact ht.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
    constructor
    · nlinarith only [congrArg (fun t => t*b) hdet,
        Nat.mul_le_mul_right s (show p*b+1 ≤ a*q from h1),
        Nat.mul_le_mul_right q (show a*s+1 ≤ r*b from h2)]
    intro h
    subst b
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh|hh
    · nlinarith only [hq,h1,hdet,Nat.mul_le_mul_right q (show a+1 ≤ p+r from hh)]
    · nlinarith only [hs,h2,hdet,Nat.mul_le_mul_right s (show p+r+1 ≤ a from hh)]
  constructor
  · let N := 3*m
    have hn : 0 < N := by unfold N;omega
    have bern (k : ℕ) : (N+k)*N^k ≤ N*(N+1)^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,pow_succ]
        nlinarith only [Nat.mul_le_mul_right (N+1) ih, show 0 ≤ k*N^k from Nat.zero_le _]
    have hb : 2*N^N ≤ (N+1)^N := by
      apply Nat.le_of_mul_le_mul_left _ hn
      nlinarith only [bern N]
    have hex : ∃ a : ℕ, 3^N < 2^a := ⟨3^N,Nat.lt_two_pow_self⟩
    let a := Nat.find hex
    have ha : 3^N < 2^a := Nat.find_spec hex
    have ha' : 2^a ≤ 2*3^N := by
      have hpa : a ≠ 0 := by
        intro h
        rw [h,pow_zero] at ha
        exact ha.not_ge (Nat.one_le_pow _ _ (by decide))
      have hmin := Nat.find_min hex (show a-1 < a by omega)
      change ¬3^N < 2^(a-1) at hmin
      calc
        _ = 2 * 2^(a-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
        _ ≤ _ := Nat.mul_le_mul_left _ (le_of_not_gt hmin)
    refine ⟨a,N,⟨hn,ha,?_⟩,le_rfl⟩
    refine le_trans (Nat.mul_le_mul_right _ ha') ?_
    rw [Nat.mul_assoc,← mul_pow]
    exact hb
  intro a b
  constructor
  · rintro ⟨hab,hmin⟩
    refine ⟨hab,?_⟩
    have aux : ∀ k p q r s : ℕ, b ≤ q+s+k → 0<q → 0<s → r*q=p*s+1 →
        2^p ≤ 3^q → (3*m+1)^s < 2^r*m^s →
        ∃ p q r s : ℕ, 0 < q ∧ 0 < s ∧ r*q = p*s+1 ∧ 2^p ≤ 3^q ∧
        (3*m+1)^s < 2^r*m^s ∧ a=p+r ∧ b=q+s := by
      intro k
      induction k with
      | zero =>
        intro p q r s hk hq hs hdet hl hr
        obtain ⟨hle,he⟩ := sep p q r s hq hs hdet hl hr a b hab
        have hh : b=q+s := by omega
        exact ⟨p,q,r,s,hq,hs,hdet,hl,hr,he hh,hh⟩
      | succ k ih =>
        intro p q r s hk hq hs hdet hl hr
        by_cases h : 2^(p+r) ≤ 3^(q+s)
        · exact ih (p+r) (q+s) r s (by omega) (by omega) hs (by nlinarith only [hdet]) h hr
        by_cases h' : (3*m+1)^(q+s) < 2^(p+r)*m^(q+s)
        · exact ih p q (p+r) (q+s) (by omega) hq (by omega) (by nlinarith only [hdet]) hl h'
        have hh := hmin (p+r) (q+s) ⟨by omega,lt_of_not_ge h,le_of_not_gt h'⟩
        exact ih p q r s (by omega) hq hs hdet hl hr
    exact aux b 1 1 2 1 (by omega) (by decide) (by decide) (by decide) (by decide)
      (by norm_num;omega)
  · rintro ⟨hab,p,q,r,s,hq,hs,hdet,hl,hr,_,rfl⟩
    exact ⟨hab,fun u v h => (sep p q r s hq hs hdet hl hr u v h).1⟩
