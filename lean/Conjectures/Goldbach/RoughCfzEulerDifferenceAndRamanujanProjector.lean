import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped ArithmeticFunction

private noncomputable def primFn (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℝ) * (Nat.totient d : ℝ)

private noncomputable def imbalFn (n : ℕ) : ℝ :=
  ∑ d ∈ (Nat.gcd n 2).divisors, (Nat.totient d : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ)

private noncomputable def oddPrimFn (n : ℕ) : ℝ := (primFn n - imbalFn n) / 2

private noncomputable def fpFn (p : ℕ) (X : ℝ) : ℝ :=
  (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) * (1 - 2 / (p : ℝ) + X / (p : ℝ))

private noncomputable def gpFn (p j : ℕ) (X : ℝ) : ℝ :=
  if j = 0 then fpFn p X
  else (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) * (X ^ (j - 1)) * (X - 1 / (p : ℝ))

private noncomputable def cqFn (q n : ℕ) : ℝ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)

/-! ### Part 1: Local Euler factor algebraic identities -/

private lemma part1_local_euler (p : ℕ) (X : ℝ) (hp : p.Prime) :
    (1 - X / (p : ℝ)) * fpFn p X = 1 - (1 - X) ^ 2 / (((p : ℝ) - 1) ^ 2) ∧
    (p = 2 → fpFn p X = 2 * X) ∧
    (p ≠ 2 → fpFn p X = (1 - 1 / (((p : ℝ) - 1) ^ 2)) * (1 + X / ((p : ℝ) - 2))) := by
  have hp_ge : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold fpFn
    field_simp [hp_ne, hp1_ne]
    ring
  · rintro rfl
    unfold fpFn
    norm_num
    ring
  · intro hpne
    have hp_ge3 : 3 ≤ p := by omega
    have hp2_ne : (p : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge3
      linarith
    unfold fpFn
    field_simp [hp_ne, hp1_ne, hp2_ne]
    ring

/-! ### Prime-power formulas for μ, prim, imbal, and Ramanujan sums -/

private lemma moebius_prime_pow_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ArithmeticFunction.moebius (p ^ k) =
      if k = 0 then 1 else if k = 1 then -1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [ArithmeticFunction.moebius_apply_prime hp]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [if_neg (by omega : m + 1 + 1 ≠ 1)]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
      intro hsq
      have hdvd : p * p ∣ p ^ (m + 2) := by
        refine ⟨p ^ m, ?_⟩
        ring
      exact hp.not_isUnit (hsq p hdvd)

private lemma totient_prime_pow_cast {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (Nat.totient (p ^ k) : ℝ) = (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) := by
  rw [Nat.totient_prime_pow hp (by omega)]
  have hp1 : 1 ≤ p := hp.one_le
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]

private lemma primFn_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    primFn (p ^ j) =
      if j = 0 then 1
      else if j = 1 then (p : ℝ) - 2
      else (p : ℝ) ^ (j - 2) * (((p : ℝ) - 1) ^ 2) := by
  unfold primFn
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ k ∈ Finset.range (j + 1),
      (ArithmeticFunction.moebius (p ^ j / p ^ k) : ℝ) * (Nat.totient (p ^ k) : ℝ) =
        (ArithmeticFunction.moebius (p ^ (j - k)) : ℝ) * (Nat.totient (p ^ k) : ℝ) := by
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.pow_div hkj hp.pos]
  rw [Finset.sum_congr rfl hterm]
  cases j with
  | zero => simp
  | succ j =>
    cases j with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_self, pow_zero, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
        Nat.totient_one, Nat.cast_one, pow_one, Nat.totient_prime hp, one_ne_zero, ↓reduceIte]
      rw [Nat.sub_zero, pow_one, ArithmeticFunction.moebius_apply_prime hp]
      have hp1 : 1 ≤ p := hp.one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
      push_cast
      ring
    | succ m =>
      have hzero : ∀ k ∈ Finset.range (m + 1),
          (ArithmeticFunction.moebius (p ^ (m + 2 - k)) : ℝ) * (Nat.totient (p ^ k) : ℝ) = 0 := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [moebius_prime_pow_eq hp]
        have h1 : m + 2 - k ≠ 0 := by omega
        have h2 : m + 2 - k ≠ 1 := by omega
        simp [h1, h2]
      have hsum :
          ∑ k ∈ Finset.range (m + 3),
            (ArithmeticFunction.moebius (p ^ (m + 2 - k)) : ℝ) * (Nat.totient (p ^ k) : ℝ) =
            (ArithmeticFunction.moebius (p ^ 1) : ℝ) * (Nat.totient (p ^ (m + 1)) : ℝ) +
            (ArithmeticFunction.moebius (p ^ 0) : ℝ) * (Nat.totient (p ^ (m + 2)) : ℝ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero hzero, zero_add]
        have hs1 : m + 2 - (m + 1) = 1 := by omega
        have hs2 : m + 2 - (m + 2) = 0 := by omega
        rw [hs1, hs2]
      rw [hsum, moebius_prime_pow_eq hp 1, moebius_prime_pow_eq hp 0,
        totient_prime_pow_cast hp (by omega : 1 ≤ m + 1),
        totient_prime_pow_cast hp (by omega : 1 ≤ m + 2)]
      simp only [one_ne_zero, ↓reduceIte, Int.cast_neg, Int.cast_one,
        Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [if_neg (by omega : m + 1 + 1 ≠ 0), if_neg (by omega : m + 1 + 1 ≠ 1)]
      ring

private lemma imbalFn_eq_moebius_add (n : ℕ) :
    imbalFn n =
      (ArithmeticFunction.moebius n : ℝ) +
        if 2 ∣ n then (ArithmeticFunction.moebius (n / 2) : ℝ) else 0 := by
  unfold imbalFn
  by_cases h2 : 2 ∣ n
  · have hgcd : Nat.gcd n 2 = 2 := Nat.gcd_eq_right h2
    rw [hgcd, if_pos h2]
    have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [Nat.totient_one, Nat.totient_prime Nat.prime_two]
  · have hgcd : Nat.gcd n 2 = 1 := by
      have hcop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr h2
      exact hcop.symm.gcd_eq_one
    rw [hgcd, if_neg h2]
    simp

private lemma imbalFn_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    imbalFn (p ^ j) =
      if 2 < p then
        if j = 0 then 1 else if j = 1 then -1 else 0
      else
        if j = 2 then -1 else if j = 0 then 1 else 0 := by
  rw [imbalFn_eq_moebius_add]
  by_cases hgt : 2 < p
  · rw [if_pos hgt]
    have hndvd : ¬ 2 ∣ p ^ j := by
      intro hd
      have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hd
      have hpeq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
      omega
    rw [if_neg hndvd, add_zero, moebius_prime_pow_eq hp j]
    split_ifs <;> norm_num
  · have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    rw [if_neg (by omega : ¬ 2 < 2)]
    cases j with
    | zero =>
      simp [moebius_prime_pow_eq Nat.prime_two]
    | succ j =>
      have hdvd : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by
        rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 2)]
      rw [if_pos hdvd, hdiv, moebius_prime_pow_eq Nat.prime_two (j + 1),
        moebius_prime_pow_eq Nat.prime_two j]
      cases j with
      | zero => norm_num
      | succ j =>
        cases j with
        | zero => norm_num
        | succ m => norm_num

private lemma cqFn_prime_pow {p : ℕ} (hp : p.Prime) {j v : ℕ} (hj : 1 ≤ j) :
    cqFn (p ^ j) (p ^ v) =
      if v < j - 1 then 0
      else if v = j - 1 then -((p : ℝ) ^ (j - 1))
      else (p : ℝ) ^ j - (p : ℝ) ^ (j - 1) := by
  unfold cqFn
  have hgcd : Nat.gcd (p ^ j) (p ^ v) = p ^ min j v := by
    rcases le_total j v with h | h
    · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
    · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]
  rw [hgcd, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ k ∈ Finset.range (min j v + 1),
      ((p ^ k : ℕ) : ℝ) * (ArithmeticFunction.moebius (p ^ j / p ^ k) : ℝ) =
        (p : ℝ) ^ k * (ArithmeticFunction.moebius (p ^ (j - k)) : ℝ) := by
    intro k hk
    have hkj : k ≤ j := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (min_le_left j v)
    rw [Nat.pow_div hkj hp.pos, Nat.cast_pow]
  rw [Finset.sum_congr rfl hterm]
  have hzero_lt : ∀ k ∈ Finset.range (j - 1),
      (p : ℝ) ^ k * (ArithmeticFunction.moebius (p ^ (j - k)) : ℝ) = 0 := by
    intro k hk
    have hk' : k < j - 1 := Finset.mem_range.mp hk
    rw [moebius_prime_pow_eq hp]
    have h1 : j - k ≠ 0 := by omega
    have h2 : j - k ≠ 1 := by omega
    simp [h1, h2]
  by_cases hlt : v < j - 1
  · rw [if_pos hlt, min_eq_right (by omega : v ≤ j)]
    refine Finset.sum_eq_zero fun k hk => hzero_lt k ?_
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · rw [if_neg hlt]
    by_cases heq : v = j - 1
    · rw [if_pos heq, min_eq_right (by omega : v ≤ j)]
      have hm : v + 1 = (j - 1) + 1 := by omega
      rw [hm, Finset.sum_range_succ, Finset.sum_eq_zero hzero_lt, zero_add]
      have hs : j - (j - 1) = 1 := by omega
      rw [hs, moebius_prime_pow_eq hp 1]
      simp
    · rw [if_neg heq, min_eq_left (by omega : j ≤ v)]
      have hm : j + 1 = (j - 1) + 1 + 1 := by omega
      rw [hm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero hzero_lt, zero_add]
      have hs1 : j - ((j - 1) + 1) = 0 := by omega
      have hs2 : j - (j - 1) = 1 := by omega
      rw [hs1, hs2, moebius_prime_pow_eq hp 0, moebius_prime_pow_eq hp 1]
      have hp_eq : (p : ℝ) ^ ((j - 1) + 1) = (p : ℝ) ^ j := by congr 1; omega
      rw [hp_eq]
      norm_num
      ring

/-! ### Part 2: Telescoping prime-power sums -/

private lemma part2_prim_sum {p a : ℕ} (X : ℝ) (hp : p.Prime) (ha : 1 ≤ a) :
    (∑ j ∈ Finset.range (a + 1), primFn (p ^ j) * gpFn p j X) =
      (Nat.totient (p ^ a) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * X ^ a := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  induction a, ha using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [primFn_prime_pow hp 0, primFn_prime_pow hp 1, totient_prime_pow_cast hp (le_refl 1)]
    simp only [gpFn, fpFn, ↓reduceIte, one_ne_zero, Nat.sub_self, pow_zero, pow_one, one_mul]
    field_simp [hp_ne, hp1_ne]
    ring
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih, primFn_prime_pow hp (m + 1),
      totient_prime_pow_cast hp hm, totient_prime_pow_cast hp (by omega : 1 ≤ m + 1)]
    have hm_ne0 : m + 1 ≠ 0 := by omega
    have hm_ne1 : m + 1 ≠ 1 := by omega
    simp only [gpFn, hm_ne0, hm_ne1, ↓reduceIte, Nat.add_sub_cancel]
    have hpowp : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hpowX : X ^ (m + 1) = X ^ m * X := pow_succ X m
    have hsub : m + 1 - 2 = m - 1 := by omega
    rw [hsub, hpowp, hpowX]
    field_simp [hp_ne, hp1_ne]
    ring

private lemma part2_imbal_sum {p a : ℕ} (X : ℝ) (hp : p.Prime) (ha : 1 ≤ a) :
    (∑ j ∈ Finset.range (a + 1), imbalFn (p ^ j) * gpFn p j X) =
      if 2 < p then ((p : ℝ) / ((p : ℝ) - 1)) * (1 - X)
      else if a = 1 then 2 * X
      else 4 * X * (1 - X) := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  by_cases hgt : 2 < p
  · rw [if_pos hgt]
    have hsub : ∑ j ∈ Finset.range (a + 1), imbalFn (p ^ j) * gpFn p j X =
        ∑ j ∈ Finset.range 2, imbalFn (p ^ j) * gpFn p j X := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : 2 ≤ a + 1)) ?_
      intro j _ hnot
      have hj2 : 2 ≤ j := by
        have := Finset.mem_range.not.mp hnot; omega
      rw [imbalFn_prime_pow hp j, if_pos hgt, if_neg (by omega), if_neg (by omega), zero_mul]
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, imbalFn_prime_pow hp 0, imbalFn_prime_pow hp 1]
    simp only [hgt, ↓reduceIte, one_ne_zero, gpFn, fpFn, Nat.sub_self, pow_zero, one_mul, neg_one_mul]
    field_simp [hp_ne, hp1_ne]
    ring
  · have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    rw [if_neg (by omega : ¬ 2 < 2)]
    by_cases ha1 : a = 1
    · subst ha1
      rw [if_pos rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, imbalFn_prime_pow Nat.prime_two 0,
        imbalFn_prime_pow Nat.prime_two 1]
      simp only [show ¬ 2 < 2 by omega, ↓reduceIte, one_ne_zero, show (0 : ℕ) ≠ 2 by omega,
        show (1 : ℕ) ≠ 2 by omega, gpFn, fpFn, zero_mul, add_zero, one_mul]
      norm_num
      ring
    · rw [if_neg ha1]
      have ha2 : 2 ≤ a := by omega
      have hsub : ∑ j ∈ Finset.range (a + 1), imbalFn (2 ^ j) * gpFn 2 j X =
          ∑ j ∈ Finset.range 3, imbalFn (2 ^ j) * gpFn 2 j X := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : 3 ≤ a + 1)) ?_
        intro j _ hnot
        have hj3 : 3 ≤ j := by
          have := Finset.mem_range.not.mp hnot; omega
        rw [imbalFn_prime_pow Nat.prime_two j, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), zero_mul]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, imbalFn_prime_pow Nat.prime_two 0,
        imbalFn_prime_pow Nat.prime_two 1, imbalFn_prime_pow Nat.prime_two 2]
      simp only [show ¬ 2 < 2 by omega, ↓reduceIte, one_ne_zero, show (0 : ℕ) ≠ 2 by omega,
        show (1 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega, gpFn, fpFn]
      norm_num
      ring

private lemma part2_all {p a : ℕ} (X : ℝ) (hp : p.Prime) (ha : 1 ≤ a) :
    (∑ j ∈ Finset.range (a + 1), primFn (p ^ j) * gpFn p j X) =
      (Nat.totient (p ^ a) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * X ^ a ∧
    (∑ j ∈ Finset.range (a + 1), imbalFn (p ^ j) * gpFn p j X) =
      (if 2 < p then ((p : ℝ) / ((p : ℝ) - 1)) * (1 - X)
       else if a = 1 then 2 * X
       else 4 * X * (1 - X)) ∧
    (∑ j ∈ Finset.range (a + 1), 2 * oddPrimFn (p ^ j) * gpFn p j X) =
      (∑ j ∈ Finset.range (a + 1), primFn (p ^ j) * gpFn p j X) -
      (∑ j ∈ Finset.range (a + 1), imbalFn (p ^ j) * gpFn p j X) := by
  refine ⟨part2_prim_sum X hp ha, part2_imbal_sum X hp ha, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold oddPrimFn
  ring

/-! ### Part 3: Division-free Ramanujan projector identity -/

private lemma part3_term_ge2 {p j v : ℕ} (hp : p.Prime) (hj : 2 ≤ j) :
    primFn (p ^ j) * (((p ^ j : ℕ) : ℝ) * cqFn (p ^ j) (p ^ v) / ((Nat.totient (p ^ j) : ℝ) ^ 2)) =
      cqFn (p ^ j) (p ^ v) := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  rw [primFn_prime_pow hp j, if_neg (by omega), if_neg (by omega),
    totient_prime_pow_cast hp (by omega : 1 ≤ j), Nat.cast_pow]
  have hpow : (p : ℝ) ^ (j - 2) * (p : ℝ) ^ j = ((p : ℝ) ^ (j - 1)) ^ 2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hden : ((p : ℝ) ^ (j - 1) * ((p : ℝ) - 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hp_ne) hp1_ne)
  rw [show (p : ℝ) ^ (j - 2) * ((p : ℝ) - 1) ^ 2 * ((p : ℝ) ^ j * cqFn (p ^ j) (p ^ v) /
      ((p : ℝ) ^ (j - 1) * ((p : ℝ) - 1)) ^ 2) =
      (((p : ℝ) ^ (j - 2) * (p : ℝ) ^ j) * ((p : ℝ) - 1) ^ 2) /
      (((p : ℝ) ^ (j - 1)) ^ 2 * ((p : ℝ) - 1) ^ 2) * cqFn (p ^ j) (p ^ v) by ring]
  rw [hpow, div_self (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero _ hp_ne)) (pow_ne_zero 2 hp1_ne)),
    one_mul]

private lemma part3_ramanujan_projector (p a v : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    let dens : ℝ :=
      if v = 0 then (1 - 2 / (p : ℝ)) * (((p : ℝ) / ((p : ℝ) - 1)) ^ 2)
      else (p : ℝ) / ((p : ℝ) - 1)
    dens + ∑ j ∈ Finset.Icc 1 a,
      primFn (p ^ j) * (((p ^ j : ℕ) : ℝ) * cqFn (p ^ j) (p ^ v) / ((Nat.totient (p ^ j) : ℝ) ^ 2)) =
      (Nat.totient (p ^ a) : ℝ) * dens * (if a ≤ v then (1 : ℝ) else 0) := by
  intro dens
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  induction a, ha using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, primFn_prime_pow hp 1,
      cqFn_prime_pow hp (le_refl 1), totient_prime_pow_cast hp (le_refl 1)]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, pow_one, one_mul, Nat.not_lt_zero]
    by_cases hv : v = 0
    · subst hv
      simp only [dens, ↓reduceIte, Nat.lt_irrefl, show ¬ 1 ≤ 0 by omega, mul_zero]
      field_simp [hp_ne, hp1_ne]
      ring
    · simp only [dens, hv, ↓reduceIte, Nat.not_lt_zero, show 1 ≤ v by omega, mul_one]
      field_simp [hp_ne, hp1_ne]
      ring
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem, add_comm (primFn (p ^ (m + 1)) * _), ← add_assoc, ih,
      part3_term_ge2 hp (by omega : 2 ≤ m + 1), cqFn_prime_pow hp (by omega : 1 ≤ m + 1)]
    simp only [Nat.add_sub_cancel]
    by_cases hv : v = 0
    · subst hv
      simp only [show ¬ m + 1 ≤ 0 by omega, show ¬ m ≤ 0 by omega, show 0 < m by omega,
        ↓reduceIte, mul_zero, add_zero]
    · have hdens : dens = (p : ℝ) / ((p : ℝ) - 1) := by simp [dens, hv]
      rw [hdens]
      by_cases hlt : v < m
      · rw [if_pos hlt, if_neg (by omega : ¬ m ≤ v), if_neg (by omega : ¬ m + 1 ≤ v)]
        ring
      · rw [if_neg hlt]
        by_cases heq : v = m
        · rw [if_pos heq, if_pos (by omega : m ≤ v), if_neg (by omega : ¬ m + 1 ≤ v),
            totient_prime_pow_cast hp hm]
          have hpow : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by
            rw [← pow_succ]; congr 1; omega
          rw [hpow]
          field_simp [hp_ne, hp1_ne]
          ring
        · have hgt : m + 1 ≤ v := by omega
          rw [if_neg heq, if_pos (by omega : m ≤ v), if_pos hgt,
            totient_prime_pow_cast hp hm, totient_prime_pow_cast hp (by omega : 1 ≤ m + 1)]
          simp only [Nat.add_sub_cancel]
          have hpow : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by
            rw [← pow_succ]; congr 1; omega
          have hpow1 : (p : ℝ) ^ (m + 1) = (p : ℝ) ^ m * (p : ℝ) := pow_succ (p : ℝ) m
          rw [hpow1, hpow]
          field_simp [hp_ne, hp1_ne]
          ring

/-! ### Multiplicativity and Möbius inversion for primFn and imbalFn -/

private def totientAF : ArithmeticFunction ℤ :=
  ⟨fun n => (n.totient : ℤ), by simp⟩

private def indTwoAF : ArithmeticFunction ℤ :=
  ⟨fun n => if n ∣ 2 then (n.totient : ℤ) else 0, by simp⟩

private def primAF : ArithmeticFunction ℤ := ArithmeticFunction.moebius * totientAF

private def imbalAF : ArithmeticFunction ℤ := ArithmeticFunction.moebius * indTwoAF

private lemma totientAF_isMult : totientAF.IsMultiplicative := by
  refine ⟨by simp [totientAF], ?_⟩
  intro m n hcop
  change ((m * n).totient : ℤ) = (m.totient : ℤ) * (n.totient : ℤ)
  rw [Nat.totient_mul hcop, Nat.cast_mul]

private lemma indTwoAF_isMult : indTwoAF.IsMultiplicative := by
  refine ⟨by simp [indTwoAF], ?_⟩
  intro m n hcop
  change (if m * n ∣ 2 then ((m * n).totient : ℤ) else 0) =
    (if m ∣ 2 then (m.totient : ℤ) else 0) * (if n ∣ 2 then (n.totient : ℤ) else 0)
  by_cases hmn : m * n ∣ 2
  · have hm : m ∣ 2 := dvd_trans (dvd_mul_right m n) hmn
    have hn : n ∣ 2 := dvd_trans (dvd_mul_left n m) hmn
    simp [hmn, hm, hn, Nat.totient_mul hcop]
  · rw [if_neg hmn]
    by_cases hm : m ∣ 2
    · by_cases hn : n ∣ 2
      · exfalso
        exact hmn (hcop.mul_dvd_of_dvd_of_dvd hm hn)
      · simp [hm, hn]
    · simp [hm]

private lemma primAF_cast_eq_primFn (n : ℕ) : (primAF n : ℝ) = primFn n := by
  unfold primAF primFn
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun a b => ArithmeticFunction.moebius a * totientAF b)]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [totientAF]

private lemma imbalAF_cast_eq_imbalFn (n : ℕ) : (imbalAF n : ℝ) = imbalFn n := by
  unfold imbalAF imbalFn
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun a b => ArithmeticFunction.moebius a * indTwoAF b)]
  push_cast
  by_cases hn : n = 0
  · subst hn; simp
  · have hsub : (Nat.gcd n 2).divisors ⊆ n.divisors := by
      intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨dvd_trans hd.1 (Nat.gcd_dvd_left n 2), hn⟩
    symm
    have hsum_eq :
        ∑ d ∈ (Nat.gcd n 2).divisors, (d.totient : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℝ) * (indTwoAF d : ℝ) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hd2 : d ∣ 2 := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_right n 2)
        simp [indTwoAF, hd2, mul_comm]
      · intro d hd hnot
        have hnd2 : ¬ d ∣ 2 := by
          intro hd2
          apply hnot
          rw [Nat.mem_divisors]
          exact ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hd2, by
            intro h0; exact Nat.prime_two.ne_zero (Nat.eq_zero_of_zero_dvd (h0 ▸ Nat.gcd_dvd_right n 2))⟩
        simp [indTwoAF, hnd2]
    exact hsum_eq

private lemma primFn_one : primFn 1 = 1 := by
  rw [← primAF_cast_eq_primFn]
  have h : primAF.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.mul totientAF_isMult
  simp [h.map_one]

private lemma primFn_mul_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    primFn (m * n) = primFn m * primFn n := by
  rw [← primAF_cast_eq_primFn, ← primAF_cast_eq_primFn, ← primAF_cast_eq_primFn]
  have h : primAF.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.mul totientAF_isMult
  rw [h.map_mul_of_coprime hcop, Int.cast_mul]

private lemma imbalFn_one : imbalFn 1 = 1 := by
  rw [← imbalAF_cast_eq_imbalFn]
  have h : imbalAF.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.mul indTwoAF_isMult
  simp [h.map_one]

private lemma imbalFn_mul_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    imbalFn (m * n) = imbalFn m * imbalFn n := by
  rw [← imbalAF_cast_eq_imbalFn, ← imbalAF_cast_eq_imbalFn, ← imbalAF_cast_eq_imbalFn]
  have h : imbalAF.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.mul indTwoAF_isMult
  rw [h.map_mul_of_coprime hcop, Int.cast_mul]

private lemma sum_divisors_moebius_inversion {α : Type*} [AddCommGroup α]
    (f g : ℕ → α) (h : ∀ n : ℕ, ∑ d ∈ n.divisors, f d = g n) (n : ℕ) (hn : n ≠ 0) :
    f n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) • g d := by
  calc
    f n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) •
            (∑ k ∈ d.divisors, f k) := by
      have hconv :
          ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) • (∑ k ∈ d.divisors, f k) =
          ∑ k ∈ n.divisors,
            (∑ m ∈ (n / k).divisors, ArithmeticFunction.moebius m) • f k := by
        simp_rw [Finset.smul_sum, Finset.sum_smul]
        have hLHS :
            ∑ d ∈ n.divisors, ∑ k ∈ d.divisors, ArithmeticFunction.moebius (n / d) • f k =
            ∑ p ∈ n.divisors.sigma (fun d => d.divisors),
              ArithmeticFunction.moebius (n / p.1) • f p.2 :=
          (Finset.sum_sigma n.divisors (fun d => d.divisors)
            (fun p => ArithmeticFunction.moebius (n / p.1) • f p.2)).symm
        have hRHS :
            ∑ k ∈ n.divisors, ∑ m ∈ (n / k).divisors, ArithmeticFunction.moebius m • f k =
            ∑ q ∈ n.divisors.sigma (fun k => (n / k).divisors),
              ArithmeticFunction.moebius q.2 • f q.1 :=
          (Finset.sum_sigma n.divisors (fun k => (n / k).divisors)
            (fun q => ArithmeticFunction.moebius q.2 • f q.1)).symm
        rw [hLHS, hRHS]
        refine Finset.sum_nbij (fun p => ⟨p.2, n / p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
          have hkn : p.2 ∣ n := dvd_trans hp.2.1 hp.1.1
          have hnk_ne : n / p.2 ≠ 0 := by
            have hkpos : 0 < p.2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hkn)
            exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hkn) hkpos).ne'
          refine ⟨⟨hkn, hn⟩, ⟨?_, hnk_ne⟩⟩
          rcases hp.2.1 with ⟨c, hc⟩
          rcases hp.1.1 with ⟨e, he⟩
          refine ⟨c, ?_⟩
          have hdpos : 0 < p.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hp.1.1)
          have hkpos : 0 < p.2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hkn)
          have hnd : n / p.1 = e := by rw [he, Nat.mul_div_cancel_left _ hdpos]
          rw [hnd, he, hc]
          have : p.2 * c * e / p.2 = e * c := by
            rw [mul_assoc, Nat.mul_div_cancel_left _ hkpos, mul_comm]
          exact this
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
          have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
          have h1div : n / p₁.1 = n / p₂.1 := congrArg Sigma.snd heq
          have h1 : p₁.1 = p₂.1 := by
            have hd1pos : 0 < p₁.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hp₁.1.1)
            have hd2pos : 0 < p₂.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hp₂.1.1)
            have hqpos : 0 < n / p₁.1 :=
              Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp₁.1.1) hd1pos
            have he1 : p₁.1 * (n / p₁.1) = n := Nat.mul_div_cancel' hp₁.1.1
            have he2 : p₂.1 * (n / p₁.1) = n := by rw [h1div]; exact Nat.mul_div_cancel' hp₂.1.1
            exact Nat.eq_of_mul_eq_mul_right hqpos (he1.trans he2.symm)
          exact Sigma.ext h1 (heq_of_eq h2)
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hq
          have hm_dvd_n : q.2 ∣ n := dvd_trans hq.2.1 (Nat.div_dvd_of_dvd hq.1.1)
          have hmpos : 0 < q.2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hm_dvd_n)
          refine ⟨⟨n / q.2, q.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors]
            have hnd_ne : n / q.2 ≠ 0 :=
              (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm_dvd_n) hmpos).ne'
            refine ⟨⟨Nat.div_dvd_of_dvd hm_dvd_n, hn⟩, ⟨?_, hnd_ne⟩⟩
            rcases hq.1.1 with ⟨a, ha⟩
            rcases hq.2.1 with ⟨b, hb⟩
            have hkpos : 0 < q.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hq.1.1)
            have ha_eq : n / q.1 = a := by rw [ha, Nat.mul_div_cancel_left _ hkpos]
            rw [ha_eq] at hb
            refine ⟨b, ?_⟩
            have hmul : q.2 * (q.1 * b) = n := by rw [ha, hb]; ring
            rw [← hmul, Nat.mul_div_cancel_left _ hmpos]
          · dsimp only
            exact Sigma.ext rfl (heq_of_eq (Nat.div_div_self hm_dvd_n hn))
        · intro p _; rfl
      rw [hconv]
      have hmoeb : ∀ k ∈ n.divisors,
          (∑ m ∈ (n / k).divisors, ArithmeticFunction.moebius m) • f k =
            if k = n then f n else 0 := by
        intro k hk
        have hkn : k ∣ n := Nat.dvd_of_mem_divisors hk
        have hz : (∑ m ∈ (n / k).divisors, ArithmeticFunction.moebius m) =
            (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (n / k) := by
          rw [ArithmeticFunction.mul_apply,
            Nat.sum_divisorsAntidiagonal (f := fun a b =>
              ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hdiv_ne : n / k / m ≠ 0 := by
            have hnk_ne : n / k ≠ 0 :=
              (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hkn)
                (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hkn))).ne'
            have hmpos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hnk_ne (Nat.dvd_of_mem_divisors hm))
            exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hnk_ne) (Nat.dvd_of_mem_divisors hm)) hmpos).ne'
          simp [ArithmeticFunction.zeta_apply, hdiv_ne]
        rw [hz, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
        by_cases heq : k = n
        · subst heq
          simp [Nat.div_self (Nat.pos_of_ne_zero hn)]
        · have hne1 : n / k ≠ 1 := by
            intro h1
            apply heq
            have := Nat.mul_div_cancel' hkn
            rw [h1, mul_one] at this
            exact this
          simp [heq, hne1]
      rw [Finset.sum_congr rfl hmoeb, Finset.sum_ite_eq' n.divisors n (fun _ => f n)]
      simp [Nat.mem_divisors, hn]
    _ = ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) • g d := by
      refine Finset.sum_congr rfl fun d _ => by rw [h d]

private lemma sum_divisors_primFn_ok {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, primFn d = (n.totient : ℝ) := by
  have h : (primAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = totientAF n := by
    unfold primAF
    rw [mul_assoc, mul_comm totientAF (ArithmeticFunction.zeta : ArithmeticFunction ℤ),
      ← mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, one_mul]
  have hcast : ((primAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℝ) =
      (totientAF n : ℝ) := by exact_mod_cast h
  change ∑ d ∈ n.divisors, primFn d = (totientAF n : ℝ)
  rw [← hcast, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b =>
      primAF a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
  push_cast
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hpos : 0 < n / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hdvd))
  rw [primAF_cast_eq_primFn]
  simp [ArithmeticFunction.zeta_apply, hpos.ne']

private lemma sum_divisors_imbalFn_ok {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, imbalFn d = if n ∣ 2 then (n.totient : ℝ) else 0 := by
  have h : (imbalAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = indTwoAF n := by
    unfold imbalAF
    rw [mul_assoc, mul_comm indTwoAF (ArithmeticFunction.zeta : ArithmeticFunction ℤ),
      ← mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, one_mul]
  have hcast : ((imbalAF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℝ) =
      (indTwoAF n : ℝ) := by exact_mod_cast h
  have hR : (indTwoAF n : ℝ) = if n ∣ 2 then (n.totient : ℝ) else 0 := by
    unfold indTwoAF
    change ((if n ∣ 2 then (n.totient : ℤ) else 0 : ℤ) : ℝ) = _
    split_ifs <;> norm_num
  rw [← hR, ← hcast, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b =>
      imbalAF a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
  push_cast
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hpos : 0 < n / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hdvd))
  rw [imbalAF_cast_eq_imbalFn]
  simp [ArithmeticFunction.zeta_apply, hpos.ne']

/-! ### Part 4: Dirichlet character conductor counts -/

section Part4
open scoped Classical

private lemma zmod_neg_one_eq_one_iff_local {d : ℕ} :
    (-1 : ZMod d) = 1 ↔ d ∣ 2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    calc ((2 : ℕ) : ZMod d) = 1 + 1 := by norm_num
      _ = 1 + (-1 : ZMod d) := by rw [h]
      _ = 0 := add_neg_cancel 1
  · intro h
    have : (1 : ZMod d) + 1 = 0 := by
      have h2 : ((2 : ℕ) : ZMod d) = 1 + 1 := by norm_num
      rw [← h2, h]
    exact (eq_neg_of_add_eq_zero_right this).symm

private lemma card_conductor_eq_card_primitive {M d : ℕ} [NeZero M] (hd : d ∣ M) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ.conductor = d)).card =
      (Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card := by
  symm
  refine Finset.card_nbij (DirichletCharacter.changeLevel hd) ?_ ?_ ?_
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    rw [DirichletCharacter.conductor_changeLevel]
    exact hψ
  · intro ψ₁ _ ψ₂ _ h
    exact DirichletCharacter.changeLevel_injective hd h
  · intro χ hχ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hfac : χ.FactorsThrough d :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd).mpr (by rw [hχ])
    obtain ⟨hd', ψ, rfl⟩ := hfac
    refine ⟨ψ, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      DirichletCharacter.isPrimitive_def]
    rw [DirichletCharacter.conductor_changeLevel] at hχ
    exact hχ

private lemma sum_neg_one_conductor_eq_primitive {M d : ℕ} [NeZero M] (hd : d ∣ M) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ.conductor = d), χ (-1)) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), ψ (-1) := by
  have hcop : IsCoprime (-1 : ℤ) (M : ℕ) := ⟨-1, 0, by ring⟩
  symm
  refine Finset.sum_nbij (DirichletCharacter.changeLevel hd) ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    rw [DirichletCharacter.conductor_changeLevel]
    exact hψ
  · intro ψ₁ _ ψ₂ _ h
    exact DirichletCharacter.changeLevel_injective hd h
  · intro χ hχ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hfac : χ.FactorsThrough d :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd).mpr (by rw [hχ])
    obtain ⟨hd', ψ, rfl⟩ := hfac
    refine ⟨ψ, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      DirichletCharacter.isPrimitive_def]
    rw [DirichletCharacter.conductor_changeLevel] at hχ
    exact hχ
  · intro ψ _
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hcop
    simpa using h1.symm

private lemma card_odd_conductor_eq_card_odd_primitive {M d : ℕ} [NeZero M] (hd : d ∣ M) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = -1 ∧ χ.conductor = d)).card =
      (Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive ∧ ψ (-1) = -1)).card := by
  have hcop : IsCoprime (-1 : ℤ) (M : ℕ) := ⟨-1, 0, by ring⟩
  have hneg1 : ∀ ψ : DirichletCharacter ℂ d,
      (DirichletCharacter.changeLevel hd ψ) (-1 : ZMod M) = ψ (-1 : ZMod d) := by
    intro ψ
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hcop
  symm
  refine Finset.card_nbij (DirichletCharacter.changeLevel hd) ?_ ?_ ?_
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    exact ⟨by rw [hneg1, hψ.2], by rw [DirichletCharacter.conductor_changeLevel]; exact hψ.1⟩
  · intro ψ₁ _ ψ₂ _ h
    exact DirichletCharacter.changeLevel_injective hd h
  · intro χ hχ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hfac : χ.FactorsThrough d :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd).mpr (by rw [hχ.2])
    obtain ⟨hd', ψ, rfl⟩ := hfac
    refine ⟨ψ, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      DirichletCharacter.isPrimitive_def]
    have hcond := hχ.2
    rw [DirichletCharacter.conductor_changeLevel] at hcond
    exact ⟨hcond, by rw [← hneg1]; exact hχ.1⟩

private lemma card_primitive_eq_primFn {d : ℕ} (hd : d ≠ 0) :
    ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card : ℝ) =
      primFn d := by
  have hsum : ∀ n : ℕ,
      ∑ k ∈ n.divisors,
        ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ k => ψ.IsPrimitive)).card : ℤ) =
        (n.totient : ℤ) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · haveI : NeZero n := ⟨hn⟩
      have hpart :
          ∑ k ∈ n.divisors,
            (Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.conductor = k)).card =
            Fintype.card (DirichletCharacter ℂ n) := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext χ
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hn⟩, rfl⟩
        · intro k₁ _ k₂ _ hne
          refine Finset.disjoint_left.mpr fun χ h₁ h₂ => hne ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact h₁.symm.trans h₂
      have hcard_eq : Fintype.card (DirichletCharacter ℂ n) = n.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
      rw [← hcard_eq, ← hpart]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      exact_mod_cast (card_conductor_eq_card_primitive (M := n) (Nat.dvd_of_mem_divisors hk)).symm
  have hinv := sum_divisors_moebius_inversion
    (fun k => ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ k => ψ.IsPrimitive)).card : ℤ))
    (fun n => (n.totient : ℤ))
    hsum d hd
  have hcast : ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card : ℝ) =
      ((∑ k ∈ d.divisors, ArithmeticFunction.moebius (d / k) * (k.totient : ℤ) : ℤ) : ℝ) := by
    have : ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card : ℤ) =
        ∑ k ∈ d.divisors, ArithmeticFunction.moebius (d / k) * (k.totient : ℤ) := by
      simpa [zsmul_eq_mul] using hinv
    exact_mod_cast this
  rw [hcast]
  unfold primFn
  push_cast
  rfl

private lemma sum_primitive_neg_one_eq_imbalFn {d : ℕ} (hd : d ≠ 0) :
    (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), ψ (-1)) =
      (imbalFn d : ℂ) := by
  have hsum : ∀ n : ℕ,
      ∑ k ∈ n.divisors,
        (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ k => ψ.IsPrimitive), ψ (-1)) =
        (if n ∣ 2 then (n.totient : ℂ) else 0) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · haveI : NeZero n := ⟨hn⟩
      have hpart :
          ∑ k ∈ n.divisors,
            (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.conductor = k), χ (-1)) =
            ∑ χ : DirichletCharacter ℂ n, χ (-1) := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext χ
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hn⟩, rfl⟩
        · intro k₁ _ k₂ _ hne
          refine Finset.disjoint_left.mpr fun χ h₁ h₂ => hne ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact h₁.symm.trans h₂
      have horth : ∑ χ : DirichletCharacter ℂ n, χ (-1 : ZMod n) =
          if n ∣ 2 then (n.totient : ℂ) else 0 := by
        rw [DirichletCharacter.sum_characters_eq ℂ (-1 : ZMod n)]
        simp [zmod_neg_one_eq_one_iff_local]
      rw [← horth, ← hpart]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact (sum_neg_one_conductor_eq_primitive (M := n) (Nat.dvd_of_mem_divisors hk)).symm
  have hinv := sum_divisors_moebius_inversion
    (fun k => ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ k => ψ.IsPrimitive), ψ (-1))
    (fun n => if n ∣ 2 then (n.totient : ℂ) else 0)
    hsum d hd
  rw [hinv]
  have hsub : (Nat.gcd d 2).divisors ⊆ d.divisors := by
    intro k hk
    rw [Nat.mem_divisors] at hk ⊢
    exact ⟨dvd_trans hk.1 (Nat.gcd_dvd_left d 2), hd⟩
  unfold imbalFn
  push_cast
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : k ∣ 2 := dvd_trans (Nat.dvd_of_mem_divisors hk) (Nat.gcd_dvd_right d 2)
    rw [if_pos hk2, zsmul_eq_mul, mul_comm]
  · intro k hk hnot
    have hnk2 : ¬ k ∣ 2 := by
      intro hk2
      apply hnot
      rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hk) hk2, by
        intro h0; exact Nat.prime_two.ne_zero (Nat.eq_zero_of_zero_dvd (h0 ▸ Nat.gcd_dvd_right d 2))⟩
    simp [hnk2]

private lemma card_odd_primitive_eq_oddPrimFn {d : ℕ} (hd : d ≠ 0) :
    ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive ∧ ψ (-1) = -1)).card : ℝ) =
      oddPrimFn d := by
  set S : Finset (DirichletCharacter ℂ d) :=
    Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)
  set Sodd : Finset (DirichletCharacter ℂ d) :=
    Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive ∧ ψ (-1) = -1)
  have hpt : ∀ ψ ∈ S,
      (2 : ℂ) * (if ψ (-1 : ZMod d) = -1 then (1 : ℂ) else 0) = (1 : ℂ) - ψ (-1 : ZMod d) := by
    intro ψ _
    have hsq : ψ (-1 : ZMod d) * ψ (-1 : ZMod d) = 1 := by
      rw [← map_mul, show (-1 : ZMod d) * (-1 : ZMod d) = 1 by ring, map_one]
    rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hsumC : (2 : ℂ) * (Sodd.card : ℂ) = (S.card : ℂ) - ∑ ψ ∈ S, ψ (-1 : ZMod d) := by
    have hcard_eq : (Sodd.card : ℂ) =
        ∑ ψ ∈ S, if ψ (-1 : ZMod d) = -1 then (1 : ℂ) else 0 := by
      have : Sodd = S.filter (fun ψ => ψ (-1 : ZMod d) = -1) := by
        ext ψ; simp [S, Sodd]
      rw [this, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ψ _ => by split_ifs <;> norm_num
    rw [hcard_eq, Finset.mul_sum, Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [sum_primitive_neg_one_eq_imbalFn hd] at hsumC
  have hScard : (S.card : ℂ) = (primFn d : ℂ) := by
    exact_mod_cast card_primitive_eq_primFn hd
  rw [hScard] at hsumC
  have hreal : (2 : ℝ) * (Sodd.card : ℝ) = primFn d - imbalFn d := by
    exact_mod_cast hsumC
  unfold oddPrimFn
  linarith

private lemma part4_conductor_counts (N : ℕ) (hN : 4 ≤ N) (hEven : Even N) :
    (∑ d ∈ N.divisors, 2 * oddPrimFn d) = (N.totient : ℝ) ∧
    (∀ d ∈ N.divisors,
      ((Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
        χ (-1) = -1 ∧ χ.conductor = d)).card : ℝ) = oddPrimFn d) := by
  have hN_ne : N ≠ 0 := by omega
  haveI : NeZero N := ⟨hN_ne⟩
  refine ⟨?_, ?_⟩
  · have hrewrite : ∑ d ∈ N.divisors, 2 * oddPrimFn d =
        (∑ d ∈ N.divisors, primFn d) - (∑ d ∈ N.divisors, imbalFn d) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by unfold oddPrimFn; ring
    rw [hrewrite, sum_divisors_primFn_ok hN_ne, sum_divisors_imbalFn_ok hN_ne]
    have hndvd2 : ¬ N ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    simp [hndvd2]
  · intro d hd
    have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hN_ne hd_dvd
    rw [card_odd_conductor_eq_card_odd_primitive hd_dvd]
    exact card_odd_primitive_eq_oddPrimFn hd_ne

end Part4

/-! ### Part 5: Global multiplicative difference formula -/

private lemma one_le_factorization_of_dvd {p N : ℕ} (hp : p.Prime) (hd : p ∣ N) (hN : N ≠ 0) :
    1 ≤ N.factorization p := by
  have h := Nat.Prime.pow_dvd_iff_le_factorization hp (k := 1) hN
  simpa using h.mp (by simpa using hd)

private lemma sum_divisors_mult_prod (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (w : ℕ → ℕ → ℝ) :
    ∀ N : ℕ, N ≠ 0 →
      (∑ d ∈ N.divisors, f d * ∏ p ∈ N.primeFactors, w p (d.factorization p)) =
        ∏ p ∈ N.primeFactors, ∑ j ∈ Finset.range (N.factorization p + 1), f (p ^ j) * w p j := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    by_cases h1 : N = 1
    · subst h1; simp [hf1]
    · set p : ℕ := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      set a : ℕ := N.factorization p
      have ha_pos : 1 ≤ a := one_le_factorization_of_dvd hp hp_dvd hN
      have hpa_dvd : p ^ a ∣ N := Nat.ordProj_dvd N p
      set M : ℕ := N / p ^ a
      have hN_eq : p ^ a * M = N := Nat.mul_div_cancel' hpa_dvd
      have hM_ne : M ≠ 0 := fun h0 => by rw [h0, mul_zero] at hN_eq; exact hN hN_eq.symm
      have hp_ndvd_M : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hN
      have hcop_pa_M : Nat.Coprime (p ^ a) M :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_M).pow_left a
      have hM_lt : M < N := by
        have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega : a ≠ 0)
        calc M = 1 * M := (one_mul M).symm
          _ < p ^ a * M := Nat.mul_lt_mul_of_pos_right hpa_gt1 (Nat.pos_of_ne_zero hM_ne)
          _ = N := hN_eq
      have hpf_eq : N.primeFactors = insert p M.primeFactors := by
        rw [← hN_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hM_ne,
          Nat.primeFactors_prime_pow (by omega : a ≠ 0) hp]
        ext q; simp
      have hp_not_M : p ∉ M.primeFactors := by
        simp [Nat.mem_primeFactors, hp_ndvd_M]
      have hRHS :
          ∏ q ∈ N.primeFactors, ∑ j ∈ Finset.range (N.factorization q + 1), f (q ^ j) * w q j =
          (∑ j ∈ Finset.range (a + 1), f (p ^ j) * w p j) *
          (∏ q ∈ M.primeFactors, ∑ j ∈ Finset.range (M.factorization q + 1), f (q ^ j) * w q j) := by
        rw [hpf_eq, Finset.prod_insert hp_not_M]
        congr 1
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := fun heq => hp_not_M (heq ▸ hq)
        have hqfact : N.factorization q = M.factorization q := by
          rw [← hN_eq, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hM_ne,
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
        rw [hqfact]
      rw [hRHS, ← ih M hM_lt hM_ne, Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      refine Finset.sum_nbij (fun jm => p ^ jm.1 * jm.2) ?_ ?_ ?_ ?_
      · intro jm hjm
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hjm ⊢
        refine ⟨?_, hN⟩
        rw [← hN_eq]
        exact mul_dvd_mul (Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp hjm.1)) hjm.2.1
      · intro jm₁ hjm₁ jm₂ hjm₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hjm₁ hjm₂
        have hm1_ne : jm₁.2 ≠ 0 := ne_zero_of_dvd_ne_zero hM_ne hjm₁.2.1
        have hm2_ne : jm₂.2 ≠ 0 := ne_zero_of_dvd_ne_zero hM_ne hjm₂.2.1
        have hp_nm1 : ¬ p ∣ jm₁.2 := fun hd => hp_ndvd_M (dvd_trans hd hjm₁.2.1)
        have hp_nm2 : ¬ p ∣ jm₂.2 := fun hd => hp_ndvd_M (dvd_trans hd hjm₂.2.1)
        have hfj : ∀ (j m : ℕ), m ≠ 0 → ¬ p ∣ m → (p ^ j * m).factorization p = j := by
          intro j m hm hnm
          rw [Nat.factorization_mul (pow_ne_zero j hp.ne_zero) hm, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnm, add_zero]
        have hj_eq : jm₁.1 = jm₂.1 := by
          have := congrArg (fun x => x.factorization p) heq
          dsimp only at this
          rw [hfj jm₁.1 jm₁.2 hm1_ne hp_nm1, hfj jm₂.1 jm₂.2 hm2_ne hp_nm2] at this
          exact this
        have hm_eq : jm₁.2 = jm₂.2 := by
          dsimp only at heq
          rw [hj_eq] at heq
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq
        exact Prod.ext hj_eq hm_eq
      · intro d hd
        simp only [Finset.mem_coe, Nat.mem_divisors] at hd
        have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hN hd.1
        have hj_le : d.factorization p ≤ a := by
          have := Nat.factorization_le_iff_dvd hd_ne hN |>.mpr hd.1
          exact this p
        have hd_div_dvd : d / p ^ (d.factorization p) ∣ M := by
          have hpow_d : p ^ (d.factorization p) ∣ d := Nat.ordProj_dvd d p
          have hnd_p : ¬ p ∣ d / p ^ (d.factorization p) := Nat.not_dvd_ordCompl hp hd_ne
          have hcop : Nat.Coprime (d / p ^ (d.factorization p)) (p ^ a) :=
            (hp.coprime_iff_not_dvd.mpr hnd_p).symm.pow_right a
          have hdvd_N : d / p ^ (d.factorization p) ∣ p ^ a * M := by
            rw [hN_eq]; exact dvd_trans (Nat.div_dvd_of_dvd hpow_d) hd.1
          exact hcop.dvd_of_dvd_mul_left hdvd_N
        refine ⟨(d.factorization p, d / p ^ (d.factorization p)), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.mem_divisors]
          exact ⟨Nat.lt_succ_iff.mpr hj_le, hd_div_dvd, hM_ne⟩
        · exact Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
      · intro jm hjm
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hjm
        have hm_ne : jm.2 ≠ 0 := ne_zero_of_dvd_ne_zero hM_ne hjm.2.1
        have hp_nm : ¬ p ∣ jm.2 := fun hd => hp_ndvd_M (dvd_trans hd hjm.2.1)
        have hcop : Nat.Coprime (p ^ jm.1) jm.2 :=
          (hp.coprime_iff_not_dvd.mpr hp_nm).pow_left jm.1
        have hfp : (p ^ jm.1 * jm.2).factorization p = jm.1 := by
          rw [Nat.factorization_mul (pow_ne_zero jm.1 hp.ne_zero) hm_ne, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hp_nm, add_zero]
        rw [hfmul hcop, hpf_eq, Finset.prod_insert hp_not_M, hfp]
        have hprod_eq :
            ∏ q ∈ M.primeFactors, w q ((p ^ jm.1 * jm.2).factorization q) =
            ∏ q ∈ M.primeFactors, w q (jm.2.factorization q) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := fun heq => hp_not_M (heq ▸ hq)
          rw [Nat.factorization_mul (pow_ne_zero jm.1 hp.ne_zero) hm_ne, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
        rw [hprod_eq]
        ring

private lemma totient_eq_prod_prime_pow :
    ∀ N : ℕ, N ≠ 0 →
      (N.totient : ℝ) = ∏ p ∈ N.primeFactors, (Nat.totient (p ^ (N.factorization p)) : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    by_cases h1 : N = 1
    · subst h1; simp
    · set p : ℕ := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      set a : ℕ := N.factorization p
      have ha_pos : 1 ≤ a := one_le_factorization_of_dvd hp hp_dvd hN
      have hpa_dvd : p ^ a ∣ N := Nat.ordProj_dvd N p
      set M : ℕ := N / p ^ a
      have hN_eq : p ^ a * M = N := Nat.mul_div_cancel' hpa_dvd
      have hM_ne : M ≠ 0 := fun h0 => by rw [h0, mul_zero] at hN_eq; exact hN hN_eq.symm
      have hp_ndvd_M : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hN
      have hcop : Nat.Coprime (p ^ a) M := (hp.coprime_iff_not_dvd.mpr hp_ndvd_M).pow_left a
      have hM_lt : M < N := by
        have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega : a ≠ 0)
        calc M = 1 * M := (one_mul M).symm
          _ < p ^ a * M := Nat.mul_lt_mul_of_pos_right hpa_gt1 (Nat.pos_of_ne_zero hM_ne)
          _ = N := hN_eq
      have hpf_eq : N.primeFactors = insert p M.primeFactors := by
        rw [← hN_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hM_ne,
          Nat.primeFactors_prime_pow (by omega : a ≠ 0) hp]
        ext q; simp
      have hp_not_M : p ∉ M.primeFactors := by
        simp [Nat.mem_primeFactors, hp_ndvd_M]
      rw [← hN_eq, Nat.totient_mul hcop, Nat.cast_mul, ih M hM_lt hM_ne, hN_eq, hpf_eq,
        Finset.prod_insert hp_not_M]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun heq => hp_not_M (heq ▸ hq)
      have hqfact : N.factorization q = M.factorization q := by
        rw [← hN_eq, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hM_ne,
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      rw [hqfact]

private lemma part5_global_diff (N : ℕ) (x : ℕ → ℝ) (hN : 4 ≤ N) (hEven : Even N) :
    let bN : ℝ := ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
    let xN : ℝ := ∏ p ∈ N.primeFactors, (x p) ^ (N.factorization p)
    (∑ d ∈ N.divisors,
      2 * oddPrimFn d * (∏ p ∈ N.primeFactors, gpFn p (d.factorization p) (x p))) =
      (N.totient : ℝ) * bN * xN -
      bN * (x 2) * (if 4 ∣ N then 2 * (1 - x 2) else 1) *
        (∏ p ∈ N.primeFactors.erase 2, (1 - x p)) := by
  intro bN xN
  have hN_ne : N ≠ 0 := by omega
  have hsplit :
      (∑ d ∈ N.divisors,
        2 * oddPrimFn d * (∏ p ∈ N.primeFactors, gpFn p (d.factorization p) (x p))) =
      (∑ d ∈ N.divisors, primFn d * (∏ p ∈ N.primeFactors, gpFn p (d.factorization p) (x p))) -
      (∑ d ∈ N.divisors, imbalFn d * (∏ p ∈ N.primeFactors, gpFn p (d.factorization p) (x p))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by unfold oddPrimFn; ring
  rw [hsplit]
  have hprim :
      (∑ d ∈ N.divisors, primFn d * (∏ p ∈ N.primeFactors, gpFn p (d.factorization p) (x p))) =
      (N.totient : ℝ) * bN * xN := by
    rw [sum_divisors_mult_prod primFn primFn_one primFn_mul_coprime (fun p j => gpFn p j (x p)) N hN_ne]
    have hpt : ∀ p ∈ N.primeFactors,
        ∑ j ∈ Finset.range (N.factorization p + 1), primFn (p ^ j) * gpFn p j (x p) =
          (Nat.totient (p ^ (N.factorization p)) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) *
            (x p) ^ (N.factorization p) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have ha : 1 ≤ N.factorization p :=
        one_le_factorization_of_dvd hp_prime (Nat.dvd_of_mem_primeFactors hp) hN_ne
      exact part2_prim_sum (x p) hp_prime ha
    rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← totient_eq_prod_prime_pow N hN_ne]
  have himbal :
      (∑ d ∈ N.divisors, imbalFn d * (∏ p ∈ N.primeFactors, gpFn p (d.factorization p) (x p))) =
      bN * (x 2) * (if 4 ∣ N then 2 * (1 - x 2) else 1) *
        (∏ p ∈ N.primeFactors.erase 2, (1 - x p)) := by
    rw [sum_divisors_mult_prod imbalFn imbalFn_one imbalFn_mul_coprime (fun p j => gpFn p j (x p)) N hN_ne]
    have h2_mem : 2 ∈ N.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_two, even_iff_two_dvd.mp hEven, hN_ne⟩
    have hpt : ∀ p ∈ N.primeFactors,
        ∑ j ∈ Finset.range (N.factorization p + 1), imbalFn (p ^ j) * gpFn p j (x p) =
          if 2 < p then ((p : ℝ) / ((p : ℝ) - 1)) * (1 - x p)
          else if N.factorization p = 1 then 2 * x p
          else 4 * x p * (1 - x p) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have ha : 1 ≤ N.factorization p :=
        one_le_factorization_of_dvd hp_prime (Nat.dvd_of_mem_primeFactors hp) hN_ne
      exact part2_imbal_sum (x p) hp_prime ha
    rw [Finset.prod_congr rfl hpt, ← Finset.mul_prod_erase N.primeFactors _ h2_mem]
    have hbN_split : bN = 2 * ∏ p ∈ N.primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 1)) := by
      change ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) = _
      rw [← Finset.mul_prod_erase N.primeFactors _ h2_mem]
      norm_num
    have herase :
        ∏ p ∈ N.primeFactors.erase 2,
          (if 2 < p then ((p : ℝ) / ((p : ℝ) - 1)) * (1 - x p)
           else if N.factorization p = 1 then 2 * x p
           else 4 * x p * (1 - x p)) =
        (∏ p ∈ N.primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ N.primeFactors.erase 2, (1 - x p)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpne : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      have hgt : 2 < p := by have := hp_prime.two_le; omega
      simp [hgt]
    rw [herase, hbN_split]
    have h4_iff : 4 ∣ N ↔ 2 ≤ N.factorization 2 := by
      have h := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (k := 2) hN_ne
      simpa using h
    have hf2_pos : 1 ≤ N.factorization 2 :=
      one_le_factorization_of_dvd Nat.prime_two (even_iff_two_dvd.mp hEven) hN_ne
    by_cases h4 : 4 ∣ N
    · have hf2_ne1 : N.factorization 2 ≠ 1 := by
        have := h4_iff.mp h4; omega
      simp only [show ¬ 2 < 2 by omega, ↓reduceIte, hf2_ne1, h4]
      ring
    · have hf2_eq1 : N.factorization 2 = 1 := by
        have hlt : N.factorization 2 < 2 := by
          by_contra hge; exact h4 (h4_iff.mpr (by omega))
        omega
      simp only [show ¬ 2 < 2 by omega, ↓reduceIte, hf2_eq1, h4]
      ring
  rw [hprim, himbal]

theorem Conjectures.Goldbach.RoughCfzEulerDifferenceAndRamanujanProjector : (by
  classical
  exact
    let prim : ℕ → ℝ := fun n =>
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℝ) * (Nat.totient d : ℝ)
    let imbal : ℕ → ℝ := fun n =>
      ∑ d ∈ (Nat.gcd n 2).divisors, (Nat.totient d : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ)
    let oddPrim : ℕ → ℝ := fun n => (prim n - imbal n) / 2
    let fp : ℕ → ℝ → ℝ := fun p X =>
      (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) * (1 - 2 / (p : ℝ) + X / (p : ℝ))
    let gp : ℕ → ℕ → ℝ → ℝ := fun p j X =>
      if j = 0 then fp p X
      else (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) * (X ^ (j - 1)) * (X - 1 / (p : ℝ))
    (∀ (p : ℕ) (X : ℝ), p.Prime →
      (1 - X / (p : ℝ)) * fp p X = 1 - (1 - X) ^ 2 / (((p : ℝ) - 1) ^ 2) ∧
      (p = 2 → fp p X = 2 * X) ∧
      (p ≠ 2 → fp p X = (1 - 1 / (((p : ℝ) - 1) ^ 2)) * (1 + X / ((p : ℝ) - 2)))) ∧
    (∀ (p a : ℕ) (X : ℝ), p.Prime → 1 ≤ a →
      (∑ j ∈ Finset.range (a + 1), prim (p ^ j) * gp p j X) =
        (Nat.totient (p ^ a) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * X ^ a ∧
      (∑ j ∈ Finset.range (a + 1), imbal (p ^ j) * gp p j X) =
        (if 2 < p then ((p : ℝ) / ((p : ℝ) - 1)) * (1 - X)
         else if a = 1 then 2 * X
         else 4 * X * (1 - X)) ∧
      (∑ j ∈ Finset.range (a + 1), 2 * oddPrim (p ^ j) * gp p j X) =
        (∑ j ∈ Finset.range (a + 1), prim (p ^ j) * gp p j X) -
        (∑ j ∈ Finset.range (a + 1), imbal (p ^ j) * gp p j X)) ∧
    (∀ (p a v : ℕ), p.Prime → 1 ≤ a →
      let dens : ℝ :=
        if v = 0 then (1 - 2 / (p : ℝ)) * (((p : ℝ) / ((p : ℝ) - 1)) ^ 2)
        else (p : ℝ) / ((p : ℝ) - 1)
      let cq : ℕ → ℕ → ℝ := fun q n =>
        ∑ d ∈ (Nat.gcd q n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)
      dens + ∑ j ∈ Finset.Icc 1 a,
        prim (p ^ j) * (((p ^ j : ℕ) : ℝ) * cq (p ^ j) (p ^ v) / ((Nat.totient (p ^ j) : ℝ) ^ 2)) =
        (Nat.totient (p ^ a) : ℝ) * dens * (if a ≤ v then (1 : ℝ) else 0)) ∧
    (∀ (N : ℕ), 4 ≤ N → Even N →
      (∑ d ∈ N.divisors, 2 * oddPrim d) = (Nat.totient N : ℝ) ∧
      (∀ d ∈ N.divisors,
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
          χ (-1) = -1 ∧ χ.conductor = d)).card : ℝ) = oddPrim d)) ∧
    (∀ (N : ℕ) (x : ℕ → ℝ), 4 ≤ N → Even N →
      let bN : ℝ := ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
      let xN : ℝ := ∏ p ∈ N.primeFactors, (x p) ^ (N.factorization p)
      (∑ d ∈ N.divisors,
        2 * oddPrim d * (∏ p ∈ N.primeFactors, gp p (d.factorization p) (x p))) =
        (Nat.totient N : ℝ) * bN * xN -
        bN * (x 2) * (if 4 ∣ N then 2 * (1 - x 2) else 1) *
          (∏ p ∈ N.primeFactors.erase 2, (1 - x p)))) := by
  classical
  exact ⟨fun p X hp => part1_local_euler p X hp,
    fun p a X hp ha => part2_all X hp ha,
    fun p a v hp ha => part3_ramanujan_projector p a v hp ha,
    fun N hN hEven => part4_conductor_counts N hN hEven,
    fun N x hN hEven => part5_global_diff N x hN hEven⟩
