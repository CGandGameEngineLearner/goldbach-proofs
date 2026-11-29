import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset

namespace RefuteA7c49220

private noncomputable def baseSet (n : ℕ) : Finset ℕ :=
  {u ∈ Finset.Icc ((n + 2) / 3) (2 * n / 3) |
    u.Coprime n ∧
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
    u.primeFactorsList.length = 2 ∧
    (n - u).primeFactorsList.length = 2}

private noncomputable def matchSet (n : ℕ) : Finset ℕ :=
  {u ∈ Finset.Icc ((n + 2) / 3) (2 * n / 3) |
    u.Coprime n ∧
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
    u.primeFactorsList.length = 2 ∧
    (n - u).primeFactorsList.length = 2 ∧
    u.minFac ≤ 2 * (n - u).minFac ∧
    (n - u).minFac ≤ 2 * u.minFac}

private lemma floor_cbrt_lt_iff (n m : ℕ) :
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < m ↔ n < m ^ 3 := by
  rw [Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hcube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have h1 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  constructor
  · intro h
    have hlt : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (m : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ h (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by norm_num)
    rw [hcube, ← Nat.cast_pow] at hlt
    exact Nat.cast_lt.mp hlt
  · intro h
    have hlt : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (m : ℝ) ^ (3 : ℕ) := by
      rw [hcube, ← Nat.cast_pow]
      exact Nat.cast_lt.mpr h
    rcases lt_or_ge ((n : ℝ) ^ (1 / 3 : ℝ)) (m : ℝ) with hok | hge
    · exact hok
    · have hle : (m : ℝ) ^ (3 : ℕ) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hge 3
      linarith

private lemma primeFactorsList_len_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactorsList.length = 2 := by
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp,
    Nat.primeFactorsList_prime hq]
  rfl

private lemma semiprime_decomp {u : ℕ} (hu : u.primeFactorsList.length = 2) :
    u.minFac.Prime ∧ (u / u.minFac).Prime ∧ u.minFac ≤ u / u.minFac ∧
      u.minFac * (u / u.minFac) = u := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu
    simp at hu
  have hu1 : u ≠ 1 := by
    intro h
    rw [h] at hu
    simp at hu
  have hp : u.minFac.Prime := Nat.minFac_prime hu1
  have hdvd : u.minFac ∣ u := Nat.minFac_dvd u
  have hmul : u.minFac * (u / u.minFac) = u := Nat.mul_div_cancel' hdvd
  set q := u / u.minFac
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hu0 hmul.symm
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq0
  rw [hmul] at hperm
  have hlen : q.primeFactorsList.length = 1 := by
    have h1 := hperm.length_eq
    rw [hu, List.length_append, Nat.primeFactorsList_prime hp] at h1
    simp at h1
    omega
  have hqp : q.Prime := by
    match hql : q.primeFactorsList with
    | [] => simp [hql] at hlen
    | [r] =>
      have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hql]; simp)
      have hprod := Nat.prod_primeFactorsList hq0
      rw [hql] at hprod
      have hqeq : q = r := by simpa using hprod.symm
      exact hqeq ▸ hrp
    | _ :: _ :: _ => simp [hql] at hlen
  have hle : u.minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le ⟨u.minFac, by rw [mul_comm, hmul]⟩
  exact ⟨hp, hqp, hle, hmul⟩

private lemma minFac_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p * q).minFac = p := by
  have hne1 : p * q ≠ 1 := by
    have hge : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  have hmp : (p * q).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
  have hle1 : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hmp.dvd_mul.mp hdvd with h1 | h2
  · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp h1
  · have h3 := (Nat.prime_dvd_prime_iff_eq hmp hq).mp h2
    omega

private lemma minFac_mul_four_primes {p1 p2 q1 q2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h1 : p1 ≤ q1) (h2 : p1 ≤ q2) (h3 : p1 ≤ p2) :
    ((p1 * p2) * (q1 * q2)).minFac = p1 := by
  have hne1 : (p1 * p2) * (q1 * q2) ≠ 1 := by
    have h12 : 4 ≤ p1 * p2 := Nat.mul_le_mul hp1.two_le hp2.two_le
    have h34 : 4 ≤ q1 * q2 := Nat.mul_le_mul hq1.two_le hq2.two_le
    have hge : 16 ≤ (p1 * p2) * (q1 * q2) := Nat.mul_le_mul h12 h34
    omega
  have hmp : ((p1 * p2) * (q1 * q2)).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : ((p1 * p2) * (q1 * q2)).minFac ∣ (p1 * p2) * (q1 * q2) := Nat.minFac_dvd _
  have hle1 : ((p1 * p2) * (q1 * q2)).minFac ≤ p1 :=
    Nat.minFac_le_of_dvd hp1.two_le ⟨p2 * (q1 * q2), by ring⟩
  rcases hmp.dvd_mul.mp hdvd with hL | hR
  · rcases hmp.dvd_mul.mp hL with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hmp hp1).mp h
    · have := (Nat.prime_dvd_prime_iff_eq hmp hp2).mp h
      omega
  · rcases hmp.dvd_mul.mp hR with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hmp hq1).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hmp hq2).mp h
      omega

private lemma lt_mul_div_add_one {a b : ℕ} (hb : 0 < b) :
    a < b * (a / b + 1) := by
  have hdiv := Nat.div_add_mod a b
  have hmod := Nat.mod_lt a hb
  have hmul : b * (a / b + 1) = b * (a / b) + b := by ring
  omega

private lemma mul_div_le_self (a b : ℕ) :
    b * (a / b) ≤ a := by
  have hdiv := Nat.div_add_mod a b
  omega

private lemma div_le_of_le_mul_left {a b c : ℕ} (hb : 0 < b) (h : a ≤ b * c) :
    a / b ≤ c := by
  have h1 : b * (a / b) ≤ b * c := (mul_div_le_self a b).trans h
  exact Nat.le_of_mul_le_mul_left h1 hb

private lemma card_primes_Icc_le {k a b : ℕ} (ha : 4 ^ k ≤ a) :
    k * ((Finset.Icc a b).filter Nat.Prime).card ≤ b := by
  set P := (Finset.Icc a b).filter Nat.Prime
  have hsub : P ⊆ Nat.primesLE b := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  have hpow : 4 ^ (k * P.card) ≤ 4 ^ b := by
    calc 4 ^ (k * P.card)
        = (4 ^ k) ^ P.card := by rw [pow_mul]
      _ = ∏ _p ∈ P, 4 ^ k := by simp
      _ ≤ ∏ p ∈ P, p := by
          apply Finset.prod_le_prod
          intro p hp
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          exact ha.trans hp.1.1
      _ ≤ ∏ p ∈ Nat.primesLE b, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le hsub
          intro p hp _
          exact (Nat.mem_primesLE.mp hp).2.one_le
      _ = primorial b := (primorial_eq_prod_primesLE b).symm
      _ ≤ 4 ^ b := primorial_le_four_pow b
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 4)).mp hpow

private lemma four_pow_le_mul_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i = 4 ^ m := by
    rw [Nat.sum_range_choose, show 2 ^ (2 * m) = (2 ^ 2) ^ m by rw [pow_mul]]
    norm_num
  have hle : ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i ≤
      ∑ _i ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.choose_le_centralBinom i m
  rw [hsum] at hle
  simpa using hle

private lemma eq_prod_pow_factorization_aux (k : ℕ) (S : Finset ℕ) :
    ∀ n ≤ k, n ≠ 0 → n.primeFactors ⊆ S → n = ∏ p ∈ S, p ^ n.factorization p := by
  induction k with
  | zero =>
    intro n hnk hn _
    omega
  | succ k ih =>
    intro n hnk hn hS
    by_cases h1 : n = 1
    · subst h1
      simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hdvd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hmul : p * m = n := Nat.mul_div_cancel' hdvd
      have hm0 : m ≠ 0 := by
        intro h
        rw [h, mul_zero] at hmul
        exact hn hmul.symm
      have hmk : m ≤ k := by
        have hpos : 0 < m := Nat.pos_of_ne_zero hm0
        have h2m : 2 * m ≤ n := by
          rw [← hmul]
          exact Nat.mul_le_mul_right m hp.two_le
        omega
      have hp_mem : p ∈ S := hS (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)
      have hmS : m.primeFactors ⊆ S := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        exact hS (Nat.mem_primeFactors.mpr ⟨hq.1, dvd_trans hq.2.1 ⟨p, by rw [mul_comm, hmul]⟩, hn⟩)
      have ihm := ih m hmk hm0 hmS
      have hfac : n.factorization = p.factorization + m.factorization := by
        rw [← hmul]
        exact Nat.factorization_mul hp.ne_zero hm0
      have hp_fac : n.factorization p = m.factorization p + 1 := by
        rw [hfac, Finsupp.add_apply, hp.factorization_self, add_comm]
      have hother : ∀ q ∈ S.erase p, q ^ n.factorization q = q ^ m.factorization q := by
        intro q hq
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        by_cases hq1 : q = 1
        · subst hq1
          simp
        · have hndvd : ¬ q ∣ p := by
            rw [Nat.dvd_prime hp]
            omega
          have hpq0 : p.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
          rw [hfac, Finsupp.add_apply, hpq0, zero_add]
      calc n = p * m := hmul.symm
        _ = p * ∏ q ∈ S, q ^ m.factorization q := by rw [← ihm]
        _ = p * (p ^ m.factorization p * ∏ q ∈ S.erase p, q ^ m.factorization q) := by
            rw [← Finset.mul_prod_erase S (fun q => q ^ m.factorization q) hp_mem]
        _ = p ^ (m.factorization p + 1) * ∏ q ∈ S.erase p, q ^ m.factorization q := by
            rw [pow_succ']
            ring
        _ = p ^ n.factorization p * ∏ q ∈ S.erase p, q ^ n.factorization q := by
            rw [hp_fac, Finset.prod_congr rfl hother]
        _ = ∏ q ∈ S, q ^ n.factorization q :=
            Finset.mul_prod_erase S (fun q => q ^ n.factorization q) hp_mem

private lemma eq_prod_pow_factorization (n : ℕ) (S : Finset ℕ) :
    n ≠ 0 → n.primeFactors ⊆ S → n = ∏ p ∈ S, p ^ n.factorization p :=
  eq_prod_pow_factorization_aux n S n le_rfl

private lemma centralBinom_le_pow_primesLE (m : ℕ) (hm : 0 < m) :
    (2 * m).choose m ≤ (2 * m) ^ (Nat.primesLE (2 * m)).card := by
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hsub : ((2 * m).choose m).primeFactors ⊆ Nat.primesLE (2 * m) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    have hdvd_fact : p ∣ (2 * m).factorial := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      exact dvd_trans hp.2.1 ⟨m.factorial * (2 * m - m).factorial, by linarith⟩
    exact ⟨hp.1.dvd_factorial.mp hdvd_fact, hp.1⟩
  have hprod := eq_prod_pow_factorization ((2 * m).choose m) (Nat.primesLE (2 * m)) hpos.ne' hsub
  calc (2 * m).choose m
      = ∏ p ∈ Nat.primesLE (2 * m), p ^ ((2 * m).choose m).factorization p := hprod
    _ ≤ ∏ _p ∈ Nat.primesLE (2 * m), (2 * m) := by
        apply Finset.prod_le_prod
        intro p _
        exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * m) ^ (Nat.primesLE (2 * m)).card := by simp

private lemma primesLE_lower_of_four_pow {m r : ℕ} (hm : 0 < m) (_hr : 1 ≤ r) (hle : 2 * m ≤ 4 ^ r) :
    m ≤ r * (Nat.primesLE (2 * m)).card + r + 1 := by
  have hstep1 : 4 ^ m ≤ (4 ^ r + 1) * (4 ^ r) ^ (Nat.primesLE (2 * m)).card := by
    calc 4 ^ m
        ≤ (2 * m + 1) * (2 * m).choose m := four_pow_le_mul_centralBinom m
      _ ≤ (4 ^ r + 1) * (2 * m) ^ (Nat.primesLE (2 * m)).card :=
          Nat.mul_le_mul (by omega) (centralBinom_le_pow_primesLE m hm)
      _ ≤ (4 ^ r + 1) * (4 ^ r) ^ (Nat.primesLE (2 * m)).card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
  have h4r : 4 ^ r + 1 ≤ 4 ^ (r + 1) := by
    have hge1 : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
    rw [pow_succ]
    omega
  have hstep2 : 4 ^ m ≤ 4 ^ (r * (Nat.primesLE (2 * m)).card + r + 1) := by
    calc 4 ^ m
        ≤ (4 ^ r + 1) * (4 ^ r) ^ (Nat.primesLE (2 * m)).card := hstep1
      _ ≤ 4 ^ (r + 1) * 4 ^ (r * (Nat.primesLE (2 * m)).card) := by
          rw [← pow_mul]
          exact Nat.mul_le_mul_right _ h4r
      _ = 4 ^ (r * (Nat.primesLE (2 * m)).card + r + 1) := by
          rw [← pow_add, show r + 1 + r * (Nat.primesLE (2 * m)).card =
            r * (Nat.primesLE (2 * m)).card + r + 1 by ring]
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 4)).mp hstep2

private lemma primesLE_split_le (a b : ℕ) :
    (Nat.primesLE b).card ≤ a + ((Finset.Icc a b).filter Nat.Prime).card := by
  have hsub : Nat.primesLE b ⊆ Finset.range a ∪ (Finset.Icc a b).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [Finset.mem_union]
    by_cases hlt : p < a
    · left
      exact Finset.mem_range.mpr hlt
    · right
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hp.1⟩, hp.2⟩
  calc (Nat.primesLE b).card
      ≤ (Finset.range a ∪ (Finset.Icc a b).filter Nat.Prime).card := Finset.card_le_card hsub
    _ ≤ (Finset.range a).card + ((Finset.Icc a b).filter Nat.Prime).card := Finset.card_union_le _ _
    _ = a + ((Finset.Icc a b).filter Nat.Prime).card := by simp

private lemma primesLE_le_add_Ioc (a b : ℕ) :
    (Nat.primesLE b).card ≤ (Nat.primesLE a).card + ((Finset.Ioc a b).filter Nat.Prime).card := by
  have hsub : Nat.primesLE b ⊆ Nat.primesLE a ∪ (Finset.Ioc a b).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [Finset.mem_union]
    by_cases hle : p ≤ a
    · left
      exact Nat.mem_primesLE.mpr ⟨hle, hp.2⟩
    · right
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, hp.1⟩, hp.2⟩
  calc (Nat.primesLE b).card
      ≤ (Nat.primesLE a ∪ (Finset.Ioc a b).filter Nat.Prime).card := Finset.card_le_card hsub
    _ ≤ (Nat.primesLE a).card + ((Finset.Ioc a b).filter Nat.Prime).card := Finset.card_union_le _ _

private lemma linear_le_four_pow_three (d : ℕ) (hd : 3 ≤ d) :
    4 * d + 9 ≤ 4 ^ d := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases h3 : 3 ≤ n
    · have hih := ih h3
      rw [pow_succ]
      omega
    · have hn : n = 2 := by omega
      subst hn
      norm_num

private lemma linear_le_four_pow_seven (d : ℕ) (hd : 7 ≤ d) :
    336 * d + 504 ≤ 4 ^ d := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases h7 : 7 ≤ n
    · have hih := ih h7
      rw [pow_succ]
      omega
    · have hn : n = 6 := by omega
      subst hn
      norm_num

private lemma card_primes_Ioc_four_pow_ge {r : ℕ} (hr : 20 ≤ r) :
    4 ^ (r - 2) ≤ r * ((Finset.Ioc (4 ^ (r - 1)) (4 ^ r)).filter Nat.Prime).card := by
  set IocP := (Finset.Ioc (4 ^ (r - 1)) (4 ^ r)).filter Nat.Prime
  set s := 3 * r / 4
  have hlow : 2 * 4 ^ (r - 1) ≤ r * (Nat.primesLE (4 ^ r)).card + r + 1 := by
    have hm : 0 < 2 * 4 ^ (r - 1) := by positivity
    have h2m : 2 * (2 * 4 ^ (r - 1)) = 4 ^ r := by
      have h1 : 4 * 4 ^ (r - 1) = 4 ^ r := by
        conv_rhs => rw [show r = r - 1 + 1 by omega, pow_succ]
        ring
      omega
    have h := primesLE_lower_of_four_pow hm (by omega : 1 ≤ r) (by omega : 2 * (2 * 4 ^ (r - 1)) ≤ 4 ^ r)
    simpa [h2m] using h
  have hsplit := primesLE_split_le (4 ^ s) (4 ^ (r - 1))
  have hicc := card_primes_Icc_le (k := s) (a := 4 ^ s) (b := 4 ^ (r - 1)) le_rfl
  have h2r3s : 2 * r ≤ 3 * s := by omega
  have hup_icc : 2 * r * ((Finset.Icc (4 ^ s) (4 ^ (r - 1))).filter Nat.Prime).card ≤ 3 * 4 ^ (r - 1) := by
    calc 2 * r * ((Finset.Icc (4 ^ s) (4 ^ (r - 1))).filter Nat.Prime).card
        ≤ 3 * s * ((Finset.Icc (4 ^ s) (4 ^ (r - 1))).filter Nat.Prime).card :=
          Nat.mul_le_mul_right _ h2r3s
      _ = 3 * (s * ((Finset.Icc (4 ^ s) (4 ^ (r - 1))).filter Nat.Prime).card) := by ring
      _ ≤ 3 * 4 ^ (r - 1) := Nat.mul_le_mul_left 3 hicc
  have htail : r * 4 ^ s + r + 1 ≤ 4 ^ (r - 2) := by
    set d := r - 2 - s
    have hd3 : 3 ≤ d := by omega
    have hrle : r + 1 ≤ 4 * d + 9 := by omega
    have hpowd : r + 1 ≤ 4 ^ d := hrle.trans (linear_le_four_pow_three d hd3)
    have hds : d + s = r - 2 := by omega
    have hs3 : 3 ≤ s := by omega
    have hr_le_4s : r + 1 ≤ 4 ^ s :=
      (by omega : r + 1 ≤ 4 * s + 9).trans (linear_le_four_pow_three s hs3)
    calc r * 4 ^ s + r + 1
        ≤ r * 4 ^ s + 4 ^ s := by omega
      _ = (r + 1) * 4 ^ s := by ring
      _ ≤ 4 ^ d * 4 ^ s := Nat.mul_le_mul_right _ hpowd
      _ = 4 ^ (r - 2) := by rw [← pow_add, hds]
  have hdiff := primesLE_le_add_Ioc (4 ^ (r - 1)) (4 ^ r)
  have h4pow : 4 ^ (r - 1) = 4 * 4 ^ (r - 2) := by
    conv_lhs => rw [show r - 1 = r - 2 + 1 by omega, pow_succ]
    ring
  have hup_all : 2 * r * (Nat.primesLE (4 ^ (r - 1))).card ≤ 2 * r * 4 ^ s + 3 * 4 ^ (r - 1) := by
    calc 2 * r * (Nat.primesLE (4 ^ (r - 1))).card
        ≤ 2 * r * (4 ^ s + ((Finset.Icc (4 ^ s) (4 ^ (r - 1))).filter Nat.Prime).card) :=
          Nat.mul_le_mul_left _ hsplit
      _ = 2 * r * 4 ^ s + 2 * r * ((Finset.Icc (4 ^ s) (4 ^ (r - 1))).filter Nat.Prime).card := by
          ring
      _ ≤ 2 * r * 4 ^ s + 3 * 4 ^ (r - 1) := Nat.add_le_add_left hup_icc _
  have h1 : 4 * 4 ^ (r - 1) ≤ 2 * r * (Nat.primesLE (4 ^ r)).card + 2 * r + 2 := by
    calc 4 * 4 ^ (r - 1)
        = 2 * (2 * 4 ^ (r - 1)) := by ring
      _ ≤ 2 * (r * (Nat.primesLE (4 ^ r)).card + r + 1) := Nat.mul_le_mul_left 2 hlow
      _ = 2 * r * (Nat.primesLE (4 ^ r)).card + 2 * r + 2 := by ring
  have h2 : 2 * r * (Nat.primesLE (4 ^ r)).card ≤
      2 * r * (Nat.primesLE (4 ^ (r - 1))).card + 2 * r * IocP.card := by
    calc 2 * r * (Nat.primesLE (4 ^ r)).card
        ≤ 2 * r * ((Nat.primesLE (4 ^ (r - 1))).card + IocP.card) := Nat.mul_le_mul_left _ hdiff
      _ = 2 * r * (Nat.primesLE (4 ^ (r - 1))).card + 2 * r * IocP.card := by ring
  have h2s : 2 * r * 4 ^ s = 2 * (r * 4 ^ s) := by ring
  have h2p : 2 * r * IocP.card = 2 * (r * IocP.card) := by ring
  omega

private lemma card_primes_triple_ge {m r : ℕ} (hr : 32 ≤ r)
    (hlo : 4 ^ (r - 1) ≤ 6 * m) (hhi : 6 * m ≤ 4 ^ r) :
    m ≤ 14 * r * ((Finset.Ioc (2 * m) (6 * m)).filter Nat.Prime).card := by
  set IocP := (Finset.Ioc (2 * m) (6 * m)).filter Nat.Prime
  set s := 3 * r / 4
  have hmpos : 0 < 3 * m := by
    have : 1 ≤ 4 ^ (r - 1) := Nat.one_le_pow _ 4 (by norm_num)
    omega
  have hlow : 3 * m ≤ r * (Nat.primesLE (6 * m)).card + r + 1 := by
    have h := primesLE_lower_of_four_pow hmpos (by omega : 1 ≤ r) (by omega : 2 * (3 * m) ≤ 4 ^ r)
    simpa [show 2 * (3 * m) = 6 * m by ring] using h
  have hsplit := primesLE_split_le (4 ^ s) (2 * m)
  have hicc := card_primes_Icc_le (k := s) (a := 4 ^ s) (b := 2 * m) le_rfl
  have h7r10s : 7 * r ≤ 10 * s := by omega
  have hup_icc : 7 * r * ((Finset.Icc (4 ^ s) (2 * m)).filter Nat.Prime).card ≤ 20 * m := by
    calc 7 * r * ((Finset.Icc (4 ^ s) (2 * m)).filter Nat.Prime).card
        ≤ 10 * s * ((Finset.Icc (4 ^ s) (2 * m)).filter Nat.Prime).card :=
          Nat.mul_le_mul_right _ h7r10s
      _ = 10 * (s * ((Finset.Icc (4 ^ s) (2 * m)).filter Nat.Prime).card) := by ring
      _ ≤ 10 * (2 * m) := Nat.mul_le_mul_left 10 hicc
      _ = 20 * m := by ring
  have htail : 2 * (7 * r * 4 ^ s + 7 * r + 7) ≤ m := by
    set d := r - 1 - s
    have hd7 : 7 ≤ d := by omega
    have h84 : 84 * (r + 2) ≤ 336 * d + 504 := by omega
    have hpowd : 84 * (r + 2) ≤ 4 ^ d := h84.trans (linear_le_four_pow_seven d hd7)
    have hds : d + s = r - 1 := by omega
    have hs3 : 3 ≤ s := by omega
    have hr1 : r + 1 ≤ 4 ^ s :=
      (by omega : r + 1 ≤ 4 * s + 9).trans (linear_le_four_pow_three s hs3)
    have h12 : 12 * (7 * r * 4 ^ s + 7 * r + 7) ≤ 4 ^ (r - 1) := by
      calc 12 * (7 * r * 4 ^ s + 7 * r + 7)
          ≤ 12 * (7 * r * 4 ^ s + 7 * 4 ^ s + 7 * 4 ^ s) := by omega
        _ = 84 * (r + 2) * 4 ^ s := by ring
        _ ≤ 4 ^ d * 4 ^ s := Nat.mul_le_mul_right _ hpowd
        _ = 4 ^ (r - 1) := by rw [← pow_add, hds]
    omega
  have hdiff := primesLE_le_add_Ioc (2 * m) (6 * m)
  have hup_all : 7 * r * (Nat.primesLE (2 * m)).card ≤ 7 * r * 4 ^ s + 20 * m := by
    calc 7 * r * (Nat.primesLE (2 * m)).card
        ≤ 7 * r * (4 ^ s + ((Finset.Icc (4 ^ s) (2 * m)).filter Nat.Prime).card) :=
          Nat.mul_le_mul_left _ hsplit
      _ = 7 * r * 4 ^ s + 7 * r * ((Finset.Icc (4 ^ s) (2 * m)).filter Nat.Prime).card := by ring
      _ ≤ 7 * r * 4 ^ s + 20 * m := Nat.add_le_add_left hup_icc _
  have h1 : 21 * m ≤ 7 * r * (Nat.primesLE (6 * m)).card + 7 * r + 7 := by
    calc 21 * m
        = 7 * (3 * m) := by ring
      _ ≤ 7 * (r * (Nat.primesLE (6 * m)).card + r + 1) := Nat.mul_le_mul_left 7 hlow
      _ = 7 * r * (Nat.primesLE (6 * m)).card + 7 * r + 7 := by ring
  have h2 : 7 * r * (Nat.primesLE (6 * m)).card ≤
      7 * r * (Nat.primesLE (2 * m)).card + 7 * r * IocP.card := by
    calc 7 * r * (Nat.primesLE (6 * m)).card
        ≤ 7 * r * ((Nat.primesLE (2 * m)).card + IocP.card) := Nat.mul_le_mul_left _ hdiff
      _ = 7 * r * (Nat.primesLE (2 * m)).card + 7 * r * IocP.card := by ring
  have h14 : 2 * (7 * r * IocP.card) = 14 * r * IocP.card := by ring
  omega

private lemma card_primes_triple_of_bounds {m R : ℕ}
    (hlo : 4 ^ 32 ≤ 6 * m) (hhi : 6 * m ≤ 4 ^ R) :
    m ≤ 14 * R * ((Finset.Ioc (2 * m) (6 * m)).filter Nat.Prime).card := by
  set r := Nat.log 4 (6 * m - 1) + 1
  have hsub_ne : 6 * m - 1 ≠ 0 := by
    have : 2 ≤ 4 ^ 32 := by norm_num
    omega
  have hr_ge : 32 ≤ r := by
    have h31 : 4 ^ 31 ≤ 6 * m - 1 := by
      have : 4 ^ 31 + 1 ≤ 4 ^ 32 := by norm_num
      omega
    have hlog : 31 ≤ Nat.log 4 (6 * m - 1) :=
      (Nat.le_log_iff_pow_le (by norm_num : 1 < 4) hsub_ne).mpr h31
    omega
  have hr_le : r ≤ R := by
    have hlt : 6 * m - 1 < 4 ^ R := by omega
    have hlog : Nat.log 4 (6 * m - 1) < R :=
      (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 4) hsub_ne).mpr hlt
    omega
  have hr_lo : 4 ^ (r - 1) ≤ 6 * m := by
    have h1 : 4 ^ (Nat.log 4 (6 * m - 1)) ≤ 6 * m - 1 := Nat.pow_log_le_self 4 hsub_ne
    have h2 : r - 1 = Nat.log 4 (6 * m - 1) := by omega
    rw [h2]
    omega
  have hr_hi : 6 * m ≤ 4 ^ r := by
    have h1 : 6 * m - 1 < 4 ^ r := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (6 * m - 1)
    omega
  calc m
      ≤ 14 * r * ((Finset.Ioc (2 * m) (6 * m)).filter Nat.Prime).card :=
        card_primes_triple_ge hr_ge hr_lo hr_hi
    _ ≤ 14 * R * ((Finset.Ioc (2 * m) (6 * m)).filter Nat.Prime).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 14 hr_le)

private def pBlock (j : ℕ) : Finset ℕ :=
  (Finset.Ioc (4 ^ (j - 1)) (4 ^ j)).filter Nat.Prime

private def tBlock (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 * m) (6 * m)).filter Nat.Prime

private def evenRange (k : ℕ) : Finset ℕ :=
  (Finset.Icc (4 ^ (30 * k)) (16 * 4 ^ (30 * k))).filter Even

private lemma lower_bound_sum_baseSet {k : ℕ} (hk : 100 ≤ k) :
    4 ^ (60 * k - 6) ≤ 12000000 * k ^ 2 * ∑ n ∈ evenRange k, (baseSet n).card := by
  set X := 4 ^ (30 * k)
  let J1 := Finset.Icc (10 * k + 3) (12 * k)
  let J3 := Finset.Icc (13 * k) (14 * k)
  let m2 := fun p1 : ℕ => X / (2 * p1) + 1
  let m4 := fun u q1 : ℕ => u / (4 * q1) + 1
  let Q := J1.sigma fun j1 =>
    (pBlock j1).sigma fun p1 =>
      (tBlock (m2 p1)).sigma fun p2 =>
        J3.sigma fun j3 =>
          (pBlock j3).sigma fun q1 =>
            tBlock (m4 (p1 * p2) q1)
  let T := (evenRange k).sigma fun n => baseSet n
  have hQ_le_T : Q.card ≤ T.card := by
    let f : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) :=
      fun ⟨_, p1, p2, _, q1, q2⟩ => ⟨p1 * p2 + q1 * q2, p1 * p2⟩
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      rcases x with ⟨j1, p1, p2, j3, q1, q2⟩
      dsimp only [Q, T, f, J1, J3, pBlock, tBlock] at hx ⊢
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨hj1_lo, hj1_hi⟩, ⟨⟨hp1_lo, hp1_hi⟩, hp1_p⟩,
        ⟨⟨hp2_lo, hp2_hi⟩, hp2_p⟩, ⟨hj3_lo, hj3_hi⟩,
        ⟨⟨hq1_lo, hq1_hi⟩, hq1_p⟩, ⟨⟨hq2_lo, hq2_hi⟩, hq2_p⟩⟩
      set u := p1 * p2
      set v := q1 * q2
      set n := u + v
      have hp1_gt : 4 ^ (10 * k + 2) < p1 :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hp1_lo
      have hp1_le : p1 ≤ 4 ^ (12 * k) :=
        hp1_hi.trans (Nat.pow_le_pow_right (by norm_num) hj1_hi)
      have hq1_gt : 4 ^ (13 * k - 1) < q1 :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hq1_lo
      have hq1_le : q1 ≤ 4 ^ (14 * k) :=
        hq1_hi.trans (Nat.pow_le_pow_right (by norm_num) hj3_hi)
      have hu_gt : X < u := by
        have h1 : X < 2 * p1 * m2 p1 := lt_mul_div_add_one (by have := hp1_p.pos; omega)
        have h2 : 2 * p1 * m2 p1 < p1 * p2 := by
          have : p1 * (2 * m2 p1) < p1 * p2 := Nat.mul_lt_mul_of_pos_left hp2_lo hp1_p.pos
          linarith
        exact h1.trans h2
      have hu_lt : u < 4 * X := by
        have h1 : 2 * p1 * (X / (2 * p1)) ≤ X := mul_div_le_self X (2 * p1)
        have h2 : p1 * p2 ≤ p1 * (6 * m2 p1) := Nat.mul_le_mul_left p1 hp2_hi
        have h3 : p1 * (6 * m2 p1) = 3 * (2 * p1 * (X / (2 * p1))) + 6 * p1 := by
          dsimp [m2]
          ring
        have h6p1 : 6 * p1 < X := by
          have h4 : 4 ^ (12 * k + 2) < 4 ^ (30 * k) :=
            Nat.pow_lt_pow_right (by norm_num) (by omega)
          have h5 : 6 * 4 ^ (12 * k) ≤ 4 ^ (12 * k + 2) := by
            rw [pow_add, show (4 : ℕ) ^ 2 = 16 by norm_num]
            omega
          have : 6 * p1 ≤ 6 * 4 ^ (12 * k) := Nat.mul_le_mul_left 6 hp1_le
          omega
        omega
      have hv_gt : u < 2 * v := by
        have h1 : u < 4 * q1 * m4 u q1 := lt_mul_div_add_one (by have := hq1_p.pos; omega)
        have h2 : 4 * q1 * m4 u q1 < 2 * (q1 * q2) := by
          have : 2 * q1 * (2 * m4 u q1) < 2 * q1 * q2 :=
            Nat.mul_lt_mul_of_pos_left hq2_lo (by have := hq1_p.pos; omega)
          linarith
        exact h1.trans h2
      have hv_le : v + 2 ≤ 2 * u := by
        have h1 : 4 * q1 * (u / (4 * q1)) ≤ u := mul_div_le_self u (4 * q1)
        have h2 : 2 * (q1 * q2) ≤ 2 * (q1 * (6 * m4 u q1)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q1 hq2_hi)
        have h3 : 2 * (q1 * (6 * m4 u q1)) = 3 * (4 * q1 * (u / (4 * q1))) + 12 * q1 := by
          dsimp [m4]
          ring
        have h12q1 : 12 * q1 + 4 ≤ u := by
          have h4 : 4 ^ (14 * k + 2) < 4 ^ (30 * k) :=
            Nat.pow_lt_pow_right (by norm_num) (by omega)
          have h5 : 12 * 4 ^ (14 * k) + 4 ≤ 4 ^ (14 * k + 2) := by
            rw [pow_add, show (4 : ℕ) ^ 2 = 16 by norm_num]
            have hge1 : 1 ≤ 4 ^ (14 * k) := Nat.one_le_pow _ 4 (by norm_num)
            omega
          have : 12 * q1 ≤ 12 * 4 ^ (14 * k) := Nat.mul_le_mul_left 12 hq1_le
          omega
        omega
      have hm4_ge : 4 ^ (16 * k - 1) ≤ m4 u q1 := by
        have h1 : 4 ^ (30 * k) < 4 * q1 * m4 u q1 :=
          hu_gt.trans (lt_mul_div_add_one (by have := hq1_p.pos; omega))
        have h2 : 4 * q1 * m4 u q1 ≤ 4 ^ (14 * k + 1) * m4 u q1 := by
          apply Nat.mul_le_mul_right
          rw [pow_succ]
          have : q1 * 4 ≤ 4 ^ (14 * k) * 4 := Nat.mul_le_mul_right 4 hq1_le
          linarith
        have h3 : 4 ^ (14 * k + 1) * 4 ^ (16 * k - 1) = 4 ^ (30 * k) := by
          rw [← pow_add, show 14 * k + 1 + (16 * k - 1) = 30 * k by omega]
        have h4 : 4 ^ (14 * k + 1) * 4 ^ (16 * k - 1) < 4 ^ (14 * k + 1) * m4 u q1 := by omega
        exact (Nat.lt_of_mul_lt_mul_left h4).le
      have hq2_gt : 4 ^ (16 * k - 1) < q2 := by omega
      have hq2_le : q2 ≤ 4 ^ (17 * k + 3) := by
        have h1 : u / (4 * q1) ≤ 4 ^ (17 * k + 1) := by
          apply div_le_of_le_mul_left (by have := hq1_p.pos; omega)
          have hmul1 : 4 * 4 ^ (13 * k - 1) ≤ 4 * q1 := Nat.mul_le_mul_left 4 hq1_gt.le
          have hmul2 : 4 ^ (30 * k + 1) = 4 * 4 ^ (13 * k - 1) * 4 ^ (17 * k + 1) := by
            have : 4 * 4 ^ (13 * k - 1) = 4 ^ (13 * k) := by
              conv_rhs => rw [show 13 * k = (13 * k - 1) + 1 by omega, pow_succ]
              ring
            rw [this, ← pow_add, show 13 * k + (17 * k + 1) = 30 * k + 1 by omega]
          have h4X : 4 * X = 4 ^ (30 * k + 1) := by
            dsimp [X]
            rw [pow_succ]
            ring
          calc u ≤ 4 * X := hu_lt.le
            _ = 4 * 4 ^ (13 * k - 1) * 4 ^ (17 * k + 1) := by rw [h4X, hmul2]
            _ ≤ 4 * q1 * 4 ^ (17 * k + 1) := Nat.mul_le_mul_right _ hmul1
        have h2 : 6 * (4 ^ (17 * k + 1) + 1) ≤ 4 ^ (17 * k + 3) := by
          set e := 17 * k + 1
          have he : 17 * k + 3 = e + 2 := by omega
          have hpow : 4 ^ (e + 2) = 16 * 4 ^ e := by rw [pow_add]; ring
          have hge1 : 1 ≤ 4 ^ e := Nat.one_le_pow e 4 (by norm_num)
          rw [he, hpow]
          omega
        dsimp [m4] at hq2_hi
        omega
      have hp2_gt : 4 ^ (18 * k - 1) < p2 := by
        have h1 : 4 ^ (30 * k) < 2 * p1 * m2 p1 := lt_mul_div_add_one (by have := hp1_p.pos; omega)
        have h2 : 2 * p1 * m2 p1 ≤ 4 ^ (12 * k + 1) * m2 p1 := by
          apply Nat.mul_le_mul_right
          rw [pow_succ]
          have : 2 * p1 ≤ 4 * 4 ^ (12 * k) := by omega
          linarith
        have h3 : 4 ^ (12 * k + 1) * 4 ^ (18 * k - 1) = 4 ^ (30 * k) := by
          rw [← pow_add, show 12 * k + 1 + (18 * k - 1) = 30 * k by omega]
        have h4 : 4 ^ (12 * k + 1) * 4 ^ (18 * k - 1) < 4 ^ (12 * k + 1) * m2 p1 := by omega
        have hm2 : 4 ^ (18 * k - 1) < m2 p1 := Nat.lt_of_mul_lt_mul_left h4
        omega
      have hchain1 : p1 < q1 :=
        lt_of_le_of_lt hp1_le (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) hq1_gt.le)
      have hchain2 : q1 < q2 :=
        lt_of_le_of_lt hq1_le (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) hq2_gt.le)
      have hchain3 : q2 < p2 :=
        lt_of_le_of_lt hq2_le (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) hp2_gt.le)
      have hp1_gt2 : 2 < p1 := by
        have : 4 ^ 1 ≤ 4 ^ (10 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this
        omega
      have hodd_p1 : Odd p1 := hp1_p.odd_of_ne_two (by omega)
      have hodd_p2 : Odd p2 := hp2_p.odd_of_ne_two (by omega)
      have hodd_q1 : Odd q1 := hq1_p.odd_of_ne_two (by omega)
      have hodd_q2 : Odd q2 := hq2_p.odd_of_ne_two (by omega)
      have heven_n : Even n := by
        rcases hodd_p1 with ⟨a1, ha1⟩
        rcases hodd_p2 with ⟨a2, ha2⟩
        rcases hodd_q1 with ⟨b1, hb1⟩
        rcases hodd_q2 with ⟨b2, hb2⟩
        refine ⟨2 * a1 * a2 + a1 + a2 + 2 * b1 * b2 + b1 + b2 + 1, ?_⟩
        dsimp [n, u, v]
        rw [ha1, ha2, hb1, hb2]
        ring
      have hn_mem : n ∈ evenRange k := by
        rw [evenRange, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, heven_n⟩
      have hcop_uv : u.Coprime v := by
        have c11 : p1.Coprime q1 := (Nat.coprime_primes hp1_p hq1_p).mpr (by omega)
        have c12 : p1.Coprime q2 := (Nat.coprime_primes hp1_p hq2_p).mpr (by omega)
        have c21 : p2.Coprime q1 := (Nat.coprime_primes hp2_p hq1_p).mpr (by omega)
        have c22 : p2.Coprime q2 := (Nat.coprime_primes hp2_p hq2_p).mpr (by omega)
        exact (c11.mul_right c12).mul_left (c21.mul_right c22)
      have hcop_un : u.Coprime n := Nat.coprime_self_add_right.mpr hcop_uv
      have hminfac : (u * (n - u)).minFac = p1 := by
        rw [show n - u = v by omega]
        exact minFac_mul_four_primes hp1_p hp2_p hq1_p hq2_p (by omega) (by omega) (by omega)
      have hcbrt : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac := by
        rw [hminfac, floor_cbrt_lt_iff]
        have hp1_3 : 4 ^ (30 * k + 6) < p1 ^ 3 := by
          calc 4 ^ (30 * k + 6)
              = (4 ^ (10 * k + 2)) ^ 3 := by
                rw [← pow_mul, show (10 * k + 2) * 3 = 30 * k + 6 by omega]
            _ < p1 ^ 3 := Nat.pow_lt_pow_left hp1_gt (by norm_num)
        have hn_lt : n < 16 * X := by omega
        have h16X : 16 * X = 4 ^ (30 * k + 2) := by
          dsimp [X]
          rw [pow_add]
          ring
        have hle4 : 4 ^ (30 * k + 2) ≤ 4 ^ (30 * k + 6) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hu_mem : u ∈ baseSet n := by
        rw [baseSet, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, hcop_un, hcbrt,
          primeFactorsList_len_mul_primes hp1_p hp2_p, ?_⟩
        rw [show n - u = v by omega]
        exact primeFactorsList_len_mul_primes hq1_p hq2_p
      exact Finset.mem_sigma.mpr ⟨hn_mem, hu_mem⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      rcases x with ⟨j1, p1, p2, j3, q1, q2⟩
      rcases y with ⟨j1', p1', p2', j3', q1', q2'⟩
      dsimp only [Q, J1, J3, pBlock, tBlock] at hx hy
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hx hy
      rcases hx with ⟨⟨hj1_lo, hj1_hi⟩, ⟨⟨hp1_lo, hp1_hi⟩, hp1_p⟩,
        ⟨⟨hp2_lo, _⟩, hp2_p⟩, ⟨hj3_lo, hj3_hi⟩,
        ⟨⟨hq1_lo, hq1_hi⟩, hq1_p⟩, ⟨⟨hq2_lo, _⟩, hq2_p⟩⟩
      rcases hy with ⟨⟨hj1'_lo, hj1'_hi⟩, ⟨⟨hp1'_lo, hp1'_hi⟩, hp1'_p⟩,
        ⟨⟨hp2'_lo, _⟩, hp2'_p⟩, ⟨hj3'_lo, hj3'_hi⟩,
        ⟨⟨hq1'_lo, hq1'_hi⟩, hq1'_p⟩, ⟨⟨hq2'_lo, _⟩, hq2'_p⟩⟩
      have heq_u : p1 * p2 = p1' * p2' := by
        have h2 := congrArg (fun s => s.2) hxy
        simpa [f] using h2
      have heq_n : p1 * p2 + q1 * q2 = p1' * p2' + q1' * q2' := by
        have h1 := congrArg (fun s => s.1) hxy
        simpa [f] using h1
      have heq_v : q1 * q2 = q1' * q2' := by omega
      have hlt_p : p1 < p2 := by
        have hp1_le : p1 ≤ 4 ^ (12 * k) := hp1_hi.trans (Nat.pow_le_pow_right (by norm_num) hj1_hi)
        have h1 : 4 ^ (30 * k) < 2 * p1 * m2 p1 := lt_mul_div_add_one (by have := hp1_p.pos; omega)
        have h2 : 2 * p1 * m2 p1 ≤ 4 ^ (12 * k + 1) * m2 p1 := by
          apply Nat.mul_le_mul_right
          rw [pow_succ]
          have : 2 * p1 ≤ 4 * 4 ^ (12 * k) := by omega
          linarith
        have h3 : 4 ^ (12 * k + 1) * 4 ^ (18 * k - 1) = 4 ^ (30 * k) := by
          rw [← pow_add, show 12 * k + 1 + (18 * k - 1) = 30 * k by omega]
        have hm2 : 4 ^ (18 * k - 1) < m2 p1 :=
          Nat.lt_of_mul_lt_mul_left (by omega : 4 ^ (12 * k + 1) * 4 ^ (18 * k - 1) < 4 ^ (12 * k + 1) * m2 p1)
        have : 4 ^ (12 * k) < 4 ^ (18 * k - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have hlt_p' : p1' < p2' := by
        have hp1_le : p1' ≤ 4 ^ (12 * k) := hp1'_hi.trans (Nat.pow_le_pow_right (by norm_num) hj1'_hi)
        have h1 : 4 ^ (30 * k) < 2 * p1' * m2 p1' := lt_mul_div_add_one (by have := hp1'_p.pos; omega)
        have h2 : 2 * p1' * m2 p1' ≤ 4 ^ (12 * k + 1) * m2 p1' := by
          apply Nat.mul_le_mul_right
          rw [pow_succ]
          have : 2 * p1' ≤ 4 * 4 ^ (12 * k) := by omega
          linarith
        have h3 : 4 ^ (12 * k + 1) * 4 ^ (18 * k - 1) = 4 ^ (30 * k) := by
          rw [← pow_add, show 12 * k + 1 + (18 * k - 1) = 30 * k by omega]
        have hm2 : 4 ^ (18 * k - 1) < m2 p1' :=
          Nat.lt_of_mul_lt_mul_left (by omega : 4 ^ (12 * k + 1) * 4 ^ (18 * k - 1) < 4 ^ (12 * k + 1) * m2 p1')
        have : 4 ^ (12 * k) < 4 ^ (18 * k - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have hu_gt : X < p1 * p2 := by
        have h1 : X < 2 * p1 * m2 p1 := lt_mul_div_add_one (by have := hp1_p.pos; omega)
        have h2 : 2 * p1 * m2 p1 < p1 * p2 := by
          have : p1 * (2 * m2 p1) < p1 * p2 := Nat.mul_lt_mul_of_pos_left hp2_lo hp1_p.pos
          linarith
        exact h1.trans h2
      have hlt_q : q1 < q2 := by
        have hq1_le : q1 ≤ 4 ^ (14 * k) := hq1_hi.trans (Nat.pow_le_pow_right (by norm_num) hj3_hi)
        have h1 : 4 ^ (30 * k) < 4 * q1 * m4 (p1 * p2) q1 :=
          hu_gt.trans (lt_mul_div_add_one (by have := hq1_p.pos; omega))
        have h2 : 4 * q1 * m4 (p1 * p2) q1 ≤ 4 ^ (14 * k + 1) * m4 (p1 * p2) q1 := by
          apply Nat.mul_le_mul_right
          rw [pow_succ]
          have : q1 * 4 ≤ 4 ^ (14 * k) * 4 := Nat.mul_le_mul_right 4 hq1_le
          linarith
        have h3 : 4 ^ (14 * k + 1) * 4 ^ (16 * k - 1) = 4 ^ (30 * k) := by
          rw [← pow_add, show 14 * k + 1 + (16 * k - 1) = 30 * k by omega]
        have hm4 : 4 ^ (16 * k - 1) < m4 (p1 * p2) q1 :=
          Nat.lt_of_mul_lt_mul_left (by omega : 4 ^ (14 * k + 1) * 4 ^ (16 * k - 1) < 4 ^ (14 * k + 1) * m4 (p1 * p2) q1)
        have : 4 ^ (14 * k) < 4 ^ (16 * k - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have hlt_q' : q1' < q2' := by
        have hq1_le : q1' ≤ 4 ^ (14 * k) := hq1'_hi.trans (Nat.pow_le_pow_right (by norm_num) hj3'_hi)
        have h1 : 4 ^ (30 * k) < 4 * q1' * m4 (p1' * p2') q1' :=
          (by rw [← heq_u]; exact hu_gt : X < p1' * p2').trans (lt_mul_div_add_one (by have := hq1'_p.pos; omega))
        have h2 : 4 * q1' * m4 (p1' * p2') q1' ≤ 4 ^ (14 * k + 1) * m4 (p1' * p2') q1' := by
          apply Nat.mul_le_mul_right
          rw [pow_succ]
          have : q1' * 4 ≤ 4 ^ (14 * k) * 4 := Nat.mul_le_mul_right 4 hq1_le
          linarith
        have h3 : 4 ^ (14 * k + 1) * 4 ^ (16 * k - 1) = 4 ^ (30 * k) := by
          rw [← pow_add, show 14 * k + 1 + (16 * k - 1) = 30 * k by omega]
        have hm4 : 4 ^ (16 * k - 1) < m4 (p1' * p2') q1' :=
          Nat.lt_of_mul_lt_mul_left (by omega : 4 ^ (14 * k + 1) * 4 ^ (16 * k - 1) < 4 ^ (14 * k + 1) * m4 (p1' * p2') q1')
        have : 4 ^ (14 * k) < 4 ^ (16 * k - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have hp1_eq : p1 = p1' := by
        have h := congrArg Nat.minFac heq_u
        rw [minFac_mul_primes hp1_p hp2_p hlt_p.le, minFac_mul_primes hp1'_p hp2'_p hlt_p'.le] at h
        exact h
      have hp2_eq : p2 = p2' := by
        rw [hp1_eq] at heq_u
        exact Nat.eq_of_mul_eq_mul_left hp1'_p.pos heq_u
      have hq1_eq : q1 = q1' := by
        have h := congrArg Nat.minFac heq_v
        rw [minFac_mul_primes hq1_p hq2_p hlt_q.le, minFac_mul_primes hq1'_p hq2'_p hlt_q'.le] at h
        exact h
      have hq2_eq : q2 = q2' := by
        rw [hq1_eq] at heq_v
        exact Nat.eq_of_mul_eq_mul_left hq1'_p.pos heq_v
      have hj1_eq : j1 = j1' := by
        rw [hp1_eq] at hp1_lo hp1_hi
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 4 ^ j1 ≤ 4 ^ (j1' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 4 ^ j1' ≤ 4 ^ (j1 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      have hj3_eq : j3 = j3' := by
        rw [hq1_eq] at hq1_lo hq1_hi
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 4 ^ j3 ≤ 4 ^ (j3' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 4 ^ j3' ≤ 4 ^ (j3 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      subst hj1_eq hp1_eq hp2_eq hj3_eq hq1_eq hq2_eq
      rfl
  have hQ_low : 4 ^ (60 * k - 6) ≤ 12000000 * k ^ 2 * Q.card := by
    have hinner : ∀ u : ℕ, X < u → u < 4 * X →
        4 ^ (30 * k - 3) ≤ 3528 * k *
          (J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 u q1)).card := by
      intro u hu_gt hu_lt
      rw [Finset.card_sigma]
      have hper_j3 : ∀ j3 ∈ J3,
          4 ^ (30 * k - 3) ≤ 3528 * k ^ 2 *
            ((pBlock j3).sigma fun q1 => tBlock (m4 u q1)).card := by
        intro j3 hj3
        rw [Finset.mem_Icc] at hj3
        rw [Finset.card_sigma]
        have hq2_each : ∀ q1 ∈ pBlock j3,
            4 ^ (30 * k - j3 - 1) ≤ 252 * k * (tBlock (m4 u q1)).card := by
          intro q1 hq1
          rw [pBlock, Finset.mem_filter, Finset.mem_Ioc] at hq1
          have hm4_lb : 4 ^ (30 * k - j3 - 1) ≤ m4 u q1 := by
            have h1 : 4 ^ (30 * k) < 4 * q1 * m4 u q1 :=
              hu_gt.trans (lt_mul_div_add_one (by have := hq1.2.pos; omega))
            have h2 : 4 * q1 * m4 u q1 ≤ 4 ^ (j3 + 1) * m4 u q1 := by
              apply Nat.mul_le_mul_right
              rw [pow_succ]
              have : 4 * q1 ≤ 4 * 4 ^ j3 := Nat.mul_le_mul_left 4 hq1.1.2
              linarith
            have h3 : 4 ^ (j3 + 1) * 4 ^ (30 * k - j3 - 1) = 4 ^ (30 * k) := by
              rw [← pow_add, show j3 + 1 + (30 * k - j3 - 1) = 30 * k by omega]
            have h4 : 4 ^ (j3 + 1) * 4 ^ (30 * k - j3 - 1) < 4 ^ (j3 + 1) * m4 u q1 := by omega
            exact (Nat.lt_of_mul_lt_mul_left h4).le
          have h6m4_lo : 4 ^ 32 ≤ 6 * m4 u q1 := by
            have h32 : 4 ^ 32 ≤ 4 ^ (30 * k - j3 - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have h6m4_hi : 6 * m4 u q1 ≤ 4 ^ (18 * k) := by
            have h1 : u / (4 * q1) ≤ 4 ^ (30 * k - j3 + 1) := by
              apply div_le_of_le_mul_left (by have := hq1.2.pos; omega)
              have hmul1 : 4 * 4 ^ (j3 - 1) ≤ 4 * q1 := Nat.mul_le_mul_left 4 hq1.1.1.le
              have h4j : 4 * 4 ^ (j3 - 1) = 4 ^ j3 := by
                conv_rhs => rw [show j3 = (j3 - 1) + 1 by omega, pow_succ]
                ring
              have h4X : 4 * X = 4 ^ (30 * k + 1) := by
                dsimp [X]
                rw [pow_succ]
                ring
              calc u ≤ 4 * X := hu_lt.le
                _ = 4 ^ j3 * 4 ^ (30 * k - j3 + 1) := by
                    rw [h4X, ← pow_add, show j3 + (30 * k - j3 + 1) = 30 * k + 1 by omega]
                _ = 4 * 4 ^ (j3 - 1) * 4 ^ (30 * k - j3 + 1) := by rw [h4j]
                _ ≤ 4 * q1 * 4 ^ (30 * k - j3 + 1) := Nat.mul_le_mul_right _ hmul1
            have h2 : 6 * (4 ^ (30 * k - j3 + 1) + 1) ≤ 4 ^ (30 * k - j3 + 3) := by
              set e := 30 * k - j3 + 1
              have he : 30 * k - j3 + 3 = e + 2 := by omega
              have hpow : 4 ^ (e + 2) = 16 * 4 ^ e := by rw [pow_add]; ring
              have hge1 : 1 ≤ 4 ^ e := Nat.one_le_pow e 4 (by norm_num)
              rw [he, hpow]
              omega
            have h3 : 4 ^ (30 * k - j3 + 3) ≤ 4 ^ (18 * k) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            dsimp [m4]
            omega
          have htri := card_primes_triple_of_bounds h6m4_lo h6m4_hi
          have : 14 * (18 * k) = 252 * k := by ring
          rw [this] at htri
          exact hm4_lb.trans htri
        have hq1_cnt : 4 ^ (j3 - 2) ≤ 14 * k * (pBlock j3).card := by
          have h := card_primes_Ioc_four_pow_ge (r := j3) (by omega)
          exact h.trans (Nat.mul_le_mul_right _ (by omega : j3 ≤ 14 * k))
        have hsum_q1 : (pBlock j3).card * 4 ^ (30 * k - j3 - 1) ≤
            252 * k * ∑ q1 ∈ pBlock j3, (tBlock (m4 u q1)).card := by
          rw [Finset.mul_sum]
          calc (pBlock j3).card * 4 ^ (30 * k - j3 - 1)
              = ∑ _q1 ∈ pBlock j3, 4 ^ (30 * k - j3 - 1) := by simp
            _ ≤ ∑ q1 ∈ pBlock j3, 252 * k * (tBlock (m4 u q1)).card :=
                Finset.sum_le_sum hq2_each
        calc 4 ^ (30 * k - 3)
            = 4 ^ (j3 - 2) * 4 ^ (30 * k - j3 - 1) := by
              rw [← pow_add, show j3 - 2 + (30 * k - j3 - 1) = 30 * k - 3 by omega]
          _ ≤ (14 * k * (pBlock j3).card) * 4 ^ (30 * k - j3 - 1) :=
              Nat.mul_le_mul_right _ hq1_cnt
          _ = 14 * k * ((pBlock j3).card * 4 ^ (30 * k - j3 - 1)) := by ring
          _ ≤ 14 * k * (252 * k * ∑ q1 ∈ pBlock j3, (tBlock (m4 u q1)).card) :=
              Nat.mul_le_mul_left _ hsum_q1
          _ = 3528 * k ^ 2 * ∑ q1 ∈ pBlock j3, (tBlock (m4 u q1)).card := by ring
      have hJ3_card : k ≤ J3.card := by
        dsimp [J3]
        rw [Nat.card_Icc]
        omega
      have hsum_j3 : k * 4 ^ (30 * k - 3) ≤
          k * (3528 * k * ∑ j3 ∈ J3, ((pBlock j3).sigma fun q1 => tBlock (m4 u q1)).card) := by
        calc k * 4 ^ (30 * k - 3)
            ≤ J3.card * 4 ^ (30 * k - 3) := Nat.mul_le_mul_right _ hJ3_card
          _ = ∑ _j3 ∈ J3, 4 ^ (30 * k - 3) := by simp
          _ ≤ ∑ j3 ∈ J3, 3528 * k ^ 2 * ((pBlock j3).sigma fun q1 => tBlock (m4 u q1)).card :=
              Finset.sum_le_sum hper_j3
          _ = k * (3528 * k * ∑ j3 ∈ J3, ((pBlock j3).sigma fun q1 => tBlock (m4 u q1)).card) := by
              rw [← Finset.mul_sum]
              ring
      exact Nat.le_of_mul_le_mul_left hsum_j3 (by omega)
    have houter : 4 ^ (30 * k - 3) * 4 ^ (30 * k - 3) ≤
        3360 * k * (3528 * k * Q.card) := by
      dsimp [Q]
      rw [Finset.card_sigma]
      have hper_j1 : ∀ j1 ∈ J1,
          4 ^ (30 * k - 3) * 4 ^ (30 * k - 3) ≤ 3360 * k ^ 2 *
            (3528 * k *
              ((pBlock j1).sigma fun p1 =>
                (tBlock (m2 p1)).sigma fun p2 =>
                  J3.sigma fun j3 =>
                    (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card) := by
        intro j1 hj1
        rw [Finset.mem_Icc] at hj1
        rw [Finset.card_sigma]
        have hp2_each : ∀ p1 ∈ pBlock j1,
            4 ^ (30 * k - j1 - 1) * 4 ^ (30 * k - 3) ≤
              280 * k * (3528 * k *
                ((tBlock (m2 p1)).sigma fun p2 =>
                  J3.sigma fun j3 =>
                    (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card) := by
          intro p1 hp1
          rw [pBlock, Finset.mem_filter, Finset.mem_Ioc] at hp1
          rw [Finset.card_sigma]
          have hm2_lb : 4 ^ (30 * k - j1 - 1) ≤ m2 p1 := by
            have h1 : 4 ^ (30 * k) < 2 * p1 * m2 p1 :=
              lt_mul_div_add_one (by have := hp1.2.pos; omega)
            have h2 : 2 * p1 * m2 p1 ≤ 4 ^ (j1 + 1) * m2 p1 := by
              apply Nat.mul_le_mul_right
              rw [pow_succ]
              have : 2 * p1 ≤ 4 * 4 ^ j1 := by omega
              linarith
            have h3 : 4 ^ (j1 + 1) * 4 ^ (30 * k - j1 - 1) = 4 ^ (30 * k) := by
              rw [← pow_add, show j1 + 1 + (30 * k - j1 - 1) = 30 * k by omega]
            have h4 : 4 ^ (j1 + 1) * 4 ^ (30 * k - j1 - 1) < 4 ^ (j1 + 1) * m2 p1 := by omega
            exact (Nat.lt_of_mul_lt_mul_left h4).le
          have h6m2_lo : 4 ^ 32 ≤ 6 * m2 p1 := by
            have h32 : 4 ^ 32 ≤ 4 ^ (30 * k - j1 - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have h6m2_hi : 6 * m2 p1 ≤ 4 ^ (20 * k) := by
            have h1 : X / (2 * p1) ≤ 4 ^ (30 * k - j1 + 1) := by
              apply div_le_of_le_mul_left (by have := hp1.2.pos; omega)
              have hmul1 : 2 * 4 ^ (j1 - 1) ≤ 2 * p1 := Nat.mul_le_mul_left 2 hp1.1.1.le
              calc X = 4 ^ (j1 - 1) * 4 ^ (30 * k - j1 + 1) := by
                    dsimp [X]
                    rw [← pow_add, show j1 - 1 + (30 * k - j1 + 1) = 30 * k by omega]
                _ ≤ 2 * 4 ^ (j1 - 1) * 4 ^ (30 * k - j1 + 1) := by
                    apply Nat.mul_le_mul_right
                    omega
                _ ≤ 2 * p1 * 4 ^ (30 * k - j1 + 1) := Nat.mul_le_mul_right _ hmul1
            have h2 : 6 * (4 ^ (30 * k - j1 + 1) + 1) ≤ 4 ^ (30 * k - j1 + 3) := by
              set e := 30 * k - j1 + 1
              have he : 30 * k - j1 + 3 = e + 2 := by omega
              have hpow : 4 ^ (e + 2) = 16 * 4 ^ e := by rw [pow_add]; ring
              have hge1 : 1 ≤ 4 ^ e := Nat.one_le_pow e 4 (by norm_num)
              rw [he, hpow]
              omega
            have h3 : 4 ^ (30 * k - j1 + 3) ≤ 4 ^ (20 * k) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            dsimp [m2]
            omega
          have htri := card_primes_triple_of_bounds h6m2_lo h6m2_hi
          have hp2_cnt : 4 ^ (30 * k - j1 - 1) ≤ 280 * k * (tBlock (m2 p1)).card := by
            have : 14 * (20 * k) = 280 * k := by ring
            rw [this] at htri
            exact hm2_lb.trans htri
          have hsum_p2 : (tBlock (m2 p1)).card * 4 ^ (30 * k - 3) ≤
              3528 * k * ∑ p2 ∈ tBlock (m2 p1),
                (J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card := by
            rw [Finset.mul_sum]
            calc (tBlock (m2 p1)).card * 4 ^ (30 * k - 3)
                = ∑ _p2 ∈ tBlock (m2 p1), 4 ^ (30 * k - 3) := by simp
              _ ≤ ∑ p2 ∈ tBlock (m2 p1),
                    3528 * k * (J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card := by
                  apply Finset.sum_le_sum
                  intro p2 hp2
                  rw [tBlock, Finset.mem_filter, Finset.mem_Ioc] at hp2
                  have hu_gt : X < p1 * p2 := by
                    have h1 : X < 2 * p1 * m2 p1 := lt_mul_div_add_one (by have := hp1.2.pos; omega)
                    have h2 : 2 * p1 * m2 p1 < p1 * p2 := by
                      have : p1 * (2 * m2 p1) < p1 * p2 := Nat.mul_lt_mul_of_pos_left hp2.1.1 hp1.2.pos
                      linarith
                    exact h1.trans h2
                  have hu_lt : p1 * p2 < 4 * X := by
                    have h1 : 2 * p1 * (X / (2 * p1)) ≤ X := mul_div_le_self X (2 * p1)
                    have h2 : p1 * p2 ≤ p1 * (6 * m2 p1) := Nat.mul_le_mul_left p1 hp2.1.2
                    have h3 : p1 * (6 * m2 p1) = 3 * (2 * p1 * (X / (2 * p1))) + 6 * p1 := by
                      dsimp [m2]
                      ring
                    have hp1_le : p1 ≤ 4 ^ (12 * k) :=
                      hp1.1.2.trans (Nat.pow_le_pow_right (by norm_num) hj1.2)
                    have h6p1 : 6 * p1 < X := by
                      have h4 : 4 ^ (12 * k + 2) < 4 ^ (30 * k) :=
                        Nat.pow_lt_pow_right (by norm_num) (by omega)
                      have h5 : 6 * 4 ^ (12 * k) ≤ 4 ^ (12 * k + 2) := by
                        rw [pow_add, show (4 : ℕ) ^ 2 = 16 by norm_num]
                        omega
                      have : 6 * p1 ≤ 6 * 4 ^ (12 * k) := Nat.mul_le_mul_left 6 hp1_le
                      omega
                    omega
                  exact hinner (p1 * p2) hu_gt hu_lt
          calc 4 ^ (30 * k - j1 - 1) * 4 ^ (30 * k - 3)
              ≤ (280 * k * (tBlock (m2 p1)).card) * 4 ^ (30 * k - 3) :=
                Nat.mul_le_mul_right _ hp2_cnt
            _ = 280 * k * ((tBlock (m2 p1)).card * 4 ^ (30 * k - 3)) := by ring
            _ ≤ 280 * k * (3528 * k * ∑ p2 ∈ tBlock (m2 p1),
                  (J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card) :=
                Nat.mul_le_mul_left _ hsum_p2
        have hp1_cnt : 4 ^ (j1 - 2) ≤ 12 * k * (pBlock j1).card := by
          have h := card_primes_Ioc_four_pow_ge (r := j1) (by omega)
          exact h.trans (Nat.mul_le_mul_right _ (by omega : j1 ≤ 12 * k))
        have hsum_p1 : (pBlock j1).card * (4 ^ (30 * k - j1 - 1) * 4 ^ (30 * k - 3)) ≤
            280 * k * (3528 * k * ∑ p1 ∈ pBlock j1,
              ((tBlock (m2 p1)).sigma fun p2 =>
                J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          calc (pBlock j1).card * (4 ^ (30 * k - j1 - 1) * 4 ^ (30 * k - 3))
              = ∑ _p1 ∈ pBlock j1, 4 ^ (30 * k - j1 - 1) * 4 ^ (30 * k - 3) := by simp
            _ ≤ ∑ p1 ∈ pBlock j1,
                  280 * k * (3528 * k *
                    ((tBlock (m2 p1)).sigma fun p2 =>
                      J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card) :=
                Finset.sum_le_sum hp2_each
        calc 4 ^ (30 * k - 3) * 4 ^ (30 * k - 3)
            = (4 ^ (j1 - 2) * 4 ^ (30 * k - j1 - 1)) * 4 ^ (30 * k - 3) := by
              have h1 : 4 ^ (30 * k - 3) = 4 ^ (j1 - 2) * 4 ^ (30 * k - j1 - 1) := by
                rw [← pow_add, show j1 - 2 + (30 * k - j1 - 1) = 30 * k - 3 by omega]
              rw [← h1]
          _ = 4 ^ (j1 - 2) * (4 ^ (30 * k - j1 - 1) * 4 ^ (30 * k - 3)) := by ring
          _ ≤ (12 * k * (pBlock j1).card) * (4 ^ (30 * k - j1 - 1) * 4 ^ (30 * k - 3)) :=
              Nat.mul_le_mul_right _ hp1_cnt
          _ = 12 * k * ((pBlock j1).card * (4 ^ (30 * k - j1 - 1) * 4 ^ (30 * k - 3))) := by ring
          _ ≤ 12 * k * (280 * k * (3528 * k * ∑ p1 ∈ pBlock j1,
                ((tBlock (m2 p1)).sigma fun p2 =>
                  J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card)) :=
              Nat.mul_le_mul_left _ hsum_p1
          _ = 3360 * k ^ 2 * (3528 * k * ∑ p1 ∈ pBlock j1,
                ((tBlock (m2 p1)).sigma fun p2 =>
                  J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card) := by
              ring
      have hJ1_card : k ≤ J1.card := by
        dsimp [J1]
        rw [Nat.card_Icc]
        omega
      have hsum_j1 : k * (4 ^ (30 * k - 3) * 4 ^ (30 * k - 3)) ≤
          k * (3360 * k * (3528 * k * ∑ j1 ∈ J1,
            ((pBlock j1).sigma fun p1 =>
              (tBlock (m2 p1)).sigma fun p2 =>
                J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card)) := by
        calc k * (4 ^ (30 * k - 3) * 4 ^ (30 * k - 3))
            ≤ J1.card * (4 ^ (30 * k - 3) * 4 ^ (30 * k - 3)) := Nat.mul_le_mul_right _ hJ1_card
          _ = ∑ _j1 ∈ J1, 4 ^ (30 * k - 3) * 4 ^ (30 * k - 3) := by simp
          _ ≤ ∑ j1 ∈ J1, 3360 * k ^ 2 * (3528 * k *
                ((pBlock j1).sigma fun p1 =>
                  (tBlock (m2 p1)).sigma fun p2 =>
                    J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card) :=
              Finset.sum_le_sum hper_j1
          _ = ∑ j1 ∈ J1, (k * 3360 * k * 3528 * k) *
                ((pBlock j1).sigma fun p1 =>
                  (tBlock (m2 p1)).sigma fun p2 =>
                    J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card := by
              apply Finset.sum_congr rfl
              intro j1 _
              ring
          _ = k * (3360 * k * (3528 * k * ∑ j1 ∈ J1,
                ((pBlock j1).sigma fun p1 =>
                  (tBlock (m2 p1)).sigma fun p2 =>
                    J3.sigma fun j3 => (pBlock j3).sigma fun q1 => tBlock (m4 (p1 * p2) q1)).card)) := by
              rw [← Finset.mul_sum]
              ring
      exact Nat.le_of_mul_le_mul_left hsum_j1 (by omega)
    have hpow60 : 4 ^ (60 * k - 6) = 4 ^ (30 * k - 3) * 4 ^ (30 * k - 3) := by
      rw [← pow_add, show 30 * k - 3 + (30 * k - 3) = 60 * k - 6 by omega]
    rw [hpow60]
    calc 4 ^ (30 * k - 3) * 4 ^ (30 * k - 3)
        ≤ 3360 * k * (3528 * k * Q.card) := houter
      _ = 11854080 * k ^ 2 * Q.card := by ring
      _ ≤ 12000000 * k ^ 2 * Q.card := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          norm_num
  have hT_eq : T.card = ∑ n ∈ evenRange k, (baseSet n).card := Finset.card_sigma _ _
  rw [← hT_eq]
  exact hQ_low.trans (Nat.mul_le_mul_left _ hQ_le_T)

private lemma upper_bound_sum_matchSet {k : ℕ} (hk : 100 ≤ k) :
    10000 * k ^ 3 * ∑ n ∈ evenRange k, (matchSet n).card ≤ 6 * 4 ^ (60 * k + 7) := by
  let S := (evenRange k).sigma fun n => matchSet n
  let J := Finset.Icc (10 * k + 1) (15 * k + 1)
  let P1 := fun j : ℕ => (Finset.Icc (4 ^ (10 * k)) (4 ^ j)).filter Nat.Prime
  let Q1 := fun j : ℕ => (Finset.Icc (4 ^ (10 * k)) (2 * 4 ^ j)).filter Nat.Prime
  let P2 := fun j : ℕ => (Finset.Icc (4 ^ (10 * k)) (4 ^ (30 * k - j + 3))).filter Nat.Prime
  let Q2 := fun j : ℕ => (Finset.Icc (4 ^ (10 * k)) (2 * 4 ^ (30 * k - j + 3))).filter Nat.Prime
  let U := J.sigma fun j => P1 j ×ˢ Q1 j ×ˢ P2 j ×ˢ Q2 j
  have hS_le_U : S.card ≤ U.card := by
    let g : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ × ℕ × ℕ × ℕ) := fun ⟨n, u⟩ =>
      ⟨Nat.log 4 (u.minFac - 1) + 1,
        (u.minFac, (n - u).minFac, u / u.minFac, (n - u) / (n - u).minFac)⟩
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      rcases x with ⟨n, u⟩
      dsimp only [S, U, g, J] at hx ⊢
      rw [Finset.mem_sigma] at hx
      dsimp only at hx
      rcases hx with ⟨hn_mem, hu_mem⟩
      rw [evenRange, Finset.mem_filter, Finset.mem_Icc] at hn_mem
      rw [matchSet, Finset.mem_filter, Finset.mem_Icc] at hu_mem
      rcases hn_mem with ⟨⟨hn_lo, hn_hi⟩, _⟩
      rcases hu_mem with ⟨⟨_, hu_hi⟩, _, hcbrt, hu_len, hv_len, hmatch1, hmatch2⟩
      set v := n - u
      have hu_le_n : u ≤ n := by omega
      have hdecomp_u := semiprime_decomp hu_len
      have hdecomp_v := semiprime_decomp hv_len
      rcases hdecomp_u with ⟨hp1, hp2, hp_le, hmul_u⟩
      rcases hdecomp_v with ⟨hq1, hq2, hq_le, hmul_v⟩
      set p1 := u.minFac
      set p2 := u / u.minFac
      set q1 := v.minFac
      set q2 := v / v.minFac
      change p1 ≤ p2 at hp_le
      change q1 ≤ q2 at hq_le
      change p1 * p2 = u at hmul_u
      change q1 * q2 = v at hmul_v
      change p1 ≤ 2 * q1 at hmatch1
      change q1 ≤ 2 * p1 at hmatch2
      have hmin_le_p1 : (u * v).minFac ≤ p1 :=
        Nat.minFac_le_of_dvd hp1.two_le (dvd_mul_of_dvd_left (Nat.minFac_dvd u) v)
      have hmin_le_q1 : (u * v).minFac ≤ q1 :=
        Nat.minFac_le_of_dvd hq1.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd v) u)
      rw [floor_cbrt_lt_iff] at hcbrt
      change n < (u * v).minFac ^ 3 at hcbrt
      have hp1_gt : 4 ^ (10 * k) < p1 := by
        have h1 : (4 ^ (10 * k)) ^ 3 < p1 ^ 3 := by
          have h3 : (4 ^ (10 * k)) ^ 3 = 4 ^ (30 * k) := by
            rw [← pow_mul, show 10 * k * 3 = 30 * k by omega]
          have hle3 : (u * v).minFac ^ 3 ≤ p1 ^ 3 := Nat.pow_le_pow_left hmin_le_p1 3
          omega
        by_contra h
        have hle := Nat.le_of_not_lt h
        have := Nat.pow_le_pow_left hle 3
        omega
      have hq1_gt : 4 ^ (10 * k) < q1 := by
        have h1 : (4 ^ (10 * k)) ^ 3 < q1 ^ 3 := by
          have h3 : (4 ^ (10 * k)) ^ 3 = 4 ^ (30 * k) := by
            rw [← pow_mul, show 10 * k * 3 = 30 * k by omega]
          have hle3 : (u * v).minFac ^ 3 ≤ q1 ^ 3 := Nat.pow_le_pow_left hmin_le_q1 3
          omega
        by_contra h
        have hle := Nat.le_of_not_lt h
        have := Nat.pow_le_pow_left hle 3
        omega
      have hu_le_16X : u ≤ 4 ^ (30 * k + 2) := by
        have : 16 * 4 ^ (30 * k) = 4 ^ (30 * k + 2) := by rw [pow_add]; ring
        omega
      have hv_le_16X : v ≤ 4 ^ (30 * k + 2) := by
        have : 16 * 4 ^ (30 * k) = 4 ^ (30 * k + 2) := by rw [pow_add]; ring
        omega
      have hp1_le_sq : p1 ≤ 4 ^ (15 * k + 1) := by
        have h1 : p1 ^ 2 ≤ (4 ^ (15 * k + 1)) ^ 2 := by
          have h2 : p1 ^ 2 ≤ p1 * p2 := by
            rw [sq]
            exact Nat.mul_le_mul_left p1 hp_le
          have h3 : (4 ^ (15 * k + 1)) ^ 2 = 4 ^ (30 * k + 2) := by
            rw [← pow_mul, show (15 * k + 1) * 2 = 30 * k + 2 by omega]
          omega
        by_contra h
        have hgt := Nat.lt_of_not_ge h
        have := Nat.pow_lt_pow_left hgt (by norm_num : 2 ≠ 0)
        omega
      set j := Nat.log 4 (p1 - 1) + 1
      have hp1_sub_ne : p1 - 1 ≠ 0 := by
        have := hp1.two_le
        omega
      have hj_lo : 10 * k + 1 ≤ j := by
        have hlog : 10 * k ≤ Nat.log 4 (p1 - 1) :=
          (Nat.le_log_iff_pow_le (by norm_num : 1 < 4) hp1_sub_ne).mpr (by omega)
        omega
      have hj_hi : j ≤ 15 * k + 1 := by
        have hlog : Nat.log 4 (p1 - 1) < 15 * k + 1 :=
          (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 4) hp1_sub_ne).mpr (by omega)
        omega
      have hp1_gt_j : 4 ^ (j - 1) < p1 := by
        have h1 : 4 ^ (Nat.log 4 (p1 - 1)) ≤ p1 - 1 := Nat.pow_log_le_self 4 hp1_sub_ne
        have h2 : j - 1 = Nat.log 4 (p1 - 1) := by omega
        rw [h2]
        omega
      have hp1_le_j : p1 ≤ 4 ^ j := by
        have h1 : p1 - 1 < 4 ^ j := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (p1 - 1)
        omega
      have hp2_le : p2 ≤ 4 ^ (30 * k - j + 3) := by
        have h1 : 4 ^ (j - 1) * p2 ≤ 4 ^ (j - 1) * 4 ^ (30 * k - j + 3) := by
          calc 4 ^ (j - 1) * p2
              ≤ p1 * p2 := Nat.mul_le_mul_right p2 hp1_gt_j.le
            _ = u := hmul_u
            _ ≤ 4 ^ (30 * k + 2) := hu_le_16X
            _ = 4 ^ (j - 1) * 4 ^ (30 * k - j + 3) := by
                rw [← pow_add, show j - 1 + (30 * k - j + 3) = 30 * k + 2 by omega]
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      have hq2_le : q2 ≤ 2 * 4 ^ (30 * k - j + 3) := by
        have h1 : 4 ^ (j - 1) * q2 ≤ 4 ^ (j - 1) * (2 * 4 ^ (30 * k - j + 3)) := by
          calc 4 ^ (j - 1) * q2
              ≤ 2 * q1 * q2 := Nat.mul_le_mul_right q2 (by omega : 4 ^ (j - 1) ≤ 2 * q1)
            _ = 2 * (q1 * q2) := by ring
            _ = 2 * v := by rw [hmul_v]
            _ ≤ 2 * 4 ^ (30 * k + 2) := Nat.mul_le_mul_left 2 hv_le_16X
            _ = 4 ^ (j - 1) * (2 * 4 ^ (30 * k - j + 3)) := by
                have : 4 ^ (j - 1) * 4 ^ (30 * k - j + 3) = 4 ^ (30 * k + 2) := by
                  rw [← pow_add, show j - 1 + (30 * k - j + 3) = 30 * k + 2 by omega]
                linarith
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩, ?_⟩
      dsimp only [P1, Q1, P2, Q2]
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, hp1_le_j⟩, hp1⟩, ⟨⟨by omega, by omega⟩, hq1⟩,
        ⟨⟨by omega, hp2_le⟩, hp2⟩, ⟨⟨by omega, hq2_le⟩, hq2⟩⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      rcases x with ⟨n, u⟩
      rcases y with ⟨n', u'⟩
      dsimp only [S] at hx hy
      rw [Finset.mem_sigma] at hx hy
      dsimp only at hx hy
      rcases hx with ⟨_, hu_mem⟩
      rcases hy with ⟨_, hu'_mem⟩
      rw [matchSet, Finset.mem_filter, Finset.mem_Icc] at hu_mem hu'_mem
      rcases hu_mem with ⟨⟨_, hu_hi⟩, _, _, hu_len, hv_len, _, _⟩
      rcases hu'_mem with ⟨⟨_, hu'_hi⟩, _, _, hu'_len, hv'_len, _, _⟩
      have hu_le : u ≤ n := by omega
      have hu'_le : u' ≤ n' := by omega
      have hdu := semiprime_decomp hu_len
      have hdv := semiprime_decomp hv_len
      have hdu' := semiprime_decomp hu'_len
      have hdv' := semiprime_decomp hv'_len
      have hpair : (u.minFac, (n - u).minFac, u / u.minFac, (n - u) / (n - u).minFac) =
          (u'.minFac, (n' - u').minFac, u' / u'.minFac, (n' - u') / (n' - u').minFac) := by
        have h := congrArg (fun s => s.2) hxy
        simpa [g] using h
      have he1 : u.minFac = u'.minFac := congrArg Prod.fst hpair
      have he2 : (n - u).minFac = (n' - u').minFac := congrArg (fun t => t.2.1) hpair
      have he3 : u / u.minFac = u' / u'.minFac := congrArg (fun t => t.2.2.1) hpair
      have he4 : (n - u) / (n - u).minFac = (n' - u') / (n' - u').minFac :=
        congrArg (fun t => t.2.2.2) hpair
      have hu_eq : u = u' := by
        rw [← hdu.2.2.2, ← hdu'.2.2.2, he3, he1]
      have hv_eq : n - u = n' - u' := by
        rw [← hdv.2.2.2, ← hdv'.2.2.2, he4, he2]
      have hn_eq : n = n' := by omega
      subst hn_eq hu_eq
      rfl
  have hU_bound : 10000 * k ^ 4 * U.card ≤ 6 * k * 4 ^ (60 * k + 7) := by
    dsimp [U]
    rw [Finset.card_sigma, Finset.mul_sum]
    have hper_j : ∀ j ∈ J,
        10000 * k ^ 4 * (P1 j ×ˢ Q1 j ×ˢ P2 j ×ˢ Q2 j).card ≤ 4 ^ (60 * k + 7) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.card_product, Finset.card_product, Finset.card_product]
      have b1 : 10 * k * (P1 j).card ≤ 4 ^ j := card_primes_Icc_le le_rfl
      have b2 : 10 * k * (Q1 j).card ≤ 2 * 4 ^ j := card_primes_Icc_le le_rfl
      have b3 : 10 * k * (P2 j).card ≤ 4 ^ (30 * k - j + 3) := card_primes_Icc_le le_rfl
      have b4 : 10 * k * (Q2 j).card ≤ 2 * 4 ^ (30 * k - j + 3) := card_primes_Icc_le le_rfl
      have hmul :
          (10 * k * (P1 j).card) * (10 * k * (Q1 j).card) *
          (10 * k * (P2 j).card) * (10 * k * (Q2 j).card) ≤
          4 ^ j * (2 * 4 ^ j) * 4 ^ (30 * k - j + 3) * (2 * 4 ^ (30 * k - j + 3)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b1 b2) b3) b4
      have hL :
          (10 * k * (P1 j).card) * (10 * k * (Q1 j).card) *
          (10 * k * (P2 j).card) * (10 * k * (Q2 j).card) =
          10000 * k ^ 4 * ((P1 j).card * ((Q1 j).card * ((P2 j).card * (Q2 j).card))) := by
        ring
      have hR :
          4 ^ j * (2 * 4 ^ j) * 4 ^ (30 * k - j + 3) * (2 * 4 ^ (30 * k - j + 3)) =
          4 ^ (60 * k + 7) := by
        have h1 : 4 ^ j * 4 ^ (30 * k - j + 3) = 4 ^ (30 * k + 3) := by
          rw [← pow_add, show j + (30 * k - j + 3) = 30 * k + 3 by omega]
        calc 4 ^ j * (2 * 4 ^ j) * 4 ^ (30 * k - j + 3) * (2 * 4 ^ (30 * k - j + 3))
            = 4 * ((4 ^ j * 4 ^ (30 * k - j + 3)) * (4 ^ j * 4 ^ (30 * k - j + 3))) := by ring
          _ = 4 * (4 ^ (30 * k + 3) * 4 ^ (30 * k + 3)) := by rw [h1]
          _ = 4 ^ (60 * k + 7) := by
              rw [← pow_add, ← pow_succ', show 30 * k + 3 + (30 * k + 3) + 1 = 60 * k + 7 by omega]
      rw [hL, hR] at hmul
      exact hmul
    have hJ_card : J.card ≤ 6 * k := by
      dsimp [J]
      rw [Nat.card_Icc]
      omega
    calc ∑ j ∈ J, 10000 * k ^ 4 * (P1 j ×ˢ Q1 j ×ˢ P2 j ×ˢ Q2 j).card
        ≤ ∑ _j ∈ J, 4 ^ (60 * k + 7) := Finset.sum_le_sum hper_j
      _ = J.card * 4 ^ (60 * k + 7) := by simp
      _ ≤ 6 * k * 4 ^ (60 * k + 7) := Nat.mul_le_mul_right _ hJ_card
  have hS_eq : S.card = ∑ n ∈ evenRange k, (matchSet n).card := Finset.card_sigma _ _
  have hcomb : k * (10000 * k ^ 3 * S.card) ≤ k * (6 * 4 ^ (60 * k + 7)) := by
    calc k * (10000 * k ^ 3 * S.card)
        = 10000 * k ^ 4 * S.card := by ring
      _ ≤ 10000 * k ^ 4 * U.card := Nat.mul_le_mul_left _ hS_le_U
      _ ≤ 6 * k * 4 ^ (60 * k + 7) := hU_bound
      _ = k * (6 * 4 ^ (60 * k + 7)) := by ring
  rw [← hS_eq]
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

end RefuteA7c49220

theorem Conjectures.Cuts.Refutecceff92def86b472b30ac1ec : ¬ (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, Even x3 → (↑{x6 ∈ Finset.Icc ((x3 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x3 / (3 : ℕ)) | x6.Coprime x3 ∧ ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x3 - x6)).minFac ∧ x6.primeFactorsList.length = (2 : ℕ) ∧ (x3 - x6).primeFactorsList.length = (2 : ℕ) ∧ x6.minFac ≤ (2 : ℕ) * (x3 - x6).minFac ∧ (x3 - x6).minFac ≤ (2 : ℕ) * x6.minFac}.card : ℝ) ≥ x1 * (↑{x6 ∈ Finset.Icc ((x3 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x3 / (3 : ℕ)) | x6.Coprime x3 ∧ ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x3 - x6)).minFac ∧ x6.primeFactorsList.length = (2 : ℕ) ∧ (x3 - x6).primeFactorsList.length = (2 : ℕ)}.card : ℝ)) := by
  rintro ⟨c, hc, N0, hN0⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ((7200 * (4 : ℝ) ^ 13) / c)
  set k := max 100 (max N0 K)
  have hk100 : 100 ≤ k := le_max_left _ _
  have hkN0 : N0 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkK : K ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_ineq :
      c * ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.baseSet n).card : ℕ) : ℝ) ≤
      ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.matchSet n).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [RefuteA7c49220.evenRange, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn_ge : N0 ≤ n := by
      have hpow : k ≤ 4 ^ (30 * k) := by
        calc k ≤ 30 * k := by omega
          _ ≤ 4 ^ (30 * k) := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
      omega
    exact hN0 n hn_ge hn.2
  have hlow_nat := RefuteA7c49220.lower_bound_sum_baseSet hk100
  have hup_nat := RefuteA7c49220.upper_bound_sum_matchSet hk100
  have hlow_real : ((4 ^ (60 * k - 6) : ℕ) : ℝ) ≤
      (12000000 : ℝ) * (k : ℝ) ^ 2 *
        ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.baseSet n).card : ℕ) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hlow_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hup_real : (10000 : ℝ) * (k : ℝ) ^ 3 *
      ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.matchSet n).card : ℕ) : ℝ) ≤
      (6 : ℝ) * ((4 ^ (60 * k + 7) : ℕ) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hup_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have h4_eq : ((4 ^ (60 * k + 7) : ℕ) : ℝ) = (4 : ℝ) ^ 13 * ((4 ^ (60 * k - 6) : ℕ) : ℝ) := by
    have hnat : 4 ^ (60 * k + 7) = 4 ^ 13 * 4 ^ (60 * k - 6) := by
      rw [← pow_add, show 13 + (60 * k - 6) = 60 * k + 7 by omega]
    have h := congrArg (Nat.cast (R := ℝ)) hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have h4_pos : (0 : ℝ) < ((4 ^ (60 * k - 6) : ℕ) : ℝ) := by positivity
  have hck_le : c * (k : ℝ) ≤ 7200 * (4 : ℝ) ^ 13 := by
    have h1 : (c * (k : ℝ)) * ((4 ^ (60 * k - 6) : ℕ) : ℝ) ≤
        (12000000 : ℝ) * (k : ℝ) ^ 3 *
          (c * ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.baseSet n).card : ℕ) : ℝ)) := by
      calc (c * (k : ℝ)) * ((4 ^ (60 * k - 6) : ℕ) : ℝ)
          ≤ (c * (k : ℝ)) * ((12000000 : ℝ) * (k : ℝ) ^ 2 *
              ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.baseSet n).card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlow_real (mul_nonneg hc.le hk_pos.le)
        _ = (12000000 : ℝ) * (k : ℝ) ^ 3 *
              (c * ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.baseSet n).card : ℕ) : ℝ)) := by
            ring
    have h2 : (12000000 : ℝ) * (k : ℝ) ^ 3 *
        (c * ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.baseSet n).card : ℕ) : ℝ)) ≤
        (12000000 : ℝ) * (k : ℝ) ^ 3 *
          ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.matchSet n).card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_ineq (by positivity)
    have h3 : (12000000 : ℝ) * (k : ℝ) ^ 3 *
        ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.matchSet n).card : ℕ) : ℝ) ≤
        (7200 * (4 : ℝ) ^ 13) * ((4 ^ (60 * k - 6) : ℕ) : ℝ) := by
      calc (12000000 : ℝ) * (k : ℝ) ^ 3 *
            ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.matchSet n).card : ℕ) : ℝ)
          = (1200 : ℝ) * ((10000 : ℝ) * (k : ℝ) ^ 3 *
              ((∑ n ∈ RefuteA7c49220.evenRange k, (RefuteA7c49220.matchSet n).card : ℕ) : ℝ)) := by
            ring
        _ ≤ (1200 : ℝ) * ((6 : ℝ) * ((4 ^ (60 * k + 7) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hup_real (by norm_num)
        _ = (7200 * (4 : ℝ) ^ 13) * ((4 ^ (60 * k - 6) : ℕ) : ℝ) := by
            rw [h4_eq]
            ring
    exact le_of_mul_le_mul_right (h1.trans (h2.trans h3)) h4_pos
  have hck_gt : 7200 * (4 : ℝ) ^ 13 < c * (k : ℝ) := by
    have hk_ge_K : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkK
    have hlt : (7200 * (4 : ℝ) ^ 13) / c < (k : ℝ) := lt_of_lt_of_le hK hk_ge_K
    have hmul := (div_lt_iff₀ hc).mp hlt
    linarith
  linarith