import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.Defs
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.BjsRecursion

open Finset

namespace Conjectures.Goldbach

/-- The prime row before removing the primes below `p` from the complement. -/
def bluePrimeRowBase (n p : ℕ) : Finset ℕ :=
  (Finset.Icc (blueQlo n p) (blueQhi n p)).filter
    (fun q => q.Prime ∧ q.Coprime n ∧ (p * q).Coprime n ∧ p < q)

/-- The single forbidden residue for the shifted prime `n - p*q`. -/
def blueShiftBad (n p r q : ℕ) : Prop := r ∣ n - p * q

private lemma blue_mul_lt_of_mem_I {n p q : ℕ} (hpq0 : 0 < p * q)
    (hmem : p * q ∈ blueI n) : p * q < n := by
  have hle := (Finset.mem_Icc.mp hmem).2
  have h3 : (p * q) * 3 ≤ 2 * n :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mp hle
  have hnpos : 0 < n := by omega
  omega

private lemma blue_cube_gt_of_z1_lt {n p : ℕ} (hn : 1 ≤ n)
    (hp : blueZ1 n < p) : n < p ^ 3 := by
  have hx0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hfloor : blueZ1 n < p := hp
  have hreal : (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ) :=
    (Nat.floor_lt hx0).mp hfloor
  have hcube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (p : ℝ) ^ (3 : ℕ) := by
    exact pow_lt_pow_left₀ hreal (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have hbase : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_num
  rw [hbase] at hcube
  exact_mod_cast hcube

private lemma blue_aux_q_lt_sq {n p q : ℕ} (hp : p.Prime)
    (hncube : n < p ^ 3)
    (hqI : q ∈ Finset.Icc (blueQlo n p) (blueQhi n p)) :
    q < p ^ 2 := by
  have hqhi : q ≤ ((2 * n) / 3) / p := by
    simpa [blueQhi] using (Finset.mem_Icc.mp hqI).2
  have hpq' : q * p ≤ (2 * n) / 3 :=
    (Nat.le_div_iff_mul_le hp.pos).mp hqhi
  have hpq : p * q ≤ (2 * n) / 3 := by
    simpa [mul_comm] using hpq'
  have h3 : (p * q) * 3 ≤ 2 * n :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mp hpq
  have h3' : 3 * (p * q) ≤ 2 * n := by simpa [mul_comm] using h3
  have h2n : 2 * n < 2 * p ^ 3 := by omega
  have hlt : 3 * (p * q) < 2 * p ^ 3 := lt_of_le_of_lt h3' h2n
  have hmul : p * (3 * q) < p * (2 * p ^ 2) := by
    calc
      p * (3 * q) = 3 * (p * q) := by ring
      _ < 2 * p ^ 3 := hlt
      _ = p * (2 * p ^ 2) := by ring
  have hlin : 3 * q < 2 * p ^ 2 :=
    lt_of_mul_lt_mul_left hmul (Nat.zero_le p)
  omega

private lemma blue_aux_q_prime {n p q : ℕ} (hp : p.Prime)
    (hncube : n < p ^ 3) (hqgt : p < q)
    (hqI : q ∈ Finset.Icc (blueQlo n p) (blueQhi n p))
    (havoid : ∀ r ∈ blueSievePrimes p,
      ¬ r ∣ q ∧ ¬ r ∣ n - p * q) :
    q.Prime := by
  by_contra hnp
  have hqpos : 0 < q := by omega
  have hqmin : q.minFac.Prime := by
    apply Nat.minFac_prime
    intro hq1
    have hp2 := hp.two_le
    omega
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self hqpos hnp
  have hq_lt : q < p ^ 2 := blue_aux_q_lt_sq hp hncube hqI
  have hmin_lt : q.minFac < p := by
    by_contra hnot
    have hp_le : p ≤ q.minFac := le_of_not_gt hnot
    have hpow : p ^ 2 ≤ q.minFac ^ 2 := Nat.pow_le_pow_left hp_le 2
    omega
  have hminI : q.minFac ∈ Finset.Icc 2 (p - 1) := by
    rw [Finset.mem_Icc]
    exact ⟨hqmin.two_le, by omega⟩
  have hminS : q.minFac ∈ blueSievePrimes p := by
    rw [blueSievePrimes]
    exact Finset.mem_filter.mpr ⟨hminI, hqmin⟩
  exact (havoid q.minFac hminS).1 (Nat.minFac_dvd q)

private lemma blue_rough_iff_no_small_prime {n p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (_hpq : p < q) (hpqI : p * q ∈ blueI n) :
    (∀ r ∈ (n - p * q).primeFactors, p ≤ r) ↔
      ∀ r ∈ blueSievePrimes p, ¬ r ∣ n - p * q := by
  have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hpqlt := blue_mul_lt_of_mem_I hpq0 hpqI
  have hmpos : n - p * q ≠ 0 := by omega
  constructor
  · intro hrough r hr hdiv
    rcases Finset.mem_filter.mp hr with ⟨hrI, hrprime⟩
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hrI).1
    have hrlt : r < p := by
      have h := (Finset.mem_Icc.mp hrI).2
      omega
    have hmem : r ∈ (n - p * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrprime, hdiv, hmpos⟩
    have hp_le := hrough r hmem
    omega
  · intro havoid r hmem
    by_contra hpr
    have hrlt : r < p := Nat.lt_of_not_ge hpr
    have hrprime := Nat.prime_of_mem_primeFactors hmem
    have hdiv := (Nat.mem_primeFactors.mp hmem).2.1
    have hr2 := hrprime.two_le
    have hrI : r ∈ Finset.Icc 2 (p - 1) := by
      rw [Finset.mem_Icc]
      omega
    have hrS : r ∈ blueSievePrimes p := by
      rw [blueSievePrimes]
      exact Finset.mem_filter.mpr ⟨hrI, hrprime⟩
    exact havoid r hrS hdiv

open Classical in
private lemma bluePrimeRowBase_filter_eq_hitRow {n p : ℕ} (hp : p.Prime) :
    (bluePrimeRowBase n p).filter
        (fun q => ∀ r ∈ blueSievePrimes p, ¬ blueShiftBad n p r q) =
      blueHitRow n p := by
  classical
  ext q
  constructor
  · intro hq
    rcases Finset.mem_filter.mp hq with ⟨hbase, havoid⟩
    rcases Finset.mem_filter.mp hbase with
      ⟨hIcc, hqprime, hqcop, hpqcop, hpqgt⟩
    have hIcc' : blueQlo n p ≤ q ∧ q ≤ blueQhi n p :=
      Finset.mem_Icc.mp hIcc
    have hpqI : p * q ∈ blueI n :=
      (blue_mem_I_iff_quot hp.pos).mpr hIcc'
    have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hqprime.pos
    have hpqlt := blue_mul_lt_of_mem_I hpq0 hpqI
    have hqle : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    have hqrange : q ∈ Finset.range n := by
      rw [Finset.mem_range]
      omega
    have hrough : ∀ r ∈ (n - p * q).primeFactors, p ≤ r :=
      (blue_rough_iff_no_small_prime hp hqprime hpqgt hpqI).mpr havoid
    simp only [blueHitRow, blueRoughRowCoprime, blueRoughRow,
      Finset.mem_filter]
    exact ⟨⟨⟨hqrange, hqprime, hpqgt, hpqI, hrough⟩, hqcop⟩, hpqcop⟩
  · intro hq
    simp only [blueHitRow, blueRoughRowCoprime, blueRoughRow,
      Finset.mem_filter] at hq
    rcases hq with ⟨⟨⟨hqrange, hqprime, hpqgt, hpqI, hrough⟩, hqcop⟩, hpqcop⟩
    have hIcc := (blue_mem_I_iff_quot hp.pos).mp hpqI
    have havoid : ∀ r ∈ blueSievePrimes p, ¬ r ∣ n - p * q :=
      (blue_rough_iff_no_small_prime hp hqprime hpqgt hpqI).mp hrough
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr hIcc, hqprime, hqcop, hpqcop, hpqgt⟩
    · intro r hr
      exact havoid r hr

open Classical in
/-- In the first-hit band `n^(1/3) < p`, the auxiliary two-residue row
contains no composite `q`: a composite entry has a prime factor below `p`.
Consequently the auxiliary row is exactly the genuine prime hit row. -/
lemma blueHitRow_eq_aux_of_prime_band {n p : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hp_lo : blueZ1 n < p) :
    blueHitRow n p = blueHitRowAux n p := by
  classical
  apply Finset.Subset.antisymm
  · intro q hq
    rw [blueHitRow, Finset.mem_filter, blueRoughRowCoprime, Finset.mem_filter,
      blueRoughRow, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨⟨⟨_hq_lt, hqprime, hqgt, hpqI, hrough⟩, hqcop⟩, hpqcop⟩ := hq
    rw [blueHitRowAux, Finset.mem_filter]
    refine ⟨?_, hqcop, hpqcop, hqgt, ?_⟩
    · exact Finset.mem_Icc.mpr ((blue_mem_I_iff_quot hp.pos).mp hpqI)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrprime⟩
      have hrlt : r < p := by
        have := (Finset.mem_Icc.mp hrI).2
        omega
      constructor
      · intro hdiv
        have hmem : r ∈ q.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrprime, hdiv, hqprime.pos.ne'⟩
        rw [hqprime.primeFactors] at hmem
        rw [Finset.mem_singleton] at hmem
        omega
      · exact (blue_rough_iff_no_small_prime hp hqprime hqgt hpqI).mp
          hrough r hr
  · intro q hq
    rw [blueHitRowAux, Finset.mem_filter] at hq
    obtain ⟨hIcc, hqcop, hpqcop, hqgt, havoid⟩ := hq
    have hpqI : p * q ∈ blueI n :=
      (blue_mem_I_iff_quot hp.pos).mpr (Finset.mem_Icc.mp hIcc)
    have hncube : n < p ^ 3 := blue_cube_gt_of_z1_lt hn hp_lo
    have hqprime : q.Prime := blue_aux_q_prime hp hncube hqgt hIcc havoid
    have hrough : ∀ r ∈ (n - p * q).primeFactors, p ≤ r := by
      refine (blue_rough_iff_no_small_prime hp hqprime hqgt hpqI).mpr ?_
      intro r hr
      exact (havoid r hr).2
    have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hqprime.pos
    have hpqlt : p * q < n := blue_mul_lt_of_mem_I hpq0 hpqI
    have hqle : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    have hqrange : q ∈ Finset.range n := by
      rw [Finset.mem_range]
      omega
    simp only [blueHitRow, blueRoughRowCoprime, blueRoughRow, Finset.mem_filter]
    exact ⟨⟨⟨hqrange, hqprime, hqgt, hpqI, hrough⟩, hqcop⟩, hpqcop⟩

/-- The genuine prime row is a one-residue shifted-prime sieve, not a
two-residue sieve over composite `q`. -/
lemma bluePrimeRowBase_card_eq_bjsSieve {n p : ℕ} (hp : p.Prime) :
    ((blueHitRow n p).card : ℝ) =
      BlueFareyBjs.sieveSum (bluePrimeRowBase n p) (fun _ => (1 : ℝ))
        (blueSievePrimes p) (blueShiftBad n p) := by
  classical
  unfold BlueFareyBjs.sieveSum
  rw [bluePrimeRowBase_filter_eq_hitRow (n := n) (p := p) hp]
  simp

/-- A normalized BJS stage bound on the one-residue prime row. -/
lemma bluePrimeRow_card_le_of_bjsStageBounds {n p : ℕ} (hp : p.Prime)
    (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ q ∈ L, q ∈ blueSievePrimes p) (a : ℕ → ℝ)
    (C : ℝ) (err : ℕ → ℝ)
    (hstage : ∀ j, j ≤ L.length →
      (-1 : ℝ) ^ j *
          BlueFareyBjs.switchStageMass (bluePrimeRowBase n p)
            (fun _ => (1 : ℝ)) (blueSievePrimes p)
            (blueShiftBad n p) L j ≤
        (-1 : ℝ) ^ j *
          (C * BlueFareyBjs.switchNormalizedMain a L.length j) + err j) :
    ((blueHitRow n p).card : ℝ) ≤
      C + ∑ j ∈ Finset.range (L.length + 1), err j := by
  rw [bluePrimeRowBase_card_eq_bjsSieve hp]
  exact BlueFareyBjs.sieveSum_le_of_normalized_stage_bounds
    (bluePrimeRowBase n p) (fun _ => (1 : ℝ))
    (blueSievePrimes p) (blueShiftBad n p)
    L hnd hL a C err hstage

open Classical in
/-- With the local-drop normalization, the single-residue prime-row bound
controls twice the prime row cardinality by the drop plus twice the total
stage error. -/
lemma two_mul_bluePrimeRow_card_le_drop_add_of_bjsStageBounds {n p : ℕ}
    (hp : p.Prime) (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ q ∈ L, q ∈ blueSievePrimes p) (a : ℕ → ℝ) (err : ℕ → ℝ)
    (hstage : ∀ j, j ≤ L.length →
      (-1 : ℝ) ^ j *
          BlueFareyBjs.switchStageMass (bluePrimeRowBase n p)
            (fun _ => (1 : ℝ)) (blueSievePrimes p)
            (blueShiftBad n p) L j ≤
        (-1 : ℝ) ^ j *
          (((blueV n (p - 1) - blueV n p) / 2) *
            BlueFareyBjs.switchNormalizedMain a L.length j) + err j) :
    2 * ((blueHitRow n p).card : ℝ) ≤
      (blueV n (p - 1) - blueV n p) +
        2 * (∑ j ∈ Finset.range (L.length + 1), err j) := by
  have h := bluePrimeRow_card_le_of_bjsStageBounds hp
    L hnd hL a ((blueV n (p - 1) - blueV n p) / 2) err hstage
  calc
    2 * ((blueHitRow n p).card : ℝ) ≤
        2 * (((blueV n (p - 1) - blueV n p) / 2) +
          ∑ j ∈ Finset.range (L.length + 1), err j) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (blueV n (p - 1) - blueV n p) +
          2 * (∑ j ∈ Finset.range (L.length + 1), err j) := by ring

end Conjectures.Goldbach
