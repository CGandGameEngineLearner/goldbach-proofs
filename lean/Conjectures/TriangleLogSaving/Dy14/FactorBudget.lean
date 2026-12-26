import Conjectures.TriangleLogSaving.Dy14.PrimeMomentsDefs
import Conjectures.TriangleLogSaving.Dy14.LargeFactor

/-! The logarithm of the product of distinct prime divisors is at most
    the logarithm of the integer. This controls both missing ends of a
    large-prime statistic by first moments. -/

namespace TriangleDensity
open Finset Filter
noncomputable section

def slice (N : ℕ) (a b : ℝ) : Finset ℕ := upto N b \ upto N a

def upperBand (s : ℝ) (N : ℕ) := slice N (1 / 2) (1 - 1000 * s)

def lowerBand (s : ℝ) (N : ℕ) := slice N s (1 / 2 - s)

def bigSum (N n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p => N < p ^ 2), tp N p

def squareScore (s : ℝ) (N : ℕ) : ℕ → ℝ :=
  score (upperBand s N) (fun p => tp N p ^ 2)

def remaining (s d : ℝ) (N n : ℕ) : ℝ :=
  1 - score (lowerBand d N) (tp N) n - score (upperBand s N) (tp N) n

variable {N n p : ℕ} {a b s d : ℝ} {P Q : Finset ℕ}

theorem Dyadic.one_le (hN : Dyadic N) : 1 ≤ (N : ℝ) := by
  have h := hN.large
  exact_mod_cast (show 1 ≤ N by omega)

theorem tp_nonneg (N p : ℕ) : 0 ≤ tp N p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem tp_le (hN : Dyadic N) (hp : 0 < p) :
    tp N p ≤ b ↔ (p : ℝ) ≤ (N : ℝ) ^ b := by
  rw [tp, div_le_iff₀ hN.log_pos, Real.le_rpow_iff_log_le (by exact_mod_cast hp) hN.pos]
  rfl

theorem tp_le_one (hN : Dyadic N) (hp : 0 < p) (hpN : p ≤ N) : tp N p ≤ 1 :=
  (tp_le hN hp).mpr (by rw [Real.rpow_one]; exact_mod_cast hpN)

theorem upto_mono (hN : Dyadic N) (hab : a ≤ b) : upto N a ⊆ upto N b := by
  intro p hp
  obtain ⟨hp, ha⟩ := mem_upto.mp hp
  exact mem_upto.mpr ⟨hp, ha.trans (Real.rpow_le_rpow_of_exponent_le hN.one_le hab)⟩

theorem upto_le_N (hN : Dyadic N) (hb : b ≤ 1) (hp : p ∈ upto N b) : p ≤ N := by
  have h := (mem_upto.mp (upto_mono hN hb hp)).2
  rw [Real.rpow_one] at h
  exact_mod_cast h

theorem mem_slice : p ∈ slice N a b ↔
    p.Prime ∧ (N : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ^ b := by
  rw [slice, Finset.mem_sdiff, mem_upto, mem_upto]
  exact ⟨fun h => ⟨h.1.1, lt_of_not_ge fun hle => h.2 ⟨h.1.1, hle⟩, h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.2⟩, fun h' => h.2.1.not_ge h'.2⟩⟩

theorem upper_primeBand (s : ℝ) (N : ℕ) : PrimeBand s N (upperBand s N) := by
  intro p hp
  obtain ⟨h, hlo, hhi⟩ := mem_slice.mp hp
  exact ⟨h, root_lt_iff.mp hlo, hhi⟩

theorem band_weight (hN : Dyadic N) (hs : 0 ≤ s) (hp : p ∈ upperBand s N) :
    0 ≤ tp N p ∧ tp N p ≤ 1 := by
  refine ⟨tp_nonneg _ _, tp_le_one hN (upper_primeBand s N p hp).1.pos ?_⟩
  exact upto_le_N hN (by linarith : 1 - 1000 * s ≤ 1) (Finset.mem_sdiff.mp hp).1

theorem band_square_weight (hN : Dyadic N) (hs : 0 ≤ s) (hp : p ∈ upperBand s N) :
    0 ≤ tp N p ^ 2 ∧ tp N p ^ 2 ≤ 1 := by
  obtain ⟨h, h'⟩ := band_weight hN hs hp
  exact ⟨sq_nonneg _, pow_le_one₀ h h'⟩

theorem score_union (hPQ : Disjoint P Q) (w : ℕ → ℝ) (n : ℕ) :
    score (P ∪ Q) w n = score P w n + score Q w n :=
  sum_union hPQ

theorem score_mono (h : P ⊆ Q) (N n : ℕ) : score P (tp N) n ≤ score Q (tp N) n := by
  rw [score_filter, score_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h)
    fun p _ _ => tp_nonneg _ _

theorem log_budget (hN : Dyadic N) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hP : ∀ p ∈ P, p.Prime) : score P (tp N) n ≤ 1 := by
  rw [score_as_factors hP hn]
  calc
    _ ≤ ∑ p ∈ n.primeFactors, tp N p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => tp_nonneg _ _
    _ ≤ 1 := by
      unfold tp
      rw [← Finset.sum_div, div_le_iff₀ hN.log_pos, one_mul]
      exact (Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.prime_log_mass n hn).trans
        (Real.log_le_log (by exact_mod_cast hn : (0 : ℝ) < n) (Nat.cast_le.mpr hnN))

theorem bigSum_as_score (hn : 1 ≤ n) (hnN : n ≤ N) :
    bigSum N n = score (upperBand 0 N) (tp N) n := by
  rw [score_as_factors (fun p hp => (upper_primeBand 0 N p hp).1) hn]
  have he : n.primeFactors.filter (fun p => N < p ^ 2) =
      n.primeFactors.filter (fun p => p ∈ upperBand 0 N) := by
    refine filter_congr fun p hp => ?_
    have hle := (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).trans hnN
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [upperBand, mem_slice, root_lt_iff]
    simp only [hprime, mul_zero, sub_zero, Real.rpow_one, Nat.cast_le.mpr hle, and_true, true_and]
  rw [bigSum, he]

theorem upto_first_budget (hN : Dyadic N) (hn : 1 ≤ n) (hnN : n ≤ N) :
    score (upto N (1 / 2)) (tp N) n + bigSum N n ≤ 1 := by
  have hd : Disjoint (upto N (1 / 2)) (upperBand 0 N) :=
    disjoint_left.mpr fun _ hp hq => (Finset.mem_sdiff.mp hq).2 hp
  rw [bigSum_as_score hn hnN, ← score_union hd]
  apply log_budget hN hn hnN
  intro p hp
  rcases mem_union.mp hp with h | h
  · exact (mem_upto.mp h).1
  · exact (upper_primeBand 0 N p h).1

theorem upper_le_big (hN : Dyadic N) (hs : 0 ≤ s) (hn : 1 ≤ n) (hnN : n ≤ N) :
    score (upperBand s N) (tp N) n ≤ bigSum N n := by
  rw [bigSum_as_score hn hnN]
  apply score_mono
  intro p hp
  obtain ⟨hp, hlo, hhi⟩ := mem_slice.mp hp
  exact mem_slice.mpr ⟨hp, hlo, hhi.trans
    (Real.rpow_le_rpow_of_exponent_le hN.one_le (by linarith))⟩

theorem lower_le_first (hN : Dyadic N) (hd : 0 ≤ d) :
    lowerBand d N ⊆ upto N (1 / 2) :=
  (Finset.sdiff_subset).trans (upto_mono hN (by linarith : 1 / 2 - d ≤ 1 / 2))

theorem square_tail_point (hN : Dyadic N) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    |bigSum N n ^ 2 - squareScore s N n| ≤ 2 * remaining s d N n := by
  have hlo := score_mono (lower_le_first hN hd) N n
  have hsum := upto_first_budget hN hn hnN
  have h0 : 0 ≤ score (lowerBand d N) (tp N) n :=
    score_nonneg (fun _ _ => tp_nonneg _ _) _
  have hu := upper_le_big hN hs hn hnN
  have hu0 : 0 ≤ score (upperBand s N) (tp N) n :=
    score_nonneg (fun _ _ => tp_nonneg _ _) _
  have h1 : bigSum N n ≤ 1 := by linarith
  have h2 : 0 ≤ bigSum N n ^ 2 - score (upperBand s N) (tp N) n ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hu0 hu _)
  rw [squareScore, ← score_sq (upper_primeBand s N) hn hnN, abs_of_nonneg h2, remaining]
  have h3 := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2 - (bigSum N n + score (upperBand s N) (tp N) n) by linarith)
  linarith

end
end TriangleDensity
