import Conjectures.Goldbach.SurplusAffineHingeSize.ConclusionDefs

import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

/- Adapted from AlpogeAquilaIntegratedHingeHighRankTail.Parseval,
   replacing the real divisor sum by its squarefree subset expansion. -/
set_option maxHeartbeats 2500000 in
private lemma Dfun_eq_sum_powerset (N n : ℕ) (hn : n ≠ 0) (z : ℝ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log (d : ℝ) / Real.log (N : ℝ))) = ∑ S ∈ n.primeFactors.powerset,
      ((-1 : ℝ) ^ S.card) * max 0 (z - Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ)) := by
  classical
  have hfilt : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log (d : ℝ) / Real.log (N : ℝ)) =
      ∑ d ∈ n.divisors.filter Squarefree, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log (d : ℝ) / Real.log (N : ℝ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd hnd
    have hnsq : ¬ Squarefree d := fun hs => hnd (Finset.mem_filter.mpr ⟨hd, hs⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have hdvd : (∏ p ∈ S, p) ∣ n :=
      AlpogeAquilaHingeAux.prod_primes_dvd_of_all_dvd S hpr
        (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      (AlpogeAquilaHingeAux.squarefree_and_moebius_prod_primes S hpr).1⟩
  · intro A hA B hB hEq
    have hsubA : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hsubB : B ⊆ n.primeFactors := Finset.mem_powerset.mp hB
    have hprA : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsubA hp)
    have hprB : ∀ p ∈ B, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsubB hp)
    ext p
    constructor
    · intro hp
      have hd : p ∣ ∏ q ∈ B, q := hEq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := AlpogeAquilaHingeAux.prime_dvd_finset_prod (hprA p hp) B hd
      exact ((Nat.prime_dvd_prime_iff_eq (hprA p hp) (hprB q hq)).mp hpq) ▸ hq
    · intro hp
      have hd : p ∣ ∏ q ∈ A, q := hEq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := AlpogeAquilaHingeAux.prime_dvd_finset_prod (hprB p hp) A hd
      exact ((Nat.prime_dvd_prime_iff_eq (hprB p hp) (hprA q hq)).mp hpq) ▸ hq
  · intro d hd
    obtain ⟨hdv, hsq⟩ := Finset.mem_filter.mp hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hdv).1
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsq
  · intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    rw [(AlpogeAquilaHingeAux.squarefree_and_moebius_prod_primes S hpr).2]

set_option maxHeartbeats 2500000 in
private lemma log_prod_div_log_eq_sum (N : ℕ) (S : Finset ℕ) (hpr : ∀ p ∈ S, Nat.Prime p) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ) =
      ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ) := by
  have hne : ∀ p ∈ S, (p : ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (hpr p hp).ne_zero
  rw [Nat.cast_prod, Real.log_prod hne, Finset.sum_div]


set_option maxHeartbeats 2500000 in
lemma cut_eq (N n : ℕ) (hn : 1 ≤ n) (b : ℝ) :
    cut (lx N) n.primeFactors b =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) * max 0 (b - lx N d) := by
  unfold cut lx
  rw [Dfun_eq_sum_powerset N n (by omega) b]
  refine sum_congr rfl fun s hs => ?_
  have hpr : ∀ p ∈ s, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  rw [log_prod_div_log_eq_sum N s hpr]

set_option maxHeartbeats 2500000 in
theorem to_cut : Bridge := by
  intro N n V _ hn hV
  rw [cut_eq N n hn]
  refine sum_congr rfl fun d hd => ?_
  have hpos : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  rw [mul_one,Real.log_div hV.ne' hpos.ne',sub_div,max_comm]
  rfl

set_option maxHeartbeats 2500000 in
theorem trivial_cut (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n)
    (b : ℝ) (_hb : 0 ≤ b) (hb' : b ≤ 1) :
    |cut (lx N) n.primeFactors b| ≤ (n.divisors.card:ℝ) := by
  rw [cut_eq N n hn]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul,abs_of_nonneg (le_max_left (0:ℝ) _)]
      have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hx : 0 ≤ lx N d := div_nonneg
        (Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hd))
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
      exact mul_le_one₀ hm (le_max_left _ _) (max_le zero_le_one (by linarith))
    _ = _ := by simp
end SASH
