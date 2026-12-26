import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorPure

/-!
The four product sieve lemmas adapt sieveM_level_pair, sieveM_level,
sieveM_apply and sieveM_main from Conjectures.Goldbach.KcTargetThm12Existence
modules InteriorArithmetic and InteriorPure, based on zicanc,
KcTargetThm12Asymptotic at d0eb482f7, Apache-2.0.

The multiplier can have arbitrarily large prime factors. To solve the
congruences it suffices to assume that the multiplier is coprime to h.
-/

namespace TriangleDensity

open Finset KcSieveParameters KcSieveInterior

variable {ζ : ℝ}

private theorem productSieve_level_pair (N a h n₁ m : ℕ)
    (hah : Nat.Coprime a h)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N)
    (T₁ T₂ : Finset ℕ) (hT₁ : ∀ l ∈ T₁, l ∈ PA ζ N a) (hT₂ : ∀ l ∈ T₂, l ∈ N.primeFactors) :
    |(((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
          (∀ l ∈ T₁, l ∣ N - a * n) ∧ ∀ l ∈ T₂, l ∣ n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) /
          ((h : ℝ) * ((∏ l ∈ T₁, (l : ℝ)) * ∏ l ∈ T₂, (l : ℝ)))| ≤ 1 := by
  have hprime1 : ∀ l ∈ T₁, Nat.Prime l := fun l hl => (sieveM_mem_PA (hT₁ l hl)).1
  have hprime2 : ∀ l ∈ T₂, Nat.Prime l := fun l hl => Nat.prime_of_mem_primeFactors (hT₂ l hl)
  have hQ1 : Nat.Coprime h (∏ l ∈ T₁, l) :=
    Nat.Coprime.prod_right (fun l hl => sieveM_coprime_rough_PA hh hhp (hT₁ l hl))
  have haQ : Nat.Coprime a (h * ∏ l ∈ T₁, l) := by
    apply Nat.Coprime.mul_right hah
    apply Nat.Coprime.prod_right
    intro l hl
    obtain ⟨hp, hla, -, -⟩ := sieveM_mem_PA (hT₁ l hl)
    exact ((hp.coprime_iff_not_dvd).mpr hla).symm
  have hQe : Nat.Coprime (h * ∏ l ∈ T₁, l) (∏ l ∈ T₂, l) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.prod_right
      intro l hl
      exact Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (hT₂ l hl)) hhN
    · apply Nat.Coprime.prod_left
      intro l₁ h₁
      apply Nat.Coprime.prod_right
      intro l₂ h₂
      obtain ⟨hp, -, hlN, -⟩ := sieveM_mem_PA (hT₁ l₁ h₁)
      exact (hp.coprime_iff_not_dvd).mpr
        (fun hd => hlN (hd.trans (Nat.dvd_of_mem_primeFactors (hT₂ l₂ h₂))))
  have he1 : ∏ l ∈ T₁, l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l hl => (hprime1 l hl).ne_zero)
  have he2 : ∏ l ∈ T₂, l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l hl => (hprime2 l hl).ne_zero)
  have hQ0 : h * ∏ l ∈ T₁, l ≠ 0 := Nat.mul_ne_zero (by omega) he1
  obtain ⟨r, hr⟩ := sieveM_class N a (h * ∏ l ∈ T₁, l) (∏ l ∈ T₂, l) hQ0 haQ hQe
  have hset : (Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
        (∀ l ∈ T₁, l ∣ N - a * n) ∧ ∀ l ∈ T₂, l ∣ n) =
      (Finset.Icc n₁ m).filter (fun n => Nat.mod n (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l) =
        Nat.mod r (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l)) := by
    apply Finset.filter_congr
    intro n hn
    have hn2 : a * n ≤ N := le_trans (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hn).2) ham
    refine Iff.trans ?_ (hr n hn2)
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hQ1 h1
        ((sieveM_prod_dvd_iff T₁ hprime1 _).mpr h2), (sieveM_prod_dvd_iff T₂ hprime2 _).mpr h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨(Nat.dvd_mul_right _ _).trans h1,
        (sieveM_prod_dvd_iff T₁ hprime1 _).mp ((Nat.dvd_mul_left _ _).trans h1),
        (sieveM_prod_dvd_iff T₂ hprime2 _).mp h3⟩
  rw [hset]
  have hM0 : 0 < h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l :=
    Nat.pos_of_ne_zero (Nat.mul_ne_zero hQ0 he2)
  have key := sieveM_count_class (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l) r n₁ m hM0 hnm
  have hcast : ((h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l : ℕ) : ℝ) =
      (h : ℝ) * ((∏ l ∈ T₁, (l : ℝ)) * ∏ l ∈ T₂, (l : ℝ)) := by
    push_cast
    ring
  rw [hcast] at key
  exact key

/-- Level of distribution in the form needed by the pure sieve: the sifting set is
`PA ζ N a ∪ N.primeFactors`, with remainder at most one for every subset. -/
private theorem productSieve_level (N a h n₁ m : ℕ)
    (hah : Nat.Coprime a h)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N)
    (T : Finset ℕ) (hT : T ⊆ PA ζ N a ∪ N.primeFactors) :
    |(∑ _n ∈ ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
          (fun n => T ⊆ (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
            N.primeFactors.filter (fun l => l ∣ n)), (1 : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * ∏ l ∈ T, (1 : ℝ) / (l : ℝ)| ≤ 1 := by
  have hT1 : ∀ l ∈ T.filter (fun l => ¬ l ∣ N), l ∈ PA ζ N a := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rcases Finset.mem_union.mp (hT hl.1) with h1 | h1
    · exact h1
    · exact absurd (Nat.dvd_of_mem_primeFactors h1) hl.2
  have hT2 : ∀ l ∈ T.filter (fun l => l ∣ N), l ∈ N.primeFactors := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rcases Finset.mem_union.mp (hT hl.1) with h1 | h1
    · exact absurd hl.2 (sieveM_mem_PA h1).2.2.1
    · exact h1
  have key := productSieve_level_pair N a h n₁ m hah hh hhN hhp hnm ham
    (T.filter (fun l => ¬ l ∣ N)) (T.filter (fun l => l ∣ N)) hT1 hT2
  have hset : ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
        (fun n => T ⊆ (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
          N.primeFactors.filter (fun l => l ∣ n)) =
      (Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
        (∀ l ∈ T.filter (fun l => ¬ l ∣ N), l ∣ N - a * n) ∧
          ∀ l ∈ T.filter (fun l => l ∣ N), l ∣ n) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    apply and_congr_right
    intro _
    constructor
    · intro hsub
      constructor
      · intro l hl
        have hl' := Finset.mem_filter.mp hl
        rcases Finset.mem_union.mp (hsub hl'.1) with h1 | h1
        · exact (Finset.mem_filter.mp h1).2
        · exact absurd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1) hl'.2
      · intro l hl
        have hl' := Finset.mem_filter.mp hl
        rcases Finset.mem_union.mp (hsub hl'.1) with h1 | h1
        · exact absurd hl'.2 (sieveM_mem_PA (Finset.mem_filter.mp h1).1).2.2.1
        · exact (Finset.mem_filter.mp h1).2
    · rintro ⟨h1, h2⟩ l hl
      by_cases hlN : l ∣ N
      · have hl2 : l ∈ T.filter (fun l => l ∣ N) := Finset.mem_filter.mpr ⟨hl, hlN⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT2 l hl2, h2 l hl2⟩)
      · have hl1 : l ∈ T.filter (fun l => ¬ l ∣ N) := Finset.mem_filter.mpr ⟨hl, hlN⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT1 l hl1, h1 l hl1⟩)
  have hprod : ∏ l ∈ T, (1 : ℝ) / (l : ℝ) =
      1 / ((∏ l ∈ T.filter (fun l => ¬ l ∣ N), (l : ℝ)) *
        ∏ l ∈ T.filter (fun l => l ∣ N), (l : ℝ)) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not T (fun l => l ∣ N) (fun l => (l : ℝ))
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← h1, mul_comm]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hset, hprod, div_mul_div_comm, mul_one]
  exact key

/-- The pure sieve applied to the integers `n` of the interval with `h ∣ N - a n`, with free
truncation parameter `R` and any bound `G` for the sum of the densities. -/
private theorem productSieve_apply (N a h n₁ m : ℕ) (hN : N ≠ 0)
    (hah : Nat.Coprime a h)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N) (R : ℕ) (G : ℝ)
    (hG : ∑ l ∈ PA ζ N a ∪ N.primeFactors, (1 : ℝ) / (l : ℝ) ≤ G)
    (hGR : 2 * G ≤ (R : ℝ) + 2) :
    |(((Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * V2 ζ N a| ≤
      3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        (((PA ζ N a ∪ N.primeFactors).card : ℝ) + 1) ^ (R + 1) := by
  have hbrun : |(∑ _n ∈ ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
          (fun n => (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
            N.primeFactors.filter (fun l => l ∣ n) = ∅), (1 : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) *
          ∏ l ∈ PA ζ N a ∪ N.primeFactors, (1 - (1 : ℝ) / (l : ℝ))| ≤
      3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        1 * (((PA ζ N a ∪ N.primeFactors).card : ℝ) + 1) ^ (R + 1) :=
    brun_pure ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)) (fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (PA ζ N a ∪ N.primeFactors)
      (fun n => (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
        N.primeFactors.filter (fun l => l ∣ n))
      (fun n _ => Finset.union_subset_union (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
      (fun l => (1 : ℝ) / (l : ℝ)) (fun l _ => div_nonneg zero_le_one (Nat.cast_nonneg l))
      (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      R 1 zero_le_one
      (fun T hT _ => productSieve_level N a h n₁ m hah hh hhN hhp hnm ham T hT) G hG hGR
  have hset : ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
        (fun n => (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
          N.primeFactors.filter (fun l => l ∣ n) = ∅) =
      (Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
        ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    rw [Finset.union_eq_empty, Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff,
      sieveM_coprime_iff hN n]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun l hl => h3 hl, h1, fun l hl => h2 hl⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, fun l hl => h3 l hl, fun l hl => h1 l hl⟩
  have hprod : ∏ l ∈ PA ζ N a ∪ N.primeFactors, (1 - (1 : ℝ) / (l : ℝ)) = V2 ζ N a := by
    unfold V2
    exact Finset.prod_union (Finset.disjoint_left.mpr
      (fun l h1 h2 => (sieveM_mem_PA h1).2.2.1 (Nat.dvd_of_mem_primeFactors h2)))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, hset, hprod] at hbrun
  exact hbrun

/-- The pure interval sieve, now for any fixed `0 < ζ < 1`. The local
statement uses the common numerical estimates, so its threshold is independent
of the multiplier and the interval. -/
private theorem productSieve_main {ν A : ℝ} (N a h n₁ m : ℕ) (E : Estimates ζ ν A N)
    (hah : Nat.Coprime a h)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N) :
    |(((Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * V2 ζ N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) *
          Real.exp (-depth ζ (Real.log (N : ℝ))) + (N : ℝ) ^ ν := by
  have hN : N ≠ 0 := by have := E.large; omega
  let L := Real.log (N : ℝ)
  let R := rank ζ L
  let G := depth ζ L
  let X := ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)
  have hcardP := sieveM_card_P_le N a hN (ζ := ζ)
  have hG : ∑ p ∈ PA ζ N a ∪ N.primeFactors, (1 : ℝ) / (p : ℝ) ≤ G := by
    apply E.pure_density
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hp, -, -, hple⟩ := sieveM_mem_PA hp
      exact ⟨hp, by exact_mod_cast hple.trans E.cutoff_le_N⟩
    · exact ⟨Nat.prime_of_mem_primeFactors hp,
        Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hR : 2 * G ≤ (R : ℝ) + 2 := by
    have hG0 : 0 ≤ G := Real.rpow_nonneg (zero_le_one.trans E.log_large) _
    have h := E.rank_lower
    change 16 * G ≤ (R : ℝ) at h
    linarith
  have hcount := E.subset_cost_of_le (K := ((PA ζ N a ∪ N.primeFactors).card : ℝ) + 1)
    (by positivity) (by dsimp [zz] at hcardP; linarith)
  refine (productSieve_apply N a h n₁ m hN hah hh hhN hhp hnm ham R G hG hR).trans ?_
  calc
    _ = X * (3 * (G ^ (R + 1) / ((R + 1).factorial : ℝ))) +
        (((PA ζ N a ∪ N.primeFactors).card : ℝ) + 1) ^ (R + 1) := by
      dsimp [X]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left E.factorial_tail (by dsimp [X]; positivity)) hcount

theorem sieve_product_dyadic_factor {N q : ℕ} (hD : Dyadic N)
    (hq : q.Prime) (hd : q ∣ N) : q = 2 := by
  obtain ⟨k, -, rfl⟩ := hD
  exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)

/-- On the interval, the primes dividing N and those in PA account for all
small possible prime divisors of the positive difference. -/
private theorem productSieve_rough_iff {N a h n : ℕ} (hD : Dyadic N)
    (hz : 2 ≤ zz zeta N) (haN : a.Coprime N) (han : a * n < N) :
    (h ∣ N - a * n ∧ ∀ q ∈ (N - a * n).primeFactors, zz zeta N < (q : ℝ)) ↔
      n.Coprime N ∧ h ∣ N - a * n ∧ ∀ q ∈ PA zeta N a, ¬ q ∣ N - a * n := by
  have hM : N - a * n ≠ 0 := by omega
  constructor
  · rintro ⟨hd, hr⟩
    refine ⟨?_, hd, ?_⟩
    · apply Nat.coprime_of_dvd
      intro q hq hqn hqN
      have hqM : q ∣ N - a * n := Nat.dvd_sub hqN (hqn.mul_left a)
      have hbig := hr q (Nat.mem_primeFactors.mpr ⟨hq, hqM, hM⟩)
      rw [sieve_product_dyadic_factor hD hq hqN, Nat.cast_ofNat] at hbig
      exact (not_lt.mpr hz) hbig
    · intro q hq hqM
      obtain ⟨hprime, -, -, hsmall⟩ := sieveM_mem_PA hq
      exact (not_lt.mpr hsmall) (hr q (Nat.mem_primeFactors.mpr ⟨hprime, hqM, hM⟩))
  · rintro ⟨hnN, hd, hPA⟩
    refine ⟨hd, fun q hq => ?_⟩
    obtain ⟨hprime, hqM, -⟩ := Nat.mem_primeFactors.mp hq
    have hqN : ¬ q ∣ N := by
      intro hdiv
      have hdvd : q ∣ (N - a * n) + a * n := by
        rw [Nat.sub_add_cancel han.le]
        exact hdiv
      exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt
        ((Nat.dvd_add_right hqM).mp hdvd) hdiv (haN.mul_left hnN)
    have hqa : ¬ q ∣ a := by
      intro hdiv
      apply hqN
      exact (Nat.sub_add_cancel han.le) ▸ hqM.add (hdiv.mul_right n)
    by_contra! hsmall
    exact hPA q (sieveP_mem_PA.mpr ⟨Nat.le_floor hsmall, hprime, hqa, hqN⟩) hqM

theorem sieve_product_density (N a : ℕ) : 0 ≤ V2 zeta N a ∧ V2 zeta N a ≤ 1 := by
  have hprod : ∏ q ∈ PA zeta N a ∪ N.primeFactors, (1 - 1 / (q : ℝ)) = V2 zeta N a := by
    unfold V2
    exact Finset.prod_union (Finset.disjoint_left.mpr
      (fun q h1 h2 => (sieveM_mem_PA h1).2.2.1 (Nat.dvd_of_mem_primeFactors h2)))
  have hnonneg : ∀ q ∈ PA zeta N a ∪ N.primeFactors, 0 ≤ 1 - 1 / (q : ℝ) := by
    intro q hq
    have hp : q.Prime := (mem_union.mp hq).elim
      (fun h => (sieveM_mem_PA h).1) Nat.prime_of_mem_primeFactors
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hq1)).mpr hq1)
  rw [← hprod]
  exact ⟨Finset.prod_nonneg hnonneg,
    Finset.prod_le_one₀ hnonneg (fun q _ => sub_le_self _ (by positivity))⟩

theorem sieve_product_cutoff {N : ℕ} {ν A : ℝ} (E : Estimates zeta ν A N) :
    2 ≤ zz zeta N ∧ zz zeta N ≤ (N : ℝ) ^ ν := by
  have hz : 2 ≤ zz zeta N := by
    unfold zz
    linarith [E.cutoff_room, E.log_large]
  refine ⟨hz, ?_⟩
  calc
    zz zeta N = zz zeta N ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ zz zeta N ^ (rank zeta (Real.log (N : ℝ)) + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := E.subset_cost_of_le (by linarith)
      (by unfold zz; linarith [E.log_large])

/-- The uniform error uses the original ambient N for both multipliers. -/
theorem sieve_product_interval {ν : ℝ} {N a h l r : ℕ} (E : Estimates zeta ν 13 N)
    (hD : Dyadic N) (ha : 1 ≤ a) (haN : a.Coprime N) (hah : a.Coprime h)
    (hh : 1 ≤ h) (hhN : h.Coprime N) (hhp : ∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ))
    (hl : 1 ≤ l) (hlr : l ≤ r + 1) (har : a * r < N) :
    |localSum N a h l r (fun _ => 1) -
      ((r + 1 - l : ℕ) : ℝ) / (h : ℝ) * V2 zeta N a| ≤
      (N : ℝ) / ((a : ℝ) * h * lg N ^ 13) + (N : ℝ) ^ ν := by
  have hset : (Icc l r).filter (fun n => h ∣ N - a * n ∧
        ∀ q ∈ (N - a * n).primeFactors, zz zeta N < (q : ℝ)) =
      (Icc l r).filter (fun n => n.Coprime N ∧ h ∣ N - a * n ∧
        ∀ q ∈ PA zeta N a, ¬ q ∣ N - a * n) := by
    refine Finset.filter_congr fun n hn => ?_
    exact productSieve_rough_iff hD (sieve_product_cutoff E).1 haN
      ((Nat.mul_le_mul_left a (mem_Icc.mp hn).2).trans_lt har)
  unfold localSum
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hset]
  refine (productSieve_main N a h l r E hah hh hhN hhp hlr har.le).trans ?_
  have hlen : ((r + 1 - l : ℕ) : ℝ) ≤ (N : ℝ) / a := by
    have ha0 : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
    apply (le_div_iff₀ ha0).mpr
    have hmul : (r + 1 - l) * a ≤ N := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left a (show r + 1 - l ≤ r by omega)).trans har.le
    exact_mod_cast hmul
  have hL : 0 < lg N := zero_lt_one.trans_le E.log_large
  have htail : Real.exp (-depth zeta (Real.log (N : ℝ))) ≤ (lg N ^ 13)⁻¹ := by
    refine E.logarithmic_tail.trans_eq ?_
    unfold lg at *
    rw [Real.rpow_neg hL.le]
    congr 1
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 13
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ (N : ℝ) / a / h * (lg N ^ 13)⁻¹ :=
      mul_le_mul (div_le_div_of_nonneg_right hlen (Nat.cast_nonneg _)) htail
        (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [div_div, ← div_eq_mul_inv, div_div]

end TriangleDensity
