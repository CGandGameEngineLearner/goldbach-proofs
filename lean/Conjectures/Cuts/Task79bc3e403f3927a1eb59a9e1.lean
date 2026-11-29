import Mathlib
import Conjectures.Goldbach.RoughFifthMass

/-!
# Cut L-goldbach-cut-79bc3e403f3927a1eb59a9e1

Windows starting at zero: for every large even N and H at least N^(817/1000), at least
c * C0 * D * H / (log N)^2 primes p in [0,H] have N - p at least 2 with no prime factor
at most N^(1/10).

Method (adapted from Conjectures.Goldbach.RoughFifthMass, whose Bombieri-Vinogradov input
and Rosser linear lower sieve are reused, and from the twin template
Conjectures.Cuts.Task99e80d58f6e0903252cdff36):

* a one-dimensional BoundingSieve over the primes p in [0,H], sifting the reflected
  sequence p |-> N - p by the primes q with q^10 <= N and q not dividing N;
* the remainder sum is bounded by Bombieri-Vinogradov at the endpoint H (level
  H^(19/40), saving (log H)^2), because the window starts at zero;
* the main term is the Rosser lower weight at level H^(19/40) with sifting cutoff
  z = D^(5/11) >= N^(1/10), where s = 11/5 > 2;
* the sifted density is at least b * D / log N, where D is the singular factor of N
  (the primes dividing N are removed from the primorial and restored with the factor
  (q-1)/(q-2); the primes above N^(1/10) cost at most 2^9);
* the constant C0 is only used through C0 <= 1.
-/

open Finset

namespace Conjectures.Cuts.Task79bc3e403f3927a1eb59a9e1_aux

open GoldbachRoughFifth OAI.LargePrimeGaps

def sievingPrimes' (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ q^10 ≤ N ∧ ¬q ∣ N

def primorial' (N : ℕ) : ℕ := ∏ q ∈ sievingPrimes' N, q

noncomputable def density' (N : ℕ) : ℝ := ∏ q ∈ sievingPrimes' N, (1 - 1/((q:ℝ)-1))

def prefixPrimes (H : ℕ) : Finset ℕ := (range (H+1)).filter fun p => p.Prime

def roughHits (N H : ℕ) : Finset ℕ :=
  (prefixPrimes H).filter fun p => (N-p).Coprime (primorial' N)

def targetSet (N H : ℕ) : Finset ℕ :=
  {p ∈ Icc 0 H | p.Prime ∧ 2 ≤ N - p ∧ ∀ q ∈ (N-p).primeFactors, N < q^10}

noncomputable def singFactor (N : ℕ) : ℝ :=
  ∏ q ∈ N.primeFactors with 2 < q, ((q:ℝ)-1)/((q:ℝ)-2)

noncomputable def level' (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (9 / 20 : ℝ)⌋₊

noncomputable def c0 : ℝ :=
  ∏' (q : ℕ), if Nat.Prime q ∧ (2 : ℕ) < q then (1 : ℝ) - (1 : ℝ) / ((q : ℝ) - (1 : ℝ)) ^ (2 : ℕ)
    else (1 : ℝ)

private theorem c0Factor_le_one (q : ℕ) :
    (if Nat.Prime q ∧ (2 : ℕ) < q then (1 : ℝ) - (1 : ℝ) / ((q : ℝ) - (1 : ℝ)) ^ (2 : ℕ)
      else (1 : ℝ)) ≤ 1 := by
  split_ifs with h
  · have hq : (2 : ℝ) < (q : ℝ) := by exact_mod_cast h.2
    have hX : (1 : ℝ) ≤ ((q : ℝ) - 1) ^ (2 : ℕ) := by nlinarith
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((q : ℝ) - 1) ^ (2 : ℕ) :=
      div_nonneg zero_le_one (zero_le_one.trans hX)
    linarith
  · exact le_rfl

private theorem c0Factor_nonneg (q : ℕ) :
    (0 : ℝ) ≤
      (if Nat.Prime q ∧ (2 : ℕ) < q then (1 : ℝ) - (1 : ℝ) / ((q : ℝ) - 1) ^ (2 : ℕ)
        else (1 : ℝ)) := by
  split_ifs with h
  · have hq : (2 : ℝ) < (q : ℝ) := by exact_mod_cast h.2
    have hX : (1 : ℝ) ≤ ((q : ℝ) - 1) ^ (2 : ℕ) := by nlinarith
    have hpos : (0 : ℝ) < ((q : ℝ) - 1) ^ (2 : ℕ) := lt_of_lt_of_le zero_lt_one hX
    have hle : (1 : ℝ) / ((q : ℝ) - 1) ^ (2 : ℕ) ≤ 1 := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith
  · exact zero_le_one

theorem c0_le_one : c0 ≤ 1 := by
  unfold c0
  by_cases h : Multipliable (fun q : ℕ =>
      if Nat.Prime q ∧ (2 : ℕ) < q then (1 : ℝ) - (1 : ℝ) / ((q : ℝ) - (1 : ℝ)) ^ (2 : ℕ)
      else (1 : ℝ))
  · exact h.tprod_le_of_prod_range_le fun n =>
      Finset.prod_le_one₀ (fun i _ ↦ c0Factor_nonneg i) (fun i _ ↦ c0Factor_le_one i)
  · rw [tprod_eq_one_of_not_multipliable h]

theorem singFactor_one_le (N : ℕ) : 1 ≤ singFactor N := by
  unfold singFactor
  calc (1:ℝ) = ∏ _q ∈ N.primeFactors.filter (fun q => 2 < q), (1:ℝ) := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun q hq => by positivity) (fun q hq => ?_)
      have hq2 : 2 < q := (mem_filter.mp hq).2
      have hqR : (2:ℝ) < q := by exact_mod_cast hq2
      have hpos : (0:ℝ) < q - 2 := by linarith
      rw [le_div_iff₀ hpos]
      linarith

theorem card_primeFactors_le (N : ℕ) (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N:ℝ) := by
  have h2 : 2 ^ N.primeFactors.card ≤ ∏ q ∈ N.primeFactors, q := by
    calc 2 ^ N.primeFactors.card = ∏ _q ∈ N.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod₀ (fun q hq => by positivity)
          (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
  have hdiv : (∏ q ∈ N.primeFactors, q) ∣ N := Nat.prod_primeFactors_dvd N
  have h3 : 2 ^ N.primeFactors.card ≤ N := h2.trans (Nat.le_of_dvd (by omega) hdiv)
  have h4 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N:ℝ) := by
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast h3 : (2:ℝ)^(N.primeFactors.card) ≤ (N:ℝ))
    rwa [Real.log_pow] at hlog
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h5 : (N.primeFactors.card : ℝ) * (1/2) ≤ (N.primeFactors.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
  linarith


/-- The primes `q` with `2 < q` and `q ^ 10 ≤ N`. -/
def fullPrimes (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ 2 < q ∧ q^10 ≤ N

/-- The primes of `fullPrimes N` that divide `N`; these are the ones `sievingPrimes' N` drops. -/
def removedPrimes (N : ℕ) : Finset ℕ := (fullPrimes N).filter fun q => q ∣ N

/-- A power of two just above `sqrt N`. -/
def pow2Modulus (N : ℕ) : ℕ := 2 ^ (Nat.log 2 (Nat.sqrt N) + 1)

lemma factor_eq {q : ℕ} (hq : 2 ≤ q) :
    1 - 1/((q:ℝ)-1) = ((q:ℝ)-2)/((q:ℝ)-1) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hne : ((q:ℝ)-1) ≠ 0 := by linarith
  field_simp
  ring

lemma factor_pos {q : ℕ} (hq : 2 < q) : 0 < 1 - 1/((q:ℝ)-1) := by
  have h3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  rw [factor_eq (by omega)]
  exact div_pos (by linarith) (by linarith)

lemma factor_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ 1 - 1/((q:ℝ)-1) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [factor_eq hq]
  exact div_nonneg (by linarith) (by linarith)

lemma factor_le_one {q : ℕ} (hq : 2 ≤ q) : 1 - 1/((q:ℝ)-1) ≤ 1 := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [factor_eq hq, div_le_iff₀ (by linarith : (0:ℝ) < (q:ℝ)-1)]
  linarith

lemma factor_mul_ratio {q : ℕ} (hq : 2 < q) :
    (1 - 1/((q:ℝ)-1)) * (((q:ℝ)-1)/((q:ℝ)-2)) = 1 := by
  have h3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : ((q:ℝ)-1) ≠ 0 := by linarith
  have h2 : ((q:ℝ)-2) ≠ 0 := by linarith
  rw [factor_eq (by omega)]
  field_simp

lemma ratio_nonneg {q : ℕ} (hq : 2 < q) : 0 ≤ ((q:ℝ)-1)/((q:ℝ)-2) := by
  have h3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (by linarith) (by linarith)

lemma ratio_le_two {q : ℕ} (hq : 2 < q) : ((q:ℝ)-1)/((q:ℝ)-2) ≤ 2 := by
  have h3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀ (by linarith : (0:ℝ) < (q:ℝ)-2)]
  linarith

lemma sqrt_ten_le {N : ℕ} (hN : 100 ≤ N) : 10 ≤ Nat.sqrt N := by
  have h : (10:ℕ)^2 ≤ N := by omega
  exact Nat.le_sqrt'.mpr h

lemma modulus_gt_sqrt {N : ℕ} : Nat.sqrt N < pow2Modulus N := by
  unfold pow2Modulus
  exact Nat.lt_pow_succ_log_self (by norm_num) (Nat.sqrt N)

lemma modulus_le_two_mul_sqrt {N : ℕ} (hN : 100 ≤ N) :
    pow2Modulus N ≤ 2 * Nat.sqrt N := by
  have hne : Nat.sqrt N ≠ 0 := by have := sqrt_ten_le hN; omega
  have h := Nat.pow_log_le_self 2 hne
  unfold pow2Modulus
  rw [pow_succ]
  omega

lemma modulus_le {N : ℕ} (hN : 100 ≤ N) : pow2Modulus N ≤ N := by
  have h1 := modulus_le_two_mul_sqrt hN
  have h2 := sqrt_ten_le hN
  have h3 : (Nat.sqrt N)^2 ≤ N := Nat.sqrt_le' N
  have h4 : 2 * Nat.sqrt N ≤ (Nat.sqrt N)^2 := by
    calc 2 * Nat.sqrt N = Nat.sqrt N * 2 := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul_left _ (by omega)
      _ = (Nat.sqrt N)^2 := by ring
  omega

lemma modulus_sq_gt {N : ℕ} : N < (pow2Modulus N)^2 := by
  have h1 : Nat.sqrt N + 1 ≤ pow2Modulus N := by
    have := modulus_gt_sqrt (N := N); omega
  have h2 : N < (Nat.sqrt N + 1)^2 := Nat.lt_succ_sqrt' N
  have h3 : (Nat.sqrt N + 1)^2 ≤ (pow2Modulus N)^2 := Nat.pow_le_pow_left h1 2
  omega

lemma modulus_even {N : ℕ} : Even (pow2Modulus N) := by
  unfold pow2Modulus
  exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))

lemma modulus_ge_six {N : ℕ} (hN : 100 ≤ N) : 6 ≤ pow2Modulus N := by
  have h1 := modulus_gt_sqrt (N := N)
  have h2 := sqrt_ten_le hN
  omega

lemma mem_sievingPrimes {N q : ℕ} (hq : q ∈ fullPrimes N) :
    q ∈ sievingPrimes (pow2Modulus N) := by
  obtain ⟨hqr, hprime, h2q, h10⟩ := mem_filter.mp hq
  have hq5 : q^5 < pow2Modulus N := by
    by_contra hge
    have hge' : pow2Modulus N ≤ q^5 := Nat.le_of_not_lt hge
    have hsq : (pow2Modulus N)^2 ≤ (q^5)^2 := Nat.pow_le_pow_left hge' 2
    have hq10 : (q^5)^2 = q^10 := by ring
    have hlt := modulus_sq_gt (N := N)
    omega
  have hqle : q ≤ pow2Modulus N := by
    have : q ≤ q^5 := le_self_pow₀ (by omega) (by norm_num)
    omega
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), hprime, hq5.le, ?_⟩
  intro hdvd
  have hd2 : q ∣ 2 :=
    hprime.dvd_of_dvd_pow (show q ∣ 2 ^ (Nat.log 2 (Nat.sqrt N) + 1) from hdvd)
  have := Nat.le_of_dvd (by norm_num) hd2
  omega

lemma step1 {N : ℕ} (hN : 100 ≤ N) {c : ℝ} (hc : 0 < c)
    (hden : ∀ M : ℕ, 6 ≤ M → Even M → c / Real.log (M:ℝ) ≤ sieveDensity M) :
    c / Real.log (N:ℝ) ≤ ∏ q ∈ fullPrimes N, (1 - 1/((q:ℝ)-1)) := by
  have hsub : fullPrimes N ⊆ sievingPrimes (pow2Modulus N) :=
    fun _ hq => mem_sievingPrimes hq
  have hprod : sieveDensity (pow2Modulus N) ≤ ∏ q ∈ fullPrimes N, (1 - 1/((q:ℝ)-1)) := by
    unfold sieveDensity
    refine Finset.prod_le_prod_of_subset_of_le_one₀ hsub ?_ ?_
    · intro q hq
      exact factor_nonneg (mem_filter.mp hq).2.1.two_le
    · intro q hq _
      exact factor_le_one (mem_filter.mp hq).2.1.two_le
  have hlow := hden (pow2Modulus N) (modulus_ge_six hN) (modulus_even)
  have hMN : (pow2Modulus N : ℝ) ≤ (N : ℝ) := by exact_mod_cast modulus_le hN
  have hMpos : (0:ℝ) < (pow2Modulus N : ℝ) := by
    exact_mod_cast (by have := modulus_ge_six hN; omega : 0 < pow2Modulus N)
  have hlogM : Real.log (pow2Modulus N : ℝ) ≤ Real.log (N:ℝ) :=
    Real.log_le_log hMpos hMN
  have hlogMpos : 0 < Real.log (pow2Modulus N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := modulus_ge_six hN; omega : 1 < pow2Modulus N))
  have hdiv : c / Real.log (N:ℝ) ≤ c / Real.log (pow2Modulus N : ℝ) :=
    div_le_div_of_nonneg_left hc.le hlogMpos hlogM
  exact hdiv.trans (hlow.trans hprod)

lemma removedPrimes_subset {N : ℕ} (hN : 0 < N) :
    removedPrimes N ⊆ N.primeFactors.filter (fun q => 2 < q) := by
  intro q hq
  obtain ⟨hqA, hdvd⟩ := mem_filter.mp hq
  obtain ⟨_, hprime, h2q, _⟩ := mem_filter.mp hqA
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdvd, by omega⟩, h2q⟩

lemma card_rest_le {N : ℕ} (hN : 1 ≤ N) :
    ((N.primeFactors.filter (fun q => 2 < q)) \ removedPrimes N).card ≤ 9 := by
  set T := (N.primeFactors.filter (fun q => 2 < q)) \ removedPrimes N
  have hmem : ∀ q ∈ T, N < q^10 := by
    intro q hq
    obtain ⟨hqF, hqS⟩ := mem_sdiff.mp hq
    obtain ⟨hqp, h2q⟩ := mem_filter.mp hqF
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hqp
    by_contra hle
    have hle' : q^10 ≤ N := Nat.le_of_not_lt hle
    have hqA : q ∈ fullPrimes N := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hprime, h2q, hle'⟩
      have := Nat.le_of_dvd hN hdvd
      omega
    exact hqS (mem_filter.mpr ⟨hqA, hdvd⟩)
  have hP : (∏ q ∈ T, q) ∣ N := by
    refine (Finset.prod_dvd_prod_of_subset T N.primeFactors id ?_).trans
      (Nat.prod_primeFactors_dvd N)
    exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hPle : (∏ q ∈ T, q) ≤ N := Nat.le_of_dvd hN hP
  have hP10 : (∏ q ∈ T, q)^10 ≤ N^10 := Nat.pow_le_pow_left hPle 10
  have hprod : (∏ q ∈ T, q)^10 = ∏ q ∈ T, q^10 := (Finset.prod_pow T 10 id).symm
  have hlow : (N+1)^(T.card) ≤ ∏ q ∈ T, q^10 := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hmem q hq)
  by_contra hgt
  have hgt' : 10 ≤ T.card := by omega
  have h1 : (N+1)^10 ≤ (N+1)^(T.card) := Nat.pow_le_pow_right (by omega) hgt'
  have h2 : (N+1)^10 ≤ N^10 := h1.trans (hlow.trans (hprod ▸ hP10))
  have h3 : N^10 < (N+1)^10 := Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by norm_num)
  omega

lemma prod_removed_lower {N : ℕ} (hN : 1 ≤ N) :
    (1/512) * (∏ q ∈ N.primeFactors with 2 < q, ((q:ℝ)-1)/((q:ℝ)-2)) ≤
      ∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2) := by
  have hS : removedPrimes N ⊆ N.primeFactors.filter (fun q => 2 < q) :=
    removedPrimes_subset (by omega)
  have hsplit : (∏ q ∈ (N.primeFactors.filter (fun q => 2 < q)) \ removedPrimes N,
        ((q:ℝ)-1)/((q:ℝ)-2)) * (∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2)) =
      ∏ q ∈ N.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1)/((q:ℝ)-2) :=
    Finset.prod_sdiff hS
  have hTle : (∏ q ∈ (N.primeFactors.filter (fun q => 2 < q)) \ removedPrimes N,
      ((q:ℝ)-1)/((q:ℝ)-2)) ≤ 512 := by
    have h1 : (∏ q ∈ (N.primeFactors.filter (fun q => 2 < q)) \ removedPrimes N,
        ((q:ℝ)-1)/((q:ℝ)-2)) ≤ ∏ _q ∈ (N.primeFactors.filter (fun q => 2 < q)) \ removedPrimes N,
        (2:ℝ) := by
      refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q hq => ?_)
      · exact ratio_nonneg (mem_filter.mp (mem_sdiff.mp hq).1).2
      · exact ratio_le_two (mem_filter.mp (mem_sdiff.mp hq).1).2
    rw [Finset.prod_const] at h1
    have hcard : ((N.primeFactors.filter (fun q => 2 < q)) \ removedPrimes N).card ≤ 9 :=
      card_rest_le hN
    have h2 : (2:ℝ)^(((N.primeFactors.filter (fun q => 2 < q)) \ removedPrimes N).card) ≤
        (2:ℝ)^(9:ℕ) := pow_le_pow_right₀ (by norm_num) hcard
    linarith
  have hSnonneg : 0 ≤ ∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2) :=
    Finset.prod_nonneg (fun q hq => ratio_nonneg (mem_filter.mp (mem_filter.mp hq).1).2.2.1)
  have hD : (∏ q ∈ N.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1)/((q:ℝ)-2)) ≤
      512 * ∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_right hTle hSnonneg
  calc (1/512) * (∏ q ∈ N.primeFactors with 2 < q, ((q:ℝ)-1)/((q:ℝ)-2))
      ≤ (1/512) * (512 * ∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2)) :=
        mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = ∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2) := by ring

theorem density'_lower :
    ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, 100 ≤ N → Even N →
      b * (∏ q ∈ N.primeFactors with 2 < q, ((q:ℝ)-1)/((q:ℝ)-2)) / Real.log (N:ℝ) ≤ density' N := by
  obtain ⟨c, hc, hden⟩ := sieveDensity_invlog_lower
  refine ⟨c/512, by positivity, ?_⟩
  intro N hN hEven
  have hN1 : 1 ≤ N := by omega
  have hSP : sievingPrimes' N = fullPrimes N \ removedPrimes N := by
    ext q
    simp only [sievingPrimes', fullPrimes, removedPrimes, mem_filter, mem_sdiff, mem_range]
    constructor
    · rintro ⟨hqr, hprime, h10, hnd⟩
      have h2q : 2 < q := by
        have hq2 := hprime.two_le
        have hne : q ≠ 2 := fun e => hnd (e ▸ even_iff_two_dvd.mp hEven)
        omega
      refine ⟨⟨by omega, hprime, h2q, h10⟩, ?_⟩
      rintro ⟨_, hdvd⟩
      exact hnd hdvd
    · rintro ⟨⟨hqr, hprime, h2q, h10⟩, hnd⟩
      exact ⟨hqr, hprime, h10, fun hd => hnd ⟨⟨hqr, hprime, h2q, h10⟩, hd⟩⟩
  have hSA : removedPrimes N ⊆ fullPrimes N := Finset.filter_subset _ _
  have hdens : density' N = (∏ q ∈ fullPrimes N, (1 - 1/((q:ℝ)-1))) *
      ∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2) := by
    have h1 : (∏ q ∈ fullPrimes N \ removedPrimes N, (1 - 1/((q:ℝ)-1))) *
        (∏ q ∈ removedPrimes N, (1 - 1/((q:ℝ)-1))) =
        ∏ q ∈ fullPrimes N, (1 - 1/((q:ℝ)-1)) := Finset.prod_sdiff hSA
    have h2 : (∏ q ∈ removedPrimes N, (1 - 1/((q:ℝ)-1))) *
        (∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun q hq => ?_
      exact factor_mul_ratio (mem_filter.mp (mem_filter.mp hq).1).2.2.1
    have hd : density' N = ∏ q ∈ fullPrimes N \ removedPrimes N, (1 - 1/((q:ℝ)-1)) := by
      unfold density'
      rw [hSP]
    rw [hd, ← h1, mul_assoc, h2, mul_one]
  have hs1 := step1 hN hc hden
  have hs2 := prod_removed_lower hN1
  have hposA : 0 ≤ ∏ q ∈ fullPrimes N, (1 - 1/((q:ℝ)-1)) :=
    Finset.prod_nonneg (fun q hq => (factor_pos (mem_filter.mp hq).2.2.1).le)
  have hposD : 0 ≤ (1/512) * (∏ q ∈ N.primeFactors with 2 < q, ((q:ℝ)-1)/((q:ℝ)-2)) := by
    refine mul_nonneg (by norm_num) (Finset.prod_nonneg fun q hq => ?_)
    exact ratio_nonneg (mem_filter.mp hq).2
  calc (c/512) * (∏ q ∈ N.primeFactors with 2 < q, ((q:ℝ)-1)/((q:ℝ)-2)) / Real.log (N:ℝ)
      = (c / Real.log (N:ℝ)) *
          ((1/512) * (∏ q ∈ N.primeFactors with 2 < q, ((q:ℝ)-1)/((q:ℝ)-2))) := by ring
    _ ≤ (∏ q ∈ fullPrimes N, (1 - 1/((q:ℝ)-1))) *
          (∏ q ∈ removedPrimes N, ((q:ℝ)-1)/((q:ℝ)-2)) :=
        mul_le_mul hs1 hs2 hposD hposA
    _ = density' N := hdens.symm


theorem primorial'_squarefree (N : ℕ) : Squarefree (primorial' N) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hpq)
  · intro p hp
    exact (mem_filter.mp hp).2.1.squarefree

theorem primorial'_coprime (N : ℕ) : (primorial' N).Coprime N := by
  rw [primorial', Nat.coprime_prod_left_iff]
  intro q hq
  obtain ⟨_,hp,_,hnd⟩ := mem_filter.mp hq
  exact hp.coprime_iff_not_dvd.mpr hnd

theorem primorial'_factors (N : ℕ) : (primorial' N).primeFactors = sievingPrimes' N := by
  apply Finset.ext
  intro q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    obtain ⟨p, hmem, hdiv⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hmem).2.1).mp hdiv
    simpa [heq] using hmem
  · intro hq
    exact ⟨(mem_filter.mp hq).2.1, Finset.dvd_prod_of_mem _ hq,
      (primorial'_squarefree N).ne_zero⟩

noncomputable def prefixSieve (N H : ℕ) (he : Even N) : BoundingSieve where
  support := (prefixPrimes H).image (fun p => N-p)
  prodPrimes := primorial' N
  prodPrimes_squarefree := primorial'_squarefree N
  weights m := Real.log ((N-m : ℕ) : ℝ)
  weights_nonneg m := Real.log_natCast_nonneg _
  totalMass := (H : ℝ)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [progressionDensity_prime hp]
    have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have hm : p ∈ sievingPrimes' N := by
      rw [← primorial'_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,(primorial'_squarefree _).ne_zero⟩
    have hne : p ≠ 2 := fun e => (mem_filter.mp hm).2.2.2 (e ▸ even_iff_two_dvd.mp he)
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

private theorem mem_prefixPrimes_le {H p : ℕ} (hp : p ∈ prefixPrimes H) : p ≤ H :=
  Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)

private theorem mem_prefixPrimes_prime {H p : ℕ} (hp : p ∈ prefixPrimes H) : p.Prime :=
  (mem_filter.mp hp).2

private theorem reflect_injective {N H : ℕ} (hHN : H ≤ N) :
    Set.InjOn (fun p => N-p) (prefixPrimes H) := by
  intro p hp q hq heq
  have hp' := (mem_prefixPrimes_le hp).trans hHN
  have hq' := (mem_prefixPrimes_le hq).trans hHN
  change N-p = N-q at heq
  omega

theorem prefixPrimes_filter_eq (H d a : ℕ) :
    (prefixPrimes H).filter (fun p => p % d = a % d) =
      ((Ioc 0 H).filter (fun j => j % d = a % d)).filter Nat.Prime := by
  apply Finset.ext
  intro k
  simp only [prefixPrimes, mem_filter, mem_range, mem_Ioc]
  constructor
  · rintro ⟨⟨hk, hprime⟩, hmod⟩
    exact ⟨⟨⟨hprime.pos, by omega⟩, hmod⟩, hprime⟩
  · rintro ⟨⟨⟨hpos, hk⟩, hmod⟩, hprime⟩
    exact ⟨⟨by omega, hprime⟩, hmod⟩

theorem prefixSieve_multSum (N H : ℕ) (he : Even N) (hHN : H ≤ N) (d : ℕ) :
    (prefixSieve N H he).multSum d = bvAPMass bvPrimeWeight 0 H d N := by
  change (∑ m ∈ (prefixPrimes H).image (fun p => N-p),
    if d ∣ m then Real.log ((N-m : ℕ):ℝ) else 0) = _
  rw [Finset.sum_image (reflect_injective hHN)]
  have hsub : ∀ p ∈ prefixPrimes H, N - (N - p) = p := fun p hp =>
    Nat.sub_sub_self ((mem_prefixPrimes_le hp).trans hHN)
  have hmod : ∀ p ∈ prefixPrimes H, (p % d = N % d ↔ d ∣ N - p) := fun p hp =>
    Nat.modEq_iff_dvd' ((mem_prefixPrimes_le hp).trans hHN)
  calc
    (∑ p ∈ prefixPrimes H, if d ∣ N-p then Real.log ((N-(N-p) : ℕ):ℝ) else 0)
        = ∑ p ∈ prefixPrimes H, if p % d = N % d then Real.log (p:ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [hsub p hp]
          exact ite_congr (propext (hmod p hp).symm) (fun _ => rfl) (fun _ => rfl)
    _ = ∑ p ∈ (prefixPrimes H).filter (fun p => p % d = N % d), Real.log (p:ℝ) := by
          rw [Finset.sum_filter]
    _ = ∑ k ∈ ((Ioc 0 H).filter (fun j => j % d = N % d)).filter Nat.Prime,
          Real.log (k:ℝ) := by
          rw [prefixPrimes_filter_eq]
    _ = ∑ k ∈ (Ioc 0 H).filter (fun j => j % d = N % d), bvPrimeWeight k := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          simp [bvPrimeWeight]
    _ = bvAPMass bvPrimeWeight 0 H d N := rfl

theorem prefixSieve_rem (N H : ℕ) (he : Even N) (hHN : H ≤ N) (d : ℕ) :
    (prefixSieve N H he).rem d = bvAPMass bvPrimeWeight 0 H d N - (H:ℝ)/d.totient := by
  rw [BoundingSieve.rem, prefixSieve_multSum N H he hHN d]
  change _ - ((d.totient : ℝ))⁻¹ * (H : ℝ) = _
  rw [div_eq_mul_inv, mul_comm]

theorem prefixSieve_siftedSum (N H : ℕ) (he : Even N) (hHN : H ≤ N) :
    (prefixSieve N H he).siftedSum = ∑ p ∈ roughHits N H, Real.log (p:ℝ) := by
  change (∑ m ∈ (prefixPrimes H).image (fun p => N-p),
    if (primorial' N).Coprime m then Real.log ((N-m : ℕ):ℝ) else 0) = _
  rw [Finset.sum_image (reflect_injective hHN)]
  unfold roughHits
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hsub : N - (N - p) = p :=
    Nat.sub_sub_self ((mem_prefixPrimes_le hp).trans hHN)
  rw [hsub]
  exact ite_congr (propext Nat.coprime_comm) (fun _ => rfl) (fun _ => rfl)

theorem prefixSieve_siftedSum_le_count (N H : ℕ) (he : Even N) (hHN : H ≤ N) :
    (prefixSieve N H he).siftedSum ≤ ((roughHits N H).card : ℝ) * Real.log (H:ℝ) := by
  rw [prefixSieve_siftedSum N H he hHN]
  calc
    _ ≤ ∑ _p ∈ roughHits N H, Real.log (H:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hr, _⟩ := mem_filter.mp hp
      have hprime := mem_prefixPrimes_prime hr
      exact Real.log_le_log (by exact_mod_cast hprime.pos)
        (by exact_mod_cast mem_prefixPrimes_le hr)
    _ = _ := by simp

theorem roughHits_subset_target_union (N H : ℕ) (hN : 4 ≤ N) (he : Even N) (hHN : H ≤ N) :
    roughHits N H ⊆ targetSet N H ∪ insert (N-1) N.primeFactors := by
  intro p hp
  obtain ⟨hpre, hcop⟩ := mem_filter.mp hp
  have hpprime := mem_prefixPrimes_prime hpre
  have hpN : p ≤ N := (mem_prefixPrimes_le hpre).trans hHN
  by_cases hT : p ∈ targetSet N H
  · exact mem_union_left _ hT
  · refine mem_union_right _ (mem_insert.mpr ?_)
    by_cases hge : 2 ≤ N - p
    · right
      have hex : ∃ q ∈ (N-p).primeFactors, q^10 ≤ N := by
        by_contra hno
        push_neg at hno
        apply hT
        unfold targetSet
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, mem_prefixPrimes_le hpre⟩,
          hpprime, hge, ?_⟩
        intro q hq
        exact hno q hq
      obtain ⟨q, hqfac, hq10⟩ := hex
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqfac
      have hdvd : q ∣ N - p := Nat.dvd_of_mem_primeFactors hqfac
      have hqle : q ≤ N := by
        calc q ≤ q^10 := Nat.le_self_pow (by norm_num : (10:ℕ) ≠ 0) q
          _ ≤ N := hq10
      have hqN : q ∣ N := by
        by_contra hqdiv
        have hmem : q ∈ sievingPrimes' N :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), hqprime, hq10, hqdiv⟩
        have hdvdP : q ∣ primorial' N := Finset.dvd_prod_of_mem _ hmem
        have hcopq : (N-p).Coprime q := hcop.coprime_dvd_right hdvdP
        exact (hqprime.coprime_iff_not_dvd.mp hcopq.symm) hdvd
      have hqp : q ∣ p := by
        have hsd := Nat.dvd_sub hqN hdvd
        rwa [Nat.sub_sub_self hpN] at hsd
      have hpeq : p = q := ((Nat.prime_dvd_prime_iff_eq hqprime hpprime).mp hqp).symm
      rw [Nat.mem_primeFactors]
      exact ⟨hpprime, hpeq ▸ hqN, by omega⟩
    · left
      have hpeq : p = N - 1 ∨ p = N := by omega
      rcases hpeq with h1 | h2
      · exact h1
      · exfalso
        have hEvenP : Even p := h2 ▸ he
        have h2' : p = 2 := hpprime.even_iff.mp hEvenP
        omega

theorem card_target_ge (N H : ℕ) (hN : 4 ≤ N) (he : Even N) (hHN : H ≤ N) :
    (roughHits N H).card ≤ (targetSet N H).card + 1 + N.primeFactors.card := by
  have hsub := roughHits_subset_target_union N H hN he hHN
  calc (roughHits N H).card ≤ (targetSet N H ∪ insert (N-1) N.primeFactors).card :=
        card_le_card hsub
    _ ≤ (targetSet N H).card + (insert (N-1) N.primeFactors).card := card_union_le _ _
    _ ≤ (targetSet N H).card + (N.primeFactors.card + 1) := by
        have h := card_insert_le (s := N.primeFactors) (a := N-1)
        omega
    _ = (targetSet N H).card + 1 + N.primeFactors.card := by omega

open Filter OAI.LargePrimeGaps MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple

theorem prefix_prime_distribution (A : ℝ) (hA : 0 < A) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ H : ℕ in atTop, ∀ (N D P : ℕ), N.Coprime P →
      (D : ℝ) ≤ (H : ℝ)^(9/20 : ℝ) →
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
        |bvAPMass bvPrimeWeight 0 H d N - (H:ℝ)/d.totient|) ≤ E*(H:ℝ)/(Real.log (H:ℝ))^A := by
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (9/20) A (by norm_num) hA
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨M + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (max T 3), eventually_bvPrimePower_cost A 1 zero_lt_one]
    with H hH hcost
  intro N D P hcop hD
  have hHT : T ≤ H := (le_max_left _ _).trans hH
  have hH3 : 3 ≤ H := (le_max_right _ _).trans hH
  have hlog : 0 < Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  have hvon (d : ℕ) (hd : d ∈ G) :
      |bvAPMass ArithmeticFunction.vonMangoldt 0 H d N - (H:ℝ)/d.totient| ≤
        (endpointError H d : ℝ) := by
    have hdpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdP : d ∣ P := (mem_filter.mp hd).2
    have hmod : (N % d).Coprime d := by
      have hc := hcop.coprime_dvd_right hdP
      unfold Nat.Coprime at *
      rwa [← Nat.gcd_rec, Nat.gcd_comm]
    exact endpointClassError_le H (Nat.mod_lt N hdpos) hmod
  have hsum1 : (∑ d ∈ G, |bvAPMass ArithmeticFunction.vonMangoldt 0 H d N - (H:ℝ)/d.totient|) ≤
      ∑ d ∈ Icc 1 ⌊(H:ℝ)^(9/20 : ℝ)⌋₊, (endpointError H d : ℝ) := by
    calc
      _ ≤ ∑ d ∈ G, (endpointError H d : ℝ) := sum_le_sum (fun d hd => hvon d hd)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact (filter_subset _ _).trans
            (Icc_subset_Icc_right ((Nat.le_floor_iff (by positivity)).mpr hD))
        · exact fun d _ _ => (endpointError H d).coe_nonneg
  have hBVH := hT H hHT
  have hgap (d : ℕ) :
      |bvAPMass bvPrimeWeight 0 H d N - (H:ℝ)/d.totient| ≤
        |bvAPMass ArithmeticFunction.vonMangoldt 0 H d N - (H:ℝ)/d.totient| +
          (Chebyshev.psi H - Chebyshev.theta H) := by
    obtain ⟨hpos, hle⟩ := bvAPMass_primePower_gap (x := 0) (y := H) (N := H) (le_refl H) d N
    calc
      |bvAPMass bvPrimeWeight 0 H d N - (H:ℝ)/d.totient|
          = |(bvAPMass ArithmeticFunction.vonMangoldt 0 H d N - (H:ℝ)/d.totient) -
              (bvAPMass ArithmeticFunction.vonMangoldt 0 H d N -
                bvAPMass bvPrimeWeight 0 H d N)| := by
            congr 1
            ring
      _ ≤ _ := (abs_sub _ _).trans
          (add_le_add le_rfl ((abs_of_nonneg hpos).le.trans hle))
  have hsum2 : (∑ d ∈ G, |bvAPMass bvPrimeWeight 0 H d N - (H:ℝ)/d.totient|) ≤
      (∑ d ∈ G, |bvAPMass ArithmeticFunction.vonMangoldt 0 H d N - (H:ℝ)/d.totient|) +
        (G.card : ℝ) * (Chebyshev.psi H - Chebyshev.theta H) := by
    calc
      _ ≤ ∑ d ∈ G, (|bvAPMass ArithmeticFunction.vonMangoldt 0 H d N - (H:ℝ)/d.totient| +
            (Chebyshev.psi H - Chebyshev.theta H)) := sum_le_sum (fun d hd => hgap d)
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hcard : (G.card : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq
      (by simp [Nat.card_Icc] : (Icc 1 D).card = D) : G.card ≤ D)
  have hcost' : (D : ℝ) * (Chebyshev.psi H - Chebyshev.theta H) ≤ 1 * (H:ℝ)/(Real.log (H:ℝ))^A :=
    hcost D hD
  calc
    (∑ d ∈ G, |bvAPMass bvPrimeWeight 0 H d N - (H:ℝ)/d.totient|)
      ≤ (∑ d ∈ G, |bvAPMass ArithmeticFunction.vonMangoldt 0 H d N - (H:ℝ)/d.totient|) +
          (G.card : ℝ) * (Chebyshev.psi H - Chebyshev.theta H) := hsum2
    _ ≤ M*(H:ℝ)*(Real.log (H:ℝ))^(-A) + (D:ℝ)*(Chebyshev.psi H - Chebyshev.theta H) :=
        (add_le_add (hsum1.trans hBVH)
          (mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr (Chebyshev.theta_le_psi _))))
    _ ≤ M*(H:ℝ)*(Real.log (H:ℝ))^(-A) + 1*(H:ℝ)/(Real.log (H:ℝ))^A := by
        linarith [hcost']
    _ = (M+1)*(H:ℝ)/(Real.log (H:ℝ))^A := by
        rw [Real.rpow_neg hlog.le]
        ring

theorem prefix_product_input :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ N H : ℕ, ∀ he : Even N,
      HasDimensionOneLocalProductBound (prefixSieve N H he) K := by
  obtain ⟨J,hJ,hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J,le_max_left ..,?_⟩
  intro N H he a b ha hab
  let B := (primorial' N).primeFactors.filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b)
  have hprime (q) (hq : q ∈ B) : q.Prime ∧ 2 < q := by
    have hm := (mem_filter.mp hq).1
    rw [primorial'_factors] at hm
    obtain ⟨_, hp, _, hnd⟩ := mem_filter.mp hm
    have hne : q ≠ 2 := fun e => hnd (e ▸ even_iff_two_dvd.mp he)
    exact ⟨hp,by have := hp.two_le; omega⟩
  change (∏ p ∈ B, (1 - progressionDensity p)⁻¹) ≤ _
  calc
    _ = ∏ p ∈ B, (1-1/((p:ℝ)-1))⁻¹ := by
      apply prod_congr rfl
      intro p hp
      rw [progressionDensity_prime (hprime p hp).1]
    _ ≤ Real.log b / Real.log a * (1 + J / Real.log a) :=
      hbound B hprime a b ha hab (fun _ hq => (mem_filter.mp hq).2)
    _ ≤ _ := by
      have hla : 0 < Real.log a := Real.log_pos (by linarith)
      have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
      gcongr
      exact le_max_right _ _

theorem local_sieve_table' (N H : ℕ) (he : Even N) (D z : ℕ)
    (hcut : ∀ p ∈ (primorial' N).primeFactors, p < z) :
    suzukiVProduct (prefixSieve N H he) (z:ℝ) = density' N ∧
    (prefixSieve N H he).mainSum (lowerRosserWeight (primorial' N) D) =
      lowerRosserSetDensitySum (prefixSieve N H he).nu D
        (suzukiSupportedBelow (prefixSieve N H he) z) := by
  constructor
  · change (∏ p ∈ (primorial' N).primeFactors.filter (fun p : ℕ => (p:ℝ) < z),
        (1-progressionDensity p)) = _
    rw [Finset.filter_eq_self.mpr (fun p hp => by exact_mod_cast hcut p hp), primorial'_factors]
    exact prod_congr rfl (fun p hp => by rw [progressionDensity_prime (mem_filter.mp hp).2.1])
  · have hcar : suzukiSupportedBelow (prefixSieve N H he) z = (primorial' N).primeFactors :=
      Finset.filter_eq_self.mpr hcut
    rw [hcar]
    exact mainSum_lowerRosserWeight_eq_setDensitySum (prefixSieve N H he) D

theorem finite_lower (N H : ℕ) (he : Even N) (D : ℕ)
    (hD : ∀ p ∈ (primorial' N).primeFactors, p < D)
    {k : ℝ} (hmain : k * density' N ≤
        (prefixSieve N H he).mainSum (lowerRosserWeight (primorial' N) D)) :
    k * (prefixSieve N H he).totalMass * density' N -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ primorial' N), |(prefixSieve N H he).rem d|) ≤
      (prefixSieve N H he).siftedSum := by
  let S := prefixSieve N H he
  let P := primorial' N
  let w := lowerRosserWeight P D
  have hcert := lowerRosserWeight_certificate (primorial'_squarefree N)
    (primorial'_squarefree N).ne_zero hD
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D w hcert
    (lowerRosserWeight_hasLowerLevelSupport P D)
  have hsub : P.divisors.filter (fun d => d < D) ⊆ (Icc 1 D).filter (fun d => d ∣ P) := by
    intro d hd
    obtain ⟨hdv,hlt⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv,hlt.le⟩,
      Nat.dvd_of_mem_divisors hdv⟩
  have herr : lowerErrSum S D w ≤
      ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P), |S.rem d| := by
    calc
      _ ≤ ∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d| :=
        sum_le_sum fun d _ => mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one P D d)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  have hmass : 0 ≤ S.totalMass := Nat.cast_nonneg H
  have hlow := mul_le_mul_of_nonneg_left hmain hmass
  exact (sub_le_sub (by simpa only [mul_left_comm k, mul_assoc] using hlow) herr).trans hfinite

theorem tendsto_level' : Tendsto level' atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/20)).comp tendsto_natCast_atTop_atTop)

theorem eventually_power_lt_level' :
    ∀ᶠ H : ℕ in atTop, (H : ℝ) ^ (220/817 : ℝ) < (level' H : ℝ) := by
  have hgap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/20 - 220/817)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hgap.eventually_ge_atTop (3:ℝ), eventually_ge_atTop (1:ℕ)] with H h hn
  change 3 ≤ (H : ℝ)^(9/20 - 220/817) at h
  have hH : (1:ℝ) ≤ H := by exact_mod_cast hn
  have hHpos : (0:ℝ) < H := by linarith
  have hbig := Real.one_le_rpow hH (by norm_num : (0:ℝ) ≤ 220/817)
  have hAB : 3*(H:ℝ)^(220/817:ℝ) ≤ (H:ℝ)^(220/817:ℝ)*(H:ℝ)^((9/20 - 220/817 : ℝ)) := by
    have hstep : (H:ℝ)^(220/817:ℝ) * (3:ℝ) ≤ (H:ℝ)^(220/817:ℝ)*(H:ℝ)^((9/20 - 220/817 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    linarith
  have hf := Nat.lt_floor_add_one ((H:ℝ)^(9/20:ℝ))
  change (H:ℝ)^(9/20:ℝ) < (level' H:ℝ)+1 at hf
  rw [show (9/20:ℝ) = 220/817 + (9/20 - 220/817) by norm_num, Real.rpow_add hHpos] at hf
  linarith

theorem eventually_tenth_factor_cutoffs :
    ∀ᶠ H : ℕ in atTop, ∀ N q : ℕ, (N:ℝ)^(817/1000:ℝ) ≤ (H:ℝ) → 1 ≤ q → q^10 ≤ N →
      q < ⌈((level' H : ℕ):ℝ) ^ (1/(11/5:ℝ))⌉₊ ∧ q < level' H := by
  filter_upwards [eventually_power_lt_level', eventually_ge_atTop (1:ℕ)] with H hlevel hn
  intro N q hNH hq1 hq
  have hH : (1:ℝ) ≤ H := by exact_mod_cast hn
  have hHpos : (0:ℝ) < H := by linarith
  have hN1 : (1:ℝ) ≤ N := by
    have h1 : 1 ≤ q^10 := Nat.pow_le_pow_left hq1 10
    exact_mod_cast h1.trans hq
  have hNpos : (0:ℝ) < N := by linarith
  have hNH2 : (N:ℝ) ≤ (H:ℝ)^(1000/817:ℝ) := by
    have hstep := Real.rpow_le_rpow (by positivity) hNH (by norm_num : (0:ℝ) ≤ 1000/817)
    rw [← Real.rpow_mul hNpos.le] at hstep
    have hexp : (817/1000:ℝ) * (1000/817:ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hstep
    exact hstep
  have hqR : (q:ℝ)^(10:ℝ) ≤ (N:ℝ) := by norm_cast
  have hqH : (q:ℝ) ≤ (H:ℝ)^(100/817:ℝ) := by
    have h1 : (q:ℝ) ≤ (N:ℝ)^(1/10:ℝ) := by
      calc (q:ℝ) = ((q:ℝ)^(10:ℝ))^(1/10:ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg q)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hqR (by norm_num : (0:ℝ) ≤ 1/10)
    have h2 : (N:ℝ)^(1/10:ℝ) ≤ (H:ℝ)^(100/817:ℝ) := by
      calc (N:ℝ)^(1/10:ℝ) ≤ ((H:ℝ)^(1000/817:ℝ))^(1/10:ℝ) :=
            Real.rpow_le_rpow (by positivity) hNH2 (by norm_num : (0:ℝ) ≤ 1/10)
        _ = (H:ℝ)^(100/817:ℝ) := by
            rw [← Real.rpow_mul hHpos.le]
            norm_num
    exact h1.trans h2
  have hq11 : (q:ℝ)^(11/5:ℝ) ≤ (H:ℝ)^(220/817:ℝ) := by
    have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
    calc (q:ℝ)^(11/5:ℝ) ≤ ((H:ℝ)^(100/817:ℝ))^(11/5:ℝ) :=
          Real.rpow_le_rpow hq0 hqH (by norm_num : (0:ℝ) ≤ 11/5)
      _ = (H:ℝ)^(220/817:ℝ) := by
          rw [← Real.rpow_mul hHpos.le]
          norm_num
  have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlt : (q:ℝ) < ((level' H : ℕ):ℝ)^(1/(11/5:ℝ)) := by
    calc (q:ℝ) = ((q:ℝ)^(11/5:ℝ))^(1/(11/5:ℝ)) := by
          rw [← Real.rpow_mul hqpos.le]
          norm_num
      _ < _ := Real.rpow_lt_rpow (by positivity) (hq11.trans_lt hlevel)
          (by norm_num : (0:ℝ) < 1/(11/5))
  have hD1 : (1:ℝ) ≤ (level' H : ℕ) := by
    have hstep : (1:ℝ) ≤ (H:ℝ)^(220/817:ℝ) := Real.one_le_rpow hH (by norm_num)
    linarith
  constructor
  · exact Nat.lt_ceil.mpr hlt
  · have hle : ((level' H : ℕ):ℝ)^(1/(11/5:ℝ)) ≤ (level' H : ℕ) := by
      calc _ ≤ ((level' H : ℕ):ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (1/(11/5):ℝ) ≤ 1)
        _ = _ := Real.rpow_one _
    exact_mod_cast hlt.trans_le hle

theorem prefix_rosser_main :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ H : ℕ in atTop, ∀ (N : ℕ) (he : Even N),
      (N:ℝ)^(817/1000:ℝ) ≤ (H:ℝ) → H ≤ N →
      k * (prefixSieve N H he).totalMass * density' N -
        (∑ d ∈ (Icc 1 (level' H)).filter (fun d => d ∣ primorial' N),
          |(prefixSieve N H he).rem d|) ≤ (prefixSieve N H he).siftedSum := by
  obtain ⟨K, hK, hlocal⟩ := prefix_product_input
  obtain ⟨k, hk, D₀, hmain⟩ := RoughFifthSieve.fixedLowerDensity hK
  refine ⟨k, hk, ?_⟩
  filter_upwards [eventually_ge_atTop (1024:ℕ),
    tendsto_level'.eventually (eventually_ge_atTop D₀),
    eventually_tenth_factor_cutoffs] with H hH hD hcuts
  intro N he hNH hHN
  let D := level' H
  let z := ⌈(D:ℝ)^(1/(11/5:ℝ))⌉₊
  have hcut (p) (hp : p ∈ (primorial' N).primeFactors) : p < z ∧ p < D := by
    rw [primorial'_factors] at hp
    have hpp := (mem_filter.mp hp).2.1
    have hp1 : 1 ≤ p := by have := hpp.two_le; omega
    exact hcuts N p hNH hp1 (mem_filter.mp hp).2.2.1
  have hz : 2 ≤ z := by
    have hH1 : (H:ℝ)^(817/1000:ℝ) ≤ (H:ℝ) := by
      calc (H:ℝ)^(817/1000:ℝ) ≤ (H:ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H))
              (by norm_num : (817/1000:ℝ) ≤ 1)
        _ = (H:ℝ) := Real.rpow_one _
    have hH2 : (2:ℕ)^10 ≤ H := by
      have h1024 : (2:ℕ)^10 = 1024 := by norm_num
      omega
    have hz2 := hcuts H 2 hH1 (by norm_num) hH2
    exact hz2.1.le
  obtain ⟨hprod, htab⟩ := local_sieve_table' N H he D z (fun p hp => (hcut p hp).1)
  apply finite_lower N H he D (fun p hp => (hcut p hp).2)
  rw [htab, ← hprod]
  exact hmain D hD (prefixSieve N H he) (hlocal N H he) hz

private theorem eventually_of_h {P : ℕ → Prop} (h : ∀ᶠ H : ℕ in atTop, P H) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, (N:ℝ)^(817/1000:ℝ) ≤ (H:ℝ) → P H := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  have hpow : ∀ᶠ N : ℕ in atTop, (T:ℝ) ≤ (N:ℝ)^(817/1000:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 817/1000)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (T:ℝ)
  filter_upwards [hpow] with N hN H hNH
  exact hT H (by exact_mod_cast hN.trans hNH)

private theorem eventually_error (k b E : ℝ) (hk : 0 < k) (hb : 0 < b) (hE : 0 < E) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, (N:ℝ)^(817/1000:ℝ) ≤ (H:ℝ) →
      E*(H:ℝ)/(Real.log (H:ℝ))^3 + 1 + 2*Real.log (N:ℝ) ≤
        (3/4)*(k*b*singFactor N*(H:ℝ))/(Real.log (N:ℝ))^2 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ N : ℕ in atTop, E*(1000/817:ℝ)^3 ≤ (k*b/4)*Real.log (N:ℝ) := by
    have hpos : (0:ℝ) < k*b/4 := by positivity
    filter_upwards [hlog.eventually_ge_atTop (E*(1000/817:ℝ)^3/(k*b/4))] with N hN
    have hmul := mul_le_mul_of_nonneg_right hN hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    calc E*(1000/817:ℝ)^3 ≤ Real.log (N:ℝ)*(k*b/4) := hmul
      _ = (k*b/4)*Real.log (N:ℝ) := by ring
  have h2 : ∀ᶠ N : ℕ in atTop,
      1 + 2*Real.log (N:ℝ) ≤ (k*b/4)*(N:ℝ)^(817/1000:ℝ)/(Real.log (N:ℝ))^2 := by
    have hlo : ∀ᶠ x : ℝ in atTop,
        ‖Real.log x ^ (3:ℝ)‖ ≤ (k*b/12) * ‖x ^ (1/20:ℝ)‖ :=
      (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1/20)).bound (by positivity)
    have hlo' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlo
    filter_upwards [hlo', hlog.eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ)] with N hN hlogN hN1
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hL : 0 < Real.log (N:ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL 3),
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hNpos (1/20))] at hN
    have hpow : (N:ℝ)^(1/20:ℝ) ≤ (N:ℝ)^(817/1000:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
        (by norm_num : (1/20:ℝ) ≤ 817/1000)
    have hfirst : 1 + 2*Real.log (N:ℝ) ≤ 3*Real.log (N:ℝ) := by linarith
    have hN' : (Real.log (N:ℝ))^3 ≤ (k*b/12)*(N:ℝ)^(1/20:ℝ) := by
      rw [← Real.rpow_natCast]
      exact hN
    have h3 : (3:ℝ)*(Real.log (N:ℝ))^3 ≤ (k*b/4)*(N:ℝ)^(817/1000:ℝ) := by
      calc (3:ℝ)*(Real.log (N:ℝ))^3 ≤ 3*((k*b/12)*(N:ℝ)^(1/20:ℝ)) :=
            mul_le_mul_of_nonneg_left hN' (by norm_num)
        _ = (k*b/4)*(N:ℝ)^(1/20:ℝ) := by ring
        _ ≤ (k*b/4)*(N:ℝ)^(817/1000:ℝ) := by gcongr
    have h4 : (1 + 2*Real.log (N:ℝ))*(Real.log (N:ℝ))^2 ≤ 3*(Real.log (N:ℝ))^3 := by
      calc (1 + 2*Real.log (N:ℝ))*(Real.log (N:ℝ))^2
          ≤ (3*Real.log (N:ℝ))*(Real.log (N:ℝ))^2 :=
            mul_le_mul_of_nonneg_right hfirst (by positivity)
        _ = 3*(Real.log (N:ℝ))^3 := by ring
    exact (le_div_iff₀ (by positivity)).mpr (h4.trans h3)
  filter_upwards [h1, h2, eventually_ge_atTop (2:ℕ)] with N h1N h2N hN1 H hNH
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1R : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hHpos : (0:ℝ) < H := (Real.rpow_pos_of_pos hNpos _).trans_le hNH
  have hH1 : (1:ℝ) < H :=
    (Real.one_lt_rpow hN1R (by norm_num : (0:ℝ) < 817/1000)).trans_le hNH
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos hN1R
  have hM : 0 < Real.log (H:ℝ) := Real.log_pos hH1
  have hML : (817/1000:ℝ)*Real.log (N:ℝ) ≤ Real.log (H:ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hNH
    rwa [Real.log_rpow hNpos] at h
  have hM3 : ((817/1000:ℝ)*Real.log (N:ℝ))^3 ≤ (Real.log (H:ℝ))^3 := by gcongr
  have hE1 : E*(H:ℝ)/(Real.log (H:ℝ))^3 ≤ E*(H:ℝ)/((817/1000:ℝ)*Real.log (N:ℝ))^3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hM3
  have hE2 : E*(H:ℝ)/((817/1000:ℝ)*Real.log (N:ℝ))^3 =
      (E*(1000/817:ℝ)^3)*(H:ℝ)/(Real.log (N:ℝ))^3 := by
    field_simp
  have hE3 : (E*(1000/817:ℝ)^3)*(H:ℝ)/(Real.log (N:ℝ))^3 ≤
      ((k*b/4)*Real.log (N:ℝ))*(H:ℝ)/(Real.log (N:ℝ))^3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1N (by positivity)) (by positivity)
  have hE4 : ((k*b/4)*Real.log (N:ℝ))*(H:ℝ)/(Real.log (N:ℝ))^3 =
      (k*b/4)*(H:ℝ)/(Real.log (N:ℝ))^2 := by
    field_simp
  have hsing : 1 ≤ singFactor N := singFactor_one_le N
  have hE5 : (k*b/4)*(H:ℝ)/(Real.log (N:ℝ))^2 ≤
      (k*b/4)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 := by
    calc (k*b/4)*(H:ℝ)/(Real.log (N:ℝ))^2 = ((k*b/4)*(H:ℝ)/(Real.log (N:ℝ))^2)*1 := by ring
      _ ≤ ((k*b/4)*(H:ℝ)/(Real.log (N:ℝ))^2)*singFactor N :=
          mul_le_mul_of_nonneg_left hsing (by positivity)
      _ = _ := by ring
  have hF1 : E*(H:ℝ)/(Real.log (H:ℝ))^3 ≤
      (k*b/4)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 := by
    calc E*(H:ℝ)/(Real.log (H:ℝ))^3 ≤ E*(H:ℝ)/((817/1000:ℝ)*Real.log (N:ℝ))^3 := hE1
      _ = (E*(1000/817:ℝ)^3)*(H:ℝ)/(Real.log (N:ℝ))^3 := hE2
      _ ≤ ((k*b/4)*Real.log (N:ℝ))*(H:ℝ)/(Real.log (N:ℝ))^3 := hE3
      _ = (k*b/4)*(H:ℝ)/(Real.log (N:ℝ))^2 := hE4
      _ ≤ _ := hE5
  have hF2 : 1 + 2*Real.log (N:ℝ) ≤ (k*b/2)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 := by
    calc 1 + 2*Real.log (N:ℝ) ≤ (k*b/4)*(N:ℝ)^(817/1000:ℝ)/(Real.log (N:ℝ))^2 := h2N
      _ ≤ (k*b/4)*(H:ℝ)/(Real.log (N:ℝ))^2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hNH (by positivity)
      _ ≤ (k*b/4)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 := hE5
      _ ≤ (k*b/2)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 := by
          have hA : (0:ℝ) ≤ (k*b/4)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 := by
            have hs0 : (0:ℝ) ≤ singFactor N := by linarith
            positivity
          have hring' : (k*b/2)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 =
              2*((k*b/4)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2) := by ring
          linarith
  have hring : (k*b/4)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 +
      (k*b/2)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 =
      (3/4)*(k*b*singFactor N*(H:ℝ))/(Real.log (N:ℝ))^2 := by ring
  linarith [hF1, hF2, hring]

theorem main_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ H : ℕ,
      (N:ℝ)^(817/1000:ℝ) ≤ (H:ℝ) → H ≤ N →
      c * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2 ≤ ((targetSet N H).card : ℝ) := by
  obtain ⟨k, hk, hRosser⟩ := prefix_rosser_main
  obtain ⟨b, hb, hdens⟩ := density'_lower
  obtain ⟨E, hE, hdist⟩ := prefix_prime_distribution 2 (by norm_num)
  have hRosser' := eventually_of_h hRosser
  have hdist' := eventually_of_h hdist
  have hev := eventually_error k b E hk hb hE
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hRosser'.and (hdist'.and hev))
  refine ⟨k*b/4, by positivity, max N₀ 100, ?_⟩
  intro N hN hEven H hNH hHN
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN100 : 100 ≤ N := (le_max_right _ _).trans hN
  have hlevel : ((level' H : ℕ) : ℝ) ≤ (H:ℝ)^(9/20:ℝ) := by
    unfold level'
    exact Nat.floor_le (by positivity)
  have hR := (hN₀ N hN0).1 H hNH N hEven hNH hHN
  have hD := ((hN₀ N hN0).2).1 H hNH N (level' H) (primorial' N) (primorial'_coprime N).symm
    hlevel
  have hEv := ((hN₀ N hN0).2).2 H hNH
  have herr : (∑ d ∈ (Icc 1 (level' H)).filter (fun d => d ∣ primorial' N),
      |(prefixSieve N H hEven).rem d|) ≤ E*(H:ℝ)/(Real.log (H:ℝ))^2 := by
    have hcongr : (∑ d ∈ (Icc 1 (level' H)).filter (fun d => d ∣ primorial' N),
        |(prefixSieve N H hEven).rem d|) =
        ∑ d ∈ (Icc 1 (level' H)).filter (fun d => d ∣ primorial' N),
          |bvAPMass bvPrimeWeight 0 H d N - (H:ℝ)/d.totient| := by
      apply Finset.sum_congr rfl
      intro d _
      rw [prefixSieve_rem N H hEven hHN d]
    rw [hcongr, ← Real.rpow_natCast]
    exact hD
  have hmass : (prefixSieve N H hEven).totalMass = (H:ℝ) := rfl
  have hdensN : b * singFactor N / Real.log (N:ℝ) ≤ density' N := hdens N hN100 hEven
  have hkey : k*b*singFactor N*(H:ℝ)/Real.log (N:ℝ) =
      k*(H:ℝ)*(b*singFactor N/Real.log (N:ℝ)) := by ring
  have hstep := mul_le_mul_of_nonneg_left hdensN (by positivity : (0:ℝ) ≤ k*(H:ℝ))
  have hA1 : k*b*singFactor N*(H:ℝ)/Real.log (N:ℝ) - E*(H:ℝ)/(Real.log (H:ℝ))^2 ≤
      ((roughHits N H).card : ℝ) * Real.log (H:ℝ) := by
    calc k*b*singFactor N*(H:ℝ)/Real.log (N:ℝ) - E*(H:ℝ)/(Real.log (H:ℝ))^2
        ≤ k*(H:ℝ)*density' N - (∑ d ∈ (Icc 1 (level' H)).filter (fun d => d ∣ primorial' N),
            |(prefixSieve N H hEven).rem d|) := by
          linarith [hkey, hstep, herr]
      _ ≤ (prefixSieve N H hEven).siftedSum := by
          rw [← hmass]; exact hR
      _ ≤ ((roughHits N H).card : ℝ) * Real.log (H:ℝ) :=
          prefixSieve_siftedSum_le_count N H hEven hHN
  have hN1 : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hH1 : (1:ℝ) < H := by
    have h : (1:ℝ) < (N:ℝ)^(817/1000:ℝ) := Real.one_lt_rpow hN1 (by norm_num : (0:ℝ) < 817/1000)
    linarith
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos hN1
  have hM : 0 < Real.log (H:ℝ) := Real.log_pos hH1
  have hML : Real.log (H:ℝ) ≤ Real.log (N:ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hHN)
  have hdiv : (k*b*singFactor N*(H:ℝ)/Real.log (N:ℝ) - E*(H:ℝ)/(Real.log (H:ℝ))^2) /
      Real.log (H:ℝ) = k*b*singFactor N*(H:ℝ)/(Real.log (N:ℝ)*Real.log (H:ℝ)) -
        E*(H:ℝ)/(Real.log (H:ℝ))^3 := by
    field_simp
  have hA2 : k*b*singFactor N*(H:ℝ)/(Real.log (N:ℝ)*Real.log (H:ℝ)) -
      E*(H:ℝ)/(Real.log (H:ℝ))^3 ≤ ((roughHits N H).card : ℝ) := by
    rw [← hdiv]
    exact (div_le_iff₀ hM).mpr hA1
  have hcard := card_target_ge N H (by omega) hEven hHN
  have hcardR : ((roughHits N H).card : ℝ) ≤
      ((targetSet N H).card : ℝ) + 1 + (N.primeFactors.card : ℝ) := by exact_mod_cast hcard
  have hpf : (N.primeFactors.card : ℝ) ≤ 2*Real.log (N:ℝ) := card_primeFactors_le N (by omega)
  have hQa : (0:ℝ) ≤ k*b*singFactor N*(H:ℝ) := by
    have hs : (0:ℝ) ≤ singFactor N := by linarith [singFactor_one_le N]
    exact mul_nonneg (mul_nonneg (mul_nonneg hk.le hb.le) hs) (Nat.cast_nonneg H)
  have hQ : k*b*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 ≤
      k*b*singFactor N*(H:ℝ)/(Real.log (N:ℝ)*Real.log (H:ℝ)) :=
    div_le_div_of_nonneg_left hQa (mul_pos hL hM) (by
      calc Real.log (N:ℝ)*Real.log (H:ℝ) ≤ Real.log (N:ℝ)*Real.log (N:ℝ) :=
            mul_le_mul_of_nonneg_left hML hL.le
        _ = (Real.log (N:ℝ))^2 := by ring)
  have hring1 : (3/4)*(k*b*singFactor N*(H:ℝ))/(Real.log (N:ℝ))^2 =
      (3/4)*(k*b*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2) := by ring
  have hring2 : (k*b/4)*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2 =
      (1/4)*(k*b*singFactor N*(H:ℝ)/(Real.log (N:ℝ))^2) := by ring
  linarith [hA2, hcardR, hpf, hQ, hEv, hring1, hring2]

end Conjectures.Cuts.Task79bc3e403f3927a1eb59a9e1_aux

open Conjectures.Cuts.Task79bc3e403f3927a1eb59a9e1_aux

theorem Conjectures.Cuts.Task79bc3e403f3927a1eb59a9e1 :
    have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (2 : ℕ) ≤ x4 - x13 ∧ ∀ x14 ∈ (x4 - x13).primeFactors, x4 < x14 ^ (10 : ℕ)};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ) := by
  intro x1
  obtain ⟨c, hc, N₀, hmain⟩ := main_lower
  refine ⟨c, hc, N₀, ?_⟩
  intro N M H hN hEven h2M hMH hNH hM0
  subst M
  dsimp only
  simp only [zero_add] at hMH ⊢
  change c * c0 * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2 ≤ ((targetSet N H).card : ℝ)
  have hnn : (0:ℝ) ≤ c * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2 := by
    have hs : (0:ℝ) ≤ singFactor N := by linarith [singFactor_one_le N]
    positivity
  have hstep : c * c0 * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2 ≤
      c * 1 * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2 := by
    have h := mul_le_mul_of_nonneg_right c0_le_one hnn
    calc c * c0 * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2
        = c0 * (c * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2) := by ring
      _ ≤ 1 * (c * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2) := h
      _ = c * 1 * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2 := by ring
  calc c * c0 * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2
      ≤ c * 1 * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2 := hstep
    _ = c * singFactor N * (H:ℝ) / (Real.log (N:ℝ))^2 := by ring
    _ ≤ ((targetSet N H).card : ℝ) := hmain N hN hEven H hNH hMH
