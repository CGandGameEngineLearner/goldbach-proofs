import Mathlib
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.FrozenLayerDecomposition

/-!
A concrete finite bridge from the official least-factor layer to prime slots.
For a squarefree quotient b=(N-p)/s in the active strip, its exact prime
factorization is a duplicate-free list of between one and four primes, each
strictly greater than s. This identifies the actual arithmetic slots available
for the later AP factor-box argument. It does not estimate an AP sum or prime
distribution.
-/
namespace MobiusAPSlotRoute20261218

open MobiusFrozenLayer20261215

/-- Every squarefree point in an official layer has an actual list of prime
slots for its quotient; the slots multiply back to the quotient and are all
strictly larger than the least factor s. -/
theorem actual_layer_prime_factor_slot_certificate
    (N p s : Nat) (hp : p ∈ layer N s) (hs : s ∈ stripF N)
    (hsf : Squarefree (N - p)) :
    ∃ qs : List Nat,
      qs.Nodup ∧
      1 ≤ qs.length ∧
      qs.length ≤ 4 ∧
      qs.prod = (N - p) / s ∧
      (∀ q, q ∈ qs → q.Prime ∧ s < q) ∧
      N = p + s * qs.prod := by
  classical
  obtain ⟨hpI, hmin⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpP, _, _, _⟩ := Finset.mem_filter.mp hpI
  obtain ⟨hprange, _⟩ := Finset.mem_filter.mp hpP
  have hpN : p < N := Finset.mem_range.mp hprange
  let b : Nat := (N - p) / s
  obtain ⟨hb, hbSq, hminb, hcountLo, hcountHi, _hmu⟩ :=
    actual_layer_quotient_data N p s hp hs hsf
  have hdiv : s ∣ N - p := hmin ▸ Nat.minFac_dvd (N - p)
  have hfactor : N - p = s * b := by
    dsimp [b]
    exact (Nat.mul_div_cancel' hdiv).symm
  have hprod : b.primeFactorsList.prod = b := by
    dsimp [b]
    exact Nat.prod_primeFactorsList (by omega)
  have hNrepr : N = p + s * b := by
    calc
      N = p + (N - p) := by omega
      _ = p + s * b := by rw [hfactor]
  refine ⟨b.primeFactorsList, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hbSq.nodup_primeFactorsList
  · simpa [ArithmeticFunction.cardFactors_apply] using hcountLo
  · simpa [ArithmeticFunction.cardFactors_apply] using hcountHi
  · simpa [b] using hprod
  · intro q hq
    have hqPrime : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqDvd : q ∣ b := Nat.dvd_of_mem_primeFactorsList hq
    have hminq : b.minFac ≤ q := Nat.minFac_le_of_dvd hqPrime.two_le hqDvd
    exact ⟨hqPrime, hminb.trans_le hminq⟩
  · calc
      N = p + s * b := hNrepr
      _ = p + s * b.primeFactorsList.prod := congrArg (fun x : Nat => p + s * x) hprod.symm

/-- The central window and strip support impose an exact interval on the quotient
coordinate b=(N-p)/s. This statement does not require squarefreeness. -/
theorem actual_layer_quotient_strip_certificate
    (N p s : Nat) (hp : p ∈ layer N s) (hs : s ∈ stripF N) :
    1 < (N - p) / s ∧ s.Prime ∧ s ^ 5 ≤ N ∧ N < s ^ 6 := by
  obtain ⟨hpI, hmin⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpP, _hleft, hright, _⟩ := Finset.mem_filter.mp hpI
  obtain ⟨hprange, _⟩ := Finset.mem_filter.mp hpP
  have hpN : p < N := Finset.mem_range.mp hprange
  obtain ⟨_hsIcc, hsprime, hN6, hs5N⟩ := Finset.mem_filter.mp hs
  have hdiv : s ∣ N - p := hmin ▸ Nat.minFac_dvd (N - p)
  have hfactor : N = p + s * ((N - p) / s) := by
    have hmul : N - p = s * ((N - p) / s) := (Nat.mul_div_cancel' hdiv).symm
    omega
  have hwindowLo : N < 3 * (s * ((N - p) / s)) := by omega
  have hs2 : 2 ≤ s := hsprime.two_le
  have hs4 : 3 ≤ s ^ 4 := by
    calc
      3 ≤ 2 ^ 4 := by norm_num
      _ ≤ s ^ 4 := Nat.pow_le_pow_left hs2 4
  have hs5 : 3 * s ≤ s ^ 5 := by
    calc
      3 * s ≤ s ^ 4 * s := Nat.mul_le_mul_right s hs4
      _ = s ^ 5 := by ring
  have hNlower : 3 * s ≤ N := hs5.trans hs5N
  have hquotient : 1 < (N - p) / s := by
    by_contra hnot
    have hb : (N - p) / s ≤ 1 := Nat.le_of_not_gt hnot
    have hsb : s * ((N - p) / s) ≤ s := by simpa using Nat.mul_le_mul_left s hb
    have h3sb : 3 * (s * ((N - p) / s)) ≤ 3 * s := Nat.mul_le_mul_left 3 hsb
    omega
  exact ⟨hquotient, hsprime, hs5N, hN6⟩



end MobiusAPSlotRoute20261218



