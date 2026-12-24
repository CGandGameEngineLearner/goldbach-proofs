import Mathlib
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.FrozenLayerDecomposition
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.BjsFixedSQuotientSieve

/-!
Exact finite-set characterization of one official least-factor layer as a
prime progression with the forbidden product-modulus residue classes removed.
This file proves only a finite arithmetic equivalence, not an AP estimate.
-/
namespace MobiusActualLayerSieveEquiv20261218

open MobiusFrozenLayer20261215
open MobiusBJSFiberBridge20261218

/-- The product-modulus form of the sieve condition for a fixed least prime
factor s: s divides N-p, and each prime q<s is excluded from the quotient,
expressed as (s*q) not dividing N-p. -/
def productSieveCondition (N s p : ℕ) : Prop :=
  s.Prime ∧ s ∣ (N - p) ∧
    ∀ q, q.Prime → q < s → ¬ (s * q) ∣ (N - p)

/-- The same fixed-s condition expressed directly on the quotient b=(N-p)/s. -/
def quotientRoughCondition (N s p : ℕ) : Prop :=
  s.Prime ∧ s ∣ (N - p) ∧
    ∀ q, q < s → q.Prime → ¬ q ∣ ((N - p) / s)

/-- The finite set of central primes in the residue class N modulo s which
avoid every forbidden class N modulo s*q for prime q<s. Divisibility of N-p
is the natural-number form of these congruence conditions on the central
range p<N. -/
noncomputable def productSievedCentralPrimes (N s : ℕ) : Finset ℕ := by
  classical
  exact (centralI N).filter (fun p => productSieveCondition N s p)

/-- Equivalence between avoiding product moduli s*q and being s-rough in the
quotient, by the fixed-s quotient sieve theorem. -/
theorem productSieveCondition_iff_quotientRoughCondition
    (N s p : ℕ) (hs : s ∣ N - p) :
    productSieveCondition N s p ↔ quotientRoughCondition N s p := by
  constructor
  · rintro ⟨hsPrime, hsdiv, havoid⟩
    refine ⟨hsPrime, hsdiv, ?_⟩
    intro q hqSmall hqPrime hqQuot
    exact havoid q hqPrime hqSmall
      ((quotient_dvd_iff_product_dvd hs).mp hqQuot)
  · rintro ⟨hsPrime, hsdiv, hrough⟩
    refine ⟨hsPrime, hsdiv, ?_⟩
    intro q hqPrime hqSmall hqProduct
    exact hrough q hqSmall hqPrime
      ((quotient_dvd_iff_product_dvd hs).mpr hqProduct)

/-- A least-factor equality is exactly the prime/divisibility/small-prime
sieve condition. The hypothesis n>1 is necessary to avoid minFac's value at
n=1. -/
theorem minFac_eq_iff_productSieveCondition {n s : ℕ}
    (hn : 1 < n) :
    n.minFac = s ↔
      s.Prime ∧ s ∣ n ∧
        ∀ q, q.Prime → q < s → ¬ (s * q) ∣ n := by
  constructor
  · intro hmin
    have hsPrime : s.Prime := by
      rw [← hmin]
      exact Nat.minFac_prime (by omega)
    have hsdiv : s ∣ n := by
      rw [← hmin]
      exact Nat.minFac_dvd n
    refine ⟨hsPrime, hsdiv, ?_⟩
    intro q hqPrime hqSmall hqProduct
    have hqQuot : q ∣ n / s :=
      (Nat.dvd_div_iff_mul_dvd hsdiv).2 hqProduct
    have hfactor : n = s * (n / s) :=
      (Nat.mul_div_cancel' hsdiv).symm
    have hqDvdN : q ∣ n := by
      rw [hfactor]
      exact dvd_mul_of_dvd_right hqQuot s
    have hminLe : n.minFac ≤ q :=
      Nat.minFac_le_of_dvd hqPrime.two_le hqDvdN
    rw [hmin] at hminLe
    omega
  · rintro ⟨hsPrime, hsdiv, havoid⟩
    have hminLe : n.minFac ≤ s :=
      Nat.minFac_le_of_dvd hsPrime.two_le hsdiv
    by_contra hne
    have hminLt : n.minFac < s := by omega
    let q := n.minFac
    have hqPrime : q.Prime := by
      dsimp [q]
      exact Nat.minFac_prime (by omega)
    have hqDvdN : q ∣ n := by
      dsimp [q]
      exact Nat.minFac_dvd n
    have hfactor : n = s * (n / s) :=
      (Nat.mul_div_cancel' hsdiv).symm
    have hqDvdProduct : q ∣ s * (n / s) := by
      rw [← hfactor]
      exact hqDvdN
    rcases hqPrime.dvd_mul.mp hqDvdProduct with hqS | hqQuot
    · have hsLeQ : s ≤ q := by
        have hle := Nat.minFac_le_of_dvd hqPrime.two_le hqS
        simpa [hsPrime.minFac_eq] using hle
      omega
    · exact havoid q hqPrime hminLt
        ((Nat.dvd_div_iff_mul_dvd hsdiv).mp hqQuot)

/-- On the official central prime interval, the least-factor layer is exactly
the product-modulus-sieved finite set. -/
theorem layer_eq_productSievedCentralPrimes (N s : ℕ) :
    layer N s = productSievedCentralPrimes N s := by
  classical
  ext p
  simp only [layer, productSievedCentralPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hpCentral, hmin⟩
    have hwindow := (Finset.mem_filter.mp hpCentral).2
    have hn : 1 < N - p := hwindow.2.2
    have hsieve :=
      (minFac_eq_iff_productSieveCondition hn).mp hmin
    exact ⟨hpCentral, hsieve⟩
  · rintro ⟨hpCentral, hsieve⟩
    have hwindow := (Finset.mem_filter.mp hpCentral).2
    have hn : 1 < N - p := hwindow.2.2
    have hmin :=
      (minFac_eq_iff_productSieveCondition hn).mpr hsieve
    exact ⟨hpCentral, hmin⟩


end MobiusActualLayerSieveEquiv20261218
