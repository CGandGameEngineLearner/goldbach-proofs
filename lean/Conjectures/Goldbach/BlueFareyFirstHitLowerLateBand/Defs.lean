import Mathlib
import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals

open scoped BigOperators
open Finset

namespace Conjectures.Goldbach

noncomputable section

def blueI (n : ℕ) : Finset ℕ :=
  Finset.Icc ((n + 2) / 3) ((2 * n) / 3)

def blueP (z : ℕ) : Finset ℕ :=
  (Finset.Icc 2 z).filter Nat.Prime

def blueV (n z : ℕ) : ℝ :=
  ((blueI n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
    ∏ p ∈ (blueP z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))

def blueZ1 (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

def blueZ2 (n : ℕ) : ℕ :=
  Nat.sqrt n

def blueHz (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊

def blueBand (n : ℕ) : Finset ℕ :=
  (blueP (blueHz n)).filter (fun p => blueZ1 n < p)

def blueHit (n p : ℕ) : ℕ :=
  ((blueI n).filter
    (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)).card

def blueRoughRow (n p : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun q =>
    q.Prime ∧ p < q ∧ p * q ∈ blueI n ∧
      ∀ r ∈ (n - p * q).primeFactors, p ≤ r)

def blueRoughRowCoprime (n p : ℕ) : Finset ℕ :=
  (blueRoughRow n p).filter (fun q => q.Coprime n)

def blueRoughRowPrime (n p : ℕ) : Finset ℕ :=
  (blueRoughRowCoprime n p).filter (fun q => (n - p * q).Prime)

def blueRoughRowComposite (n p : ℕ) : Finset ℕ :=
  (blueRoughRowCoprime n p).filter (fun q => ¬ (n - p * q).Prime)

def blueHitRow (n p : ℕ) : Finset ℕ :=
  (blueRoughRowCoprime n p).filter (fun q => (p * q).Coprime n)

def blueHitRowPrime (n p : ℕ) : Finset ℕ :=
  (blueHitRow n p).filter (fun q => (n - p * q).Prime)

def blueHitRowComposite (n p : ℕ) : Finset ℕ :=
  (blueHitRow n p).filter (fun q => ¬ (n - p * q).Prime)

def blueQlo (n p : ℕ) : ℕ :=
  (((n + 2) / 3) + p - 1) / p

def blueQhi (n p : ℕ) : ℕ :=
  ((2 * n) / 3) / p

def bluePexRough (g : ℝ) (N d : ℕ) (l h : ℕ → ℕ) : ℕ :=
  if ⌊(N : ℝ) ^ g⌋₊ < d then
    ((PEx.core N l h d).filter
      (fun q => ∀ r ∈ (N - d * q).primeFactors, d ≤ r)).card
  else 0

def blueSurvivors (n z : ℕ) : ℕ :=
  ((blueI n).filter
    (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac)).card

def blueSR (n z : ℕ) : ℝ :=
  (blueSurvivors n z : ℝ)

def blueExcess (n : ℕ) : ℝ :=
  ∑ p ∈ blueBand n,
    max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p))

def blueConclusion (n : ℕ) : Prop :=
  blueExcess n ≤ (1 / 10 : ℝ) * blueV n (blueZ2 n)

def blueFrozenStatement : Prop :=
  ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → blueConclusion n

def blueHitRowAux (n p : ℕ) : Finset ℕ :=
  (Finset.Icc (blueQlo n p) (blueQhi n p)).filter (fun q =>
    q.Coprime n ∧ (p * q).Coprime n ∧ p < q ∧
      ∀ r ∈ (Finset.Icc 2 (p - 1)).filter Nat.Prime,
        ¬ r ∣ q ∧ ¬ r ∣ (n - p * q))

def blueSievePrimes (p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (p - 1)).filter Nat.Prime

def blueHitRowAuxBase (n p : ℕ) : Finset ℕ :=
  (Finset.Icc (blueQlo n p) (blueQhi n p)).filter
    (fun q => q.Coprime n ∧ (p * q).Coprime n ∧ p < q)

def blueTwoResidueBad (n p r q : ℕ) : Prop :=
  r ∣ q ∨ r ∣ (n - p * q)

def blueSieveMu (n r : ℕ) : ℝ :=
  (if r ∣ n then (1 : ℝ) else 2) / (r : ℝ)

def blueSieveDivisors (n p R : ℕ) : Finset (Finset ℕ) :=
  (blueSievePrimes p).powerset.filter
    (fun s => (∏ r ∈ s, r) ≤ R)

def blueSieveZ (n p R : ℕ) : ℝ :=
  ∑ s ∈ blueSieveDivisors n p R,
    ∏ r ∈ s, blueSieveMu n r / (1 - blueSieveMu n r)

def blueTwoResidueT (n p : ℕ) : Finset ℕ :=
  let M := blueQhi n p - blueQlo n p + 1
  (Finset.range M).filter (fun i =>
    ∀ r ∈ blueSievePrimes p,
      ¬ r ∣ (p * blueQlo n p + p * i) ∧
        (p * blueQlo n p + p * i) % r ≠ n % r)

def blueTile (n p : ℕ) : ℝ :=
  max 0 ((blueHit n p : ℝ) - (blueV n (p - 1) - blueV n p))

def blueExcessAbove (n c : ℕ) : ℝ :=
  ∑ p ∈ (blueBand n).filter (fun p => c < p), blueTile n p

def blueExcessAtMost (n c : ℕ) : ℝ :=
  ∑ p ∈ (blueBand n).filter (fun p => ¬ c < p), blueTile n p

def blueHitRowCompositeSquare (n p : ℕ) : Finset ℕ := by
  classical
  exact (blueHitRowComposite n p).filter
    (fun q => ∃ r : ℕ, r.Prime ∧ n - p * q = r * r)

def blueHitRowCompositeNonsquare (n p : ℕ) : Finset ℕ := by
  classical
  exact (blueHitRowComposite n p).filter
    (fun q => ¬ ∃ r : ℕ, r.Prime ∧ n - p * q = r * r)

def blueAuxExcess (n : ℕ) : ℝ :=
  ∑ p ∈ blueBand n,
    max 0 (((2 * (blueHitRowAux n p).card : ℕ) : ℝ) -
      (blueV n (p - 1) - blueV n p))

lemma blue_mem_I_iff_quot {n p q : ℕ} (hp : 0 < p) :
    p * q ∈ blueI n ↔ blueQlo n p ≤ q ∧ q ≤ blueQhi n p := by
  simp only [blueI, blueQlo, blueQhi, Finset.mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · rw [Nat.div_le_iff_le_mul_add_pred hp]
      omega
    · rw [Nat.le_div_iff_mul_le hp]
      rw [mul_comm q p]
      exact hu
  · rintro ⟨hl, hu⟩
    constructor
    · have h := (Nat.div_le_iff_le_mul_add_pred hp).mp hl
      omega
    · have h := (Nat.le_div_iff_mul_le hp).mp hu
      rw [mul_comm q p] at h
      exact h

end

end Conjectures.Goldbach
