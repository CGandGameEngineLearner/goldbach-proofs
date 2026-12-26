import Conjectures.TriangleLogSaving.Fb11.Basic

noncomputable section
namespace FB11
open scoped Classical

def smallPrimes (u : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime

def thin (Y : ℕ) (a : ℝ) : Finset ℕ :=
  ((smallPrimes (4*(Y:ℝ)^a)) ×ˢ (smallPrimes (4*(Y:ℝ)^(1-a)))).image
    (fun z => z.1*z.2)

def bad (Y : ℕ) : Finset ℕ :=
  thin Y (1/3) ∪ thin Y (2/5) ∪ thin Y (1/2)

def obs (b : ℝ) (n : ℕ) : Finset ℕ := if b = 1/2 then D n else A n

def actual (b : ℝ) (n x : ℕ) : Prop :=
  rough n x ∧ (if b = 1/2 then ¬ Nat.Prime x else
    ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ x)

def thinCount (Y n : ℕ) : ℝ :=
  ∑ x ∈ box Y, if Nat.Prime (n-x) ∧ x ∈ bad Y then (1:ℝ) else 0

def primeRow (Y n : ℕ) : ℝ :=
  ∑ x ∈ box Y, if Nat.Prime (n-x) ∧ Nat.Prime x then (1:ℝ) else 0

def rate (b : ℝ) : ℝ := if b = 1/2 then Real.log 2 else Real.log (4/3)

end FB11
end
