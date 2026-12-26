import Conjectures.Goldbach.SurplusAffineHingeMove.HDefs
namespace NianAffineMove
noncomputable section
open Finset
open scoped Classical

def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p
def rep (m : ℕ) := m / rad m
def tiny (N m : ℕ) :=
  ∏ p ∈ m.primeFactors.filter (fun (p : ℕ) => Real.log p ≤ Real.sqrt (Real.log N)), p

def exc (N : ℕ) (δ : ℝ) (m : ℕ) : Prop :=
  Real.sqrt (Real.log N) < Real.log (rep m) ∨ δ/2 ≤ u N (tiny N m)

def bands (N : ℕ) := Icc 1 ⌊Real.sqrt (Real.log N)⌋₊
def fronts (N : ℕ) := (Icc 1 N).filter (fun q => Nat.Prime q ∧ 1/8 ≤ u N q)
def primesAt (N s : ℕ) := (Icc 1 N).filter
  (fun p => Nat.Prime p ∧ 1 ≤ 2*(s:ℝ)*u N p)
def smoothAt (N s : ℕ) (δ : ℝ) := (Icc 1 N).filter
  (fun w => smooth N s w ∧ δ/2 ≤ 1/(s:ℝ) + u N w)
def roughAt (N s : ℕ) := (Icc 1 N).filter (fun v => rough N s v)

def firstCharge (N w : ℕ) (b : Bool) (h : ℝ) : ℝ :=
  4 * gain b h * (∏ p ∈ w.primeFactors, (u N p)^(1/3:ℝ))

def pairCharge (N v w p : ℕ) (b : Bool) (h a : ℝ) : ℝ :=
  swing b h (G N w) (a - u N p) +
  swing b (-h) (G N w) (u N (rad v) + u N (rad w) - a + u N p)

def firstBill (N m : ℕ) (b : Bool) (h : ℝ) : ℝ :=
  ∑ w ∈ Icc 1 N, ∑ _q ∈ (fronts N).filter (fun q => q*w=m), firstCharge N w b h

def pairBill (N m : ℕ) (δ : ℝ) (b : Bool) (h a : ℝ) : ℝ :=
  ∑ s ∈ bands N, ∑ v ∈ roughAt N s, ∑ w ∈ smoothAt N s δ,
    ∑ p ∈ primesAt N s, ∑ _q ∈ (primesAt N s).filter (fun q => q*(p*v*w)=m),
      pairCharge N v w p b h a

end
end NianAffineMove
