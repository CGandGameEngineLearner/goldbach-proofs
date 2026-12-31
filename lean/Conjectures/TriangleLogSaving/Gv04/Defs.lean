import Conjectures.TriangleLogSaving.Gu03

-- Interval and near-shift sets from kamyururi's verified Gu03.
open Finset SiftU3
open scoped Classical
namespace LiftM
noncomputable section
def AA (n : ℕ) := (interval n).filter Nat.Prime
def BB (n : ℕ) := (interval n).filter fun x => (n-x).Prime
def SS (n : ℕ) := (interval n).filter fun x =>
  Real.sqrt (Real.log n) < Real.log (n-x).minFac
def fibre (m r : ℕ) (S : Finset ℕ) := S.filter (fun x => x % (2*m) = r)
def mass (m : ℕ) (S : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ x ∈ S, if x % (2*m) = r then ((x/(2*m) : ℕ) : ℝ) else 0
def value (m : ℕ) (S T : Finset ℕ) : ℝ :=
  ∑ r ∈ range (2*m), (mass m T r - mass m S r)^2
def many (n m : ℕ) :=
  (AA n ∩ (BB n ∪ SS n)).filter fun x => 2 ≤ (fibre m (x % (2*m)) (BB n)).card
def close (n m H : ℕ) :=
  ({(1:ℤ),-1} : Finset ℤ).biUnion fun σ =>
    (idx n m H σ).biUnion fun j => rows n (Real.sqrt (Real.log n)) (σ * (j:ℤ) * (2*(m:ℤ)))
def Y (n : ℕ) := ((n:ℝ) / Real.log n^2) * n / (Nat.totient n:ℝ)
end
end LiftM
