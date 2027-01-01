import Mathlib
import Conjectures.TriangleLogSaving.Mv08.Moments
import Conjectures.TriangleLogSaving.Mv01.Sum1

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

def U (n : ℕ) := cut n 4
def Y (n : ℕ) := ⌊Real.sqrt (n:ℝ) / (Real.log (n:ℝ))^30⌋₊
def par (n : ℕ) := ⌊(Real.log (n:ℝ)) ^ (1/562:ℝ)⌋₊
def mods (n : ℕ) := (Icc 1 (Y n)).filter fun m => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ U n
def dens (n m : ℕ) : ℝ := if m.Coprime n then 1 / (m.totient:ℝ) else 0
def delta (n m q : ℕ) : ℝ := (if m ∣ q then 1 else 0) - dens n m
def discrepancy (n m x : ℕ) : ℝ :=
  ∑ q ∈ (Qset n).filter (· ≤ x), wfn n q * delta n m q
def InnerBound : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, x ≤ n →
    (∑ m ∈ mods n, |discrepancy n m x|) ≤ (n:ℝ)/(Real.log n)^6

def SieveBound : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    let r := par n
    ∃ (u : ℕ → ℝ) (M : ℝ), (∀ q ∈ Icc 1 n, 0 ≤ u q) ∧
      (∀ q ∈ Qset n, 1 ≤ (r:ℝ)^4 * u q) ∧
      0 ≤ M ∧ M ≤ (n:ℝ)/(r:ℝ)^556 ∧
      ∀ m : ℕ, 1 ≤ m → m^4 ≤ n^3 →
        |(∑ q ∈ (Icc 1 n).filter (m ∣ ·), u q) - M/(m:ℝ)| ≤
          (n:ℝ)/(m:ℝ) / (2:ℝ)^(8*r)

def tail (n q : ℕ) : ℝ :=
  ∑ m ∈ q.divisors.filter (fun m => Y n < m ∧ m ≤ (U n)^2), F (U n) m
def OuterBound : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    (∑ q ∈ Qset n, |tail n q|) ≤ (n:ℝ)/(1024 * Real.log n)

end MVFour
