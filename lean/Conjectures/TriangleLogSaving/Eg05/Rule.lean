import Conjectures.TriangleLogSaving.Eg05.Frame
import Conjectures.TriangleLogSaving.Eg05.ShortSignature

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

def edges (n : ℕ) : Finset Edge :=
  let L := 1 + Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let J := Finset.Icc 1 n
  ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
    let a := e.1.1
    let b := e.1.2
    let p := e.2.1
    let q := e.2.2
    a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
    m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
    (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b

def ok (n : ℕ) (r : Cycle) :=
  let c := EK03.wt n
  (∀ i, r i ∈ edges n) ∧
  (r 0).2.1 = (r 1).2.1 ∧ (r 2).2.1 = (r 3).2.1 ∧ (r 0).2.1 ≠ (r 2).2.1 ∧
  (r 0).2.2 = (r 2).2.2 ∧ (r 1).2.2 = (r 3).2.2 ∧ (r 0).2.2 ≠ (r 1).2.2 ∧
  (∀ i, Odd (r i).1.1 ∧ Odd (r i).1.2) ∧
  c (r 0).1.1 = -1 ∧ c (r 1).1.1 = -1 ∧ c (r 2).1.1 = 0 ∧ c (r 3).1.1 = 0 ∧
  c (r 0).1.2 = -1 ∧ c (r 2).1.2 = -1 ∧ c (r 1).1.2 = 0 ∧ c (r 3).1.2 = 0

def good (n : ℕ) (r : Cycle) :=
  ok n r ∧ signature n (r 0).1.1 = signature n (r 1).1.1 ∧
  signature n (r 2).1.1 = signature n (r 3).1.1 ∧
  signature n (r 0).1.2 = signature n (r 2).1.2 ∧
  signature n (r 1).1.2 = signature n (r 3).1.2

def no_overlap (R : Finset Cycle) :=
  ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ i j, r i ≠ s j

end EG05
end
