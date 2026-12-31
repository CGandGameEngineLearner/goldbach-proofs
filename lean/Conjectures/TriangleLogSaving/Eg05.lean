import Mathlib
import Conjectures.TriangleLogSaving.Eg05.Conclusion

theorem Conjectures.TriangleLogSaving.Eg05 : (open scoped Classical in
∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max 4 N, Even n ∧
4 ∣ n ∧
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let ok := fun r : (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ i, r i ∈ E) ∧
 (r 0).2.1 = (r 1).2.1 ∧ (r 2).2.1 = (r 3).2.1 ∧ (r 0).2.1 ≠ (r 2).2.1 ∧
 (r 0).2.2 = (r 2).2.2 ∧ (r 1).2.2 = (r 3).2.2 ∧ (r 0).2.2 ≠ (r 1).2.2 ∧
 (∀ i, Odd (r i).1.1 ∧ Odd (r i).1.2) ∧
 c (r 0).1.1 = -1 ∧ c (r 1).1.1 = -1 ∧ c (r 2).1.1 = 0 ∧ c (r 3).1.1 = 0 ∧
 c (r 0).1.2 = -1 ∧ c (r 2).1.2 = -1 ∧ c (r 1).1.2 = 0 ∧ c (r 3).1.2 = 0
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
∃ R : Finset (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))), δ*n/L^2 ≤ (R.card:ℝ) ∧
 (∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ i j, r i ≠ s j) ∧
 ∀ r ∈ R, ok r ∧ sig (r 0).1.1 = sig (r 1).1.1 ∧ sig (r 2).1.1 = sig (r 3).1.1 ∧
 sig (r 0).1.2 = sig (r 2).1.2 ∧ sig (r 1).1.2 = sig (r 3).1.2) := by
  exact EG05.Finish.conclusion
