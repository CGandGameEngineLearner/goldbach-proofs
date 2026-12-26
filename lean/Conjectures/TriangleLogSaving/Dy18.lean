import Mathlib
import Conjectures.TriangleLogSaving.Dy14.Comparison
import Conjectures.TriangleLogSaving.Dy18.Selberg
import Conjectures.TriangleLogSaving.Dy18.Majorant
import Conjectures.TriangleLogSaving.Dy18.Removal
import Conjectures.TriangleLogSaving.Dy18.TripleShape
import Conjectures.TriangleLogSaving.Dy18.TripleDensity
import Conjectures.TriangleLogSaving.Dy18.Relative

theorem Conjectures.TriangleLogSaving.Dy18 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let W := (X : ℝ)/4
let P := fun b : ℕ => (Finset.Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
let h := fun b : ℕ => ∑ p ∈ P b, a p
let H := h 17 * h 20 * h 23
let J := fun d : ℕ => (Finset.Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
let w := fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) else 0
let total := fun g : ℕ → ℕ → ℕ → ℝ => ∑ p ∈ P 17, ∑ q ∈ P 20, ∑ r ∈ P 23, g p q r
let Y := fun d : ℕ => ∑ t ∈ J d, w (X-d*t)
0 < H ∧ |total (fun p q r => Y (p*q*r)) - W*H| ≤ ε*(W*H)) := by
  intro ε he
  obtain ⟨K, hK, h⟩ := TriangleDensity.Thin.triple_average TriangleDensity.ap_input
    TriangleDensity.bilinear_input TriangleDensity.Thin.triple_shape
    (TriangleDensity.Thin.triple_density TriangleDensity.ap_input)
    (TriangleDensity.Thin.removal
      (TriangleDensity.Thin.majorant TriangleDensity.Thin.selberg_input)) ε he
  refine ⟨K, hK, fun k hk => ?_⟩
  have hx := h k hk
  dsimp only [TriangleDensity.Thin.tripleSum, TriangleDensity.Thin.H, TriangleDensity.Thin.h,
    TriangleDensity.Thin.pool, TriangleDensity.primeLog] at hx
  convert hx using 1 <;> congr!
