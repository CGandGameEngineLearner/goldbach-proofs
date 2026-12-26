import Mathlib
import Conjectures.TriangleLogSaving.Dy14.Comparison
import Conjectures.TriangleLogSaving.Dy15.PairAverage

theorem Conjectures.TriangleLogSaving.Dy15 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let L := Real.log (X : ℝ)
let I := Finset.Icc (3*X/8) (5*X/8)
let w := fun m : ℕ => if Nat.Prime (X-m) then Real.log ((X-m : ℕ) : ℝ) else 0
let W := ∑ m ∈ I, w m
let t := fun p : ℕ => Real.log (p : ℝ)/L
let A := fun m : ℕ =>
  ∑ p ∈ m.primeFactors, ∑ q ∈ m.primeFactors,
    if p < q ∧ q^2 ≤ X ∧ X < (p*q)^2 then
      t p * t q * ((t p - t q)^2 - (1 - t p - t q)^2/3)
    else 0
0 < W ∧ |∑ m ∈ I, w m * A m| ≤ ε*W) := by
  intro ε he
  obtain ⟨K, hK, h⟩ := TriangleDensity.pair_average TriangleDensity.ap_input TriangleDensity.comparison ε he
  refine ⟨K, hK, fun k hk => ?_⟩
  have hx := h k hk
  dsimp only [ResidueTable.window, TriangleDensity.primeLog, TriangleDensity.pairTarget,
    TriangleDensity.tp, TriangleDensity.lg] at hx
  convert hx using 1 <;> congr!
