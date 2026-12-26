import Mathlib
import Conjectures.TriangleLogSaving.Dy14.Comparison
import Conjectures.TriangleLogSaving.Dy16.SignedMoment
import Conjectures.TriangleLogSaving.Dy16.LiouvilleAP

theorem Conjectures.TriangleLogSaving.Dy16 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let L := Real.log (X : ℝ)
let I := Finset.Icc (3*X/8) (5*X/8)
let w := fun m : ℕ => if Nat.Prime (X-m) then Real.log ((X-m : ℕ) : ℝ) else 0
let W := ∑ m ∈ I, w m
let t := fun p : ℕ => Real.log (p : ℝ)/L
let R := fun m : ℕ => ∑ p ∈ m.primeFactors.filter (fun p => X < p^2), t p
let lam := fun m : ℕ => (-1 : ℝ)^m.primeFactorsList.length
0 < W ∧ |∑ m ∈ I, w m * lam m * (R m)^2| ≤ ε*W) := by
  intro ε he
  obtain ⟨K, hK, h⟩ := TriangleDensity.signed_moment TriangleDensity.ap_input
    TriangleDensity.liouville_progression TriangleDensity.comparison ε he
  refine ⟨K, hK, fun k hk => ?_⟩
  have hx := h k hk
  dsimp only [ResidueTable.window, TriangleDensity.primeLog, TriangleDensity.bigSum,
    TriangleDensity.SignedSieve.factorSign, TriangleDensity.tp, TriangleDensity.lg] at hx
  convert hx using 1 <;> congr!
