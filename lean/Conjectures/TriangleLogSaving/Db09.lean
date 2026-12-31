import Conjectures.TriangleLogSaving.Db09.Finish
import Conjectures.TriangleLogSaving.Dc04

-- Uses our verified simultaneous rectangle estimate DC04.

theorem Conjectures.TriangleLogSaving.Db09 : (open scoped Classical in
let σ := fun N : ℕ => ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A B : ℕ, 2 ≤ A → 1 ≤ B →
∃ y₀ : ℕ, ∀ Y : ℕ, y₀ ≤ Y → 1024 ≤ Y →
let L := Real.log Y
∀ U V h : ℝ, 0 < U → 0 < V → (Y:ℝ) ≤ U^4 → (Y:ℝ) ≤ V^4 →
 (Y:ℝ)/8 ≤ U*V → U*V ≤ 3*Y/5 → 1/L^A ≤ h → h ≤ 1/L →
let box := fun t : ℝ => (Finset.Icc (2:ℕ) ⌊(1+h)*t⌋₊).filter fun (p : ℕ) => p.Prime ∧ t ≤ (p:ℝ)
let w := fun N p : ℕ => ∑ q ∈ (box V).filter (fun q => (N-p*q).Prime),
 Real.log q * Real.log (N-p*q : ℕ)
let good := fun N : ℕ => ∃ z : ℝ, c*σ N*h*V ≤ z ∧ z ≤ C*σ N*h*V ∧
 (∑ p ∈ box U, |w N p-z|) ≤ U*V/L^B
((((Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ ¬good N).card):ℝ) ≤ Y/L^B) := by
  exact NrP.fromRect Conjectures.TriangleLogSaving.Dc04
