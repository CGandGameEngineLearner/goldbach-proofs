import Mathlib
import Conjectures.Goldbach.SurplusAffineZeroMode.Finish
import Conjectures.Goldbach.SurplusAffineMarkedMean
import Conjectures.Goldbach.SurplusAffineUnitLog

set_option maxRecDepth 8000 in

theorem Conjectures.Goldbach.SurplusAffineZeroMode : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let model := ((N:ℝ)-2*lo) * ((Nat.totient N:ℝ)/N) / L^2 * (∑ e ∈ F Z, q Z C e / e * ∑ d ∈ (F Z).filter (fun d => d.Coprime e), q Z U d / d) / M
    |model - (1-b)| ≤ η) := by
  exact AffineZero.finish Conjectures.Goldbach.SurplusAffineMarkedMean
    Conjectures.Goldbach.SurplusAffineUnitLog
