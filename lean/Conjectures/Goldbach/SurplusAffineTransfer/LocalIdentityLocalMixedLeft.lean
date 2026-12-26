import Mathlib
import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeftProof
import Conjectures.Goldbach.SurplusAffineTransfer.LocalRealLeft
import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeftLocalMarkedMove
import Conjectures.Goldbach.SurplusAffinePrimeBv
import Conjectures.Goldbach.SurplusAffineMarkedMean

theorem Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeft : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    |br (T U) (S Z C) - (1-b)| ≤ η) := by
  exact SAXTML.proof
    Conjectures.Goldbach.SurplusAffineTransfer.LocalRealLeft
    Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeftLocalMarkedMove
    Conjectures.Goldbach.SurplusAffinePrimeBv
    Conjectures.Goldbach.SurplusAffineMarkedMean
