import Mathlib
import Conjectures.Goldbach.SurplusAffineHingeSize.Arithmetic
import Conjectures.Goldbach.SurplusAffineHingeSize.PointProof
import Conjectures.Goldbach.SurplusAffineHingeSize.Extraction
import Conjectures.Goldbach.SurplusAffineHingeSize.Rows
import Conjectures.Goldbach.SurplusAffineHingeSize.Conclusion
import Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.CosineMertens

open Conjectures.Goldbach.AlpogeAquilaHighRank

theorem Conjectures.Goldbach.SurplusAffineHingeSize : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let hinge : ℝ → ℕ → ℕ → ℝ := fun V g n => if g ∣ n then S (V/(g:ℝ)) U (n/g) else 0
    ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^c →
      (Nat.totient g:ℝ) * br (P+B) (fun n => |hinge Y g n| + |hinge Z g n|) ≤ K₀) := by
  have h : SASH.CosineBounds := ⟨sum_inv_prime_tail_upper, sum_sinSq_div_prime_upper⟩
  exact SASH.conclusion (SASH.row_bound (SASH.point_bound h) SASH.extract
    SASH.floor_large SASH.trivial_cut) SASH.to_cut
