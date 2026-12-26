import Conjectures.Goldbach.SurplusAffineHingeMove.HPDefs
namespace NianAffineMove
open Finset
noncomputable section

def HSieveLaw : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ (N A : ℕ) (Q : ℝ) (T : Finset ℕ),
    2 ≤ N → Even N → 1 ≤ A → 1 ≤ Q → Q ≤ (N:ℝ) →
    (∀ q ∈ T, q.Prime ∧ (q:ℝ) ≤ Q ∧ ∀ p : ℕ, p.Prime → p ∣ N-A*q → N < p^3) →
    (T.card:ℝ) ≤ C * oddEuler N * oddEuler A * Q / (Real.log (2*Q))^2

def firstBundle (N : ℕ) (b : Bool) (h : ℝ) : ℝ :=
  ∑ w ∈ Icc 1 N, oddEuler w/(w:ℝ) * firstCharge N w b h

def pairBundle (N : ℕ) (δ : ℝ) (b : Bool) (h a : ℝ) : ℝ :=
  ∑ s ∈ bands N, (s:ℝ)^2 * ∑ v ∈ roughAt N s, oddEuler v/(v:ℝ) *
    ∑ w ∈ smoothAt N s δ, oddEuler w/(w:ℝ) *
      ∑ p ∈ primesAt N s, oddEuler p/(p:ℝ) * pairCharge N v w p b h a

end
end NianAffineMove
