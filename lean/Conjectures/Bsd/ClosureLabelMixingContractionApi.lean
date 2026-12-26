import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelMixingContractionApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {θ : ℝ} {d : ℕ → ℝ}, 0 ≤ θ → 0 ≤ d 0 → (∀ n, d (n + 1) ≤ θ * d n) → (∀ n, 0 ≤ d n) → ∀ n : ℕ, d n ≤ θ ^ n * d 0 ∧ (θ ≤ 1 → d n ≤ d 0)) ∧ (∀ {θ : ℝ} {q : ℕ → ℝ}, q 0 = 1 → (∀ n, q (n + 1) = θ * q n) → ∀ n : ℕ, q n = θ ^ n ∧ (∑ k ∈ Finset.range n, q k) = ∑ k ∈ Finset.range n, θ ^ k) ∧ (∀ {θ ε : ℝ} {d : ℕ → ℝ}, 0 ≤ θ → θ ≤ 1 → 0 ≤ d 0 → (∀ n, d (n + 1) ≤ θ * d n) → (∀ n, 0 ≤ d n) → ∀ n : ℕ, θ ^ n * d 0 ≤ ε → d n ≤ ε))) := by
  intro R _ _ α β _ _
  have bound {θ : ℝ} {d : ℕ → ℝ} (h : 0 ≤ θ)
      (s : ∀ n, d (n+1) ≤ θ * d n) (n : ℕ) : d n ≤ θ^n * d 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (s n).trans (mul_le_mul_of_nonneg_left ih h)
  refine ⟨?_,?_,?_⟩
  · intro θ d h hd s _ n
    exact ⟨bound h s n,fun t => (bound h s n).trans
      (mul_le_of_le_one_left hd (pow_le_one₀ h t))⟩
  · intro θ q h s n
    have eq (k : ℕ) : q k = θ^k := by
      induction k with
      | zero => simpa using h
      | succ k ih => rw [s,ih,pow_succ']
    exact ⟨eq n,Finset.sum_congr rfl fun k _ => eq k⟩
  intro θ ε d h _ _ s _ n u
  exact (bound h s n).trans u
