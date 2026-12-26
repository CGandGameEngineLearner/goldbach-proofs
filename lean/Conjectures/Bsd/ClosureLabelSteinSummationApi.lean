import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelSteinSummationApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {lam : ℝ} {a f : ℕ → ℝ}, (∀ k : ℕ, ((k : ℝ) + 1) * a (k + 1) = lam * a k) → ∀ N : ℕ, (∑ k ∈ Finset.range N, a k * (lam * f (k + 1) - (k : ℝ) * f k)) = if N = 0 then 0 else lam * a (N - 1) * f N) ∧ (∀ {lam : ℝ} {a f : ℕ → ℝ}, (∀ k : ℕ, ((k : ℝ) + 1) * a (k + 1) = lam * a k) → 0 ≤ lam → (∀ k, 0 ≤ a k) → (∀ k, |f k| ≤ 1) → ∀ N : ℕ, 0 < N → |(∑ k ∈ Finset.range N, a k * (lam * f (k + 1) - (k : ℝ) * f k))| ≤ lam * a (N - 1)) ∧ (∀ [Fintype α] {p s f : α → ℝ}, (∀ i, s i * p i = 0) → (∑ i, p i * s i * f i) = 0) ∧ (∀ {μ σ2 a b : ℝ}, a * μ + b = a * μ + b ∧ (a * (μ + σ2) + b) - (a * μ + b) = a * σ2))) := by
  intro R _ _ α β _ _
  have telesc {l : ℝ} {a f : ℕ → ℝ} (h : ∀ k : ℕ, ((k:ℝ)+1)*a (k+1) = l*a k)
      (N : ℕ) : (∑ k ∈ Finset.range N, a k * (l * f (k+1) - (k:ℝ)*f k)) =
      if N = 0 then 0 else l * a (N-1) * f N := by
    have e : (∑ k ∈ Finset.range N, a k * (l * f (k+1) - (k:ℝ)*f k)) =
        (N:ℝ) * a N * f N := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih,Nat.cast_succ,h n]
        ring
    rw [e]
    cases N with
    | zero => simp
    | succ n => simp [h n]
  refine ⟨fun h N => telesc h N,?_,?_,?_⟩
  · intro l a f h hl ha hf N hn
    rw [telesc h,ite_eq_right hn.ne',abs_mul,abs_of_nonneg (mul_nonneg hl (ha _))]
    exact mul_le_of_le_one_right (mul_nonneg hl (ha _)) (hf N)
  · intro _ p s f hs
    exact Finset.sum_eq_zero fun i _ => by rw [mul_comm (p i),hs,zero_mul]
  intro μ v a b
  exact ⟨rfl,by ring⟩
