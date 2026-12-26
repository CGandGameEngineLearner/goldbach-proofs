import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelCompoundPoissonApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {N : ℕ} {q m v : ℕ → ℝ} {μ σ2 : ℝ}, (∀ n, m n = (n : ℝ) * μ) → (∀ n, v n = (n : ℝ) * σ2) → (∑ n ∈ Finset.range N, q n * m n) = μ * ∑ n ∈ Finset.range N, q n * (n : ℝ) ∧ (∑ n ∈ Finset.range N, q n * (v n + m n ^ 2)) = σ2 * (∑ n ∈ Finset.range N, q n * (n : ℝ)) + μ ^ 2 * ∑ n ∈ Finset.range N, q n * (n : ℝ) ^ 2) ∧ (∀ {N : ℕ} {q m v : ℕ → ℝ} {μ σ2 : ℝ}, (∀ n, m n = (n : ℝ) * μ) → (∀ n, v n = (n : ℝ) * σ2) → (∑ n ∈ Finset.range N, q n * (v n + m n ^ 2)) - (∑ n ∈ Finset.range N, q n * m n) ^ 2 = σ2 * (∑ n ∈ Finset.range N, q n * (n : ℝ)) + μ ^ 2 * ((∑ n ∈ Finset.range N, q n * (n : ℝ) ^ 2) - (∑ n ∈ Finset.range N, q n * (n : ℝ)) ^ 2)) ∧ (∀ {N : ℕ} {q m v : ℕ → ℝ} {μ σ2 lam : ℝ}, (∀ n, m n = (n : ℝ) * μ) → (∀ n, v n = (n : ℝ) * σ2) → (∑ n ∈ Finset.range N, q n * (n : ℝ)) = lam → (∑ n ∈ Finset.range N, q n * (n : ℝ) ^ 2) = lam + lam ^ 2 → (∑ n ∈ Finset.range N, q n * m n) = lam * μ ∧ (∑ n ∈ Finset.range N, q n * (v n + m n ^ 2)) - (∑ n ∈ Finset.range N, q n * m n) ^ 2 = lam * (σ2 + μ ^ 2) ∧ (∑ n ∈ Finset.range N, q n * (v n + m n ^ 2)) - (∑ n ∈ Finset.range N, q n * m n) = lam * (σ2 + μ ^ 2) + lam ^ 2 * μ ^ 2 - lam * μ) ∧ (∀ {N M : ℕ} {q a : ℕ → ℝ}, (∀ n, 0 ≤ q n) → (∀ k, 0 ≤ a k) → (∑ n ∈ Finset.range N, q n) = 1 → (∑ k ∈ Finset.range M, a k) = 1 → ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → 0 ≤ ∑ k ∈ Finset.range M, a k * z ^ k ∧ (∑ k ∈ Finset.range M, a k * z ^ k) ≤ 1 ∧ 0 ≤ ∑ n ∈ Finset.range N, q n * (∑ k ∈ Finset.range M, a k * z ^ k) ^ n ∧ (∑ n ∈ Finset.range N, q n * (∑ k ∈ Finset.range M, a k * z ^ k) ^ n) ≤ 1) ∧ (∀ {N M : ℕ} {q a : ℕ → ℝ}, (∑ n ∈ Finset.range N, q n) = 1 → (∑ k ∈ Finset.range M, a k) = 1 → (∑ n ∈ Finset.range N, q n * (∑ k ∈ Finset.range M, a k * (1 : ℝ) ^ k) ^ n) = 1 ∧ (∑ k ∈ Finset.range M, a k * (1 : ℝ) ^ k) = 1))) := by
  intro R _ _ α β _ _
  have moments (N : ℕ) (q m v : ℕ → ℝ) (μ σ : ℝ)
      (hm : ∀ n, m n = n * μ) (hv : ∀ n, v n = n * σ) :
      (∑ n ∈ Finset.range N, q n * m n) = μ * ∑ n ∈ Finset.range N, q n * n ∧
      (∑ n ∈ Finset.range N, q n * (v n + m n ^ 2)) = σ * (∑ n ∈ Finset.range N, q n * n) +
        μ ^ 2 * ∑ n ∈ Finset.range N, q n * (n:ℝ)^2 := by
    constructor
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hm]; ring
    · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hm,hv]; ring
  have bound (N : ℕ) (p : ℕ → ℝ) (g : ∀ n, 0 ≤ p n) (e : ∑ n ∈ Finset.range N, p n = 1)
      (z : ℝ) (u : 0 ≤ z) (v : z ≤ 1) :
      0 ≤ ∑ n ∈ Finset.range N, p n * z^n ∧ (∑ n ∈ Finset.range N, p n * z^n) ≤ 1 :=
    ⟨Finset.sum_nonneg fun i _ => mul_nonneg (g i) (pow_nonneg u _),
     (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (g i) (pow_le_one₀ u v)).trans_eq e⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro N q m v μ σ
    exact moments N q m v μ σ
  · intro N q m v μ σ a b
    obtain ⟨e,f⟩ := moments N q m v μ σ a b
    rw [e,f]
    ring
  · intro N q m v μ σ l a b c d
    obtain ⟨e,f⟩ := moments N q m v μ σ a b
    rw [e,f,c,d]
    exact ⟨by ring, by ring, by ring⟩
  · intro N M q a nq na eq ea z h k
    obtain ⟨u,v⟩ := bound M a na ea z h k
    exact ⟨u,v,bound N q nq eq _ u v⟩
  · intro N M q a eq ea
    simp [ea,eq]
