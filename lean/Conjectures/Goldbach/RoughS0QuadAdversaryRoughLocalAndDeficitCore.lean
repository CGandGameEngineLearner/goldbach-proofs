import Mathlib

theorem partQuad1 : (∀ (N Y : ℕ) (Lam lam RY : ℕ → ℝ),
      (∀ n, 0 ≤ Lam n) →
      (∀ n, (lam n) ^ 2 = 1) →
      (∀ n, RY n = 0 ∨ RY n = 1) →
      (∀ p, p.Prime → lam p = -1) →
      (∀ p, p.Prime → Y < p → RY p = 1) →
      let LamTilde : ℕ → ℝ := fun n => (1 + RY (2 * N - n) * lam (2 * N - n)) * Lam n
      (∀ n, 0 ≤ LamTilde n ∧ LamTilde n ≤ 2 * Lam n) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → Y < q → p + q = 2 * N → LamTilde p = 0) ∧
      (∀ n, RY (2 * N - n) = 0 → LamTilde n = Lam n) ∧
      (∀ n, RY (2 * N - n) = 1 → LamTilde n * lam (2 * N - n) = Lam n * lam (2 * N - n) + Lam n) ∧
      (∀ (f : ℕ → ℝ), (∀ n, |f n| ≤ 1) →
        |∑ n ∈ Finset.range (2 * N), (LamTilde n - Lam n) * f n| ≤
          ∑ n ∈ Finset.range (2 * N), RY (2 * N - n) * Lam n)) := by

  intro N Y Lam lam RY hL hl hR hlp hRp
  dsimp only
  have hsign (n : ℕ) : lam n = 1 ∨ lam n = -1 := by
    have h : (lam n - 1) * (lam n + 1) = 0 := by nlinarith [hl n]
    rcases mul_eq_zero.mp h with h|h
    · left; linarith
    · right; linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n
    rcases hR (2*N-n) with h|h <;> rcases hsign (2*N-n) with h'|h' <;>
      rw [h,h'] <;> constructor <;> linarith [hL n]
  · intro p q _ hq hy he
    rw [show 2*N-p = q by omega,hRp q hq hy,hlp q hq]
    ring
  · intro n h
    rw [h]
    ring
  · intro n h
    rw [h]
    linear_combination Lam n * hl (2*N-n)
  · intro f hf
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro n _
    rw [show (1 + RY (2*N-n) * lam (2*N-n)) * Lam n - Lam n =
      RY (2*N-n) * lam (2*N-n) * Lam n by ring]
    have hr : 0 ≤ RY (2*N-n) := by rcases hR (2*N-n) with h|h <;> linarith
    have ha : |lam (2*N-n)| = 1 := by rcases hsign (2*N-n) with h|h <;> simp [h]
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hr,ha,abs_of_nonneg (hL n),mul_one]
    exact mul_le_of_le_one_right (mul_nonneg hr (hL n)) (hf n)

theorem partQuad2 : (∀ (N : ℕ) (Lam : ℕ → ℝ),
      (∀ n, 0 ≤ Lam n) →
      let LamDel : ℕ → ℝ := fun n => if (2 * N - n).Prime then 0 else Lam n
      (∀ n, 0 ≤ LamDel n ∧ LamDel n ≤ Lam n) ∧
      (∑ n ∈ Finset.range (2 * N), (Lam n - LamDel n) =
        ∑ n ∈ (Finset.range (2 * N)).filter (fun n => (2 * N - n).Prime), Lam n)) := by
  intro N Lam h
  dsimp only
  constructor
  · intro n
    split <;> simp [h n]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split <;> simp

theorem Conjectures.Goldbach.RoughS0QuadAdversaryRoughLocalAndDeficitCore : (by
  classical
  exact
    (∀ (N Y : ℕ) (Lam lam RY : ℕ → ℝ),
      (∀ n, 0 ≤ Lam n) →
      (∀ n, (lam n) ^ 2 = 1) →
      (∀ n, RY n = 0 ∨ RY n = 1) →
      (∀ p, p.Prime → lam p = -1) →
      (∀ p, p.Prime → Y < p → RY p = 1) →
      let LamTilde : ℕ → ℝ := fun n => (1 + RY (2 * N - n) * lam (2 * N - n)) * Lam n
      (∀ n, 0 ≤ LamTilde n ∧ LamTilde n ≤ 2 * Lam n) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → Y < q → p + q = 2 * N → LamTilde p = 0) ∧
      (∀ n, RY (2 * N - n) = 0 → LamTilde n = Lam n) ∧
      (∀ n, RY (2 * N - n) = 1 → LamTilde n * lam (2 * N - n) = Lam n * lam (2 * N - n) + Lam n) ∧
      (∀ (f : ℕ → ℝ), (∀ n, |f n| ≤ 1) →
        |∑ n ∈ Finset.range (2 * N), (LamTilde n - Lam n) * f n| ≤
          ∑ n ∈ Finset.range (2 * N), RY (2 * N - n) * Lam n)) ∧
    (∀ (N : ℕ) (Lam : ℕ → ℝ),
      (∀ n, 0 ≤ Lam n) →
      let LamDel : ℕ → ℝ := fun n => if (2 * N - n).Prime then 0 else Lam n
      (∀ n, 0 ≤ LamDel n ∧ LamDel n ≤ Lam n) ∧
      (∑ n ∈ Finset.range (2 * N), (Lam n - LamDel n) =
        ∑ n ∈ (Finset.range (2 * N)).filter (fun n => (2 * N - n).Prime), Lam n))) := by
  exact ⟨partQuad1, partQuad2⟩
