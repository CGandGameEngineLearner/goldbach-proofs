import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.RoughDoubleLiouvilleParityAnnihilationAndL2Norm : (by
  classical
  exact
    (∀ (N : ℕ) (lam : ℕ → ℤ) (g : ℕ → ℝ),
      1 ≤ N → (∀ n, lam n = 1 ∨ lam n = -1) → (∀ n, 0 ≤ g n) →
      let w : ℕ → ℝ := fun n => if lam n = -1 ∧ lam (2 * N - n) = 1 then g n else 0
      (∀ n, 0 ≤ w n) ∧
      ∑ n ∈ Finset.Icc 1 (2 * N - 1), w n * w (2 * N - n) = 0) ∧
    (∀ (N s : ℕ) (lam : ℕ → ℤ) (g : ℕ → ℝ),
      1 ≤ N → s < 2 * N →
      (∀ n, lam n = 1 ∨ lam n = -1) →
      (∀ n, 0 ≤ g n) →
      (∀ n, g n ≠ 0 → lam n = -1) →
      let nu : ℕ → ℝ := fun n => g n * (1 + (lam (2 * N - n) : ℝ))
      let I : Finset ℕ := Finset.Icc 1 (2 * N - s - 1)
      (∀ n, 0 ≤ nu n) ∧
      (∑ n ∈ I, nu n * nu (2 * N - s - n)) =
        (∑ n ∈ I, g n * g (2 * N - s - n)) +
        2 * (∑ n ∈ I, g n * g (2 * N - s - n) * (lam (2 * N - n) : ℝ)) +
        (∑ n ∈ I, g n * g (2 * N - s - n) * (lam (2 * N - n) : ℝ) * (lam (n + s) : ℝ)) ∧
      (s = 0 → ∑ n ∈ I, nu n * nu (2 * N - n) = 0) ∧
      (∀ n ∈ Finset.Icc 1 (2 * N - 1), lam (2 * N - n) = 1 → nu n = 2 * g n)) ∧
    (∀ (P R : Finset ℕ) (w : ℕ → ℝ) (c : ℝ),
      1 ≤ P.card → P.card < R.card → 0 < c →
      ((∑ p ∈ P, w p) ^ 2) / (P.card : ℝ) ≤ ∑ p ∈ P, (w p) ^ 2 ∧
      let cR : ℝ := c * (P.card : ℝ) / (R.card : ℝ)
      (∑ _n ∈ R, cR) = (∑ _p ∈ P, c) ∧
      0 < cR ∧ cR < c ∧
      (∑ _n ∈ R, cR ^ 2) = ((P.card : ℝ) / (R.card : ℝ)) * (∑ _p ∈ P, c ^ 2) ∧
      (∑ _n ∈ R, cR ^ 2) < (∑ _p ∈ P, c ^ 2))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro N l g _ _ hg w
    constructor
    · intro n
      unfold w
      split <;> simp [hg]
    · apply Finset.sum_eq_zero
      intro n _
      unfold w
      split_ifs with h k <;> simp
      omega
  · intro N s l g _ hs hl hg he nu I
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      apply mul_nonneg (hg n)
      rcases hl (2 * N - n) with h|h <;> rw [h] <;> norm_num
    · let F := fun n => g n * g (2*N-s-n) * (l (2*N-n) : ℝ)
      have eq : (∑ n ∈ I, F (2*N-s-n)) = ∑ n ∈ I, F n := by
        refine Finset.sum_bij' (fun n _ => 2*N-s-n) (fun n _ => 2*N-s-n) ?_ ?_ ?_ ?_ ?_
        all_goals intro n h; simp only [I, Finset.mem_Icc] at h
        all_goals try simp only [I, Finset.mem_Icc]
        all_goals first | rfl | omega
      rw [show (2:ℝ) * ∑ n ∈ I, g n * g (2*N-s-n) * (l (2*N-n) : ℝ) =
          (∑ n ∈ I, F n) + ∑ n ∈ I, F (2*N-s-n) by rw [eq,two_mul]]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [I, Finset.mem_Icc] at hn
      dsimp [nu,F]
      rw [show 2*N-s-(2*N-s-n)=n by omega, show 2*N-(2*N-s-n)=n+s by omega]
      ring
    · intro h
      apply Finset.sum_eq_zero
      intro n _
      by_cases hz : g (2*N-n) = 0
      · simp [nu,hz]
      · simp [nu, he _ hz]
    · intro n _ h
      simp [nu,h]
      <;> ring
  · intro P R w c hp hr hc
    have hp' : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
    have hpr : (P.card : ℝ) < R.card := by exact_mod_cast hr
    have hr' := hp'.trans hpr
    constructor
    · rw [div_le_iff₀ hp', mul_comm (∑ p ∈ P, (w p) ^ 2)]
      exact sq_sum_le_card_mul_sum_sq (s := P) (f := w)
    dsimp only
    simp only [Finset.sum_const, nsmul_eq_mul]
    have he : (R.card : ℝ) * (c * P.card / R.card) ^ 2 =
        (P.card : ℝ) / R.card * ((P.card : ℝ) * c ^ 2) := by
      field_simp
      <;> ring
    refine ⟨?_, by positivity, ?_, he, ?_⟩
    · field_simp
      <;> ring
    · exact (div_lt_iff₀ hr').mpr (mul_lt_mul_of_pos_left hpr hc)
    · rw [he]
      exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one hr').mpr hpr)
