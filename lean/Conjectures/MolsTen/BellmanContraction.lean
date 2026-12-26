import Mathlib

theorem Conjectures.MolsTen.BellmanContraction : ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty A] (r : S → A → ℝ) (P : S → A → S → ℝ) (γ D : ℝ) (f g : S → ℝ), 0 ≤ γ → (∀ s a t, 0 ≤ P s a t) → (∀ s a, ∑ t, P s a t = 1) → (∀ t, |f t - g t| ≤ D) → ∀ s, |(Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * f t)) - (Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * g t))| ≤ γ * D := by
  intro S A _ _ _ r P γ D f g hγ hPnn hPsum hfg s
  have hD : 0 ≤ D := le_trans (abs_nonneg (f s - g s)) (hfg s)
  have hkey : ∀ (u v : S → ℝ), (∀ t, u t ≤ v t + D) →
      (Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * u t))
        ≤ (Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * v t)) + γ * D := by
    intro u v huv
    apply Finset.sup'_le
    intro a _
    have hsum_le : ∑ t, P s a t * u t ≤ ∑ t, P s a t * v t + D := by
      calc ∑ t, P s a t * u t ≤ ∑ t, P s a t * (v t + D) := by
            apply Finset.sum_le_sum
            intro t _
            exact mul_le_mul_of_nonneg_left (huv t) (hPnn s a t)
        _ = (∑ t, P s a t * v t) + (∑ t, P s a t * D) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro t _
            ring
        _ = ∑ t, P s a t * v t + D := by
            rw [← Finset.sum_mul, hPsum s a, one_mul]
    have hle_sup : r s a + γ * ∑ t, P s a t * v t
        ≤ Finset.univ.sup' Finset.univ_nonempty (fun a => r s a + γ * ∑ t, P s a t * v t) :=
      Finset.le_sup' (fun a => r s a + γ * ∑ t, P s a t * v t) (Finset.mem_univ a)
    have hγmul : γ * (∑ t, P s a t * u t) ≤ γ * (∑ t, P s a t * v t) + γ * D := by
      have h := mul_le_mul_of_nonneg_left hsum_le hγ
      rw [mul_add] at h
      exact h
    linarith [hle_sup, hγmul]
  have h1 := hkey f g (fun t => by
    have h := abs_le.mp (hfg t)
    linarith [h.2])
  have h2 := hkey g f (fun t => by
    have h := abs_le.mp (hfg t)
    linarith [h.1])
  rw [abs_le]
  constructor <;> linarith [h1, h2]
