import Mathlib

theorem Conjectures.GeneralizedRamanujan.RayWindow : (by
  classical
  exact ∀ (X : Type) (p : ℕ → X) (w : X → ℝ) (a b r : ℝ) (k : ℕ), 0 < a → a ≤ b → 0 < r → r < 1 → b*r^k < a → (∀ n, a*r^n ≤ w (p n) ∧ w (p n) ≤ b*r^n) → ∀ i j, p i=p j → j < i+k) := by
  classical
  intro X p w a b r k ha hab hr hr1 hbr hw i j hpij
  by_contra hnot
  have hle : i + k ≤ j := Nat.le_of_not_gt hnot
  have hmain : a * r ^ i ≤ b * r ^ j := by
    calc
      a * r ^ i ≤ w (p i) := (hw i).1
      _ = w (p j) := by rw [hpij]
      _ ≤ b * r ^ j := (hw j).2
  have hrpow : r ^ j ≤ r ^ (i + k) := pow_le_pow_of_le_one hr.le hr1.le hle
  have hb_nonneg : 0 ≤ b := le_trans ha.le hab
  have hbpow : b * r ^ j ≤ b * r ^ (i + k) :=
    mul_le_mul_of_nonneg_left hrpow hb_nonneg
  have hmain2 : a * r ^ i ≤ b * r ^ (i + k) := hmain.trans hbpow
  have hrewrite : b * r ^ (i + k) = (b * r ^ k) * r ^ i := by
    rw [pow_add]
    ring
  rw [hrewrite] at hmain2
  have hle_brk : a ≤ b * r ^ k :=
    le_of_mul_le_mul_right hmain2 (pow_pos hr i)
  linarith
