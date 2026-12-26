import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanWeitzenbock : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a u v : E), ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 → 4 * Real.sqrt 3 * (‖u‖ * ‖v‖ / 2) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 + dist (a + u) (a + v) ^ 2 ∧ 4 * Real.sqrt 3 * (‖u‖ * ‖v‖ / 2) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 + (p.d (a + u) (a + v)) ^ 2 ∧ ‖u‖ ^ 2 + ‖v‖ ^ 2 + dist (a + u) (a + v) ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2))) := by
  intro E _ _ p h a u v hr
  rw [h,dist_eq_norm,add_sub_add_left_eq_sub,hr]
  have hs : Real.sqrt 3 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have b := mul_le_mul_of_nonneg_right hs (show 0 ≤ ‖u‖ * ‖v‖ by positivity)
  have hsq := sq_nonneg (‖u‖ - ‖v‖)
  exact ⟨by linarith, by linarith, by ring⟩
