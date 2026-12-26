import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanFord : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : ℝ) (q r : E), 0 < c → 0 < d → (a * d - b * c) ^ 2 = 1 → dist q r = Real.sqrt ((a / c - b / d) ^ 2 + (1 / (2 * c ^ 2) - 1 / (2 * d ^ 2)) ^ 2) → dist q r = 1 / (2 * c ^ 2) + 1 / (2 * d ^ 2) ∧ p.d q r = 1 / (2 * c ^ 2) + 1 / (2 * d ^ 2))) := by
  intro E _ _ p h a b c d q r hc hd det he
  rw [h,he,and_self]
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
  field_simp
  ring_nf
  <;> grind
