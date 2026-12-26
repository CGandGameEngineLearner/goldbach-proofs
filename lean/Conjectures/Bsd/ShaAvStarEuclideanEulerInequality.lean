import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanEulerInequality : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E) (x y z : ℝ), 0 < x → 0 < y → 0 < z → dist a b = x + y → dist b c = y + z → dist c a = z + x → 8 * x * y * z ≤ dist a b * dist b c * dist c a ∧ 8 * x * y * z ≤ p.d a b * p.d b c * p.d c a ∧ (x = y → y = z → dist a b * dist b c * dist c a = 8 * x * y * z)) := by
  intro E _ _ p hd a b c x y z hx hy hz hab hbc hca
  have key : 8 * x * y * z ≤ (x + y) * (y + z) * (z + x) := by
    nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)),
      mul_nonneg hy.le (sq_nonneg (z - x)),
      mul_nonneg hz.le (sq_nonneg (x - y))]
  refine ⟨by rw [hab, hbc, hca]; exact key, ?_, ?_⟩
  · simp only [hd]; rw [hab, hbc, hca]; exact key
  · intro hxy hyz
    rw [hab, hbc, hca, hxy, hyz]; ring
