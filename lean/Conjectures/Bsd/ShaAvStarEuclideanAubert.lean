import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanAubert : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d x y z w : ℝ) (q r : E), x = a / 2 → y = b / 2 → z = c / 2 → w = d / 2 → dist q r = x + y + z + w → x + y + z + w = (a + b + c + d) / 2 ∧ 2 * (x + y + z + w) = a + b + c + d ∧ p.d q r = (a + b + c + d) / 2) := by
  intro E _ _ p hd a b c d x y z w q r hx hy hz hw hdist
  refine ⟨by rw [hx, hy, hz, hw]; ring, by rw [hx, hy, hz, hw]; ring, ?_⟩
  simp only [hd]; rw [hdist, hx, hy, hz, hw]; ring
