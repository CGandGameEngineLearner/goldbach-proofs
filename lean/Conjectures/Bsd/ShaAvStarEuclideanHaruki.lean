import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanHaruki : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d x y : ℝ) (q r : E), x = a * b → y = c * d → dist q r = x + y → x + y = a * b + c * d ∧ (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * x * y ∧ p.d q r = a * b + c * d) := by
  intro E _ _ p hd a b c d x y q r hx hy hdist
  refine ⟨by rw [hx, hy], by ring, ?_⟩
  simp only [hd]; rw [hdist, hx, hy]
