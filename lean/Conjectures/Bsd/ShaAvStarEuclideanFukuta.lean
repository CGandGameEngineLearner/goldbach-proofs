import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanFukuta : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b x y : ℝ) (q r : E), x = a ^ 2 + b ^ 2 → y = a ^ 2 - b ^ 2 → dist q r = x → x + y = 2 * a ^ 2 ∧ x - y = 2 * b ^ 2 ∧ x * y = a ^ 4 - b ^ 4 ∧ p.d q r = a ^ 2 + b ^ 2) := by
  intro E _ _ p hd a b x y q r hx hy hdist
  refine ⟨by rw [hx, hy]; ring, by rw [hx, hy]; ring, by rw [hx, hy]; ring, ?_⟩
  simp only [hd]; rw [hdist, hx]
