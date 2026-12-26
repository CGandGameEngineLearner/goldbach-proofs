import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanGallatly : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b x u : ℝ) (q r : E), x = a + b → u = a ^ 2 - a * b + b ^ 2 → dist q r = x → x * u = a ^ 3 + b ^ 3 ∧ x ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 ∧ p.d q r = a + b) := by
  intro E _ _ p hd a b x u q r hx hu hdist
  refine ⟨by rw [hx, hu]; ring, by rw [hx]; ring, ?_⟩
  simp only [hd]; rw [hdist, hx]
