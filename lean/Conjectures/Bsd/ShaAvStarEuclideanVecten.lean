import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanVecten : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d x : ℝ) (q r : E), x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 → dist q r = x → x - (a ^ 2 + b ^ 2) = c ^ 2 + d ^ 2 ∧ x - (c ^ 2 + d ^ 2) = a ^ 2 + b ^ 2 ∧ p.d q r = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  intro E _ _ p hd a b c d x q r hx hdist
  refine ⟨by rw [hx]; ring, by rw [hx]; ring, ?_⟩
  simp only [hd]; rw [hdist, hx]
