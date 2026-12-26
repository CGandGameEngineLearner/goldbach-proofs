import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanOrthic : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c x : ℝ) (q r : E), x = b ^ 2 + c ^ 2 - a ^ 2 → dist q r = x → x + a ^ 2 = b ^ 2 + c ^ 2 ∧ x - b ^ 2 = c ^ 2 - a ^ 2 ∧ p.d q r = b ^ 2 + c ^ 2 - a ^ 2) := by
  intro E _ _ p hd a b c x q r hx hdist
  refine ⟨by rw [hx]; ring, by rw [hx]; ring, ?_⟩
  simp only [hd]; rw [hdist, hx]
