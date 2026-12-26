import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanGerretsen : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s R t x : ℝ) (q r : E), x = s ^ 2 - 16 * R * t + 5 * t ^ 2 → dist q r = x → x + 16 * R * t = s ^ 2 + 5 * t ^ 2 ∧ x - 5 * t ^ 2 = s ^ 2 - 16 * R * t ∧ p.d q r = s ^ 2 - 16 * R * t + 5 * t ^ 2) := by
  intro E _ _ p hd s R t x q r hx hdist
  refine ⟨by rw [hx]; ring, by rw [hx]; ring, ?_⟩
  simp only [hd]; rw [hdist, hx]
