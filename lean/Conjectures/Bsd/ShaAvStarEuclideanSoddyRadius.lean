import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanSoddyRadius : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : ℝ) (q r : E), d = a + b + c + 2 * Real.sqrt (a * b + b * c + c * a) → dist q r = d → d - (a + b + c) = 2 * Real.sqrt (a * b + b * c + c * a) ∧ (d - (a + b + c)) / 2 = Real.sqrt (a * b + b * c + c * a) ∧ p.d q r = a + b + c + 2 * Real.sqrt (a * b + b * c + c * a)) := by
  intro E _ _ p hd a b c d q r hd' hdist
  refine ⟨by rw [hd']; ring, by rw [hd']; ring, by simp only [hd]; rw [hdist, hd']⟩
