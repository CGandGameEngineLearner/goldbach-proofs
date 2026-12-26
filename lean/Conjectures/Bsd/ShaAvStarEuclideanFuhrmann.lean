import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanFuhrmann : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t d : ℝ) (q r : E), d ^ 2 = R ^ 2 - 2 * R * t → dist q r = d → d ^ 2 + 2 * R * t = R ^ 2 ∧ (R - t) ^ 2 = d ^ 2 + t ^ 2 ∧ p.d q r = d) := by
  intro E _ _ p hd R t d q r hd' hdist
  refine ⟨by linear_combination hd', by linear_combination -hd', ?_⟩
  simp only [hd]; exact hdist
