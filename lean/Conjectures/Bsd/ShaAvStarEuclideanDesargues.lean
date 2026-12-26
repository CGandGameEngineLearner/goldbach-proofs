import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanDesargues : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : ℝ) (q r : E), 0 < b → 0 < d → a / b = c / d → dist q r = a → a * d = c * b ∧ a / b + c / d = 2 * (a / b) ∧ p.d q r = a) := by
  intro E _ _ p hd a b c d q r hb hdpos hratio hdist
  refine ⟨(div_eq_div_iff (ne_of_gt hb) (ne_of_gt hdpos)).mp hratio,
    by rw [← hratio]; ring, ?_⟩
  simp only [hd]; exact hdist
