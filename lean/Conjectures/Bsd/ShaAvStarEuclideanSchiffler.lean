import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanSchiffler : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c u : ℝ) (q r : E), a ≠ 0 → b ≠ 0 → c ≠ 0 → u = 1 / a + 1 / b + 1 / c → dist q r = u → u = (a * b + b * c + c * a) / (a * b * c) ∧ u * (a * b * c) = a * b + b * c + c * a ∧ p.d q r = 1 / a + 1 / b + 1 / c) := by
  intro E _ _ p hd a b c u q r ha hb hc hu hdist
  have h1 : u = (a * b + b * c + c * a) / (a * b * c) := by rw [hu]; field_simp; ring
  refine ⟨h1, by rw [h1]; field_simp, ?_⟩
  simp only [hd]; rw [hdist, hu]
