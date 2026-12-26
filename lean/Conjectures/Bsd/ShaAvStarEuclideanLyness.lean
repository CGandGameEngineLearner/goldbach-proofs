import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanLyness : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : ℝ) (q r : E), y ≠ 0 → z = (1 + x) / y → dist q r = z → z * y = 1 + x ∧ (z * y) ^ 2 = 1 + 2 * x + x ^ 2 ∧ p.d q r = (1 + x) / y) := by
  intro E _ _ p hd x y z q r hy hz hdist
  have h1 : z * y = 1 + x := by rw [hz]; field_simp
  refine ⟨h1, by rw [h1]; ring, ?_⟩
  simp only [hd]; rw [hdist, hz]
