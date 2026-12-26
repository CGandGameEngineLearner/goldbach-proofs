import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanSoddy : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : ℝ) (q r : E), 0 ≤ x → 0 ≤ y → 0 ≤ z → dist q r = (x + y + z + 2 * Real.sqrt (x * y + y * z + z * x)) → (x + y + z + (x + y + z + 2 * Real.sqrt (x * y + y * z + z * x))) ^ 2 = 2 * (x ^ 2 + y ^ 2 + z ^ 2 + (x + y + z + 2 * Real.sqrt (x * y + y * z + z * x)) ^ 2) ∧ p.d q r = (x + y + z + 2 * Real.sqrt (x * y + y * z + z * x))) := by
  intro E _ _ p hd x y z q r hx hy hz hdist
  have ht : (Real.sqrt (x * y + y * z + z * x)) ^ 2 =
      x * y + y * z + z * x :=
    Real.sq_sqrt (by positivity)
  refine ⟨by linear_combination -4 * ht, by simp only [hd]; exact hdist⟩
