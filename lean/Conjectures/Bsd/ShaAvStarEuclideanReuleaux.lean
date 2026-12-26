import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanReuleaux : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (w d : ℝ) (q r : E), d = Real.sqrt 3 * w / 2 → dist q r = d → d ^ 2 = 3 * w ^ 2 / 4 ∧ 2 * d = Real.sqrt 3 * w ∧ p.d q r = Real.sqrt 3 * w / 2) := by
  intro E _ _ p hd w d q r hd' hdist
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by rw [hd']; ring, by simp only [hd]; rw [hdist, hd']⟩
  rw [hd']
  linear_combination (w ^ 2 / 4) * h3
