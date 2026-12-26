import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanVanSchooten : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z a : ℝ) (q r : E), x = y + z → a ^ 2 = y ^ 2 + z ^ 2 + y * z → dist q r = x → x ^ 2 = y ^ 2 + z ^ 2 + 2 * y * z ∧ a ^ 2 = x ^ 2 - y * z ∧ p.d q r = y + z) := by
  intro E _ _ p hd x y z a q r hx ha hdist
  have hx2 : x ^ 2 = y ^ 2 + z ^ 2 + 2 * y * z := by rw [hx]; ring
  refine ⟨hx2, by linarith, ?_⟩
  simp only [hd]; rw [hdist, hx]
