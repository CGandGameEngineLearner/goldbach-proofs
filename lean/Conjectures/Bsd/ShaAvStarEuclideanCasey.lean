import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanCasey : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (t12 t13 t14 t23 t24 t34 : ℝ) (q r : E), t13 * t24 = t12 * t34 + t14 * t23 → dist q r = t13 → t13 * t24 - t12 * t34 = t14 * t23 ∧ t13 * t24 - t14 * t23 = t12 * t34 ∧ p.d q r = t13) := by
  intro E _ _ p hd t12 t13 t14 t23 t24 t34 q r hcasey hdist
  exact ⟨by linarith, by linarith, by simp only [hd]; exact hdist⟩
