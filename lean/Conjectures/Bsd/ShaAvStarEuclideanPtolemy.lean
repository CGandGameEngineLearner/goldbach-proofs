import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanPtolemy : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a u v : E), ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 → ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 → dist a (a + u + v) * dist (a + u) (a + v) = dist a (a + u) * dist (a + u + v) (a + v) + dist (a + u) (a + u + v) * dist (a + v) a ∧ dist a (a + u + v) = dist (a + u) (a + v) ∧ dist a (a + u + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧ p.d a (a + u + v) = dist (a + u) (a + v)) := by
  intro E _ _ p hd a u v hpyth1 hpyth2
  have hdiag1 : dist a (a + u + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [dist_eq_norm, show a - (a + u + v) = -(u + v) by abel, norm_neg]
    exact hpyth1
  have hdiag2 : dist (a + u) (a + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [dist_eq_norm, show (a + u) - (a + v) = u - v by abel]
    exact hpyth2
  have hdeq : dist a (a + u + v) = dist (a + u) (a + v) := by
    have hsq : dist a (a + u + v) ^ 2 = dist (a + u) (a + v) ^ 2 := by
      rw [hdiag1, hdiag2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · have hx : (0 : ℝ) ≤ dist a (a + u + v) := dist_nonneg
      have hy : (0 : ℝ) ≤ dist (a + u) (a + v) := dist_nonneg
      linarith
  have hs1 : dist a (a + u) = ‖u‖ := by
    rw [dist_eq_norm, show a - (a + u) = -u by abel, norm_neg]
  have hs2 : dist (a + u + v) (a + v) = ‖u‖ := by
    rw [dist_eq_norm, show (a + u + v) - (a + v) = u by abel]
  have hs3 : dist (a + u) (a + u + v) = ‖v‖ := by
    rw [dist_eq_norm, show (a + u) - (a + u + v) = -v by abel, norm_neg]
  have hs4 : dist (a + v) a = ‖v‖ := by
    rw [dist_eq_norm, show (a + v) - a = v by abel]
  refine ⟨?_, hdeq, hdiag1, by simp only [hd]; exact hdeq⟩
  rw [hdeq, ← pow_two, hdiag2, hs1, hs2, hs3, hs4]; ring
