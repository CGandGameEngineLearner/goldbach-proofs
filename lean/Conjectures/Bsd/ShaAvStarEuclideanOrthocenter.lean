import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanOrthocenter : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), ‖a‖ = ‖b‖ → ‖b‖ = ‖c‖ → (@Inner.inner ℝ E _ (b + c) (b - c)) = 0 ∧ (@Inner.inner ℝ E _ (a + c) (c - a)) = 0 ∧ dist (a + b + c) a = ‖b + c‖ ∧ p.d (a + b + c) a = ‖b + c‖) := by
  intro E _ _ p hd a b c hab hbc
  have h1 : ‖b‖ ^ 2 = ‖c‖ ^ 2 := by rw [hbc]
  have h2 : ‖c‖ ^ 2 = ‖a‖ ^ 2 := by rw [← hbc, hab]
  have hi1 : (@Inner.inner ℝ E _ (b + c) (b - c)) = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm c b]
    linarith [h1]
  have hi2 : (@Inner.inner ℝ E _ (a + c) (c - a)) = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm c a]
    linarith [h2]
  have hdist : dist (a + b + c) a = ‖b + c‖ := by
    rw [dist_eq_norm]
    have h : a + b + c - a = b + c := by module
    rw [h]
  exact ⟨hi1, hi2, hdist, by simp only [hd]; exact hdist⟩
