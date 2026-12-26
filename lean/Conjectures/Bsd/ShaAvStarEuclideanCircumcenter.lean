import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanCircumcenter : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b : E), dist o a = dist o b → (@Inner.inner ℝ E _ (a - b) (a + b - (2 : ℝ) • o)) = 0 ∧ dist ((2 : ℝ)⁻¹ • (a + b)) a = dist ((2 : ℝ)⁻¹ • (a + b)) b ∧ p.d o a = p.d o b) := by
  intro E _ _ p hd o a b hdist
  have hnorm : ‖a - o‖ = ‖b - o‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm a o, dist_comm b o]
    exact hdist
  have hsq : ‖a - o‖ ^ 2 = ‖b - o‖ ^ 2 := by rw [hnorm]
  have hi : (@Inner.inner ℝ E _ (a - b) (a + b - (2 : ℝ) • o)) = 0 := by
    have e1 : a - b = (a - o) - (b - o) := by module
    have e2 : a + b - (2 : ℝ) • o = (a - o) + (b - o) := by module
    rw [e1, e2, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (b - o) (a - o)]
    linarith [hsq]
  have hmid : dist ((2 : ℝ)⁻¹ • (a + b)) a =
      dist ((2 : ℝ)⁻¹ • (a + b)) b := by
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : (2 : ℝ)⁻¹ • (a + b) - a = (2 : ℝ)⁻¹ • (b - a) := by module
    have e2 : (2 : ℝ)⁻¹ • (a + b) - b = (2 : ℝ)⁻¹ • (a - b) := by module
    rw [e1, e2, norm_smul, norm_smul]
    have h : b - a = -(a - b) := by module
    rw [h, norm_neg]
  exact ⟨hi, hmid, by simp only [hd]; exact hdist⟩
