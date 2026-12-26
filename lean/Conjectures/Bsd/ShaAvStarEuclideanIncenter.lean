import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanIncenter : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b : E) (x y : ℝ), 0 < x → 0 < y → dist ((y / (x + y)) • a + (x / (x + y)) • b) a = x / (x + y) * dist a b ∧ dist ((y / (x + y)) • a + (x / (x + y)) • b) b = y / (x + y) * dist a b ∧ dist ((y / (x + y)) • a + (x / (x + y)) • b) a + dist ((y / (x + y)) • a + (x / (x + y)) • b) b = dist a b ∧ p.d ((y / (x + y)) • a + (x / (x + y)) • b) a = x / (x + y) * dist a b) := by
  intro E _ _ p hd a b x y hx hy
  have hs : x + y ≠ 0 := ne_of_gt (add_pos hx hy)
  have hba : ‖b - a‖ = dist a b := by rw [← dist_eq_norm, dist_comm]
  have hab : ‖a - b‖ = dist a b := by rw [← dist_eq_norm]
  have e1 : (y / (x + y)) • a + (x / (x + y)) • b - a =
      (x / (x + y)) • (b - a) := by
    have h : y / (x + y) = 1 - x / (x + y) := by field_simp; ring
    rw [h]; module
  have e2 : (y / (x + y)) • a + (x / (x + y)) • b - b =
      (y / (x + y)) • (a - b) := by
    have h : x / (x + y) = 1 - y / (x + y) := by field_simp; ring
    rw [h]; module
  have ha : dist ((y / (x + y)) • a + (x / (x + y)) • b) a =
      x / (x + y) * dist a b := by
    rw [dist_eq_norm, e1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hx (add_pos hx hy)), hba]
  have hb : dist ((y / (x + y)) • a + (x / (x + y)) • b) b =
      y / (x + y) * dist a b := by
    rw [dist_eq_norm, e2, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hy (add_pos hx hy)), hab]
  refine ⟨ha, hb, ?_, by simp only [hd]; exact ha⟩
  rw [ha, hb]; field_simp
