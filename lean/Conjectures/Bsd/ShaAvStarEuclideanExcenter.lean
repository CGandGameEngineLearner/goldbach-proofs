import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanExcenter : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b : E) (x y : ℝ), 0 < x → x < y → dist ((y / (y - x)) • a - (x / (y - x)) • b) a = x / (y - x) * dist a b ∧ dist ((y / (y - x)) • a - (x / (y - x)) • b) b = y / (y - x) * dist a b ∧ dist ((y / (y - x)) • a - (x / (y - x)) • b) b - dist ((y / (y - x)) • a - (x / (y - x)) • b) a = dist a b ∧ p.d ((y / (y - x)) • a - (x / (y - x)) • b) b = y / (y - x) * dist a b) := by
  intro E _ _ p hd a b x y hx hxy
  have hy : 0 < y := lt_trans hx hxy
  have hs : y - x ≠ 0 := ne_of_gt (sub_pos.mpr hxy)
  have hab : ‖a - b‖ = dist a b := by rw [← dist_eq_norm]
  have e1 : (y / (y - x)) • a - (x / (y - x)) • b - a =
      (x / (y - x)) • (a - b) := by
    have h : y / (y - x) = 1 + x / (y - x) := by field_simp; ring
    rw [h]; module
  have e2 : (y / (y - x)) • a - (x / (y - x)) • b - b =
      (y / (y - x)) • (a - b) := by
    have h : x / (y - x) = y / (y - x) - 1 := by field_simp; ring
    rw [h]; module
  have ha : dist ((y / (y - x)) • a - (x / (y - x)) • b) a =
      x / (y - x) * dist a b := by
    rw [dist_eq_norm, e1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hx (sub_pos.mpr hxy)), hab]
  have hb : dist ((y / (y - x)) • a - (x / (y - x)) • b) b =
      y / (y - x) * dist a b := by
    rw [dist_eq_norm, e2, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hy (sub_pos.mpr hxy)), hab]
  refine ⟨ha, hb, ?_, by simp only [hd]; exact hb⟩
  rw [ha, hb]; field_simp
