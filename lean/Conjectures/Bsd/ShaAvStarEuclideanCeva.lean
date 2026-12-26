import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanCeva : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c m n : E) (x y z : ℝ), 0 < x → 0 < y → 0 < z → m = (x / (x + y + z)) • a + (y / (x + y + z)) • b + (z / (x + y + z)) • c → n = (y / (y + z)) • b + (z / (y + z)) • c → dist m a = (y + z) / (x + y + z) * dist a n ∧ dist m n = x / (x + y + z) * dist a n ∧ dist m a + dist m n = dist a n ∧ p.d m a = (y + z) / (x + y + z) * dist a n) := by
  intro E _ _ p hd a b c m n x y z hx hy hz hm hn
  have hS : x + y + z ≠ 0 := ne_of_gt (by positivity)
  have hyz : y + z ≠ 0 := ne_of_gt (add_pos hy hz)
  have hna : ‖n - a‖ = dist a n := by rw [← dist_eq_norm, dist_comm]
  have han : ‖a - n‖ = dist a n := by rw [← dist_eq_norm]
  have key1 : m - a = ((y + z) / (x + y + z)) • (n - a) := by
    rw [hm, hn]
    have h1 : y / (x + y + z) =
        ((y + z) / (x + y + z)) * (y / (y + z)) := by field_simp
    have h2 : z / (x + y + z) =
        ((y + z) / (x + y + z)) * (z / (y + z)) := by field_simp
    have h3 : x / (x + y + z) = 1 - (y + z) / (x + y + z) := by
      field_simp; ring
    rw [h3, h1, h2]; module
  have key2 : m - n = (x / (x + y + z)) • (a - n) := by
    rw [hm, hn]
    have h4 : y / (x + y + z) =
        y / (y + z) - (x / (x + y + z)) * (y / (y + z)) := by
      field_simp; ring
    have h5 : z / (x + y + z) =
        z / (y + z) - (x / (x + y + z)) * (z / (y + z)) := by
      field_simp; ring
    rw [h4, h5]; module
  have ha : dist m a = (y + z) / (x + y + z) * dist a n := by
    rw [dist_eq_norm, key1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (add_pos hy hz) (by positivity)), hna]
  have hmn : dist m n = x / (x + y + z) * dist a n := by
    rw [dist_eq_norm, key2, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hx (by positivity)), han]
  refine ⟨ha, hmn, ?_, by simp only [hd]; exact ha⟩
  rw [ha, hmn]; field_simp; ring
