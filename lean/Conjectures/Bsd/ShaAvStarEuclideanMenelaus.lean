import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanMenelaus : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d e f : E) (x y z : ℝ), 0 < x → 0 < y → 0 < z → a ≠ b → b ≠ c → c ≠ a → d = (z / (y + z)) • b + (y / (y + z)) • c → e = (x / (z + x)) • c + (z / (z + x)) • a → f = (y / (x + y)) • a + (x / (x + y)) • b → (dist d b / dist d c) * (dist e c / dist e a) * (dist f a / dist f b) = 1 ∧ dist d b = y / (y + z) * dist b c ∧ dist e c = z / (z + x) * dist c a ∧ dist f a = x / (x + y) * dist a b ∧ p.d d b = y / (y + z) * dist b c) := by
  intro E _ _ p hd a b c d e f x y z hx hy hz hab hbc hca hde hee hfe
  have hdiv : ∀ (u v : E) (s t : ℝ), 0 < s → 0 < t →
      dist ((t / (s + t)) • u + (s / (s + t)) • v) u =
        s / (s + t) * dist u v ∧
      dist ((t / (s + t)) • u + (s / (s + t)) • v) v =
        t / (s + t) * dist u v := by
    intro u v s t hs ht
    have hst : s + t ≠ 0 := ne_of_gt (add_pos hs ht)
    have e1 : (t / (s + t)) • u + (s / (s + t)) • v - u =
        (s / (s + t)) • (v - u) := by
      have h : t / (s + t) = 1 - s / (s + t) := by field_simp; ring
      rw [h]; module
    have e2 : (t / (s + t)) • u + (s / (s + t)) • v - v =
        (t / (s + t)) • (u - v) := by
      have h : s / (s + t) = 1 - t / (s + t) := by field_simp; ring
      rw [h]; module
    constructor
    · rw [dist_eq_norm, e1, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hs (add_pos hs ht)), ← dist_eq_norm, dist_comm]
    · rw [dist_eq_norm, e2, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos ht (add_pos hs ht)), ← dist_eq_norm]
  have hd1 : dist d b = y / (y + z) * dist b c := by
    rw [hde]; exact (hdiv b c y z hy hz).1
  have hd2 : dist d c = z / (y + z) * dist b c := by
    rw [hde]; exact (hdiv b c y z hy hz).2
  have he1 : dist e c = z / (z + x) * dist c a := by
    rw [hee]; exact (hdiv c a z x hz hx).1
  have he2 : dist e a = x / (z + x) * dist c a := by
    rw [hee]; exact (hdiv c a z x hz hx).2
  have hf1 : dist f a = x / (x + y) * dist a b := by
    rw [hfe]; exact (hdiv a b x y hx hy).1
  have hf2 : dist f b = y / (x + y) * dist a b := by
    rw [hfe]; exact (hdiv a b x y hx hy).2
  have h1 : dist a b ≠ 0 := ne_of_gt (dist_pos.mpr hab)
  have h2 : dist b c ≠ 0 := ne_of_gt (dist_pos.mpr hbc)
  have h3 : dist c a ≠ 0 := ne_of_gt (dist_pos.mpr hca)
  have h4 : x + y ≠ 0 := ne_of_gt (add_pos hx hy)
  have h5 : y + z ≠ 0 := ne_of_gt (add_pos hy hz)
  have h6 : z + x ≠ 0 := ne_of_gt (add_pos hz hx)
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hz0 : z ≠ 0 := ne_of_gt hz
  refine ⟨?_, hd1, he1, hf1, by simp only [hd]; exact hd1⟩
  rw [hd1, hd2, he1, he2, hf1, hf2]; field_simp
