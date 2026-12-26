import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanPowerPoint : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x o u : E) (r : ℝ), ‖u‖ = r → (@Inner.inner ℝ E _ (x - (o + u)) (x - (o - u))) = dist o x ^ 2 - r ^ 2 ∧ (@Inner.inner ℝ E _ (x - (o + u)) (x - (o - u))) = p.d o x ^ 2 - r ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x o u : E) (r : ℝ), ‖u‖ = r → 0 ≤ r → ((@Inner.inner ℝ E _ (x - (o + u)) (x - (o - u))) < 0 ↔ dist o x < r) ∧ ((@Inner.inner ℝ E _ (x - (o + u)) (x - (o - u))) = 0 ↔ dist o x = r) ∧ (0 < (@Inner.inner ℝ E _ (x - (o + u)) (x - (o - u))) ↔ r < dist o x)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x o u : E) (r : ℝ), ‖u‖ = r → (@Inner.inner ℝ E _ (x - (o + u)) u) = 0 → dist x (o + u) ^ 2 + r ^ 2 = dist o x ^ 2 ∧ dist x (o + u) ^ 2 = (@Inner.inner ℝ E _ (x - (o + u)) (x - (o - u))) ∧ p.d x (o + u) ^ 2 + r ^ 2 = p.d o x ^ 2)) := by
  have hform : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (x o u : E),
      (@Inner.inner ℝ _ _ (x - (o + u)) (x - (o - u))) =
        dist o x ^ 2 - ‖u‖ ^ 2 := by
    intro E _ _ x o u
    have vec1 : x - (o + u) = (x - o) - u := by abel
    have vec2 : x - (o - u) = (x - o) + u := by abel
    rw [vec1, vec2, inner_sub_left, inner_add_right, inner_add_right]
    have comm : (@Inner.inner ℝ _ _ u (x - o)) =
        (@Inner.inner ℝ _ _ (x - o) u) := real_inner_comm (x - o) u
    have self1 : (@Inner.inner ℝ _ _ (x - o) (x - o)) = ‖x - o‖ ^ 2 :=
      real_inner_self_eq_norm_sq (x - o)
    have self2 : (@Inner.inner ℝ _ _ u u) = ‖u‖ ^ 2 :=
      real_inner_self_eq_norm_sq u
    have deq : dist o x ^ 2 = ‖x - o‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_rev]
    linarith [comm, self1, self2, deq]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x o u r hr
    have h := hform x o u
    rw [hr] at h
    refine ⟨h, by rw [h]; simp only [hd]⟩
  · intro E _ _ p hd x o u r hr hr0
    have h := hform x o u
    rw [hr] at h
    have hnn : (0 : ℝ) ≤ dist o x := dist_nonneg
    refine ⟨⟨fun hh => ?_, fun hh => ?_⟩, ⟨fun hh => ?_, fun hh => ?_⟩,
      ⟨fun hh => ?_, fun hh => ?_⟩⟩
    · rw [h] at hh
      nlinarith [hh, hnn, hr0]
    · rw [h]
      nlinarith [hh, hnn, hr0]
    · rw [h] at hh
      have hsq : dist o x ^ 2 = r ^ 2 := by linarith [hh]
      exact (sq_eq_sq₀ (a := dist o x) (b := r) hnn hr0).mp hsq
    · rw [h, hh]
      ring
    · rw [h] at hh
      nlinarith [hh, hnn, hr0]
    · rw [h]
      nlinarith [hh, hnn, hr0]
  · intro E _ _ p hd x o u r hr htang
    have vec1 : x - (o + u) = (x - o) - u := by abel
    rw [vec1, inner_sub_left] at htang
    have self2 : (@Inner.inner ℝ _ _ u u) = ‖u‖ ^ 2 :=
      real_inner_self_eq_norm_sq u
    have hxu : (@Inner.inner ℝ _ _ (x - o) u) = ‖u‖ ^ 2 := by
      linarith [htang, self2]
    have d1 : dist x (o + u) ^ 2 = ‖x - o‖ ^ 2 - ‖u‖ ^ 2 := by
      have h := norm_sub_sq_real (x - o) u
      rw [dist_eq_norm, vec1]
      linarith [h, hxu]
    have deq : dist o x ^ 2 = ‖x - o‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_rev]
    have key : dist x (o + u) ^ 2 + r ^ 2 = dist o x ^ 2 := by
      rw [← hr]
      linarith [d1, deq]
    have h := hform x o u
    refine ⟨key, by linarith [d1, deq, h], by
      simp only [hd]; exact key⟩
