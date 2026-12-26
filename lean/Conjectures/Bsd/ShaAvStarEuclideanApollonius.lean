import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanApollonius : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x b c : E), dist x b ^ 2 - 4 * dist x c ^ 2 = -3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) ^ 2 + 4 * dist b c ^ 2 / 3 ∧ p.d x b ^ 2 - 4 * p.d x c ^ 2 = -3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) ^ 2 + 4 * dist b c ^ 2 / 3) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x b c : E), (dist x b = 2 * dist x c ↔ dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) = 2 * dist b c / 3) ∧ (dist x b < 2 * dist x c ↔ dist b c < 3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) / 2) ∧ (2 * dist x c < dist x b ↔ 3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) / 2 < dist b c)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (b c : E), dist ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) b = 4 * dist b c / 3 ∧ dist ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) c = dist b c / 3 ∧ (3 : ℝ) • ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) + b = (4 : ℝ) • c ∧ dist b c = dist ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) b - dist ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) c)) := by
  have hdsq : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (a b : E),
      dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (@Inner.inner ℝ _ _ a b) := by
    intro E _ _ a b
    rw [dist_eq_norm]
    have h := norm_sub_sq_real a b
    linarith [h]
  have hsmul : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (c : ℝ) (w : E), ‖c • w‖ ^ 2 = c ^ 2 * ‖w‖ ^ 2 := by
    intro E _ _ c w
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hform : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (x b c : E),
      dist x b ^ 2 - 4 * dist x c ^ 2 =
      -3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) ^ 2 +
      4 * dist b c ^ 2 / 3 := by
    intro E _ _ x b c
    have e1 := hdsq x b
    have e2 := hdsq x c
    have e3 := hdsq x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b))
    have e4 := hdsq b c
    have i3 : (@Inner.inner ℝ _ _ x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b))) =
        (4 * (@Inner.inner ℝ _ _ x c) - (@Inner.inner ℝ _ _ x b)) / 3 := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
      ring
    have nk : ‖(3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)‖ ^ 2 =
        (16 * ‖c‖ ^ 2 + ‖b‖ ^ 2 -
        8 * (@Inner.inner ℝ _ _ b c)) / 9 := by
      have h1 := norm_sub_sq_real ((4 : ℝ) • c) b
      have hs : ‖(4 : ℝ) • c‖ ^ 2 = 16 * ‖c‖ ^ 2 := by
        rw [hsmul]; norm_num
      have ii : (@Inner.inner ℝ _ _ ((4 : ℝ) • c) b) =
          4 * (@Inner.inner ℝ _ _ b c) := by
        rw [real_inner_smul_left, real_inner_comm c b]
      rw [hsmul]
      norm_num
      linarith [h1, hs, ii]
    linarith [e1, e2, e3, e4, i3, nk]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x b c
    have h := hform x b c
    exact ⟨h, by simp only [hd]; exact h⟩
  · intro E _ _ p hd x b c
    have h := hform x b c
    have hx : (0 : ℝ) ≤ dist x b := dist_nonneg
    have hy : (0 : ℝ) ≤ dist x c := dist_nonneg
    have hk : (0 : ℝ) ≤ dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) := dist_nonneg
    have hbc : (0 : ℝ) ≤ dist b c := dist_nonneg
    refine ⟨⟨fun hh => ?_, fun hh => ?_⟩, ⟨fun hh => ?_, fun hh => ?_⟩,
      ⟨fun hh => ?_, fun hh => ?_⟩⟩
    · have hsq : dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) ^ 2 =
          (2 * dist b c / 3) ^ 2 := by nlinarith [h, hh]
      exact (sq_eq_sq₀ hk (by positivity)).mp hsq
    · have hsq : dist x b ^ 2 = (2 * dist x c) ^ 2 := by nlinarith [h, hh]
      exact (sq_eq_sq₀ hx (by positivity)).mp hsq
    · have h1 : dist x b ^ 2 < (2 * dist x c) ^ 2 := by
        nlinarith [hh, hx, hy, mul_pos (show (0:ℝ) < 2 * dist x c + dist x b by
          linarith [hh, hx]) (show (0:ℝ) < 2 * dist x c - dist x b by linarith)]
      have h2 : dist b c ^ 2 < (3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) / 2) ^ 2 := by
        nlinarith [h, h1]
      nlinarith [h2, hbc, hk, sq_nonneg (dist b c -
        3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) / 2)]
    · have h2 : dist b c ^ 2 < (3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) / 2) ^ 2 := by
        nlinarith [hh, hbc, hk]
      have h1 : dist x b ^ 2 < (2 * dist x c) ^ 2 := by nlinarith [h, h2]
      nlinarith [h1, hx, hy]
    · have h1 : (2 * dist x c) ^ 2 < dist x b ^ 2 := by
        nlinarith [hh, hx, hy]
      have h2 : (3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) / 2) ^ 2 <
          dist b c ^ 2 := by nlinarith [h, h1]
      nlinarith [h2, hbc, hk]
    · have h2 : (3 * dist x ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) / 2) ^ 2 <
          dist b c ^ 2 := by nlinarith [hh, hbc, hk]
      have h1 : (2 * dist x c) ^ 2 < dist x b ^ 2 := by nlinarith [h, h2]
      nlinarith [h1, hx, hy]
  · intro E _ _ p hd b c
    have hbc : dist b c = ‖c - b‖ := by
      rw [dist_eq_norm, norm_sub_rev]
    have d1 : dist ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) b = 4 * dist b c / 3 := by
      have vec : (3 : ℝ)⁻¹ • ((4 : ℝ) • c - b) - b =
          (4 / 3 : ℝ) • (c - b) := by module
      rw [dist_eq_norm, vec, norm_smul, Real.norm_eq_abs, ← hbc]
      norm_num
      ring
    have d2 : dist ((3 : ℝ)⁻¹ • ((4 : ℝ) • c - b)) c = dist b c / 3 := by
      have vec : (3 : ℝ)⁻¹ • ((4 : ℝ) • c - b) - c =
          (1 / 3 : ℝ) • (c - b) := by module
      rw [dist_eq_norm, vec, norm_smul, Real.norm_eq_abs, ← hbc]
      norm_num
      ring
    refine ⟨d1, d2, by module, by rw [d1, d2]; ring⟩
