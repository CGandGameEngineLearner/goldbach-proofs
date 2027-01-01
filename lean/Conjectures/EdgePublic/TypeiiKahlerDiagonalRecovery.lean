import Mathlib

theorem Conjectures.EdgePublic.TypeiiKahlerDiagonalRecovery : (by
  classical
  exact (∀ (E : Type) [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ⋆[ℂ] E →ₗ⋆[ℂ] ℂ),
  (∀ a b c d, T a b c d = T b a c d) →
  (∀ a b c d, T a b c d = T a b d c) →
  (∀ x, T x x x x = 0) → ∀ a b c d, T a b c d = 0)) := by
  classical
  intro E _ _ T hs ht hd
  have sq (a b : E) : T a a b b = 0 := by
    let X := T a a b b
    let Y := T b b a a
    let Z := T a b a b + T a b b a + T b a a b + T b a b a
    have P (z : ℂ) : (starRingEnd ℂ z)^2 * X + z^2 * Y + z * starRingEnd ℂ z * Z = 0 := by
      have h := hd (a + z • b)
      have g := hd (a + (-z) • b)
      simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, map_neg] at h g
      dsimp only [X,Y,Z]
      linear_combination h / 2 + g / 2 - hd a - (z^2 * (starRingEnd ℂ z)^2) * hd b
    have h1 := P 1
    have h2 := P Complex.I
    have h3 := P (1 + Complex.I)
    simp only [map_add, map_one, Complex.conj_I, add_sq, neg_sq, Complex.I_sq, one_pow,
      mul_neg, neg_mul, ← pow_two, one_mul] at h1 h2 h3
    rw [show (1 + Complex.I) * (1 + -Complex.I) = 2 by
      rw [show (1 + Complex.I) * (1 + -Complex.I) = 1 - Complex.I^2 by ring, Complex.I_sq]
      norm_num] at h3
    change X = 0
    apply (mul_eq_zero.mp (show (4 * Complex.I) * X = 0 by
      linear_combination (Complex.I + 1) * h1 + (1 - Complex.I) * h2 - h3)).resolve_left
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have cross (a b c : E) : T a b c c = 0 := by
    have h := sq (a+b) c
    simp only [map_add, LinearMap.add_apply] at h
    rw [hs b a c c] at h
    linear_combination h / 2 - sq a c / 2 - sq b c / 2
  intro a b c d
  have h := cross a b (c+d)
  simp only [map_add, LinearMap.add_apply] at h
  rw [ht a b d c] at h
  linear_combination h / 2 - cross a b c / 2 - cross a b d / 2
