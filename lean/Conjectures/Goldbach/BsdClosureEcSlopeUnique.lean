import Mathlib

namespace Conjectures.Goldbach

theorem BsdClosureEcSlopeUnique :
    (by classical exact ∀ {F : Type*} [Field F] {a b : ℤ} {x y u v m n : F},
      y ^ 2 = x ^ 3 + a * x + b →
      ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) ≠ 0 →
      m * (x - u) = y - v →
      m * (y + v) = x ^ 2 + x * u + u ^ 2 + a →
      n * (x - u) = y - v →
      n * (y + v) = x ^ 2 + x * u + u ^ 2 + a →
      m = n) := by
  classical
  intro F _ a b x y u v m n hcurve hdisc hm1 hmdual1 hn1 hn2
  by_cases hxu : x - u = 0
  · by_cases hyv : y + v = 0
    · exfalso
      have hyv_sub : y - v = 0 := by
        have h := hm1
        rw [hxu, mul_zero] at h
        exact h.symm
      have h2y : (2 : F) * y = 0 := by
        linear_combination hyv + hyv_sub
      by_cases h2 : (2 : F) = 0
      · have h4 : (4 : F) = 0 := by
          have h : (4 : F) = (2 : F) * (2 : F) := by norm_num
          rw [h, h2, zero_mul]
        have h16 : (16 : F) = 0 := by
          have h : (16 : F) = (4 : F) * (4 : F) := by norm_num
          rw [h, h4, zero_mul]
        have hneg16 : ((-16 : ℤ) : F) = 0 := by
          rw [Int.cast_neg, Int.cast_ofNat, h16, neg_zero]
        have hcast : ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) = 0 := by
          rw [Int.cast_mul, hneg16, zero_mul]
        exact hdisc hcast
      · have hy : y = 0 := by
          rcases mul_eq_zero.mp h2y with h | h
          · exact absurd h h2
          · exact h
        have hx : x = u := sub_eq_zero.mp hxu
        have hpoly : u ^ 3 + (a : F) * u + (b : F) = 0 := by
          have h := hcurve
          rw [hy, hx] at h
          simpa using h.symm
        have hdual : (3 : F) * u ^ 2 + (a : F) = 0 := by
          have h := hmdual1
          rw [hyv, mul_zero, hx] at h
          ring_nf at h ⊢
          exact h.symm
        have ha : (a : F) = - (3 * u ^ 2) := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_comm] using hdual
        have hb : (b : F) = 2 * u ^ 3 := by
          linear_combination hpoly - u * hdual
        have hD : 4 * (a : F) ^ 3 + 27 * (b : F) ^ 2 = 0 := by
          rw [ha, hb]
          ring
        have hinner : ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) =
            4 * (a : F) ^ 3 + 27 * (b : F) ^ 2 := by
          push_cast
          ring
        have hcast : ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) = 0 := by
          rw [Int.cast_mul, hinner, hD]
          ring
        exact hdisc hcast
    · have hmn : (m - n) * (y + v) = 0 := by
        rw [sub_mul, hmdual1, hn2, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmn).resolve_right hyv)
  · have hmn : (m - n) * (x - u) = 0 := by
      rw [sub_mul, hm1, hn1, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmn).resolve_right hxu)

end Conjectures.Goldbach
