
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! Spherical Cauchy identity in R⟦X⟧, including coincident Satake parameters.
No division by Weyl denominators and no genericity assumption on the roots. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global.Local
open PowerSeries

variable {R : Type*} [CommRing R]

def chi (a b : R) (n : ℕ) : R := ∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i)

theorem chi_zero (a b : R) : chi a b 0 = 1 := by simp [chi]

theorem chi_succ (a b : R) (n : ℕ) :
    chi a b (n + 1) = a * chi a b n + b ^ (n + 1) := by
  unfold chi
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, tsub_zero, pow_zero, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem chi_comm (a b : R) (n : ℕ) : chi a b n = chi b a n :=
  geom_sum₂_comm a b (n + 1)

theorem chi_scale (a b d : R) (n : ℕ) :
    chi (a * d) (b * d) n = d ^ n * chi a b n := by
  induction n with
  | zero => simp [chi_zero]
  | succ n ih => rw [chi_succ, chi_succ, ih, mul_pow, pow_succ d]; ring

theorem hecke (a b : R) (n : ℕ) :
    chi a b (n + 2) = (a + b) * chi a b (n + 1) - a * b * chi a b n := by
  rw [chi_succ, chi_succ, pow_succ b (n + 1)]
  ring

theorem spherical_unique (a b : R) (w : ℕ → R) (w₀ : w 0 = 1) (w₁ : w 1 = a + b)
    (step : ∀ n, w (n + 2) = (a + b) * w (n + 1) - a * b * w n) : w = chi a b := by
  have h (n : ℕ) : w n = chi a b n ∧ w (n + 1) = chi a b (n + 1) := by
    induction n with
    | zero => simp [w₀, w₁, chi_succ, chi_zero]
    | succ n ih => exact ⟨ih.2, by rw [step, hecke, ih.1, ih.2]⟩
  exact funext fun n => (h n).1

def lin (a : R) : R⟦X⟧ := 1 - C a * X

def den (a b c d : R) : R⟦X⟧ :=
  lin (a*c) * lin (a*d) * lin (b*c) * lin (b*d)

def correction (a b c d : R) : R⟦X⟧ := 1 - C (a*b*c*d) * X^2

def series (a b c d : R) : R⟦X⟧ := mk fun n => chi a b n * chi c d n

def geometric (a : R) : R⟦X⟧ := mk fun n => a ^ n

def schur (a b : R) : R⟦X⟧ := mk (chi a b)

theorem lin_zero (f : R⟦X⟧) (a : R) :
    coeff 0 (f * lin a) = coeff 0 f := by
  rw [lin, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_zero_mul_X, sub_zero]

theorem lin_succ (f : R⟦X⟧) (a : R) (n : ℕ) :
    coeff (n+1) (f * lin a) = coeff (n+1) f - coeff n f * a := by
  rw [lin, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C]

theorem geometric_cancel (a : R) : geometric a * lin a = 1 := by
  ext (_ | n)
  · rw [lin_zero]; simp [geometric]
  · rw [lin_succ]; simp [geometric, pow_succ, coeff_one]

theorem schur_cancel (a b : R) : schur a b * lin b = geometric a := by
  ext (_ | n)
  · rw [lin_zero]; simp [schur, geometric, chi_zero]
  · rw [lin_succ]
    simp only [schur, geometric, coeff_mk]
    rw [chi_comm a b, chi_succ, chi_comm b a]
    ring

theorem product_step (a b c d : R) (n : ℕ) :
    chi a b (n+1) * chi c d (n+1) - chi a b n * chi c d n * (a*c) =
    chi (a*d) (b*d) n * (a*d) + chi (b*c) (b*d) n * (b*c) + (b*d)^n * (b*d) := by
  rw [chi_scale a b d, mul_comm b c, mul_comm b d, chi_scale, chi_succ, chi_succ,
    mul_pow, pow_succ b, pow_succ d]
  ring

theorem product_cancel (a b c d : R) :
    series a b c d * lin (a*c) =
    1 + (schur (a*d) (b*d) * C (a*d) + schur (b*c) (b*d) * C (b*c) +
      geometric (b*d) * C (b*d)) * X := by
  ext (_ | n)
  · rw [lin_zero]; simp [series, chi_zero]
  · rw [lin_succ]
    simp only [map_add, coeff_succ_mul_X, coeff_mul_C, series, schur, geometric, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, zero_add, product_step]

theorem double_cancel (a b c d : R) :
    series a b c d * lin (a*c) * lin (b*d) =
      1 + (geometric (a*d) * C (a*d) + geometric (b*c) * C (b*c)) * X := by
  rw [product_cancel]
  calc
    _ = lin (b*d) + ((schur (a*d) (b*d) * lin (b*d)) * C (a*d) +
        (schur (b*c) (b*d) * lin (b*d)) * C (b*c) +
        (geometric (b*d) * lin (b*d)) * C (b*d)) * X := by ring
    _ = _ := by rw [schur_cancel, schur_cancel, geometric_cancel]; unfold lin; ring

/-- Exact formal identity over any commutative ring. -/
theorem cauchy (a b c d : R) :
    series a b c d * den a b c d = correction a b c d := by
  calc
    _ = (series a b c d * lin (a*c) * lin (b*d)) * lin (a*d) * lin (b*c) := by
      unfold den; ring
    _ = lin (a*d) * lin (b*c) +
        ((geometric (a*d) * lin (a*d)) * C (a*d) * lin (b*c) +
        (geometric (b*c) * lin (b*c)) * C (b*c) * lin (a*d)) * X := by
      rw [double_cancel]; ring
    _ = _ := by
      rw [geometric_cancel, geometric_cancel]
      simp only [correction, lin, map_mul]
      ring

section Field
variable {K : Type*} [Field K]

theorem cauchy_fraction (a b c d : K) :
    series a b c d = correction a b c d * (den a b c d)⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq (by simp [den, lin])).mpr
  exact cauchy a b c d

theorem normalized (a b c d : K) :
    (correction a b c d)⁻¹ * series a b c d = (den a b c d)⁻¹ := by
  rw [cauchy_fraction, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [correction]), one_mul]

end Field
end LanglandsAutomorphic.GL2Global.Local
