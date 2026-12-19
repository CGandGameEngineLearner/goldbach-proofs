import Mathlib

theorem Conjectures.Goldbach.PhaseVariation :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    ∀ (N : ℕ) (b : ℝ), Finset.sum (Finset.range N) (fun k => ‖E (((k:ℝ)+1)*b)-E ((k:ℝ)*b)‖) ≤ 2*Real.pi*(N:ℝ)*|b| := by
  dsimp only
  intro N b
  set E : ℝ → ℂ := fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I) with hE
  have hEadd : ∀ x y : ℝ, E (x+y) = E x * E y := by
    intro x y
    rw [hE]
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hEunit : ∀ x : ℝ, ‖E x‖ = 1 := by
    intro x
    rw [hE]
    simp only
    rw [Complex.norm_exp]
    have hre : (↑(2 * Real.pi * x) * Complex.I).re = 0 := by simp
    rw [hre]
    simp
  have hterm : ∀ k : ℕ, ‖E (((k:ℝ)+1)*b)-E ((k:ℝ)*b)‖ = ‖E b - 1‖ := by
    intro k
    have h1 : E (((k:ℝ)+1)*b) = E ((k:ℝ)*b) * E b := by
      rw [show ((k:ℝ)+1)*b = (k:ℝ)*b + b by ring]
      exact hEadd _ _
    have h3 : E ((k:ℝ)*b) * E b - E ((k:ℝ)*b) = E ((k:ℝ)*b) * (E b - 1) := by ring
    rw [h1, h3, norm_mul, hEunit, one_mul]
  have hEeq : E b = Complex.exp (Complex.I * (2*Real.pi*b)) := by
    rw [hE]
    simp only
    congr 1
    push_cast
    ring
  have hint : (∫ t in (0:ℝ)..(2*Real.pi*b), Complex.exp (t * Complex.I))
      = (Complex.exp (Complex.I * (2*Real.pi*b)) - 1) / Complex.I := by
    rw [show (∫ t in (0:ℝ)..(2*Real.pi*b), Complex.exp (t * Complex.I))
        = ∫ t in (0:ℝ)..(2*Real.pi*b), Complex.exp (Complex.I * t) by
      apply intervalIntegral.integral_congr
      intro t ht
      simp [mul_comm]]
    rw [integral_exp_mul_complex (c := Complex.I) Complex.I_ne_zero]
    simp
  have hEq : E b - 1 = Complex.I * ∫ t in (0:ℝ)..(2*Real.pi*b), Complex.exp (t * Complex.I) := by
    rw [hint, hEeq]
    field_simp
  have hbound : ‖E b - 1‖ ≤ 2*Real.pi*|b| := by
    rw [hEq, norm_mul, Complex.norm_I, one_mul]
    have hle : ‖∫ t in (0:ℝ)..(2*Real.pi*b), Complex.exp (t * Complex.I)‖ ≤ 1 * |(2*Real.pi*b) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Complex.norm_exp]
      have hre : (t * Complex.I).re = 0 := by simp
      rw [hre]
      simp
    calc ‖∫ t in (0:ℝ)..(2*Real.pi*b), Complex.exp (t * Complex.I)‖ ≤ 1 * |(2*Real.pi*b) - 0| := hle
    _ = 2*Real.pi*|b| := by
        rw [sub_zero, abs_mul]
        rw [abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
        ring
  calc Finset.sum (Finset.range N) (fun k => ‖E (((k:ℝ)+1)*b)-E ((k:ℝ)*b)‖)
      = Finset.sum (Finset.range N) (fun _ => ‖E b - 1‖) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hterm k
  _ = (N:ℝ) * ‖E b - 1‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]
  _ ≤ (N:ℝ) * (2*Real.pi*|b|) := by
        apply mul_le_mul_of_nonneg_left hbound
        exact Nat.cast_nonneg N
  _ = 2*Real.pi*(N:ℝ)*|b| := by ring
