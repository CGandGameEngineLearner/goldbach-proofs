-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.UnramifiedSelfTwist
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.QuadraticDirichletCharacters

noncomputable section
namespace GeneralLinearForms.Link.ST.Half
open NumberField Filter Polynomial
open FiniteCoverTheory.Statement
open GaussianFoundations.Statement (Hecke)

theorem sqrt_ne (v : NumberFieldPrime ℚ) (w : ℕ) : (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).pos)).ne')

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {w : ℕ} {s : ℂ}

theorem coefficients {g : RankTwoForms.Statement.Eigenform ℚ} {v : NumberFieldPrime ℚ} (h : polynomial (satake g) w v = heckePolynomial χ a w v) :
    g.α v + g.β v = a v.asIdeal.absNorm / (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w ∧ g.α v * g.β v = χ v.asIdeal.absNorm := by
  have n := sqrt_ne v w
  have sq : (v.asIdeal.absNorm : ℂ) ^ (w : ℤ) = (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w * (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), zpow_natCast]; rfl
  simp only [polynomial, heckePolynomial, sq] at h
  generalize (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w = q at h n
  have e0 := congr(eval 0 $h)
  have e1 := congr(eval 1 $h)
  simp [satake] at e0 e1
  exact ⟨eq_div_of_mul_eq n (by linear_combination e0 - e1), mul_right_cancel₀ (mul_ne_zero n n) (by linear_combination e0)⟩

end GeneralLinearForms.Link.ST.Half
