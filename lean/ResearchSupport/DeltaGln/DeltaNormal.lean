import ResearchSupport.DeltaGln.DeltaModes
import ResearchSupport.DeltaGln.DeltaSatake
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity

/-! The finite polynomial in the tasks is precisely the modular discriminant.
The trace convention below is the one used by gln GeneralLinearForms.Examples₂. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL
open DeltaEuler

def normalized (p : ℕ) : ℝ := (tau p : ℝ) / (2 * (Real.sqrt p)^11)
def deltaAngle (p : ℕ) : ℝ := Real.arccos (normalized p)
def glnTrace (p : ℕ) : ℂ := MordellHecke.a p / (Real.sqrt p : ℂ)^11

theorem tau_fourier (j : ℕ) : (tau j : ℂ) = MordellHecke.a j :=
  GoldbachMomentShadow.frozenTauFourier j

theorem glnTrace_eq (p : ℕ) : glnTrace p = 2 * (normalized p : ℂ) := by
  rw [glnTrace,← tau_fourier,normalized]
  push_cast
  rw [mul_comm (2:ℂ) ((Real.sqrt p:ℂ)^11), ← div_div, mul_div_cancel₀ _ two_ne_zero]

theorem normalized_rpow (p : ℕ) :
    normalized p = (tau p : ℝ) / (2 * (p:ℝ)^(11/2:ℝ)) := by
  unfold normalized
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  norm_num

theorem arccos_sign (x : ℝ) : 0 ≤ Real.cos (Real.arccos x) ↔ 0 ≤ x := by
  by_cases hl : -1 ≤ x
  · by_cases hr : x ≤ 1
    · rw [Real.cos_arccos hl hr]
    · rw [Real.arccos_eq_zero.mpr (le_of_not_ge hr),Real.cos_zero]
      exact iff_of_true zero_le_one (by linarith)
  · rw [Real.arccos_eq_pi.mpr (le_of_not_ge hl),Real.cos_pi]
    exact iff_of_false (by norm_num) (by linarith)

theorem deltaAngle_sign : SignAngles deltaAngle where
  nonneg p := Real.arccos_nonneg _
  le_pi p := Real.arccos_le_pi _
  sign p hp := by
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [deltaAngle,arccos_sign,normalized,le_div_iff₀ (by positivity),zero_mul]
    exact_mod_cast Iff.rfl

def TauBound : Prop := ∀ p : ℕ, p.Prime → (tau p)^2 ≤ 4 * (p:ℤ)^11

theorem normalized_le_of_square {p : ℕ} (hp : p.Prime)
    (hs : (tau p)^2 ≤ 4 * (p:ℤ)^11) : |normalized p| ≤ 1 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : (2 * Real.sqrt p ^ 11)^2 = 4 * (p:ℝ)^11 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm 11 2, pow_mul, Real.sq_sqrt hp'.le]
    norm_num
  have ht : (tau p:ℝ)^2 ≤ (2 * Real.sqrt p ^ 11)^2 := by rw [he]; exact_mod_cast hs
  rw [normalized, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt p ^ 11),
    div_le_iff₀ (by positivity), one_mul]
  exact le_of_sq_le_sq (by rw [sq_abs]; exact ht) (by positivity)

theorem TauBound.cos_eq (h : TauBound) {p : ℕ} (hp : p.Prime) :
    Real.cos (deltaAngle p) = normalized p := by
  obtain ⟨hl,hr⟩ := abs_le.mp (normalized_le_of_square hp (h p hp))
  exact Real.cos_arccos hl hr

theorem TauBound.trace (h : TauBound) (p : Nat.Primes) :
    glnTrace p = 2 * (Real.cos (deltaAngle p) : ℂ) := by
  rw [h.cos_eq p.property,glnTrace_eq]

theorem TauBound.satake (h : TauBound) (p : Nat.Primes) :
    two (glnTrace p) 1 = {unitRoot (deltaAngle p),(unitRoot (deltaAngle p))⁻¹} := by
  rw [h.trace,two_cos]

end GoldbachGL
