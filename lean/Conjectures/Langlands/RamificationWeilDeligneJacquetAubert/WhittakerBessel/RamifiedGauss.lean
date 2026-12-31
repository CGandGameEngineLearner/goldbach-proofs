
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.CharacterNorm
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Parseval for sums on any injectively indexed subset of a finite commutative ring.
The additive hypothesis controls orthogonality. The multiplicative hypothesis
controls support, independently of the additive character. -/


noncomputable section
namespace LFInfra.WhittakerBessel
open scoped ComplexConjugate

variable {R : Type*} [CommRing R] (χ : Rˣ →* ℂˣ) (ψ : AddChar R ℂ)

def ConductorPrimitive : Prop :=
  ∀ b : R, ¬ IsUnit b → ∃ u : Rˣ, (u : R) * b = b ∧ χ u ≠ 1

section Units
variable [Fintype Rˣ]

def gauss (b : R) : ℂ := ∑ x : Rˣ, (χ x : ℂ) * ψ (b * x)

lemma gauss_shift (b : R) (u : Rˣ) :
    (χ u : ℂ) * gauss χ ψ (u * b) = gauss χ ψ b := by
  unfold gauss
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => ?_
  rw [show Equiv.mulLeft u x = u * x from rfl, map_mul χ, Units.val_mul, Units.val_mul,
    mul_comm (u : R) b, mul_assoc b, mul_assoc]

theorem gauss_unit (u : Rˣ) : gauss χ ψ u = (χ u : ℂ)⁻¹ * gauss χ ψ 1 := by
  rw [← gauss_shift χ ψ 1 u, mul_one, inv_mul_cancel_left₀ (χ u).ne_zero]

theorem gauss_nonunit (hχ : ConductorPrimitive χ) {b : R} (hb : ¬ IsUnit b) :
    gauss χ ψ b = 0 := by
  obtain ⟨u, hu, hn⟩ := hχ b hb
  have e := gauss_shift χ ψ b u
  rw [hu] at e
  by_contra h
  exact hn (Units.ext (mul_right_cancel₀ h (e.trans (one_mul _).symm)))

end Units

section Fourier
variable [Fintype R] {ι : Type*} [Fintype ι]

lemma fourier_pair (hψ : ψ.IsPrimitive) (x y : R) (a c : ℂ) [DecidableEq R] :
    (∑ b : R, (a * ψ (b * x)) * conj (c * ψ (b * y))) =
      a * conj c * (if x = y then Fintype.card R else 0 : ℂ) := by
  have ort := AddChar.sum_mulShift (x - y) hψ
  simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero] at ort
  rw [← ort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul (starRingEnd ℂ), mul_sub, AddChar.map_sub_eq_div, div_eq_mul_inv,
    Complex.inv_eq_conj (ψ.norm_apply _), mul_mul_mul_comm a]

/-- Counting Parseval with arbitrary complex coefficients and distinct frequencies.
For the full ring take the identity embedding. -/
theorem parseval (hψ : ψ.IsPrimitive) (e : ι → R) (he : Function.Injective e) (a : ι → ℂ) :
    (∑ b : R, ‖∑ x : ι, a x * ψ (b * e x)‖ ^ 2) =
      Fintype.card R * ∑ x : ι, ‖a x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_mul,
    Complex.ofReal_natCast, map_sum, Fintype.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [fourier_pair ψ hψ, he.eq_iff, mul_ite, mul_zero, Fintype.sum_ite_eq]
  rw [mul_comm]

variable [Fintype Rˣ]

theorem gauss_parseval (hψ : ψ.IsPrimitive) :
    (∑ b : R, ‖gauss χ ψ b‖ ^ 2) = (Fintype.card R : ℝ) * Fintype.card Rˣ := by
  simpa only [gauss, character_norm, one_pow, Finset.sum_const, Finset.card_univ,
    Nat.smul_one_eq_cast] using
    parseval ψ hψ Units.val Units.val_injective (fun x : Rˣ => (χ x : ℂ))

lemma gauss_energy (hχ : ConductorPrimitive χ) :
    (∑ b : R, ‖gauss χ ψ b‖ ^ 2) = ‖gauss χ ψ 1‖ ^ 2 * Fintype.card Rˣ := by
  calc
    _ = ∑ _ : Rˣ, ‖gauss χ ψ 1‖ ^ 2 := by
      symm
      refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
      · intro b hb
        rw [gauss_nonunit χ ψ hχ (fun h => hb ⟨h.unit, h.unit_spec⟩), norm_zero, zero_pow]
        decide
      · intro u
        rw [gauss_unit, norm_mul, norm_inv, character_norm, inv_one, one_mul]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem gauss_norm_sq (hχ : ConductorPrimitive χ) (hψ : ψ.IsPrimitive) :
    ‖gauss χ ψ 1‖ ^ 2 = Fintype.card R :=
  mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Rˣ)))
    ((gauss_energy χ ψ hχ).symm.trans (gauss_parseval χ ψ hψ))

theorem gauss_ne_zero_iff (hχ : ConductorPrimitive χ) (hψ : ψ.IsPrimitive) (b : R) :
    gauss χ ψ b ≠ 0 ↔ IsUnit b := by
  refine ⟨fun h => by_contra fun hn => h (gauss_nonunit χ ψ hχ hn), ?_⟩
  rintro ⟨u, rfl⟩
  rw [gauss_unit]
  refine mul_ne_zero (inv_ne_zero (χ u).ne_zero) fun hz => ?_
  have t := gauss_norm_sq χ ψ hχ hψ
  simp [hz] at t
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero t.symm

end Fourier
end LFInfra.WhittakerBessel
