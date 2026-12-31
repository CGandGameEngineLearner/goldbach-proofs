
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality


/-!
An additive equivalence with the complex character group is a perfect pairing.
The transform uses the positive sign and counting measure, without a scalar.
-/

noncomputable section
namespace LFInfra.TateFourier.Poisson

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Unnormalised transform in a perfect pairing, with the frequency in the first slot. -/
def transform (e : A ≃+ AddChar A ℂ) (f : A → ℂ) (ξ : A) : ℂ :=
  ∑ x, f x * e ξ x

theorem inversion (e : A ≃+ AddChar A ℂ) (f : A → ℂ) (x : A) :
    ∑ ξ, transform e f ξ * e ξ (-x) = (Fintype.card A : ℂ) * f x := by
  classical
  simp only [transform, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  have orth (y : A) : ∑ ξ, e ξ y = if y = 0 then (Fintype.card A : ℂ) else 0 :=
    (e.toEquiv.sum_comp (fun ψ : AddChar A ℂ ↦ ψ y)).trans (AddChar.sum_apply_eq_ite y)
  simp_rw [← Finset.mul_sum, orth, ← sub_eq_add_neg, sub_eq_zero]
  simp [mul_ite, mul_comm]

variable (H : AddSubgroup A)

/-- Finite annihilator inside the chosen frequency coordinates. -/
def annihilator (e : A ≃+ AddChar A ℂ) : Finset A := by
  classical
  exact Finset.univ.filter fun ξ ↦ (e ξ).compAddMonoidHom H.subtype = 0

theorem mem_annihilator (e : A ≃+ AddChar A ℂ) (ξ : A) :
    ξ ∈ annihilator H e ↔ ∀ h ∈ H, e ξ h = 1 := by
  classical
  simp [annihilator, DFunLike.ext_iff, Subtype.forall]

/-- Finite abelian subgroup Poisson summation. No symmetry of the pairing is needed. -/
theorem finite [Fintype H] (e : A ≃+ AddChar A ℂ) (f : A → ℂ) :
    ∑ h : H, f h =
      (Fintype.card H : ℂ) / Fintype.card A * ∑ ξ ∈ annihilator H e, transform e f ξ := by
  classical
  have ha : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ ha
  rw [Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ ha]
  simp_rw [← inversion e f]
  rw [Finset.sum_comm, annihilator, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hneg : ∑ h : H, e ξ (-(h : A)) = ∑ h : H, (e ξ).compAddMonoidHom H.subtype h :=
    Equiv.sum_comp (Equiv.neg H) (fun h : H ↦ e ξ h)
  rw [← Finset.mul_sum, hneg, AddChar.sum_eq_ite]
  split <;> simp [mul_comm]

end LFInfra.TateFourier.Poisson
