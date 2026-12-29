import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Semisimplicity detected by a positive power

Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1,
§3, proof of Theorem 3.1, pp. 9–10. This is the linear-algebra step of the
power test and its application to the two commuting factors in the coset calculation.
-/

namespace Liuxiv.SemisimplePowerCriterion

open Polynomial

section

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

-- The derivative is p'(X^m) * m * X^(m-1). The nonzero constant term excludes
-- a common factor X, and characteristic zero makes the scalar m a unit.
private theorem separable_expand_of_coeff_zero_ne_zero {p : K[X]}
    (hp : p.Separable) (h0 : p.coeff 0 ≠ 0) {m : ℕ} (hm : 0 < m) :
    (expand K m p).Separable := by
  have hX : IsCoprime (expand K m p) X := by
    apply IsCoprime.symm
    rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_expand hm]
    simpa using h0
  have hunit : IsUnit (m : K[X]) := by
    rw [← C_eq_natCast]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne' : (m : K) ≠ 0)).map C
  unfold Separable at hp ⊢
  rw [derivative_expand]
  exact (hp.map (expand K m).toRingHom).mul_right
    ((isCoprime_one_right.of_isCoprime_of_dvd_right hunit.dvd).mul_right hX.pow_right)

/-- Over any characteristic-zero field, an invertible endomorphism is semisimple
if and only if its prescribed positive power is semisimple. -/
theorem isSemisimple_pow_iff (T : Module.End K V) (hT : IsUnit T) (m : ℕ) (hm : 0 < m) :
    (T ^ m).IsSemisimple ↔ T.IsSemisimple := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow m⟩
  have hinj := ((Module.End.isUnit_iff _).mp (hT.pow m)).injective
  have h0 : (minpoly K (T ^ m)).coeff 0 ≠ 0 := LinearMap.minpoly_coeff_zero_of_injective hinj
  have hsep := PerfectField.separable_iff_squarefree.mpr h.minpoly_squarefree
  -- Substituting X^m into the minimal polynomial of T^m gives an annihilator of T.
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_expand_of_coeff_zero_ne_zero hsep h0 hm).squarefree
  rw [expand_aeval, minpoly.aeval]

/-- Only the two factors of the power need to commute with each other. -/
theorem isSemisimple_of_pow_eq_mul (T : Module.End K V) (hT : IsUnit T) (m : ℕ) (hm : 0 < m)
    (A B : Module.End K V) (heq : T ^ m = A * B) (hA : A.IsSemisimple) (hB : B.IsSemisimple)
    (hAB : Commute A B) : T.IsSemisimple := by
  apply (isSemisimple_pow_iff T hT m hm).mp
  rw [heq]
  exact Module.End.IsSemisimple.mul_of_commute hAB hA hB

end

/-- The nilpotent Jordan block of size two over the rationals. -/
def N : Module.End ℚ (ℚ × ℚ) :=
  (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

theorem N_apply (x y : ℚ) : N (x, y) = (y, 0) := rfl

theorem N_ne_zero : N ≠ 0 := by
  intro h
  have h1 : (1 : ℚ) = 0 := congrArg (fun f : Module.End ℚ (ℚ × ℚ) ↦ (f (0, 1)).1) h
  exact one_ne_zero h1

theorem N_sq : N ^ 2 = 0 := by
  rw [sq]
  apply LinearMap.ext
  intro v
  rfl

theorem isSemisimple_N_sq : (N ^ 2).IsSemisimple := by
  rw [N_sq]
  exact Module.End.isSemisimple_zero

/-- Invertibility cannot be dropped from the power test. -/
theorem not_isSemisimple_N : ¬ N.IsSemisimple := fun h ↦
  N_ne_zero (Module.End.eq_zero_of_isNilpotent_isSemisimple ⟨2, N_sq⟩ h)

end Liuxiv.SemisimplePowerCriterion
