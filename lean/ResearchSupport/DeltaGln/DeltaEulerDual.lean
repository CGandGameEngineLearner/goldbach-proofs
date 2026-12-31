import ResearchSupport.DeltaGln.DeltaEuler
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Algebra.BigOperators.Intervals

/-! The contragredient at every finite place is the inverse-character twist. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.DeltaEuler
open Finset Complex
open scoped ComplexConjugate

theorem phase_dual (t : ℝ) {m j : ℕ} (hj : j ≤ m) :
    conj (phase m (m-j) t) = phase m j t := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, Nat.cast_sub hj]
  congr 1
  push_cast
  ring

theorem cpow_dual (p : Nat.Primes) (s : ℂ) :
    conj ((p:ℂ) ^ (-conj s)) = (p:ℂ)^(-s) := by
  have hπ : (p:ℂ).arg ≠ Real.pi := by
    rw [← ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  rw [← map_neg, ← Complex.conj_cpow _ _ hπ, map_natCast]

variable (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h)

theorem factor_dual (s : ℂ) (p : Nat.Primes) :
    conj (factor θ m χ (conj s) p) = factor θ m χ⁻¹ s p := by
  rw [factor, factor, map_prod, ← prod_range_reflect
    (fun j => conj ((1 - χ p * phase m j (θ p) * (p:ℂ)^(-conj s))⁻¹)) (m+1)]
  refine prod_congr rfl fun j hj => ?_
  have hχ : conj (χ p) = χ⁻¹ p := MulChar.star_apply' χ _
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel, map_inv₀, map_sub, map_one, map_mul, map_mul, hχ,
    phase_dual _ hj', cpow_dual]

theorem EulerOn.dual {θ : ℕ → ℝ} {m h : ℕ} {χ : DirichletCharacter ℂ h}
    {F : ℂ → ℂ} (hF : EulerOn θ m χ F) :
    EulerOn θ m χ⁻¹ (fun s => conj (F (conj s))) := by
  intro s hs
  exact ((hF (conj s) hs).map (starRingEnd ℂ) Complex.continuous_conj).congr_fun
    (fun p => (factor_dual θ m χ s p).symm)

end GoldbachGL.DeltaEuler
