
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurRegular
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurValues


/-!
# Boundary cases of Casselman–Shalika

The Jacquet normalization can vanish. In contrast, the solution with unit
seed exists everywhere on the Satake torus, including repeated parameters.
This distinction is needed when identifying the scalar in uniqueness.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {Q : ℂ} {z : Fin n → ℂ}

theorem unit_seed (Q : ℂ) (hz : ∀ i, z i ≠ 0) : twist Q (χ z) 0 = 1 := by
  rw [twist, halfModulus_zero, χ_zero hz, mul_one]

theorem unit_eigen (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    hecke Q r (twist Q (χ z)) μ = Q ^ (r * (n-r)) * e z r * twist Q (χ z) μ :=
  (eigen_iff hQ μ r _ _).mpr (pieri hz μ hμ r)

theorem cs_seed (Q : ℂ) (z : Fin n → ℂ) (μ : Fin n → ℤ) :
    cs Q z μ = gk (Q^2) z * twist Q (χ z) μ := by
  rw [cs, twist, twist, mul_left_comm]

theorem gk_vanish {q : ℂ} (hq : q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {i j : Fin n} (hij : i < j) (h : z i = q * z j) : gk q z = 0 := by
  apply prod_eq_zero (mem_univ i)
  apply prod_eq_zero (mem_univ j)
  rw [ite_eq_left hij, h,
    inv_mul_cancel_left₀ hq, mul_inv_cancel₀ (hz j), sub_self]

/-- The normalized Jacquet solution itself can be identically zero. -/
theorem cs_vanish (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {i j : Fin n} (hij : i < j) (h : z i = Q^2 * z j) : cs Q z = 0 := by
  funext μ
  rw [cs_seed, gk_vanish (pow_ne_zero 2 hQ) hz hij h, zero_mul, Pi.zero_apply]

/-- Check a repeated root directly: the ordinary denominator vanishes,
while the specialized character on the kth symmetric power is k+1. -/
theorem repeated_two (k : ℕ) :
    weyl (fun _ : Fin 2 => (1 : ℂ)) 0 = 0 ∧
    χ (fun _ : Fin 2 => (1 : ℂ)) ![(k : ℤ), 0] = (k + 1 : ℂ) := by
  constructor
  · simp [weyl, Matrix.det_fin_two]
  · rw [χ_two (z := fun _ => 1) (fun _ => one_ne_zero)]
    simp

end LanglandsAutomorphic.GodementJacquetCS.CS
