
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurFormula
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal


/-!
# Explicit values for GL₂ and GL₃

The checks multiply through by the **deformed** denominator. They remain
valid on the diagonals where the ordinary determinant formula reads 0/0.
-/

noncomputable section
open Finset PowerSeries
namespace LanglandsAutomorphic.GodementJacquetCS.CS

theorem χ_of_identity {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    {μ : Fin n → ℤ} (hμ : Antitone μ) (f : PowerSeries ℂ)
    (h : alternant (deformPow z) 0 * f = alternant (deformPow z) μ) :
    χ z μ = constantCoeff f := by
  apply congrArg constantCoeff
  apply mul_left_cancel₀ (chamber_ne hz)
  rw [divided_spec (deformPow_step hz) (deform_top hz), chamber_on _ hμ,
    chamber_on _ (show Antitone (0 : Fin n → ℤ) from antitone_const)]
  exact h.symm

section RankTwo

variable {z : Fin 2 → ℂ}

theorem χ_two (hz : ∀ i, z i ≠ 0) (k : ℕ) :
    χ z ![(k : ℤ), 0] = ∑ p ∈ antidiagonal k, z 0 ^ p.1 * z 1 ^ p.2 := by
  have hm : Antitone (![(k : ℤ), 0] : Fin 2 → ℤ) := by
    simp [Fin.antitone_iff_succ_le, Fin.forall_fin_succ]
  let f := ∑ p ∈ antidiagonal k, deform z 0 ^ p.1 * deform z 1 ^ p.2
  have hf : constantCoeff f = ∑ p ∈ antidiagonal k, z 0 ^ p.1 * z 1 ^ p.2 := by
    simp only [f, map_sum, map_mul, map_pow, deform_spec]
  rw [← hf]
  apply χ_of_identity hz hm f
  have hp (i : Fin 2) : deformPow z i 0 = 1 := by simpa using deformPow_nat hz i 0
  have hq (i : Fin 2) : deformPow z i 1 = deform z i := by simpa using deformPow_nat hz i 1
  have hk (i : Fin 2) : deformPow z i ((k : ℤ) + 1) = deform z i ^ (k + 1) := by
    simpa using deformPow_nat hz i (k + 1)
  simp [alternant, Matrix.det_fin_two, weylMatrix, hp, hq, hk]
  rw [mul_comm]
  simpa only [f, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.add_sub_cancel]
    using geom_sum₂_mul (deform z 0) (deform z 1) (k+1)

theorem gk_two (q : ℂ) (z : Fin 2 → ℂ) :
    gk q z = 1 - q⁻¹ * z 0 * (z 1)⁻¹ := by
  simp +decide [gk, Fin.prod_univ_two]

theorem cs_two (Q : ℂ) (hz : ∀ i, z i ≠ 0) (k : ℕ) :
    cs Q z ![(k : ℤ), 0] = Q ^ (-(k : ℤ)) * (1 - (Q^2)⁻¹ * z 0 * (z 1)⁻¹) *
      ∑ p ∈ antidiagonal k, z 0 ^ p.1 * z 1 ^ p.2 := by
  rw [cs_value, χ_two hz, gk_two]
  simp +decide [halfModulus, weight, Fin.sum_univ_two]

theorem cs_two_off (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z ![0,1] = 0 := cs_off Q hz _ (by decide)

end RankTwo

section RankThree

variable {z : Fin 3 → ℂ}

/-- Direct expansion of the three by three alternant for a two-row shape. -/
theorem alternant_three (hz : ∀ i, z i ≠ 0) (a b : ℕ) :
    alternant (deformPow z) ![(a : ℤ), (b : ℤ), 0] =
      deform z 0 ^ (a+2) * deform z 1 ^ (b+1) - deform z 0 ^ (a+2) * deform z 2 ^ (b+1)
      - deform z 1 ^ (a+2) * deform z 0 ^ (b+1) + deform z 1 ^ (a+2) * deform z 2 ^ (b+1)
      + deform z 2 ^ (a+2) * deform z 0 ^ (b+1) - deform z 2 ^ (a+2) * deform z 1 ^ (b+1) := by
  have hp (i : Fin 3) : deformPow z i 0 = 1 := by simpa using deformPow_nat hz i 0
  have ha (i : Fin 3) : deformPow z i ((a : ℤ) + 2) = deform z i ^ (a + 2) := by
    simpa using deformPow_nat hz i (a + 2)
  have hb (i : Fin 3) : deformPow z i ((b : ℤ) + 1) = deform z i ^ (b + 1) := by
    simpa using deformPow_nat hz i (b + 1)
  simp [alternant, Matrix.det_fin_three, weylMatrix, hp, ha, hb]

theorem χ_100 (hz : ∀ i, z i ≠ 0) : χ z ![1,0,0] = z 0 + z 1 + z 2 := by
  have h := χ_of_identity hz (μ := ![1,0,0]) (by decide)
    (deform z 0 + deform z 1 + deform z 2)
  have e0 := alternant_three hz 0 0
  have e1 := alternant_three hz 1 0
  simp only [Nat.cast_zero, Nat.cast_one] at e0 e1
  rw [show (0 : Fin 3 → ℤ) = ![0,0,0] by decide, e0, e1] at h
  simpa only [map_add, deform_spec] using h (by ring)

theorem χ_110 (hz : ∀ i, z i ≠ 0) :
    χ z ![1,1,0] = z 0 * z 1 + z 0 * z 2 + z 1 * z 2 := by
  have h := χ_of_identity hz (μ := ![1,1,0]) (by decide)
    (deform z 0 * deform z 1 + deform z 0 * deform z 2 + deform z 1 * deform z 2)
  have e0 := alternant_three hz 0 0
  have e1 := alternant_three hz 1 1
  simp only [Nat.cast_zero, Nat.cast_one] at e0 e1
  rw [show (0 : Fin 3 → ℤ) = ![0,0,0] by decide, e0, e1] at h
  simpa only [map_add, map_mul, deform_spec] using h (by ring)

theorem χ_210 (hz : ∀ i, z i ≠ 0) :
    χ z ![2,1,0] = (z 0 + z 1) * (z 0 + z 2) * (z 1 + z 2) := by
  have h := χ_of_identity hz (μ := ![2,1,0]) (by decide)
    ((deform z 0 + deform z 1) * (deform z 0 + deform z 2) * (deform z 1 + deform z 2))
  have e0 := alternant_three hz 0 0
  have e1 := alternant_three hz 2 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1
  rw [show (0 : Fin 3 → ℤ) = ![0,0,0] by decide, e0, e1] at h
  simpa only [map_add, map_mul, deform_spec] using h (by ring)

theorem gk_three (q : ℂ) (z : Fin 3 → ℂ) :
    gk q z = (1 - q⁻¹ * z 0 * (z 1)⁻¹) * (1 - q⁻¹ * z 0 * (z 2)⁻¹) *
      (1 - q⁻¹ * z 1 * (z 2)⁻¹) := by
  simp +decide [gk, Fin.prod_univ_three]

theorem cs_100 (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z ![1,0,0] = Q ^ (-2 : ℤ) * gk (Q^2) z * (z 0 + z 1 + z 2) := by
  rw [cs_value, χ_100 hz, halfModulus, show weight (![1,0,0] : Fin 3 → ℤ) = -2 by decide]

theorem cs_110 (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z ![1,1,0] = Q ^ (-2 : ℤ) * gk (Q^2) z *
      (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) := by
  rw [cs_value, χ_110 hz, halfModulus, show weight (![1,1,0] : Fin 3 → ℤ) = -2 by decide]

theorem cs_210 (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z ![2,1,0] = Q ^ (-4 : ℤ) * gk (Q^2) z *
      ((z 0 + z 1) * (z 0 + z 2) * (z 1 + z 2)) := by
  rw [cs_value, χ_210 hz, halfModulus, show weight (![2,1,0] : Fin 3 → ℤ) = -4 by decide]

end RankThree

end LanglandsAutomorphic.GodementJacquetCS.CS
