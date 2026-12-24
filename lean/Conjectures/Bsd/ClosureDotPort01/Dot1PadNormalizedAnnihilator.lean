import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.Data.Finset.Max
noncomputable section
namespace DOT1.S1PadResidual
open Polynomial
theorem normalizedAnnihilator (p : ℕ) [Fact p.Prime] (x : PadicComplex p)
    (hx : IsAlgebraic (Padic p) x) :
    ∃ F : (PadicInt.subring p)[X], ∃ i : ℕ, F.coeff i = 1 ∧
      F.eval₂ ((algebraMap (Padic p) (PadicComplex p)).comp
        (PadicInt.subring p).subtype) x = 0 := by
  classical
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image f.support
    (fun j => ‖f.coeff j‖) (Polynomial.support_nonempty.mpr hf)
  have hc : f.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  let q := f * C (f.coeff i)⁻¹
  have hcoef (j : ℕ) : ‖q.coeff j‖ ≤ 1 := by
    have hle : ‖f.coeff j‖ ≤ ‖f.coeff i‖ := by
      by_cases hj : j ∈ f.support
      · exact hmax j hj
      · have hz : f.coeff j = 0 := by
          by_contra hn
          exact hj (Polynomial.mem_support_iff.mpr hn)
        rw [hz, norm_zero]
        exact norm_nonneg _
    rw [show q = f * C (f.coeff i)⁻¹ from rfl, coeff_mul_C, norm_mul, norm_inv]
    calc
      ‖f.coeff j‖ * ‖f.coeff i‖⁻¹ ≤ ‖f.coeff i‖ * ‖f.coeff i‖⁻¹ :=
        mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (norm_nonneg _))
      _ = 1 := mul_inv_cancel₀ (norm_pos_iff.mpr hc).ne'
  have hq : (↑q.coeffs : Set (Padic p)) ⊆ PadicInt.subring p := by
    apply Polynomial.coe_coeffs_subset_iff.mpr
    intro j _
    exact (PadicInt.mem_subring_iff p).mpr (hcoef j)
  let F := q.toSubring (PadicInt.subring p) hq
  refine ⟨F, i, ?_, ?_⟩
  · apply Subtype.ext
    change (↑((q.toSubring (PadicInt.subring p) hq).coeff i) : Padic p) = 1
    rw [Polynomial.coeff_toSubring, show q = f * C (f.coeff i)⁻¹ from rfl,
      coeff_mul_C, mul_inv_cancel₀ hc]
  · change (q.toSubring (PadicInt.subring p) hq).eval₂
      ((algebraMap (Padic p) (PadicComplex p)).comp (PadicInt.subring p).subtype) x = 0
    rw [← Polynomial.eval₂_map, Polynomial.map_toSubring]
    change aeval x q = 0
    rw [show q = f * C (f.coeff i)⁻¹ from rfl, map_mul, hfx, zero_mul]
end DOT1.S1PadResidual
