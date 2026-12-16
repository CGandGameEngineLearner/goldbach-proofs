module

public import EHP.UniformInverseDerivative
public import EHP.InverseLengthGlobal

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set
open scoped Topology ENNReal NNReal Classical

namespace EHP

/-- The total inverse speed has a coefficient-uniform error bound.
The positive variable `s` is the real nth root of the target modulus. -/
theorem inverseSpeed_uniform_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖)
    (s : ℝ) (hs : 0 < s) (hspow : s ^ p.natDegree = ‖w‖) :
    w ∉ criticalValues p ∧ inverseSpeed p w < ⊤ ∧
      |(inverseSpeed p w).toReal - 1 / s ^ (p.natDegree - 1)| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          s ^ (p.natDegree + 1) := by
  have hpos : 0 < p.natDegree := by omega
  have hnR : (p.natDegree : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsR : s ≠ 0 := hs.ne'
  have H (z : ℂ) (hz : p.eval z = w) :=
    inverse_derivative_error_outside_target p hp hn hcenter C₀ hC hc w z hw hz s hs.le hspow
  have hregular : w ∉ criticalValues p := by
    rintro ⟨z, hz, he⟩
    have hnorm := (H z he).2.1
    change p.derivative.eval z = 0 at hz
    simp only [hz, norm_zero, lt_self_iff_false] at hnorm
  have hI : (p.eval ⁻¹' {w}).Finite := fiber_finite p hpos w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  have hcard : Fintype.card (p.eval ⁻¹' {w}) = p.natDegree := by
    rw [Set.fintypeCard_eq_ncard]
    exact regular_fiber_ncard p hpos w hregular
  have hterm (z : p.eval ⁻¹' {w}) :
      ((‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    have hd := (H z.1 z.2).2.1.ne'
    simpa using (norm_ne_zero_iff.mp hd)
  have hfinite : inverseSpeed p w < ⊤ := by
    rw [inverseSpeed, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun z _ => (hterm z).lt_top)
  have hsum : (inverseSpeed p w).toReal =
      ∑ z : p.eval ⁻¹' {w}, 1 / ‖p.derivative.eval z.1‖ := by
    rw [inverseSpeed, tsum_fintype, ENNReal.toReal_sum (fun z _ => hterm z)]
    simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnNorm, one_div]
  refine ⟨hregular, hfinite, ?_⟩
  let b := 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))
  let E := ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
    ((p.natDegree : ℝ) * s ^ (p.natDegree + 1))
  have hsumerr := (Finset.abs_sum_le_sum_abs
    (fun z : p.eval ⁻¹' {w} => 1 / ‖p.derivative.eval z.1‖ - b) Finset.univ).trans
    (Finset.sum_le_sum (fun z _ => (H z.1 z.2).2.2))
  have hb : (∑ _z : p.eval ⁻¹' {w}, b) = 1 / s ^ (p.natDegree - 1) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, b]
    field_simp
  have hE : (∑ _z : p.eval ⁻¹' {w}, E) =
      ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) / s ^ (p.natDegree + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, E]
    field_simp
  rw [Finset.sum_sub_distrib, hb, ← hsum] at hsumerr
  exact hsumerr.trans_eq hE

end EHP
