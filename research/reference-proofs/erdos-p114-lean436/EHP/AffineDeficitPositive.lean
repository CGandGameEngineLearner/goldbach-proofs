module

public import EHP.LineDeficitPositive
public import EHP.AffineLineScaling
public import EHP.AffineLineChanges
public import EHP.CriticalValueAffine

@[expose] public section

noncomputable section

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem critical_value_power_add_C (n : ℕ) (hn : 2 ≤ n) (v ζ : ℂ)
    (hζ : IsCriticalPoint (X ^ n + C v) ζ) :
    (X ^ n + C v).eval ζ = v := by
  have hnz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (n : ℂ) * ζ ^ (n - 1) = 0 := by
    simpa only [IsCriticalPoint, derivative_add, derivative_X_pow, derivative_C,
      add_zero, eval_mul, eval_C, eval_pow, eval_X] using hζ
  have hz : ζ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left hnz)
  simp [hz, show n ≠ 0 by omega]

theorem criticalValues_power_add_C_diam (n : ℕ) (hn : 2 ≤ n) (v : ℂ) :
    diam (criticalValues (X ^ n + C v)) = 0 := by
  apply diam_subsingleton
  rintro x ⟨ζ, hζ, rfl⟩ y ⟨η, hη, rfl⟩
  exact (critical_value_power_add_C n hn v ζ hζ).trans
    (critical_value_power_add_C n hn v η hη).symm

theorem lineDeficit_pos_of_critical_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hdiam : 0 < diam (criticalValues p)) : 0 < lineDeficit p := by
  apply lineDeficit_pos_of_not_power_plus_constant p hp hn hcenter
  intro he
  have hd := criticalValues_power_add_C_diam p.natDegree hn (p.coeff 0)
  have hz : diam (criticalValues p) = 0 := by rw [he]; exact hd
  linarith

theorem lineDeficit_eq_affine_zero_one (p : ℂ[X]) :
    lineDeficit p = affineLineDeficit p 0 1 := by
  have he (R : ℝ) : affineLineTruncation p 0 1 R = inverseLineTruncation p R := by
    simp only [affineLineTruncation, inverseLineTruncation, zero_add, one_mul]
  simp only [lineDeficit, affineLineDeficit, he]

/-- Strict positivity holds for every affine target line, without any
collinearity assumption on the critical values. -/
theorem affineLineDeficit_pos_of_critical_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hdiam : 0 < diam (criticalValues p)) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    0 < affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < p.natDegree)
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) (by omega : p.natDegree ≠ 0)).mp
      (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hvnorm]; norm_num)
  let q := p - C w₀
  let Q := affineNormalizedPolynomial q v 0
  have hq : q.Monic := hp.sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hdq : q.natDegree = p.natDegree := natDegree_sub_C
  have hdQ : Q.natDegree = p.natDegree :=
    (affineNormalizedPolynomial_natDegree q v 0 hv0).trans hdq
  have hQ : Q.Monic := affineNormalizedPolynomial_monic q hq v 0 hv0
  have hcQ : IsCentered Q := by
    unfold IsCentered
    rw [hdQ]
    simp only [Q, affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul,
      comp_C_mul_X_coeff, q, coeff_sub, coeff_C,
      ite_eq_right (by omega : p.natDegree - 1 ≠ 0)]
    change (v ^ (p - C w₀).natDegree)⁻¹ *
      ((p.coeff (p.natDegree - 1) - 0) * v ^ (p.natDegree - 1)) = 0
    rw [hcenter, sub_self, zero_mul, mul_zero]
  have hdia : diam (criticalValues Q) = diam (criticalValues p) := by
    rw [criticalValues_diam_affineNormalizedPolynomial q v 0 hv0, hvnorm, one_pow,
      inv_one, one_mul]
    simpa only [q, sub_eq_add_neg, ← map_neg] using criticalValues_diam_add_C p (-w₀)
  have hpositive := lineDeficit_pos_of_critical_diameter Q hQ (by omega) hcQ (by rwa [hdia])
  rw [lineDeficit_eq_affine_zero_one Q] at hpositive
  have hs := affineLineDeficit_normalized q hq (by omega) v 0 0 u hv0 hu
  have hdir : normalizedTargetDirection q.natDegree v u = 1 := by
    simp [normalizedTargetDirection, hdq, hv, hvnorm, hu0]
  rw [mul_zero, hdir, hvnorm, inv_one, one_mul] at hs
  change affineLineDeficit Q 0 1 = affineLineDeficit q 0 u at hs
  rw [hs] at hpositive
  have hadd : affineLineDeficit q 0 u = affineLineDeficit p w₀ u := by
    simpa only [q, sub_eq_add_neg, ← map_neg, add_neg_cancel] using
      affineLineDeficit_add_C p (-w₀) w₀ u
  rwa [hadd] at hpositive

end EHP
