module

public import EHP.UniversalMassBound
public import EHP.PolynomialScaleLength

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace EHP

/-- The universal unit-level bound scales to every target circle, without
requiring any condition on the critical values. -/
theorem inverse_circle_length_le_universal (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (w : ℂ) (T : ℝ) (hT : 0 < T) :
    μH[1] (p.eval ⁻¹' sphere w T) ≤
      ENNReal.ofReal (mobiusUniversalBound p.natDegree * T ^ ((p.natDegree : ℝ)⁻¹)) := by
  let q := p - C w
  let r := T ^ ((p.natDegree : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hT _
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp (by omega) w
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hpow : r ^ q.natDegree = T := by
    rw [hd]
    exact Real.rpow_inv_natCast_pow hT.le (by omega)
  have hset : {z : ℂ | ‖q.eval z‖ = r ^ q.natDegree} = p.eval ⁻¹' sphere w T := by
    ext z
    simp only [hpow, q, eval_sub, eval_C, mem_ofPred_eq, mem_preimage, mem_sphere,
      dist_eq_norm]
  have hs := length_scaleRoots_level q r hr
  rw [hset] at hs
  have hc : ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  have hl : μH[1] (p.eval ⁻¹' sphere w T) =
      ENNReal.ofReal r * length (q.scaleRoots (r : ℂ)⁻¹) := by
    rw [hs, ← mul_assoc, hc, one_mul]
  rw [hl]
  have hb := length_le_mobiusUniversalBound p.natDegree hn (q.scaleRoots (r : ℂ)⁻¹)
    ((monic_scaleRoots_iff _).mpr hq) (by simpa only [natDegree_scaleRoots] using hd)
  calc
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal (mobiusUniversalBound p.natDegree) := by
      gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hr.le]; congr 1; ring

end EHP
