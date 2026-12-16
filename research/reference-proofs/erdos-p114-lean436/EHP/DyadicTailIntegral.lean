module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EHP

/-- A power tail is uniformly integrable for measures with a linear
bound on the mass of disks. The proof only uses dyadic annuli. -/
theorem power_tail_lintegral_le (μ : Measure ℂ) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hgrowth : ∀ r > 0, μ (closedBall 0 r) ≤ ENNReal.ofReal (C₀ * r))
    (x R : ℝ) (hx : 0 < x) (hR : 0 < R) :
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
      ENNReal.ofReal (2 * C₀ * R ^ (-x) / (1 - (2 : ℝ) ^ (-x))) := by
  let A : ℕ → Set ℂ := fun k =>
    {w | (2 : ℝ) ^ k * R ≤ ‖w‖ ∧ ‖w‖ < 2 ^ (k + 1) * R}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcover : {w : ℂ | R ≤ ‖w‖} ⊆ ⋃ k, A k := by
    intro w hw
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
      ((le_div_iff₀ hR).mpr (by simpa using hw)) (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨k, (le_div_iff₀ hR).mp hk, (div_lt_iff₀ hR).mp hk'⟩
  let q : ℝ := 2 ^ (-x)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm (k : ℕ) :
      (∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
        ENNReal.ofReal (2 * C₀ * R ^ (-x) * q ^ k) := by
    have hrk : 0 < (2 : ℝ) ^ k * R := by positivity
    have hrk' : 0 < (2 : ℝ) ^ (k + 1) * R := by positivity
    calc
      (∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
          ∫⁻ _w in A k, ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-1 - x)) ∂μ := by
        apply setLIntegral_mono' (hA k)
        intro w hw
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hrk hw.1 (by linarith))
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-1 - x)) *
          ENNReal.ofReal (C₀ * (2 ^ (k + 1) * R)) := by
        rw [setLIntegral_const]
        apply mul_le_mul_of_nonneg_left _ zero_le
        exact (measure_mono (fun w hw =>
          show w ∈ closedBall (0 : ℂ) (2 ^ (k + 1) * R) by
            simpa only [mem_closedBall, dist_zero_right] using hw.2.le)).trans
              (hgrowth _ hrk')
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : -1 - x = -1 + (-x) := by ring
        rw [Real.mul_rpow (by positivity) hR.le, hexp,
          Real.rpow_add (by positivity : (0 : ℝ) < 2 ^ k),
          Real.rpow_add hR, Real.rpow_neg_one, Real.rpow_neg_one,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (k : ℝ) (-x), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          pow_succ]
        dsimp only [q]
        field_simp
  have hs : Summable (fun k : ℕ => 2 * C₀ * R ^ (-x) * q ^ k) :=
    (summable_geometric_of_abs_lt_one (by rwa [abs_of_pos hq0])).mul_left _
  calc
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
        ∫⁻ w in ⋃ k, A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ :=
      lintegral_mono_set hcover
    _ ≤ ∑' k, ∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * C₀ * R ^ (-x) * q ^ k) :=
      tsum_le_tsum hterm
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
        tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_of_pos hq0])]
      rfl

end EHP
