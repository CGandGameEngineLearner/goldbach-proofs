module

public import EHP.RootResidueEnergy
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

noncomputable section

open Finset Complex Filter
open scoped BigOperators Topology

namespace EHP

/-- A square-summable series with its first two coefficients removed
has a sharp bound on the average over a full set of root directions.
Convergence at every sample is an explicit hypothesis. -/
theorem root_series_energy_bound (m : ℕ) [NeZero m] (u : ℕ → ℂ)
    (v : ZMod m → ℂ) (q E : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : Summable (fun k => ‖u k‖ ^ 2)) (hE : (∑' k, ‖u k‖ ^ 2) ≤ E)
    (hv : ∀ ν : ZMod m, HasSum
      (fun k => u k * ((q ^ (k + 2) : ℝ) : ℂ) * ZMod.stdAddChar ((k : ZMod m) * ν)) (v ν)) :
    (∑ ν : ZMod m, ‖v ν‖ ^ 2) ≤ (m : ℝ) * E * q ^ 4 / (1 - q ^ (2 * m)) := by
  classical
  have hqm : q ^ (2 * m) < 1 := pow_lt_one₀ hq0 hq1 (by have := NeZero.pos m; omega)
  have hd : 0 < 1 - q ^ (2 * m) := sub_pos.mpr hqm
  have hlim : Tendsto (fun N => ∑ ν : ZMod m,
      ‖∑ k ∈ Finset.range N, u k * ((q ^ (k + 2) : ℝ) : ℂ) *
        ZMod.stdAddChar ((k : ZMod m) * ν)‖ ^ 2) atTop
      (𝓝 (∑ ν : ZMod m, ‖v ν‖ ^ 2)) :=
    tendsto_finsetSum _ (fun ν _ => (hv ν).tendsto_sum_nat.norm.pow 2)
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro N
  have hweight (r : ZMod m) :
      (∑ k ∈ (Finset.range N).filter (fun k : ℕ => (k : ZMod m) = r),
        ‖((q ^ (k + 2) : ℝ) : ℂ)‖ ^ 2) ≤ q ^ 4 / (1 - q ^ (2 * m)) := by
    have H := geometric_residue_weight_bound m (Finset.range N) r q hq0 hq1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _),
      ← pow_mul, Nat.mul_comm] using H
  have H := finite_root_weighted_energy m (Finset.range N) u
    (fun k => ((q ^ (k + 2) : ℝ) : ℂ)) _ hweight
  refine H.trans ?_
  calc
    (m : ℝ) * (q ^ 4 / (1 - q ^ (2 * m))) * ∑ k ∈ Finset.range N, ‖u k‖ ^ 2 ≤
        (m : ℝ) * (q ^ 4 / (1 - q ^ (2 * m))) * E :=
      mul_le_mul_of_nonneg_left ((hu.sum_le_tsum _ (fun k _ => sq_nonneg _)).trans hE)
        (by positivity)
    _ = _ := by ring

end EHP
