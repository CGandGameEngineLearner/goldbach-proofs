import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Common
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.FddGauss
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.RefWalkKernel

namespace DistantBridge.Fdd

open MeasureTheory TothFarBridge TothHeatLine Filter
open scoped Topology Real
noncomputable section

variable {d : ℕ}

lemma mass_eq (R : TothPTL.RWData d) {b : ℝ} (hb : 0 < b) (z : Fin d → ℤ) :
    R.ν.real {ξ | disp R.N ξ b = z} = TothGreen.kernel b z := by
  have h := TothCapstone.rw_prob_eq_kernel R.ν R.N R.hN_meas R.hN0 R.hN_mono R.hN_law
    0 z hb
  have he (ξ : R.Ξ) : TothCapstone.rwPos R.N 0 ξ b = disp R.N ξ b := by
    funext i
    simp [TothCapstone.rwPos,disp]
  simp_rw [he,sub_zero] at h
  exact h

lemma mass_limit (R : TothPTL.RWData d) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {z : ℕ → Fin d → ℤ} {v : Y d}
    (hz : ∀ i, Tendsto (fun n => (z n i:ℝ)/Real.sqrt (b n)) atTop (𝓝 (v i))) :
    Tendsto (fun n => (Real.sqrt (b n))^d * R.ν.real {ξ | disp R.N ξ (b n) = z n})
       atTop (𝓝 (∏ i, dens (v i))) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin d))
    (fun i _ => q_limit hb (z:=fun n => z n i) (hz i))
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  rw [mass_eq R hn, TothGreen.kernel, Finset.prod_mul_distrib]
  simp

lemma dens_prod_pos (v : Y d) : 0 < ∏ i, dens (v i) :=
  Finset.prod_pos fun _ _ => dens_pos _

end
end DistantBridge.Fdd
