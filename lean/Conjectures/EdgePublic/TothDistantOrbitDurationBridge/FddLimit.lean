import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.FddMass
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.FddCells
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.FddPhase

namespace DistantBridge.Fdd

open MeasureTheory TothFarBridge TothHeatLine Filter
open scoped Topology Real
noncomputable section

variable {d m : ℕ}

lemma point_limit {t : Fin m → ℚ} (g : Mesh 1 t) (u : Fin m → ℝ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {z : ℕ → ℤ} {v : ℝ} (hz : Tendsto (fun n => (z n:ℝ)/Real.sqrt (b n)) atTop (𝓝 v)) :
    Tendsto (fun n => (Real.sqrt (b n) : ℂ) *
      ampZ (z n) (b n*g.width) (shifted (b n) (coeff g.count g.index u))) atTop
      (𝓝 (wave (v * ∑ j, u j * (t j : ℝ)) *
        (Real.exp (-(covariance 1 t u)) : ℂ) * (dens v : ℂ))) := by
  let f := coeff g.count g.index u
  have ha : Tendsto (fun n => g.width * radius (b n) f) atTop (𝓝 1) := by
    have h := ((radius_limit f).comp hb).const_mul g.width
    rw [← g.last, Nat.cast_one] at h
    exact h
  have hq := rescaled_q hb hz ha
  have hp := angle_phase hb hz g.hc f
  rw [show (∑ r, f r) / g.count = ∑ j, u j * (t j:ℝ) from phase_coeff_sum g u] at hp
  have hrad := (((radius_gap g.hc f).comp hb).const_mul g.width).neg
  rw [show g.width * (spread f / (2 * g.count)) = covariance 1 t u from mesh_covariance g u] at hrad
  have he := Real.continuous_exp.continuousAt.tendsto.comp hrad
  refine ((hp.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp he)).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hq)).congr' ?_
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,ampZ,Complex.ofReal_mul]
  have h1 : -(g.width * (2*b n*((g.count:ℝ)-radius (b n) f))) =
      -2*(b n*g.width)*((g.count:ℝ)-radius (b n) f) := by ring
  rw [h1, ← mul_assoc (b n) g.width]
  unfold radius f
  ring

def shiftPhase (t : Fin m → ℚ) (u : Fin m → Fin d → ℝ) (v : Y d) :=
  ∑ i, v i * ∑ j, u j i * (t j:ℝ)

def limitTest (t : Fin m → ℚ) (u : Fin m → Fin d → ℝ) (v : Y d) : ℂ :=
  wave (shiftPhase t u v) * (gaussian 1 t u:ℂ)

def atZ (R : TothPTL.RWData d) (b : ℝ) (z : Fin d → ℤ)
    (t : Fin m → ℚ) (u : Fin m → Fin d → ℝ) : ℂ :=
  ∫ ξ, if disp R.N ξ b = z then test t u (path R.N b ξ) else 0 ∂R.ν

lemma integral_limit (R : TothPTL.RWData d) {t : Fin m → ℚ} (g : Mesh 1 t)
    (u : Fin m → Fin d → ℝ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {z : ℕ → Fin d → ℤ} {v : Y d}
    (hz : ∀ i, Tendsto (fun n => (z n i:ℝ)/Real.sqrt (b n)) atTop (𝓝 (v i))) :
    Tendsto (fun n => (Real.sqrt (b n) : ℂ)^d * atZ R (b n) (z n) t u)
      atTop (𝓝 (limitTest t u v * ((∏ i, dens (v i) : ℝ):ℂ))) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin d))
    (fun i _ => point_limit g (fun j => u j i) hb (z:=fun n => z n i) (hz i))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← wave_sum, ← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib,
    covariance_sum] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  rw [atZ,integral_Z g u hn R.hN_meas R.hN0 R.hN_mono R.hN_law]

lemma drift_char {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    {t : Fin m → ℚ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ (1:ℕ)) (u : Fin m → Fin d → ℝ) (v : Y d) :
    (∫ w, test t u (drift v w) ∂κ) = limitTest t u v := by
  have h (w : W d) : test t u (drift v w) =
      wave (shiftPhase t u v) * test t u (rescale 1 w) := by
    have hs : (∑ j, ∑ i, u j i * drift v w (t j) i) =
        shiftPhase t u v + ∑ j, ∑ i, u j i * rescale 1 w (t j) i := by
      simp only [drift,mul_add,Finset.sum_add_distrib,shiftPhase,Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [test,hs,Complex.ofReal_add,mul_add,Complex.exp_add,mul_comm Complex.I,wave,test]
  simp_rw [h]
  rw [integral_const_mul,law_char hκ 1 m t u zero_lt_one ht]
  rfl

end
end DistantBridge.Fdd
