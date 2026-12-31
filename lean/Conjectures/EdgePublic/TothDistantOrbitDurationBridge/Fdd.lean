import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.FddLimit

namespace DistantBridge

open MeasureTheory TothFarBridge TothHeatLine Filter
open scoped Topology Real
noncomputable section

namespace Fdd

variable {d m : ℕ}

lemma test_clamped (p : Paths d) (t : Fin m → ℚ) (u : Fin m → Fin d → ℝ) :
    test t u (clamped 1 p) = test (clip 1 ∘ t) u p := rfl

lemma inv_smul (x : ℝ) (w : ℂ) : x⁻¹ • w = w / (x:ℂ) := by
  rw [Complex.real_smul, Complex.ofReal_inv,div_eq_inv_mul]

lemma pinned_test (R : TothPTL.RWData d) (b : ℝ) (z : Fin d → ℤ)
    (hp : R.ν {ξ | disp R.N ξ b = z} ≠ 0)
    (t : Fin m → ℚ) (u : Fin m → Fin d → ℝ) :
    (∫ p, test t u p ∂(pinned R b z : Measure (Paths d))) =
      atZ R b z (clip 1 ∘ t) u / (R.ν.real {ξ | disp R.N ξ b = z}:ℂ) := by
  refine (pinned_integral R b z hp (meas_test t u)).trans ?_
  refine (inv_smul _ _).trans ?_
  refine congrArg (fun w : ℂ => w / (R.ν.real {ξ | disp R.N ξ b = z}:ℂ)) ?_
  unfold atZ
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  by_cases h : disp R.N ξ b = z
  · exact (ite_eq_left h).trans ((test_clamped _ t u).trans (ite_eq_left h).symm)
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

lemma pinned_char (R : TothPTL.RWData d) (b : ℝ) (z : Fin d → ℤ)
    (hp : R.ν {ξ | disp R.N ξ b = z} ≠ 0)
    (t : Fin m → ℚ) (u : Flat m d) :
    charFun ((pinned R b z).map (project t) : Measure (Flat m d)) u =
      atZ R b z (clip 1 ∘ t) (fun j i => u (j,i)) /
        (R.ν.real {ξ | disp R.N ξ b = z}:ℂ) := by
  exact (char_project (pinned R b z) t u).trans (pinned_test R b z hp t (fun j i => u (j,i)))

lemma drift_project {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    (v : Y d) (t : Fin m → ℚ) (u : Flat m d) :
    charFun ((driftLaw κ v).map (project t) : Measure (Flat m d)) u =
      limitTest (clip 1 ∘ t) (fun j i => u (j,i)) v := by
  rw [char_project,driftLaw,limitLaw_integral (drift_meas v) (meas_test _ _)]
  exact drift_char hκ (t:=clip 1 ∘ t) (fun j => clip_bounds 1 _) (fun j i => u (j,i)) v

lemma test_limit (R : TothPTL.RWData d) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {z : ℕ → Fin d → ℤ} {v : Y d}
    (hz : ∀ i, Tendsto (fun n => (z n i:ℝ)/Real.sqrt (b n)) atTop (𝓝 (v i)))
    (t : Fin m → ℚ) (u : Flat m d) :
    Tendsto (fun n => charFun ((pinned R (b n) (z n)).map (project t) :
      Measure (Flat m d)) u) atTop (𝓝 (limitTest (clip 1 ∘ t) (fun j i => u (j,i)) v)) := by
  obtain ⟨g⟩ := mesh_exists zero_lt_one (t:=clip 1 ∘ t) (fun _ => clip_bounds 1 _)
  have h := integral_limit R g (fun j i => u (j,i)) hb hz
  have hmass := mass_limit R hb hz
  have hp := dens_prod_pos v
  have hne : ((∏ i, dens (v i):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have he := h.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hmass) hne
  rw [mul_div_cancel_right₀ _ hne] at he
  refine he.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0),
    hmass.eventually (lt_mem_nhds hp)] with n hn hpos
  have hpm : 0 < R.ν.real {ξ | disp R.N ξ (b n) = z n} :=
    pos_of_mul_pos_right hpos (by positivity)
  have hpn := (ENNReal.toReal_pos_iff.mp hpm).1.ne'
  have hs : (Real.sqrt (b n):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [Pi.div_apply,Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [pinned_char R (b n) (z n) hpn, mul_div_mul_left _ _ (pow_ne_zero d hs)]

end Fdd

theorem weak {d : ℕ} (_hd : 3 ≤ d) (R : TothPTL.RWData d)
    {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {z : ℕ → Fin d → ℤ} {v : Y d}
    (hz : ∀ i, Tendsto (fun n => (z n i:ℝ)/Real.sqrt (b n)) atTop (𝓝 (v i))) :
    Tendsto (fun n => pinned R (b n) (z n)) atTop (𝓝 (driftLaw κ v)) := by
  refine weak_of_projections fun m t => ProbabilityMeasure.tendsto_of_tendsto_charFun fun u => ?_
  rw [Fdd.drift_project hκ]
  exact Fdd.test_limit R hb hz t u

end
end DistantBridge
