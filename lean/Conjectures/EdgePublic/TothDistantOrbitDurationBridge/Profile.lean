import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.ExpectBase

noncomputable section
namespace DistantBridge

open TothGreen MeasureTheory Filter Topology
open scoped Real

lemma profile_pos {d : ℕ} (hd : 3 ≤ d) (z : ℕ → Fin d → ℤ)
    (hr : Tendsto (fun n => radius (z n)^2) atTop atTop) :
    0 < ∫ x in Set.Ioi (0:ℝ), normalProfile d x := by
  have hpos (x : ℝ) (hx : 0 < x) : 0 < normalProfile d x := by
    unfold normalProfile
    positivity
  have hb (x : ℝ) (hx : 0 < x) : normalProfile d x ≤ Real.exp d * envelope d x := by
    have ht : ∀ᶠ n in atTop, 0 < radius (z n) ∧ 0 < x ∧ 1 ≤ radius (z n)^2*x := by
      filter_upwards [hr.eventually (eventually_ge_atTop (1/x))] with n hn
      change 1/x ≤ radius (z n)^2 at hn
      have hrn : 0 ≤ radius (z n) := Real.sqrt_nonneg _
      have hsq : 0 < radius (z n)^2 := (one_div_pos.mpr hx).trans_le hn
      exact ⟨by nlinarith, hx, (div_le_iff₀ hx).mp hn⟩
    exact le_of_tendsto (scaled_limit (y:=fun _ => x) hx tendsto_const_nhds hr ht)
      (ht.mono fun n hn => scaled_bound (z n) hn.1 hx le_rfl hn.2.2)
  have hi : IntegrableOn (normalProfile d) (Set.Ioi 0) := by
    have hm : Measurable (normalProfile d) := by unfold normalProfile; fun_prop
    apply ((envelope_integrable hd).const_mul (Real.exp d)).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hpos x hx).le]
    exact hb x hx
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hpos x hx).le
  · rw [Set.inter_eq_self_of_subset_right (show Set.Ioi 0 ⊆ Function.support (normalProfile d)
      from fun x hx => (hpos x hx).ne')]
    simpa only [Real.volume_Ioi] using (show (0 : ENNReal) < ⊤ from by simp)

def wanted {d : ℕ} (κ : Measure (W d)) (θ : Y d) (F : ℝ → W d → ℝ) :=
  let h := fun t : ℝ => t^(-((d:ℝ)/2))*Real.exp (-1/(4*t))
  (∫ t in Set.Ioi (0:ℝ), h t * target κ θ F t) / (∫ t in Set.Ioi (0:ℝ), h t)

lemma wanted_eq {d : ℕ} (κ : Measure (W d)) (θ : Y d) (F : ℝ → W d → ℝ) :
    (∫ x in Set.Ioi (0:ℝ), normalProfile d x * target κ θ F x) /
    (∫ x in Set.Ioi (0:ℝ), normalProfile d x) = wanted κ θ F := by
  let C := (4*π)^(-((d:ℝ)/2))
  let h := fun t : ℝ => t^(-((d:ℝ)/2))*Real.exp (-1/(4*t))
  have hC : C ≠ 0 := by unfold C; positivity
  have he (t : ℝ) (ht : 0 < t) : normalProfile d t = C * h t := by
    unfold normalProfile C h
    rw [neg_div, Real.mul_rpow (by positivity) ht.le, mul_assoc]
  have hn : (∫ x in Set.Ioi (0:ℝ), normalProfile d x * target κ θ F x) =
      C * ∫ x in Set.Ioi (0:ℝ), h x * target κ θ F x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [he x hx, mul_assoc]
  have hd : (∫ x in Set.Ioi (0:ℝ), normalProfile d x) =
      C * ∫ x in Set.Ioi (0:ℝ), h x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using he x hx
  rw [hn, hd, mul_div_mul_left _ _ hC]
  rfl

end DistantBridge
end
