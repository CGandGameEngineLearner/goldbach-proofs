import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Reference
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Scale
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Profile

noncomputable section
namespace DistantBridge
open TothPTL TothGreen MeasureTheory Filter Topology

private lemma carry {a b c k : ℕ → ℝ} {L : ℝ}
    (hp : ∀ n, 0 < k n)
    (ha : Tendsto (fun n => k n * a n) atTop (𝓝 L))
    (hc : Tendsto (fun n => k n * c n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |b n - a n| ≤ c n) :
    Tendsto (fun n => k n * b n) atTop (𝓝 L) := by
  have hh : Tendsto (fun n => k n * (b n - a n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp n)]
    exact mul_le_mul_of_nonneg_left hn (hp n).le
  simpa only [mul_sub,sub_add_cancel,zero_add] using
    (show Tendsto (fun n => k n * (b n - a n) + k n * a n) atTop (𝓝 (0+L)) from hh.add ha)

theorem ratio_limit {d : ℕ} (hd : 3 ≤ d) {κ : Measure (W d)} [IsProbabilityMeasure κ]
    (hκ : IsBridge κ) {θ : Y d} {F : ℝ → W d → ℝ} (hF : Test F)
    {β : ℕ → ℝ} (I : ∀ n, InterchangeData d (β n)) (x y : ℕ → Lat d)
    (hb : ∀ n, 1 < β n) (hb' : Tendsto β atTop atTop)
    (hr : ∀ n, 0 < radius (y n - x n))
    (hz : Tendsto (fun n => radius (y n - x n) / Real.sqrt (β n)) atTop atTop)
    (hh : Tendsto (fun n => radius (y n - x n)^2) atTop atTop)
    (hu : ∀ n, radius (y n - x n) ≤ delta n * Real.sqrt (β n) *
      (err d (β n))^(-(1:ℝ)/((d:ℝ)-2)))
    (hv : ∀ i, Tendsto (fun n => ((y n - x n) i:ℝ) / radius (y n - x n)) atTop (𝓝 (θ i))) :
    (∀ᶠ n in atTop, 0 < realMass (I n) (x n) (y n)) ∧
    Tendsto (fun n => realArg (I n) (x n) (y n) F / realMass (I n) (x n) (y n))
      atTop (𝓝 (wanted κ θ F)) := by
  obtain ⟨R⟩ := rw_exists hd (hb 0).le (I 0)
  obtain ⟨C,b,hC,_,htv⟩ := tv hd
  let k := fun n => factor d (β n) (radius (y n - x n))
  let e := fun n => C * (β n)^(-(d:ℝ)/2) * err d (β n)
  have hk (n) : 0 < k n := mul_pos (zero_lt_one.trans (hb n)) (pow_pos (hr n) _)
  have he : Tendsto (fun n => k n * e n) atTop (𝓝 0) := scale_error hd C hC hb hr hu
  have hcmp : ∀ᶠ n in atTop,
      |realArg (I n) (x n) (y n) F - refArg R (β n) (x n) (y n) F| ≤ e n ∧
      |realMass (I n) (x n) (y n) - refArg R (β n) (x n) (y n) (fun _ _ => 1)| ≤ e n := by
    filter_upwards [hb'.eventually (eventually_ge_atTop b)] with n hn
    have hne : x n ≠ y n := by
      intro hx
      have := hr n
      simp [hx,radius] at this
    exact htv (β n) hn (I n) R (x n) (y n) hne F hF.1 hF.2.1
  have hn := carry (k:=k) (a:=fun n => refArg R (β n) (x n) (y n) F)
    (b:=fun n => realArg (I n) (x n) (y n) F) hk
    (ref_limit hd hκ R hF (x:=x) (y:=y) hb' hz hv) he (hcmp.mono fun _ h => h.1)
  have hm := carry (k:=k) (a:=fun n => refArg R (β n) (x n) (y n) (fun _ _ => 1))
    (b:=fun n => realMass (I n) (x n) (y n)) hk
    (const_limit hd hκ R (x:=x) (y:=y) hb' hz hv) he (hcmp.mono fun _ h => h.2)
  have hp := profile_pos hd (fun n => y n - x n) hh
  constructor
  · filter_upwards [hm.eventually (lt_mem_nhds hp)] with n h
    exact pos_of_mul_pos_right h (hk n).le
  · rw [← wanted_eq]
    refine (hn.div hm hp.ne').congr' ?_
    exact Eventually.of_forall fun n => mul_div_mul_left _ _ (hk n).ne'

end DistantBridge
end
