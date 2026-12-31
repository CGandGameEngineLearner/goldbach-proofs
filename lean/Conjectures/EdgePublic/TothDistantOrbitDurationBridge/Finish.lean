import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Conclude
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Ratio

/- Take all three thresholds along a common sequence. Any failure of
   uniformity would then contradict the normalized mixture limit. -/
namespace DistantBridge
open TothPTL TothGreen Filter Topology MeasureTheory

private lemma rising : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    tendsto_natCast_atTop_atTop

theorem finish {d : ℕ} (hd : 3 ≤ d) (κ : Measure (W d)) [IsProbabilityMeasure κ]
    (hκ : IsBridge κ) : Goal d κ := by
  classical
  intro θ F hm hf hl ε he
  by_contra bad
  have hlarge (n : ℕ) : (1:ℝ) < (n:ℝ)+2 := by
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have fail (n : ℕ) : ∃ β : ℝ, (n:ℝ)+2 ≤ β ∧
      ∃ (I : InterchangeData d β) (x y : Lat d),
      ((n:ℝ)+2) * Real.sqrt β ≤ radius (y-x) ∧
      radius (y-x) ≤ delta n * Real.sqrt β * (err d β)^(-(1:ℝ)/((d:ℝ)-2)) ∧
      (∀ i, |((y-x) i:ℝ)/radius (y-x)-θ i| ≤ delta n) ∧
      ¬ (0 < realMass I x y ∧ |realArg I x y F/realMass I x y - wanted κ θ F| ≤ ε) := by
    by_contra h
    refine bad ⟨(n:ℝ)+2,(n:ℝ)+2,delta n,hlarge n,hlarge n,by unfold delta; positivity,?_⟩
    intro β hb I x y r hlow hu hv
    by_contra hfail
    exact h ⟨β,hb,I,x,y,hlow,hu,hv,hfail⟩
  choose β hb I x y hlow hu hdir hfail using fail
  have hp (n) := (hlarge n).trans_le (hb n)
  have hb' := tendsto_atTop_mono hb rising
  have hr (n) : 0 < radius (y n - x n) := by
    have := zero_lt_one.trans (hp n)
    exact lt_of_lt_of_le (by positivity) (hlow n)
  have hz : Tendsto (fun n => radius (y n - x n) / Real.sqrt (β n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) rising
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans (hp n)))).mpr (hlow n)
  have hh : Tendsto (fun n => radius (y n - x n)^2) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hb'
    exact (Real.sqrt_le_iff.mp ((le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (hlarge n).le).trans (hlow n))).2
  have hv (i) : Tendsto (fun n => ((y n - x n) i:ℝ) / radius (y n - x n)) atTop (𝓝 (θ i)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact hdir n i) scale_delta_lim
  obtain ⟨hpos,hlim⟩ := ratio_limit hd hκ (F:=F) ⟨hm,hf,hl⟩ I x y hp hb' hr hz hh hu hv
  obtain ⟨n,hn,hn'⟩ := (hpos.and (Metric.tendsto_nhds.mp hlim ε he)).exists
  rw [Real.dist_eq] at hn'
  exact hfail n ⟨hn,hn'.le⟩

end DistantBridge
