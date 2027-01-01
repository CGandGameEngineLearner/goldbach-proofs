import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductInput

namespace GPath

open MeasureTheory Filter Topology GPathBridge GPathBridge.RW PSteps

theorem product_limit {d r : ℕ} (hd : 3 ≤ d) (R : TothPTL.RWData d)
    {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    {z : Fin r → Y d} (j : J r) {f : U d r → ℝ} (hf : Test f)
    (s : ℕ → Scene d r) (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0))
    (hz : ∀ i k, Tendsto (fun n => (s n).off i k) atTop (𝓝 (z i k)))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (ω : ∀ n, (s n).I.Ω)
    (hg : ∀ᶠ n in atTop, (s n).Good j (η n) (ω n)) :
    Tendsto (fun n => (s n).value R j f (ω n)) atTop
      (𝓝 (expected (Multi.joint r κ) z j f)) := by
  let C := 1 + ∑ i, |amp j i|
  have hc : 0 < C := by unfold C; positivity
  have hC (i : Fin r) : |amp j i| < C :=
    lt_of_le_of_lt (Finset.single_le_sum (fun i _ => abs_nonneg (amp j i)) (Finset.mem_univ i))
      (by unfold C; linarith)
  have hscale := scale_limit hv hh j
  have hbound : ∀ᶠ n in atTop, ∀ i, |scale (s n) j i| ≤ C := by
    refine eventually_all.mpr fun i => ?_
    exact ((tendsto_pi_nhds.mp hscale i).abs.eventually (gt_mem_nhds (hC i))).mono
      (fun _ h => le_of_lt h)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/(5 + 2*C + 4*r)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : (5 + 2*C + 4*r)*δ = ε := by unfold δ; field_simp
  obtain ⟨m,hM,hm⟩ :=
    ((estimate hd R hκ j s hv hb hh hz hη ω hg hδ).and (eventually_gt_atTop 0)).exists
  have hlim := expected_bound z j hf hδ hc (fun i => (hC i).le) (fun i => (hM i).1)
  have hrow : ∀ᶠ n in atTop, ∀ i,
      (Multi.cond R ((s n).mid j i) ((s n).gap (ω n) i)).real
        (Multi.bad R ((s n).mid j i) (innerTime (s n) j i) m δ) ≤ δ :=
    eventually_all.mpr fun i => (hM i).2
  have hvw := view_limit (P:=fun n => pinRows (s n) R j (ω n)) hf hscale
    (convergence hd R hκ j s hv hb hh hz hη ω hg) (snap_finite zero_lt_one hm)
  have hη' : ∀ᶠ n in atTop, |η n| < δ :=
    hη.abs.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hg, hbound, hrow, hη', positive R j s hv hb hh hz hη ω hg,
    Metric.tendsto_nhds.mp hvw _ hδ] with n hgood hC' hp he hpos hmesh
  have hst := value_bound (s n) R j (ω n) hf hδ hc (hv n) hgood hC' hpos hp
  rw [Real.dist_eq,abs_lt] at hmesh ⊢
  rw [abs_le] at hst hlim
  constructor <;> linarith only [hst,hlim,hmesh,hδε,hδ,he]

end GPath
