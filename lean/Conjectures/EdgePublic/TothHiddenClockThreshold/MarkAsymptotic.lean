import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkExpected
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l r m : ℕ} {β η ε L I M P c : ℝ}

lemma sc_inf (hd : 3 ≤ d) : Tendsto (fun l => scale (k_param d l)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (kInf hd)))

lemma sc_term (hd : 3 ≤ d) (P : ℝ) :
    Tendsto (fun l => scale (k_param d l) *
      (P / Real.sqrt (k_param d l:ℝ) + P / Real.sqrt (k_param d l:ℝ))) atTop (𝓝 0) := by
  apply ((tendsto_const_nhds (x := P+P)).div_atTop (sc_inf hd)).congr
  intro l
  have hp := scale_pos d l
  have he : scale (k_param d l) ^ 2 = Real.sqrt (k_param d l:ℝ) :=
    Real.sq_sqrt (by positivity)
  change (P+P)/scale (k_param d l) = _
  rw [← he]
  field_simp

lemma total_limit (hd : 3 ≤ d) (m r : ℕ) (ε L P : ℝ) {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun l => 4 * v l + (6 / Real.sqrt (k_param d l:ℝ) +
      total m r (k_param d l) ε L P (u l) (v l))) atTop (𝓝 (2*ε)) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  have hr := (tendsto_const_nhds (x := (r:ℝ))).div_atTop hk
  have hq := Real.tendsto_sqrt_atTop.comp hk
  have hx := (tendsto_const_nhds (x := P)).div_atTop hq
  have hh := (tendsto_const_nhds (x := (6:ℝ))).div_atTop hq
  have h₁ := ((((hx.const_mul (2*(m:ℝ)+12)).add hx).add hx).const_mul L).const_add (2*ε)
  have h₂ := (hr.add (hv.add (sc_term hd P))).const_mul 2
  simpa only [total, Function.comp_def, mul_zero, add_zero, zero_add] using
    (hv.const_mul 4).add (hh.add ((h₁.add (hu.const_mul L)).add h₂))

def small (cut : ℕ → ℕ) (l : ℕ) := min (cut l) (a_loc l)
def large (d : ℕ) (cut : ℕ → ℕ) (l : ℕ) :=
  cut l + ⌊(V d l:ℝ) / scale (k_param d l)⌋₊

lemma medium_limit (hd : 3 ≤ d) (h : HitSmall d β) (root : ∀ l, Fin r → X d l)
    {cut : ℕ → ℕ} (hc : Tendsto cut atTop atTop)
    (hcv : Tendsto (fun l => (cut l:ℝ) / V d l) atTop (𝓝 0)) :
    Tendsto (fun l => avg d l β (med (root l) (small cut l) (large d cut l))) atTop (𝓝 0) := by
  apply med_zero h root
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hc.eventually (eventually_ge_atTop b),
      aInf.eventually (eventually_ge_atTop b)] with l h₁ h₂ using le_min h₁ h₂
  · exact fun l => le_trans (min_le_left _ _) (Nat.le_add_right _ _)
  · simpa only [large, Nat.cast_add, add_div, zero_add] using
      hcv.add (floor_ratio (scale_pos d) (sc_inf hd) d)

lemma finish (hd : 3 ≤ d) (hβ : 0 ≤ β) (h : HitSmall d β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    (hη : Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η))
    {a b : Fin m → Fin r} {root : ∀ l, Fin r → X d l}
    {cut : ℕ → ℕ} (hc : Tendsto cut atTop atTop)
    (hcv : Tendsto (fun l => (cut l:ℝ) / V d l) atTop (𝓝 0))
    {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} (hf : ∀ x y, |f x y| ≤ 1)
    (hI : |I| ≤ 1) {g : ℕ → (Fin r → Fin r → ℕ) → ℝ} (hg : ∀ l j, |g l j| ≤ 1)
    (hR : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ l in atTop, Recomb d l (root l) (small cut l) a b τ f I ε L η) :
    Tendsto (fun l => avg d l β (obs (root l) (cut l) a b τ f I (g l))) atTop (𝓝 0) := by
  have hu : Tendsto (fun l => |eta_L d l β - η|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using ((eta_zero hd h hη).sub_const η).abs
  have hv := medium_limit hd h root hc hcv
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have he : 0 < δ / 4 := by positivity
  obtain ⟨B,hB,hR'⟩ := hR _ he
  have hll := total_limit hd m r (δ/4) B P hu hv
  filter_upwards [sp,hR',hll.eventually (gt_mem_nhds (by linarith : 2*(δ/4) < δ))]
    with l hl hr hh
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (finite_bound hl hβ he.le hB hf hI (hg l) hr (min_le_right _ _)
    (min_le_left _ _) (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hh

end
end Mark783
