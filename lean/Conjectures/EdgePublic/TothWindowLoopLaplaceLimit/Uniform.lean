import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Tight
import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Window
import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Law

namespace Loop8
open TothPTL MeasureTheory Filter
open scoped Topology Classical

theorem uniform {d : ℕ} (hd : 3 ≤ d) {κ : Measure (W d)} [IsProbabilityMeasure κ]
    (hκ : IsBridge κ) {D : Set (Y d)} (hm : MeasurableSet D)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hfr : volume (frontier D) = 0)
    (F : ℕ → Paths d → ℝ) (hF : ∀ k, LoopObs.Good (k:=k) (F k))
    (R : RWData d) (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
      |Real.exp (-(∑' j : ℕ, LoopMix.lattice D F (j+1) β R.ν R.N)) -
        Real.exp (-(∑' j : ℕ, LoopMix.window D F (j+1) κ (rescale (j+1))))| ≤ ε := by
  have hB (k : ℕ) (q : ℚ) : Measurable (fun w : W d => rescale k w q) := by
    unfold rescale
    fun_prop
  have h : Tendsto (fun b : ℝ => ∑' j : ℕ, LoopMix.lattice D F (j+1) b R.ν R.N)
      atTop (𝓝 (∑' j : ℕ, LoopMix.window D F (j+1) κ (rescale (j+1)))) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro β hβ
    refine LoopMix.window_limit hd hm hD hfr hF rescale hB (law_char hκ) hβ
      (Z:=fun _ => R.Ξ) (fun _ => R.ν) (fun _ => R.N)
      (fun _ => R.hN_meas) (fun _ => R.hN0) (fun _ => R.hN_mono) (fun _ => R.hN_law) ?_
    intro k hk η hη
    obtain ⟨σ,hs,b₀,hb⟩ := tight hd hk hη
    refine ⟨σ,hs,?_⟩
    filter_upwards [hβ.eventually (eventually_ge_atTop b₀)] with i hi
    exact hb _ hi R.Ξ R.ν R.N R.hN_meas R.hN0 R.hN_mono R.hN_law
  obtain ⟨b,hb⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (Real.continuous_exp.continuousAt.tendsto.comp h.neg) ε he)
  refine ⟨max 2 b,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro β hβ
  exact le_of_lt (by simpa only [Real.dist_eq,Function.comp_apply] using hb β ((le_max_right _ _).trans hβ))

theorem card_bound {d : ℕ} {D : Set (Y d)}
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ), 1 ≤ β → ∀ S : Finset (Lat d),
      (∀ x, x ∈ S ↔ HeatSpace.shrink β x ∈ D) → (S.card : ℝ) ≤ C * β^((d:ℝ)/2) := by
  obtain ⟨C,hC,hs⟩ := HeatSpace.integral_sample_bound hD
  refine ⟨C+1,by positivity,?_⟩
  intro β hβ S hS
  have hp : 0 < β := by linarith
  have h := hs _ hβ (fun _ => 1) (by simp)
  have hc : (∑' x : HeatSpace.X d, if HeatSpace.shrink β x ∈ D then (1:ℝ) else 0) = S.card := by
    rw [tsum_eq_sum (s:=S)]
    · exact (Finset.sum_congr rfl (fun x hx => ite_eq_left ((hS x).mp hx))).trans (by simp)
    · exact fun x hx => ite_eq_right (mt (hS x).mpr hx)
  rw [hc,Real.rpow_neg (by positivity),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hp.le,show (1:ℝ)/2*d = d/2 by ring] at h
  have hc' := (le_abs_self _).trans h
  rw [inv_mul_le_iff₀ (by positivity),mul_comm] at hc'
  exact hc'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Loop8
