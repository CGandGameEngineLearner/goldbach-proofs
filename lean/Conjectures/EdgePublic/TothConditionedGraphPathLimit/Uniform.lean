import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Ratio

namespace GPath
open GPathBridge MeasureTheory Topology Filter TothPTL

variable {d m r : ℕ}

private lemma rising : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    tendsto_natCast_atTop_atTop

theorem uniform_limit (hd : 3 ≤ d) (m : ℕ)
    {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    (z : Fin r → Y d) {F : J r → U d r → ℝ} (hF : ∀ j, Test (F j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ δ : ℝ, 1 < b₀ ∧ 0 < δ ∧ ∀ (s : Scene d r), b₀ ≤ s.β →
      s.h = delay d m s.β → ∀ T : Finset (Lat d), T.card = m →
      Function.Injective s.a → Function.Injective s.b → (∀ i, s.a i ∈ T ∧ s.b i ∈ T) →
      (∀ i k, |s.off i k - z i k| ≤ δ) →
      0 < s.mass T ∧ |s.arg T F / s.mass T - result (Multi.joint r κ) z F| ≤ ε := by
  classical
  obtain ⟨B,hB⟩ := eventually_atTop.1 (delay_valid hd m)
  by_contra h
  let b (n : ℕ) := max B ((n:ℝ)+2)
  let δ (n : ℕ) := 1/((n:ℝ)+2)
  have fail (n : ℕ) : ∃ (s : Scene d r) (T : Finset (Lat d)), b n ≤ s.β ∧
      s.h = delay d m s.β ∧ T.card = m ∧ Function.Injective s.a ∧ Function.Injective s.b ∧
      (∀ i, s.a i ∈ T ∧ s.b i ∈ T) ∧ (∀ i k, |s.off i k - z i k| ≤ δ n) ∧
      ¬(0 < s.mass T ∧ |s.arg T F / s.mass T - result (Multi.joint r κ) z F| ≤ ε) := by
    by_contra no
    have hlarge : (1:ℝ) < b n := lt_of_lt_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      (le_max_right _ _)
    refine h ⟨b n,δ n,hlarge,by unfold δ; positivity,?_⟩
    intro s hs hh T ht ha he hab hz
    by_contra bad
    exact no ⟨s,T,hs,hh,ht,ha,he,hab,hz,bad⟩
  choose s T hb hh ht ha he hab hz bad using fail
  have hv (n) : (s n).Valid := by
    unfold Scene.Valid
    rw [hh]
    exact hB _ ((le_max_left _ _).trans (hb n))
  have hβ : Tendsto (fun n => (s n).β) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hb n)) rising
  have hdir (i k) : Tendsto (fun n => (s n).off i k) atTop (𝓝 (z i k)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact hz n i k) (rising.const_div_atTop 1)
  obtain ⟨hp,hl⟩ := ratio hd hκ hv hβ hh hdir T ht ha he hab hF
  obtain ⟨n,hn,hn'⟩ := (hp.and (Metric.tendsto_nhds.mp hl ε hε)).exists
  rw [Real.dist_eq] at hn'
  exact bad n ⟨hn,hn'.le⟩

end GPath
