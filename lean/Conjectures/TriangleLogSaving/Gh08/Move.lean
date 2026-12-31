import Conjectures.TriangleLogSaving.Gh08.Smooth
import Conjectures.TriangleLogSaving.Gh08.Mert

open Finset Filter MeasureTheory
open scoped Topology

namespace AreaH

theorem moving {C D : ℝ} (hcd : C ≤ D) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2)
      (Set.Icc C D ×ˢ Set.Icc (1/5:ℝ) (3/5)))
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ x : ℕ in atTop,
    ∀ z ∈ Set.Icc C D, ∀ a b l r : ℝ, a ∈ Set.Icc (1/5:ℝ) (3/5) →
      b ∈ Set.Icc (1/5:ℝ) (3/5) → l ∈ Set.Icc (1/5:ℝ) (3/5) →
      r ∈ Set.Icc (1/5:ℝ) (3/5) → |l-a| ≤ margin x → |r-b| ≤ margin x →
      a ≤ b + margin x →
    |(∑ p ∈ layer x l r, (1/(p:ℝ)) * g z (lv x p)) -
      ∫ t in a..b, (1/t)*g z t| ≤ ε := by
  let I := Set.Icc (1/5:ℝ) (3/5)
  have hρ : ContinuousOn (fun t : ℝ => 1/t) I :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (show 0 < t by linarith [ht.1]))
  have hbρ (t : ℝ) (ht : t ∈ I) : 0 ≤ 1/t ∧ 1/t ≤ 10 := by
    have hp : 0 < t := by linarith [ht.1]
    exact ⟨by positivity, (div_le_iff₀ hp).2 (by linarith [ht.1])⟩
  obtain ⟨δ, hd, hs⟩ := smooth (by norm_num : (1/5:ℝ) < 3/5) hcd g hg (ε/2) (by positivity)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  let M := 10 * (|K| + 1)
  have hm : 0 < M := by unfold M; positivity
  have ht : Tendsto margin atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [mert δ hd, ht.eventually (gt_mem_nhds (show 0 < ε / (6 * M) by positivity))]
    with x hx hx'
  intro z hz a b l r ha hb hl hr hla hrb hab
  let s := max l r
  have hmp : 0 ≤ margin x := (abs_nonneg _).trans hla
  have hsb : |s - b| ≤ 2 * margin x := by
    rw [abs_le] at hla hrb ⊢
    unfold s
    rcases le_total l r with h | h
    · rw [max_eq_right h]
      constructor <;> linarith
    · rw [max_eq_left h]
      constructor <;> linarith
  have hsi : s ∈ I := ⟨hl.1.trans (le_max_left _ _), max_le hl.2 hr.2⟩
  have eq : layer x l r = layer x l s := by
    ext p
    simp only [layer, mem_filter, s, le_max_iff]
    grind
  have hmain := hs (pool x) (lv x) (fun p => 1/(p:ℝ)) (fun t => 1/t)
    (fun _ _ => by positivity) hρ hbρ hx l s hl.1 (le_max_left _ _) hsi.2 z hz
  change |(∑ p ∈ layer x l s, (1/(p:ℝ)) * g z (lv x p)) -
    ∫ t in l..s, (1/t)*g z t| ≤ ε/2 at hmain
  let F := fun t : ℝ => (1/t) * g z t
  have hgz : ContinuousOn (g z) I :=
    hg.comp (f := fun t : ℝ => (z,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht' => ⟨hz,ht'⟩)
  have hc : ContinuousOn F I := hρ.mul hgz
  have hi (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) : IntervalIntegrable F volume u v :=
    (hc.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  have bound (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) : |∫ t in u..v, F t| ≤ M * |v-u| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t h
    have hti := Set.uIcc_subset_Icc hu hv (Set.uIoc_subset_uIcc h)
    obtain ⟨h₁,h₂⟩ := hbρ t hti
    unfold F M
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h₁]
    exact mul_le_mul h₂ ((hK (z,t) ⟨hz,hti⟩).trans (by linarith [le_abs_self K]))
      (norm_nonneg _) (by norm_num)
  have e₁ := (bound a l ha hl).trans (mul_le_mul_of_nonneg_left hla hm.le)
  have e₂ := (bound b s hb hsi).trans (mul_le_mul_of_nonneg_left hsb hm.le)
  have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi a l ha hl) (hi l s hl hsi)
  have e₄ := intervalIntegral.integral_add_adjacent_intervals (hi a b ha hb) (hi b s hb hsi)
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 6*M)).mp hx'
  rw [eq]
  dsimp [F] at e₁ e₂ e₃ e₄
  rw [abs_le] at e₁ e₂ hmain ⊢
  constructor <;> linarith

end AreaH
