import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.RadialEL

/-!
  1D relaxed radial variational problem (V01/paper.md section JT2, part 3):
  Given the Euler-Lagrange multipliers `(v, u, Mc, y)` from `exists_relaxed_EL_multipliers`:
  - `y ≥ 0` on `[r₀, r₁]`, hence `y = r * P` a.e. everywhere.
  - Integral Gronwall & backwards Gronwall (JT4): `y > 0` on `(r₀, r₁)`.
  - Conclusion (`exists_genuine_radial_le_relaxed`).
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal

/-! ### Main theorem of JT2: every relaxed profile dominates a `C^1` genuine radial profile -/

private lemma abs_wPot_le_abs_sub_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |wPot t| ≤ |t - 1| := by
  unfold wPot
  rw [show (1 - t ^ 2) / 2 = (1 + t) / 2 * (1 - t) by ring, abs_mul,
    abs_of_nonneg (by linarith only [h0]), abs_sub_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [h1])

theorem exists_genuine_radial_le_relaxed {ell n r₀ r₁ : ℝ}
    (hell : 0 < ell) (hell1 : ell < 1) (hn : 0 < n) (hr₀ : 0 < r₀) (h01 : r₀ < r₁)
    (v' u' : ℝ → ℝ)
    (hv' : MemLp v' 2 (volume.restrict (Ioc r₀ r₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioc r₀ r₁)))
    (hv0' : ∀ᵐ r ∂(volume.restrict (Ioc r₀ r₁)), 0 ≤ v' r)
    (hf1' : prim r₀ v' r₁ = 1) (ha1' : prim r₀ u' r₁ = n) :
    ∃ (f a vc uc : ℝ → ℝ),
      ContinuousOn vc (Icc r₀ r₁) ∧ ContinuousOn uc (Icc r₀ r₁) ∧
      (∀ r ∈ Icc r₀ r₁, f r = prim r₀ vc r) ∧
      (∀ r ∈ Icc r₀ r₁, a r = prim r₀ uc r) ∧
      (∀ r ∈ Icc r₀ r₁, 0 ≤ vc r) ∧
      f r₀ = 0 ∧ f r₁ = 1 ∧ a r₀ = 0 ∧ a r₁ = n ∧
      (∀ r ∈ Icc r₀ r₁, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ r ∈ Icc r₀ r₁, 0 ≤ a r ∧ a r ≤ n) ∧
      radEnergy ell n r₀ r₁ vc uc ≤ relEnergy ell n r₀ r₁ v' u' := by
  let μI : Measure ℝ := volume.restrict (Ioc r₀ r₁)
  have : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨v, u, Mc, y, hv, hu, hv0, hf1, ha1, hf_bd, ha_bd, hmin_val,
    hfP_int, hg1, hMc_cont, hMc_eq0, hM_eq_Mc, hyc, hy_eq0, hy_le_rP, hv_eq_rP⟩ :=
    exists_relaxed_EL_multipliers hell hell1 hn hr₀ h01 v' u' hv' hu' hv0' hf1' ha1'
  have hv1 := integrableOn_Ioc_of_memLp_two hv
  have hu1 := integrableOn_Ioc_of_memLp_two hu
  let f : ℝ → ℝ := prim r₀ v
  let a : ℝ → ℝ := prim r₀ u
  let q : ℝ → ℝ := fun r => n - a r
  let P : ℝ → ℝ := fun r => max 0 (v r - q r * f r / r)
  let M : ℝ → ℝ := fun r => u r / r - wPot (f r)
  let c : ℝ := 1 - ell
  have hc_pos : 0 < c := sub_pos.mpr hell1
  let z : ℝ → ℝ := fun r => Mc r + c * wPot (f r)
  let g : ℝ → ℝ := fun r => -q r * P r + r * f r * z r
  have hfc : ContinuousOn f (Icc r₀ r₁) := prim_continuousOn h01.le hv1
  have hac : ContinuousOn a (Icc r₀ r₁) := prim_continuousOn h01.le hu1
  have hqc : ContinuousOn q (Icc r₀ r₁) := continuousOn_const.sub hac
  have hq_bd : ∀ r ∈ Icc r₀ r₁, 0 ≤ q r ∧ q r ≤ n := fun r hr =>
    ⟨by linarith [(ha_bd r hr).2], by linarith [(ha_bd r hr).1]⟩
  have hzc : ContinuousOn z (Icc r₀ r₁) :=
    hMc_cont.add (continuousOn_const.mul ((continuousOn_const.sub (hfc.pow 2)).div_const 2))
  -- STEP 3: Prove `0 ≤ y r` for all `r ∈ Icc r₀ r₁`!
  have hy_nn : ∀ r ∈ Icc r₀ r₁, 0 ≤ y r := by
    intro s hs; by_contra hlt; push Not at hlt
    let S₁ : Set ℝ := {r₀} ∪ {r ∈ Icc r₀ s | 0 ≤ y r}
    let S₂ : Set ℝ := {r₁} ∪ {r ∈ Icc s r₁ | 0 ≤ y r}
    let α : ℝ := sSup S₁
    let β : ℝ := sInf S₂
    have hS₁_ne : S₁.Nonempty := ⟨r₀, Or.inl rfl⟩
    have hS₁_bdd : BddAbove S₁ := ⟨s, by rintro r (rfl | ⟨hr, _⟩); exact hs.1; exact hr.2⟩
    have hS₂_ne : S₂.Nonempty := ⟨r₁, Or.inl rfl⟩
    have hS₂_bdd : BddBelow S₂ := ⟨s, by rintro r (rfl | ⟨hr, _⟩); exact hs.2; exact hr.1⟩
    have hα_mem : α ∈ Icc r₀ s := ⟨le_csSup hS₁_bdd (Or.inl rfl), csSup_le hS₁_ne (by rintro r (rfl | ⟨hr, _⟩); exact hs.1; exact hr.2)⟩
    have hβ_mem : β ∈ Icc s r₁ := ⟨le_csInf hS₂_ne (by rintro r (rfl | ⟨hr, _⟩); exact hs.2; exact hr.1), csInf_le hS₂_bdd (Or.inl rfl)⟩
    have hα_lt_β : α < β := by
      have hy_s : ∀ᶠ r in nhdsWithin s (Icc r₀ r₁), y r < 0 := (hyc s hs).eventually (gt_mem_nhds hlt)
      obtain ⟨δ, hδ, hprop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hy_s
      by_cases hs1 : s = r₀
      · have hα0 : α = r₀ := le_antisymm (hs1 ▸ hα_mem.2) hα_mem.1
        have hle : r₀ + min δ (r₁ - r₀) / 2 ≤ β := le_csInf hS₂_ne (by
          rintro r (hr_eq | ⟨hr, hyr⟩)
          · rw [hr_eq]; linarith only [min_le_right δ (r₁ - r₀), hδ, lt_min hδ (sub_pos.mpr h01)]
          · by_contra hcr; push Not at hcr
            have hsr' : r₀ ≤ r := hs1 ▸ hr.1
            have := hprop ⟨by
              rw [Metric.mem_ball, Real.dist_eq, hs1, abs_of_nonneg (by linarith only [hsr'])]
              linarith only [hcr, min_le_left δ (r₁ - r₀), hδ, lt_min hδ (sub_pos.mpr h01)],
              ⟨hsr', hr.2⟩⟩
            linarith only [this, hyr])
        have hmin_pos : 0 < min δ (r₁ - r₀) := lt_min hδ (sub_pos.mpr h01)
        linarith only [hmin_pos, hle, hα0]
      · have hs_gt : r₀ < s := lt_of_le_of_ne hs.1 (Ne.symm hs1)
        have hle : α ≤ s - min δ (s - r₀) / 2 := csSup_le hS₁_ne (by
          rintro r (hr_eq | ⟨hr, hyr⟩)
          · rw [hr_eq]; linarith only [min_le_right δ (s - r₀), hδ, lt_min hδ (sub_pos.mpr hs_gt)]
          · by_contra hcr; push Not at hcr
            have := hprop ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith only [hr.2])]; linarith only [hcr, min_le_left δ (s - r₀), hδ, lt_min hδ (sub_pos.mpr hs_gt)], ⟨hr.1, hr.2.trans hs.2⟩⟩
            linarith only [this, hyr])
        linarith only [lt_min hδ (sub_pos.mpr hs_gt), hle, hβ_mem.1]
    have hy_neg_oo : ∀ r ∈ Ioo α β, y r < 0 := by
      intro r hr
      by_contra hge; push Not at hge
      rcases le_total r s with hrs | hrs
      · have := le_csSup hS₁_bdd (Or.inr ⟨⟨hα_mem.1.trans hr.1.le, hrs⟩, hge⟩); linarith [hr.1]
      · have := csInf_le hS₂_bdd (Or.inr ⟨⟨hrs, hr.2.le.trans hβ_mem.2⟩, hge⟩); linarith [hr.2]
    have hv0_oo : ∀ᵐ r ∂(volume.restrict (Ioc α β)), v r = 0 := by
      have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hα_mem.1 hβ_mem.2) (hv0.and hv_eq_rP)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (show ∀ᵐ r : ℝ, r ≠ β by rw [ae_iff]; simp), hsub] with r hr hne ⟨hvr, heq⟩
      by_contra hvne
      have hvp : 0 < v r := lt_of_le_of_ne hvr (Ne.symm hvne)
      have := heq hvp
      have hlt' := hy_neg_oo r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
      have hnn : 0 ≤ r * P r := mul_nonneg (lt_trans hr₀ (lt_of_le_of_lt hα_mem.1 hr.1)).le (le_max_left _ _)
      linarith
    have hP0_oo : ∀ᵐ r ∂(volume.restrict (Ioc α β)), P r = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hv0_oo] with r hr hvz
      have hrm : r ∈ Icc r₀ r₁ := ⟨hα_mem.1.trans hr.1.le, hr.2.trans hβ_mem.2⟩
      dsimp [P]; rw [hvz, zero_sub]
      exact max_eq_left (neg_nonpos.mpr (by positivity [lt_trans hr₀ (lt_of_le_of_lt hα_mem.1 hr.1), (hq_bd r hrm).1, (hf_bd r hrm).1]))
    have hf_const : ∀ r ∈ Icc α β, f r = f α := fun r hr => by
      have h1 : ∫ t in α..r, v t = 0 := by
        rw [intervalIntegral.integral_of_le hr.1]
        exact integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hv0_oo)
      have h2 : f r = f α + ∫ t in α..r, v t := by
        dsimp [f, prim]; rw [intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα_mem.1).mpr (hv1.mono_set (Ioc_subset_Ioc_right (hα_mem.2.trans hs.2))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (hv1.mono_set (Ioc_subset_Ioc hα_mem.1 (hr.2.trans hβ_mem.2))))]
      linarith
    have hMc_const : ∀ r ∈ Icc α β, Mc r = Mc α := fun r hr => by
      have h1 : ∫ t in α..r, f t * P t = 0 := by
        rw [intervalIntegral.integral_of_le hr.1]
        exact integral_eq_zero_of_ae (by filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hP0_oo] with t ht; simp [ht])
      have h2 : Mc r = Mc α + ∫ t in α..r, f t * P t := by
        rw [hMc_eq0 r ⟨hα_mem.1.trans hr.1, hr.2.trans hβ_mem.2⟩, hMc_eq0 α ⟨hα_mem.1, hα_mem.2.trans hs.2⟩, add_assoc]
        congr 1
        exact (intervalIntegral.integral_add_adjacent_intervals
          (f := fun t => f t * P t)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα_mem.1).mpr (hfP_int.mono_set (Ioc_subset_Ioc_right (hα_mem.2.trans hs.2))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (hfP_int.mono_set (Ioc_subset_Ioc hα_mem.1 (hr.2.trans hβ_mem.2))))).symm
      linarith
    have hy_quad : ∀ r ∈ Icc α β, y r = y α + f α * z α * (r ^ 2 - α ^ 2) / 2 := fun r hr => by
      have h1 : ∫ t in α..r, g t = f α * z α * (r ^ 2 - α ^ 2) / 2 := by
        have hcongr : (∫ t in α..r, g t) = ∫ t in α..r, t * (f α * z α) := by
          rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hP0_oo] with t ht hPt
          have htm : t ∈ Icc α β := ⟨ht.1.le, ht.2.trans hr.2⟩
          dsimp [g, z]; rw [hPt, mul_zero, zero_add, hf_const t htm, hMc_const t htm]; ring
        rw [hcongr, intervalIntegral.integral_mul_const]
        have hd : ∀ t : ℝ, HasDerivAt (fun x => x ^ 2 / 2) t t := fun t => by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (continuous_id.intervalIntegrable _ _)]; ring
      have h2 : y r = y α + ∫ t in α..r, g t := by
        rw [hy_eq0 r ⟨hα_mem.1.trans hr.1, hr.2.trans hβ_mem.2⟩, hy_eq0 α ⟨hα_mem.1, hα_mem.2.trans hs.2⟩, add_assoc]
        congr 1
        exact (intervalIntegral.integral_add_adjacent_intervals
          (f := g)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα_mem.1).mpr (hg1.mono_set (Ioc_subset_Ioc_right (hα_mem.2.trans hs.2))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (hg1.mono_set (Ioc_subset_Ioc hα_mem.1 (hr.2.trans hβ_mem.2))))).symm
      linarith
    have hy_α0 : r₀ < α → y α = 0 := fun hgt => by
      have hge : 0 ≤ y α := by
        by_contra hneg; push Not at hneg
        have hev := (hyc α ⟨hα_mem.1, hα_mem.2.trans hs.2⟩).eventually (gt_mem_nhds hneg)
        obtain ⟨δ, hδ, hprop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
        have hle : α ≤ α - min δ (α - r₀) := csSup_le hS₁_ne (by
          rintro r (hr_eq | ⟨hr, hyr⟩)
          · rw [hr_eq]; linarith only [min_le_right δ (α - r₀)]
          · by_contra hcr; push Not at hcr
            have hle_α : r ≤ α := le_csSup hS₁_bdd (Or.inr ⟨hr, hyr⟩)
            have := hprop ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith only [hle_α])]; linarith only [hcr, min_le_left δ (α - r₀), hδ, lt_min hδ (sub_pos.mpr hgt)], ⟨hr.1, hr.2.trans hs.2⟩⟩
            linarith only [this, hyr])
        linarith [lt_min hδ (sub_pos.mpr hgt)]
      have hle : y α ≤ 0 := by
        have ht : Tendsto (fun k : ℕ => α + (β - α) / ((k : ℝ) + 2)) atTop (nhds α) := by
          have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (nhds 0) :=
            by simpa [Function.comp_def, one_div, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          have h2 : Tendsto (fun k : ℕ => (β - α) * ((k : ℝ) + 2)⁻¹) atTop (nhds ((β - α) * 0)) := h1.const_mul (β - α)
          rw [mul_zero] at h2
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := α)).add h2
        have hstep_pos : ∀ k : ℕ, 0 < (β - α) / ((k : ℝ) + 2) := fun k => div_pos (sub_pos.mpr hα_lt_β) (by positivity)
        have hstep_lt : ∀ k : ℕ, (β - α) / ((k : ℝ) + 2) < β - α := fun k =>
          div_lt_self (sub_pos.mpr hα_lt_β) (by linarith [Nat.cast_nonneg k (α := ℝ)])
        exact le_of_tendsto ((hyc α ⟨hα_mem.1, hα_mem.2.trans hs.2⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall fun k =>
            ⟨by linarith [hα_mem.1, hstep_pos k], by linarith [hβ_mem.2, hstep_lt k]⟩)))
          (Eventually.of_forall fun k => (hy_neg_oo _ ⟨by linarith [hstep_pos k], by linarith [hstep_lt k]⟩).le)
      linarith
    have hy_β0 : β < r₁ → y β = 0 := fun hltβ => by
      have hge : 0 ≤ y β := by
        by_contra hneg; push Not at hneg
        have hev := (hyc β ⟨hs.1.trans hβ_mem.1, hβ_mem.2⟩).eventually (gt_mem_nhds hneg)
        obtain ⟨δ, hδ, hprop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
        have hle : β + min δ (r₁ - β) ≤ β := le_csInf hS₂_ne (by
          rintro r (rfl | ⟨hr, hyr⟩)
          · linarith [min_le_right δ (r - β)]
          · by_contra hcr; push Not at hcr
            have hge_β : β ≤ r := csInf_le hS₂_bdd (Or.inr ⟨hr, hyr⟩)
            have := hprop ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [min_le_left δ (r₁ - β)], ⟨hs.1.trans hr.1, hr.2⟩⟩
            linarith)
        linarith [lt_min hδ (sub_pos.mpr hltβ)]
      have hle : y β ≤ 0 := by
        have ht : Tendsto (fun k : ℕ => β - (β - α) / ((k : ℝ) + 2)) atTop (nhds β) := by
          have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (nhds 0) :=
            by simpa [Function.comp_def, one_div, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          have h2 : Tendsto (fun k : ℕ => (β - α) * ((k : ℝ) + 2)⁻¹) atTop (nhds ((β - α) * 0)) := h1.const_mul (β - α)
          rw [mul_zero] at h2
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := β)).sub h2
        have hstep_pos : ∀ k : ℕ, 0 < (β - α) / ((k : ℝ) + 2) := fun k => div_pos (sub_pos.mpr hα_lt_β) (by positivity)
        have hstep_lt : ∀ k : ℕ, (β - α) / ((k : ℝ) + 2) < β - α := fun k =>
          div_lt_self (sub_pos.mpr hα_lt_β) (by linarith [Nat.cast_nonneg k (α := ℝ)])
        exact le_of_tendsto ((hyc β ⟨hs.1.trans hβ_mem.1, hβ_mem.2⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall fun k =>
            ⟨by linarith [hα_mem.1, hstep_lt k], by linarith [hβ_mem.2, hstep_pos k]⟩)))
          (Eventually.of_forall fun k => (hy_neg_oo _ ⟨by linarith [hstep_lt k], by linarith [hstep_pos k]⟩).le)
      linarith
    have hys_eq : y s = y α + f α * z α * (s ^ 2 - α ^ 2) / 2 := hy_quad s ⟨hα_mem.2, hβ_mem.1⟩
    by_cases hα0 : α = r₀
    · by_cases hβ1 : β = r₁
      · have h := hf_const β ⟨hα_lt_β.le, le_rfl⟩
        rw [hα0, hβ1, show f r₁ = 1 from hf1, show f r₀ = 0 by simp [f, prim]] at h
        norm_num at h
      · have hf0 : f α = 0 := by rw [hα0]; simp [f, prim]
        have h1 := hy_quad β ⟨hα_lt_β.le, le_rfl⟩
        rw [hf0, zero_mul, zero_mul, zero_div, add_zero, hy_β0 (lt_of_le_of_ne hβ_mem.2 hβ1)] at h1
        rw [hf0, zero_mul, zero_mul, zero_div, add_zero, ← h1] at hys_eq; linarith only [hys_eq, hlt]
    · have hya : y α = 0 := hy_α0 (lt_of_le_of_ne hα_mem.1 (Ne.symm hα0))
      by_cases hβ1 : β = r₁
      · have hfα1 : f α = 1 := by have := hf_const β ⟨hα_lt_β.le, le_rfl⟩; rw [hβ1, show f r₁ = 1 from hf1] at this; exact this.symm
        have hw0 : wPot (f α) = 0 := by rw [hfα1]; unfold wPot; norm_num
        have hzα : z α = Mc α := by dsimp [z]; rw [hw0, mul_zero, add_zero]
        have hu_eq : ∀ᵐ r ∂(volume.restrict (Ioc α β)), u r = r * Mc α := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hα_mem.1 hβ_mem.2) hM_eq_Mc] with r hr hM'
          have hrm : r ∈ Icc α β := ⟨hr.1.le, hr.2⟩
          have hrp : r ≠ 0 := (lt_trans hr₀ (lt_of_le_of_lt hα_mem.1 hr.1)).ne'
          have hw' : wPot (f r) = 0 := by rw [hf_const r hrm, hw0]
          rw [hw', sub_zero, hMc_const r hrm] at hM'
          exact ((div_eq_iff hrp).mp hM').trans (mul_comm _ _)
        have ha_diff : n - a α = Mc α * (β ^ 2 - α ^ 2) / 2 := by
          have h1 : ∫ r in α..β, u r = Mc α * (β ^ 2 - α ^ 2) / 2 := by
            rw [intervalIntegral.integral_of_le hα_lt_β.le, integral_congr_ae hu_eq,
              ← intervalIntegral.integral_of_le hα_lt_β.le, intervalIntegral.integral_mul_const]
            have hd : ∀ t : ℝ, HasDerivAt (fun x => x ^ 2 / 2) t t := fun t => by simpa using (hasDerivAt_pow 2 t).div_const 2
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (continuous_id.intervalIntegrable _ _)]; ring
          have h2 : a β = a α + ∫ r in α..β, u r := by
            dsimp [a, prim]; rw [intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα_mem.1).mpr (hu1.mono_set (Ioc_subset_Ioc_right (hα_mem.2.trans hs.2))))
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα_lt_β.le).mpr (hu1.mono_set (Ioc_subset_Ioc hα_mem.1 hβ_mem.2)))]
          have h2' : n = a α + ∫ r in α..β, u r := by
            have h3 : a β = n := by rw [hβ1]; exact ha1
            linarith only [h2, h3]
          linarith only [h1, h2']
        have hMc_nn : 0 ≤ Mc α := by
          have hα_pos : 0 < α := lt_of_lt_of_le hr₀ hα_mem.1
          have hpos_d : 0 < β ^ 2 - α ^ 2 := by nlinarith only [hα_lt_β, hα_pos]
          have : 0 ≤ n - a α := (hq_bd α ⟨hα_mem.1, hα_mem.2.trans hs.2⟩).1
          nlinarith only [ha_diff, hpos_d, this]
        rw [hya, hfα1, hzα, one_mul, zero_add] at hys_eq
        have hα_pos : 0 < α := lt_of_lt_of_le hr₀ hα_mem.1
        have hsq_nn : 0 ≤ s ^ 2 - α ^ 2 := by nlinarith only [hα_mem.2, hα_pos]
        have hprod_nn : 0 ≤ Mc α * (s ^ 2 - α ^ 2) / 2 := div_nonneg (mul_nonneg hMc_nn hsq_nn) two_pos.le
        linarith only [hys_eq, hprod_nn, hlt]
      · have hyb : y β = 0 := hy_β0 (lt_of_le_of_ne hβ_mem.2 hβ1)
        have h1 := hy_quad β ⟨hα_lt_β.le, le_rfl⟩; rw [hya, hyb, zero_add] at h1
        have hpos_d : 0 < β ^ 2 - α ^ 2 := by nlinarith only [hα_lt_β, lt_of_lt_of_le hr₀ hα_mem.1]
        have hfza : f α * z α = 0 := by
          have : f α * z α * (β ^ 2 - α ^ 2) = 0 := by linarith only [h1]
          exact (mul_eq_zero.mp this).resolve_right hpos_d.ne'
        rw [hya, hfza, zero_mul, zero_div, add_zero] at hys_eq; linarith only [hys_eq, hlt]
  -- Hence `y = r * P` a.e. everywhere on `Ioc r₀ r₁`!
  have hy_eq_rP : ∀ᵐ r ∂μI, y r = r * P r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hv0, hy_le_rP, hv_eq_rP] with r hr hvr hle heq
    by_cases hvp : 0 < v r
    · exact heq hvp
    · have hvz : v r = 0 := le_antisymm (le_of_not_gt hvp) hvr
      have hrm : r ∈ Icc r₀ r₁ := Ioc_subset_Icc_self hr
      have hP0 : P r = 0 := by
        dsimp [P]; rw [hvz, zero_sub]
        exact max_eq_left (neg_nonpos.mpr (by positivity [lt_trans hr₀ hr.1, (hq_bd r hrm).1, (hf_bd r hrm).1]))
      change y r ≤ r * P r at hle
      rw [hP0, mul_zero] at hle ⊢; exact le_antisymm hle (hy_nn r hrm)
  -- Redefine smooth `P_c := y / r`, `vc := (y + q f) / r`? Careful: `v ≤ (y + q f) / r` a.e., equality where `y > 0`!
  have hv_le_rhs : ∀ᵐ r ∂μI, v r ≤ y r / r + q r * f r / r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hy_eq_rP] with r hr heq
    have hrp : 0 < r := lt_trans hr₀ hr.1
    have h1 : v r - q r * f r / r ≤ P r := le_max_right 0 _
    have h2 : P r = y r / r := by rw [heq]; field_simp [hrp.ne']
    linarith
  have hv_eq_rhs : ∀ᵐ r ∂μI, 0 < y r → v r = y r / r + q r * f r / r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hy_eq_rP] with r hr heq hyp
    have hrp : 0 < r := lt_trans hr₀ hr.1
    have hPp : 0 < P r := pos_of_mul_pos_right (by linarith [heq, hyp] : 0 < r * P r) hrp.le
    have hm : P r = v r - q r * f r / r := by
      dsimp [P] at hPp ⊢; by_contra hne
      rw [max_eq_left (le_of_not_ge fun h => hne (max_eq_right h))] at hPp; linarith
    have : P r = y r / r := by rw [heq]; field_simp [hrp.ne']
    linarith
  -- Smooth derivatives: `y' = -q y / r + r f z` and `Mc' = f y / r` EVERYWHERE on `Icc r₀ r₁`!
  let gc : ℝ → ℝ := fun r => -q r * (y r / r) + r * f r * z r
  have hgc_cont : ContinuousOn gc (Icc r₀ r₁) :=
    ((hqc.neg).mul (hyc.div continuousOn_id fun r hr => (lt_of_lt_of_le hr₀ hr.1).ne')).add
      ((continuousOn_id.mul hfc).mul hzc)
  have hy_prim : ∀ r ∈ Icc r₀ r₁, y r = y r₀ + ∫ s in r₀..r, gc s := fun r hr => by
    have heq : ∫ s in r₀..r, g s = ∫ s in r₀..r, gc s := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hy_eq_rP] with s hs hys
      have hsp : s ≠ 0 := (lt_trans hr₀ hs.1).ne'
      dsimp [g, gc]; rw [show P s = y s / s by rw [hys]; field_simp [hsp]]
    have h0 : y r = y r₀ + ∫ s in r₀..r, g s := hy_eq0 r hr
    rw [h0, heq]
  have hy_deriv : ∀ r ∈ Ioo r₀ r₁, HasDerivAt y (gc r) r := fun r hr => by
    have h1 : HasDerivAt (fun t => y r₀ + ∫ s in r₀..t, gc s) (gc r) r := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        ((hgc_cont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ⟨Icc r₀ r₁, Icc_mem_nhds hr.1 hr.2, hgc_cont.aestronglyMeasurable measurableSet_Icc⟩
        (hgc_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))).const_add (y r₀)
    exact h1.congr_of_eventuallyEq (by filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht; exact hy_prim t ht)
  have hMc_prim : ∀ r ∈ Icc r₀ r₁, Mc r = Mc r₀ + ∫ s in r₀..r, f s * (y s / s) := fun r hr => by
    have heq : ∫ s in r₀..r, f s * P s = ∫ s in r₀..r, f s * (y s / s) := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hy_eq_rP] with s hs hys
      have hsp : s ≠ 0 := (lt_trans hr₀ hs.1).ne'
      rw [show P s = y s / s by rw [hys]; field_simp [hsp]]
    have h0 : Mc r = Mc r₀ + ∫ s in r₀..r, f s * P s := hMc_eq0 r hr
    rw [h0, heq]
  -- Useful upper bound on `f(b) - f(a)` and `z(b) - z(a)` for `r₀ ≤ a ≤ b ≤ r₁`!
  have hf_diff_le : ∀ r₂ r₃, r₀ ≤ r₂ → r₂ ≤ r₃ → r₃ ≤ r₁ →
      f r₃ - f r₂ ≤ ∫ s in r₂..r₃, (y s / r₀ + (n / r₀) * f s) := by
    intro r₂ r₃ h2 h23 h3
    have h1 : f r₃ - f r₂ = ∫ s in r₂..r₃, v s := by
      dsimp [f, prim]; linarith [intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr (hv1.mono_set (Ioc_subset_Ioc_right (h23.trans h3))))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h23).mpr (hv1.mono_set (Ioc_subset_Ioc h2 h3)))]
    rw [h1, intervalIntegral.integral_of_le h23, intervalIntegral.integral_of_le h23]
    refine integral_mono_ae (hv1.mono_set (Ioc_subset_Ioc h2 h3))
      (((hyc.div_const r₀).add (continuousOn_const.mul hfc)).integrableOn_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc h2 h3))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h2 h3) hv_le_rhs] with s hs hvs
    have hsm : s ∈ Icc r₀ r₁ := ⟨h2.trans hs.1.le, hs.2.trans h3⟩
    have hsp : 0 < s := lt_of_lt_of_le hr₀ hsm.1
    have h1' : y s / s ≤ y s / r₀ := div_le_div_of_nonneg_left (hy_nn s hsm) hr₀ hsm.1
    have h2' : q s * f s / s ≤ (n / r₀) * f s := by
      rw [div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hq_bd s hsm).2 (hf_bd s hsm).1) hsp.le).trans
        (div_le_div_of_nonneg_left (by positivity [(hf_bd s hsm).1]) hr₀ hsm.1)
    linarith
  have hf_mono : ∀ r₂ r₃, r₀ ≤ r₂ → r₂ ≤ r₃ → r₃ ≤ r₁ → f r₂ ≤ f r₃ := fun r₂ r₃ h2 h23 h3 => by
    have h1 : f r₃ - f r₂ = ∫ s in r₂..r₃, v s := by
      dsimp [f, prim]; linarith [intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr (hv1.mono_set (Ioc_subset_Ioc_right (h23.trans h3))))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h23).mpr (hv1.mono_set (Ioc_subset_Ioc h2 h3)))]
    have hnn : 0 ≤ ∫ s in r₂..r₃, v s := by
      rw [intervalIntegral.integral_of_le h23]
      exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h2 h3) hv0)
    linarith
  have h_inv2_0 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (nhds 0) := by
    simpa [Function.comp_def, one_div, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hzero_right : ∀ rStar ∈ Ioo r₀ r₁, y rStar = 0 →
      (∀ r ∈ Icc rStar r₁, y r = 0 ∧ f r = 1 ∧ Mc r = 0 ∧ a r = n) := by
    intro rStar hrS hyS
    have hmin_y : IsLocalMin y rStar := (eventually_of_mem (Icc_mem_nhds hrS.1 hrS.2) fun r hr => by rw [hyS]; exact hy_nn r hr)
    have hdy0 : gc rStar = 0 := hmin_y.hasDerivAt_eq_zero (hy_deriv rStar hrS)
    have hprod0 : rStar * f rStar * z rStar = 0 := by dsimp [gc] at hdy0; rw [hyS, zero_div, mul_zero, zero_add] at hdy0; exact hdy0
    have hfz0 : f rStar = 0 ∨ z rStar = 0 := by
      have : f rStar * z rStar = 0 := (mul_eq_zero.mp (by linarith : rStar * (f rStar * z rStar) = 0)).resolve_left (lt_trans hr₀ hrS.1).ne'
      exact mul_eq_zero.mp this
    by_cases hfS : f rStar = 0
    · -- Case 1: `f rStar = 0` → Gronwall on `f + y` gives `f r₁ = 0 ≠ 1`!
      obtain ⟨Bz, hBz⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc
      let K := max (1 / r₀) (n / r₀ + r₁ * max Bz 0)
      have hK_nn : 0 ≤ K := (div_nonneg one_pos.le hr₀.le).trans (le_max_left _ _)
      have hstep1 : ∀ r ∈ Icc rStar r₁, f r + y r ≤ K * ∫ s in rStar..r, (f s + y s) := by
        intro r hr
        have hf_l := hf_diff_le rStar r hrS.1.le hr.1 hr.2
        rw [hfS, sub_zero] at hf_l
        have hy_l : y r ≤ ∫ s in rStar..r, r₁ * max Bz 0 * f s := by
          have h1 : y r - y rStar = ∫ s in rStar..r, gc s := by
            rw [hy_prim r ⟨hrS.1.le.trans hr.1, hr.2⟩, hy_prim rStar (Ioo_subset_Icc_self hrS)]
            have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := gc)
              ((hgc_cont.mono (Icc_subset_Icc_right hrS.2.le)).intervalIntegrable_of_Icc hrS.1.le)
              ((hgc_cont.mono (Icc_subset_Icc hrS.1.le hr.2)).intervalIntegrable_of_Icc hr.1)
            linarith only [hadj]
          rw [hyS, sub_zero] at h1; rw [h1]
          exact intervalIntegral.integral_mono_on hr.1
            ((hgc_cont.mono (Icc_subset_Icc hrS.1.le hr.2)).intervalIntegrable_of_Icc hr.1)
            ((continuousOn_const.mul (hfc.mono (Icc_subset_Icc hrS.1.le hr.2))).intervalIntegrable_of_Icc hr.1)
            fun s hs => by
              have hsm : s ∈ Icc r₀ r₁ := ⟨hrS.1.le.trans hs.1, hs.2.trans hr.2⟩
              have hzr : z s ≤ max Bz 0 := (le_abs_self _).trans (by have := (hBz s hsm).trans (le_max_left Bz 0); rwa [Real.norm_eq_abs] at this)
              have hneg : -q s * (y s / s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq_bd s hsm).1) (div_nonneg (hy_nn s hsm) (lt_of_lt_of_le hr₀ hsm.1).le)
              dsimp [gc]
              have h2 : s * f s * z s ≤ r₁ * max Bz 0 * f s := by
                calc s * f s * z s = (s * z s) * f s := by ring
                  _ ≤ (r₁ * max Bz 0) * f s := mul_le_mul_of_nonneg_right (by nlinarith only [hsm.2, lt_of_lt_of_le hr₀ hsm.1, le_max_right Bz 0, hzr]) (hf_bd s hsm).1
              linarith only [hneg, h2]
        have hadd := add_le_add hf_l hy_l
        rw [← intervalIntegral.integral_add
          (f := fun s => y s / r₀ + n / r₀ * f s) (g := fun s => r₁ * max Bz 0 * f s)
          (((hyc.div_const r₀).add (continuousOn_const.mul hfc)).mono (Icc_subset_Icc hrS.1.le hr.2) |>.intervalIntegrable_of_Icc hr.1)
          ((continuousOn_const.mul (hfc.mono (Icc_subset_Icc hrS.1.le hr.2))).intervalIntegrable_of_Icc hr.1)] at hadd
        refine hadd.trans ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hr.1
          ((((hyc.div_const r₀).add (continuousOn_const.mul hfc)).add (continuousOn_const.mul hfc)).mono (Icc_subset_Icc hrS.1.le hr.2) |>.intervalIntegrable_of_Icc hr.1)
          ((continuousOn_const.mul ((hfc.add hyc).mono (Icc_subset_Icc hrS.1.le hr.2))).intervalIntegrable_of_Icc hr.1)
          fun s hs => by
            have hsm : s ∈ Icc r₀ r₁ := ⟨hrS.1.le.trans hs.1, hs.2.trans hr.2⟩
            have hk1 : 1 / r₀ ≤ K := le_max_left _ _
            have hk2 : n / r₀ + r₁ * max Bz 0 ≤ K := le_max_right _ _
            rw [show y s / r₀ = (1 / r₀) * y s by ring]
            calc (1 / r₀) * y s + n / r₀ * f s + r₁ * max Bz 0 * f s
                = (1 / r₀) * y s + (n / r₀ + r₁ * max Bz 0) * f s := by ring
              _ ≤ K * y s + K * f s := add_le_add
                  (mul_le_mul_of_nonneg_right hk1 (hy_nn s hsm))
                  (mul_le_mul_of_nonneg_right hk2 (hf_bd s hsm).1)
              _ = K * (f s + y s) := by ring
      have h0 : ∀ r ∈ Icc rStar r₁, f r + y r = 0 :=
        gronwall_zero_of_le_integral (φ := fun r => f r + y r) hrS.2.le hK_nn
          ((hfc.add hyc).mono (Icc_subset_Icc_left hrS.1.le))
          (fun r hr => add_nonneg (hf_bd r ⟨hrS.1.le.trans hr.1, hr.2⟩).1 (hy_nn r ⟨hrS.1.le.trans hr.1, hr.2⟩))
          hstep1
      have h1 : f r₁ + y r₁ = 0 := h0 r₁ ⟨hrS.2.le, le_rfl⟩
      have hy1_nn : 0 ≤ y r₁ := hy_nn r₁ ⟨h01.le, le_rfl⟩
      have hf1_eq : f r₁ = 1 := hf1
      linarith only [h1, hy1_nn, hf1_eq]
    · -- Case 2: `f rStar > 0` and `z rStar = 0` → Gronwall on `y + max 0 z`!
      have hzS : z rStar = 0 := hfz0.resolve_left hfS
      have hfS_pos : 0 < f rStar := lt_of_le_of_ne (hf_bd rStar (Ioo_subset_Icc_self hrS)).1 (Ne.symm hfS)
      let φ : ℝ → ℝ := fun r => y r + max 0 (z r)
      have hmz_cont : ContinuousOn (fun r => max 0 (z r)) (Icc r₀ r₁) :=
        (continuous_const.max continuous_id).comp_continuousOn hzc
      let K := max r₁ (1 / r₀)
      have hK_nn : 0 ≤ K := (div_nonneg one_pos.le hr₀.le).trans (le_max_right _ _)
      have hstep2 : ∀ r ∈ Icc rStar r₁, φ r ≤ K * ∫ s in rStar..r, φ s := by
        intro r hr
        have hy_l : y r ≤ ∫ s in rStar..r, r₁ * max 0 (z s) := by
          have h1 : y r - y rStar = ∫ s in rStar..r, gc s := by
            rw [hy_prim r ⟨hrS.1.le.trans hr.1, hr.2⟩, hy_prim rStar (Ioo_subset_Icc_self hrS)]
            have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := gc)
              ((hgc_cont.mono (Icc_subset_Icc_right hrS.2.le)).intervalIntegrable_of_Icc hrS.1.le)
              ((hgc_cont.mono (Icc_subset_Icc hrS.1.le hr.2)).intervalIntegrable_of_Icc hr.1)
            linarith only [hadj]
          rw [hyS, sub_zero] at h1; rw [h1]
          exact intervalIntegral.integral_mono_on hr.1
            ((hgc_cont.mono (Icc_subset_Icc hrS.1.le hr.2)).intervalIntegrable_of_Icc hr.1)
            ((continuousOn_const.mul (hmz_cont.mono (Icc_subset_Icc hrS.1.le hr.2))).intervalIntegrable_of_Icc hr.1)
            fun s hs => by
              have hsm : s ∈ Icc r₀ r₁ := ⟨hrS.1.le.trans hs.1, hs.2.trans hr.2⟩
              have hneg : -q s * (y s / s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq_bd s hsm).1) (div_nonneg (hy_nn s hsm) (lt_of_lt_of_le hr₀ hsm.1).le)
              dsimp [gc]
              have : s * f s * z s ≤ r₁ * max 0 (z s) := by
                calc s * f s * z s ≤ s * f s * max 0 (z s) := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (lt_of_lt_of_le hr₀ hsm.1).le (hf_bd s hsm).1)
                  _ ≤ r₁ * 1 * max 0 (z s) := mul_le_mul_of_nonneg_right (mul_le_mul hsm.2 (hf_bd s hsm).2 (hf_bd s hsm).1 (by linarith only [hr₀, h01])) (le_max_left _ _)
                  _ = r₁ * max 0 (z s) := by ring
              linarith only [hneg, this]
        have hz_l : max 0 (z r) ≤ ∫ s in rStar..r, (1 / r₀) * y s := by
          refine max_le (intervalIntegral.integral_nonneg hr.1 fun s hs => mul_nonneg (div_nonneg one_pos.le hr₀.le) (hy_nn s ⟨hrS.1.le.trans hs.1, hs.2.trans hr.2⟩)) ?_
          have hM_diff : Mc r - Mc rStar = ∫ s in rStar..r, f s * (y s / s) := by
            have h1 := hMc_prim r ⟨hrS.1.le.trans hr.1, hr.2⟩
            have h2 := hMc_prim rStar (Ioo_subset_Icc_self hrS)
            have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (f := fun s => f s * (y s / s))
              (((hfc.mul (hyc.div continuousOn_id fun s hs => (lt_of_lt_of_le hr₀ hs.1).ne')).mono (Icc_subset_Icc_right hrS.2.le)).intervalIntegrable_of_Icc hrS.1.le)
              (((hfc.mul (hyc.div continuousOn_id fun s hs => (lt_of_lt_of_le hr₀ hs.1).ne')).mono (Icc_subset_Icc hrS.1.le hr.2)).intervalIntegrable_of_Icc hr.1)
            linarith only [h1, h2, hadj]
          have hw_le : wPot (f r) ≤ wPot (f rStar) := by
            have hfm := hf_mono rStar r hrS.1.le hr.1 hr.2
            have h1 := (hf_bd rStar (Ioo_subset_Icc_self hrS)).1
            unfold wPot; nlinarith only [hfm, h1]
          have hz_le : z r ≤ Mc r - Mc rStar := by
            have h1 : z r = Mc r + c * wPot (f r) := rfl
            have h2 : z rStar = Mc rStar + c * wPot (f rStar) := rfl
            nlinarith only [h1, h2, hzS, hc_pos, hw_le]
          rw [hM_diff] at hz_le
          exact hz_le.trans (intervalIntegral.integral_mono_on hr.1
            (((hfc.mul (hyc.div continuousOn_id fun s hs => (lt_of_lt_of_le hr₀ hs.1).ne')).mono (Icc_subset_Icc hrS.1.le hr.2)).intervalIntegrable_of_Icc hr.1)
            ((continuousOn_const.mul (hyc.mono (Icc_subset_Icc hrS.1.le hr.2))).intervalIntegrable_of_Icc hr.1)
            fun s hs => by
              have hsm : s ∈ Icc r₀ r₁ := ⟨hrS.1.le.trans hs.1, hs.2.trans hr.2⟩
              calc f s * (y s / s) ≤ 1 * (y s / r₀) := mul_le_mul (hf_bd s hsm).2 (div_le_div_of_nonneg_left (hy_nn s hsm) hr₀ hsm.1) (div_nonneg (hy_nn s hsm) (lt_of_lt_of_le hr₀ hsm.1).le) zero_le_one
                _ = (1 / r₀) * y s := by ring)
        have hadd := add_le_add hy_l hz_l
        rw [← intervalIntegral.integral_add
          (f := fun s => r₁ * max 0 (z s)) (g := fun s => 1 / r₀ * y s)
          ((continuousOn_const.mul (hmz_cont.mono (Icc_subset_Icc hrS.1.le hr.2))).intervalIntegrable_of_Icc hr.1)
          ((continuousOn_const.mul (hyc.mono (Icc_subset_Icc hrS.1.le hr.2))).intervalIntegrable_of_Icc hr.1)] at hadd
        refine hadd.trans ?_; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hr.1
          (((continuousOn_const.mul hmz_cont).add (continuousOn_const.mul hyc)).mono (Icc_subset_Icc hrS.1.le hr.2) |>.intervalIntegrable_of_Icc hr.1)
          ((continuousOn_const.mul ((hyc.add hmz_cont).mono (Icc_subset_Icc hrS.1.le hr.2))).intervalIntegrable_of_Icc hr.1)
          fun s hs => by
            have hsm : s ∈ Icc r₀ r₁ := ⟨hrS.1.le.trans hs.1, hs.2.trans hr.2⟩
            change r₁ * max 0 (z s) + 1 / r₀ * y s ≤ K * (y s + max 0 (z s))
            nlinarith only [le_max_left r₁ (1 / r₀), le_max_right r₁ (1 / r₀), hy_nn s hsm, le_max_left (0 : ℝ) (z s)]
      have hφ0 : ∀ r ∈ Icc rStar r₁, φ r = 0 :=
        gronwall_zero_of_le_integral (φ := φ) hrS.2.le hK_nn
          ((hyc.add hmz_cont).mono (Icc_subset_Icc_left hrS.1.le))
          (fun r hr => add_nonneg (hy_nn r ⟨hrS.1.le.trans hr.1, hr.2⟩) (le_max_left _ _))
          hstep2
      have hy0_r : ∀ r ∈ Icc rStar r₁, y r = 0 := fun r hr => by
        have h : y r + max 0 (z r) = 0 := hφ0 r hr
        have hnn_y : 0 ≤ y r := hy_nn r ⟨hrS.1.le.trans hr.1, hr.2⟩
        have hnn_z : 0 ≤ max 0 (z r) := le_max_left 0 (z r)
        linarith only [h, hnn_y, hnn_z]
      have hz0_r : ∀ r ∈ Icc rStar r₁, z r = 0 := by
        have hz_oo : ∀ r ∈ Ioo rStar r₁, z r = 0 := fun r hr => by
          have hd0 : deriv y r = 0 := by
            have hev : ∀ᶠ t in nhds r, y t = 0 := by filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht; exact hy0_r t ht
            simpa using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev |>.deriv
          have h1 := (hy_deriv r ⟨hrS.1.trans hr.1, hr.2⟩).deriv
          rw [hd0] at h1; dsimp [gc] at h1
          rw [hy0_r r (Ioo_subset_Icc_self hr), zero_div, mul_zero, zero_add] at h1
          have hfp : 0 < f r := lt_of_lt_of_le hfS_pos (hf_mono rStar r hrS.1.le hr.1.le hr.2.le)
          exact (mul_eq_zero.mp h1.symm).resolve_left (mul_pos (lt_trans hr₀ (hrS.1.trans hr.1)) hfp).ne'
        intro r hr
        rcases eq_or_lt_of_le hr.1 with hre1 | hgt
        · rw [← hre1]; exact hzS
        · rcases eq_or_lt_of_le hr.2 with hre2 | hlt
          · rw [hre2]
            have hsp : ∀ k : ℕ, 0 < (r₁ - rStar) / ((k : ℝ) + 2) := fun k => div_pos (sub_pos.mpr hrS.2) (by positivity)
            have hsl : ∀ k : ℕ, (r₁ - rStar) / ((k : ℝ) + 2) < r₁ - rStar := fun k =>
              div_lt_self (sub_pos.mpr hrS.2) (by linarith [Nat.cast_nonneg k (α := ℝ)])
            have ht : Tendsto (fun k : ℕ => r₁ - (r₁ - rStar) / ((k : ℝ) + 2)) atTop (nhds r₁) := by
              have h2 : Tendsto (fun k : ℕ => (r₁ - rStar) * ((k : ℝ) + 2)⁻¹) atTop (nhds ((r₁ - rStar) * 0)) :=
                h_inv2_0.const_mul (r₁ - rStar)
              rw [mul_zero] at h2; simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := r₁)).sub h2
            exact tendsto_nhds_unique ((hzc r₁ ⟨h01.le, le_rfl⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall fun k =>
                ⟨by linarith only [hrS.1, hsl k], by linarith only [hsp k]⟩)))
              (tendsto_const_nhds.congr fun k => (hz_oo _ ⟨by linarith only [hsl k], by linarith only [hsp k]⟩).symm)
          · exact hz_oo r ⟨hgt, hlt⟩
      have hMc_const_r : ∀ r ∈ Icc rStar r₁, Mc r = Mc r₁ := fun r hr => by
        have h1 : ∫ s in r..r₁, f s * (y s / s) = 0 :=
          (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => by
            rw [uIcc_of_le hr.2] at hs; rw [hy0_r s ⟨hr.1.trans hs.1, hs.2⟩, zero_div, mul_zero])).trans
            intervalIntegral.integral_zero
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (f := fun s => f s * (y s / s))
          (((hfc.mul (hyc.div continuousOn_id fun s hs => (lt_of_lt_of_le hr₀ hs.1).ne')).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (hrS.1.le.trans hr.1))
          (((hfc.mul (hyc.div continuousOn_id fun s hs => (lt_of_lt_of_le hr₀ hs.1).ne')).mono (Icc_subset_Icc (hrS.1.le.trans hr.1) le_rfl)).intervalIntegrable_of_Icc hr.2)
        have h2' : ∫ s in r₀..r, f s * (y s / s) = ∫ s in r₀..r₁, f s * (y s / s) := by
          rw [h1, add_zero] at h2; exact h2
        rw [hMc_prim r ⟨hrS.1.le.trans hr.1, hr.2⟩, h2', ← hMc_prim r₁ ⟨h01.le, le_rfl⟩]
      have hMc_r1 : Mc r₁ = 0 := by
        have := hz0_r r₁ ⟨hrS.2.le, le_rfl⟩; dsimp [z] at this
        rw [show f r₁ = 1 from hf1, show wPot 1 = 0 by unfold wPot; norm_num, mul_zero, add_zero] at this; exact this
      have hMc0_r : ∀ r ∈ Icc rStar r₁, Mc r = 0 := fun r hr => by rw [hMc_const_r r hr, hMc_r1]
      have hf1_r : ∀ r ∈ Icc rStar r₁, f r = 1 := fun r hr => by
        have := hz0_r r hr; dsimp [z] at this; rw [hMc0_r r hr, zero_add] at this
        have hw0 : wPot (f r) = 0 := (mul_eq_zero.mp this).resolve_left hc_pos.ne'
        unfold wPot at hw0; have := hf_bd r ⟨hrS.1.le.trans hr.1, hr.2⟩; nlinarith
      have han_r : ∀ r ∈ Icc rStar r₁, a r = n := fun r hr => by
        have hdiff : ∫ s in r..r₁, u s = 0 := by
          rw [intervalIntegral.integral_of_le hr.2]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left (hrS.1.le.trans hr.1)) hM_eq_Mc] with s hs hM'
          have hsm : s ∈ Icc rStar r₁ := ⟨hr.1.trans hs.1.le, hs.2⟩
          have hw0 : wPot (f s) = 0 := by rw [hf1_r s hsm]; unfold wPot; norm_num
          rw [hw0, sub_zero, hMc0_r s hsm] at hM'
          exact (div_eq_zero_iff.mp hM').resolve_right (lt_trans hr₀ (lt_of_le_of_lt (hrS.1.le.trans hr.1) hs.1)).ne'
        have h2 : a r₁ = a r + ∫ s in r..r₁, u s := by
          dsimp [a, prim]; rw [intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hrS.1.le.trans hr.1)).mpr (hu1.mono_set (Ioc_subset_Ioc_right hr.2)))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mpr (hu1.mono_set (Ioc_subset_Ioc_left (hrS.1.le.trans hr.1))))]
        rw [show a r₁ = n from ha1, hdiff, add_zero] at h2; exact h2.symm
      exact fun r hr => ⟨hy0_r r hr, hf1_r r hr, hMc0_r r hr, han_r r hr⟩
  -- `y` cannot vanish identically on `Ioo r₀ r₁` (else `f ≡ 0` by Gronwall)!
  have hy_some_pos : ∃ s ∈ Ioo r₀ r₁, 0 < y s := by
    by_contra hall; push Not at hall
    have hstep_pos : ∀ k : ℕ, 0 < (r₁ - r₀) / ((k : ℝ) + 2) := fun k => div_pos (sub_pos.mpr h01) (by positivity)
    have hstep_lt : ∀ k : ℕ, (r₁ - r₀) / ((k : ℝ) + 2) < r₁ - r₀ := fun k =>
      div_lt_self (sub_pos.mpr h01) (by linarith [Nat.cast_nonneg k (α := ℝ)])
    have hy0 : ∀ r ∈ Icc r₀ r₁, y r = 0 := fun r hr => by
      rcases eq_or_lt_of_le hr.1 with hre1 | hgt
      · rw [← hre1]
        have ht : Tendsto (fun k : ℕ => r₀ + (r₁ - r₀) / ((k : ℝ) + 2)) atTop (nhds r₀) := by
          have h2 : Tendsto (fun k : ℕ => (r₁ - r₀) * ((k : ℝ) + 2)⁻¹) atTop (nhds ((r₁ - r₀) * 0)) := h_inv2_0.const_mul (r₁ - r₀)
          rw [mul_zero] at h2; simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := r₀)).add h2
        exact tendsto_nhds_unique ((hyc r₀ ⟨le_rfl, h01.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall fun k =>
            ⟨by linarith only [hstep_pos k], by linarith only [hstep_lt k]⟩)))
          (tendsto_const_nhds.congr fun k =>
            (le_antisymm (hall _ ⟨by linarith only [hstep_pos k], by linarith only [hstep_lt k]⟩)
              (hy_nn _ ⟨by linarith only [hstep_pos k], by linarith only [hstep_lt k]⟩)).symm)
      · rcases eq_or_lt_of_le hr.2 with hre2 | hlt
        · rw [hre2]
          have ht : Tendsto (fun k : ℕ => r₁ - (r₁ - r₀) / ((k : ℝ) + 2)) atTop (nhds r₁) := by
            have h2 : Tendsto (fun k : ℕ => (r₁ - r₀) * ((k : ℝ) + 2)⁻¹) atTop (nhds ((r₁ - r₀) * 0)) := h_inv2_0.const_mul (r₁ - r₀)
            rw [mul_zero] at h2; simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := r₁)).sub h2
          exact tendsto_nhds_unique ((hyc r₁ ⟨h01.le, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall fun k =>
              ⟨by linarith only [hstep_lt k], by linarith only [hstep_pos k]⟩)))
            (tendsto_const_nhds.congr fun k =>
              (le_antisymm (hall _ ⟨by linarith only [hstep_lt k], by linarith only [hstep_pos k]⟩)
                (hy_nn _ ⟨by linarith only [hstep_lt k], by linarith only [hstep_pos k]⟩)).symm)
        · exact le_antisymm (hall r ⟨hgt, hlt⟩) (hy_nn r hr)
    have hf0 := gronwall_zero_of_le_integral h01.le (by positivity : 0 ≤ n / r₀) hfc (fun r hr => (hf_bd r hr).1)
      (fun r hr => by
        have h := hf_diff_le r₀ r le_rfl hr.1 hr.2
        rw [show f r₀ = 0 by simp [f, prim], sub_zero] at h
        refine h.trans_eq ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le hr.1] at hs; rw [hy0 s ⟨hs.1, hs.2.trans hr.2⟩, zero_div, zero_add])
    have := hf0 r₁ ⟨h01.le, le_rfl⟩; rw [show f r₁ = 1 from hf1] at this; norm_num at this
  -- STEP 4: Prove `y r > 0` for all `r ∈ Ioo r₀ r₁` via backwards Gronwall!
  have hy_pos : ∀ r ∈ Ioo r₀ r₁, 0 < y r := by
    obtain ⟨s, hs, hys_pos⟩ := hy_some_pos
    intro r hr; by_contra hle; push Not at hle
    have hyr0 : y r = 0 := le_antisymm hle (hy_nn r (Ioo_subset_Icc_self hr))
    rcases le_total r s with hrs | hsr
    · have hrs' : r < s := lt_of_le_of_ne hrs fun heq => by subst heq; linarith
      have h := (hzero_right r hr hyr0 s ⟨hrs'.le, hs.2.le⟩).1; linarith
    · let S : Set ℝ := {t ∈ Icc s r₁ | y t = 0}
      let rStar : ℝ := sInf S
      have hS_ne : S.Nonempty := ⟨r, ⟨hsr, hr.2.le⟩, hyr0⟩
      have hS_bdd : BddBelow S := ⟨s, fun t ht => ht.1.1⟩
      have hS_closed : IsClosed S :=
        (hyc.mono (Icc_subset_Icc_left hs.1.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hrS_mem : rStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hrS_gt : s < rStar := lt_of_le_of_ne hrS_mem.1.1 fun heq => by
        have h0 : y s = 0 := by rw [heq]; exact hrS_mem.2
        linarith only [h0, hys_pos]
      have hrS_lt : rStar < r₁ := lt_of_le_of_lt (csInf_le hS_bdd ⟨⟨hsr, hr.2.le⟩, hyr0⟩) hr.2
      have h_eq := hzero_right rStar ⟨hs.1.trans hrS_gt, hrS_lt⟩ hrS_mem.2 rStar ⟨le_rfl, hrS_lt.le⟩
      have hy_pos_on : ∀ t ∈ Ico s rStar, 0 < y t := fun t ht =>
        lt_of_le_of_ne (hy_nn t ⟨hs.1.le.trans ht.1, ht.2.le.trans hrS_lt.le⟩) fun h0 => by
          have := csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hrS_lt.le⟩, h0.symm⟩; linarith [ht.2]
      -- Backwards Gronwall on `D(t) = |f t - 1| + |a t - n| + |Mc t| + |y t|` on `[s, rStar]`!
      let D : ℝ → ℝ := fun t => |f t - 1| + |a t - n| + |Mc t| + |y t|
      have hD_cont : ContinuousOn D (Icc s rStar) :=
        ((((hfc.sub continuousOn_const).abs.add (hac.sub continuousOn_const).abs).add hMc_cont.abs).add hyc.abs).mono (Icc_subset_Icc hs.1.le hrS_lt.le)
      obtain ⟨BM, hBM⟩ := isCompact_Icc.exists_bound_of_continuousOn hMc_cont
      obtain ⟨By, hBy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
      have hr1_pos : 0 < r₁ := lt_trans hr₀ h01
      let K : ℝ := (1 / r₀) + (n / r₀) + r₁ + (r₁ * (1 + c)) + (1 / r₀) * (1 + max BM 0 + max By 0) + r₁ * (max BM 0 + 1)
      have hK_nn : 0 ≤ K := by dsimp [K]; positivity
      have hstepD : ∀ t ∈ Icc s rStar, D t ≤ K * ∫ x in t..rStar, D x := fun t ht => by
          have htm : t ∈ Icc r₀ r₁ := ⟨hs.1.le.trans ht.1, ht.2.trans hrS_lt.le⟩
          have hf_eq : 1 - f t = ∫ x in t..rStar, (y x / x + q x * f x / x) := by
            have h1 : f rStar - f t = ∫ x in t..rStar, v x := by
              have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := v)
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le htm.1).mpr (hv1.mono_set (Ioc_subset_Ioc_right htm.2)))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr (hv1.mono_set (Ioc_subset_Ioc htm.1 hrS_lt.le)))
              dsimp [f, prim]; linarith only [hadj]
            rw [h_eq.2.1] at h1; rw [h1, intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc htm.1 hrS_lt.le) hv_eq_rhs,
              ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ rStar by rw [ae_iff]; simp)] with x hx heq hne
            exact heq (hy_pos_on x ⟨ht.1.trans hx.1.le, lt_of_le_of_ne hx.2 hne⟩)
          have ha_eq : n - a t = ∫ x in t..rStar, x * (Mc x + wPot (f x)) := by
            have h1 : a rStar - a t = ∫ x in t..rStar, u x := by
              have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := u)
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le htm.1).mpr (hu1.mono_set (Ioc_subset_Ioc_right htm.2)))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr (hu1.mono_set (Ioc_subset_Ioc htm.1 hrS_lt.le)))
              dsimp [a, prim]; linarith only [hadj]
            rw [h_eq.2.2.2] at h1; rw [h1, intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc htm.1 hrS_lt.le) hM_eq_Mc] with x hx hM'
            have hxp : x ≠ 0 := (lt_trans hr₀ (lt_of_le_of_lt htm.1 hx.1)).ne'
            field_simp [hxp] at hM' ⊢; linarith only [hM']
          have hM_eq : -Mc t = ∫ x in t..rStar, f x * (y x / x) := by
            have h1 := hMc_prim rStar (Ioo_subset_Icc_self ⟨hs.1.trans hrS_gt, hrS_lt⟩)
            have h2 := hMc_prim t htm
            have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (f := fun x => f x * (y x / x))
              (((hfc.mul (hyc.div continuousOn_id fun x hx => (lt_of_lt_of_le hr₀ hx.1).ne')).mono (Icc_subset_Icc_right htm.2)).intervalIntegrable_of_Icc htm.1)
              (((hfc.mul (hyc.div continuousOn_id fun x hx => (lt_of_lt_of_le hr₀ hx.1).ne')).mono (Icc_subset_Icc htm.1 hrS_lt.le)).intervalIntegrable_of_Icc ht.2)
            linarith only [h1, h2, h_eq.2.2.1, hadj]
          have hy_eq : -y t = ∫ x in t..rStar, gc x := by
            have h1 := hy_prim rStar (Ioo_subset_Icc_self ⟨hs.1.trans hrS_gt, hrS_lt⟩)
            have h2 := hy_prim t htm
            have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (f := gc)
              ((hgc_cont.mono (Icc_subset_Icc_right htm.2)).intervalIntegrable_of_Icc htm.1)
              ((hgc_cont.mono (Icc_subset_Icc htm.1 hrS_lt.le)).intervalIntegrable_of_Icc ht.2)
            linarith only [h1, h2, h_eq.1, hadj]
          have hbd1 : |f t - 1| ≤ ∫ x in t..rStar, ((1 / r₀) * |y x| + (1 / r₀) * |a x - n|) := by
            rw [abs_sub_comm, show 1 - f t = _ from hf_eq]
            refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans (intervalIntegral.integral_mono_on ht.2
              (((hyc.div continuousOn_id fun x hx => (lt_of_lt_of_le hr₀ hx.1).ne').add ((hqc.mul hfc).div continuousOn_id fun x hx => (lt_of_lt_of_le hr₀ hx.1).ne')).mono (Icc_subset_Icc htm.1 hrS_lt.le) |>.abs.intervalIntegrable_of_Icc ht.2)
              (((continuousOn_const.mul hyc.abs).add (continuousOn_const.mul (hac.sub continuousOn_const).abs)).mono (Icc_subset_Icc htm.1 hrS_lt.le) |>.intervalIntegrable_of_Icc ht.2)
              fun x hx => by
                have hxm : x ∈ Icc r₀ r₁ := ⟨htm.1.trans hx.1, hx.2.trans hrS_lt.le⟩
                rw [abs_of_nonneg (add_nonneg (div_nonneg (hy_nn x hxm) (lt_of_lt_of_le hr₀ hxm.1).le) (div_nonneg (mul_nonneg (hq_bd x hxm).1 (hf_bd x hxm).1) (lt_of_lt_of_le hr₀ hxm.1).le))]
                have h1 := div_le_div_of_nonneg_left (hy_nn x hxm) hr₀ hxm.1
                have h2 : q x * f x / x ≤ (n - a x) / r₀ :=
                  (div_le_div_of_nonneg_right (mul_le_of_le_one_right (hq_bd x hxm).1 (hf_bd x hxm).2) (lt_of_lt_of_le hr₀ hxm.1).le).trans
                    (div_le_div_of_nonneg_left (hq_bd x hxm).1 hr₀ hxm.1)
                rw [abs_of_nonneg (hy_nn x hxm), abs_sub_comm, abs_of_nonneg (hq_bd x hxm).1]
                linarith only [h1, h2, show y x / r₀ = (1 / r₀) * y x by ring, show (n - a x) / r₀ = (1 / r₀) * (n - a x) by ring])
          have hbd2 : |a t - n| ≤ ∫ x in t..rStar, (r₁ * |Mc x| + r₁ * |f x - 1|) := by
            rw [abs_sub_comm, show n - a t = _ from ha_eq]
            refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans (intervalIntegral.integral_mono_on ht.2
              ((continuousOn_id.mul (hMc_cont.add ((continuousOn_const.sub (hfc.pow 2)).div_const 2))).mono (Icc_subset_Icc htm.1 hrS_lt.le) |>.abs.intervalIntegrable_of_Icc ht.2)
              (((continuousOn_const.mul hMc_cont.abs).add (continuousOn_const.mul (hfc.sub continuousOn_const).abs)).mono (Icc_subset_Icc htm.1 hrS_lt.le) |>.intervalIntegrable_of_Icc ht.2)
              fun x hx => by
                have hxm : x ∈ Icc r₀ r₁ := ⟨htm.1.trans hx.1, hx.2.trans hrS_lt.le⟩
                have hfx := hf_bd x hxm
                have hw : |wPot (f x)| ≤ |f x - 1| := abs_wPot_le_abs_sub_one hfx.1 hfx.2
                rw [abs_mul, abs_of_pos (lt_of_lt_of_le hr₀ hxm.1)]
                have hadd_le : |Mc x + wPot (f x)| ≤ |Mc x| + |f x - 1| :=
                  (abs_add_le (Mc x) (wPot (f x))).trans (by linarith only [hw])
                exact (mul_le_mul hxm.2 hadd_le (abs_nonneg _) hr1_pos.le).trans_eq (by ring))
          have hbd3 : |Mc t| ≤ ∫ x in t..rStar, (1 / r₀) * |y x| := by
            rw [← abs_neg, show -Mc t = _ from hM_eq]
            refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans (intervalIntegral.integral_mono_on ht.2
              ((hfc.mul (hyc.div continuousOn_id fun x hx => (lt_of_lt_of_le hr₀ hx.1).ne')).mono (Icc_subset_Icc htm.1 hrS_lt.le) |>.abs.intervalIntegrable_of_Icc ht.2)
              ((continuousOn_const.mul hyc.abs).mono (Icc_subset_Icc htm.1 hrS_lt.le) |>.intervalIntegrable_of_Icc ht.2)
              fun x hx => by
                have hxm : x ∈ Icc r₀ r₁ := ⟨htm.1.trans hx.1, hx.2.trans hrS_lt.le⟩
                rw [abs_mul, abs_div, abs_of_nonneg (hf_bd x hxm).1, abs_of_pos (lt_of_lt_of_le hr₀ hxm.1)]
                calc f x * (|y x| / x) ≤ 1 * (|y x| / r₀) := mul_le_mul (hf_bd x hxm).2 (div_le_div_of_nonneg_left (abs_nonneg _) hr₀ hxm.1) (div_nonneg (abs_nonneg _) (lt_of_lt_of_le hr₀ hxm.1).le) zero_le_one
                  _ = (1 / r₀) * |y x| := by ring)
          have hbd4 : |y t| ≤ ∫ x in t..rStar, ((max By 0 / r₀) * |a x - n| + r₁ * |Mc x| + r₁ * |f x - 1|) := by
            rw [← abs_neg, show -y t = _ from hy_eq]
            refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans (intervalIntegral.integral_mono_on ht.2
              ((hgc_cont.mono (Icc_subset_Icc htm.1 hrS_lt.le)).abs.intervalIntegrable_of_Icc ht.2)
              ((((continuousOn_const.mul (hac.sub continuousOn_const).abs).add (continuousOn_const.mul hMc_cont.abs)).add
                (continuousOn_const.mul (hfc.sub continuousOn_const).abs)).mono (Icc_subset_Icc htm.1 hrS_lt.le) |>.intervalIntegrable_of_Icc ht.2)
              fun x hx => by
                have hxm : x ∈ Icc r₀ r₁ := ⟨htm.1.trans hx.1, hx.2.trans hrS_lt.le⟩
                have hfx := hf_bd x hxm
                have hyx : |y x| ≤ max By 0 := by have := (hBy x hxm).trans (le_max_left By 0); rwa [Real.norm_eq_abs] at this
                have hzx : |z x| ≤ |Mc x| + |f x - 1| := by
                  dsimp [z]
                  have hw : |wPot (f x)| ≤ |f x - 1| := abs_wPot_le_abs_sub_one hfx.1 hfx.2
                  have htri_z := abs_add_le (Mc x) (c * wPot (f x))
                  rw [abs_mul, abs_of_pos hc_pos] at htri_z
                  have hc1 : c ≤ 1 := by dsimp [c]; linarith only [hell]
                  have hcw : c * |wPot (f x)| ≤ |wPot (f x)| := mul_le_of_le_one_left (abs_nonneg _) hc1
                  linarith only [htri_z, hcw, hw]
                dsimp [gc]; have htri := abs_add_le (-q x * (y x / x)) (x * f x * z x)
                rw [abs_mul, abs_neg, abs_of_nonneg (hq_bd x hxm).1, abs_div, abs_of_pos (lt_of_lt_of_le hr₀ hxm.1), abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hr₀ hxm.1), abs_of_nonneg hfx.1] at htri
                have ht1 : q x * (|y x| / x) ≤ (max By 0 / r₀) * |a x - n| := by
                  rw [abs_sub_comm, abs_of_nonneg (hq_bd x hxm).1]
                  have hdiv := div_le_div₀ (le_max_right By 0) hyx hr₀ hxm.1
                  exact (mul_le_mul_of_nonneg_left hdiv (hq_bd x hxm).1).trans_eq (mul_comm _ _)
                have ht2 : x * f x * |z x| ≤ r₁ * (|Mc x| + |f x - 1|) := by
                  have h1 : x * f x ≤ r₁ := (mul_le_of_le_one_right (lt_of_lt_of_le hr₀ hxm.1).le hfx.2).trans hxm.2
                  exact mul_le_mul h1 hzx (abs_nonneg _) hr1_pos.le
                calc |-q x * (y x / x) + x * f x * z x|
                    ≤ q x * (|y x| / x) + x * f x * |z x| := htri
                  _ ≤ (max By 0 / r₀) * |a x - n| + r₁ * (|Mc x| + |f x - 1|) := add_le_add ht1 ht2
                  _ = (max By 0 / r₀) * |a x - n| + r₁ * |Mc x| + r₁ * |f x - 1| := by ring)
          have hsum := add_le_add (add_le_add (add_le_add hbd1 hbd2) hbd3) hbd4
          have hcomb_i : (∫ x in t..rStar, ((1 / r₀) * |y x| + (1 / r₀) * |a x - n|)) +
              (∫ x in t..rStar, (r₁ * |Mc x| + r₁ * |f x - 1|)) +
              (∫ x in t..rStar, (1 / r₀) * |y x|) +
              (∫ x in t..rStar, ((max By 0 / r₀) * |a x - n| + r₁ * |Mc x| + r₁ * |f x - 1|)) ≤
              K * ∫ x in t..rStar, D x := by
            have hi1 : IntervalIntegrable (fun x => (1 / r₀) * |y x| + (1 / r₀) * |a x - n|) volume t rStar :=
              (((continuousOn_const.mul hyc.abs).add (continuousOn_const.mul (hac.sub continuousOn_const).abs)).mono (Icc_subset_Icc htm.1 hrS_lt.le)).intervalIntegrable_of_Icc ht.2
            have hi2 : IntervalIntegrable (fun x => r₁ * |Mc x| + r₁ * |f x - 1|) volume t rStar :=
              (((continuousOn_const.mul hMc_cont.abs).add (continuousOn_const.mul (hfc.sub continuousOn_const).abs)).mono (Icc_subset_Icc htm.1 hrS_lt.le)).intervalIntegrable_of_Icc ht.2
            have hi3 : IntervalIntegrable (fun x => (1 / r₀) * |y x|) volume t rStar :=
              ((continuousOn_const.mul hyc.abs).mono (Icc_subset_Icc htm.1 hrS_lt.le)).intervalIntegrable_of_Icc ht.2
            have hi4 : IntervalIntegrable (fun x => (max By 0 / r₀) * |a x - n| + r₁ * |Mc x| + r₁ * |f x - 1|) volume t rStar :=
              ((((continuousOn_const.mul (hac.sub continuousOn_const).abs).add (continuousOn_const.mul hMc_cont.abs)).add (continuousOn_const.mul (hfc.sub continuousOn_const).abs)).mono (Icc_subset_Icc htm.1 hrS_lt.le)).intervalIntegrable_of_Icc ht.2
            rw [← intervalIntegral.integral_add (μ := volume) hi1 hi2,
              ← intervalIntegral.integral_add (μ := volume) (hi1.add hi2) hi3,
              ← intervalIntegral.integral_add (μ := volume) ((hi1.add hi2).add hi3) hi4,
              ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on ht.2 (((hi1.add hi2).add hi3).add hi4)
              ((continuousOn_const.mul (hD_cont.mono (Icc_subset_Icc_left ht.1))).intervalIntegrable_of_Icc ht.2) fun x _ => ?_
            have hBM_nn : 0 ≤ max BM 0 := le_max_right BM 0
            have hBy_nn : 0 ≤ max By 0 := le_max_right By 0
            have h1r : 0 < 1 / r₀ := div_pos one_pos hr₀
            have hnr : 0 < n / r₀ := div_pos hn hr₀
            have hK_def : K = (1 / r₀) + (n / r₀) + r₁ + (r₁ * (1 + c)) + (1 / r₀) * (1 + max BM 0 + max By 0) + r₁ * (max BM 0 + 1) := rfl
            have hK1 : 2 * r₁ ≤ K := by nlinarith only [hK_def, hBM_nn, hBy_nn, h1r, hnr, hc_pos, hr1_pos]
            have hK2 : 1 / r₀ + max By 0 / r₀ ≤ K := by
              rw [show max By 0 / r₀ = (1 / r₀) * max By 0 by ring]
              nlinarith only [hK_def, hBM_nn, hBy_nn, h1r, hnr, hc_pos, hr1_pos]
            have hK3 : 2 / r₀ ≤ K := by
              rw [show 2 / r₀ = (1 / r₀) * 2 by ring]
              nlinarith only [hK_def, hBM_nn, hBy_nn, h1r, hnr, hc_pos, hr1_pos]
            dsimp only [D]
            calc 1 / r₀ * |y x| + 1 / r₀ * |a x - n| + (r₁ * |Mc x| + r₁ * |f x - 1|) + 1 / r₀ * |y x| +
                  (max By 0 / r₀ * |a x - n| + r₁ * |Mc x| + r₁ * |f x - 1|)
                = (2 * r₁) * |f x - 1| + (1 / r₀ + max By 0 / r₀) * |a x - n| + (2 * r₁) * |Mc x| + (2 / r₀) * |y x| := by ring
              _ ≤ K * |f x - 1| + K * |a x - n| + K * |Mc x| + K * |y x| := by
                  gcongr
              _ = K * (|f x - 1| + |a x - n| + |Mc x| + |y x|) := by ring
          dsimp [D] at hcomb_i ⊢; linarith only [hsum, hcomb_i]
      have hD0 := gronwall_zero_of_le_integral_back hrS_gt.le hK_nn hD_cont
        (fun t _ => by dsimp [D]; positivity) hstepD
      have hDs := hD0 s ⟨le_rfl, hrS_gt.le⟩
      dsimp [D] at hDs; rw [abs_of_pos hys_pos] at hDs
      linarith only [hDs, abs_nonneg (f s - 1), abs_nonneg (a s - n), abs_nonneg (Mc s), hys_pos]
  -- Conclusion: `vc = (y + q * f) / r` and `uc = r * (Mc + wPot f)` are continuous, `C^1`, and `radEnergy = relEnergy`!
  let vc : ℝ → ℝ := fun r => (y r + q r * f r) / r
  let uc : ℝ → ℝ := fun r => r * (Mc r + wPot (f r))
  have hvc_cont : ContinuousOn vc (Icc r₀ r₁) :=
    (hyc.add (hqc.mul hfc)).div continuousOn_id fun r hr => (lt_of_lt_of_le hr₀ hr.1).ne'
  have huc_cont : ContinuousOn uc (Icc r₀ r₁) :=
    continuousOn_id.mul (hMc_cont.add ((continuousOn_const.sub (hfc.pow 2)).div_const 2))
  have hvc_ae : v =ᵐ[μI] vc := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hv_eq_rhs,
      ae_restrict_of_ae (show ∀ᵐ r : ℝ, r ≠ r₁ by rw [ae_iff]; simp)] with r hr heq hne
    have hsp : r ≠ 0 := (lt_trans hr₀ hr.1).ne'
    have := heq (hy_pos r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩)
    dsimp [vc]; rw [this]; field_simp [hsp]
  have huc_ae : u =ᵐ[μI] uc := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hM_eq_Mc] with r hr hM'
    have hsp : r ≠ 0 := (lt_trans hr₀ hr.1).ne'
    dsimp only [uc]
    exact ((div_eq_iff hsp).mp (eq_add_of_sub_eq hM')).trans (mul_comm _ _)
  have hf_eq_p : ∀ r ∈ Icc r₀ r₁, f r = prim r₀ vc r := fun r hr => by
    dsimp [f, prim]; rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hvc_ae)
  have ha_eq_p : ∀ r ∈ Icc r₀ r₁, a r = prim r₀ uc r := fun r hr => by
    dsimp [a, prim]; rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) huc_ae)
  have hvc_nn : ∀ r ∈ Icc r₀ r₁, 0 ≤ vc r := fun r hr =>
    div_nonneg (add_nonneg (hy_nn r hr) (mul_nonneg (hq_bd r hr).1 (hf_bd r hr).1)) (lt_of_lt_of_le hr₀ hr.1).le
  have hrad_eq_rel : radEnergy ell n r₀ r₁ vc uc = relEnergy ell n r₀ r₁ v u := by
    unfold radEnergy relEnergy
    rw [intervalIntegral.integral_of_le h01.le, intervalIntegral.integral_of_le h01.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hvc_ae, huc_ae, hy_eq_rP] with r hr hv' hu' hy'
    have hrm : r ∈ Icc r₀ r₁ := Ioc_subset_Icc_self hr
    have hrp : 0 < r := lt_trans hr₀ hr.1
    rw [← hf_eq_p r hrm, ← ha_eq_p r hrm, ← hv', ← hu']
    unfold radDens relDens
    have hdiff_nn : 0 ≤ vc r - q r * f r / r := by
      dsimp [vc]; rw [add_div, add_sub_cancel_right]; exact div_nonneg (hy_nn r hrm) hrp.le
    rw [hv', max_eq_right hdiff_nn]
  refine ⟨f, a, vc, uc, hvc_cont, huc_cont, hf_eq_p, ha_eq_p, hvc_nn,
    by simp [f, prim], hf1, by simp [a, prim], ha1, hf_bd, ha_bd, ?_⟩
  rw [hrad_eq_rel]; exact hmin_val

end GeoSmoothTypeOne
