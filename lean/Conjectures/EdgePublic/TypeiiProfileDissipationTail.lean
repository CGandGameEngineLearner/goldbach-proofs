import Mathlib

open MeasureTheory Set Filter

theorem Conjectures.EdgePublic.TypeiiProfileDissipationTail : (by
  classical
  exact (∀ (H D : ℝ → ℝ) (c C a : ℝ), 0 < c → 0 ≤ C → 1 ≤ a →
  ContinuousOn H (Set.Ici a) →
  (∀ s : ℝ, a ≤ s → 0 ≤ H s) →
  (∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ici a)), c * H s ^ 2 ≤ D s) →
  (∀ s t : ℝ, a ≤ s → s ≤ t →
    IntervalIntegrable D MeasureTheory.volume s t ∧
    H t - H s + (∫ u in s..t, D u) / 2 ≤ C * (1/s - 1/t)) →
  ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, a ≤ s →
    MeasureTheory.IntegrableOn D (Set.Ioi s) ∧
    H s + (∫ u in Set.Ioi s, D u) ≤ K/s)) := by
  intro H D c C a hc hC ha hcont hH hD hflow
  have ha' : 0 < a := by linarith
  have hD0 : ∀ᵐ u ∂volume.restrict (Ici a), 0 ≤ D u :=
    hD.mono fun u hu => (mul_nonneg hc.le (sq_nonneg (H u))).trans hu
  have hpos {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) : 0 ≤ ∫ u in s..t, D u := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst
    exact ae_restrict_of_ae_restrict_of_subset (fun _ hu => hs.trans hu.1) hD0
  have hbound {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) :
      H t - H s + (∫ u in s..t, D u) / 2 ≤ C / s := by
    apply (hflow s t hs hst).2.trans
    rw [mul_sub, mul_one_div, mul_one_div]
    exact sub_le_self _ (div_nonneg hC (ha'.le.trans (hs.trans hst)))
  let B := max (2 * a * (H a + C / a)) (max (4 * C) (24 / c))
  have hB : 0 < B :=
    lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 24) hc)
      ((le_max_right _ _).trans (le_max_right _ _))
  have hdecay (s : ℝ) (hs : a ≤ s) : H s ≤ B / s := by
    have hs' := ha'.trans_le hs
    have hct : ContinuousOn (fun u => u * H u) (Icc a s) :=
      continuousOn_id.mul (hcont.mono (fun _ hu => hu.1))
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) hct
    have ht' := ha'.trans_le ht.1
    have hm (u : ℝ) (hu : u ∈ Icc a s) : u * H u ≤ t * H t := hmax hu
    rw [le_div_iff₀ hs', mul_comm]
    apply (hm s ⟨hs, le_rfl⟩).trans
    by_cases hta : t ≤ 2 * a
    · have hta' : H t ≤ H a + C / a := by
        linarith only [hbound le_rfl ht.1, hpos le_rfl ht.1]
      exact (mul_le_mul hta hta' (hH t ht.1) (by positivity)).trans (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    by_cases hlow : t * H t ≤ 4 * C
    · exact hlow.trans (le_max_left _ _)
    have hbig : 4 * C < t * H t := lt_of_not_ge hlow
    have htH : 0 < H t := pos_of_mul_pos_right (by linarith only [hC, hbig] : 0 < t * H t) ht'.le
    have hat : a ≤ t / 2 := by linarith only [hta]
    have htt : t / 2 ≤ t := by linarith only [ht']
    have hC' (u : ℝ) (hu : t / 2 ≤ u) : C / u ≤ H t / 2 := by
      rw [div_le_iff₀ (ha'.trans_le (hat.trans hu))]
      nlinarith only [hbig, mul_le_mul_of_nonneg_right hu htH.le]
    have hhalf (u : ℝ) (hu : u ∈ Icc (t / 2) t) : H t / 2 ≤ H u := by
      have hau := hat.trans hu.1
      linarith only [hbound hau hu.2, hpos hau hu.2, hC' u hu.1]
    have hlocal : ∀ᵐ u ∂volume.restrict (Icc (t / 2) t), c * H u ^ 2 ≤ D u :=
      ae_restrict_of_ae_restrict_of_subset (fun _ hu => hat.trans hu.1) hD
    have hfloor : (∫ _ in t / 2..t, c * (H t / 2) ^ 2) ≤ ∫ u in t / 2..t, D u := by
      apply intervalIntegral.integral_mono_ae_restrict htt intervalIntegrable_const
        (hflow _ _ hat htt).1
      filter_upwards [ae_restrict_mem measurableSet_Icc, hlocal] with u hu hdu
      exact le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hhalf u hu) 2) hc.le) hdu
    rw [intervalIntegral.integral_const, smul_eq_mul] at hfloor
    have hh : H (t / 2) ≤ 2 * H t := by
      apply le_of_mul_le_mul_left _ ht'
      linarith only [hm (t / 2) ⟨hat, htt.trans ht.2⟩]
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ hc]
    apply le_of_mul_le_mul_right _ htH
    linarith only [hfloor, hbound hat htt, hC' (t / 2) le_rfl, hh]
  refine ⟨3 * B + 2 * C, by positivity, ?_⟩
  intro s hs
  have hfinite (t : ℝ) (ht : s ≤ t) : (∫ u in s..t, D u) ≤ 2 * (H s + C / s) := by
    linarith only [hbound hs ht, hH t (hs.trans ht)]
  have htail : IntegrableOn D (Ioi s) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * (H s + C / s)) s ?_
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop) ?_
    · intro t
      rcases le_total s t with ht | ht
      · exact (hflow s t hs ht).1.1
      · simp [Ioc_eq_empty_of_le ht]
    · filter_upwards [eventually_ge_atTop s] with t ht
      refine le_trans (le_of_eq ?_) (hfinite t ht)
      apply intervalIntegral.integral_congr_ae_restrict
      rw [id_eq, uIoc_of_le ht]
      have hn : ∀ᵐ u ∂volume.restrict (Ioc s t), 0 ≤ D u :=
        ae_restrict_of_ae_restrict_of_subset (fun _ hu => hs.trans hu.1.le) hD0
      exact hn.mono fun u hu => Real.norm_of_nonneg hu
  refine ⟨htail, ?_⟩
  have htotal : (∫ u in Ioi s, D u) ≤ 2 * (H s + C / s) :=
    le_of_tendsto (intervalIntegral_tendsto_integral_Ioi s htail
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
      ((eventually_ge_atTop s).mono (fun t ht => hfinite t ht))
  rw [add_div, mul_div_assoc, mul_div_assoc]
  linarith only [hdecay s hs, htotal]
