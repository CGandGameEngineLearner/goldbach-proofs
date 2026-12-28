import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleSublevelDistribution : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ (∀ k : ℤ, ∀ M : ℝ, 0 < M → (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → Filter.Tendsto (fun ε : ℝ => (MeasureTheory.volume {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * ε ^ k}).toReal / (2 * Real.pi)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1)) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → Filter.Tendsto (fun ε : ℝ => (MeasureTheory.volume {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * ε ^ k}).toReal / (2 * Real.pi)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)))) ∧ (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)))) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h
  obtain ⟨hsrc, hglob⟩ := h
  intro E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hLne, hdist⟩ := hsrc E
  obtain ⟨L2, hL2mer, hL2agree⟩ := hglob E
  refine ⟨L2, ⟨hL2mer, hL2agree⟩, ?_⟩
  have hdiff : MeromorphicOn (L - L2) U := hLmer.sub hL2mer.meromorphicOn
  have htop0 : meromorphicOrderAt (L - L2) s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hev : ∀ᶠ z in nhds s0, (L - L2) z = 0 := by
      filter_upwards [hUopen.mem_nhds hs0U, (Complex.continuous_re.tendsto s0).eventually (eventually_gt_nhds hs0re)] with z hzU hzre
      rw [Pi.sub_apply, hLagree z hzU hzre, hL2agree z hzre, sub_self]
    exact hev.filter_mono nhdsWithin_le_nhds
  have htop1 : meromorphicOrderAt (L - L2) 1 = ⊤ :=
    hdiff.meromorphicOrderAt_eq_top_of_isPreconnected hUconn.isPreconnected hs0U h1U htop0
  have hEq : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L2 := by
    have h0 := meromorphicOrderAt_eq_top_iff.mp htop1
    filter_upwards [h0] with z hz
    rw [Pi.sub_apply, sub_eq_zero] at hz
    exact hz
  have horder2 : meromorphicOrderAt L2 1 = meromorphicOrderAt L 1 :=
    (meromorphicOrderAt_congr hEq).symm
  have hLmerAt : MeromorphicAt L 1 := hLmer 1 h1U
  have hne_top : meromorphicOrderAt L 1 ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hLmerAt).mpr hLne
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (meromorphicOrderAt_ne_top_iff hLmerAt).mp hne_top
  set n : ℤ := (meromorphicOrderAt L 1).untop₀ with hn_def
  have horder : meromorphicOrderAt L 1 = (n : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hne_top).symm
  have hc : 0 < ‖g 1‖ := norm_pos_iff.mpr hg_ne
  obtain ⟨V, hVopen, h1V, hVsub⟩ := mem_nhdsWithin.mp hg_eq
  have hgood : ∀ᶠ w in nhds (1 : ℂ), w ∈ V ∧ ‖g 1‖ / 2 < ‖g w‖ ∧ ‖g w‖ < 2 * ‖g 1‖ := by
    have hgt : ∀ᶠ w in nhds (1 : ℂ), ‖g 1‖ / 2 < ‖g w‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_gt_nhds (half_lt_self hc))
    have hlt : ∀ᶠ w in nhds (1 : ℂ), ‖g w‖ < 2 * ‖g 1‖ :=
      (hg_an.continuousAt.norm).eventually (eventually_lt_nhds (by linarith [hc] : ‖g 1‖ < 2 * ‖g 1‖))
    filter_upwards [hVopen.mem_nhds h1V, hgt, hlt] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgood
  have hbound : ∀ ε : ℝ, ∀ θ : ℝ, 0 < ε → ε < δ →
      (‖g 1‖ / 2) * ε ^ n < ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ∧
      ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ < (2 * ‖g 1‖) * ε ^ n := by
    intro ε θ hεpos hεδ
    have hdist_pt : dist (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 1 = ε := by
      have h1 : (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1 =
          (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
      rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hεpos, Complex.norm_exp_ofReal_mul_I, mul_one]
    obtain ⟨hwV, hg_low, hg_high⟩ := hδ (by rw [hdist_pt]; exact hεδ)
    have hw_ne : (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 1 := by
      intro hw
      rw [hw, dist_self] at hdist_pt
      exact hεpos.ne' hdist_pt.symm
    have hw_eq : L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ((1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) ^ n *
          g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      have hmem := hVsub ⟨hwV, by simpa using hw_ne⟩
      simp only [Set.mem_setOf_eq, smul_eq_mul] at hmem
      exact hmem
    have hnorm_sub : ‖(1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1‖ = ε := by
      have h1 : (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1 =
          (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hLnorm : ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        ε ^ n * ‖g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
      rw [hw_eq, norm_mul, norm_zpow, hnorm_sub]
    have hpow_pos : 0 < ε ^ n := zpow_pos hεpos n
    constructor
    · rw [hLnorm, mul_comm (‖g 1‖ / 2) (ε ^ n)]
      exact mul_lt_mul_of_pos_left hg_low hpow_pos
    · rw [hLnorm, mul_comm (2 * ‖g 1‖) (ε ^ n)]
      exact mul_lt_mul_of_pos_left hg_high hpow_pos
  have hδev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < δ :=
    (eventually_lt_nhds hδpos).filter_mono nhdsWithin_le_nhds
  have hsmall : Filter.Tendsto
      (fun ε : ℝ => (MeasureTheory.volume {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
        ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ (‖g 1‖ / 2) * ε ^ n}).toReal /
        (2 * Real.pi))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, hδev] with ε hεpos hεδ
    have hεpos' : 0 < ε := hεpos
    have hset : {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
        ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ (‖g 1‖ / 2) * ε ^ n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun θ hθ =>
        (not_lt.mpr hθ.2) (hbound ε θ hεpos' hεδ).1)
    rw [hset]
    simp
  have hlarge : Filter.Tendsto
      (fun ε : ℝ => (MeasureTheory.volume {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
        ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ (2 * ‖g 1‖) * ε ^ n}).toReal /
        (2 * Real.pi))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, hδev] with ε hεpos hεδ
    have hεpos' : 0 < ε := hεpos
    have hset : {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
        ‖L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ (2 * ‖g 1‖) * ε ^ n} =
        Set.Icc 0 (2 * Real.pi) := by
      apply Set.Subset.antisymm
      · intro θ hθ
        exact hθ.1
      · intro θ hθ
        exact ⟨hθ, (hbound ε θ hεpos' hεδ).2.le⟩
    rw [hset, Real.volume_Icc]
    have hpi : (0 : ℝ) ≤ 2 * Real.pi - 0 := by
      have := Real.pi_pos
      linarith
    rw [ENNReal.toReal_ofReal hpi, sub_zero,
      div_self (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)]
  rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point : ℤ) with hlt | heq | hgt
  · have h1 := (hdist n (‖g 1‖ / 2) (half_pos hc)).1 hlt
    have hcontra := tendsto_nhds_unique h1 hsmall
    norm_num at hcontra
  · rw [horder2, horder, heq]
    exact WithTop.coe_natCast _
  · have h0 := (hdist n (2 * ‖g 1‖) (by linarith [hc])).2 hgt
    have hcontra := tendsto_nhds_unique h0 hlarge
    norm_num at hcontra
