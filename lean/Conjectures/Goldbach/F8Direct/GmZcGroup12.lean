import Conjectures.Goldbach.F8Direct.GmZcGroup11

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace ZetaCaseQ1
open TernaryGoldbach.Explicit
open TernaryGoldbach.RSBounds.BacklundCountIdentity
open TernaryGoldbach.RSBounds.Rosser1941

lemma riemannZeta_ne_zero_of_re_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hσ_re : 0 < (σ : ℂ).re := by simp [h0]
  have hσ_ne : (σ : ℂ) ≠ 1 := fun h => h1.ne (by simpa using congrArg Complex.re h)
  have hI_re : (Izeta (σ : ℂ)).re ≤ 0 := by
    have hi := integrableOn_saw_integrand hσ_re
    rw [Izeta, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
    apply MeasureTheory.integral_nonpos_of_ae
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have ht1 : (1 : ℝ) < t := ht
    have hpow : ((t : ℂ) ^ (-((σ : ℂ) + 1))).re = t ^ (-(σ + 1)) := by
      rw [show (-((σ : ℂ) + 1)) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0.le, Complex.ofReal_re]
    have hpow_im : ((t : ℂ) ^ (-((σ : ℂ) + 1))).im = 0 := by
      rw [show (-((σ : ℂ) + 1)) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0.le, Complex.ofReal_im]
    simp only [Complex.reCLM_apply, saw, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, hpow, hpow_im, sub_self, mul_zero, sub_zero]
    have hfl : ((⌊t⌋₊ : ℝ) - t) ≤ 0 := sub_nonpos.mpr (Nat.floor_le ht0.le)
    exact mul_nonpos_of_nonpos_of_nonneg hfl (Real.rpow_nonneg ht0.le _)
  have hz_eq := zetaF_eq hσ_re
  have hre : 0 < (zetaF (σ : ℂ)).re := by
    rw [hz_eq]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      sub_zero, mul_zero, zero_mul]
    nlinarith [mul_nonneg h0.le (mul_nonneg (sub_nonneg.mpr h1.le) (neg_nonneg.mpr hI_re))]
  have hzf_ne : zetaF (σ : ℂ) ≠ 0 := fun h => hre.ne' (by rw [h, Complex.zero_re])
  rw [zetaF_of_ne hσ_ne] at hzf_ne
  exact right_ne_zero_of_mul hzf_ne

lemma analyticOrderNatAt_riemannZeta_conj {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  have hana_ne1 : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ riemannZeta z := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => differentiableAt_riemannZeta hw)
  have ha : AnalyticAt ℂ riemannZeta ρ := hana_ne1 ρ hρ
  have hρc : conj ρ ≠ 1 := fun h => hρ (by simpa using congrArg conj h)
  have hac : AnalyticAt ℂ riemannZeta (conj ρ) := hana_ne1 (conj ρ) hρc
  have hcon : IsPreconnected {z : ℂ | z ≠ 1} :=
    ((isConnected_compl_singleton_of_one_lt_rank
      (rank_real_complex ▸ by norm_num : 1 < Module.rank ℝ ℂ) 1).isPreconnected)
  have hntop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρ (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  have hntop_c : analyticOrderAt riemannZeta (conj ρ) ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρc (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  set n := analyticOrderNatAt riemannZeta ρ
  obtain ⟨g, hga, hgne, hfg⟩ := ha.analyticOrderAt_ne_top.mp hntop
  let g₁ : ℂ → ℂ := fun w => conj (g (conj w))
  have hg1a : AnalyticAt ℂ g₁ (conj ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt, Metric.eventually_nhds_iff_ball] at hga
    obtain ⟨r, hr, hdiff⟩ := hga
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (conj ρ) hr) fun w hw => ?_
    have hcw : conj w ∈ Metric.ball ρ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.norm_conj]
      simpa [map_sub, Complex.conj_conj] using hw
    have hd := (hdiff (conj w) hcw).hasDerivAt
    simpa only [g₁, Function.comp_def, Complex.conj_conj] using hd.conj_conj.differentiableAt
  have hg1ne : g₁ (conj ρ) ≠ 0 := by
    dsimp [g₁]
    rw [Complex.conj_conj]
    exact (map_ne_zero _).mpr hgne
  have hfg1 : ∀ᶠ w in 𝓝 (conj ρ), riemannZeta w = (w - conj ρ) ^ n • g₁ w := by
    have ht : Filter.Tendsto conj (𝓝 (conj ρ)) (𝓝 ρ) := by
      simpa [Complex.conj_conj] using (Complex.continuous_conj.continuousAt (x := conj ρ)).tendsto
    filter_upwards [ht.eventually hfg] with w hw
    have hconj := congrArg conj hw
    rw [← riemannZeta_conj, Complex.conj_conj] at hconj
    rw [hconj]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj, g₁]
    rfl
  exact ((hac.analyticOrderNatAt_eq_iff hntop_c).mpr ⟨g₁, hg1a, hg1ne, hfg1⟩)

noncomputable def zetaZeros (T : ℝ) : Finset ℂ :=
  closedPositiveZeros T ∪ (closedPositiveZeros T).image conj

lemma mem_zetaZeros_iff {T : ℝ} (hT : 0 < T) {s : ℂ} :
    s ∈ zetaZeros T ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0 := by
  classical
  rw [zetaZeros, Finset.mem_union, Finset.mem_image, mem_closedPositiveZeros_iff hT]
  constructor
  · rintro (⟨hz, h0, hle⟩ | ⟨ρ, hρ, rfl⟩)
    · have hs1 : s.re < 1 := by
        by_contra hge
        push Not at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hz
      have hs0 : 0 < s.re := by
        by_contra hle0
        push Not at hle0
        obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle0).mp hz
        have him := congrArg Complex.im hn
        simp at him
        linarith
      exact ⟨hs0, hs1, abs_le.mpr ⟨by linarith, hle⟩, hz⟩
    · rw [mem_closedPositiveZeros_iff hT] at hρ
      rcases hρ with ⟨hz, h0, hle⟩
      have hzc : riemannZeta (conj ρ) = 0 := by rw [riemannZeta_conj, hz, map_zero]
      have hs1 : (conj ρ).re < 1 := by
        by_contra hge
        push Not at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hzc
      have hs0 : 0 < (conj ρ).re := by
        by_contra hle0
        push Not at hle0
        obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle0).mp hzc
        have him := congrArg Complex.im hn
        simp at him
        linarith
      exact ⟨hs0, hs1, by simpa using abs_le.mpr ⟨by linarith, hle⟩, hzc⟩
  · rintro ⟨hs0, hs1, hle, hz⟩
    have him_ne : s.im ≠ 0 := by
      intro him0
      have hs_eq : s = (s.re : ℂ) := by apply Complex.ext <;> simp [him0]
      rw [hs_eq] at hz
      exact riemannZeta_ne_zero_of_re_Ioo hs0 hs1 hz
    rcases lt_or_gt_of_ne him_ne with hneg | hpos
    · right
      refine ⟨conj s, (mem_closedPositiveZeros_iff hT).mpr ⟨?_, ?_, ?_⟩, Complex.conj_conj s⟩
      · rw [riemannZeta_conj, hz, map_zero]
      · simpa using neg_pos.mpr hneg
      · simpa using (abs_le.mp hle).1 |> neg_le_neg
    · left
      exact ⟨hz, hpos, (abs_le.mp hle).2⟩

lemma sum_zetaZeros_eq {T : ℝ} (hT : 0 < T) :
    (∑ ρ ∈ zetaZeros T, analyticOrderNatAt riemannZeta ρ) = 2 * N_le T := by
  classical
  have hdisj : Disjoint (closedPositiveZeros T) ((closedPositiveZeros T).image conj) := by
    rw [Finset.disjoint_left]
    intro ρ hρ1 hρ2
    rw [mem_closedPositiveZeros_iff hT] at hρ1
    rw [Finset.mem_image] at hρ2
    rcases hρ2 with ⟨w, hw, rfl⟩
    rw [mem_closedPositiveZeros_iff hT] at hw
    have : (conj w).im < 0 := by simp; exact hw.2.1
    linarith [hρ1.2.1]
  have hsum : (∑ ρ ∈ zetaZeros T, analyticOrderNatAt riemannZeta ρ) =
      (∑ ρ ∈ closedPositiveZeros T, analyticOrderNatAt riemannZeta ρ) +
      (∑ ρ ∈ (closedPositiveZeros T).image conj, analyticOrderNatAt riemannZeta ρ) := by
    rw [zetaZeros, Finset.sum_union hdisj]
  have himg : (∑ ρ ∈ (closedPositiveZeros T).image conj, analyticOrderNatAt riemannZeta ρ) =
      ∑ ρ ∈ closedPositiveZeros T, analyticOrderNatAt riemannZeta ρ := by
    rw [Finset.sum_image (fun a _ b _ h => (starRingEnd ℂ).injective h)]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρm := (mem_closedPositiveZeros_iff hT).mp hρ
    have hne1 : ρ ≠ 1 := fun h => by rw [h] at hρm; simp at hρm
    exact analyticOrderNatAt_riemannZeta_conj hne1
  have hN : N_le T = ∑ ρ ∈ closedPositiveZeros T, analyticOrderNatAt riemannZeta ρ := by
    unfold N_le
    rfl
  rw [hsum, himg, ← hN, two_mul]

lemma zeta_mid_sphere_le {T : ℝ} (hT10 : 10 ≤ T)
    {z : ℂ} (hz : z ∈ Metric.sphere (5 / 4 : ℂ) DirichletCircleMajorant.Rdir) {t : ℝ}
    (ht : |t| ≤ T + 8 / 5) (ht_low : T - 8 / 5 ≤ |t|) :
    ‖riemannZeta ((z.re : ℂ) + t * I)‖ ≤
      Real.exp (DirichletCircleMajorant.fourPieceScalar 14.33
        (Real.log ((T + 6.6) / (2 * Real.pi))) z.re) := by
  have hb := DirichletCircleMajorant.sphere_dir_bounds hz
  set P := Real.log ((T + 6.6) / (2 * Real.pi))
  have him5 : |((z.re : ℂ) + t * I).im| + 5 ≤ T + 6.6 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
    linarith
  have hbase_le : (|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi) ≤ (T + 6.6) / (2 * Real.pi) := by
    gcongr
  have hbase_pos : 0 < (|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi) := by positivity
  unfold DirichletCircleMajorant.fourPieceScalar
  by_cases h2 : 2 ≤ z.re
  · rw [if_pos h2, Real.exp_log (by norm_num)]
    exact DirichletCircleMajorant.zeta_norm_le_165_of_two_le (by simp; exact h2)
  · by_cases h65 : 6 / 5 ≤ z.re
    · rw [if_neg h2, if_pos h65, Real.exp_log (by norm_num)]
      exact DirichletCircleMajorant.zeta_norm_le_6_of_six_fifths_le (by simp; exact h65)
    · by_cases h15 : -(1 / 5 : ℝ) ≤ z.re
      · rw [if_neg h2, if_neg h65, if_pos h15, Real.exp_add, Real.exp_log (by norm_num)]
        let s : ℂ := (z.re : ℂ) + t * I
        have hs_re1 : -(1 / 5 : ℝ) ≤ s.re := by simp [s]; linarith
        have hs_re2 : s.re ≤ 6 / 5 := by simp [s]; linarith
        have hs_im : 8.4 ≤ |s.im| := by simp [s]; linarith
        have hs1 : s ≠ 1 := fun h => by
          have := congrArg Complex.im h
          simp only [Complex.one_im] at this
          rw [this, abs_zero] at hs_im
          linarith
        have hzm2 : s + 2 ≠ 0 := fun h => by
          have := congrArg Complex.im h
          simp only [Complex.add_im, Complex.zero_im, Complex.im_ofNat, add_zero] at this
          rw [this, abs_zero] at hs_im
          linarith
        have hz_eq : riemannZeta s = ((s + 2) / (s - 1)) * StripPhragmenLindelof.zetaMod s := by
          rw [StripPhragmenLindelof.zetaMod_eq_of_ne_one hs1]
          field_simp [sub_ne_zero.mpr hs1, hzm2]
        have hrat : ‖(s + 2) / (s - 1)‖ ≤ 1.08 := by
          rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1)),
            ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
          rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, add_zero, sub_zero]
          have hsq : (8.4 : ℝ) ^ 2 ≤ s.im ^ 2 := by
            rw [← sq_abs s.im]; nlinarith
          nlinarith [sq_nonneg (s.re - 1)]
        have hmod := StripPhragmenLindelof.norm_zetaMod_strip_le hs_re1 hs_re2
        have hpow : ((|s.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - s.re) / 2) ≤
            Real.exp (((6 / 5 - z.re) / 2) * P) := by
          have hex : 0 ≤ (6 / 5 - z.re) / 2 := by linarith
          calc ((|s.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - s.re) / 2)
              ≤ ((T + 6.6) / (2 * Real.pi)) ^ ((6 / 5 - z.re) / 2) := by
                  simpa [s, Complex.add_re] using Real.rpow_le_rpow hbase_pos.le hbase_le hex
            _ = Real.exp (((6 / 5 - z.re) / 2) * P) := by
                  rw [Real.rpow_def_of_pos (by positivity), mul_comm]
        rw [hz_eq, norm_mul]
        have hnn : 0 ≤ ((|s.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - s.re) / 2) :=
          Real.rpow_nonneg (by positivity) _
        calc ‖(s + 2) / (s - 1)‖ * ‖StripPhragmenLindelof.zetaMod s‖
            ≤ 1.08 * ((13 / 10 : ℝ) * (17 / 10 * 6) *
                ((|s.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - s.re) / 2)) :=
              mul_le_mul hrat hmod (norm_nonneg _) (by norm_num)
          _ ≤ 14.33 * ((|s.im| + 5) / (2 * Real.pi)) ^ ((6 / 5 - s.re) / 2) := by nlinarith
          _ ≤ 14.33 * Real.exp (((6 / 5 - z.re) / 2) * P) := by gcongr
      · rw [if_neg h2, if_neg h65, if_neg h15, Real.exp_add, Real.exp_log (by norm_num)]
        have hleft := StripPhragmenLindelof.norm_zeta_left_le (s := (z.re : ℂ) + t * I)
          (by simp; exact hb.1) (by simp; linarith)
        have hpow : ((|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi)) ^
            (1 / 2 - ((z.re : ℂ) + t * I).re) ≤ Real.exp ((1 / 2 - z.re) * P) := by
          have hex : 0 ≤ 1 / 2 - z.re := by linarith
          calc ((|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi)) ^
                (1 / 2 - ((z.re : ℂ) + t * I).re)
              ≤ ((T + 6.6) / (2 * Real.pi)) ^ (1 / 2 - z.re) := by
                  simpa [Complex.add_re] using Real.rpow_le_rpow hbase_pos.le hbase_le hex
            _ = Real.exp ((1 / 2 - z.re) * P) := by
                  rw [Real.rpow_def_of_pos (by positivity), mul_comm]
        exact hleft.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq (by norm_num))


end ZetaCaseQ1
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace ZetaCaseQ1
open TernaryGoldbach.Explicit
open TernaryGoldbach.RSBounds.BacklundCountIdentity
open TernaryGoldbach.RSBounds.Rosser1941

private noncomputable def midBnd (t : ℝ) : ℝ :=
  0.5 + 0.5 * (2.355 + 0.3297 * Real.log ((t + 6.6) / (2 * Real.pi)) + 1.6262) +
    2.25 / (Real.pi * t)

lemma N_le_err_mid {T : ℝ} (hT10 : 10 ≤ T) :
    |(N_le T : ℝ) - mainTerm T| ≤ midBnd T := by
  have hT0 : 0 < T := by linarith
  have hM : ContinuousAt mainTerm T := by
    change ContinuousAt TernaryGoldbach.RSBounds.rosserF T
    exact (TernaryGoldbach.RSBounds.hasDerivAt_rosserF hT0).continuousAt
  have hB : ContinuousAt midBnd T := by
    have harg : (T + 6.6) / (2 * Real.pi) ≠ 0 := by positivity
    have hden : Real.pi * T ≠ 0 := by positivity
    unfold midBnd
    fun_prop (disch := assumption)
  refine closed_count_abs_le_of_good_height_bound hT0 hM hB ?_
  intro S hTS hgood
  have hS10 : 10 ≤ S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  let P : ℝ := Real.log ((S + 6.6) / (2 * Real.pi))
  have hP0 : 0 ≤ P := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  let B : ℂ → ℝ := fun z => DirichletCircleMajorant.fourPieceScalar 14.33 P z.re
  have hB_int : CircleIntegrable B (5 / 4 : ℂ) DirichletCircleMajorant.Rdir :=
    DirichletCircleMajorant.fourPiece_circleIntegrable 14.33 P
  have hB0 : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) DirichletCircleMajorant.Rdir, 0 ≤ B z := fun z _ =>
    DirichletCircleMajorant.fourPieceScalar_nonneg (by norm_num) hP0
  have hfb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) DirichletCircleMajorant.Rdir,
      ‖riemannZeta (z + S * I)‖ ≤ Real.exp (B z) := by
    intro z hz
    have hsp := DirichletCircleMajorant.sphere_dir_bounds hz
    have hzim := abs_le.mp hsp.2.2
    have heq : z + S * I = (z.re : ℂ) + ((S + z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [add_comm]
    rw [heq]
    exact zeta_mid_sphere_le hS10 hz (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hgb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) DirichletCircleMajorant.Rdir,
      ‖riemannZeta (z - S * I)‖ ≤ Real.exp (B z) := by
    intro z hz
    have hsp := DirichletCircleMajorant.sphere_dir_bounds hz
    have hzim := abs_le.mp hsp.2.2
    have heq : z - S * I = (z.re : ℂ) + ((z.im - S : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [heq]
    exact zeta_mid_sphere_le hS10 hz (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hh := count_le_circle_majorant (T := S) (R := DirichletCircleMajorant.Rdir) (B := B)
    hS1 hgood (by norm_num [DirichletCircleMajorant.Rdir])
    (by dsimp [DirichletCircleMajorant.Rdir]; linarith) hB_int hB0 hfb hgb
  have hq : Real.log (DirichletCircleMajorant.Rdir / (3 / 4)) = Real.log (32 / 15) := by
    unfold DirichletCircleMajorant.Rdir; norm_num
  have havg := DirichletCircleMajorant.fourPiece_average_zeta_le hP0
  have hqlog_pos : 0 < Real.log (32 / 15) := Real.log_pos (by norm_num)
  have hl3426 : Real.log 3.426 / Real.log (32 / 15) ≤ 1.6262 := by
    rw [div_le_iff₀ hqlog_pos]
    nlinarith [DirichletCircleMajorant.log_cert_3426_hi, DirichletCircleMajorant.log_cert_32_15_lo]
  rw [hq] at hh
  have hsplit : (circleAverage B (5 / 4 : ℂ) DirichletCircleMajorant.Rdir + Real.log 3.426) /
      (2 * Real.log (32 / 15)) =
      0.5 * (circleAverage B (5 / 4 : ℂ) DirichletCircleMajorant.Rdir / Real.log (32 / 15) +
        Real.log 3.426 / Real.log (32 / 15)) := by ring
  have hpi_eq : 2 / (Real.pi * S) + 1 / (4 * Real.pi * S) = 2.25 / (Real.pi * S) := by ring
  unfold midBnd
  rw [hsplit, add_assoc, hpi_eq] at hh
  change circleAverage B (5 / 4 : ℂ) DirichletCircleMajorant.Rdir / Real.log (32 / 15) ≤
    2.355 + 0.3297 * P at havg
  dsimp only [P] at havg
  linarith

lemma N_le_ten_le_two : N_le 10 ≤ 2 := by
  have herr := N_le_err_mid (T := 10) le_rfl
  unfold midBnd at herr
  have hP : Real.log ((10 + 6.6 : ℝ) / (2 * Real.pi)) ≤ 2.303 - 1.3309 := by
    have heq : (10 + 6.6 : ℝ) / (2 * Real.pi) = 10 * (1.66 / (2 * Real.pi)) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    linarith [DirichletCircleMajorant.log_cert_10_bounds.2,
      DirichletCircleMajorant.log_cert_166_div_2pi_hi]
  have hpi : 2.25 / (Real.pi * 10) ≤ 0.072 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.pi_gt_d4
    nlinarith
  have hm : mainTerm 10 ≤ 0.025 := by
    unfold mainTerm
    have hrat_hi : 10 / (2 * Real.pi) ≤ 1.5916 := by
      rw [div_le_iff₀ (by positivity)]
      have := Real.pi_gt_d4
      nlinarith
    have hrat_lo : 1.5915 ≤ 10 / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      have := Real.pi_lt_d4
      nlinarith
    have hlog_hi : Real.log (10 / (2 * Real.pi)) ≤ 2.303 - 1.8378 := by
      rw [Real.log_div (by norm_num) (by positivity)]
      linarith [DirichletCircleMajorant.log_cert_10_bounds.2,
        TernaryGoldbach.RSBounds.BacklundAngularCoefficients.log_two_pi_lower]
    have hlog_pos : 0 ≤ Real.log (10 / (2 * Real.pi)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.pi_lt_d4]
    nlinarith
  have hub : (N_le 10 : ℝ) < 3 := by
    have := abs_le.mp herr
    linarith
  exact_mod_cast (by
    have hnat : (N_le 10 : ℝ) < ((3 : ℕ) : ℝ) := by simpa using hub
    have := Nat.cast_lt (α := ℝ).mp hnat
    omega : N_le 10 ≤ 2)

theorem zeta_zero_count {T : ℝ} (hT : 2 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) -
        (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤
        0.35 * Real.log T + 6.5 := by
  have hT0 : 0 < T := by linarith
  refine ⟨zetaZeros T, fun s => mem_zetaZeros_iff hT0, ?_⟩
  rw [sum_zetaZeros_eq hT0, Nat.cast_mul, Nat.cast_ofNat]
  have hmt_diff : |2 * mainTerm T - (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))| = 7 / 4 := by
    have hlog : Real.log (T / (2 * Real.pi * Real.exp 1)) = Real.log (T / (2 * Real.pi)) - 1 := by
      rw [show T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 by ring,
        Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    unfold mainTerm
    rw [hlog, show 2 * (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8) -
      (T / Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) = (7 / 4 : ℝ) by ring]
    norm_num
  by_cases h100 : 100 ≤ T
  · have hros := zero_count_bounds_high T h100
    rw [positiveZeroCount_eq hT0] at hros
    have hlT : (4.6 : ℝ) < Real.log T := TernaryGoldbach.RSBounds.BacklundFinalScalar.log_hundred_gt.trans_le
      (Real.log_le_log (by norm_num) h100)
    have hll : Real.log (Real.log T) ≤ 1.485 + Real.log T / 12 := by
      have hsub := Real.log_le_sub_one_of_pos (show 0 < Real.log T / 12 by positivity)
      rw [Real.log_div (by linarith) (by norm_num)] at hsub
      linarith [DirichletCircleMajorant.log_cert_12_hi]
    have hloglog_bd : 0.886 * Real.log (Real.log T) ≤ 1.316 + 0.074 * Real.log T := by
      linarith
    have htri : |2 * (N_le T : ℝ) - (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤
        2 * |(N_le T : ℝ) - mainTerm T| + 7 / 4 := by
      have h1 := abs_add_le (2 * ((N_le T : ℝ) - mainTerm T))
        (2 * mainTerm T - (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hmt_diff] at h1
      convert h1 using 2; ring
    change |(N_le T : ℝ) - mainTerm T| < _ at hros
    linarith [hros]
  · by_cases h10 : 10 ≤ T
    · have herr := N_le_err_mid h10
      unfold midBnd at herr
      have hP : Real.log ((T + 6.6) / (2 * Real.pi)) ≤ Real.log T - 1.3309 := by
        have heq : (T + 6.6) / (2 * Real.pi) = T * ((1 + 6.6 / T) / (2 * Real.pi)) := by field_simp
        rw [heq, Real.log_mul hT0.ne' (by positivity)]
        have hrat : (1 + 6.6 / T) / (2 * Real.pi) ≤ 1.66 / (2 * Real.pi) := by
          gcongr
          have h66 : 6.6 / T ≤ 0.66 := by rw [div_le_iff₀ hT0]; linarith
          linarith
        linarith [(Real.log_le_log (by positivity) hrat).trans DirichletCircleMajorant.log_cert_166_div_2pi_hi]
      have hlT : (2.302 : ℝ) ≤ Real.log T :=
        DirichletCircleMajorant.log_cert_10_bounds.1.trans (Real.log_le_log (by norm_num) h10)
      have hpiT : 2.25 / (Real.pi * T) ≤ 0.072 := by
        rw [div_le_iff₀ (by positivity)]
        have := Real.pi_gt_d4
        nlinarith
      have htri : |2 * (N_le T : ℝ) - (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤
          2 * |(N_le T : ℝ) - mainTerm T| + 7 / 4 := by
        have h1 := abs_add_le (2 * ((N_le T : ℝ) - mainTerm T))
          (2 * mainTerm T - (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hmt_diff] at h1
        convert h1 using 2; ring
      linarith
    · have hlt10 : T < 10 := lt_of_not_ge h10
      have hN_le : N_le T ≤ N_le 10 := by
        unfold N_le
        refine Finset.sum_le_sum_of_subset ?_
        intro ρ hρ
        rw [mem_closedPositiveZeros_iff hT0] at hρ
        exact (mem_closedPositiveZeros_iff (by norm_num)).mpr ⟨hρ.1, hρ.2.1, hρ.2.2.trans hlt10.le⟩
      have hN_real : (2 * (N_le T : ℝ)) ≤ 4 := by
        have : N_le T ≤ 2 := hN_le.trans N_le_ten_le_two
        exact_mod_cast (by omega : 2 * N_le T ≤ 4)
      have hM_nonpos : (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (by positivity) ?_)
        rw [div_le_one (by positivity)]
        have := Real.pi_gt_three
        have := Real.exp_one_gt_d9
        nlinarith
      have hM_lower : -2 ≤ (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) := by
        let u := T / (2 * Real.pi)
        have hu : 0 < u := by positivity
        have hlu := Real.log_le_sub_one_of_pos (show 0 < 1 / u by positivity)
        rw [Real.log_div one_ne_zero hu.ne', Real.log_one, zero_sub] at hlu
        have hm1 : -1 ≤ u * (Real.log u - 1) := by
          have := mul_le_mul_of_nonneg_left hlu hu.le
          rw [mul_sub, mul_one, mul_one_div_cancel hu.ne'] at this
          linarith
        have hMeq : (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) =
            2 * (u * (Real.log u - 1)) := by
          rw [show T / (2 * Real.pi * Real.exp 1) = u / Real.exp 1 by dsimp [u]; ring,
            Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp]
          dsimp [u]
          ring
        linarith
      have hl0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      rw [abs_le]
      constructor <;> linarith


end ZetaCaseQ1
end Conjectures.Goldbach.GmDirichletZeroCountAux

/-- Explicit zero-counting formula for primitive Dirichlet `L`-functions (Trudgian 2015, Theorem 1). -/
theorem Conjectures.Goldbach.GmDirichletZeroCount :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∃ Z : Finset ℂ,
        (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0) ∧
        |((∑ ρ ∈ Z, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
          0.35 * Real.log ((q : ℝ) * T) + 6.5) := by
  intro q hq0 χ hχ T hT
  by_cases hq1 : q = 1
  · subst hq1
    simp only [DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, one_mul]
    exact Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1.zeta_zero_count hT
  · have hq2 : 2 ≤ q := by have := NeZero.pos q; omega
    exact Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCircleMajorant.dir_zero_count_all hq2 hχ hT
