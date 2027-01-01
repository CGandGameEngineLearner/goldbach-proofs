import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Transverse

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace Transverse

/-- Image of the smooth boundary `frontier Ω` under a `C¹` map `P : ℂ → ℂ` has 2D Lebesgue measure 0. -/
lemma volume_frontier_zero {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) :
    volume (P '' frontier Ω) = 0 := by
  have hfc : IsCompact (frontier Ω) :=
    hΩ.2.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ z ∈ frontier Ω, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ volume (P '' (frontier Ω ∩ U)) = 0 := by
    intro z hz
    obtain ⟨f, r, hr, hf_cd, hfz, hgrad, hmem⟩ := hΩ.2.2.2 z hz
    have hfr_zero : ∀ w ∈ Metric.ball z r, w ∈ frontier Ω → f w = 0 := fun w hw hwf => by
      have hle : f w ≤ 0 := by
        have hcl : w ∈ closure Ω := hwf.1
        by_contra hgt; push Not at hgt
        obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.mp (hf_cd.continuous.isOpen_preimage (Set.Ioi 0) isOpen_Ioi) w hgt
        obtain ⟨y, hy1, hy2⟩ := Metric.mem_closure_iff.mp hcl (min ρ (r - dist w z))
          (lt_min hρ (by linarith [Metric.mem_ball.mp hw]))
        have hy_r : y ∈ Metric.ball z r := Metric.mem_ball.mpr <|
          (dist_triangle y w z).trans_lt (by rw [dist_comm y w]; linarith [min_le_right ρ (r - dist w z)])
        have hy_gt : 0 < f y := hρb (Metric.mem_ball.mpr <| (dist_comm w y ▸ hy2).trans_le (min_le_left _ _))
        linarith [(hmem y hy_r).mp hy1]
      have hge : 0 ≤ f w := by
        by_contra hlt; push Not at hlt
        exact hwf.2 (interior_maximal (fun y hy => hy) hΩ.1 ((hmem w hw).mpr hlt))
      linarith
    obtain ⟨Φ, hΦ_cd, hΦz, hΦ_f, hΦ_inv⟩ :
        ∃ Φ : ℂ → ℝ × ℝ, ContDiff ℝ 1 Φ ∧ Φ z = (0, 0) ∧ (∀ w, (Φ w).2 = f w) ∧
          Function.Bijective (fderiv ℝ Φ z) := by
      have hf1 : ContDiff ℝ 1 f := hf_cd.of_le one_le_smTop
      rcases hgrad with hdx | hdy
      · refine ⟨fun w => ((w - z).im, f w), ?_, by simp [hfz], fun _ => rfl, ?_⟩
        · exact (Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk hf1
        · have hfd : fderiv ℝ (fun w : ℂ => ((w - z).im, f w)) z =
              (Complex.imCLM).prod (fderiv ℝ f z) :=
            ((Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).prodMk
              (hf1.differentiable one_ne_zero z).hasFDerivAt).fderiv
          rw [hfd]
          have hfx := dx_eq_fderiv (hf1.differentiable one_ne_zero z)
          have hfy := dy_eq_fderiv (hf1.differentiable one_ne_zero z)
          have heq_f : ∀ w : ℂ, fderiv ℝ f z w = w.re * dx f z + w.im * dy f z := fun w => by
            have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
            conv_lhs => rw [hw]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hfx, ← hfy]
          constructor
          · intro w₁ w₂ h
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            simp only [ContinuousLinearMap.prod_apply, Complex.imCLM_apply] at h1 h2
            rw [heq_f, heq_f] at h2
            apply Complex.ext
            · have he : (w₁.re - w₂.re) * dx f z = 0 := by linear_combination h2 - dy f z * h1
              linarith [(mul_eq_zero.mp he).resolve_right hdx]
            · exact h1
          · rintro ⟨a, b⟩
            refine ⟨⟨(b - a * dy f z) / dx f z, a⟩, ?_⟩
            simp only [ContinuousLinearMap.prod_apply, Complex.imCLM_apply]
            rw [heq_f]; apply Prod.ext
            · rfl
            · dsimp only; rw [div_mul_cancel₀ _ hdx]; ring
      · refine ⟨fun w => ((w - z).re, f w), ?_, by simp [hfz], fun _ => rfl, ?_⟩
        · exact (Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk hf1
        · have hfd : fderiv ℝ (fun w : ℂ => ((w - z).re, f w)) z =
              (Complex.reCLM).prod (fderiv ℝ f z) :=
            ((Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).prodMk
              (hf1.differentiable one_ne_zero z).hasFDerivAt).fderiv
          rw [hfd]
          have hfx := dx_eq_fderiv (hf1.differentiable one_ne_zero z)
          have hfy := dy_eq_fderiv (hf1.differentiable one_ne_zero z)
          have heq_f : ∀ w : ℂ, fderiv ℝ f z w = w.re * dx f z + w.im * dy f z := fun w => by
            have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
            conv_lhs => rw [hw]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hfx, ← hfy]
          constructor
          · intro w₁ w₂ h
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            simp only [ContinuousLinearMap.prod_apply, Complex.reCLM_apply] at h1 h2
            rw [heq_f, heq_f] at h2
            apply Complex.ext
            · exact h1
            · have he : (w₁.im - w₂.im) * dy f z = 0 := by linear_combination h2 - dx f z * h1
              linarith [(mul_eq_zero.mp he).resolve_right hdy]
          · rintro ⟨a, b⟩
            refine ⟨⟨a, (b - a * dx f z) / dy f z⟩, ?_⟩
            simp only [ContinuousLinearMap.prod_apply, Complex.reCLM_apply]
            rw [heq_f]; apply Prod.ext
            · rfl
            · dsimp only; rw [div_mul_cancel₀ _ hdy]; ring
    let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ z)
      (LinearMap.ker_eq_bot.mpr hΦ_inv.1) (LinearMap.range_eq_top.mpr hΦ_inv.2)
    have hstrict : HasStrictFDerivAt Φ (e : ℂ →L[ℝ] ℝ × ℝ) z :=
      hΦ_cd.contDiffAt.hasStrictFDerivAt (hΦ_cd.differentiable one_ne_zero z).hasFDerivAt one_ne_zero
    let ψ := hstrict.toOpenPartialHomeomorph Φ
    have hz_src : z ∈ ψ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have h0_tgt : (0, 0) ∈ ψ.target := by
      have := ψ.map_source hz_src
      simpa [ψ, hΦz] using this
    have hsymm_lip : ∃ (a L : ℝ), 0 < a ∧ 0 ≤ L ∧
        Metric.closedBall ((0 : ℝ), (0 : ℝ)) a ⊆ ψ.target ∧
        (∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) a, ψ.symm p ∈ Metric.ball z r) ∧
        ∀ p q, p ∈ Set.Icc (-a) a → q ∈ Set.Icc (-a) a →
          ‖P (ψ.symm (p, 0)) - P (ψ.symm (q, 0))‖ ≤ L * |p - q| := by
      have hopen_t : IsOpen (ψ.target ∩ ψ.symm ⁻¹' Metric.ball z r) :=
        ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target Metric.isOpen_ball
      have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ ψ.target ∩ ψ.symm ⁻¹' Metric.ball z r := by
        refine ⟨h0_tgt, ?_⟩
        have : ψ.symm (0, 0) = z := by
          have := ψ.left_inv hz_src
          simpa [ψ, hΦz] using this
        rw [Set.mem_preimage, this]; exact Metric.mem_ball_self hr
      obtain ⟨a0, ha0, ha0_sub⟩ := Metric.isOpen_iff.mp hopen_t (0, 0) h0_mem
      have hψ_inv_cd : ContDiffAt ℝ 1 (hstrict.localInverse Φ e z) (0, 0) := by
        have hΦ1 : ContDiffAt ℝ (1 : WithTop ℕ∞) Φ z := hΦ_cd.contDiffAt
        have hcd_inv : ContDiffAt ℝ 1 (hΦ1.localInverse hstrict.hasFDerivAt one_ne_zero) (Φ z) :=
          hΦ1.to_localInverse hstrict.hasFDerivAt one_ne_zero
        have hev_l : ∀ᶠ x in nhds z, hΦ1.localInverse hstrict.hasFDerivAt one_ne_zero (Φ x) = x :=
          (show HasStrictFDerivAt Φ (e : ℂ →L[ℝ] ℝ × ℝ) z from hstrict).eventually_left_inverse
        have hev_eq : (hΦ1.localInverse hstrict.hasFDerivAt one_ne_zero) =ᶠ[nhds (Φ z)]
            hstrict.localInverse Φ e z := hstrict.localInverse_unique hev_l
        simpa [hΦz] using hcd_inv.congr_of_eventuallyEq hev_eq.symm
      have hcomp_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => P (hstrict.localInverse Φ e z p)) (0, 0) :=
        (hP.of_le one_le_smTop).contDiffAt.comp (0, 0) hψ_inv_cd
      obtain ⟨V, hV_nhds, hV_cd⟩ := hcomp_cd.contDiffOn le_rfl (by simp)
      obtain ⟨V', hV'_sub, hV'_open, h0V'⟩ := mem_nhds_iff.mp hV_nhds
      obtain ⟨a1, ha1, ha1_sub⟩ := Metric.isOpen_iff.mp hV'_open (0, 0) h0V'
      let a2 := min a0 a1 / 2
      have ha2 : 0 < a2 := by positivity
      have hcb_sub : Metric.closedBall ((0 : ℝ), (0 : ℝ)) a2 ⊆ V' :=
        (Metric.closedBall_subset_ball (by dsimp [a2]; linarith [lt_min ha0 ha1, min_le_right a0 a1])).trans ha1_sub
      have hcb_sub0 : Metric.closedBall ((0 : ℝ), (0 : ℝ)) a2 ⊆ ψ.target ∩ ψ.symm ⁻¹' Metric.ball z r :=
        (Metric.closedBall_subset_ball (by dsimp [a2]; linarith [lt_min ha0 ha1, min_le_left a0 a1])).trans ha0_sub
      have hDf_cont : ContinuousOn (fderiv ℝ (fun p : ℝ × ℝ => P (hstrict.localInverse Φ e z p)))
          (Metric.closedBall ((0 : ℝ), (0 : ℝ)) a2) := by
        have hd : ContDiffOn ℝ 0 (fderiv ℝ (fun p : ℝ × ℝ => P (hstrict.localInverse Φ e z p))) V' :=
          (hV_cd.mono hV'_sub).fderiv_of_isOpen hV'_open (by norm_num)
        exact hd.continuousOn.mono hcb_sub
      obtain ⟨L0, hL0⟩ := (isCompact_closedBall ((0 : ℝ), (0 : ℝ)) a2).exists_bound_of_continuousOn hDf_cont
      refine ⟨a2, max L0 0, ha2, le_max_right _ _, fun p hp => (hcb_sub0 hp).1, fun p hp => (hcb_sub0 hp).2, ?_⟩
      intro p q hp hq
      have hp_cb : (p, (0 : ℝ)) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) a2 := by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simp [abs_le.mpr hp]
      have hq_cb : (q, (0 : ℝ)) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) a2 := by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simp [abs_le.mpr hq]
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun x : ℝ × ℝ => P (hstrict.localInverse Φ e z x))
        (fun x hx => ((hV_cd.mono hV'_sub).differentiableOn one_ne_zero x (hcb_sub hx)).differentiableAt (hV'_open.mem_nhds (hcb_sub hx)))
        (fun x hx => (hL0 x hx).trans (le_max_left L0 0))
        (convex_closedBall ((0 : ℝ), (0 : ℝ)) a2) hq_cb hp_cb
      have hd_eq : ‖((p, (0 : ℝ)) - (q, (0 : ℝ)) : ℝ × ℝ)‖ = |p - q| := by
        simp [Prod.norm_def]
      rw [hd_eq] at hmv
      exact hmv
    obtain ⟨a, L, ha, hL, _, hball_r, hLip⟩ := hsymm_lip
    let U : Set ℂ := ψ.source ∩ Φ ⁻¹' Metric.ball ((0 : ℝ), (0 : ℝ)) a
    refine ⟨U, ψ.open_source.inter (hΦ_cd.continuous.isOpen_preimage _ Metric.isOpen_ball),
      ⟨hz_src, by simp [hΦz, ha]⟩, ?_⟩
    have hsub : P '' (frontier Ω ∩ U) ⊆ (fun t : ℝ => P (ψ.symm (t, 0))) '' Set.Icc (-a) a := by
      rintro _ ⟨w, ⟨hwf, hws, hwb⟩, rfl⟩
      have hw_r : w ∈ Metric.ball z r := by
        have h := hball_r (Φ w) (Metric.ball_subset_closedBall hwb)
        exact (ψ.left_inv hws) ▸ h
      have hfw : f w = 0 := hfr_zero w hw_r hwf
      have hΦw_eq : Φ w = ((Φ w).1, 0) := Prod.ext rfl (by rw [hΦ_f w, hfw])
      have ht : (Φ w).1 ∈ Set.Icc (-a) a := by
        have hd : dist (Φ w) (0, 0) < a := Metric.mem_ball.mp hwb
        have : |(Φ w).1| ≤ dist (Φ w) (0, 0) := by
          simp [Prod.dist_eq]
        exact abs_le.mp (this.trans hd.le)
      refine ⟨(Φ w).1, ht, ?_⟩
      dsimp only
      rw [← hΦw_eq]
      exact congrArg P (ψ.left_inv hws)
    refine le_antisymm ?_ bot_le
    refine le_trans (measure_mono hsub) ?_
    have hcov_bd : ∀ N : ℕ, 1 ≤ N →
        volume ((fun t : ℝ => P (ψ.symm (t, 0))) '' Set.Icc (-a) a) ≤
          ENNReal.ofReal (16 * L ^ 2 * a ^ 2 / (N : ℝ)) := fun N hN => by
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      let δ := 2 * a / (N : ℝ)
      have hδp : 0 < δ := div_pos (by linarith) hNp
      let subI (k : Fin N) : Set ℝ := Set.Icc (-a) a ∩ Set.Icc (-a + (k.1 : ℝ) * δ) (-a + ((k.1 : ℝ) + 1) * δ)
      have hc : Set.Icc (-a) a ⊆ ⋃ k : Fin N, subI k := fun t ht => by
        let j := min (N - 1) (Nat.floor ((t + a) / δ))
        refine Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, ht, ?_, ?_⟩
        · have hj : (j : ℝ) ≤ (t + a) / δ :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg (by linarith [ht.1]) hδp.le))
          linarith [(le_div_iff₀ hδp).mp hj]
        · by_cases hm : Nat.floor ((t + a) / δ) ≤ N - 1
          · have : j = Nat.floor ((t + a) / δ) := min_eq_right hm
            have hlt := Nat.lt_floor_add_one ((t + a) / δ)
            rw [← this] at hlt; linarith [(div_lt_iff₀ hδp).mp hlt]
          · have : j = N - 1 := min_eq_left (by omega)
            have h1' : (j : ℝ) + 1 = (N : ℝ) := by rw [this, Nat.cast_sub hN]; simp
            rw [h1', show (N : ℝ) * δ = 2 * a by dsimp [δ]; field_simp [hNp.ne']]; linarith [ht.2]
      calc volume ((fun t : ℝ => P (ψ.symm (t, 0))) '' Set.Icc (-a) a)
          ≤ volume (⋃ k : Fin N, (fun t : ℝ => P (ψ.symm (t, 0))) '' subI k) := by
              refine measure_mono ?_; rw [← Set.image_iUnion]; exact Set.image_mono hc
        _ ≤ ∑ k : Fin N, volume ((fun t : ℝ => P (ψ.symm (t, 0))) '' subI k) :=
              measure_iUnion_fintype_le _ _
        _ ≤ ∑ _k : Fin N, ENNReal.ofReal (4 * (L * δ) ^ 2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hne : (subI k).Nonempty
              · obtain ⟨tk, htk⟩ := hne
                have hrect : (fun t : ℝ => P (ψ.symm (t, 0))) '' subI k ⊆
                    {y : ℂ | |((y - P (ψ.symm (tk, 0))) * starRingEnd ℂ 1).re| ≤ L * δ ∧
                             |((y - P (ψ.symm (tk, 0))) * starRingEnd ℂ 1).im| ≤ L * δ} := by
                  rintro _ ⟨t, ht, rfl⟩
                  have hd : |t - tk| ≤ δ := abs_le.mpr ⟨by linarith [ht.2.1, htk.2.2], by linarith [ht.2.2, htk.2.1]⟩
                  have hn : ‖P (ψ.symm (t, 0)) - P (ψ.symm (tk, 0))‖ ≤ L * δ :=
                    (hLip t tk ht.1 htk.1).trans (mul_le_mul_of_nonneg_left hd hL)
                  exact ⟨by simpa using (Complex.abs_re_le_norm _).trans hn,
                         by simpa using (Complex.abs_im_le_norm _).trans hn⟩
                exact (measure_mono hrect).trans ((volume_rot_rect _ 1 (by simp) (L * δ) (L * δ)
                  (by positivity) (by positivity)).trans_eq (congrArg ENNReal.ofReal (by ring)))
              · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]; exact bot_le
        _ = ENNReal.ofReal (16 * L ^ 2 * a ^ 2 / (N : ℝ)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp [δ]; field_simp [hNp.ne']; ring
    have h0 : Tendsto (fun N : ℕ => ENNReal.ofReal (16 * L ^ 2 * a ^ 2 / (N : ℝ))) atTop (nhds 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    exact ge_of_tendsto h0 (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact hcov_bd N hN)
  choose U hU_open hU_mem hU_zero using fun z : frontier Ω => hloc z.1 z.2
  obtain ⟨F, hF⟩ := hfc.elim_finite_subcover (fun z : frontier Ω => U z) hU_open
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hU_mem ⟨w, hw⟩⟩)
  refine le_antisymm ?_ bot_le
  calc volume (P '' frontier Ω)
      ≤ volume (⋃ z ∈ F, P '' (frontier Ω ∩ U z)) := by
          refine measure_mono ?_
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨z, hzF, hwz⟩ := Set.mem_iUnion₂.mp (hF hw)
          exact Set.mem_iUnion₂.mpr ⟨z, hzF, w, ⟨hw, hwz⟩, rfl⟩
    _ ≤ ∑ z ∈ F, volume (P '' (frontier Ω ∩ U z)) := measure_biUnion_finset_le _ _
    _ = 0 := by simp [hU_zero]

/-- Existence of a tiny constant shift `c` making `P - c` transverse to `0` on `closure Ω`
    and nonvanishing on `frontier Ω`, with finitely many nondegenerate zeros inside `Ω`. -/
theorem exists_transverse_shift {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℂ) (N : ℕ) (zs : Fin N → ℂ) (r c_lo c_hi c_f : ℝ),
      ‖c‖ < η ∧
      Function.Injective zs ∧
      (∀ i, zs i ∈ Ω) ∧
      {z ∈ closure Ω | P z - c = 0} = Set.range zs ∧
      0 < r ∧ 0 < c_lo ∧ c_lo ≤ c_hi ∧ 0 < c_f ∧
      (∀ i, Metric.closedBall (zs i) r ⊆ Ω) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.closedBall (zs i) r) (Metric.closedBall (zs j) r)) ∧
      (∀ i, ∀ w ∈ Metric.closedBall (zs i) r,
        c_lo * ‖w - zs i‖ ≤ ‖P w - c‖ ∧ ‖P w - c‖ ≤ c_hi * ‖w - zs i‖) ∧
      (∀ z ∈ closure Ω, (∀ i, z ∉ Metric.ball (zs i) r) → c_f ≤ ‖P z - c‖) := by
  let bad := P '' {z ∈ closure Ω | jacDet P z = 0} ∪ P '' frontier Ω
  have hbad_zero : volume bad = 0 := by
    refine le_antisymm ?_ bot_le
    refine (measure_union_le _ _).trans ?_
    rw [volume_critical_values_zero hΩ.2.2.1 hP, volume_frontier_zero hΩ hP, add_zero]
  have hball_pos : 0 < volume (Metric.ball (0 : ℂ) η) := Metric.measure_ball_pos volume 0 hη
  have hne : (Metric.ball (0 : ℂ) η \ bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hball_pos.ne' (le_antisymm ((measure_mono hemp).trans hbad_zero.le) bot_le)
  obtain ⟨c, hc_ball, hc_nbad⟩ := hne
  have hc_norm : ‖c‖ < η := by simpa [Metric.mem_ball] using hc_ball
  let Z : Set ℂ := {z ∈ closure Ω | P z - c = 0}
  have hZ_sub : Z ⊆ Ω := fun z ⟨hzc, hzp⟩ => by
    by_contra hnΩ
    have hfr : z ∈ frontier Ω := ⟨hzc, fun hi => hnΩ (interior_subset hi)⟩
    exact hc_nbad (Or.inr ⟨z, hfr, sub_eq_zero.mp hzp⟩)
  have hZ_det : ∀ z ∈ Z, jacDet P z ≠ 0 := fun z ⟨hzc, hzp⟩ hd =>
    hc_nbad (Or.inl ⟨z, ⟨hzc, hd⟩, sub_eq_zero.mp hzp⟩)
  -- Every zero is isolated and locally bi-Lipschitz
  have hZ_iso : ∀ z ∈ Z, ∃ (rz a_lo a_hi : ℝ), 0 < rz ∧ 0 < a_lo ∧ a_lo ≤ a_hi ∧
      Metric.closedBall z rz ⊆ Ω ∧
      (∀ w ∈ Metric.closedBall z rz, a_lo * ‖w - z‖ ≤ ‖P w - c‖ ∧ ‖P w - c‖ ≤ a_hi * ‖w - z‖) := by
    intro z hz
    have hbij := (jacDet_ne_zero_iff_bijective (fderiv ℝ P z)).mp (hZ_det z hz)
    let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ P z)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hinv_pos : 0 < ‖(e.symm : ℂ →L[ℝ] ℂ)‖ := by
      by_contra hle; push Not at hle
      have h0 : (e.symm : ℂ →L[ℝ] ℂ) = 0 := norm_le_zero_iff.mp hle
      have : (1 : ℂ) = 0 := by
        calc (1 : ℂ) = e (e.symm 1) := (e.apply_symm_apply 1).symm
          _ = e ((e.symm : ℂ →L[ℝ] ℂ) 1) := rfl
          _ = e 0 := by rw [h0]; rfl
          _ = 0 := map_zero e
      norm_num at this
    let a_lo := (2 * ‖(e.symm : ℂ →L[ℝ] ℂ)‖)⁻¹
    let a_hi := ‖(e : ℂ →L[ℝ] ℂ)‖ + a_lo
    have hstrict : HasStrictFDerivAt P (e : ℂ →L[ℝ] ℂ) z :=
      hP.contDiffAt.hasStrictFDerivAt (hP.differentiable smTop_ne_zero z).hasFDerivAt smTop_ne_zero
    have hev := (hstrict.isLittleO.bound (show 0 < a_lo by positivity)).self_of_nhds
    obtain ⟨r1, hr1, hr1_sub⟩ := Metric.mem_nhds_iff.mp
      (hstrict.isLittleO.bound (show 0 < a_lo by positivity) |> fun h => by
        have hdiag : ∀ᶠ w in nhds z, ‖P w - P z - e (w - z)‖ ≤ a_lo * ‖w - z‖ := by
          have := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h
          exact this.mono fun w hw => hw
        exact hdiag)
    obtain ⟨r2, hr2, hr2_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z (hZ_sub hz)
    let rz := min r1 r2 / 2
    refine ⟨rz, a_lo, a_hi, by positivity, by positivity, by linarith [norm_nonneg (e : ℂ →L[ℝ] ℂ)],
      (Metric.closedBall_subset_ball (by dsimp [rz]; linarith [lt_min hr1 hr2, min_le_right r1 r2])).trans hr2_sub, ?_⟩
    intro w hw
    have hw_r1 : w ∈ Metric.ball z r1 :=
      (Metric.closedBall_subset_ball (by dsimp [rz]; linarith [lt_min hr1 hr2, min_le_left r1 r2])) hw
    have hrem : ‖P w - P z - e (w - z)‖ ≤ a_lo * ‖w - z‖ := hr1_sub hw_r1
    have hPz : P z = c := sub_eq_zero.mp hz.2
    rw [hPz] at hrem
    have he_lo : 2 * a_lo * ‖w - z‖ ≤ ‖e (w - z)‖ := by
      have h1 : ‖w - z‖ ≤ ‖(e.symm : ℂ →L[ℝ] ℂ)‖ * ‖e (w - z)‖ := by
        simpa [e.symm_apply_apply] using ContinuousLinearMap.le_opNorm (e.symm : ℂ →L[ℝ] ℂ) (e (w - z))
      have h2 : 2 * a_lo * ‖(e.symm : ℂ →L[ℝ] ℂ)‖ = 1 := by dsimp [a_lo]; field_simp [hinv_pos.ne']
      calc 2 * a_lo * ‖w - z‖
          ≤ 2 * a_lo * (‖(e.symm : ℂ →L[ℝ] ℂ)‖ * ‖e (w - z)‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * a_lo * ‖(e.symm : ℂ →L[ℝ] ℂ)‖) * ‖e (w - z)‖ := by ring
        _ = ‖e (w - z)‖ := by rw [h2, one_mul]
    have he_hi : ‖e (w - z)‖ ≤ ‖(e : ℂ →L[ℝ] ℂ)‖ * ‖w - z‖ := ContinuousLinearMap.le_opNorm _ _
    constructor
    · have htri := norm_sub_le (P w - c) (P w - c - e (w - z))
      have hsub_eq : (P w - c) - (P w - c - e (w - z)) = e (w - z) := by ring
      rw [hsub_eq] at htri
      linarith [he_lo, htri, hrem]
    · have htri := norm_add_le (P w - c - e (w - z)) (e (w - z))
      have : (P w - c - e (w - z)) + e (w - z) = P w - c := by ring
      rw [this] at htri
      dsimp [a_hi]; linarith [he_hi, htri, hrem]
  -- Compactness gives finiteness of Z
  have hZ_closed : IsClosed Z :=
    isClosed_closure.inter (isClosed_eq (hP.continuous.sub continuous_const) continuous_const)
  have hZ_compact : IsCompact Z := hΩ.2.2.1.of_isClosed_subset hZ_closed (fun z hz => hz.1)
  have hZ_fin : Z.Finite := by
    choose rz a_lo _ hrz ha_lo _ _ hbd using fun z : Z => hZ_iso z.1 z.2
    obtain ⟨F, hF⟩ := hZ_compact.elim_finite_subcover (fun z : Z => Metric.ball z.1 (rz z))
      (fun _ => Metric.isOpen_ball) (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hrz ⟨w, hw⟩)⟩)
    have hsub : Z ⊆ (Subtype.val '' (F : Set Z)) := fun w hw => by
      obtain ⟨z, hzF, hwz⟩ := Set.mem_iUnion₂.mp (hF hw)
      have hlo := (hbd z w (Metric.ball_subset_closedBall hwz)).1
      rw [hw.2, norm_zero] at hlo
      have hwn : ‖w - z.1‖ = 0 := le_antisymm (by nlinarith [ha_lo z, norm_nonneg (w - z.1)]) (norm_nonneg _)
      exact ⟨z, hzF, (sub_eq_zero.mp (norm_eq_zero.mp hwn)).symm⟩
    exact (F.finite_toSet.image Subtype.val).subset hsub
  let N := hZ_fin.toFinset.card
  let eFin : Fin N ≃ hZ_fin.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let zs : Fin N → ℂ := fun i => (eFin i).1
  have hzs_inj : Function.Injective zs := fun i j h => eFin.injective (Subtype.ext h)
  have hzs_memZ : ∀ i, zs i ∈ Z := fun i => hZ_fin.mem_toFinset.mp (eFin i).2
  have hzs_range : Z = Set.range zs := by
    ext w; constructor
    · intro hw; exact ⟨eFin.symm ⟨w, hZ_fin.mem_toFinset.mpr hw⟩, by simp [zs]⟩
    · rintro ⟨i, rfl⟩; exact hzs_memZ i
  by_cases hN0 : N = 0
  · have hZ_emp : Z = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => by
      have : w ∈ Set.range zs := hzs_range ▸ hw
      obtain ⟨i, _⟩ := this
      exact absurd i.isLt (by omega)
    have hpos_all : ∀ z ∈ closure Ω, 0 < ‖P z - c‖ := fun z hz => by
      refine norm_pos_iff.mpr fun h0 => ?_
      have : z ∈ Z := ⟨hz, h0⟩
      rw [hZ_emp] at this; exact this
    have hrange0 : Z = Set.range (Fin.elim0 : Fin 0 → ℂ) := by
      rw [hZ_emp, Set.range_eq_empty]
    by_cases hcl_ne : (closure Ω).Nonempty
    · obtain ⟨zm, hzm_mem, hzm_min⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne (hP.continuous.sub continuous_const).norm.continuousOn
      exact ⟨c, 0, Fin.elim0, 1, 1, 1, ‖P zm - c‖, hc_norm, fun i => i.elim0, fun i => i.elim0, hrange0,
        one_pos, one_pos, le_rfl, hpos_all zm hzm_mem, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun z hz _ => hzm_min hz⟩
    · exact ⟨c, 0, Fin.elim0, 1, 1, 1, 1, hc_norm, fun i => i.elim0, fun i => i.elim0, hrange0,
        one_pos, one_pos, le_rfl, one_pos, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun z hz _ => False.elim (hcl_ne ⟨z, hz⟩)⟩
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
  choose rzi ai_lo ai_hi hrzi hai_lo hai_le hballi hbdi using fun i : Fin N => hZ_iso (zs i) (hzs_memZ i)
  -- Minimum pairwise separation divided by 4
  let r_sep : ℝ :=
    if h : ∃ p : Fin N × Fin N, p.1 ≠ p.2 then
      (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).inf'
        (by obtain ⟨p, hp⟩ := h; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
        (fun p => dist (zs p.1) (zs p.2)) / 4
    else 1
  have hr_sep_pos : 0 < r_sep := by
    dsimp [r_sep]; split_ifs with h
    · have hne_f : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).Nonempty := by
        obtain ⟨p, hp⟩ := h; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      have h1 : 0 < (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).inf' hne_f
          (fun p => dist (zs p.1) (zs p.2)) :=
        (Finset.lt_inf'_iff hne_f).mpr fun p hp =>
          dist_pos.mpr (fun heq => (Finset.mem_filter.mp hp).2 (hzs_inj heq))
      linarith
    · exact one_pos
  let r : ℝ := min r_sep (Finset.univ.inf' Finset.univ_nonempty rzi)
  let c_lo : ℝ := Finset.univ.inf' Finset.univ_nonempty ai_lo
  let c_hi : ℝ := Finset.univ.sup' Finset.univ_nonempty ai_hi
  have hr_pos : 0 < r := lt_min hr_sep_pos ((Finset.lt_inf'_iff _).mpr fun i _ => hrzi i)
  have hc_lo_pos : 0 < c_lo := (Finset.lt_inf'_iff _).mpr fun i _ => hai_lo i
  have hc_le : c_lo ≤ c_hi :=
    (Finset.inf'_le ai_lo (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hN0⟩)).trans
      ((hai_le _).trans (Finset.le_sup' ai_hi (Finset.mem_univ _)))
  let rem : Set ℂ := closure Ω \ ⋃ i : Fin N, Metric.ball (zs i) r
  have hrem_compact : IsCompact rem :=
    hΩ.2.2.1.of_isClosed_subset (isClosed_closure.sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)) Set.sdiff_subset
  obtain ⟨c_f, hc_f_pos, hc_f_bd⟩ : ∃ c_f : ℝ, 0 < c_f ∧ ∀ z ∈ rem, c_f ≤ ‖P z - c‖ := by
    by_cases hre : rem.Nonempty
    · obtain ⟨zm, hzm_mem, hzm_min⟩ := hrem_compact.exists_isMinOn hre (hP.continuous.sub continuous_const).norm.continuousOn
      have hpos : 0 < ‖P zm - c‖ := norm_pos_iff.mpr fun h0 => by
        have hmZ : zm ∈ Set.range zs := by rw [← hzs_range]; exact ⟨hzm_mem.1, h0⟩
        obtain ⟨i, hi⟩ := hmZ
        exact hzm_mem.2 (Set.mem_iUnion.mpr ⟨i, hi ▸ Metric.mem_ball_self hr_pos⟩)
      exact ⟨‖P zm - c‖, hpos, fun z hz => hzm_min hz⟩
    · exact ⟨1, one_pos, fun z hz => False.elim (hre ⟨z, hz⟩)⟩
  refine ⟨c, N, zs, r, c_lo, c_hi, c_f, hc_norm, hzs_inj, fun i => hZ_sub (hzs_memZ i), hzs_range,
    hr_pos, hc_lo_pos, hc_le, hc_f_pos, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))).trans (hballi i)
  · intro i j hij
    refine Set.disjoint_left.mpr fun w hwi hwj => ?_
    have hdist : dist (zs i) (zs j) ≤ 2 * r :=
      (dist_triangle_right (zs i) (zs j) w).trans (by
        have h1 := Metric.mem_closedBall.mp hwi
        have h2 := Metric.mem_closedBall.mp hwj
        rw [dist_comm w (zs i)] at h1; rw [dist_comm w (zs j)] at h2; linarith)
    have hr_le : r ≤ dist (zs i) (zs j) / 4 := by
      have h1 : r ≤ r_sep := min_le_left _ _
      have hex : ∃ p : Fin N × Fin N, p.1 ≠ p.2 := ⟨(i, j), hij⟩
      have h2 : r_sep ≤ dist (zs i) (zs j) / 4 := by
        dsimp [r_sep]; rw [dite_eq_left hex]
        exact div_le_div_of_nonneg_right
          (Finset.inf'_le (fun p : Fin N × Fin N => dist (zs p.1) (zs p.2))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)) (by norm_num)
      exact h1.trans h2
    linarith
  · intro i w hw
    have hwi : w ∈ Metric.closedBall (zs i) (rzi i) :=
      Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))) hw
    have ⟨h1, h2⟩ := hbdi i w hwi
    exact ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (norm_nonneg _)).trans h1,
           h2.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (norm_nonneg _))⟩
  · intro z hz hnot
    exact hc_f_bd z ⟨hz, fun hm => by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm; exact hnot i hi⟩

end Transverse
end GeoFreeBdy
