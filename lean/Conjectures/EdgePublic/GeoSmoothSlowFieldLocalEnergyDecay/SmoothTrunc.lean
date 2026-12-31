import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.BetaAndGreen

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-! ### Smooth truncation Green identity, `core_deg_eq_flux`, and `1/2 ≤ beta s` -/

def smoothMax1 (δ u : ℝ) : ℝ :=
  1 + ((u - 1) + Real.sqrt ((u - 1) ^ 2 + δ ^ 2)) / 2

lemma smoothMax1_ge_one (δ u : ℝ) : 1 ≤ smoothMax1 δ u := by
  unfold smoothMax1
  have h1 : |u - 1| ≤ Real.sqrt ((u - 1) ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  linarith [neg_le_abs (u - 1)]

lemma smoothMax1_ge_u (δ u : ℝ) : u ≤ smoothMax1 δ u := by
  unfold smoothMax1
  have h1 : |u - 1| ≤ Real.sqrt ((u - 1) ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  linarith [le_abs_self (u - 1)]

lemma smoothMax1_pos (δ u : ℝ) : 0 < smoothMax1 δ u :=
  lt_of_lt_of_le one_pos (smoothMax1_ge_one δ u)

lemma smoothMax1_sub_max_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    smoothMax1 δ u - max 1 u ≤ δ / 2 := by
  unfold smoothMax1
  have hrt : Real.sqrt ((u - 1) ^ 2 + δ ^ 2) ≤ |u - 1| + δ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs]; nlinarith [abs_nonneg (u - 1)]
  by_cases hu : u ≤ 1
  · rw [max_eq_left hu]; rw [abs_of_nonpos (by linarith)] at hrt; linarith
  · rw [max_eq_right (le_of_not_ge hu)]; rw [abs_of_pos (by linarith)] at hrt; linarith

lemma smoothMax1_contDiff (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ ⊤ (smoothMax1 δ) := by
  unfold smoothMax1
  refine contDiff_const.add ((contDiff_id.sub contDiff_const |>.add ?_).div_const 2)
  rw [contDiff_iff_contDiffAt]; intro u
  have hne : (u - 1) ^ 2 + δ ^ 2 ≠ 0 := by positivity
  exact (Real.contDiffAt_sqrt hne).comp u (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).contDiffAt

lemma smoothMax1_deriv_bounds {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    0 ≤ deriv (smoothMax1 δ) u ∧ deriv (smoothMax1 δ) u ≤ 1 := by
  have hd : HasDerivAt (smoothMax1 δ) ((1 + (u - 1) / Real.sqrt ((u - 1) ^ 2 + δ ^ 2)) / 2) u := by
    unfold smoothMax1
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 + δ ^ 2) (2 * (u - 1)) u := by
      simpa [pow_one] using (h1.pow 2).add_const (δ ^ 2)
    have h3 := h2.sqrt (by positivity)
    convert ((h1.add h3).div_const 2).const_add 1 using 1
    field_simp [show Real.sqrt ((u - 1) ^ 2 + δ ^ 2) ≠ 0 by positivity]
  rw [hd.deriv]
  have habs : |(u - 1) / Real.sqrt ((u - 1) ^ 2 + δ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hlr := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

def truncS (δ : ℝ) (U : Field) (z : ℂ) : ℂ :=
  U.1 z / (Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)) : ℂ)

lemma truncS_contDiffS {δ : ℝ} (hδ : 0 < δ) {U : Field}
    (hU : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.1) :
    ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (truncS δ U) := by
  unfold truncS
  have hre : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (U.1 z).re) :=
    (Complex.reCLM.contDiff.of_le le_top).comp hU
  have him : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (U.1 z).im) :=
    (Complex.imCLM.contDiff.of_le le_top).comp hU
  have hns : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => ‖U.1 z‖ ^ 2) := by
    have heq : (fun z : ℂ => ‖U.1 z‖ ^ 2) = fun z : ℂ => (U.1 z).re ^ 2 + (U.1 z).im ^ 2 := by
      funext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]; exact (hre.pow 2).add (him.pow 2)
  have hsm : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => smoothMax1 δ (‖U.1 z‖ ^ 2)) :=
    ((smoothMax1_contDiff δ hδ).of_le le_top).comp hns
  have hden : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2))) := by
    rw [contDiff_iff_contDiffAt]; intro z
    have hsqrt : ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)) :=
      (Real.contDiffAt_sqrt (smoothMax1_pos δ _).ne').of_le (WithTop.coe_le_coe.mpr le_top)
    exact hsqrt.comp z hsm.contDiffAt
  have hinv : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)))⁻¹) :=
    hden.inv fun z => (Real.sqrt_pos.mpr (smoothMax1_pos δ _)).ne'
  have heq : (fun z : ℂ => U.1 z / ((Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)) : ℝ) : ℂ)) =
      fun z : ℂ => (Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)))⁻¹ • U.1 z := by
    funext z; rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  rw [heq]; exact hinv.smul hU

lemma truncS_norm_le_one (δ : ℝ) (U : Field) (z : ℂ) : ‖truncS δ U z‖ ≤ 1 := by
  unfold truncS
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_one (Real.sqrt_pos.mpr (smoothMax1_pos δ _))]
  exact Real.le_sqrt_of_sq_le (smoothMax1_ge_u δ (‖U.1 z‖ ^ 2))

private lemma hasDerivAt_norm_of_pos {f : ℝ → ℂ} {f' : ℂ} {θ : ℝ}
    (hf : HasDerivAt f f' θ) (hpos : 0 < ‖f θ‖) :
    HasDerivAt (fun t : ℝ => ‖f t‖) ((starRingEnd ℂ (f θ) * f').re / ‖f θ‖) θ := by
  have hre : HasDerivAt (fun t : ℝ => (f t).re) f'.re θ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hf
  have him : HasDerivAt (fun t : ℝ => (f t).im) f'.im θ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hf
  have hns : HasDerivAt (fun t : ℝ => (f t).re ^ 2 + (f t).im ^ 2)
      (2 * (starRingEnd ℂ (f θ) * f').re) θ := by
    have h1 := (hasDerivAt_pow 2 (f θ).re).comp θ hre
    have h2 := (hasDerivAt_pow 2 (f θ).im).comp θ him
    exact (h1.add h2).congr_deriv (by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Nat.cast_ofNat]; ring)
  have hne : (f θ).re ^ 2 + (f θ).im ^ 2 ≠ 0 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity
  have hsr := hns.sqrt hne
  have heq : (fun t : ℝ => Real.sqrt ((f t).re ^ 2 + (f t).im ^ 2)) = fun t : ℝ => ‖f t‖ :=
    funext fun t => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [heq] at hsr
  refine hsr.congr_deriv ?_
  have hrt : Real.sqrt ((f θ).re ^ 2 + (f θ).im ^ 2) = ‖f θ‖ := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [hrt]; field_simp [hpos.ne']

private lemma truncS_deriv_eq {U : Field} (hok : okS U) (δ : ℝ) (hδ : 0 < δ) (w d : ℂ) :
    let u := ‖U.1 w‖ ^ 2
    let s := smoothMax1 δ u
    let dφ := fderiv ℝ U.1 w d
    let du := 2 * (starRingEnd ℂ (U.1 w) * dφ).re
    HasDerivAt (fun t : ℝ => truncS δ U (w + d * (t : ℂ)))
      (dφ / (Real.sqrt s : ℂ) - U.1 w * ((deriv (smoothMax1 δ) u * du / (2 * s * Real.sqrt s) : ℝ) : ℂ)) 0 := by
  intro u s dφ du
  have hφt : HasDerivAt (fun t : ℝ => U.1 (w + d * (t : ℂ))) dφ 0 :=
    hasDerivAt_line (hok.1.differentiable smTop_ne_zero) w d
  have hu_t : HasDerivAt (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖ ^ 2) du 0 := by
    have heq : (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖ ^ 2) =
        fun t : ℝ => (U.1 (w + d * (t : ℂ))).re ^ 2 + (U.1 (w + d * (t : ℂ))).im ^ 2 :=
      funext fun t => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφt
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφt
    have h1 := (hasDerivAt_pow 2 (U.1 (w + d * ((0 : ℝ) : ℂ))).re).comp (0 : ℝ) hre
    have h2 := (hasDerivAt_pow 2 (U.1 (w + d * ((0 : ℝ) : ℂ))).im).comp (0 : ℝ) him
    exact (h1.add h2).congr_deriv (by
      dsimp only [du]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring)
  have hs_t : HasDerivAt (fun t : ℝ => smoothMax1 δ (‖U.1 (w + d * (t : ℂ))‖ ^ 2))
      (deriv (smoothMax1 δ) u * du) 0 := by
    have hsd : HasDerivAt (smoothMax1 δ) (deriv (smoothMax1 δ) u) (‖U.1 (w + d * ((0 : ℝ) : ℂ))‖ ^ 2) := by
      simpa [u] using ((smoothMax1_contDiff δ hδ).differentiable (by simp) u).hasDerivAt
    exact HasDerivAt.comp (h₂ := smoothMax1 δ) (0 : ℝ) hsd hu_t
  have hrt_t : HasDerivAt (fun t : ℝ => (Real.sqrt (smoothMax1 δ (‖U.1 (w + d * (t : ℂ))‖ ^ 2)) : ℂ))
      ((deriv (smoothMax1 δ) u * du / (2 * Real.sqrt s) : ℝ) : ℂ) 0 := by
    have hpos : smoothMax1 δ (‖U.1 (w + d * ((0 : ℝ) : ℂ))‖ ^ 2) ≠ 0 := by
      simpa [u] using (smoothMax1_pos δ u).ne'
    exact ((hs_t.sqrt hpos).congr_deriv (by simp [u, s])).ofReal_comp
  have hdiv := hφt.div hrt_t (by simpa [u, s] using Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (smoothMax1_pos δ u)).ne')
  refine hdiv.congr_deriv ?_
  have hsne : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (smoothMax1_pos δ u)).ne'
  have hsq_s : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt (smoothMax1_pos δ u).le
  have hs_ne_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (smoothMax1_pos δ u).ne'
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  change (dφ * (Real.sqrt s : ℂ) - U.1 w * ((deriv (smoothMax1 δ) u * du / (2 * Real.sqrt s) : ℝ) : ℂ)) / (Real.sqrt s : ℂ) ^ 2 = _
  push_cast; field_simp [hsne, hs_ne_c]; rw [← hsq_s]; ring

private lemma volume_zero_and_deriv_ne_zero_real {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    volume {x : ℝ | g x = 0 ∧ deriv g x ≠ 0} = 0 := by
  let S : Set ℝ := {x : ℝ | g x = 0 ∧ deriv g x ≠ 0}
  have hcount : S.Countable := by
    have hiso : ∀ x ∈ S, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ∩ S = {x} := fun x ⟨hx0, hxd⟩ => by
      have ht := (hg x).hasDerivAt.tendsto_slope_zero
      have hne : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, (t⁻¹ • (g (x + t) - g x)) ≠ 0 := ht.eventually_ne hxd
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨ε, hε, hball⟩ := hne
      refine ⟨ε, hε, Set.Subset.antisymm ?_ (fun y hy => by
        rw [Set.mem_singleton_iff.mp hy]; exact ⟨Metric.mem_ball_self hε, hx0, hxd⟩)⟩
      intro y ⟨hyb, hy0, _⟩
      by_contra hne_xy
      have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hne_xy
      have hdist : dist (y - x) 0 < ε := by
        simpa [Real.dist_eq] using (by simpa [Real.dist_eq] using hyb : |y - x| < ε)
      have h := hball hdist (by simpa using hsub_ne)
      rw [add_sub_cancel, hy0, hx0, sub_zero, smul_zero] at h
      exact h rfl
    choose ε hε huniq using fun x : S => hiso x.1 x.2
    have hdisj : Pairwise fun x y : S => Disjoint (Metric.ball x.1 (ε x / 2)) (Metric.ball y.1 (ε y / 2)) := by
      intro x y hxy; rw [Set.disjoint_left]; intro z hzx hzy
      have hdist : dist x.1 y.1 < ε x / 2 + ε y / 2 :=
        (dist_triangle_left x.1 y.1 z).trans_lt (by linarith [Metric.mem_ball.mp hzx, Metric.mem_ball.mp hzy])
      by_cases hle : ε y ≤ ε x
      · have hyin : y.1 ∈ Metric.ball x.1 (ε x) ∩ S := ⟨by rw [Metric.mem_ball, dist_comm]; linarith, y.2⟩
        rw [huniq x, Set.mem_singleton_iff] at hyin; exact hxy (Subtype.ext hyin.symm)
      · have hxin : x.1 ∈ Metric.ball y.1 (ε y) ∩ S := ⟨by rw [Metric.mem_ball]; linarith, x.2⟩
        rw [huniq y, Set.mem_singleton_iff] at hxin; exact hxy (Subtype.ext hxin)
    have hq : ∀ x : S, ∃ q : ℚ, (q : ℝ) ∈ Metric.ball x.1 (ε x / 2) := fun x => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x.1 - ε x / 2 < x.1 + ε x / 2 by linarith [hε x])
      exact ⟨q, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩
    choose q hqin using hq
    have hinj : Function.Injective q := fun x y hxy => by
      by_contra hne
      have h := Set.disjoint_left.mp (hdisj hne) (hqin x); rw [hxy] at h; exact h (hqin y)
    have : Countable S := Function.Injective.countable hinj
    exact Set.to_countable S
  exact hcount.measure_zero volume

private lemma volume_unit_level_bad_dir {U1 : ℂ → ℂ} (hU1 : ContDiff ℝ 1 U1) :
    volume {w : ℂ | ‖U1 w‖ ^ 2 = 1 ∧
      ((starRingEnd ℂ (U1 w) * fderiv ℝ U1 w 1).re ≠ 0 ∨
       (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w Complex.I).re ≠ 0)} = 0 := by
  let Sx : Set ℂ := {w : ℂ | ‖U1 w‖ ^ 2 = 1 ∧ (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w 1).re ≠ 0}
  let Sy : Set ℂ := {w : ℂ | ‖U1 w‖ ^ 2 = 1 ∧ (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w Complex.I).re ≠ 0}
  have hsub : {w : ℂ | ‖U1 w‖ ^ 2 = 1 ∧
      ((starRingEnd ℂ (U1 w) * fderiv ℝ U1 w 1).re ≠ 0 ∨
       (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w Complex.I).re ≠ 0)} ⊆ Sx ∪ Sy := fun w ⟨h1, h2⟩ =>
    h2.elim (fun hx => Or.inl ⟨h1, hx⟩) (fun hy => Or.inr ⟨h1, hy⟩)
  have hcd_re : Continuous (fun w : ℂ => (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w 1).re) :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp hU1.continuous).mul
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hU1.continuous_fderiv one_ne_zero)))
  have hcd_im : Continuous (fun w : ℂ => (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w Complex.I).re) :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp hU1.continuous).mul
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hU1.continuous_fderiv one_ne_zero)))
  have hSx_meas : MeasurableSet Sx :=
    (isClosed_eq (hU1.continuous.norm.pow 2) continuous_const).measurableSet.inter
      (isOpen_ne_fun hcd_re continuous_const).measurableSet
  have hSy_meas : MeasurableSet Sy :=
    (isClosed_eq (hU1.continuous.norm.pow 2) continuous_const).measurableSet.inter
      (isOpen_ne_fun hcd_im continuous_const).measurableSet
  have hU_d : Differentiable ℝ U1 := hU1.differentiable one_ne_zero
  have hSy0 : volume Sy = 0 := by
    let SyP : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' Sy
    have hSyP_meas : MeasurableSet SyP := Complex.measurableEquivRealProd.symm.measurable hSy_meas
    have hpre : Complex.measurableEquivRealProd ⁻¹' SyP = Sy := by ext w; simp [SyP]
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hSyP_meas.nullMeasurableSet,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hSyP_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hSyP_meas)).mpr (Eventually.of_forall fun x => ?_)
    let g : ℝ → ℝ := fun y => ‖U1 ⟨x, y⟩‖ ^ 2 - 1
    have hgd : ∀ y : ℝ, HasDerivAt g (2 * (starRingEnd ℂ (U1 ⟨x, y⟩) * fderiv ℝ U1 ⟨x, y⟩ Complex.I).re) y := fun y => by
      have hl : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) Complex.I y := by
        have he : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I :=
          funext fun t => Complex.ext (by simp) (by simp)
        rw [he]; simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      have hU_y := (hU_d ⟨x, y⟩).hasFDerivAt.comp_hasDerivAt y hl
      have heq : g = fun t => (U1 ⟨x, t⟩).re ^ 2 + (U1 ⟨x, t⟩).im ^ 2 - 1 :=
        funext fun t => by dsimp [g]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact ((((Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hU_y).pow 2).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hU_y).pow 2)).sub_const 1).congr_deriv (by
        simp [Complex.mul_re]; ring)
    exact measure_mono_null (s := Prod.mk x ⁻¹' SyP) (t := {y : ℝ | g y = 0 ∧ deriv g y ≠ 0}) (fun y hy =>
      ⟨sub_eq_zero.mpr hy.1, by rw [(hgd y).deriv]; exact mul_ne_zero two_ne_zero hy.2⟩)
      (volume_zero_and_deriv_ne_zero_real (fun y => (hgd y).differentiableAt))
  have hSx0 : volume Sx = 0 := by
    let SxP : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' Sx
    have hSxP_meas : MeasurableSet SxP := Complex.measurableEquivRealProd.symm.measurable hSx_meas
    have hpre : Complex.measurableEquivRealProd ⁻¹' SxP = Sx := by ext w; simp [SxP]
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hSxP_meas.nullMeasurableSet,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply_symm hSxP_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hSxP_meas)).mpr (Eventually.of_forall fun y => ?_)
    let g : ℝ → ℝ := fun x => ‖U1 ⟨x, y⟩‖ ^ 2 - 1
    have hgd : ∀ x : ℝ, HasDerivAt g (2 * (starRingEnd ℂ (U1 ⟨x, y⟩) * fderiv ℝ U1 ⟨x, y⟩ 1).re) x := fun x => by
      have hl : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) (1 : ℂ) x := by
        have he : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I :=
          funext fun t => Complex.ext (by simp) (by simp)
        rw [he]; exact (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
      have hU_x := (hU_d ⟨x, y⟩).hasFDerivAt.comp_hasDerivAt x hl
      have heq : g = fun t => (U1 ⟨t, y⟩).re ^ 2 + (U1 ⟨t, y⟩).im ^ 2 - 1 :=
        funext fun t => by dsimp [g]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact ((((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hU_x).pow 2).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hU_x).pow 2)).sub_const 1).congr_deriv (by
        simp [Complex.mul_re]; ring)
    exact measure_mono_null (s := (fun x => (x, y)) ⁻¹' SxP) (t := {x : ℝ | g x = 0 ∧ deriv g x ≠ 0}) (fun x hx =>
      ⟨sub_eq_zero.mpr hx.1, by rw [(hgd x).deriv]; exact mul_ne_zero two_ne_zero hx.2⟩)
      (volume_zero_and_deriv_ne_zero_real (fun x => (hgd x).differentiableAt))
  exact measure_mono_null hsub (measure_union_null hSx0 hSy0)

lemma core_deg_eq_flux {U : Field} (hok : okS U) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hcore : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖U.1 z‖ = 1 ∧ covX U z = 0 ∧ covY U z = 0 ∧ magB U z = 0) :
    deg U = (∫ z in Metric.ball (0 : ℂ) (R₀ + 1), magB U z) / (2 * Real.pi) := by
  let R : ℝ := R₀ + 1
  have hR : 0 < R := by linarith
  let seq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hseq_pos : ∀ m, 0 < seq m := fun m => by dsimp [seq]; positivity
  have hseq_tend : Tendsto seq atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdd_zero : ∀ z : ℂ, R₀ < ‖z‖ → degreeDensity U z = 0 := fun z hz => by
    obtain ⟨hn1, hx0, hy0, hB0⟩ := hcore z hz.le
    have hev : ∀ᶠ w : ℂ in nhds z, trunc U w = U.1 w := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      unfold trunc; exact ite_eq_left (hcore w hw.le).1.le
    have hdxT : dxT U z = covX U z := by
      unfold dxT covX; rw [hev.self_of_nhds]
      have hc0 : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
      have hev1 : (fun t : ℝ => trunc U (z + (t : ℂ))) =ᶠ[nhds 0] fun t : ℝ => U.1 (z + (t : ℂ)) :=
        hc0.eventually (show ∀ᶠ w : ℂ in nhds (z + ((0 : ℝ) : ℂ)), trunc U w = U.1 w by
          simpa only [Complex.ofReal_zero, add_zero] using hev)
      rw [hev1.deriv_eq]
    have hdyT : dyT U z = covY U z := by
      unfold dyT covY; rw [hev.self_of_nhds]
      have hc0 : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
      have hev1 : (fun t : ℝ => trunc U (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0] fun t : ℝ => U.1 (z + Complex.I * (t : ℂ)) :=
        hc0.eventually (show ∀ᶠ w : ℂ in nhds (z + Complex.I * ((0 : ℝ) : ℂ)), trunc U w = U.1 w by
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hev)
      rw [hev1.deriv_eq]
    unfold degreeDensity; rw [hdxT, hdyT, hB0, hx0, hy0]; simp
  let F_m : ℕ → ℂ → ℝ := fun m w =>
    (Metric.ball (0 : ℂ) R).indicator (fun w =>
      let Uδ : Field := (truncS (seq m) U, U.2.1, U.2.2)
      magB U w * (1 - ‖Uδ.1 w‖ ^ 2) + 2 * (starRingEnd ℂ (covX Uδ w) * covY Uδ w).im) w
  let F_lim : ℂ → ℝ := (Metric.ball (0 : ℂ) R).indicator (fun w => (2 * Real.pi) * degreeDensity U w)
  have hFm_eq_flux : ∀ m : ℕ, (∫ w : ℂ, F_m m w) = ∫ z in Metric.ball (0 : ℂ) R, magB U z := by
    intro m
    let δ := seq m; have hδ := hseq_pos m
    let Uδ : Field := (truncS δ U, U.2.1, U.2.2)
    have hψ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) Uδ.1 := truncS_contDiffS hδ hok.1
    have hokδ : okS Uδ := ⟨hψ_cd, hok.2.1, hok.2.2⟩
    let jx : ℂ → ℝ := fun w => (starRingEnd ℂ (Uδ.1 w) * covX Uδ w).im
    let jy : ℂ → ℝ := fun w => (starRingEnd ℂ (Uδ.1 w) * covY Uδ w).im
    have hj_cd : ContDiff ℝ 2 jx ∧ ContDiff ℝ 2 jy := by
      have hcx : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (covX Uδ) := by
        have heq : covX Uδ = fun w => fderiv ℝ Uδ.1 w 1 - Complex.I * (U.2.1 w : ℂ) * Uδ.1 w :=
          funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hψ_cd.differentiable smTop_ne_zero)]
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hψ_cd.fderiv_right smTop_add_one_le)).sub
          ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp hok.2.1)).mul hψ_cd)
      have hcy : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (covY Uδ) := by
        have heq : covY Uδ = fun w => fderiv ℝ Uδ.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * Uδ.1 w :=
          funext fun w => by unfold covY; rw [deriv_y_eq_fderiv (hψ_cd.differentiable smTop_ne_zero)]
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp (hψ_cd.fderiv_right smTop_add_one_le)).sub
          ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp hok.2.2)).mul hψ_cd)
      exact ⟨((Complex.imCLM.contDiff.of_le le_top).comp
          (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hψ_cd).mul hcx)).of_le two_le_smTop,
        ((Complex.imCLM.contDiff.of_le le_top).comp
          (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hψ_cd).mul hcy)).of_le two_le_smTop⟩
    have h1 := green_disc_center ((hok.2.1.of_le two_le_smTop).add hj_cd.1)
      ((hok.2.2.of_le two_le_smTop).add hj_cd.2) 0 hR.le
    have h2 := green_disc_center (hok.2.1.of_le two_le_smTop) (hok.2.2.of_le two_le_smTop) 0 hR.le
    rw [show (∫ w : ℂ, F_m m w) = ∫ w in Metric.ball (0 : ℂ) R,
        (dx (fun w => U.2.2 w + jy w) w - dy (fun w => U.2.1 w + jx w) w) by
      rw [show (∫ w : ℂ, F_m m w) = ∫ w in Metric.ball (0 : ℂ) R,
          (magB U w * (1 - ‖Uδ.1 w‖ ^ 2) + 2 * (starRingEnd ℂ (covX Uδ w) * covY Uδ w).im) from
        integral_indicator measurableSet_ball]
      exact setIntegral_congr_fun measurableSet_ball fun w _ => (curl_smooth_U hokδ w).symm]
    rw [h1]
    change _ = ∫ z in Metric.ball (0 : ℂ) R, (dx U.2.2 z - dy U.2.1 z)
    rw [h2]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    let z := (0 : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hnm : R₀ < ‖z‖ := by
      have : ‖z‖ = R := by simp [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm Complex.I]
      linarith
    have hc_eq : ∀ᶠ w : ℂ in nhds z, ‖U.1 w‖ = 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnm] with w hw
      exact (hcore w hw.le).1
    have htr_ev : ∀ᶠ w : ℂ in nhds z, Uδ.1 w = (Real.sqrt (smoothMax1 δ 1))⁻¹ • U.1 w := by
      filter_upwards [hc_eq] with w hw
      change U.1 w / (Real.sqrt (smoothMax1 δ (‖U.1 w‖ ^ 2)) : ℂ) = _
      rw [hw, one_pow, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    have hcov_zero : covX Uδ z = 0 ∧ covY Uδ z = 0 := by
      obtain ⟨_, hx0, hy0, _⟩ := hcore z hnm.le
      constructor
      · unfold covX at hx0 ⊢
        have hc0 : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
        have hev : (fun t : ℝ => Uδ.1 (z + (t : ℂ))) =ᶠ[nhds 0]
            fun t : ℝ => (Real.sqrt (smoothMax1 δ 1))⁻¹ • U.1 (z + (t : ℂ)) :=
          hc0.eventually (show ∀ᶠ w : ℂ in nhds (z + ((0 : ℝ) : ℂ)), Uδ.1 w = (Real.sqrt (smoothMax1 δ 1))⁻¹ • U.1 w by
            simpa only [Complex.ofReal_zero, add_zero] using htr_ev)
        have hdu : HasDerivAt (fun t : ℝ => U.1 (z + (t : ℂ))) (deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0) 0 := by
          have h := hasDerivAt_line (hok.1.differentiable smTop_ne_zero) z 1
          simp only [one_mul] at h; rwa [h.deriv]
        rw [((hdu.const_smul (Real.sqrt (smoothMax1 δ 1))⁻¹).congr_of_eventuallyEq hev).deriv, htr_ev.self_of_nhds,
          Complex.real_smul, Complex.real_smul]
        have : (Real.sqrt (smoothMax1 δ 1) : ℂ)⁻¹ * deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 -
            Complex.I * (U.2.1 z : ℂ) * ((Real.sqrt (smoothMax1 δ 1) : ℂ)⁻¹ * U.1 z) =
            (Real.sqrt (smoothMax1 δ 1) : ℂ)⁻¹ * (deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 -
            Complex.I * (U.2.1 z : ℂ) * U.1 z) := by ring
        simpa [hx0] using this
      · unfold covY at hy0 ⊢
        have hc0 : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
        have hev : (fun t : ℝ => Uδ.1 (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0]
            fun t : ℝ => (Real.sqrt (smoothMax1 δ 1))⁻¹ • U.1 (z + Complex.I * (t : ℂ)) :=
          hc0.eventually (show ∀ᶠ w : ℂ in nhds (z + Complex.I * ((0 : ℝ) : ℂ)), Uδ.1 w = (Real.sqrt (smoothMax1 δ 1))⁻¹ • U.1 w by
            simpa only [Complex.ofReal_zero, mul_zero, add_zero] using htr_ev)
        have hdu : HasDerivAt (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0) 0 := by
          have h := hasDerivAt_line (hok.1.differentiable smTop_ne_zero) z Complex.I
          rwa [h.deriv]
        rw [((hdu.const_smul (Real.sqrt (smoothMax1 δ 1))⁻¹).congr_of_eventuallyEq hev).deriv, htr_ev.self_of_nhds,
          Complex.real_smul, Complex.real_smul]
        have : (Real.sqrt (smoothMax1 δ 1) : ℂ)⁻¹ * deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 -
            Complex.I * (U.2.2 z : ℂ) * ((Real.sqrt (smoothMax1 δ 1) : ℂ)⁻¹ * U.1 z) =
            (Real.sqrt (smoothMax1 δ 1) : ℂ)⁻¹ * (deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 -
            Complex.I * (U.2.2 z : ℂ) * U.1 z) := by ring
        simpa [hy0] using this
    dsimp only [jx, jy]
    rw [show (0 : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = z from rfl, hcov_zero.1, hcov_zero.2]
    simp
  -- Bounds on closedBall 0 R for DCT
  have hK := isCompact_closedBall (0 : ℂ) R
  obtain ⟨b1, hb1⟩ := hK.exists_bound_of_continuousOn hok.1.continuous.continuousOn
  obtain ⟨b2, hb2⟩ := hK.exists_bound_of_continuousOn
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).continuousOn
  obtain ⟨b3, hb3⟩ := hK.exists_bound_of_continuousOn
    ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).continuousOn
  obtain ⟨b4, hb4⟩ := hK.exists_bound_of_continuousOn hok.2.1.continuous.continuousOn
  obtain ⟨b5, hb5⟩ := hK.exists_bound_of_continuousOn hok.2.2.continuous.continuousOn
  obtain ⟨b6, hb6⟩ := hK.exists_bound_of_continuousOn (magB_cont hok).continuousOn
  let M0 : ℝ := max (max (max b1 b2) (max b3 b4)) (max (max b5 b6) 0)
  have hM0 : 0 ≤ M0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have htruncS_bd : ∀ (δ : ℝ) (hδ : 0 < δ) (w d : ℂ),
      ‖deriv (fun t : ℝ => truncS δ U (w + d * (t : ℂ))) 0‖ ≤ 2 * ‖fderiv ℝ U.1 w d‖ := by
    intro δ hδ w d
    rw [(truncS_deriv_eq hok δ hδ w d).deriv]
    set u := ‖U.1 w‖ ^ 2; set s := smoothMax1 δ u; set dφ := fderiv ℝ U.1 w d
    set du := 2 * (starRingEnd ℂ (U.1 w) * dφ).re
    have hs1 : 1 ≤ s := smoothMax1_ge_one δ u
    have hsu : u ≤ s := smoothMax1_ge_u δ u
    have hsrt1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs1
    have hsd := smoothMax1_deriv_bounds hδ u
    have h1 : ‖dφ / (Real.sqrt s : ℂ)‖ ≤ ‖dφ‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_self (norm_nonneg _) hsrt1
    have hdu : |du| ≤ 2 * ‖U.1 w‖ * ‖dφ‖ := by
      dsimp only [du]; rw [abs_mul, abs_of_pos two_pos, mul_assoc]
      gcongr; exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
    have h2 : ‖U.1 w * ((deriv (smoothMax1 δ) u * du / (2 * s * Real.sqrt s) : ℝ) : ℂ)‖ ≤ ‖dφ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg hsd.1, abs_of_pos (by positivity : 0 < 2 * s * Real.sqrt s)]
      calc ‖U.1 w‖ * (deriv (smoothMax1 δ) u * |du| / (2 * s * Real.sqrt s))
          ≤ ‖U.1 w‖ * (1 * (2 * ‖U.1 w‖ * ‖dφ‖) / (2 * s * Real.sqrt s)) := by gcongr; exact hsd.2
        _ = (u / s) * (‖dφ‖ / Real.sqrt s) := by
            dsimp [u]; field_simp [show s ≠ 0 by positivity, show Real.sqrt s ≠ 0 by positivity]
        _ ≤ 1 * ‖dφ‖ := mul_le_mul (div_le_one_of_le₀ hsu (by linarith))
            (div_le_self (norm_nonneg _) hsrt1) (by positivity) zero_le_one
        _ = ‖dφ‖ := one_mul _
    exact (norm_sub_le _ _).trans (by linarith)
  let Cbd : ℝ := M0 + 18 * M0 ^ 2
  have hFm_bd : ∀ m w, ‖F_m m w‖ ≤ (Metric.ball (0 : ℂ) R).indicator (fun _ => Cbd) w := by
    intro m w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) R
    · simp only [F_m, Set.indicator_of_mem hw]
      have hwc := Metric.ball_subset_closedBall hw
      have h2 : ‖fderiv ℝ U.1 w 1‖ ≤ M0 := (hb2 w hwc).trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      have h3 : ‖fderiv ℝ U.1 w Complex.I‖ ≤ M0 := (hb3 w hwc).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      have h4 : |U.2.1 w| ≤ M0 := by have := hb4 w hwc; rw [Real.norm_eq_abs] at this; exact this.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      have h5 : |U.2.2 w| ≤ M0 := by have := hb5 w hwc; rw [Real.norm_eq_abs] at this; exact this.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h6 : |magB U w| ≤ M0 := by have := hb6 w hwc; rw [Real.norm_eq_abs] at this; exact this.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      let Uδ : Field := (truncS (seq m) U, U.2.1, U.2.2)
      have ht1 : ‖Uδ.1 w‖ ≤ 1 := truncS_norm_le_one _ _ _
      have hcx : ‖covX Uδ w‖ ≤ 3 * M0 := by
        unfold covX; have hd1 := htruncS_bd (seq m) (hseq_pos m) w 1; simp only [one_mul] at hd1
        have hsub := norm_sub_le (deriv (fun t : ℝ => Uδ.1 (w + (t : ℂ))) 0) (Complex.I * (U.2.1 w : ℂ) * Uδ.1 w)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hsub
        linarith [mul_le_mul h4 ht1 (norm_nonneg _) hM0]
      have hcy : ‖covY Uδ w‖ ≤ 3 * M0 := by
        unfold covY; have hd2 := htruncS_bd (seq m) (hseq_pos m) w Complex.I
        have hsub := norm_sub_le (deriv (fun t : ℝ => Uδ.1 (w + Complex.I * (t : ℂ))) 0) (Complex.I * (U.2.2 w : ℂ) * Uδ.1 w)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hsub
        linarith [mul_le_mul h5 ht1 (norm_nonneg _) hM0]
      have ht01 : 0 ≤ 1 - ‖Uδ.1 w‖ ^ 2 ∧ 1 - ‖Uδ.1 w‖ ^ 2 ≤ 1 :=
        ⟨by nlinarith [norm_nonneg (Uδ.1 w)], by nlinarith [norm_nonneg (Uδ.1 w)]⟩
      have hta : |magB U w * (1 - ‖Uδ.1 w‖ ^ 2)| ≤ M0 := by
        rw [abs_mul, abs_of_nonneg ht01.1]; nlinarith
      have htb : |2 * (starRingEnd ℂ (covX Uδ w) * covY Uδ w).im| ≤ 18 * M0 ^ 2 := by
        rw [abs_mul, abs_of_pos two_pos]
        have := (Complex.abs_im_le_norm (starRingEnd ℂ (covX Uδ w) * covY Uδ w)).trans
          (by rw [norm_mul, Complex.norm_conj])
        nlinarith [mul_le_mul hcx hcy (norm_nonneg _) (by positivity)]
      rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add hta htb)
    · simp [F_m, Set.indicator_of_notMem hw]
  have hFm_meas : ∀ m, AEStronglyMeasurable (F_m m) volume := fun m => by
    let Uδ : Field := (truncS (seq m) U, U.2.1, U.2.2)
    have hψ_cd := truncS_contDiffS (hseq_pos m) hok.1
    have hcx_c : Continuous (covX Uδ) := by
      have heq : covX Uδ = fun w => fderiv ℝ Uδ.1 w 1 - Complex.I * (U.2.1 w : ℂ) * Uδ.1 w :=
        funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hψ_cd.differentiable smTop_ne_zero)]
      rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hψ_cd.continuous_fderiv smTop_ne_zero)).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.1.continuous)).mul hψ_cd.continuous)
    have hcy_c : Continuous (covY Uδ) := by
      have heq : covY Uδ = fun w => fderiv ℝ Uδ.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * Uδ.1 w :=
        funext fun w => by unfold covY; rw [deriv_y_eq_fderiv (hψ_cd.differentiable smTop_ne_zero)]
      rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hψ_cd.continuous_fderiv smTop_ne_zero)).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.2.continuous)).mul hψ_cd.continuous)
    have hc : Continuous (fun w => magB U w * (1 - ‖Uδ.1 w‖ ^ 2) + 2 * (starRingEnd ℂ (covX Uδ w) * covY Uδ w).im) :=
      ((magB_cont hok).mul (continuous_const.sub ((continuous_norm.comp hψ_cd.continuous).pow 2))).add
        (continuous_const.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hcx_c).mul hcy_c)))
    exact (hc.measurable.indicator measurableSet_ball).aestronglyMeasurable
  have htruncS_tend : ∀ w : ℂ, Tendsto (fun m => truncS (seq m) U w) atTop (nhds (trunc U w)) := fun w => by
    have hs_tend : Tendsto (fun m => smoothMax1 (seq m) (‖U.1 w‖ ^ 2)) atTop (nhds (max 1 (‖U.1 w‖ ^ 2))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hseq_tend.div_const 2))
      intro m; rw [Real.norm_of_nonneg (sub_nonneg.mpr (max_le (smoothMax1_ge_one _ _) (smoothMax1_ge_u _ _)))]
      exact smoothMax1_sub_max_le (hseq_pos m) _
    have hrt := (Real.continuous_sqrt.tendsto _).comp hs_tend
    have hpos_m : Real.sqrt (max 1 (‖U.1 w‖ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))).ne'
    have hlim := (tendsto_const_nhds (x := U.1 w)).div (Complex.continuous_ofReal.tendsto _ |>.comp hrt)
      (Complex.ofReal_ne_zero.mpr hpos_m)
    refine hlim.congr' (Eventually.of_forall fun _ => rfl) |>.trans_eq ?_
    unfold trunc; split_ifs with h
    · rw [max_eq_left (by nlinarith [norm_nonneg (U.1 w)]), Real.sqrt_one, Complex.ofReal_one, div_one]
    · rw [max_eq_right (by nlinarith [norm_nonneg (U.1 w)]), Real.sqrt_sq (norm_nonneg _)]
  have htruncS_d_tend : ∀ w d : ℂ, ‖U.1 w‖ ^ 2 ≠ 1 →
      Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + d * (t : ℂ))) 0) atTop
        (nhds (deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0)) := fun w d hne => by
    set u := ‖U.1 w‖ ^ 2; set dφ := fderiv ℝ U.1 w d; set du := 2 * (starRingEnd ℂ (U.1 w) * dφ).re
    have hφt := hasDerivAt_line (hok.1.differentiable smTop_ne_zero) w d
    have hsd_tend : Tendsto (fun m => deriv (smoothMax1 (seq m)) u) atTop (nhds (if u < 1 then (0 : ℝ) else 1)) := by
      have hd_eq : ∀ m, deriv (smoothMax1 (seq m)) u =
          (1 + (u - 1) / Real.sqrt ((u - 1) ^ 2 + (seq m) ^ 2)) / 2 := fun m => by
        unfold smoothMax1
        have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 u := (hasDerivAt_id u).sub_const 1
        have h2 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 + (seq m) ^ 2) (2 * (u - 1)) u := by
          simpa [pow_one] using (h1.pow 2).add_const ((seq m) ^ 2)
        have h3 := h2.sqrt (by positivity [hseq_pos m])
        exact ((((h1.add h3).div_const 2).const_add 1).congr_deriv (by
          field_simp [show Real.sqrt ((u - 1) ^ 2 + (seq m) ^ 2) ≠ 0 by positivity [hseq_pos m]])).deriv
      simp_rw [hd_eq]
      have hsq_t : Tendsto (fun m => Real.sqrt ((u - 1) ^ 2 + (seq m) ^ 2)) atTop (nhds |u - 1|) := by
        rw [← Real.sqrt_sq_eq_abs]
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp
          ((tendsto_const_nhds (x := (u - 1) ^ 2)).add (hseq_tend.pow 2))
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := u - 1)).div hsq_t (abs_ne_zero.mpr (sub_ne_zero.mpr hne)))).div_const 2
      split_ifs with hlt
      · rw [abs_of_neg (by linarith)] at hlim; convert hlim using 1; field_simp [show u - 1 ≠ 0 by linarith]; ring
      · have hgt : 1 < u := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        rw [abs_of_pos (by linarith)] at hlim; convert hlim using 1; field_simp [show u - 1 ≠ 0 by linarith]; ring
    have hs_tend : Tendsto (fun m => smoothMax1 (seq m) u) atTop (nhds (max 1 u)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hseq_tend.div_const 2))
      intro m; rw [Real.norm_of_nonneg (sub_nonneg.mpr (max_le (smoothMax1_ge_one _ _) (smoothMax1_ge_u _ _)))]
      exact smoothMax1_sub_max_le (hseq_pos m) _
    have hrt_t := (Real.continuous_sqrt.tendsto _).comp hs_tend
    have hlim_d := ((tendsto_const_nhds (x := dφ)).div (Complex.continuous_ofReal.tendsto _ |>.comp hrt_t)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))).ne')).sub
      ((tendsto_const_nhds (x := U.1 w)).mul (Complex.continuous_ofReal.tendsto _ |>.comp
        ((hsd_tend.mul_const du).div (((tendsto_const_nhds (x := (2 : ℝ))).mul hs_tend).mul hrt_t)
          (by positivity [Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left 1 u))]))))
    have hlim_eq := hlim_d.congr fun m => ((truncS_deriv_eq hok (seq m) (hseq_pos m) w d).deriv).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖U.1 w‖ < 1 := by nlinarith [norm_nonneg (U.1 w)]
      have hev : ∀ᶠ t : ℝ in nhds 0, trunc U (w + d * (t : ℂ)) = U.1 (w + d * (t : ℂ)) := by
        have hct : Continuous (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖) :=
          continuous_norm.comp (hok.1.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        filter_upwards [(isOpen_lt hct continuous_const).mem_nhds (by simpa using hlt1)] with t ht
        unfold trunc; exact ite_eq_left ht.le
      rw [(hφt.congr_of_eventuallyEq hev).deriv]
      have htarget : dφ / (Real.sqrt (max 1 u) : ℂ) -
          U.1 w * (((if u < 1 then (0 : ℝ) else 1) * du / (2 * max 1 u * Real.sqrt (max 1 u)) : ℝ) : ℂ) = dφ := by
        rw [ite_eq_left hlt, max_eq_left hlt.le, Real.sqrt_one]; simp
      rw [htarget] at hlim_eq; exact hlim_eq
    · have hgt1 : 1 < ‖U.1 w‖ := by nlinarith [norm_nonneg (U.1 w)]
      have hev : ∀ᶠ t : ℝ in nhds 0, trunc U (w + d * (t : ℂ)) = U.1 (w + d * (t : ℂ)) / (‖U.1 (w + d * (t : ℂ))‖ : ℂ) := by
        have hct : Continuous (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖) :=
          continuous_norm.comp (hok.1.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        filter_upwards [(isOpen_lt continuous_const hct).mem_nhds (by simpa using hgt1)] with t ht
        unfold trunc; exact ite_eq_right (not_le_of_gt ht)
      have hnorm_t : HasDerivAt (fun t : ℝ => (‖U.1 (w + d * (t : ℂ))‖ : ℂ)) ((du / (2 * Real.sqrt u) : ℝ) : ℂ) 0 := by
        have hp : 0 < ‖U.1 (w + d * ((0 : ℝ) : ℂ))‖ := by simpa using (show 0 < ‖U.1 w‖ by linarith)
        refine ((hasDerivAt_norm_of_pos hφt hp).congr_deriv ?_).ofReal_comp
        simp only [Complex.ofReal_zero, mul_zero, add_zero, u, du, Real.sqrt_sq (norm_nonneg _)]; ring
      have hderiv_tr : deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0 =
          dφ / (‖U.1 w‖ : ℂ) - U.1 w * ((du / (2 * u * ‖U.1 w‖) : ℝ) : ℂ) := by
        have hd := (hφt.div hnorm_t (by simpa using Complex.ofReal_ne_zero.mpr (by linarith : ‖U.1 w‖ ≠ 0))).congr_of_eventuallyEq hev
        refine hd.deriv.trans ?_
        have hne0 : (‖U.1 w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        simp only [Complex.ofReal_zero, mul_zero, add_zero]
        change (dφ * (‖U.1 w‖ : ℂ) - U.1 w * ((du / (2 * Real.sqrt u) : ℝ) : ℂ)) / (‖U.1 w‖ : ℂ) ^ 2 = _
        rw [Real.sqrt_sq (norm_nonneg _)]; dsimp only [u]; push_cast; field_simp [hne0]
      rw [hderiv_tr]
      have htarget : dφ / (Real.sqrt (max 1 u) : ℂ) -
          U.1 w * (((if u < 1 then (0 : ℝ) else 1) * du / (2 * max 1 u * Real.sqrt (max 1 u)) : ℝ) : ℂ) =
          dφ / (‖U.1 w‖ : ℂ) - U.1 w * ((du / (2 * u * ‖U.1 w‖) : ℝ) : ℂ) := by
        rw [ite_eq_right (not_lt_of_gt hgt), max_eq_right hgt.le, Real.sqrt_sq (norm_nonneg _), one_mul]
      rw [htarget] at hlim_eq; exact hlim_eq
  have htruncS_d_tend_flat : ∀ w d : ℂ, ‖U.1 w‖ ^ 2 = 1 →
      (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w d).re = 0 →
      Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + d * (t : ℂ))) 0) atTop
        (nhds (deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0)) := fun w d hsq hre0 => by
    set dφ := fderiv ℝ U.1 w d
    have hnorm1 : ‖U.1 w‖ = 1 := by nlinarith [norm_nonneg (U.1 w)]
    have hφt := hasDerivAt_line (hok.1.differentiable smTop_ne_zero) w d
    have hnorm_t : HasDerivAt (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖) 0 0 :=
      (hasDerivAt_norm_of_pos hφt (by rw [Complex.ofReal_zero, mul_zero, add_zero, hnorm1]; exact one_pos)).congr_deriv (by
        rw [Complex.ofReal_zero, mul_zero, add_zero, hre0, zero_div])
    have hdiff_d : HasDerivAt (fun t : ℝ => trunc U (w + d * (t : ℂ)) - U.1 (w + d * (t : ℂ))) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hnorm_t).abs; rw [abs_zero] at hsl
      refine squeeze_zero_norm ?_ hsl; intro t
      simp only [zero_add, Complex.ofReal_zero, mul_zero, add_zero, smul_eq_mul]
      rw [show trunc U w = U.1 w by unfold trunc; exact ite_eq_left hnorm1.le,
        sub_self, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_inv, hnorm1]
      gcongr; unfold trunc; split_ifs with h
      · rw [sub_self, norm_zero]; exact abs_nonneg _
      · have hgt : 1 < ‖U.1 (w + d * (t : ℂ))‖ := lt_of_not_ge h
        have hpos : 0 < ‖U.1 (w + d * (t : ℂ))‖ := lt_trans one_pos hgt
        have heq : U.1 (w + d * (t : ℂ)) / (‖U.1 (w + d * (t : ℂ))‖ : ℂ) - U.1 (w + d * (t : ℂ)) =
            ((‖U.1 (w + d * (t : ℂ))‖⁻¹ - 1 : ℝ) : ℂ) * U.1 (w + d * (t : ℂ)) := by push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by have := inv_lt_one_of_one_lt₀ hgt; linarith), abs_of_pos (by linarith)]
        field_simp [hpos.ne']; linarith
    have hderiv_tr : deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0 = dφ := by
      have hsum := (hdiff_d.add hφt).congr_of_eventuallyEq (Eventually.of_forall fun t => (sub_add_cancel (trunc U (w + d * (t : ℂ))) (U.1 (w + d * (t : ℂ)))).symm)
      simpa only [zero_add] using hsum.deriv
    rw [hderiv_tr]
    have hs_tend : Tendsto (fun m => smoothMax1 (seq m) (1 : ℝ)) atTop (nhds 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hseq_tend.div_const 2))
      intro m; rw [Real.norm_of_nonneg (sub_nonneg.mpr (smoothMax1_ge_one _ _))]
      simpa using smoothMax1_sub_max_le (hseq_pos m) 1
    have hrt_t := (Real.continuous_sqrt.tendsto _).comp hs_tend; rw [Real.sqrt_one] at hrt_t
    have hlim_d := (tendsto_const_nhds (x := dφ)).div
      ((Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hrt_t) (Complex.ofReal_ne_zero.mpr one_ne_zero)
    rw [Complex.ofReal_one, div_one] at hlim_d
    exact hlim_d.congr fun m => by
      have hd := (truncS_deriv_eq hok (seq m) (hseq_pos m) w d).deriv.symm
      rw [hsq, hre0] at hd
      dsimp only [Function.comp_def, Pi.div_apply]
      simpa only [mul_zero, zero_div, Complex.ofReal_zero, sub_zero] using hd
  have hFm_ae : ∀ᵐ w : ℂ, Tendsto (fun m => F_m m w) atTop (nhds (F_lim w)) := by
    have hZ0 := volume_unit_level_bad_dir (hok.1.of_le one_le_smTop)
    have hgood : ∀ᵐ w : ℂ, ‖U.1 w‖ ^ 2 ≠ 1 ∨
        ((starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w 1).re = 0 ∧
         (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w Complex.I).re = 0) := by
      have h : ∀ᵐ w : ℂ, ¬(‖U.1 w‖ ^ 2 = 1 ∧
          ((starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w 1).re ≠ 0 ∨
           (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w Complex.I).re ≠ 0)) := by
        rw [ae_iff]; exact measure_mono_null (fun w hw => not_not.mp hw) hZ0
      filter_upwards [h] with w hw
      by_cases h1 : ‖U.1 w‖ ^ 2 = 1
      · right; by_contra hbad; push Not at hbad
        exact hw ⟨h1, by by_cases hx : (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w 1).re = 0
                         · exact Or.inr (hbad hx)
                         · exact Or.inl hx⟩
      · exact Or.inl h1
    filter_upwards [hgood] with w hw_good
    by_cases hw : w ∈ Metric.ball (0 : ℂ) R
    · simp only [F_m, F_lim, Set.indicator_of_mem hw]
      rw [show (2 * Real.pi) * degreeDensity U w =
          magB U w * (1 - ‖trunc U w‖ ^ 2) + 2 * (starRingEnd ℂ (dxT U w) * dyT U w).im by
        unfold degreeDensity; field_simp [Real.pi_pos.ne']]
      have htr_t := htruncS_tend w
      have hdx_lim : Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + (t : ℂ))) 0) atTop
          (nhds (deriv (fun t : ℝ => trunc U (w + (t : ℂ))) 0)) := by
        by_cases h1 : ‖U.1 w‖ ^ 2 = 1
        · simpa only [one_mul] using htruncS_d_tend_flat w 1 h1 (hw_good.resolve_left (not_not.mpr h1)).1
        · simpa only [one_mul] using htruncS_d_tend w 1 h1
      have hdy_lim : Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + Complex.I * (t : ℂ))) 0) atTop
          (nhds (deriv (fun t : ℝ => trunc U (w + Complex.I * (t : ℂ))) 0)) := by
        by_cases h1 : ‖U.1 w‖ ^ 2 = 1
        · exact htruncS_d_tend_flat w Complex.I h1 (hw_good.resolve_left (not_not.mpr h1)).2
        · exact htruncS_d_tend w Complex.I h1
      have hcx_t := hdx_lim.sub ((tendsto_const_nhds (x := Complex.I * (U.2.1 w : ℂ))).mul htr_t)
      have hcy_t := hdy_lim.sub ((tendsto_const_nhds (x := Complex.I * (U.2.2 w : ℂ))).mul htr_t)
      exact ((tendsto_const_nhds (x := magB U w)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (htr_t.norm.pow 2))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (Complex.continuous_im.tendsto _ |>.comp
          (((Complex.continuous_conj.tendsto _).comp hcx_t).mul hcy_t)))
    · simp [F_m, F_lim, Set.indicator_of_notMem hw]
  have hbd_int : Integrable ((Metric.ball (0 : ℂ) R).indicator (fun _ => Cbd)) volume :=
    (integrableOn_const (hs := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)).integrable_indicator measurableSet_ball
  have hdct := tendsto_integral_of_dominated_convergence _ hFm_meas hbd_int
    (fun m => Eventually.of_forall (hFm_bd m)) hFm_ae
  have hlim_eq : (∫ w : ℂ, F_lim w) = ∫ z in Metric.ball (0 : ℂ) R, magB U z :=
    tendsto_nhds_unique hdct (tendsto_const_nhds.congr fun m => (hFm_eq_flux m).symm)
  have hdeg_eq : (2 * Real.pi) * deg U = ∫ w : ℂ, F_lim w := by
    have heq : (fun w : ℂ => (2 * Real.pi) * degreeDensity U w) = F_lim := funext fun w => by
      dsimp only [F_lim]
      by_cases hw : w ∈ Metric.ball (0 : ℂ) R
      · exact (Set.indicator_of_mem hw (fun w => (2 * Real.pi) * degreeDensity U w)).symm
      · rw [Set.indicator_of_notMem hw, hdd_zero w (by
          have : R ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hw
          linarith), mul_zero]
    unfold deg; rw [← integral_const_mul, heq]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact (eq_div_iff h2pi).mpr (by linarith [hdeg_eq, hlim_eq])

lemma core_en_ge_pi_deg {s : ℝ} (hs : 1 ≤ s) {U : Field} (hok : okS U) (hc : core U) :
    Real.pi * deg U ≤ en s U := by
  obtain ⟨R₀, hR₀, hcore, hbound⟩ := core_flux_eq_en_bound hs hok hc
  rw [core_deg_eq_flux hok hR₀ hcore]
  have h1 : Real.pi * ((∫ z in Metric.ball (0 : ℂ) (R₀ + 1), magB U z) / (2 * Real.pi)) =
      (1 / 2 : ℝ) * (∫ z in Metric.ball (0 : ℂ) (R₀ + 1), magB U z) := by
    field_simp [Real.pi_pos.ne']
  linarith

/-! ### Explicit degree-1 finite-core witness and `1/2 ≤ beta s` -/

lemma core_witness_one : ∃ U : Field, okS U ∧ core U ∧ deg U = 1 := by
  let η : ℝ → ℝ := smoothStep 0 1
  let χ : ℝ → ℝ := smoothStep (1 / 2) 1
  let ρ : ℂ → ℝ := fun z => z.re ^ 2 + z.im ^ 2
  have hρ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) ρ :=
    ((Complex.reCLM.contDiff.of_le le_top).pow 2).add ((Complex.imCLM.contDiff.of_le le_top).pow 2)
  have hρ_eq : ∀ z : ℂ, ρ z = ‖z‖ ^ 2 := fun z => by
    dsimp only [ρ]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  let den : ℂ → ℝ := fun z => Real.sqrt (χ (ρ z) * ρ z + (1 - χ (ρ z)))
  have hden_ge : ∀ z : ℂ, 1 / 2 ≤ χ (ρ z) * ρ z + (1 - χ (ρ z)) := fun z => by
    have h01 := smoothStep_mem_Icc (by norm_num : (1 / 2 : ℝ) < 1) (ρ z)
    by_cases h : ρ z ≤ 1 / 2
    · dsimp only [χ]; rw [smoothStep_of_le h]; norm_num
    · have : 1 / 2 ≤ ρ z := le_of_not_ge h; nlinarith [h01.1, h01.2]
  have hden_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) den := by
    rw [contDiff_iff_contDiffAt]; intro z
    have hχ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) χ := smoothStep_contDiff (by norm_num : (1 / 2 : ℝ) < 1)
    have hinner : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun w : ℂ => χ (ρ w) * ρ w + (1 - χ (ρ w))) :=
      ((hχ_cd.comp hρ_cd).mul hρ_cd).add (contDiff_const.sub (hχ_cd.comp hρ_cd))
    exact ((Real.contDiffAt_sqrt (by linarith [hden_ge z])).of_le le_top).comp z hinner.contDiffAt
  let ψ : ℂ → ℂ := fun z => (η (ρ z) : ℂ) * z / (den z : ℂ)
  have hψ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) ψ := by
    have heq : ψ = fun z => (η (ρ z) * (den z)⁻¹) • z := by
      funext z; dsimp [ψ]; simp only [div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_mul]; ring
    rw [heq]
    exact (((smoothStep_contDiff (by norm_num : (0 : ℝ) < 1)).comp hρ_cd).mul
      (hden_cd.inv fun z => (Real.sqrt_pos.mpr (by linarith [hden_ge z])).ne')).smul contDiff_id
  let a : ℝ → ℝ := fun t => if t ≤ 1 / 4 then 0 else χ t / t
  have ha_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a := by
    rw [contDiff_iff_contDiffAt]; intro t
    by_cases ht : t < 1 / 2
    · have hev : a =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds ht] with u hu
        dsimp only [a]; split_ifs with h
        · rfl
        · change u < 1 / 2 at hu
          dsimp only [χ]; rw [smoothStep_of_le hu.le, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hpos : 0 < t := by linarith
      have hev : a =ᶠ[nhds t] fun u => χ u / u := by
        have hopen : IsOpen {u : ℝ | (1 / 4 : ℝ) < u} := isOpen_lt continuous_const continuous_id
        filter_upwards [hopen.mem_nhds (by linarith : (1 / 4 : ℝ) < t)] with u hu
        dsimp only [a]; exact ite_eq_right (not_le_of_gt hu)
      exact ((smoothStep_contDiff (by norm_num : (1 / 2 : ℝ) < 1)).contDiffAt.div contDiffAt_id hpos.ne').congr_of_eventuallyEq hev
  let Ax : ℂ → ℝ := fun z => -a (ρ z) * z.im
  let Ay : ℂ → ℝ := fun z => a (ρ z) * z.re
  let U : Field := (ψ, Ax, Ay)
  have hAx_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) Ax :=
    (ha_cd.comp hρ_cd).neg.mul (Complex.imCLM.contDiff.of_le le_top)
  have hAy_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) Ay :=
    (ha_cd.comp hρ_cd).mul (Complex.reCLM.contDiff.of_le le_top)
  have hok : okS U := ⟨hψ_cd, hAx_cd, hAy_cd⟩
  have hcore_fn : ∀ z : ℂ, 2 ≤ ‖z‖ → ‖U.1 z‖ = 1 ∧ covX U z = 0 ∧ covY U z = 0 ∧ magB U z = 0 := by
    intro z hz
    have hopen : ∀ w : ℂ, 1 < ‖w‖ → U.1 w = w / (‖w‖ : ℂ) ∧ Ax w = -w.im / (w.re ^ 2 + w.im ^ 2) ∧
        Ay w = w.re / (w.re ^ 2 + w.im ^ 2) := fun w hw => by
      have hρ1 : 1 ≤ ρ w := by rw [hρ_eq]; nlinarith
      have hη1 : η (ρ w) = 1 := smoothStep_of_ge zero_lt_one hρ1
      have hχ1 : χ (ρ w) = 1 := smoothStep_of_ge (by norm_num : (1 / 2 : ℝ) < 1) hρ1
      have hden1 : den w = ‖w‖ := by
        dsimp only [den]; rw [hχ1, one_mul, sub_self, add_zero, hρ_eq, Real.sqrt_sq (norm_nonneg _)]
      have ha1 : a (ρ w) = 1 / ρ w := by
        dsimp only [a]; rw [ite_eq_right (by linarith), hχ1]
      exact ⟨by dsimp [U, ψ]; rw [hη1, hden1, Complex.ofReal_one, one_mul],
             by dsimp [Ax]; rw [ha1]; ring,
             by dsimp [Ay]; rw [ha1]; ring⟩
    have hgt1 : 1 < ‖z‖ := by linarith
    obtain ⟨hψz, hAxz, hAyz⟩ := hopen z hgt1
    have hne : ‖z‖ ≠ 0 := by linarith
    have hρ_pos : 0 < z.re ^ 2 + z.im ^ 2 := by change 0 < ρ z; rw [hρ_eq]; positivity
    have hmem : ∀ᶠ w : ℂ in nhds z, 1 < ‖w‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hgt1
    refine ⟨by change ‖U.1 z‖ = 1; rw [hψz, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hne],
      ?_, ?_, ?_⟩
    · unfold covX; rw [hψz]; change deriv _ 0 - Complex.I * (Ax z : ℂ) * (z / (‖z‖ : ℂ)) = 0; rw [hAxz]
      have hc0 : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
      have hev : (fun t : ℝ => U.1 (z + (t : ℂ))) =ᶠ[nhds 0] fun t : ℝ => (z + (t : ℂ)) / (‖z + (t : ℂ)‖ : ℂ) :=
        (hc0.eventually (by simpa using hmem)).mono fun t ht => (hopen _ ht).1
      have hz_d : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
      have hn_d := (hasDerivAt_norm_of_pos hz_d (by simpa using (show 0 < ‖z‖ by linarith))).ofReal_comp
      rw [((hz_d.div hn_d (by simpa using Complex.ofReal_ne_zero.mpr hne)).congr_of_eventuallyEq hev).deriv]
      simp only [Complex.ofReal_zero, add_zero, mul_one]
      have hsq : (‖z‖ : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
        exact_mod_cast (by rw [← hρ_eq] : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2)
      have hns_c : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = (‖z‖ : ℂ) ^ 2 := by rw [hsq]; push_cast; rfl
      have hnc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have hre_eq : (starRingEnd ℂ z).re = z.re := by simp
      rw [hre_eq, show (-z.im / (z.re ^ 2 + z.im ^ 2) : ℝ) = -z.im / ‖z‖ ^ 2 by rw [← hρ_eq]]
      field_simp [hnc]; push_cast
      have hre_z : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
      have hre_e : (↑z.re + Complex.I * ↑z.im).re = z.re := by simp
      have him_e : (↑z.re + Complex.I * ↑z.im).im = z.im := by simp
      have hnm_e : ‖(↑z.re + Complex.I * ↑z.im : ℂ)‖ = ‖z‖ := by congr 1; apply Complex.ext <;> simp
      rw [show (‖z‖ : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 from hsq]
      conv_lhs => rw [hre_z]
      simp only [him_e, hnm_e, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      rw [show ‖(↑z.re + ↑z.im * Complex.I : ℂ)‖ = ‖z‖ by congr 1; exact hre_z.symm]
      have hns_c_ne : (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hnc
      field_simp [hnc, hns_c_ne]; rw [hsq]; ring_nf; rw [Complex.I_sq]; ring
    · unfold covY; rw [hψz]; change deriv _ 0 - Complex.I * (Ay z : ℂ) * (z / (‖z‖ : ℂ)) = 0; rw [hAyz]
      have hc0 : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
      have hev : (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0]
          fun t : ℝ => (z + Complex.I * (t : ℂ)) / (‖z + Complex.I * (t : ℂ)‖ : ℂ) :=
        (hc0.eventually (by simpa using hmem)).mono fun t ht => (hopen _ ht).1
      have hz_d : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
      have hn_d := (hasDerivAt_norm_of_pos hz_d (by simpa using (show 0 < ‖z‖ by linarith))).ofReal_comp
      rw [((hz_d.div hn_d (by simpa using Complex.ofReal_ne_zero.mpr hne)).congr_of_eventuallyEq hev).deriv]
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      have hsq : (‖z‖ : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
        exact_mod_cast (by rw [← hρ_eq] : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2)
      have hns_c : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = (‖z‖ : ℂ) ^ 2 := by rw [hsq]; push_cast; rfl
      have hnc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have him_eq : (starRingEnd ℂ z * Complex.I).re = z.im := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [him_eq, show (z.re / (z.re ^ 2 + z.im ^ 2) : ℝ) = z.re / ‖z‖ ^ 2 by rw [← hρ_eq]]
      field_simp [hnc]; push_cast
      have hre_z : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
      have hre_e : (↑z.re + Complex.I * ↑z.im).re = z.re := by simp
      have him_e : (↑z.re + Complex.I * ↑z.im).im = z.im := by simp
      have hnm_e : ‖(↑z.re + Complex.I * ↑z.im : ℂ)‖ = ‖z‖ := by congr 1; apply Complex.ext <;> simp
      rw [show (‖z‖ : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 from hsq]
      conv_lhs => rw [hre_z]
      simp only [him_e, hnm_e, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      rw [show ‖(↑z.re + ↑z.im * Complex.I : ℂ)‖ = ‖z‖ by congr 1; exact hre_z.symm]
      have hns_c_ne : (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hnc
      field_simp [hnc, hns_c_ne]; rw [hsq]; ring_nf; rw [Complex.I_sq]; ring
    · unfold magB; change dx Ay z - dy Ax z = 0
      have hc1 : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
      have hdx : dx Ay z = ((z.re ^ 2 + z.im ^ 2) - 2 * z.re ^ 2) / (z.re ^ 2 + z.im ^ 2) ^ 2 := by
        unfold dx
        have hev : (fun t : ℝ => Ay (z + (t : ℂ))) =ᶠ[nhds 0]
            fun t : ℝ => (z.re + t) / ((z.re + t) ^ 2 + z.im ^ 2) :=
          (hc1.eventually (by simpa using hmem)).mono fun t ht => by
            simpa [Complex.add_re, Complex.add_im] using (hopen _ ht).2.2
        have hn : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id 0).const_add z.re
        have hd : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 := by
          simpa using (hn.pow 2).add_const (z.im ^ 2)
        rw [((hn.div hd (by simpa using hρ_pos.ne')).congr_of_eventuallyEq hev).deriv]
        simp; ring
      have hdy : dy Ax z = -((z.re ^ 2 + z.im ^ 2) - 2 * z.im ^ 2) / (z.re ^ 2 + z.im ^ 2) ^ 2 := by
        unfold dy
        have hev : (fun t : ℝ => Ax (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0]
            fun t : ℝ => -(z.im + t) / (z.re ^ 2 + (z.im + t) ^ 2) :=
          (hc2.eventually (by simpa using hmem)).mono fun t ht => by
            simpa [Complex.add_re, Complex.add_im] using (hopen _ ht).2.1
        have hn : HasDerivAt (fun t : ℝ => -(z.im + t)) (-1) 0 := ((hasDerivAt_id 0).const_add z.im).neg
        have hd : HasDerivAt (fun t : ℝ => z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) 0 := by
          simpa using (hn.neg.pow 2).const_add (z.re ^ 2)
        rw [((hn.div hd (by simpa using hρ_pos.ne')).congr_of_eventuallyEq hev).deriv]
        simp; ring
      rw [hdx, hdy]; field_simp [hρ_pos.ne']; ring
  refine ⟨U, hok, ⟨2, two_pos, hcore_fn⟩, ?_⟩
  rw [core_deg_eq_flux hok two_pos hcore_fn, show (2 : ℝ) + 1 = 3 by norm_num]
  change (∫ z in Metric.ball (0 : ℂ) 3, (dx Ay z - dy Ax z)) / (2 * Real.pi) = 1
  rw [green_disc_center (hAx_cd.of_le two_le_smTop) (hAy_cd.of_le two_le_smTop) 0 (by norm_num)]
  have hint_eq : ∀ θ : ℝ,
      (3 : ℝ) * (-Ax ((0 : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.sin θ +
        Ay ((0 : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.cos θ) = 1 := fun θ => by
    let z := (0 : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hzr : z.re = 3 * Real.cos θ := by
      simp [z, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hzi : z.im = 3 * Real.sin θ := by
      simp [z, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    have hρ9 : ρ z = 9 := by
      dsimp only [ρ]; rw [hzr, hzi]; linear_combination 9 * Real.cos_sq_add_sin_sq θ
    have ha9 : a (ρ z) = 1 / 9 := by
      rw [hρ9]; dsimp only [a, χ]; rw [ite_eq_right (by norm_num), smoothStep_of_ge (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num)]
    dsimp only [Ax, Ay]; rw [ha9, hzr, hzi]; linear_combination Real.sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_congr (fun θ _ => hint_eq θ)]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  field_simp [Real.pi_pos.ne']

lemma beta_ge_half {s : ℝ} (hs : 1 ≤ s) : (1 / 2 : ℝ) ≤ beta s := by
  unfold beta
  let S : Set ℝ := {q : ℝ | ∃ m : ℤ, 0 < m ∧ ∃ U : Field, okS U ∧ core U ∧ deg U = (m : ℝ) ∧
    q = en s U / (2 * Real.pi * (m : ℝ))}
  have hne : S.Nonempty := by
    obtain ⟨U, hok, hc, hdeg⟩ := core_witness_one
    exact ⟨en s U / (2 * Real.pi * ((1 : ℤ) : ℝ)), 1, one_pos, U, hok, hc, by simp [hdeg], rfl⟩
  refine le_csInf hne fun q ⟨m, hm, U, hok, hc, hdeg, hq⟩ => ?_
  rw [hq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm
  have hge := core_en_ge_pi_deg hs hok hc
  rw [hdeg] at hge
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi * (m : ℝ))]
  linarith

lemma beta_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ beta s :=
  le_trans (by norm_num) (beta_ge_half hs)

end GeoSlowDecay
