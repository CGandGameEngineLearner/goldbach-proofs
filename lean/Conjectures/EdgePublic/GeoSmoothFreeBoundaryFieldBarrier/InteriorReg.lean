import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusFourier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusElliptic
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntReg

open TorusH

lemma memLp_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} {c : ℝ} (hg : MemLp g 2 μ) (hf : AEStronglyMeasurable f μ)
    (hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ c) : MemLp (fun x => f x * g x) 2 μ := by
  have hc : MemLp f ⊤ μ := memLp_top_of_bound hf c hfb
  exact (hc.smul hg).ae_eq (Filter.Eventually.of_forall fun x => smul_eq_mul (f x) (g x))

lemma dx_zero_of_ev_zero {f : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[nhds z] 0) : dx f z = 0 := by
  have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
  have h0 : ∀ᶠ y : ℂ in nhds (z + (0 : ℝ)), f y = 0 := by
    rw [Complex.ofReal_zero, add_zero]; exact h
  have hev : (fun t : ℝ => f (z + (t : ℂ))) =ᶠ[nhds 0] fun _ => 0 := hc.tendsto.eventually h0
  change deriv (fun t : ℝ => f (z + (t : ℂ))) 0 = 0
  rw [hev.deriv_eq, deriv_const]

lemma dy_zero_of_ev_zero {f : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[nhds z] 0) : dy f z = 0 := by
  have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
  have h0 : ∀ᶠ y : ℂ in nhds (z + Complex.I * (0 : ℝ)), f y = 0 := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact h
  have hev : (fun t : ℝ => f (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0] fun _ => 0 := hc.tendsto.eventually h0
  change deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 = 0
  rw [hev.deriv_eq, deriv_const]

lemma tsupport_mul_sub_left (f g : ℂ → ℝ) : tsupport (fun z => f z * g z) ⊆ tsupport f :=
  closure_minimal (fun z hz => subset_tsupport f fun hf => hz (by simp [hf])) (isClosed_tsupport f)

lemma tsupport_dx_subset (f : ℂ → ℝ) : tsupport (dx f) ⊆ tsupport f :=
  closure_minimal (fun z hz => by
    by_contra hnc
    apply hz
    exact dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnc)
      fun w hw => image_eq_zero_of_notMem_tsupport hw)) (isClosed_tsupport f)

lemma tsupport_dy_subset (f : ℂ → ℝ) : tsupport (dy f) ⊆ tsupport f :=
  closure_minimal (fun z hz => by
    by_contra hnc
    apply hz
    exact dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnc)
      fun w hw => image_eq_zero_of_notMem_tsupport hw)) (isClosed_tsupport f)

lemma hasCompactSupport_dx {f : ℂ → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (dx f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact (fun z hz => by
    by_contra hnc
    exact hz (dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnc)
      fun w hw => image_eq_zero_of_notMem_tsupport hw)))

lemma hasCompactSupport_dy {f : ℂ → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (dy f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact (fun z hz => by
    by_contra hnc
    exact hz (dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnc)
      fun w hw => image_eq_zero_of_notMem_tsupport hw)))

lemma integrableOn_mul_ofReal_cont {z₀ : ℂ} {r₀ : ℝ} {v : ℂ → ℂ} {c : ℂ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Metric.ball z₀ r₀))) (hc : Continuous c) :
    IntegrableOn (fun z => v z * (c z : ℂ)) (Metric.ball z₀ r₀) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r₀)) :=
    ⟨by simpa using measure_ball_lt_top (μ := volume) (x := z₀) (r := r₀)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₀).exists_bound_of_continuousOn hc.continuousOn
  exact (hv.integrable one_le_two).bdd_mul (c := max M 0)
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
        dsimp only [Function.comp_apply]; rw [Complex.norm_real]
        exact (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)) |>.congr
    (Filter.Eventually.of_forall fun _ => by dsimp only [Function.comp_apply]; ring)

lemma integrableOn_mul_cont_c {z₀ : ℂ} {r₀ : ℝ} {v : ℂ → ℂ} {c : ℂ → ℂ}
    (hv : MemLp v 2 (volume.restrict (Metric.ball z₀ r₀))) (hc : Continuous c) :
    IntegrableOn (fun z => v z * c z) (Metric.ball z₀ r₀) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r₀)) :=
    ⟨by simpa using measure_ball_lt_top (μ := volume) (x := z₀) (r := r₀)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₀).exists_bound_of_continuousOn hc.continuousOn
  exact (hv.integrable one_le_two).bdd_mul (c := max M 0) hc.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
        exact (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)) |>.congr
    (Filter.Eventually.of_forall fun _ => by ring)

lemma dx_mul_real {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := by
  change dx (f * g) z = _
  rw [dx_eq_fderiv (hf.mul hg z), dx_eq_fderiv (hf z), dx_eq_fderiv (hg z),
    ((hf z).hasFDerivAt.mul (hg z).hasFDerivAt).fderiv]
  simp [smul_eq_mul]; ring

lemma dy_mul_real {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := by
  change dy (f * g) z = _
  rw [dy_eq_fderiv (hf.mul hg z), dy_eq_fderiv (hf z), dy_eq_fderiv (hg z),
    ((hf z).hasFDerivAt.mul (hg z).hasFDerivAt).fderiv]
  simp [smul_eq_mul]; ring

lemma hasDerivAt_x_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (fderiv ℝ f z 1) 0 :=
  ((by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ))).comp_hasDerivAt 0
    (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z).congr_deriv (by simp [Complex.ofRealCLM_apply])))

lemma hasDerivAt_y_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (fderiv ℝ f z Complex.I) 0 :=
  ((by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f z) (z + Complex.I * (0 : ℝ))).comp_hasDerivAt 0
    ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z).congr_deriv
      (by simp [Complex.ofRealCLM_apply])))

lemma setIntegral_subset_of_zero {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hts : t ⊆ s) {f : α → E} (h0 : ∀ x ∈ s, x ∉ t → f x = 0) :
    ∫ x in s, f x ∂μ = ∫ x in t, f x ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  congr 1; ext x
  by_cases hxt : x ∈ t
  · rw [Set.indicator_of_mem (hts hxt), Set.indicator_of_mem hxt]
  · rw [Set.indicator_of_notMem hxt]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, h0 x hxs hxt]
    · rw [Set.indicator_of_notMem hxs]

lemma contDiff_ofC_sq (z₀ : ℂ) (r₀ : ℝ) : ContDiff ℝ smTop (ofC_sq z₀ r₀) := by
  unfold ofC_sq
  exact (contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)))).prodMk
    (contDiff_const.add (contDiff_const.mul (Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const))))

/-! ### Weak derivatives on an open set `U ⊆ ℂ` -/

/-- `ux, uy` are weak first derivatives of `u` on `U` (complex-valued). -/
def HasWeakGrad (U : Set ℂ) (u ux uy : ℂ → ℂ) : Prop :=
  (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ z in U, u z * (dx φ z : ℂ) = -∫ z in U, ux z * (φ z : ℂ)) ∧
  (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ z in U, u z * (dy φ z : ℂ) = -∫ z in U, uy z * (φ z : ℂ))

/-- `f` admits a local `H^m(𝕋²)` representative on `ball z₀ r` (scaled via `toC_sq z₀ r₀`). -/
def LocalHs (z₀ : ℂ) (r₀ : ℝ) (m : ℕ) (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ g : ℝ × ℝ → ℂ, MemLp g 2 μT2 ∧ InHs m (fcoeff2 g) ∧
    (∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → g p = f (toC_sq z₀ r₀ p))

/-- Smooth cutoff `ζ` equal to `1` on `closedBall z₀ r₁` and `0` outside `ball z₀ r₂`. -/
lemma exists_radial_cutoff (z₀ : ℂ) {r₁ r₂ : ℝ} (_h1 : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ ∧ HasCompactSupport ζ ∧
      (∀ z, ‖z - z₀‖ ≤ r₁ → ζ z = 1) ∧
      (∀ z, r₂ ≤ ‖z - z₀‖ → ζ z = 0) ∧
      (tsupport ζ ⊆ Metric.ball z₀ r₂) := by
  let r_mid := (r₁ + r₂) / 2
  have hrm : r₁ < r_mid := by dsimp [r_mid]; linarith
  have hrm2 : r_mid < r₂ := by dsimp [r_mid]; linarith
  obtain ⟨ζ, hcd, _, hone, hsupp, hout⟩ :=
    Mollify.exists_smooth_cutoff (K := Metric.closedBall z₀ r₁) (U := Metric.ball z₀ r_mid)
      (isCompact_closedBall z₀ r₁) Metric.isOpen_ball
      (fun z hz => by rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp hz).trans_lt hrm)
  refine ⟨ζ, hcd, hsupp, fun z hz => hone z (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])),
    fun z hz => hout z (by rw [Metric.mem_ball, dist_eq_norm]; linarith), ?_⟩
  exact closure_minimal (fun z hz => by
    have : z ∈ Metric.ball z₀ r_mid := by by_contra h; exact hz (hout z h)
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp this).le) Metric.isClosed_closedBall |>.trans
    (Metric.closedBall_subset_ball hrm2)

lemma localHs_mono {z₀ : ℂ} {r₀ : ℝ} {m₁ m₂ : ℕ} {r₁ r₂ : ℝ} {f : ℂ → ℂ}
    (hm : m₁ ≤ m₂) (hr : r₁ ≤ r₂) (hf : LocalHs z₀ r₀ m₂ f r₂) :
    LocalHs z₀ r₀ m₁ f r₁ := by
  obtain ⟨g, hlp, hs, hae⟩ := hf
  exact ⟨g, hlp, inHs_mono hm hs, hae.mono fun p hp hlt => hp (lt_of_lt_of_le hlt hr)⟩

lemma localHs_add {z₀ : ℂ} {r₀ : ℝ} {m : ℕ} {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h1 : LocalHs z₀ r₀ m f₁ r) (h2 : LocalHs z₀ r₀ m f₂ r) :
    LocalHs z₀ r₀ m (fun z => f₁ z + f₂ z) r := by
  obtain ⟨g1, hl1, hs1, ha1⟩ := h1
  obtain ⟨g2, hl2, hs2, ha2⟩ := h2
  refine ⟨fun p => g1 p + g2 p, hl1.add hl2, ?_, ?_⟩
  · have : fcoeff2 (fun p => g1 p + g2 p) = fun k => fcoeff2 g1 k + fcoeff2 g2 k :=
      funext fun k => fcoeff2_add (hl1.integrable one_le_two) (hl2.integrable one_le_two) k
    rw [this]; exact inHs_add hs1 hs2
  · filter_upwards [ha1, ha2] with p hp1 hp2 hlt; rw [hp1 hlt, hp2 hlt]

lemma localHs_sub {z₀ : ℂ} {r₀ : ℝ} {m : ℕ} {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h1 : LocalHs z₀ r₀ m f₁ r) (h2 : LocalHs z₀ r₀ m f₂ r) :
    LocalHs z₀ r₀ m (fun z => f₁ z - f₂ z) r := by
  obtain ⟨g1, hl1, hs1, ha1⟩ := h1
  obtain ⟨g2, hl2, hs2, ha2⟩ := h2
  refine ⟨fun p => g1 p - g2 p, hl1.sub hl2, ?_, ?_⟩
  · have : fcoeff2 (fun p => g1 p - g2 p) = fun k => fcoeff2 g1 k - fcoeff2 g2 k :=
      funext fun k => fcoeff2_sub (hl1.integrable one_le_two) (hl2.integrable one_le_two) k
    rw [this]; exact inHs_sub hs1 hs2
  · filter_upwards [ha1, ha2] with p hp1 hp2 hlt; rw [hp1 hlt, hp2 hlt]

lemma localHs_smul {z₀ : ℂ} {r₀ : ℝ} {m : ℕ} {r : ℝ} (c : ℂ) {f : ℂ → ℂ}
    (h : LocalHs z₀ r₀ m f r) : LocalHs z₀ r₀ m (fun z => c * f z) r := by
  obtain ⟨g, hl, hs, ha⟩ := h
  refine ⟨fun p => c * g p, hl.const_mul c, ?_, ha.mono fun p hp hlt => by dsimp only; rw [hp hlt]⟩
  have : fcoeff2 (fun p => c * g p) = fun k => c * fcoeff2 g k := funext fun k => fcoeff2_smul c g k
  rw [this]; exact inHs_smul c hs

private lemma fcoeff2_conj (g : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fcoeff2 (fun p => starRingEnd ℂ (g p)) k = starRingEnd ℂ (fcoeff2 g (-k)) := by
  have hce1 : ∀ (n : ℤ) (t : ℝ), starRingEnd ℂ (e1 n t) = e1 (-n) t := fun n t => by
    unfold e1; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]; push_cast; ring
  have hconj : ∀ p, e2 (-k) p * starRingEnd ℂ (g p) = starRingEnd ℂ (e2 k p * g p) := fun p => by
    have he : e2 (-k) p = starRingEnd ℂ (e2 k p) := by
      unfold e2; rw [map_mul, hce1, hce1]; simp only [Prod.fst_neg, Prod.snd_neg]
    rw [map_mul, he]
  unfold fcoeff2
  simp only [neg_neg]
  rw [integral_congr_ae (Filter.Eventually.of_forall hconj), integral_conj,
    map_mul, map_inv₀, Complex.conj_ofReal]

lemma localHs_conj {z₀ : ℂ} {r₀ : ℝ} {m : ℕ} {r : ℝ} {f : ℂ → ℂ}
    (h : LocalHs z₀ r₀ m f r) : LocalHs z₀ r₀ m (fun z => starRingEnd ℂ (f z)) r := by
  obtain ⟨g, hl, hs, ha⟩ := h
  refine ⟨fun p => starRingEnd ℂ (g p),
    hl.norm.mono' (Complex.conjCLE.continuous.comp_aestronglyMeasurable hl.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by simp), ?_,
    ha.mono fun p hp hlt => by dsimp only; rw [hp hlt]⟩
  rw [show fcoeff2 (fun p => starRingEnd ℂ (g p)) = fun k => starRingEnd ℂ (fcoeff2 g (-k)) from
    funext (fcoeff2_conj g)]
  exact inHs_conj hs

lemma localHs_of_contDiff {z₀ : ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r < r₀) (hr_pos : 0 < r)
    (m : ℕ) {a : ℂ → ℂ} (ha : ContDiffOn ℝ smTop a (Metric.ball z₀ r₀)) :
    LocalHs z₀ r₀ m a r := by
  let r_mid := (r + r₀) / 2
  obtain ⟨ζ, hζ_cd, _, hζ_one, hζ_out, _⟩ := exists_radial_cutoff z₀ hr_pos (show r < r_mid by dsimp [r_mid]; linarith)
  let b : ℂ → ℂ := fun z => (ζ z : ℂ) * a z
  have hb_cd : ContDiff ℝ smTop b := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖z - z₀‖ < r₀
    · exact (Complex.ofRealCLM.contDiff.comp hζ_cd).contDiffAt.mul
        (ha.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm])))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm |>.mem_nhds
          (show r_mid < ‖z - z₀‖ by dsimp [r_mid]; linarith [not_lt.mp hz]))
        fun w hw => by dsimp [b]; rw [hζ_out w (le_of_lt hw)]; simp)
  have hper_cd : ContDiff ℝ smTop (perWrap z₀ r₀ b) :=
    contDiff_perWrap hr₀ (show 0 < r₀ - r_mid by dsimp [r_mid]; linarith) hb_cd
      (fun z hz => by dsimp [b]; rw [hζ_out z (by linarith)]; simp)
  refine ⟨perWrap z₀ r₀ b, memLp_μT2_of_cont hper_cd.continuous,
    inHs_of_contDiff_per hper_cd (perWrap_isPer2 z₀ r₀ b) m, ?_⟩
  filter_upwards [ae_mem_μT2] with p hp hlt
  rw [perWrap_eq_on_Icc z₀ r₀ (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2)
    (fun z hz => by dsimp [b]; rw [hζ_out z (by dsimp [r_mid]; linarith)]; simp)]
  dsimp [b]; rw [hζ_one _ hlt.le]; simp

lemma localHs_mul_smooth {z₀ : ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r < r₀) (hr_pos : 0 < r)
    {m : ℕ} {a f : ℂ → ℂ} (ha : ContDiffOn ℝ smTop a (Metric.ball z₀ r₀))
    (hf : LocalHs z₀ r₀ m f r) :
    LocalHs z₀ r₀ m (fun z => a z * f z) r := by
  let r_mid := (r + r₀) / 2
  obtain ⟨ζ, hζ_cd, _, hζ_one, hζ_out, _⟩ := exists_radial_cutoff z₀ hr_pos (show r < r_mid by dsimp [r_mid]; linarith)
  let b : ℂ → ℂ := fun z => (ζ z : ℂ) * a z
  have hb_cd : ContDiff ℝ smTop b := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖z - z₀‖ < r₀
    · exact (Complex.ofRealCLM.contDiff.comp hζ_cd).contDiffAt.mul
        (ha.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm])))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm |>.mem_nhds
          (show r_mid < ‖z - z₀‖ by dsimp [r_mid]; linarith [not_lt.mp hz]))
        fun w hw => by dsimp [b]; rw [hζ_out w (le_of_lt hw)]; simp)
  have hper_cd : ContDiff ℝ smTop (perWrap z₀ r₀ b) :=
    contDiff_perWrap hr₀ (show 0 < r₀ - r_mid by dsimp [r_mid]; linarith) hb_cd
      (fun z hz => by dsimp [b]; rw [hζ_out z (by linarith)]; simp)
  obtain ⟨g, hglp, hgs, hgae⟩ := hf
  have hbd : ∃ M : ℝ, ∀ p, ‖perWrap z₀ r₀ b p‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hper_cd.continuous.continuousOn
    refine ⟨max M 0, fun p => ?_⟩
    have hm1 := mod2Pi_mem p.1; have hm2 := mod2Pi_mem p.2
    have hEq : perWrap z₀ r₀ b p = perWrap z₀ r₀ b (mod2Pi p.1, mod2Pi p.2) := by
      unfold perWrap; rw [mod2Pi_eq_self hm1.1 hm1.2, mod2Pi_eq_self hm2.1 hm2.2]
    rw [hEq]; exact (hM _ ⟨⟨hm1.1, hm1.2.le⟩, ⟨hm2.1, hm2.2.le⟩⟩).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbd
  refine ⟨fun p => perWrap z₀ r₀ b p * g p,
    memLp_bdd_mul hglp hper_cd.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hM),
    inHs_smooth_mul hper_cd (perWrap_isPer2 z₀ r₀ b) (hglp.integrable one_le_two) hgs, ?_⟩
  filter_upwards [ae_mem_μT2, hgae] with p hp hgp hlt
  rw [perWrap_eq_on_Icc z₀ r₀ (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2)
    (fun z hz => by dsimp [b]; rw [hζ_out z (by dsimp [r_mid]; linarith)]; simp), hgp hlt]
  dsimp [b]; rw [hζ_one _ hlt.le]; simp

lemma localHs_mul {z₀ : ℂ} {r₀ r : ℝ} {m : ℕ} (hm : 2 ≤ m) {f₁ f₂ : ℂ → ℂ}
    (h1 : LocalHs z₀ r₀ m f₁ r) (h2 : LocalHs z₀ r₀ m f₂ r) :
    LocalHs z₀ r₀ m (fun z => f₁ z * f₂ z) r := by
  obtain ⟨g1, hl1, hs1, ha1⟩ := h1
  obtain ⟨g2, hl2, hs2, ha2⟩ := h2
  have h1_l1 : Summable (fun k => ‖fcoeff2 g1 k‖) := summable_norm_of_inHs hm hs1
  let g1' : ℝ × ℝ → ℂ := torusEval (fcoeff2 g1)
  have hg1'_c : Continuous g1' := continuous_torusEval h1_l1
  have hg1'_per : IsPer2 g1' := fun x y => by
    unfold g1' torusEval
    exact ⟨tsum_congr fun k => by rw [(e2_per k x y).1],
           tsum_congr fun k => by rw [(e2_per k x y).2]⟩
  have hg1'_fc : fcoeff2 g1' = fcoeff2 g1 := funext fun k => fcoeff2_torusEval h1_l1 k
  have hg1'_ae : g1' =ᵐ[μT2] g1 := by
    have h0 := fcoeff2_eq_zero_imp_integral_sq_zero ((memLp_μT2_of_cont hg1'_c).sub hl1) fun k => by
      change fcoeff2 (fun p => g1' p - g1 p) k = 0
      rw [fcoeff2_sub (integrable_μT2_of_cont hg1'_c) (hl1.integrable one_le_two) k, hg1'_fc, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _)
      ((memLp_two_iff_integrable_sq ((memLp_μT2_of_cont hg1'_c).sub hl1).aestronglyMeasurable.norm).mp
        ((memLp_μT2_of_cont hg1'_c).sub hl1).norm)).mp h0
    filter_upwards [hae0] with p hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg1'_c.continuousOn
  have hbdd : ∀ᵐ p ∂μT2, ‖g1' p‖ ≤ M := by
    filter_upwards [ae_mem_μT2] with p hp
    exact hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
  refine ⟨fun p => g1' p * g2 p,
    memLp_bdd_mul hl2 hg1'_c.aestronglyMeasurable hbdd,
    inHs_mul_of_inHs_ge_two hm hg1'_c hg1'_per (hg1'_fc.symm ▸ hs1) (hl2.integrable one_le_two) hs2, ?_⟩
  filter_upwards [hg1'_ae, ha1, ha2] with p hp1 hq1 hq2 hlt
  rw [hp1, hq1 hlt, hq2 hlt]

lemma localHs_mul_two_one {z₀ : ℂ} {r₀ r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (h1 : LocalHs z₀ r₀ 2 f₁ r) (h2 : LocalHs z₀ r₀ 1 f₂ r) :
    LocalHs z₀ r₀ 1 (fun z => f₁ z * f₂ z) r := by
  obtain ⟨g1, hl1, hs1, ha1⟩ := h1
  obtain ⟨g2, hl2, hs2, ha2⟩ := h2
  have h1_l1 : Summable (fun k => ‖fcoeff2 g1 k‖) := summable_norm_of_inHs le_rfl hs1
  let g1' : ℝ × ℝ → ℂ := torusEval (fcoeff2 g1)
  have hg1'_c : Continuous g1' := continuous_torusEval h1_l1
  have hg1'_per : IsPer2 g1' := fun x y => by
    unfold g1' torusEval
    exact ⟨tsum_congr fun k => by rw [(e2_per k x y).1],
           tsum_congr fun k => by rw [(e2_per k x y).2]⟩
  have hg1'_fc : fcoeff2 g1' = fcoeff2 g1 := funext fun k => fcoeff2_torusEval h1_l1 k
  have hg1'_ae : g1' =ᵐ[μT2] g1 := by
    have h0 := fcoeff2_eq_zero_imp_integral_sq_zero ((memLp_μT2_of_cont hg1'_c).sub hl1) fun k => by
      change fcoeff2 (fun p => g1' p - g1 p) k = 0
      rw [fcoeff2_sub (integrable_μT2_of_cont hg1'_c) (hl1.integrable one_le_two) k, hg1'_fc, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _)
      ((memLp_two_iff_integrable_sq ((memLp_μT2_of_cont hg1'_c).sub hl1).aestronglyMeasurable.norm).mp
        ((memLp_μT2_of_cont hg1'_c).sub hl1).norm)).mp h0
    filter_upwards [hae0] with p hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg1'_c.continuousOn
  have hbdd : ∀ᵐ p ∂μT2, ‖g1' p‖ ≤ M := by
    filter_upwards [ae_mem_μT2] with p hp
    exact hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
  refine ⟨fun p => g1' p * g2 p,
    memLp_bdd_mul hl2 hg1'_c.aestronglyMeasurable hbdd,
    inHs_one_mul_of_inHs_two_one hg1'_c hg1'_per (hg1'_fc.symm ▸ hs1) (hl2.integrable one_le_two) hs2, ?_⟩
  filter_upwards [hg1'_ae, ha1, ha2] with p hp1 hq1 hq2 hlt
  rw [hp1, hq1 hlt, hq2 hlt]

lemma localHs_re {z₀ : ℂ} {r₀ r : ℝ} {m : ℕ} {f : ℂ → ℂ} (h : LocalHs z₀ r₀ m f r) :
    LocalHs z₀ r₀ m (fun z => ((f z).re : ℂ)) r := by
  obtain ⟨g, hl, hs, ha⟩ := h
  refine ⟨fun p => ((g p).re : ℂ),
    hl.norm.mono' ((Complex.continuous_ofReal.comp Complex.continuous_re).comp_aestronglyMeasurable hl.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by simpa [Complex.norm_real] using Complex.abs_re_le_norm (g p)),
    inHs_re (hl.integrable one_le_two) hs, ha.mono fun p hp hlt => by dsimp only; rw [hp hlt]⟩

lemma localHs_im {z₀ : ℂ} {r₀ r : ℝ} {m : ℕ} {f : ℂ → ℂ} (h : LocalHs z₀ r₀ m f r) :
    LocalHs z₀ r₀ m (fun z => ((f z).im : ℂ)) r := by
  obtain ⟨g, hl, hs, ha⟩ := h
  refine ⟨fun p => ((g p).im : ℂ),
    hl.norm.mono' ((Complex.continuous_ofReal.comp Complex.continuous_im).comp_aestronglyMeasurable hl.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by simpa [Complex.norm_real] using Complex.abs_im_le_norm (g p)),
    inHs_im (hl.integrable one_le_two) hs, ha.mono fun p hp hlt => by dsimp only; rw [hp hlt]⟩

/-- Weak derivative Fourier identity on `𝕋²` for a compactly supported cutoff `ζ * u` inside `ball z₀ r₀`. -/
private lemma weak_deriv_x_mul_c {z₀ : ℂ} {r₀ : ℝ} {u ux uy : ℂ → ℂ}
    (hwg : HasWeakGrad (Metric.ball z₀ r₀) u ux uy)
    (hu_l2 : MemLp u 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hux_l2 : MemLp ux 2 (volume.restrict (Metric.ball z₀ r₀)))
    {ζ : ℂ → ℝ} (hζ_cd : ContDiff ℝ smTop ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r₀) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ smTop ψ) :
    ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * ψ z =
      -∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * deriv (fun t : ℝ => ψ (z + (t : ℂ))) 0 := by
  have hreal : ∀ (ψr : ℂ → ℝ), ContDiff ℝ smTop ψr →
      ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (ψr z : ℂ) =
      -∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dx ψr z : ℂ) := fun ψr hψr => by
    have h1 := hwg.1 (fun z => ζ z * ψr z) (hζ_cd.mul hψr) hζ_supp.mul_right
      ((tsupport_mul_sub_left ζ _).trans hζ_sub)
    have hi1 : IntegrableOn (fun z => ux z * ((ζ z * ψr z : ℝ) : ℂ)) (Metric.ball z₀ r₀) :=
      integrableOn_mul_ofReal_cont hux_l2 (hζ_cd.mul hψr).continuous
    have hi2 : IntegrableOn (fun z => u z * ((dx ζ z * ψr z : ℝ) : ℂ)) (Metric.ball z₀ r₀) :=
      integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dx hζ_cd).mul hψr).continuous
    have hi3 : IntegrableOn (fun z => u z * ((ζ z * dx ψr z : ℝ) : ℂ)) (Metric.ball z₀ r₀) :=
      integrableOn_mul_ofReal_cont hu_l2 (hζ_cd.mul (contDiff_dx hψr)).continuous
    have hl : ∫ z in Metric.ball z₀ r₀, u z * (dx (fun w => ζ w * ψr w) z : ℂ) =
        (∫ z in Metric.ball z₀ r₀, u z * ((dx ζ z * ψr z : ℝ) : ℂ)) +
        ∫ z in Metric.ball z₀ r₀, u z * ((ζ z * dx ψr z : ℝ) : ℂ) := by
      rw [← integral_add hi2 hi3]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
        rw [dx_mul_real (hζ_cd.differentiable smTop_ne_zero) (hψr.differentiable smTop_ne_zero) z]
        push_cast; ring
    have hL : ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (ψr z : ℂ) =
        (∫ z in Metric.ball z₀ r₀, ux z * ((ζ z * ψr z : ℝ) : ℂ)) +
        ∫ z in Metric.ball z₀ r₀, u z * ((dx ζ z * ψr z : ℝ) : ℂ) := by
      rw [← integral_add hi1 hi2]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by push_cast; ring
    have hR : ∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dx ψr z : ℂ) =
        ∫ z in Metric.ball z₀ r₀, u z * ((ζ z * dx ψr z : ℝ) : ℂ) :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by push_cast; ring
    rw [hl] at h1; rw [hL, hR]; linear_combination h1
  have hre := hreal (fun z => (ψ z).re) (Complex.reCLM.contDiff.comp hψ)
  have him := hreal (fun z => (ψ z).im) (Complex.imCLM.contDiff.comp hψ)
  have hdx_re : ∀ z, (dx (fun w => (ψ w).re) z : ℂ) + Complex.I * (dx (fun w => (ψ w).im) z : ℂ) =
      deriv (fun t : ℝ => ψ (z + (t : ℂ))) 0 := fun z => by
    have hd := hasDerivAt_x_comp (hψ.differentiable smTop_ne_zero z)
    have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
    have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
    unfold dx
    change deriv (fun t : ℝ => (ψ (z + (t : ℂ))).re) 0 = _ at hr
    change deriv (fun t : ℝ => (ψ (z + (t : ℂ))).im) 0 = _ at hi
    rw [hr, hi, hd.deriv]; apply Complex.ext <;> simp
  have hiL : ∀ ψr : ℂ → ℝ, Continuous ψr →
      IntegrableOn (fun z => ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (ψr z : ℂ)) (Metric.ball z₀ r₀) := fun ψr hψr =>
    ((integrableOn_mul_ofReal_cont hux_l2 (hζ_cd.continuous.mul hψr)).add
     (integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dx hζ_cd).continuous.mul hψr))).congr
      (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring)
  have hiR : ∀ ψr : ℂ → ℝ, ContDiff ℝ smTop ψr →
      IntegrableOn (fun z => (ζ z : ℂ) * u z * (dx ψr z : ℂ)) (Metric.ball z₀ r₀) := fun ψr hψr =>
    (integrableOn_mul_ofReal_cont hu_l2 (hζ_cd.continuous.mul (contDiff_dx hψr).continuous)).congr
      (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.mul_apply]; push_cast; ring)
  have hcomb := congrArg₂ (· + Complex.I * ·) hre him
  rw [← integral_const_mul,
    ← integral_add (hiL (fun z => (ψ z).re) (Complex.continuous_re.comp hψ.continuous))
      ((hiL (fun z => (ψ z).im) (Complex.continuous_im.comp hψ.continuous)).const_mul Complex.I),
    show -(∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dx (fun w => (ψ w).re) z : ℂ)) +
      Complex.I * -(∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dx (fun w => (ψ w).im) z : ℂ)) =
      -((∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dx (fun w => (ψ w).re) z : ℂ)) +
        ∫ z in Metric.ball z₀ r₀, Complex.I * ((ζ z : ℂ) * u z * (dx (fun w => (ψ w).im) z : ℂ))) by
        rw [integral_const_mul]; ring,
    ← integral_add (hiR (fun z => (ψ z).re) (Complex.reCLM.contDiff.comp hψ))
      ((hiR (fun z => (ψ z).im) (Complex.imCLM.contDiff.comp hψ)).const_mul Complex.I)] at hcomb
  refine (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_).trans
    (hcomb.trans (congrArg Neg.neg (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_)))
  · have hsplit : ψ z = ((ψ z).re : ℂ) + Complex.I * ((ψ z).im : ℂ) := by apply Complex.ext <;> simp
    change ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * ψ z =
      ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * ((ψ z).re : ℂ) +
      Complex.I * (((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * ((ψ z).im : ℂ))
    conv_lhs => rw [hsplit]
    ring
  · rw [← hdx_re z]; ring

private lemma weak_deriv_y_mul_c {z₀ : ℂ} {r₀ : ℝ} {u ux uy : ℂ → ℂ}
    (hwg : HasWeakGrad (Metric.ball z₀ r₀) u ux uy)
    (hu_l2 : MemLp u 2 (volume.restrict (Metric.ball z₀ r₀)))
    (huy_l2 : MemLp uy 2 (volume.restrict (Metric.ball z₀ r₀)))
    {ζ : ℂ → ℝ} (hζ_cd : ContDiff ℝ smTop ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r₀) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ smTop ψ) :
    ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * ψ z =
      -∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * deriv (fun t : ℝ => ψ (z + Complex.I * (t : ℂ))) 0 := by
  have hreal : ∀ (ψr : ℂ → ℝ), ContDiff ℝ smTop ψr →
      ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (ψr z : ℂ) =
      -∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dy ψr z : ℂ) := fun ψr hψr => by
    have h1 := hwg.2 (fun z => ζ z * ψr z) (hζ_cd.mul hψr) hζ_supp.mul_right
      ((tsupport_mul_sub_left ζ _).trans hζ_sub)
    have hi1 : IntegrableOn (fun z => uy z * ((ζ z * ψr z : ℝ) : ℂ)) (Metric.ball z₀ r₀) :=
      integrableOn_mul_ofReal_cont huy_l2 (hζ_cd.mul hψr).continuous
    have hi2 : IntegrableOn (fun z => u z * ((dy ζ z * ψr z : ℝ) : ℂ)) (Metric.ball z₀ r₀) :=
      integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dy hζ_cd).mul hψr).continuous
    have hi3 : IntegrableOn (fun z => u z * ((ζ z * dy ψr z : ℝ) : ℂ)) (Metric.ball z₀ r₀) :=
      integrableOn_mul_ofReal_cont hu_l2 (hζ_cd.mul (contDiff_dy hψr)).continuous
    have hl : ∫ z in Metric.ball z₀ r₀, u z * (dy (fun w => ζ w * ψr w) z : ℂ) =
        (∫ z in Metric.ball z₀ r₀, u z * ((dy ζ z * ψr z : ℝ) : ℂ)) +
        ∫ z in Metric.ball z₀ r₀, u z * ((ζ z * dy ψr z : ℝ) : ℂ) := by
      rw [← integral_add hi2 hi3]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
        rw [dy_mul_real (hζ_cd.differentiable smTop_ne_zero) (hψr.differentiable smTop_ne_zero) z]
        push_cast; ring
    have hL : ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (ψr z : ℂ) =
        (∫ z in Metric.ball z₀ r₀, uy z * ((ζ z * ψr z : ℝ) : ℂ)) +
        ∫ z in Metric.ball z₀ r₀, u z * ((dy ζ z * ψr z : ℝ) : ℂ) := by
      rw [← integral_add hi1 hi2]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by push_cast; ring
    have hR : ∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dy ψr z : ℂ) =
        ∫ z in Metric.ball z₀ r₀, u z * ((ζ z * dy ψr z : ℝ) : ℂ) :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by push_cast; ring
    rw [hl] at h1; rw [hL, hR]; linear_combination h1
  have hre := hreal (fun z => (ψ z).re) (Complex.reCLM.contDiff.comp hψ)
  have him := hreal (fun z => (ψ z).im) (Complex.imCLM.contDiff.comp hψ)
  have hdy_re : ∀ z, (dy (fun w => (ψ w).re) z : ℂ) + Complex.I * (dy (fun w => (ψ w).im) z : ℂ) =
      deriv (fun t : ℝ => ψ (z + Complex.I * (t : ℂ))) 0 := fun z => by
    have hd := hasDerivAt_y_comp (hψ.differentiable smTop_ne_zero z)
    have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
    have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
    unfold dy
    change deriv (fun t : ℝ => (ψ (z + Complex.I * (t : ℂ))).re) 0 = _ at hr
    change deriv (fun t : ℝ => (ψ (z + Complex.I * (t : ℂ))).im) 0 = _ at hi
    rw [hr, hi, hd.deriv]; apply Complex.ext <;> simp
  have hiL : ∀ ψr : ℂ → ℝ, Continuous ψr →
      IntegrableOn (fun z => ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (ψr z : ℂ)) (Metric.ball z₀ r₀) := fun ψr hψr =>
    ((integrableOn_mul_ofReal_cont huy_l2 (hζ_cd.continuous.mul hψr)).add
     (integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dy hζ_cd).continuous.mul hψr))).congr
      (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring)
  have hiR : ∀ ψr : ℂ → ℝ, ContDiff ℝ smTop ψr →
      IntegrableOn (fun z => (ζ z : ℂ) * u z * (dy ψr z : ℂ)) (Metric.ball z₀ r₀) := fun ψr hψr =>
    (integrableOn_mul_ofReal_cont hu_l2 (hζ_cd.continuous.mul (contDiff_dy hψr).continuous)).congr
      (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.mul_apply]; push_cast; ring)
  have hcomb := congrArg₂ (· + Complex.I * ·) hre him
  rw [← integral_const_mul,
    ← integral_add (hiL (fun z => (ψ z).re) (Complex.continuous_re.comp hψ.continuous))
      ((hiL (fun z => (ψ z).im) (Complex.continuous_im.comp hψ.continuous)).const_mul Complex.I),
    show -(∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dy (fun w => (ψ w).re) z : ℂ)) +
      Complex.I * -(∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dy (fun w => (ψ w).im) z : ℂ)) =
      -((∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (dy (fun w => (ψ w).re) z : ℂ)) +
        ∫ z in Metric.ball z₀ r₀, Complex.I * ((ζ z : ℂ) * u z * (dy (fun w => (ψ w).im) z : ℂ))) by
        rw [integral_const_mul]; ring,
    ← integral_add (hiR (fun z => (ψ z).re) (Complex.reCLM.contDiff.comp hψ))
      ((hiR (fun z => (ψ z).im) (Complex.imCLM.contDiff.comp hψ)).const_mul Complex.I)] at hcomb
  refine (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_).trans
    (hcomb.trans (congrArg Neg.neg (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_)))
  · have hsplit : ψ z = ((ψ z).re : ℂ) + Complex.I * ((ψ z).im : ℂ) := by apply Complex.ext <;> simp
    change ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * ψ z =
      ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * ((ψ z).re : ℂ) +
      Complex.I * (((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * ((ψ z).im : ℂ))
    conv_lhs => rw [hsplit]
    ring
  · rw [← hdy_re z]; ring

private lemma hasDerivAt_e1_lin (n : ℤ) (a c : ℝ) :
    HasDerivAt (fun t : ℝ => e1 n (a + c * t)) (Complex.I * (n : ℂ) * (c : ℂ) * e1 n a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (a : ℂ) + (c : ℂ) * (t : ℂ)) (c : ℂ) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using (h0.const_mul (c : ℂ)).const_add (a : ℂ)
  have harg : HasDerivAt (fun t : ℝ => Complex.I * (n : ℂ) * ((a : ℂ) + (c : ℂ) * (t : ℂ)))
      (Complex.I * (n : ℂ) * (c : ℂ)) 0 := by
    simpa [mul_assoc] using h1.const_mul (Complex.I * (n : ℂ))
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * ((a : ℂ) + (c : ℂ) * (t : ℂ))))
      (Complex.exp (Complex.I * (n : ℂ) * ((a : ℂ) + (c : ℂ) * (0 : ℝ))) * (Complex.I * (n : ℂ) * (c : ℂ))) 0 :=
    harg.cexp
  refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · unfold e1; push_cast; ring_nf
  · unfold e1; push_cast; simp only [mul_zero, add_zero]; ring

private lemma deriv_e2_neg_x (z₀ : ℂ) {r₀ : ℝ} (k : ℤ × ℤ) (z : ℂ) :
    deriv (fun t : ℝ => e2 (-k) (ofC_sq z₀ r₀ (z + (t : ℂ)))) 0 =
      -Complex.I * (k.1 : ℂ) * (r₀ / Real.pi)⁻¹ * e2 (-k) (ofC_sq z₀ r₀ z) := by
  unfold e2 ofC_sq
  simp only [Prod.fst_neg, Prod.snd_neg]
  have hconst : (fun t : ℝ => e1 (-k.1) (Real.pi + (Real.pi / r₀) * (z + (t : ℂ) - z₀).re) *
      e1 (-k.2) (Real.pi + (Real.pi / r₀) * (z + (t : ℂ) - z₀).im)) =
      fun t : ℝ => e1 (-k.1) (Real.pi + (Real.pi / r₀) * (z - z₀).re + (Real.pi / r₀) * t) *
      e1 (-k.2) (Real.pi + (Real.pi / r₀) * (z - z₀).im) := funext fun t => by
    congr 1
    · congr 1; simp; ring
    · congr 1; simp
  rw [hconst, ((hasDerivAt_e1_lin (-k.1) (Real.pi + (Real.pi / r₀) * (z - z₀).re) (Real.pi / r₀)).mul_const _).deriv,
    inv_div r₀ Real.pi]
  push_cast; ring

private lemma deriv_e2_neg_y (z₀ : ℂ) {r₀ : ℝ} (k : ℤ × ℤ) (z : ℂ) :
    deriv (fun t : ℝ => e2 (-k) (ofC_sq z₀ r₀ (z + Complex.I * (t : ℂ)))) 0 =
      -Complex.I * (k.2 : ℂ) * (r₀ / Real.pi)⁻¹ * e2 (-k) (ofC_sq z₀ r₀ z) := by
  unfold e2 ofC_sq
  simp only [Prod.fst_neg, Prod.snd_neg]
  have hconst : (fun t : ℝ => e1 (-k.1) (Real.pi + (Real.pi / r₀) * (z + Complex.I * (t : ℂ) - z₀).re) *
      e1 (-k.2) (Real.pi + (Real.pi / r₀) * (z + Complex.I * (t : ℂ) - z₀).im)) =
      fun t : ℝ => e1 (-k.1) (Real.pi + (Real.pi / r₀) * (z - z₀).re) *
      e1 (-k.2) (Real.pi + (Real.pi / r₀) * (z - z₀).im + (Real.pi / r₀) * t) := funext fun t => by
    congr 1
    · congr 1; simp
    · congr 1; simp; ring
  rw [hconst, ((hasDerivAt_e1_lin (-k.2) (Real.pi + (Real.pi / r₀) * (z - z₀).im) (Real.pi / r₀)).const_mul _).deriv,
    inv_div r₀ Real.pi]
  push_cast; ring

private lemma aesm_sq_of_ball {z₀ : ℂ} {r₀ : ℝ} {F : ℂ → ℂ}
    (hFm : AEStronglyMeasurable F (volume.restrict (Metric.ball z₀ r₀)))
    (hF0 : ∀ z ∈ sqIoc z₀ r₀, z ∉ Metric.ball z₀ r₀ → F z = 0) :
    AEStronglyMeasurable F (volume.restrict (sqIoc z₀ r₀)) := by
  have hind : AEStronglyMeasurable ((Metric.ball z₀ r₀).indicator F) volume :=
    (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hFm
  refine (hind.mono_measure (Measure.restrict_le_self)).congr ?_
  filter_upwards [ae_restrict_mem (sqIoc_measurableSet z₀ r₀)] with z hs
  by_cases hb : z ∈ Metric.ball z₀ r₀
  · exact Set.indicator_of_mem hb F
  · rw [Set.indicator_of_notMem hb, hF0 z hs hb]

private lemma fcoeff2_comp_toC_eq_ball {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (k : ℤ × ℤ)
    (F : ℂ → ℂ) (hFm : AEStronglyMeasurable F (volume.restrict (Metric.ball z₀ r₀)))
    (hF0 : ∀ z ∈ sqIoc z₀ r₀, z ∉ Metric.ball z₀ r₀ → F z = 0) :
    fcoeff2 (fun p => F (toC_sq z₀ r₀ p)) k =
      (↑(twoPi ^ 2) : ℂ)⁻¹ * ((Real.pi / r₀) ^ 2 • ∫ z in Metric.ball z₀ r₀, F z * e2 (-k) (ofC_sq z₀ r₀ z)) := by
  unfold fcoeff2
  have hψm : AEStronglyMeasurable (fun z => e2 (-k) (ofC_sq z₀ r₀ z)) (volume.restrict (sqIoc z₀ r₀)) :=
    ((contDiff_e2 (-k)).comp (contDiff_ofC_sq z₀ r₀)).continuous.aestronglyMeasurable
  have h := integral_toC_sq_eq (z₀ := z₀) hr₀ (fun z => F z * e2 (-k) (ofC_sq z₀ r₀ z))
    ((aesm_sq_of_ball hFm hF0).mul hψm)
  simp_rw [ofC_toC_sq hr₀] at h
  rw [show (∫ p, e2 (-k) p * F (toC_sq z₀ r₀ p) ∂μT2) = ∫ p, F (toC_sq z₀ r₀ p) * e2 (-k) p ∂μT2 from
    integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _), h]
  congr 2
  exact setIntegral_subset_of_zero (sqIoc_measurableSet z₀ r₀) Metric.isOpen_ball.measurableSet
    (ball_subset_sqIoc z₀ r₀) fun z hs hb => by rw [hF0 z hs hb, zero_mul]

lemma fcoeff2_weak_deriv_mul {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {u ux uy : ℂ → ℂ} (hwg : HasWeakGrad (Metric.ball z₀ r₀) u ux uy)
    (hu_l2 : MemLp u 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hux_l2 : MemLp ux 2 (volume.restrict (Metric.ball z₀ r₀)))
    (huy_l2 : MemLp uy 2 (volume.restrict (Metric.ball z₀ r₀)))
    {ζ : ℂ → ℝ} (hζ_cd : ContDiff ℝ smTop ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r₀) (k : ℤ × ℤ) :
    let sc := r₀ / Real.pi
    fcoeff2 (fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * ux (toC_sq z₀ r₀ p) +
        (dx ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)) k =
      Complex.I * (k.1 : ℂ) * sc⁻¹ * fcoeff2 (fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)) k ∧
    fcoeff2 (fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * uy (toC_sq z₀ r₀ p) +
        (dy ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)) k =
      Complex.I * (k.2 : ℂ) * sc⁻¹ * fcoeff2 (fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)) k := by
  intro sc
  let ψ : ℂ → ℂ := fun z => e2 (-k) (ofC_sq z₀ r₀ z)
  have hψ_cd : ContDiff ℝ smTop ψ := (contDiff_e2 (-k)).comp (contDiff_ofC_sq z₀ r₀)
  have hζ0 : ∀ z ∈ sqIoc z₀ r₀, z ∉ Metric.ball z₀ r₀ → ζ z = 0 := fun z _ hb =>
    image_eq_zero_of_notMem_tsupport fun hm => hb (hζ_sub hm)
  have hdζ0_x : ∀ z ∈ sqIoc z₀ r₀, z ∉ Metric.ball z₀ r₀ → dx ζ z = 0 := fun z _ hb =>
    image_eq_zero_of_notMem_tsupport fun hm => hb (hζ_sub (tsupport_dx_subset ζ hm))
  have hdζ0_y : ∀ z ∈ sqIoc z₀ r₀, z ∉ Metric.ball z₀ r₀ → dy ζ z = 0 := fun z _ hb =>
    image_eq_zero_of_notMem_tsupport fun hm => hb (hζ_sub (tsupport_dy_subset ζ hm))
  constructor
  · have hL := fcoeff2_comp_toC_eq_ball hr₀ k (fun z => (ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z)
      (((Complex.continuous_ofReal.comp hζ_cd.continuous).aestronglyMeasurable.mul hux_l2.aestronglyMeasurable).add
       ((Complex.continuous_ofReal.comp (contDiff_dx hζ_cd).continuous).aestronglyMeasurable.mul hu_l2.aestronglyMeasurable))
      fun z hs hb => by rw [hζ0 z hs hb, hdζ0_x z hs hb]; simp
    have hR := fcoeff2_comp_toC_eq_ball hr₀ k (fun z => (ζ z : ℂ) * u z)
      ((Complex.continuous_ofReal.comp hζ_cd.continuous).aestronglyMeasurable.mul hu_l2.aestronglyMeasurable)
      fun z hs hb => by rw [hζ0 z hs hb]; simp
    rw [hL, hR, weak_deriv_x_mul_c hwg hu_l2 hux_l2 hζ_cd hζ_supp hζ_sub hψ_cd]
    simp_rw [show ∀ z, deriv (fun t : ℝ => ψ (z + (t : ℂ))) 0 = -Complex.I * (k.1 : ℂ) * sc⁻¹ * ψ z from
      deriv_e2_neg_x z₀ k]
    rw [show ∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (-Complex.I * (k.1 : ℂ) * sc⁻¹ * ψ z) =
        (-Complex.I * (k.1 : ℂ) * sc⁻¹) * ∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * ψ z by
      rw [← integral_const_mul]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by ring]
    rw [Complex.real_smul, Complex.real_smul]; ring
  · have hL := fcoeff2_comp_toC_eq_ball hr₀ k (fun z => (ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z)
      (((Complex.continuous_ofReal.comp hζ_cd.continuous).aestronglyMeasurable.mul huy_l2.aestronglyMeasurable).add
       ((Complex.continuous_ofReal.comp (contDiff_dy hζ_cd).continuous).aestronglyMeasurable.mul hu_l2.aestronglyMeasurable))
      fun z hs hb => by rw [hζ0 z hs hb, hdζ0_y z hs hb]; simp
    have hR := fcoeff2_comp_toC_eq_ball hr₀ k (fun z => (ζ z : ℂ) * u z)
      ((Complex.continuous_ofReal.comp hζ_cd.continuous).aestronglyMeasurable.mul hu_l2.aestronglyMeasurable)
      fun z hs hb => by rw [hζ0 z hs hb]; simp
    rw [hL, hR, weak_deriv_y_mul_c hwg hu_l2 huy_l2 hζ_cd hζ_supp hζ_sub hψ_cd]
    simp_rw [show ∀ z, deriv (fun t : ℝ => ψ (z + Complex.I * (t : ℂ))) 0 = -Complex.I * (k.2 : ℂ) * sc⁻¹ * ψ z from
      deriv_e2_neg_y z₀ k]
    rw [show ∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * (-Complex.I * (k.2 : ℂ) * sc⁻¹ * ψ z) =
        (-Complex.I * (k.2 : ℂ) * sc⁻¹) * ∫ z in Metric.ball z₀ r₀, (ζ z : ℂ) * u z * ψ z by
      rw [← integral_const_mul]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by ring]
    rw [Complex.real_smul, Complex.real_smul]; ring

private lemma lap_gain_G_div_real {z₀ : ℂ} {r₀ : ℝ} {u ux uy F : ℂ → ℂ}
    (hwg : HasWeakGrad (Metric.ball z₀ r₀) u ux uy)
    (hlap : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀, (ux z * (dx φ z : ℂ) + uy z * (dy φ z : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, F z * (φ z : ℂ))
    (hu_l2 : MemLp u 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hux_l2 : MemLp ux 2 (volume.restrict (Metric.ball z₀ r₀)))
    (huy_l2 : MemLp uy 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hF_l2 : MemLp F 2 (volume.restrict (Metric.ball z₀ r₀)))
    {ζ : ℂ → ℝ} (hζ_cd : ContDiff ℝ smTop ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r₀) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ smTop ψ) :
    ∫ z in Metric.ball z₀ r₀,
      (((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (dx ψ z : ℂ) +
       ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (dy ψ z : ℂ)) =
    -∫ z in Metric.ball z₀ r₀,
      ((ζ z : ℂ) * F z + 2 * ((dx ζ z : ℂ) * ux z + (dy ζ z : ℂ) * uy z) +
       ((dx (dx ζ) z + dy (dy ζ) z : ℝ) : ℂ) * u z) * (ψ z : ℂ) := by
  have h1 := hlap (fun z => ζ z * ψ z) (hζ_cd.mul hψ) hζ_supp.mul_right
    ((tsupport_mul_sub_left ζ _).trans hζ_sub)
  have h2 := hwg.1 (fun z => dx ζ z * ψ z) ((contDiff_dx hζ_cd).mul hψ) (hasCompactSupport_dx hζ_supp).mul_right
    ((tsupport_mul_sub_left _ _).trans ((tsupport_dx_subset ζ).trans hζ_sub))
  have h3 := hwg.2 (fun z => dy ζ z * ψ z) ((contDiff_dy hζ_cd).mul hψ) (hasCompactSupport_dy hζ_supp).mul_right
    ((tsupport_mul_sub_left _ _).trans ((tsupport_dy_subset ζ).trans hζ_sub))
  have hi1 := integrableOn_mul_ofReal_cont hux_l2 ((contDiff_dx hζ_cd).mul hψ).continuous
  have hi2 := integrableOn_mul_ofReal_cont hux_l2 (hζ_cd.mul (contDiff_dx hψ)).continuous
  have hi3 := integrableOn_mul_ofReal_cont huy_l2 ((contDiff_dy hζ_cd).mul hψ).continuous
  have hi4 := integrableOn_mul_ofReal_cont huy_l2 (hζ_cd.mul (contDiff_dy hψ)).continuous
  have hi5 := integrableOn_mul_ofReal_cont hF_l2 (hζ_cd.mul hψ).continuous
  have hi6 := integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dx (contDiff_dx hζ_cd)).mul hψ).continuous
  have hi7 := integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dx hζ_cd).mul (contDiff_dx hψ)).continuous
  have hi8 := integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dy (contDiff_dy hζ_cd)).mul hψ).continuous
  have hi9 := integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dy hζ_cd).mul (contDiff_dy hψ)).continuous
  have h1_s : (∫ z in Metric.ball z₀ r₀, ux z * ((dx ζ z * ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, ux z * ((ζ z * dx ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, uy z * ((dy ζ z * ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, uy z * ((ζ z * dy ψ z : ℝ) : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, F z * ((ζ z * ψ z : ℝ) : ℂ) := by
    have hi12 : IntegrableOn (fun z => ux z * ((dx ζ z * ψ z : ℝ) : ℂ) + ux z * ((ζ z * dx ψ z : ℝ) : ℂ)) (Metric.ball z₀ r₀) := hi1.add hi2
    have hi123 : IntegrableOn (fun z => (ux z * ((dx ζ z * ψ z : ℝ) : ℂ) + ux z * ((ζ z * dx ψ z : ℝ) : ℂ)) + uy z * ((dy ζ z * ψ z : ℝ) : ℂ)) (Metric.ball z₀ r₀) := hi12.add hi3
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
    refine (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_).trans h1
    rw [dx_mul_real (hζ_cd.differentiable smTop_ne_zero) (hψ.differentiable smTop_ne_zero) z,
        dy_mul_real (hζ_cd.differentiable smTop_ne_zero) (hψ.differentiable smTop_ne_zero) z]
    push_cast; ring
  have h2_s : (∫ z in Metric.ball z₀ r₀, u z * ((dx (dx ζ) z * ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, u z * ((dx ζ z * dx ψ z : ℝ) : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, ux z * ((dx ζ z * ψ z : ℝ) : ℂ) := by
    rw [← integral_add hi6 hi7]
    exact (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
      rw [dx_mul_real ((contDiff_dx hζ_cd).differentiable smTop_ne_zero) (hψ.differentiable smTop_ne_zero) z]
      push_cast; ring).trans h2
  have h3_s : (∫ z in Metric.ball z₀ r₀, u z * ((dy (dy ζ) z * ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, u z * ((dy ζ z * dy ψ z : ℝ) : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, uy z * ((dy ζ z * ψ z : ℝ) : ℂ) := by
    rw [← integral_add hi8 hi9]
    exact (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
      rw [dy_mul_real ((contDiff_dy hζ_cd).differentiable smTop_ne_zero) (hψ.differentiable smTop_ne_zero) z]
      push_cast; ring).trans h3
  have hL : ∫ z in Metric.ball z₀ r₀,
        (((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (dx ψ z : ℂ) +
         ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (dy ψ z : ℂ)) =
      (∫ z in Metric.ball z₀ r₀, ux z * ((ζ z * dx ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, u z * ((dx ζ z * dx ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, uy z * ((ζ z * dy ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, u z * ((dy ζ z * dy ψ z : ℝ) : ℂ)) := by
    have hi27 : IntegrableOn (fun z => ux z * ((ζ z * dx ψ z : ℝ) : ℂ) + u z * ((dx ζ z * dx ψ z : ℝ) : ℂ)) (Metric.ball z₀ r₀) := hi2.add hi7
    have hi274 : IntegrableOn (fun z => (ux z * ((ζ z * dx ψ z : ℝ) : ℂ) + u z * ((dx ζ z * dx ψ z : ℝ) : ℂ)) + uy z * ((ζ z * dy ψ z : ℝ) : ℂ)) (Metric.ball z₀ r₀) := hi27.add hi4
    rw [← integral_add hi2 hi7, ← integral_add hi27 hi4, ← integral_add hi274 hi9]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by push_cast; ring
  have hR : ∫ z in Metric.ball z₀ r₀,
        ((ζ z : ℂ) * F z + 2 * ((dx ζ z : ℂ) * ux z + (dy ζ z : ℂ) * uy z) +
         ((dx (dx ζ) z + dy (dy ζ) z : ℝ) : ℂ) * u z) * (ψ z : ℂ) =
      (∫ z in Metric.ball z₀ r₀, F z * ((ζ z * ψ z : ℝ) : ℂ)) +
      2 * (∫ z in Metric.ball z₀ r₀, ux z * ((dx ζ z * ψ z : ℝ) : ℂ)) +
      2 * (∫ z in Metric.ball z₀ r₀, uy z * ((dy ζ z * ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, u z * ((dx (dx ζ) z * ψ z : ℝ) : ℂ)) +
      (∫ z in Metric.ball z₀ r₀, u z * ((dy (dy ζ) z * ψ z : ℝ) : ℂ)) := by
    have h12 : IntegrableOn (fun z => F z * ((ζ z * ψ z : ℝ) : ℂ) + 2 * (ux z * ((dx ζ z * ψ z : ℝ) : ℂ))) (Metric.ball z₀ r₀) :=
      hi5.add (hi1.const_mul 2)
    have h123 : IntegrableOn (fun z => (F z * ((ζ z * ψ z : ℝ) : ℂ) + 2 * (ux z * ((dx ζ z * ψ z : ℝ) : ℂ))) + 2 * (uy z * ((dy ζ z * ψ z : ℝ) : ℂ))) (Metric.ball z₀ r₀) :=
      h12.add (hi3.const_mul 2)
    have h1234 : IntegrableOn (fun z => ((F z * ((ζ z * ψ z : ℝ) : ℂ) + 2 * (ux z * ((dx ζ z * ψ z : ℝ) : ℂ))) + 2 * (uy z * ((dy ζ z * ψ z : ℝ) : ℂ))) + u z * ((dx (dx ζ) z * ψ z : ℝ) : ℂ)) (Metric.ball z₀ r₀) :=
      h123.add hi6
    rw [← integral_const_mul 2, ← integral_const_mul 2,
      ← integral_add hi5 (hi1.const_mul 2), ← integral_add h12 (hi3.const_mul 2),
      ← integral_add h123 hi6, ← integral_add h1234 hi8]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by push_cast; ring
  rw [hL, hR]; linear_combination h1_s + h2_s + h3_s

private lemma localHs_cut_mul {z₀ : ℂ} {r₀ r' : ℝ} (hr₀ : 0 < r₀) (hr' : r' < r₀)
    {m : ℕ} {f : ℂ → ℂ} {c : ℂ → ℝ} (hc : ContDiff ℝ smTop c)
    (hct : tsupport c ⊆ Metric.ball z₀ r') (hf_m : LocalHs z₀ r₀ m f r') :
    MemLp (fun p => (c (toC_sq z₀ r₀ p) : ℂ) * f (toC_sq z₀ r₀ p)) 2 μT2 ∧
    InHs m (fcoeff2 (fun p => (c (toC_sq z₀ r₀ p) : ℂ) * f (toC_sq z₀ r₀ p))) := by
  obtain ⟨gf, hgf_l2, hgf_s, hgf_ae⟩ := hf_m
  have hvan : ∀ z, r' ≤ ‖z - z₀‖ → (c z : ℂ) = 0 := fun z hz => by
    have : c z = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have hb := Metric.mem_ball.mp (hct hm); rw [dist_eq_norm] at hb; linarith
    simp [this]
  have hpc : ContDiff ℝ smTop (perWrap z₀ r₀ (fun z => (c z : ℂ))) :=
    contDiff_perWrap hr₀ (show 0 < r₀ - r' by linarith) (Complex.ofRealCLM.contDiff.comp hc)
      (fun z hz => hvan z (by linarith))
  have hEq : (fun p => (c (toC_sq z₀ r₀ p) : ℂ) * f (toC_sq z₀ r₀ p)) =ᵐ[μT2]
      fun p => perWrap z₀ r₀ (fun z => (c z : ℂ)) p * gf p := by
    filter_upwards [ae_mem_μT2, hgf_ae] with p hp hgp
    rw [perWrap_eq_on_Icc z₀ r₀ (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2)
      (fun z hz => hvan z (by linarith))]
    by_cases hlt : ‖toC_sq z₀ r₀ p - z₀‖ < r'
    · rw [hgp hlt]
    · simp [hvan (toC_sq z₀ r₀ p) (le_of_not_gt hlt)]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpc.continuous.continuousOn
  have hlp_p : MemLp (fun p => perWrap z₀ r₀ (fun z => (c z : ℂ)) p * gf p) 2 μT2 :=
    memLp_bdd_mul hgf_l2 hpc.continuous.aestronglyMeasurable
      (ae_mem_μT2.mono fun p hp => hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩)
  exact ⟨hlp_p.ae_eq hEq.symm, by
    rw [fcoeff2_congr_ae hEq]
    exact inHs_smooth_mul hpc (perWrap_isPer2 z₀ r₀ _) (hgf_l2.integrable one_le_two) hgf_s⟩

/-- Key elliptic bootstrap step on shrinking balls: if `u` solves weak `-Δ u = -F`, i.e.,
    `∀ φ ∈ C_c^∞(B(z₀, r₀)), ∫ (ux dx φ + uy dy φ) = -∫ F φ`, and `u, ux, uy, F ∈ LocalHs m r'`,
    then `u ∈ LocalHs (m + 2) r` and `ux, uy ∈ LocalHs (m + 1) r` for any `0 < r < r' < r₀`! -/
lemma localHs_lap_gain {z₀ : ℂ} {r₀ r r' : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) (hrr' : r < r') (hr' : r' < r₀)
    {m : ℕ} {u ux uy F : ℂ → ℂ}
    (hwg : HasWeakGrad (Metric.ball z₀ r₀) u ux uy)
    (hlap : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀, (ux z * (dx φ z : ℂ) + uy z * (dy φ z : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, F z * (φ z : ℂ))
    (hu_l2 : MemLp u 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hux_l2 : MemLp ux 2 (volume.restrict (Metric.ball z₀ r₀)))
    (huy_l2 : MemLp uy 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hF_l2 : MemLp F 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hu_m : LocalHs z₀ r₀ m u r') (hux_m : LocalHs z₀ r₀ m ux r')
    (huy_m : LocalHs z₀ r₀ m uy r') (hF_m : LocalHs z₀ r₀ m F r') :
    LocalHs z₀ r₀ (m + 2) u r ∧ LocalHs z₀ r₀ (m + 1) ux r ∧ LocalHs z₀ r₀ (m + 1) uy r := by
  obtain ⟨ζ, hζ_cd, hζ_supp, hζ_one, _, hζ_ts⟩ := exists_radial_cutoff z₀ hr hrr'
  have hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r₀ := hζ_ts.trans (Metric.ball_subset_ball hr'.le)
  have hdx_ts : tsupport (dx ζ) ⊆ Metric.ball z₀ r' := (tsupport_dx_subset ζ).trans hζ_ts
  have hdy_ts : tsupport (dy ζ) ⊆ Metric.ball z₀ r' := (tsupport_dy_subset ζ).trans hζ_ts
  have hΔ_ts : tsupport (fun z => dx (dx ζ) z + dy (dy ζ) z) ⊆ Metric.ball z₀ r' :=
    (tsupport_add _ _).trans (Set.union_subset
      ((tsupport_dx_subset _).trans hdx_ts) ((tsupport_dy_subset _).trans hdy_ts))
  let sc := r₀ / Real.pi
  have hsc_pos : 0 < sc := div_pos hr₀ Real.pi_pos
  let U : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  let Ux : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * ux (toC_sq z₀ r₀ p) +
    (dx ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  let Uy : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * uy (toC_sq z₀ r₀ p) +
    (dy ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  let G : ℂ → ℂ := fun z => (ζ z : ℂ) * F z + 2 * ((dx ζ z : ℂ) * ux z + (dy ζ z : ℂ) * uy z) +
    ((dx (dx ζ) z + dy (dy ζ) z : ℝ) : ℂ) * u z
  have hlap_G : ∀ k : ℤ × ℤ,
      -((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) * fcoeff2 U k =
      ((sc ^ 2 : ℝ) : ℂ) * fcoeff2 (fun p => G (toC_sq z₀ r₀ p)) k := by
    intro k
    have hwd := fcoeff2_weak_deriv_mul hr₀ hwg hu_l2 hux_l2 huy_l2 hζ_cd hζ_supp hζ_sub k
    let ψ : ℂ → ℂ := fun z => e2 (-k) (ofC_sq z₀ r₀ z)
    have hψ_cd : ContDiff ℝ smTop ψ := (contDiff_e2 (-k)).comp (contDiff_ofC_sq z₀ r₀)
    have hdiv_c : ∫ z in Metric.ball z₀ r₀,
          (((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (-Complex.I * (k.1 : ℂ) * sc⁻¹ * ψ z) +
           ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (-Complex.I * (k.2 : ℂ) * sc⁻¹ * ψ z)) =
        -∫ z in Metric.ball z₀ r₀, G z * ψ z := by
      have hre := lap_gain_G_div_real hwg hlap hu_l2 hux_l2 huy_l2 hF_l2 hζ_cd hζ_supp hζ_sub
        (ψ := fun z => (ψ z).re) (Complex.reCLM.contDiff.comp hψ_cd)
      have him := lap_gain_G_div_real hwg hlap hu_l2 hux_l2 huy_l2 hF_l2 hζ_cd hζ_supp hζ_sub
        (ψ := fun z => (ψ z).im) (Complex.imCLM.contDiff.comp hψ_cd)
      have hcomb := congrArg₂ (· + Complex.I * ·) hre him
      have hdx_r : ∀ z, (dx (fun w => (ψ w).re) z : ℂ) + Complex.I * (dx (fun w => (ψ w).im) z : ℂ) =
          -Complex.I * (k.1 : ℂ) * sc⁻¹ * ψ z := fun z => by
        rw [← deriv_e2_neg_x z₀ k z]
        have hd := hasDerivAt_x_comp (hψ_cd.differentiable smTop_ne_zero z)
        have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
        have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
        unfold dx
        change deriv (fun t : ℝ => (ψ (z + (t : ℂ))).re) 0 = _ at hr
        change deriv (fun t : ℝ => (ψ (z + (t : ℂ))).im) 0 = _ at hi
        rw [hr, hi, hd.deriv]; apply Complex.ext <;> simp
      have hdy_r : ∀ z, (dy (fun w => (ψ w).re) z : ℂ) + Complex.I * (dy (fun w => (ψ w).im) z : ℂ) =
          -Complex.I * (k.2 : ℂ) * sc⁻¹ * ψ z := fun z => by
        rw [← deriv_e2_neg_y z₀ k z]
        have hd := hasDerivAt_y_comp (hψ_cd.differentiable smTop_ne_zero z)
        have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
        have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv
        unfold dy
        change deriv (fun t : ℝ => (ψ (z + Complex.I * (t : ℂ))).re) 0 = _ at hr
        change deriv (fun t : ℝ => (ψ (z + Complex.I * (t : ℂ))).im) 0 = _ at hi
        rw [hr, hi, hd.deriv]; apply Complex.ext <;> simp
      have hiL : ∀ ψr : ℂ → ℝ, ContDiff ℝ smTop ψr →
          IntegrableOn (fun z => ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (dx ψr z : ℂ) +
            ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (dy ψr z : ℂ)) (Metric.ball z₀ r₀) := fun ψr hψr =>
        (((integrableOn_mul_ofReal_cont hux_l2 (hζ_cd.mul (contDiff_dx hψr)).continuous).add
          (integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dx hζ_cd).mul (contDiff_dx hψr)).continuous)).add
         ((integrableOn_mul_ofReal_cont huy_l2 (hζ_cd.mul (contDiff_dy hψr)).continuous).add
          (integrableOn_mul_ofReal_cont hu_l2 ((contDiff_dy hζ_cd).mul (contDiff_dy hψr)).continuous))).congr
          (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring)
      have hiR : ∀ ψr : ℂ → ℝ, ContDiff ℝ smTop ψr →
          IntegrableOn (fun z => G z * (ψr z : ℂ)) (Metric.ball z₀ r₀) := fun ψr hψr =>
        (((integrableOn_mul_ofReal_cont hF_l2 (hζ_cd.mul hψr).continuous).add
          ((integrableOn_mul_ofReal_cont hux_l2 (((contDiff_const (c := (2 : ℝ))).mul (contDiff_dx hζ_cd)).mul hψr).continuous).add
           (integrableOn_mul_ofReal_cont huy_l2 (((contDiff_const (c := (2 : ℝ))).mul (contDiff_dy hζ_cd)).mul hψr).continuous))).add
         (integrableOn_mul_ofReal_cont hu_l2 (((contDiff_dx (contDiff_dx hζ_cd)).add (contDiff_dy (contDiff_dy hζ_cd))).mul hψr).continuous)).congr
          (Filter.Eventually.of_forall fun _ => by dsimp only [G, Pi.add_apply, Pi.mul_apply]; push_cast; ring)
      rw [← integral_const_mul, ← integral_add (hiL (fun z => (ψ z).re) (Complex.reCLM.contDiff.comp hψ_cd))
        ((hiL (fun z => (ψ z).im) (Complex.imCLM.contDiff.comp hψ_cd)).const_mul Complex.I),
        show -(∫ z in Metric.ball z₀ r₀, G z * ((ψ z).re : ℂ)) + Complex.I * -(∫ z in Metric.ball z₀ r₀, G z * ((ψ z).im : ℂ)) =
          -((∫ z in Metric.ball z₀ r₀, G z * ((ψ z).re : ℂ)) + ∫ z in Metric.ball z₀ r₀, Complex.I * (G z * ((ψ z).im : ℂ))) by
            rw [integral_const_mul]; ring,
        ← integral_add (hiR (fun z => (ψ z).re) (Complex.reCLM.contDiff.comp hψ_cd)) ((hiR (fun z => (ψ z).im) (Complex.imCLM.contDiff.comp hψ_cd)).const_mul Complex.I)] at hcomb
      refine (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_).trans
        (hcomb.trans (congrArg Neg.neg (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_)))
      · rw [← hdx_r z, ← hdy_r z]; ring
      · change G z * ((ψ z).re : ℂ) + Complex.I * (G z * ((ψ z).im : ℂ)) = G z * ψ z
        have hsplit : ψ z = ((ψ z).re : ℂ) + Complex.I * ((ψ z).im : ℂ) := by apply Complex.ext <;> simp
        conv_rhs => rw [hsplit]
        ring
    have hzero : ∀ {c : ℂ → ℝ}, tsupport c ⊆ Metric.ball z₀ r' → ∀ z, z ∉ Metric.ball z₀ r₀ → c z = 0 :=
      fun hc z hb => image_eq_zero_of_notMem_tsupport fun hm => hb (Metric.ball_subset_ball hr'.le (hc hm))
    have hG_eq := fcoeff2_comp_toC_eq_ball hr₀ k G
      ((((Complex.continuous_ofReal.comp hζ_cd.continuous).aestronglyMeasurable.mul hF_l2.aestronglyMeasurable).add
        (aestronglyMeasurable_const.mul
          (((Complex.continuous_ofReal.comp (contDiff_dx hζ_cd).continuous).aestronglyMeasurable.mul hux_l2.aestronglyMeasurable).add
           ((Complex.continuous_ofReal.comp (contDiff_dy hζ_cd).continuous).aestronglyMeasurable.mul huy_l2.aestronglyMeasurable)))).add
       ((Complex.continuous_ofReal.comp ((contDiff_dx (contDiff_dx hζ_cd)).add (contDiff_dy (contDiff_dy hζ_cd))).continuous).aestronglyMeasurable.mul hu_l2.aestronglyMeasurable))
      fun z _ hb => by
        dsimp [G]
        have h1 := hzero hζ_ts z hb
        have h2 := hzero hdx_ts z hb
        have h3 := hzero hdy_ts z hb
        have h4 := hzero hΔ_ts z hb
        simp [h1, h2, h3, h4]
    have hUx_eq := fcoeff2_comp_toC_eq_ball hr₀ k (fun z => (ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z)
      (((Complex.continuous_ofReal.comp hζ_cd.continuous).aestronglyMeasurable.mul hux_l2.aestronglyMeasurable).add
       ((Complex.continuous_ofReal.comp (contDiff_dx hζ_cd).continuous).aestronglyMeasurable.mul hu_l2.aestronglyMeasurable))
      fun z _ hb => by simp [hzero hζ_ts z hb, hzero hdx_ts z hb]
    have hUy_eq := fcoeff2_comp_toC_eq_ball hr₀ k (fun z => (ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z)
      (((Complex.continuous_ofReal.comp hζ_cd.continuous).aestronglyMeasurable.mul huy_l2.aestronglyMeasurable).add
       ((Complex.continuous_ofReal.comp (contDiff_dy hζ_cd).continuous).aestronglyMeasurable.mul hu_l2.aestronglyMeasurable))
      fun z _ hb => by simp [hzero hζ_ts z hb, hzero hdy_ts z hb]
    have hi_U1 : IntegrableOn (fun z => ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (-Complex.I * (k.1 : ℂ) * sc⁻¹ * ψ z)) (Metric.ball z₀ r₀) :=
      ((integrableOn_mul_cont_c hux_l2 ((Complex.continuous_ofReal.comp hζ_cd.continuous).mul ((continuous_const (y := -Complex.I * (k.1 : ℂ) * sc⁻¹)).mul hψ_cd.continuous))).add
       (integrableOn_mul_cont_c hu_l2 ((Complex.continuous_ofReal.comp (contDiff_dx hζ_cd).continuous).mul ((continuous_const (y := -Complex.I * (k.1 : ℂ) * sc⁻¹)).mul hψ_cd.continuous)))).congr
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]; ring)
    have hi_U2 : IntegrableOn (fun z => ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (-Complex.I * (k.2 : ℂ) * sc⁻¹ * ψ z)) (Metric.ball z₀ r₀) :=
      ((integrableOn_mul_cont_c huy_l2 ((Complex.continuous_ofReal.comp hζ_cd.continuous).mul ((continuous_const (y := -Complex.I * (k.2 : ℂ) * sc⁻¹)).mul hψ_cd.continuous))).add
       (integrableOn_mul_cont_c hu_l2 ((Complex.continuous_ofReal.comp (contDiff_dy hζ_cd).continuous).mul ((continuous_const (y := -Complex.I * (k.2 : ℂ) * sc⁻¹)).mul hψ_cd.continuous)))).congr
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]; ring)
    have hrel : (-Complex.I * (k.1 : ℂ) * sc⁻¹) * fcoeff2 Ux k + (-Complex.I * (k.2 : ℂ) * sc⁻¹) * fcoeff2 Uy k =
        -fcoeff2 (fun p => G (toC_sq z₀ r₀ p)) k := by
      rw [hUx_eq, hUy_eq, hG_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      rw [integral_add hi_U1 hi_U2,
        show ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * (-Complex.I * (k.1 : ℂ) * sc⁻¹ * ψ z) =
          (-Complex.I * (k.1 : ℂ) * sc⁻¹) * ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z) * ψ z by
          rw [← integral_const_mul]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring,
        show ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * (-Complex.I * (k.2 : ℂ) * sc⁻¹ * ψ z) =
          (-Complex.I * (k.2 : ℂ) * sc⁻¹) * ∫ z in Metric.ball z₀ r₀, ((ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z) * ψ z by
          rw [← integral_const_mul]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring] at hdiv_c
      linear_combination (↑(twoPi ^ 2) : ℂ)⁻¹ * (↑((Real.pi / r₀) ^ 2) : ℂ) * hdiv_c
    rw [hwd.1, hwd.2] at hrel
    have hmul := congrArg (fun w : ℂ => ((sc ^ 2 : ℝ) : ℂ) * w) hrel
    have hsc_c : (sc : ℂ) ≠ 0 := by exact_mod_cast hsc_pos.ne'
    have hsimp : ((sc ^ 2 : ℝ) : ℂ) * ((-Complex.I * (k.1 : ℂ) * sc⁻¹) * (Complex.I * (k.1 : ℂ) * sc⁻¹ * fcoeff2 U k) +
        (-Complex.I * (k.2 : ℂ) * sc⁻¹) * (Complex.I * (k.2 : ℂ) * sc⁻¹ * fcoeff2 U k)) =
        (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) : ℂ) * fcoeff2 U k := by
      push_cast; field_simp [hsc_c]; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
    rw [hsimp] at hmul; push_cast at hmul ⊢; linear_combination -hmul
  have htU := localHs_cut_mul hr₀ hr' hζ_cd hζ_ts hu_m
  have htUx1 := localHs_cut_mul hr₀ hr' hζ_cd hζ_ts hux_m
  have htUx2 := localHs_cut_mul hr₀ hr' (contDiff_dx hζ_cd) hdx_ts hu_m
  have htUy1 := localHs_cut_mul hr₀ hr' hζ_cd hζ_ts huy_m
  have htUy2 := localHs_cut_mul hr₀ hr' (contDiff_dy hζ_cd) hdy_ts hu_m
  have ht1 := localHs_cut_mul hr₀ hr' hζ_cd hζ_ts hF_m
  have ht4 := localHs_cut_mul hr₀ hr' ((contDiff_dx (contDiff_dx hζ_cd)).add (contDiff_dy (contDiff_dy hζ_cd))) hΔ_ts hu_m
  have hG_Hs : InHs m (fcoeff2 (fun p => G (toC_sq z₀ r₀ p))) := by
    have hi1 := ht1.1.integrable one_le_two
    have hi2 := htUx1.1.integrable one_le_two
    have hi3 := htUy1.1.integrable one_le_two
    -- wait: we need dx ζ * ux and dy ζ * uy!
    have ht2 := localHs_cut_mul hr₀ hr' (contDiff_dx hζ_cd) hdx_ts hux_m
    have ht3 := localHs_cut_mul hr₀ hr' (contDiff_dy hζ_cd) hdy_ts huy_m
    have hsum_fc : fcoeff2 (fun p => G (toC_sq z₀ r₀ p)) = fun k =>
        fcoeff2 (fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * F (toC_sq z₀ r₀ p)) k +
        2 * (fcoeff2 (fun p => (dx ζ (toC_sq z₀ r₀ p) : ℂ) * ux (toC_sq z₀ r₀ p)) k +
             fcoeff2 (fun p => (dy ζ (toC_sq z₀ r₀ p) : ℂ) * uy (toC_sq z₀ r₀ p)) k) +
        fcoeff2 (fun p => ((dx (dx ζ) (toC_sq z₀ r₀ p) + dy (dy ζ) (toC_sq z₀ r₀ p) : ℝ) : ℂ) * u (toC_sq z₀ r₀ p)) k := by
      ext k
      have hj2 := ht2.1.integrable one_le_two
      have hj3 := ht3.1.integrable one_le_two
      have hj4 := ht4.1.integrable one_le_two
      have h23 : Integrable (fun p => (dx ζ (toC_sq z₀ r₀ p) : ℂ) * ux (toC_sq z₀ r₀ p) +
          (dy ζ (toC_sq z₀ r₀ p) : ℂ) * uy (toC_sq z₀ r₀ p)) μT2 := hj2.add hj3
      have h23m : Integrable (fun p => (2 : ℂ) * ((dx ζ (toC_sq z₀ r₀ p) : ℂ) * ux (toC_sq z₀ r₀ p) +
          (dy ζ (toC_sq z₀ r₀ p) : ℂ) * uy (toC_sq z₀ r₀ p))) μT2 := h23.const_mul 2
      have h123 : Integrable (fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * F (toC_sq z₀ r₀ p) +
          2 * ((dx ζ (toC_sq z₀ r₀ p) : ℂ) * ux (toC_sq z₀ r₀ p) +
               (dy ζ (toC_sq z₀ r₀ p) : ℂ) * uy (toC_sq z₀ r₀ p))) μT2 := hi1.add h23m
      dsimp only [G]
      rw [fcoeff2_add h123 hj4, fcoeff2_add hi1 h23m, fcoeff2_smul 2, fcoeff2_add hj2 hj3]
    rw [hsum_fc]
    exact inHs_add (inHs_add ht1.2 (inHs_smul 2 (inHs_add
      (localHs_cut_mul hr₀ hr' (contDiff_dx hζ_cd) hdx_ts hux_m).2
      (localHs_cut_mul hr₀ hr' (contDiff_dy hζ_cd) hdy_ts huy_m).2))) ht4.2
  have hU_H2 : InHs (m + 2) (fcoeff2 U) :=
    inHs_of_lap (inHs_smul ((sc ^ 2 : ℝ) : ℂ) hG_Hs) fun k _ => hlap_G k
  have hU_on_r : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → U p = u (toC_sq z₀ r₀ p) :=
    Filter.Eventually.of_forall fun p hlt => by dsimp [U]; rw [hζ_one _ hlt.le]; simp
  have hUx_on_r : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → Ux p = ux (toC_sq z₀ r₀ p) :=
    Filter.Eventually.of_forall fun p hlt => by
      dsimp [Ux]; rw [hζ_one _ hlt.le]
      have hd0 : dx ζ (toC_sq z₀ r₀ p) = 0 := by
        have hev : (fun w => ζ w - 1) =ᶠ[nhds (toC_sq z₀ r₀ p)] 0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm]))
            fun w hw => sub_eq_zero.mpr (hζ_one w (by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le))
        have h := dx_zero_of_ev_zero hev
        change deriv (fun t : ℝ => ζ (toC_sq z₀ r₀ p + (t : ℂ)) - 1) 0 = 0 at h
        unfold dx; simpa [deriv_sub_const] using h
      rw [hd0]; simp
  have hUy_on_r : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → Uy p = uy (toC_sq z₀ r₀ p) :=
    Filter.Eventually.of_forall fun p hlt => by
      dsimp [Uy]; rw [hζ_one _ hlt.le]
      have hd0 : dy ζ (toC_sq z₀ r₀ p) = 0 := by
        have hev : (fun w => ζ w - 1) =ᶠ[nhds (toC_sq z₀ r₀ p)] 0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm]))
            fun w hw => sub_eq_zero.mpr (hζ_one w (by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le))
        have h := dy_zero_of_ev_zero hev
        change deriv (fun t : ℝ => ζ (toC_sq z₀ r₀ p + Complex.I * (t : ℂ)) - 1) 0 = 0 at h
        unfold dy; simpa [deriv_sub_const] using h
      rw [hd0]; simp
  have hUx_H1 : InHs (m + 1) (fcoeff2 Ux) := by
    have heq : fcoeff2 Ux = fun k => (sc⁻¹ : ℂ) * (Complex.I * (k.1 : ℂ) * fcoeff2 U k) :=
      funext fun k => by
        rw [(fcoeff2_weak_deriv_mul hr₀ hwg hu_l2 hux_l2 huy_l2 hζ_cd hζ_supp hζ_sub k).1]
        dsimp [sc, U]; push_cast; field_simp [hr₀.ne', Real.pi_pos.ne']
    rw [heq]; exact inHs_smul _ (inHs_mul_k1 hU_H2)
  have hUy_H1 : InHs (m + 1) (fcoeff2 Uy) := by
    have heq : fcoeff2 Uy = fun k => (sc⁻¹ : ℂ) * (Complex.I * (k.2 : ℂ) * fcoeff2 U k) :=
      funext fun k => by
        rw [(fcoeff2_weak_deriv_mul hr₀ hwg hu_l2 hux_l2 huy_l2 hζ_cd hζ_supp hζ_sub k).2]
        dsimp [sc, U]; push_cast; field_simp [hr₀.ne', Real.pi_pos.ne']
    rw [heq]; exact inHs_smul _ (inHs_mul_k2 hU_H2)
  exact ⟨⟨U, htU.1, hU_H2, hU_on_r⟩, ⟨Ux, htUx1.1.add htUx2.1, hUx_H1, hUx_on_r⟩, ⟨Uy, htUy1.1.add htUy2.1, hUy_H1, hUy_on_r⟩⟩

end IntReg
end GeoFreeBdy
