import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Frame
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Passage
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Three large-scale patterns and the actual aperture problem

We combine separate high-probability sign patterns without independence,
using a common deterministic allowance. A nonsingular translation of
the field lowers the score only on the outer band among these three
patterns. Pixel oscillation is used at the translated sample, hence the
assumption on the original law suffices.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open Peres.Frame Peres.Frame.Grid

namespace Peres

/-- Horizontal crossing of the central rectangle. -/
def central : Pattern :=
  {C | IsCompact C ∧ IsConnected C ∧
    (∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1/8) ∧
    (∃ z ∈ C, z.re = -1) ∧ (∃ z ∈ C, z.re = 1)}

/-- A separating continuum in a closed round band. -/
def roundBand (z : ℂ) (r R : ℝ) : Pattern :=
  {C | IsCompact C ∧ IsConnected C ∧ C ⊆ closedBall z R \ ball z r ∧
    Separates C (ball z r) (closedBall z R)ᶜ}

def innerBand : Pattern := roundBand (-1) (1/2) (3/4)
def outerBand : Pattern := roundBand 0 (5/2) 3

namespace Macroscopic

variable {C I O : Set ℂ}

theorem central_inside (hc : C ∈ central) : C ⊆ closedBall 0 2 := by
  intro y hy
  obtain ⟨hr, hi⟩ := hc.2.2.1 y hy
  rw [mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im y).trans (by linarith)

theorem inner_inside (hi : I ∈ innerBand) : I ⊆ closedBall 0 2 := by
  intro y hy
  have h₁ : dist y (-1) ≤ 3/4 := mem_closedBall.mp (hi.2.2.1 hy).1
  have h₂ : dist (-1 : ℂ) 0 = 1 := by simp
  exact (dist_triangle y (-1) 0).trans (by linarith)

theorem inside_window (hc : C ∈ central) (hi : I ∈ innerBand) (ho : O ∈ outerBand) :
    C ∪ I ∪ O ⊆ square 0 4 := by
  refine Subset.trans ?_ (disk_subset_square _ _)
  exact union_subset ((union_subset (central_inside hc) (inner_inside hi)).trans
    (closedBall_subset_closedBall (by norm_num)))
    (fun _ hy => closedBall_subset_closedBall (by norm_num : (3:ℝ) ≤ 4) (ho.2.2.1 hy).1)

theorem layout (hc : C ∈ central) (hi : I ∈ innerBand) (ho : O ∈ outerBand) :
    Layout C I O :=
  ⟨hc.2.1.isPreconnected, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hi.2.2.2, ho.2.2.2⟩

variable {E : Type*} {H G : Windows E} {L : ℝ}

/-- The three events refer to the same two fields, with their signs
chosen separately for the different patterns. -/
def simultaneous (H G : Windows E) (L : ℝ) : Set E :=
  display central H G L ∩ display innerBand (-H) G L ∩ display outerBand (-H) G L

/-- Only the unshifted smoothing window enters the finite graph. -/
def unshifted (H : Windows E) (n : ℕ) (ω : E) : ℂ → ℝ := H ω n 0

theorem zero_shift (n : ℕ) : (0 : ℤ) ∈ Residual.shifts n := by
  rw [Residual.shifts, Finset.mem_Icc]
  omega

/-- Effect of a deterministic translation at the unshifted windows. -/
def ShiftAt (H G : Windows E) (L : ℝ) (ω ω' : E) : Prop :=
  ∀ᶠ n in atTop, G ω' n 0 = G ω n 0 ∧
    (∀ y ∈ closedBall (0 : ℂ) 2, H ω' n 0 y = H ω n 0 y) ∧
    (∀ y ∈ closedBall (0 : ℂ) 3 \ ball 0 (5/2),
      H ω' n 0 y = H ω n 0 y - (3*L + 10))

/-- Pointwise mesh requirement at the given field sample. -/
def MeshAt (H : Windows E) (ω : E) : Prop :=
  ∀ᶠ n in atTop, (grid (resolution n)).Oscillation (square 0 4) (H ω n 0) (1/2)

theorem mesh_of_gradient {ω : E} (hf : GradientBound (fun n => H ω n 0)) : MeshAt H ω :=
  hf.oscillation Subset.rfl (by norm_num)

/-- The three sign patterns transfer pointwise. Their onsets need not
agree before taking the finite intersection of eventual statements. -/
theorem shifted_good {ω ω' : E} (hω : ω ∈ simultaneous H G L)
    (hshift : ShiftAt H G L ω ω') (hh : MeshAt H ω') (hg : MeshAt G ω') :
    ω' ∈ goodSamples (unshifted H) (unshifted G) L := by
  obtain ⟨⟨⟨C, hc, hcross⟩, ⟨I, hi, hinner⟩⟩, ⟨O, ho, houter⟩⟩ := hω
  have hw := inside_window hc hi ho
  refine ⟨C, I, O, layout hc hi ho, ?_, ?_, ?_⟩
  · filter_upwards [hcross, hinner, houter, hshift] with n hC hI hO hs
    obtain ⟨eg, ec, eo⟩ := hs
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      change |G ω' n 0 y| - L ≤ H ω' n 0 y
      rw [eg, ec y (central_inside hc hy)]
      exact hC 0 (zero_shift n) y hy
    · intro y hy
      change |G ω' n 0 y| - L ≤ -H ω' n 0 y
      rw [eg, ec y (inner_inside hi hy)]
      exact hI 0 (zero_shift n) y hy
    · intro y hy
      change |G ω' n 0 y| - L + (3*L + 10) ≤ -H ω' n 0 y
      rw [eg, eo y (ho.2.2.1 hy)]
      have h : |G ω n 0 y| - L ≤ -H ω n 0 y := hO 0 (zero_shift n) y hy
      linarith
  · filter_upwards [hh] with n hn
    exact fun i y hy hy' => hn i y hy (hw hy')
  · filter_upwards [hg] with n hn
    exact fun i y hy hy' => hn i y hy (hw hy')

variable [MeasurableSpace E] {π : Measure E}

/-- The Cameron–Martin input. Absolute continuity in this one direction
is enough. No choice of a translated sample depending on a witness is
made. -/
def OuterShifts (π : Measure E) (H G : Windows E) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∃ T : E → E, Measurable T ∧ π.map T ≪ π ∧
    ∀ᵐ ω ∂π, ShiftAt H G L ω (T ω)

/-- The loss in each of three separate applications can be taken below
one quarter. Increasing the common allowance only improves each event. -/
theorem simultaneous_pos [IsProbabilityMeasure π]
    (hc : FrequentPattern π central H G)
    (hi : FrequentPattern π innerBand (-H) G)
    (ho : FrequentPattern π outerBand (-H) G) :
    ∃ L : ℝ, 0 ≤ L ∧ 0 < π (simultaneous H G L) := by
  obtain ⟨a, ha, hca⟩ := hc (1/4) (by norm_num)
  obtain ⟨b, hb, hib⟩ := hi (1/4) (by norm_num)
  obtain ⟨c, hc', hoc⟩ := ho (1/4) (by norm_num)
  let L := a + b + c
  have h₁ : π.real (display central H G L)ᶜ < 1/4 :=
    (measureReal_mono (compl_subset_compl.mpr
      (display_mono (show a ≤ L by unfold L; linarith)))).trans_lt hca
  have h₂ : π.real (display innerBand (-H) G L)ᶜ < 1/4 :=
    (measureReal_mono (compl_subset_compl.mpr
      (display_mono (show b ≤ L by unfold L; linarith)))).trans_lt hib
  have h₃ : π.real (display outerBand (-H) G L)ᶜ < 1/4 :=
    (measureReal_mono (compl_subset_compl.mpr
      (display_mono (show c ≤ L by unfold L; linarith)))).trans_lt hoc
  have hbad : π.real (simultaneous H G L)ᶜ < 3/4 := by
    rw [simultaneous, compl_inter, compl_inter]
    refine (measureReal_union_le _ _).trans_lt ?_
    linarith [measureReal_union_le (μ := π) (display central H G L)ᶜ
      (display innerBand (-H) G L)ᶜ]
  refine ⟨L, by unfold L; linarith, pos_iff_ne_zero.mpr ?_⟩
  intro hzero
  have hreal : π.real (simultaneous H G L) = 0 := by rw [Measure.real_def, hzero]; simp
  have hall := measureReal_union_le (μ := π) (simultaneous H G L) (simultaneous H G L)ᶜ
  rw [union_compl_self, probReal_univ] at hall
  linarith

/-- Transfer positivity through the translation using null preimages.
No measurable selection of the witnessing continua is needed. -/
theorem positive_good [IsProbabilityMeasure π]
    (hc : FrequentPattern π central H G)
    (hi : FrequentPattern π innerBand (-H) G)
    (ho : FrequentPattern π outerBand (-H) G)
    (hshift : OuterShifts π H G)
    (hh : ∀ᵐ ω ∂π, MeshAt H ω) (hg : ∀ᵐ ω ∂π, MeshAt G ω) :
    ∃ L : ℝ, 0 ≤ L ∧ 0 < π (goodSamples (unshifted H) (unshifted G) L) := by
  obtain ⟨L, hL, hpos⟩ := simultaneous_pos hc hi ho
  obtain ⟨T, hTm, hTac, hTe⟩ := hshift L hL
  have hT : QuasiMeasurePreserving T π π := ⟨hTm.aemeasurable, hTac⟩
  have hpre : simultaneous H G L ≤ᵐ[π]
      T ⁻¹' goodSamples (unshifted H) (unshifted G) L := by
    filter_upwards [hTe, hT.ae hh, hT.ae hg] with ω hs hh' hg'
    exact fun hω => shifted_good (H := H) (G := G) (ω' := T ω) hω hs hh' hg'
  have hp := hpos.trans_le (measure_mono_ae hpre)
  exact ⟨L, hL, pos_iff_ne_zero.mpr fun hzero => hp.ne' (hT.preimage_null hzero)⟩

end Macroscopic

/-- From three instances of the simultaneous pattern result to the
finite-grid hypothesis used by the aperture law and its marked limit. -/
theorem large_scale_localization {E : Type*} [MeasurableSpace E] {π : Measure E}
    [IsProbabilityMeasure π] {H G : Windows E}
    (hc : FrequentPattern π central H G)
    (hi : FrequentPattern π innerBand (-H) G)
    (ho : FrequentPattern π outerBand (-H) G)
    (hshift : Macroscopic.OuterShifts π H G)
    (hh : ∀ᵐ ω ∂π, Macroscopic.MeshAt H ω) (hg : ∀ᵐ ω ∂π, Macroscopic.MeshAt G ω) :
    ∃ (L : ℝ) (S : Set E), 0 ≤ L ∧ 0 < π S ∧ ∀ᵐ ω ∂π, ω ∈ S →
      ∀ᶠ n in atTop, (paths n).frameBounds
        (H ω n 0 ∘ (grid (resolution n)).center)
        (G ω n 0 ∘ (grid (resolution n)).center) (coreVertices n) L := by
  obtain ⟨L, hL, hpos⟩ := Macroscopic.positive_good hc hi ho hshift hh hg
  exact ⟨L, _, hL, hpos, Eventually.of_forall (fun _ => frameBounds_of_good)⟩

namespace Macroscopic

/-! ## A smooth radial direction for the translation -/

def innerCutoff : ContDiffBump (0 : ℂ) := ⟨17/8, 19/8, by norm_num, by norm_num⟩
def outerCutoff : ContDiffBump (0 : ℂ) := ⟨25/8, 7/2, by norm_num, by norm_num⟩

/-- A single smooth function covers all three patterns. The gaps between
its plateaus absorb the support of the mollifiers. -/
def cutoff (z : ℂ) : ℝ := outerCutoff z * (1 - innerCutoff z)

open scoped ContDiff in
theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  outerCutoff.contDiff.mul (contDiff_const.sub innerCutoff.contDiff)

theorem cutoff_nonneg (z : ℂ) : 0 ≤ cutoff z :=
  mul_nonneg outerCutoff.nonneg (sub_nonneg.mpr innerCutoff.le_one)

theorem cutoff_support : tsupport cutoff ⊆ closedBall 0 (7/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra h
  have hzero : outerCutoff z = 0 :=
    outerCutoff.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr h)).le
  exact hz (by simp [cutoff, hzero])

theorem cutoff_compact : HasCompactSupport cutoff :=
  (isCompact_closedBall (0 : ℂ) (7/2)).of_isClosed_subset (isClosed_tsupport _) cutoff_support

theorem cutoff_inside {y z : ℂ} (hy : y ∈ closedBall 0 2) (hz : z ∈ closedBall y (1/8)) :
    cutoff z = 0 := by
  have h : dist z 0 ≤ 17/8 :=
    (dist_triangle z y 0).trans (by linarith [mem_closedBall.mp hy, mem_closedBall.mp hz])
  have hone := innerCutoff.one_of_mem_closedBall (mem_closedBall.mpr h)
  simp [cutoff, hone]

theorem cutoff_band {y z : ℂ} (hy : y ∈ closedBall 0 3 \ ball 0 (5/2))
    (hz : z ∈ closedBall y (1/8)) : cutoff z = 1 := by
  have h₁ : 5/2 ≤ dist y 0 := not_lt.mp (mt mem_ball.mpr hy.2)
  have h₂ : dist y z ≤ 1/8 := by rw [dist_comm]; exact mem_closedBall.mp hz
  have h₃ : 19/8 ≤ dist z 0 := by linarith [dist_triangle y z 0]
  have h₄ : dist z 0 ≤ 25/8 :=
    (dist_triangle z y 0).trans (by linarith [mem_closedBall.mp hy.1, mem_closedBall.mp hz])
  have hzero := innerCutoff.zero_of_le_dist h₃
  have hone := outerCutoff.one_of_mem_closedBall (mem_closedBall.mpr h₄)
  simp [cutoff, hone, hzero]

variable {φ : ℂ → ℝ} {M : ℝ}

/-- Direct action of the averaged mollifier on a deterministic function. -/
def smoothValue (φ f : ℂ → ℝ) (n : ℕ) (y : ℂ) : ℝ :=
  Residual.smoothed (fun r y (_ : Unit) => ∫ z, Residual.scaled φ y r z * f z) n 0 y ()

theorem convolution_flat (hm : Residual.Mollifier φ M)
    {y : ℂ} {r c : ℝ} {f : ℂ → ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall y r, f z = c) :
    (∫ z, Residual.scaled φ y r z * f z) = c := by
  have he : (fun z => Residual.scaled φ y r z * f z) =
      (fun z => Residual.scaled φ y r z * c) := by
    funext z
    by_cases hz : φ (r⁻¹ • (y - z)) = 0
    · simp only [Residual.scaled, hz, zero_div, zero_mul]
    have hdist := hm.support _ hz
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr,
      mul_one, norm_sub_rev] at hdist
    rw [hf z (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hdist))]
  rw [he, integral_mul_const, hm.scaled_mass hr, one_mul]

/-- Every radius in the averaging window eventually fits inside the
plateau. The onset is uniform in the position of the plateau. -/
theorem eventually_flat (hm : Residual.Mollifier φ M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (f : ℂ → ℝ) (y : ℂ) (c : ℝ),
      (∀ z ∈ closedBall y δ, f z = c) → smoothValue φ f n y = c := by
  filter_upwards [Residual.firstRadius_small hδ, eventually_gt_atTop 0] with n hn hn'
  intro f y c hflat
  have hr : 0 < Residual.firstRadius n 0 := by unfold Residual.firstRadius; positivity
  have hsmall : Residual.firstRadius n 0 ≤ δ := by linarith [hn 0 (zero_shift n)]
  have hk (i : ℕ) :
      (∫ z, Residual.scaled φ y (Residual.firstRadius n 0 * (1/2)^i) z * f z) = c := by
    apply convolution_flat hm (by positivity)
    have hle : Residual.firstRadius n 0 * (1/2)^i ≤ δ :=
      (mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hsmall
    exact fun z hz => hflat z (closedBall_subset_closedBall hle hz)
  simp only [smoothValue, Residual.smoothed, hk, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n : ℝ) ≠ 0)]

variable {E : Type*} {H G : Windows E}

/-- The derivative cost of averaging the raw regularizations is bounded
by the worst cost among the radii. This is the hypothesis used for
both large-scale localization and fixed-center exclusion. -/
theorem gradient_of_raw {ψ : ℝ → ℂ → E → ℝ} {ω : E}
    (hψ : Residual.GradientBound ψ 8 ω) :
    GradientBound (fun n z => Residual.smoothed ψ n 0 z ω) := by
  obtain ⟨B, hB, hb⟩ := hψ
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn z hz
  have hz' : ‖z‖ ≤ ((8:ℕ) : ℝ) + 2 := by
    simp only [mem_square, Complex.zero_re, Complex.zero_im, sub_zero] at hz
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num; linarith [hz.1, hz.2])
  let r (i : ℕ) := Residual.firstRadius n 0 * (1/2 : ℝ)^i
  let f (i : ℕ) (x : ℂ) := ψ (r i) x ω
  have he (i : ℕ) : DifferentiableAt ℝ (f i) z ∧ ‖fderiv ℝ (f i) z‖ ≤ B / (r i)^4 := by
    apply hb (r i) _ _ z hz'
    · unfold r Residual.firstRadius
      positivity
    · unfold r
      rw [Residual.firstRadius, ← pow_add]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsum := HasFDerivAt.fun_sum (A := f) (u := Finset.range n)
    (A' := fun i => fderiv ℝ (f i) z) (fun i _ => (he i).1.hasFDerivAt)
  have hd : HasFDerivAt (fun x => Residual.smoothed ψ n 0 x ω)
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (f i) z) z :=
    hsum.const_mul _
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  have hi (i : ℕ) (hi : i ∈ Finset.range n) : ‖fderiv ℝ (f i) z‖ ≤ B * 2^(9*n) :=
    (he i).2.trans (Residual.gradient_cost (zero_shift n) (Finset.mem_range.mp hi) hB)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum hi)) (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

/-- The mesh radius used in the residual interpolation estimate dominates
the center-to-point distance in a grid pixel. -/
theorem step_le_meshError (n : ℕ) : step (resolution n) ≤ Residual.meshError n := by
  have h : step (resolution n) = (1/2 : ℝ)^(12*n) := by
    simp only [step, resolution, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  rw [Residual.meshError, h]
  linarith [show 0 < (1/2 : ℝ)^(12*n) by positivity]

/-- The per-radius derivative bound also suffices for the actual
regularized windows, via the residual module's averaging estimate. -/
theorem mesh_of_raw {ψ : ℝ → ℂ → E → ℝ} {ω : E}
    (hψ : Residual.GradientBound ψ 8 ω)
    (he : ∀ᶠ n in atTop, ∀ y ∈ square 0 4, H ω n 0 y = Residual.smoothed ψ n 0 y ω) :
    MeshAt H ω := by
  obtain ⟨B, hB, hb⟩ := hψ
  filter_upwards [he, eventually_gt_atTop 0,
    (Residual.interpolation_decay B).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with n hn hn' hdec
  intro v y hyv hy
  have hv := in_window (resolution_pos n) v
  have hv' : ‖(grid (resolution n)).center v‖ ≤ ((8:ℕ) : ℝ) := by
    simp only [mem_square, Complex.zero_re, Complex.zero_im, sub_zero] at hv
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num; linarith [hv.1, hv.2])
  have hdist : ‖y - (grid (resolution n)).center v‖ ≤ Residual.meshError n := by
    rw [← dist_eq_norm, dist_comm]
    exact (dist_le_step v hyv).trans (step_le_meshError n)
  rw [hn _ hv, hn _ hy]
  exact (Residual.interpolation_error hB hb hn' (zero_shift n) hv' hdist).trans hdec.le

variable [MeasurableSpace E] {π : Measure E}

/-- It is enough to translate the first field in one fixed smooth
direction. This statement uses the actual smoothed response, with
no pointwise plateau hypothesis on the random fields. -/
theorem outerShifts_of_cutoff (hm : Residual.Mollifier φ M)
    (ht : ∀ c : ℝ, ∃ T : E → E, Measurable T ∧ π.map T ≪ π ∧
      ∀ᵐ ω ∂π, ∀ᶠ n in atTop, G (T ω) n 0 = G ω n 0 ∧
        ∀ y ∈ closedBall (0 : ℂ) 3,
          H (T ω) n 0 y = H ω n 0 y - c * smoothValue φ cutoff n y) :
    OuterShifts π H G := by
  intro L _
  obtain ⟨T, hTm, hTac, hTe⟩ := ht (3*L + 10)
  refine ⟨T, hTm, hTac, ?_⟩
  filter_upwards [hTe] with ω hω
  filter_upwards [hω, eventually_flat hm (by norm_num : (0:ℝ) < 1/8)] with n hn hflat
  refine ⟨hn.1, ?_, ?_⟩
  · intro y hy
    rw [hn.2 y (closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 3) hy),
      hflat cutoff y 0 (fun _ => cutoff_inside hy), mul_zero, sub_zero]
  · intro y hy
    rw [hn.2 y hy.1, hflat cutoff y 1 (fun _ => cutoff_band hy), mul_one]

section Gaussian

open ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- For Gaussian regularizations, a single linear observation with
the smoothed cutoff as its covariance profile suffices for the shift.
This uses the one-coordinate quasi-invariance calculation. -/
theorem gaussian_outerShifts (μ : Measure X) [IsGaussian μ]
    (A : ℕ → ℤ → ℂ → X →L[ℝ] ℝ) (D : X →L[ℝ] ℝ)
    (hm : Residual.Mollifier φ M)
    (hcov : ∀ᶠ n in atTop, ∀ y ∈ closedBall (0 : ℂ) 3,
      cov[⇑(A n 0 y), ⇑D; μ] = smoothValue φ cutoff n y) :
    OuterShifts (μ.prod μ) (fun p n t y => A n t y p.1) (fun p n t y => A n t y p.2) := by
  have hf := eventually_flat hm (by norm_num : (0:ℝ) < 1/8)
  have hC : ∀ᶠ n in atTop, ∀ y ∈ closedBall (0 : ℂ) 2,
      cov[⇑(A n 0 y), ⇑D; μ] = 0 := by
    filter_upwards [hcov, hf] with n hn hflat y hy
    exact (hn y (closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 3) hy)).trans
      (hflat cutoff y 0 (fun _ => cutoff_inside hy))
  have hO : ∀ᶠ n in atTop, ∀ y ∈ closedBall (0 : ℂ) 3 \ ball 0 (5/2),
      cov[⇑(A n 0 y), ⇑D; μ] = 1 := by
    filter_upwards [hcov, hf] with n hn hflat y hy
    exact (hn y hy.1).trans (hflat cutoff y 1 (fun _ => cutoff_band hy))
  exact fun L _ => gaussian_observation_shift_of_covariance μ D
    (fun n y => A n 0 y) hC hO (3*L+10)

end Gaussian

end Macroscopic
end Peres
end
