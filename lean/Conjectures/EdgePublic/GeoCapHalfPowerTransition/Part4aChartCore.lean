import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aDivAndSpec

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal
open MeasureTheory Set Filter

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv

/-! ## Section 1 (Core): Radial Equal-Area Chart and Inverse on S_R^d -/

/-! ### 1.1 Entire series cosSq and sincSq -/

private noncomputable def cosSqCoeff (n : ℕ) : ℝ := (-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)
private noncomputable def sincSqCoeff (n : ℕ) : ℝ := (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)

noncomputable def cosSq (t : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * t ^ n / ((2 * n).factorial : ℝ)

noncomputable def sincSq (t : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * t ^ n / ((2 * n + 1).factorial : ℝ)

private lemma cosSq_eq_ofScalarsSum :
    cosSq = FormalMultilinearSeries.ofScalarsSum (E := ℝ) cosSqCoeff :=
  funext fun t => by
    rw [cosSq, FormalMultilinearSeries.ofScalars_sum_eq]
    refine tsum_congr fun n => ?_; simp only [cosSqCoeff, smul_eq_mul]; ring

private lemma sincSq_eq_ofScalarsSum :
    sincSq = FormalMultilinearSeries.ofScalarsSum (E := ℝ) sincSqCoeff :=
  funext fun t => by
    rw [sincSq, FormalMultilinearSeries.ofScalars_sum_eq]
    refine tsum_congr fun n => ?_; simp only [sincSqCoeff, smul_eq_mul]; ring

private lemma contDiff_ofScalarsSum_of_le_inv_fact {c : ℕ → ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ (n.factorial : ℝ)⁻¹) :
    ContDiff ℝ ∞ (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) := by
  have hrad : (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r =>
      Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (hc n) (by positivity))
        (Real.summable_pow_div_factorial (r : ℝ))
  have han := (FormalMultilinearSeries.ofScalars ℝ c).analyticOnNhd
  rw [hrad, Metric.eball_top] at han
  exact han.contDiff

lemma contDiff_cosSq : ContDiff ℝ ∞ cosSq := by
  rw [cosSq_eq_ofScalarsSum]
  refine contDiff_ofScalarsSum_of_le_inv_fact fun n => ?_
  simp only [cosSqCoeff, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, one_div]
  exact inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Nat.cast_le.mpr (Nat.factorial_le (by omega)))

lemma contDiff_sincSq : ContDiff ℝ ∞ sincSq := by
  rw [sincSq_eq_ofScalarsSum]
  refine contDiff_ofScalarsSum_of_le_inv_fact fun n => ?_
  simp only [sincSqCoeff, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, one_div]
  exact inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Nat.cast_le.mpr (Nat.factorial_le (by omega)))

lemma cosSq_zero : cosSq 0 = 1 := by
  rw [cosSq_eq_ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_zero]; simp [cosSqCoeff]

lemma sincSq_zero : sincSq 0 = 1 := by
  rw [sincSq_eq_ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_zero]; simp [sincSqCoeff]

lemma cosSq_sq (r : ℝ) : cosSq (r ^ 2) = Real.cos r := by
  rw [Real.cos_eq_tsum]; exact tsum_congr fun n => by rw [← pow_mul]

lemma mul_sincSq_sq (r : ℝ) : r * sincSq (r ^ 2) = Real.sin r := by
  rw [Real.sin_eq_tsum, sincSq, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [← pow_mul, pow_succ]; ring

lemma cosSq_sq_add_mul_sincSq_sq {t : ℝ} (ht : 0 ≤ t) :
    (cosSq t) ^ 2 + t * (sincSq t) ^ 2 = 1 := by
  set r : ℝ := Real.sqrt t
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht
  rw [← hr2, cosSq_sq, show r ^ 2 * (sincSq (r ^ 2)) ^ 2 = (Real.sin r) ^ 2 by
    rw [← mul_pow, mul_sincSq_sq]]
  exact Real.cos_sq_add_sin_sq r

/-! ### 1.2 Area factor eaH, radial map eaPsi, local inverse eaPhi, and 1D chart functions -/

noncomputable def eaH (d : ℕ) (t : ℝ) : ℝ :=
  (d : ℝ) * ∫ s in (0 : ℝ)..1, (sincSq (t * s ^ 2)) ^ (d - 1) * s ^ (d - 1)

private lemma eaH_contDiff (d : ℕ) : ContDiff ℝ ∞ (eaH d) :=
  contDiff_const.mul <| ContDiff.parametric_intervalIntegral (n := ⊤) <|
    ((contDiff_sincSq.comp (contDiff_fst.mul (contDiff_snd.pow 2))).pow (d - 1)).mul
      (contDiff_snd.pow (d - 1))

private lemma eaH_zero {d : ℕ} (hd : 1 ≤ d) : eaH d 0 = 1 := by
  simp only [eaH, zero_mul, sincSq_zero, one_pow, one_mul, integral_pow,
    Nat.sub_add_cancel hd, zero_pow (by omega : d ≠ 0), sub_zero]
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hd]
  field_simp [show (d : ℝ) ≠ 0 by positivity]

private lemma pow_mul_eaH_sq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    r ^ d * eaH d (r ^ 2) = (d : ℝ) * ∫ v in (0 : ℝ)..r, (Real.sin v) ^ (d - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [zero_pow (by omega : d ≠ 0)]
  · have hcomp := intervalIntegral.integral_comp_mul_left (f := fun v => (Real.sin v) ^ (d - 1))
      (a := (0 : ℝ)) (b := 1) hr_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hstep : ∫ v in (0 : ℝ)..r, (Real.sin v) ^ (d - 1) =
        r * ∫ s in (0 : ℝ)..1, (Real.sin (r * s)) ^ (d - 1) := by
      rw [hcomp]; field_simp [hr_pos.ne']
    have hint : (∫ s in (0 : ℝ)..1, (Real.sin (r * s)) ^ (d - 1)) =
        r ^ (d - 1) * ∫ s in (0 : ℝ)..1, (sincSq (r ^ 2 * s ^ 2)) ^ (d - 1) * s ^ (d - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← mul_sincSq_sq (r * s), mul_pow, mul_pow, mul_pow]; ring
    have hrpow : r * r ^ (d - 1) = r ^ d := by
      conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    set I : ℝ := ∫ s in (0 : ℝ)..1, (sincSq (r ^ 2 * s ^ 2)) ^ (d - 1) * s ^ (d - 1)
    rw [hstep, hint, eaH]
    calc r ^ d * ((d : ℝ) * I) = (d : ℝ) * ((r * r ^ (d - 1)) * I) := by rw [hrpow]; ring
      _ = (d : ℝ) * (r * (r ^ (d - 1) * I)) := by ring

noncomputable def eaPsi (d : ℕ) (t : ℝ) : ℝ :=
  t * (eaH d t) ^ ((2 : ℝ) / (d : ℝ))

private lemma eaPsi_zero (d : ℕ) : eaPsi d 0 = 0 := by simp [eaPsi]

private lemma eaPsi_contDiffAt_of_pos {d : ℕ} {t : ℝ} (ht : 0 < eaH d t) :
    ContDiffAt ℝ ∞ (eaPsi d) t :=
  contDiffAt_id.mul ((Real.contDiffAt_rpow_const_of_ne ht.ne').comp t (eaH_contDiff d).contDiffAt)

private lemma hasStrictDerivAt_id_mul_of_contDiffAt {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hg0 : g 0 = 1) : HasStrictDerivAt (fun t => t * g t) 1 0 := by
  have hsd : HasStrictDerivAt g (deriv g 0) 0 := by
    simpa using (hg.hasStrictFDerivAt ((hg.differentiableAt (by simp)).hasDerivAt.hasFDerivAt)
      (by simp)).hasStrictDerivAt
  have hmul : HasStrictDerivAt (fun t => t * g t) (1 * g 0 + 0 * deriv g 0) 0 :=
    (hasStrictDerivAt_id (0 : ℝ)).mul hsd
  rwa [hg0, mul_one, zero_mul, add_zero] at hmul

private lemma eaPsi_hasStrictDerivAt {d : ℕ} (hd : 1 ≤ d) :
    HasStrictDerivAt (eaPsi d) 1 0 := by
  have h0 : 0 < eaH d 0 := by rw [eaH_zero hd]; norm_num
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ => (eaH d t) ^ ((2 : ℝ) / (d : ℝ))) 0 :=
    (Real.contDiffAt_rpow_const_of_ne h0.ne').comp 0 (eaH_contDiff d).contDiffAt
  exact hasStrictDerivAt_id_mul_of_contDiffAt hg (by rw [eaH_zero hd, Real.one_rpow])

private lemma local_inv_smooth_of_hasStrictDerivAt_one {f : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf0 : f 0 = 0) (hf_cd : ∀ t ∈ Set.Ioo (-r₀) r₀, ContDiffAt ℝ ∞ f t)
    (hstrict : HasStrictDerivAt f 1 0) :
    let e := (hstrict.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph f
    e.symm 0 = 0 ∧ deriv e.symm 0 = 1 ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧
        ContDiffOn ℝ ∞ e.symm (Set.Ioo (-r) r) ∧
        (∀ y ∈ Set.Ioo (-r) r, f (e.symm y) = y) ∧
        (∀ x ∈ Set.Ioo (-r) r, e.symm (f x) = x) ∧
        (∀ y ∈ Set.Ioo (-r) r, 1 / 2 < deriv e.symm y ∧ deriv e.symm y < 2) := by
  intro e
  have hfe := hstrict.hasStrictFDerivAt_equiv one_ne_zero
  have h0s : (0 : ℝ) ∈ e.source := hfe.mem_toOpenPartialHomeomorph_source
  have h0t : (0 : ℝ) ∈ e.target := by
    have h := hfe.image_mem_toOpenPartialHomeomorph_target
    simpa [e, hf0] using h
  have hsymm0 : e.symm 0 = 0 := by simpa [e, hf0] using e.left_inv h0s
  have hdsymm0 : deriv e.symm 0 = 1 := by
    have h := HasStrictDerivAt.to_localInverse (hf := hstrict) (hf' := one_ne_zero)
    simpa [hf0, HasStrictDerivAt.localInverse, HasStrictFDerivAt.localInverse, e] using h.hasDerivAt.deriv
  have hf_cd1 : ContDiffOn ℝ 1 f (Set.Ioo (-r₀) r₀) :=
    fun t ht => ((hf_cd t ht).contDiffWithinAt).of_le (by simp)
  have hderiv_f_cont : ContinuousOn (deriv f) (Set.Ioo (-r₀) r₀) :=
    (hf_cd1.deriv_of_isOpen isOpen_Ioo (m := 0) (by simp)).continuousOn
  have hcont_symm : ContinuousAt e.symm 0 := e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds h0t)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hrev_right : ∀ᶠ y in 𝓝 (0 : ℝ), f (e.symm y) = y := by
    have h := hfe.eventually_right_inverse
    simpa [hf0, HasStrictFDerivAt.localInverse, e] using h
  have hrev_left : ∀ᶠ x in 𝓝 (0 : ℝ), e.symm (f x) = x := by
    simpa [HasStrictFDerivAt.localInverse, e] using hfe.eventually_left_inverse
  have hrev_t : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ e.target := e.open_target.mem_nhds h0t
  have hev_all :=
    hrev_left.and
    (hrev_right.and
    (hrev_t.and
    ((hcont_symm.eventually (isOpen_Ioo.mem_nhds (by rwa [hsymm0]))).and
    (((hderiv_f_cont.continuousAt (isOpen_Ioo.mem_nhds (by rwa [hsymm0]))).comp hcont_symm).eventually
      (isOpen_Ioo.mem_nhds (by rw [hsymm0, hstrict.hasDerivAt.deriv]; norm_num :
        deriv f (e.symm 0) ∈ Set.Ioo (1 / 2 : ℝ) 2))))))
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.eventually_nhds_iff.mp hev_all
  set r : ℝ := min (r1 / 2) r₀
  have hmem_ball : ∀ y ∈ Set.Ioo (-r) r, dist y 0 < r1 := fun y hy => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    have : r ≤ r1 / 2 := min_le_left _ _
    constructor <;> linarith [hy.1, hy.2]
  have hcd_symm : ContDiffOn ℝ ∞ e.symm (Set.Ioo (-r) r) := fun y hy => by
    obtain ⟨_, _, hyt, hys, hdf⟩ := hr1 (hmem_ball y hy)
    dsimp only [Function.comp_apply] at hdf
    have hcd_f : ContDiffAt ℝ ∞ e (e.symm y) := hf_cd (e.symm y) hys
    have hne : deriv e (e.symm y) ≠ 0 := by change deriv f (e.symm y) ≠ 0; linarith [hdf.1]
    exact (e.contDiffAt_symm_deriv hne hyt
      ((hcd_f.differentiableAt (by simp)).hasDerivAt) hcd_f).contDiffWithinAt
  refine ⟨hsymm0, hdsymm0, r, lt_min (by positivity) hr₀, min_le_right _ _, hcd_symm,
    fun y hy => (hr1 (hmem_ball y hy)).2.1, fun x hx => (hr1 (hmem_ball x hx)).1, fun y hy => ?_⟩
  obtain ⟨_, _, _, hys, hdf⟩ := hr1 (hmem_ball y hy)
  dsimp only [Function.comp_apply] at hdf
  have hda_f : HasDerivAt f (deriv f (e.symm y)) (e.symm y) :=
    ((hf_cd (e.symm y) hys).differentiableAt (by simp)).hasDerivAt
  have hda_s : HasDerivAt e.symm (deriv e.symm y) y :=
    ((hcd_symm.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
  have hprod : deriv f (e.symm y) * deriv e.symm y = 1 :=
    (hda_f.comp y hda_s).unique ((hasDerivAt_id y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz => (hr1 (hmem_ball z hz)).2.1))
  rw [eq_inv_of_mul_eq_one_right hprod]
  exact ⟨by rw [one_div]; exact inv_strictAnti₀ (by linarith [hdf.1]) hdf.2,
    by rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) hdf.1⟩

noncomputable def eaPhi (d : ℕ) : ℝ → ℝ :=
  if hd : 2 ≤ d then
    (((eaPsi_hasStrictDerivAt (by omega : 1 ≤ d)).hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph
      (eaPsi d)).symm
  else id

noncomputable def q_ea (d : ℕ) (τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, deriv (eaPhi d) (s * τ)

noncomputable def α_ea (d : ℕ) (τ : ℝ) : ℝ := cosSq (eaPhi d τ)

noncomputable def β_ea (d : ℕ) (τ : ℝ) : ℝ := sincSq (eaPhi d τ) * Real.sqrt (q_ea d τ)

private noncomputable def eaRho (d : ℕ) (τ : ℝ) : ℝ := τ * (β_ea d τ) ^ 2

private structure EaPhiData (d : ℕ) (r : ℝ) : Prop where
  phi0 : eaPhi d 0 = 0
  dphi0 : deriv (eaPhi d) 0 = 1
  r_pos : 0 < r
  r_le : r ≤ 1 / 4
  phi_cd : ContDiffOn ℝ ∞ (eaPhi d) (Set.Ioo (-r) r)
  q_cd : ContDiffOn ℝ ∞ (q_ea d) (Set.Ioo (-r) r)
  α_cd : ContDiffOn ℝ ∞ (α_ea d) (Set.Ioo (-r) r)
  β_cd : ContDiffOn ℝ ∞ (β_ea d) (Set.Ioo (-r) r)
  psi_phi : ∀ τ ∈ Set.Ioo (-r) r, eaPsi d (eaPhi d τ) = τ
  dphi_bd : ∀ τ ∈ Set.Ioo (-r) r, 1 / 2 < deriv (eaPhi d) τ ∧ deriv (eaPhi d) τ < 2
  q_ge : ∀ τ ∈ Set.Ioo (-r) r, 1 / 2 ≤ q_ea d τ
  q_mul : ∀ τ ∈ Set.Ioo (-r) r, τ * q_ea d τ = eaPhi d τ
  phi_lt1 : ∀ τ ∈ Set.Ioo (-r) r, |eaPhi d τ| < 1
  H_pos : ∀ τ ∈ Set.Ioo (-r) r, 0 < eaH d (eaPhi d τ)
  β_ge : ∀ τ ∈ Set.Ioo (-r) r, 1 / 2 ≤ β_ea d τ
  α_pos : ∀ τ ∈ Set.Ioo (-r) r, 0 < α_ea d τ

private lemma exists_eaPhi_nhds (d : ℕ) (hd : 2 ≤ d) : ∃ r, EaPhiData d r := by
  have hd1 : 1 ≤ d := by omega
  have hH_pos0 : 0 < eaH d 0 := by rw [eaH_zero hd1]; norm_num
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.eventually_nhds_iff.mp
    ((eaH_contDiff d).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hH_pos0)))
  have hpsi_cd : ∀ t ∈ Set.Ioo (-r0) r0, ContDiffAt ℝ ∞ (eaPsi d) t := fun t ht =>
    eaPsi_contDiffAt_of_pos (hr0 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht))
  have hloc := local_inv_smooth_of_hasStrictDerivAt_one hr0_pos (eaPsi_zero d) hpsi_cd
    (eaPsi_hasStrictDerivAt hd1)
  dsimp only at hloc
  have hphi_eq : eaPhi d =
      (((eaPsi_hasStrictDerivAt hd1).hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph
        (eaPsi d)).symm := by simp [eaPhi, hd]
  rw [← hphi_eq] at hloc
  obtain ⟨hphi0, hdphi0, r1, hr1_pos, _, hphi_cd, hphi_rinv, _, hphi_deriv⟩ := hloc
  have hderiv_cd : ContDiffOn ℝ ∞ (deriv (eaPhi d)) (Set.Ioo (-r1) r1) :=
    hphi_cd.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have hq_cd : ContDiffOn ℝ ∞ (q_ea d) (Set.Ioo (-r1) r1) :=
    ContDiffOn.parametric_intervalIntegral (n := ⊤) isOpen_Ioo <|
      hderiv_cd.comp (contDiffOn_snd.mul contDiffOn_fst) fun ⟨τ, s⟩ ⟨hτ, hs⟩ => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        constructor <;> nlinarith [hτ.1, hτ.2, hs.1, hs.2]
  have hq_ge : ∀ τ ∈ Set.Ioo (-r1) r1, 1 / 2 ≤ q_ea d τ := fun τ hτ => by
    have hcont : ContinuousOn (fun s : ℝ => deriv (eaPhi d) (s * τ)) (Set.Icc 0 1) :=
      hderiv_cd.continuousOn.comp (continuousOn_id.mul continuousOn_const) fun s hs => by
        constructor <;> nlinarith [hτ.1, hτ.2, hs.1, hs.2]
    have hle : ∫ _s in (0 : ℝ)..1, (1 / 2 : ℝ) ≤ ∫ s in (0 : ℝ)..1, deriv (eaPhi d) (s * τ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (continuousOn_const.intervalIntegrable_of_Icc (by norm_num))
        (hcont.intervalIntegrable_of_Icc (by norm_num)) fun s hs =>
        (hphi_deriv (s * τ) (by constructor <;> nlinarith [hτ.1, hτ.2, hs.1, hs.2])).1.le
    simpa [q_ea] using hle
  have hq_mul : ∀ τ ∈ Set.Ioo (-r1) r1, τ * q_ea d τ = eaPhi d τ := fun τ hτ => by
    have hftc : ∫ s in (0 : ℝ)..1, deriv (eaPhi d) (s * τ) * τ = eaPhi d (1 * τ) - eaPhi d (0 * τ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => eaPhi d (s * τ)) (fun s hs => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        have hmem : s * τ ∈ Set.Ioo (-r1) r1 := by constructor <;> nlinarith [hτ.1, hτ.2, hs.1, hs.2]
        exact (((hphi_cd.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt
          (by simp)).hasDerivAt).comp s (by simpa using (hasDerivAt_id s).mul_const τ))
        (((hderiv_cd.continuousOn.comp (continuousOn_id.mul continuousOn_const) fun s hs => by
          dsimp only [Pi.mul_apply, id_eq]; constructor <;> nlinarith [hτ.1, hτ.2, hs.1, hs.2]).mul
          continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
    simp only [one_mul, zero_mul, hphi0, sub_zero, intervalIntegral.integral_mul_const] at hftc
    dsimp only [q_ea]; linarith
  have hα_cd : ContDiffOn ℝ ∞ (α_ea d) (Set.Ioo (-r1) r1) := contDiff_cosSq.comp_contDiffOn hphi_cd
  have hβ_cd : ContDiffOn ℝ ∞ (β_ea d) (Set.Ioo (-r1) r1) :=
    (contDiff_sincSq.comp_contDiffOn hphi_cd).mul fun τ hτ => by
      have hpos : 0 < q_ea d τ := lt_of_lt_of_le (by norm_num) (hq_ge τ hτ)
      have hs : ContDiffAt ℝ ∞ Real.sqrt (q_ea d τ) :=
        (Real.contDiffAt_rpow_const_of_ne hpos.ne').congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hpos)) fun x _ =>
            Real.sqrt_eq_rpow x)
      exact (hs.comp τ (hq_cd.contDiffAt (isOpen_Ioo.mem_nhds hτ))).contDiffWithinAt
  have hα0 : α_ea d 0 = 1 := by simp [α_ea, hphi0, cosSq_zero]
  have hβ0 : β_ea d 0 = 1 := by simp [β_ea, q_ea, hphi0, hdphi0, sincSq_zero]
  have h01 : (0 : ℝ) ∈ Set.Ioo (-r1) r1 := ⟨by linarith, hr1_pos⟩
  have hcp := hphi_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h01)
  have hev :=
    (hcp.eventually (isOpen_Ioo.mem_nhds (by rw [hphi0]; norm_num : eaPhi d 0 ∈ Set.Ioo (-1 : ℝ) 1))).and
    ((((eaH_contDiff d).continuous.continuousAt.comp (by simpa [hphi0] using hcp)).eventually
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by simpa [hphi0] using hH_pos0)))).and
    (((hβ_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h01)).eventually
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by rw [hβ0]; norm_num : (1 / 2 : ℝ) < β_ea d 0)))).and
     ((hα_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h01)).eventually
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by rw [hα0]; norm_num : (0 : ℝ) < α_ea d 0))))))
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.eventually_nhds_iff.mp hev
  set r : ℝ := min (min r1 (r2 / 2)) (1 / 4)
  have hsub1 : Set.Ioo (-r) r ⊆ Set.Ioo (-r1) r1 := fun τ hτ => by
    have : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
    constructor <;> linarith [hτ.1, hτ.2]
  have hball2 : ∀ τ ∈ Set.Ioo (-r) r, dist τ 0 < r2 := fun τ hτ => by
    have : r ≤ r2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
  exact ⟨r, ⟨hphi0, hdphi0, lt_min (lt_min hr1_pos (by positivity)) (by norm_num), min_le_right _ _,
    hphi_cd.mono hsub1, hq_cd.mono hsub1, hα_cd.mono hsub1, hβ_cd.mono hsub1,
    fun τ hτ => hphi_rinv τ (hsub1 hτ), fun τ hτ => hphi_deriv τ (hsub1 hτ),
    fun τ hτ => hq_ge τ (hsub1 hτ), fun τ hτ => hq_mul τ (hsub1 hτ),
    fun τ hτ => abs_lt.mpr (hr2 (hball2 τ hτ)).1, fun τ hτ => (hr2 (hball2 τ hτ)).2.1,
    fun τ hτ => (hr2 (hball2 τ hτ)).2.2.1.le, fun τ hτ => (hr2 (hball2 τ hτ)).2.2.2⟩⟩

private lemma eaRho_hasStrictDerivAt (d : ℕ) (hd : 2 ≤ d) :
    HasStrictDerivAt (eaRho d) 1 0 := by
  obtain ⟨r, h⟩ := exists_eaPhi_nhds d hd
  have hβ0 : β_ea d 0 = 1 := by simp [β_ea, q_ea, h.phi0, h.dphi0, sincSq_zero]
  exact hasStrictDerivAt_id_mul_of_contDiffAt
    ((h.β_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [h.r_pos], h.r_pos⟩)).pow 2)
    (by rw [hβ0]; ring)

private noncomputable def eaRhoInv (d : ℕ) : ℝ → ℝ :=
  if hd : 2 ≤ d then
    (((eaRho_hasStrictDerivAt d hd).hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph
      (eaRho d)).symm
  else id

private noncomputable def gamma_ea (d : ℕ) (s : ℝ) : ℝ :=
  (β_ea d (eaRhoInv d s))⁻¹

structure Ea1DData (d : ℕ) (δ : ℝ) : Prop where
  phi0 : eaPhi d 0 = 0
  dphi0 : deriv (eaPhi d) 0 = 1
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 4
  phi_cd : ContDiffOn ℝ ∞ (eaPhi d) (Set.Ioo (-δ) δ)
  q_cd : ContDiffOn ℝ ∞ (q_ea d) (Set.Ioo (-δ) δ)
  α_cd : ContDiffOn ℝ ∞ (α_ea d) (Set.Ioo (-δ) δ)
  β_cd : ContDiffOn ℝ ∞ (β_ea d) (Set.Ioo (-δ) δ)
  ri_cd : ContDiffOn ℝ ∞ (eaRhoInv d) (Set.Ioo (-δ) δ)
  gamma_cd : ContDiffOn ℝ ∞ (gamma_ea d) (Set.Ioo (-δ) δ)
  psi_phi : ∀ τ ∈ Set.Ioo (-δ) δ, eaPsi d (eaPhi d τ) = τ
  dphi_bd : ∀ τ ∈ Set.Ioo (-δ) δ, 1 / 2 < deriv (eaPhi d) τ ∧ deriv (eaPhi d) τ < 2
  q_ge : ∀ τ ∈ Set.Ioo (-δ) δ, 1 / 2 ≤ q_ea d τ
  q_mul : ∀ τ ∈ Set.Ioo (-δ) δ, τ * q_ea d τ = eaPhi d τ
  phi_lt1 : ∀ τ ∈ Set.Ioo (-δ) δ, |eaPhi d τ| < 1
  H_pos : ∀ τ ∈ Set.Ioo (-δ) δ, 0 < eaH d (eaPhi d τ)
  β_ge : ∀ τ ∈ Set.Ioo (-δ) δ, 1 / 2 ≤ β_ea d τ
  α_pos : ∀ τ ∈ Set.Ioo (-δ) δ, 0 < α_ea d τ
  err_le : ∀ τ ∈ Set.Ioo (-δ) δ,
    2 * |deriv (α_ea d) τ| * Real.sqrt |τ| + 2 * |deriv (β_ea d) τ| * |τ| + |β_ea d τ - 1| ≤ 1 / 2
  ri_left : ∀ τ ∈ Set.Ioo (-δ) δ, eaRhoInv d (eaRho d τ) = τ
  ri_right : ∀ s ∈ Set.Ioo (-δ) δ, eaRho d (eaRhoInv d s) = s
  ri_lip : ∀ s ∈ Set.Ioo (-δ) δ, |eaRhoInv d s| ≤ 2 * |s|

private lemma exists_delta_ea (d : ℕ) (hd : 2 ≤ d) : ∃ δ, Ea1DData d δ := by
  obtain ⟨r1, h1⟩ := exists_eaPhi_nhds d hd
  have hrho_cd : ∀ τ ∈ Set.Ioo (-r1) r1, ContDiffAt ℝ ∞ (eaRho d) τ := fun τ hτ =>
    contDiffAt_id.mul ((h1.β_cd.contDiffAt (isOpen_Ioo.mem_nhds hτ)).pow 2)
  have hloc := local_inv_smooth_of_hasStrictDerivAt_one h1.r_pos (by simp [eaRho]) hrho_cd
    (eaRho_hasStrictDerivAt d hd)
  dsimp only at hloc
  have hri_eq : eaRhoInv d =
      (((eaRho_hasStrictDerivAt d hd).hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph
        (eaRho d)).symm := by simp [eaRhoInv, hd]
  rw [← hri_eq] at hloc
  obtain ⟨hri0, _, r2, hr2_pos, hr2_le, hri_cd, hri_rinv, hri_linv, hri_deriv⟩ := hloc
  have hri_lip : ∀ s ∈ Set.Ioo (-r2) r2, |eaRhoInv d s| ≤ 2 * |s| := fun s hs => by
    have hftc : eaRhoInv d s - eaRhoInv d 0 = ∫ t in (0 : ℝ)..s, deriv (eaRhoInv d) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := eaRhoInv d) (fun t ht => by
        rw [Set.mem_uIcc] at ht
        have hmem : t ∈ Set.Ioo (-r2) r2 := by rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith [hs.1, hs.2]
        exact ((hri_cd.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt (by simp)).hasDerivAt)
        (((hri_cd.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn.mono fun t ht => by
          rw [Set.mem_uIcc] at ht
          rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith [hs.1, hs.2]).intervalIntegrable)).symm
    rw [hri0, sub_zero] at hftc
    rw [hftc]
    simpa [Real.norm_eq_abs, sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := deriv (eaRhoInv d)) (C := 2) fun t ht => by
          rw [Set.mem_uIoc] at ht
          have hmem : t ∈ Set.Ioo (-r2) r2 := by rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith [hs.1, hs.2]
          have hd' := hri_deriv t hmem
          rw [Real.norm_eq_abs, abs_of_pos (by linarith [hd'.1])]; exact hd'.2.le
  have hβ0 : β_ea d 0 = 1 := by simp [β_ea, q_ea, h1.phi0, h1.dphi0, sincSq_zero]
  have h01 : (0 : ℝ) ∈ Set.Ioo (-r1) r1 := ⟨by linarith [h1.r_pos], h1.r_pos⟩
  have hcont_err : ContinuousAt
      (fun τ : ℝ => 2 * |deriv (α_ea d) τ| * Real.sqrt |τ| + 2 * |deriv (β_ea d) τ| * |τ| + |β_ea d τ - 1|) 0 :=
    ((continuousAt_const.mul ((h1.α_cd.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds h01)).abs).mul
        (Real.continuous_sqrt.continuousAt.comp continuous_abs.continuousAt)).add
      ((continuousAt_const.mul ((h1.β_cd.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds h01)).abs).mul continuous_abs.continuousAt) |>.add
      ((h1.β_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h01)).sub continuousAt_const).abs
  have herr0 : 2 * |deriv (α_ea d) 0| * Real.sqrt |(0 : ℝ)| +
      2 * |deriv (β_ea d) 0| * |(0 : ℝ)| + |β_ea d 0 - 1| < 1 / 2 := by
    simp [hβ0]
  obtain ⟨r3, hr3_pos, hr3⟩ := Metric.eventually_nhds_iff.mp
    (hcont_err.eventually (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr herr0)))
  set δ : ℝ := min (min (r2 / 2) (r3 / 2)) (1 / 4)
  have hδ_le_r2 : δ ≤ r2 := (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  have hδ_le_r1 : δ ≤ r1 := hδ_le_r2.trans hr2_le
  have hsub1 : Set.Ioo (-δ) δ ⊆ Set.Ioo (-r1) r1 := fun x hx => by constructor <;> linarith [hx.1, hx.2]
  have hsub2 : Set.Ioo (-δ) δ ⊆ Set.Ioo (-r2) r2 := fun x hx => by constructor <;> linarith [hx.1, hx.2]
  have hri_maps : Set.MapsTo (eaRhoInv d) (Set.Ioo (-δ) δ) (Set.Ioo (-r1) r1) := fun s hs => by
    have : δ ≤ r2 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact abs_lt.mp (by linarith [hri_lip s (hsub2 hs), abs_lt.mpr hs])
  exact ⟨δ, ⟨h1.phi0, h1.dphi0, lt_min (lt_min (by positivity) (by positivity)) (by norm_num),
    min_le_right _ _, h1.phi_cd.mono hsub1, h1.q_cd.mono hsub1, h1.α_cd.mono hsub1, h1.β_cd.mono hsub1,
    hri_cd.mono hsub2, (h1.β_cd.comp (hri_cd.mono hsub2) hri_maps).inv (fun s hs =>
      (show (0 : ℝ) < β_ea d (eaRhoInv d s) by linarith [h1.β_ge (eaRhoInv d s) (hri_maps hs)]).ne'),
    fun τ hτ => h1.psi_phi τ (hsub1 hτ), fun τ hτ => h1.dphi_bd τ (hsub1 hτ),
    fun τ hτ => h1.q_ge τ (hsub1 hτ), fun τ hτ => h1.q_mul τ (hsub1 hτ),
    fun τ hτ => h1.phi_lt1 τ (hsub1 hτ), fun τ hτ => h1.H_pos τ (hsub1 hτ),
    fun τ hτ => h1.β_ge τ (hsub1 hτ), fun τ hτ => h1.α_pos τ (hsub1 hτ),
    fun τ hτ => (hr3 (by
      have : δ ≤ r3 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])).le,
    fun τ hτ => hri_linv τ (hsub2 hτ), fun s hs => hri_rinv s (hsub2 hs),
    fun s hs => hri_lip s (hsub2 hs)⟩⟩

noncomputable def δ_ea (d : ℕ) : ℝ :=
  if hd : 2 ≤ d then (exists_delta_ea d hd).choose else 1 / 4

noncomputable def c_ea (d : ℕ) : ℝ := Real.sqrt (δ_ea d) / 2

noncomputable def c_ea' (d : ℕ) : ℝ := c_ea d / 2

lemma delta_ea_spec (d : ℕ) (hd : 2 ≤ d) : Ea1DData d (δ_ea d) := by
  simpa [δ_ea, hd] using (exists_delta_ea d hd).choose_spec

theorem delta_ea_pos (d : ℕ) (hd : 2 ≤ d) : 0 < δ_ea d := (delta_ea_spec d hd).δ_pos
theorem delta_ea_le (d : ℕ) (hd : 2 ≤ d) : δ_ea d ≤ 1 / 4 := (delta_ea_spec d hd).δ_le
theorem c_ea_pos (d : ℕ) (hd : 2 ≤ d) : 0 < c_ea d := by
  unfold c_ea; have := delta_ea_pos d hd; positivity
theorem c_ea'_pos (d : ℕ) (hd : 2 ≤ d) : 0 < c_ea' d := by
  unfold c_ea'; have := c_ea_pos d hd; positivity

theorem alpha_ea_contDiffOn (d : ℕ) (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (α_ea d) (Set.Ioo (-δ_ea d) (δ_ea d)) := (delta_ea_spec d hd).α_cd

theorem beta_ea_contDiffOn (d : ℕ) (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (β_ea d) (Set.Ioo (-δ_ea d) (δ_ea d)) := (delta_ea_spec d hd).β_cd

theorem alpha_ea_zero (d : ℕ) (hd : 2 ≤ d) : α_ea d 0 = 1 := by
  simp [α_ea, (delta_ea_spec d hd).phi0, cosSq_zero]

theorem beta_ea_zero (d : ℕ) (hd : 2 ≤ d) : β_ea d 0 = 1 := by
  have h := delta_ea_spec d hd
  simp [β_ea, q_ea, h.phi0, h.dphi0, sincSq_zero]

theorem alpha_ea_pos (d : ℕ) (hd : 2 ≤ d) {τ : ℝ} (hτ : τ ∈ Set.Ico 0 (δ_ea d)) :
    0 < α_ea d τ :=
  (delta_ea_spec d hd).α_pos τ ⟨by linarith [hτ.1, delta_ea_pos d hd], hτ.2⟩

theorem beta_ea_pos (d : ℕ) (hd : 2 ≤ d) {τ : ℝ} (hτ : τ ∈ Set.Ico 0 (δ_ea d)) :
    0 < β_ea d τ :=
  lt_of_lt_of_le (by norm_num)
    ((delta_ea_spec d hd).β_ge τ ⟨by linarith [hτ.1, delta_ea_pos d hd], hτ.2⟩)

theorem alpha_beta_ea_sq_sum (d : ℕ) (hd : 2 ≤ d) {τ : ℝ} (hτ : τ ∈ Set.Ico 0 (δ_ea d)) :
    (α_ea d τ) ^ 2 + τ * (β_ea d τ) ^ 2 = 1 := by
  have h := delta_ea_spec d hd
  have hmem : τ ∈ Set.Ioo (-δ_ea d) (δ_ea d) := ⟨by linarith [hτ.1, h.δ_pos], hτ.2⟩
  have hphi_nn : 0 ≤ eaPhi d τ := by rw [← h.q_mul τ hmem]; nlinarith [hτ.1, h.q_ge τ hmem]
  have hsq : τ * (β_ea d τ) ^ 2 = eaPhi d τ * (sincSq (eaPhi d τ)) ^ 2 := by
    dsimp only [β_ea]
    rw [mul_pow, Real.sq_sqrt (by linarith [h.q_ge τ hmem] : 0 ≤ q_ea d τ), ← h.q_mul τ hmem]; ring
  rw [α_ea, hsq]
  exact cosSq_sq_add_mul_sincSq_sq hphi_nn

theorem ea_radial_area_eq (d : ℕ) (hd : 2 ≤ d) {u : ℝ}
    (hu : u ∈ Set.Ico 0 (Real.sqrt (δ_ea d))) :
    let r : ℝ := Real.arccos (α_ea d (u ^ 2))
    0 ≤ r ∧ r < Real.pi / 2 ∧
      Real.cos r = α_ea d (u ^ 2) ∧
      Real.sin r = u * β_ea d (u ^ 2) ∧
      u ^ d = (d : ℝ) * ∫ v in (0 : ℝ)..r, (Real.sin v) ^ (d - 1) := by
  intro r
  have h := delta_ea_spec d hd
  have hτ_lt : u ^ 2 < δ_ea d := by
    have h1 : u ^ 2 < (Real.sqrt (δ_ea d)) ^ 2 := by nlinarith [hu.1, hu.2]
    rwa [Real.sq_sqrt h.δ_pos.le] at h1
  have hτ_mem : u ^ 2 ∈ Set.Ioo (-δ_ea d) (δ_ea d) := ⟨by nlinarith [h.δ_pos], hτ_lt⟩
  have hphi_nn : 0 ≤ eaPhi d (u ^ 2) := by
    rw [← h.q_mul _ hτ_mem]; nlinarith [h.q_ge _ hτ_mem, sq_nonneg u]
  set r0 : ℝ := Real.sqrt (eaPhi d (u ^ 2))
  have hr0_nn : 0 ≤ r0 := Real.sqrt_nonneg _
  have hr0_sq : r0 ^ 2 = eaPhi d (u ^ 2) := Real.sq_sqrt hphi_nn
  have hr0_lt_pi2 : r0 < Real.pi / 2 := by
    have : r0 < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt hphi_nn (abs_lt.mp (h.phi_lt1 _ hτ_mem)).2
    linarith [Real.pi_gt_three]
  have hcos_r0 : Real.cos r0 = α_ea d (u ^ 2) := by rw [α_ea, ← hr0_sq, cosSq_sq]
  have hr_eq : r = r0 := by
    dsimp only [r]; rw [← hcos_r0, Real.arccos_cos hr0_nn (by linarith [Real.pi_pos])]
  have hsin_r0 : Real.sin r0 = u * β_ea d (u ^ 2) := by
    have hr0_eq : r0 = u * Real.sqrt (q_ea d (u ^ 2)) := by
      dsimp only [r0]; rw [← h.q_mul _ hτ_mem, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.1]
    rw [← mul_sincSq_sq r0, hr0_sq, hr0_eq, β_ea]; ring
  refine ⟨hr_eq ▸ hr0_nn, hr_eq ▸ hr0_lt_pi2, hr_eq ▸ hcos_r0, hr_eq ▸ hsin_r0, ?_⟩
  rw [hr_eq]
  have hpsi_eq : eaPsi d (r0 ^ 2) = u ^ 2 := by rw [hr0_sq]; exact h.psi_phi _ hτ_mem
  have hH_pos : 0 < eaH d (r0 ^ 2) := by rw [hr0_sq]; exact h.H_pos _ hτ_mem
  have rpow_sq_half : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((d : ℝ) / 2) = x ^ d := fun x hx => by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
  have hrhs : (eaPsi d (r0 ^ 2)) ^ ((d : ℝ) / 2) = r0 ^ d * eaH d (r0 ^ 2) := by
    dsimp only [eaPsi]
    rw [Real.mul_rpow (sq_nonneg r0) (Real.rpow_nonneg hH_pos.le _), rpow_sq_half r0 hr0_nn,
      ← Real.rpow_mul hH_pos.le, show ((2 : ℝ) / (d : ℝ)) * ((d : ℝ) / 2) = 1 by
        field_simp [show (d : ℝ) ≠ 0 by positivity], Real.rpow_one]
  rw [← pow_mul_eaH_sq (by omega : 1 ≤ d) hr0_nn, ← hrhs, hpsi_eq, rpow_sq_half u hu.1]

/-! ### 1.3 Scaled Radial Equal-Area Chart eaChart and Inverse eaChartInv -/

noncomputable def eaChart (d : ℕ) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R : ℝ) (u : Ed d) : Amb d :=
  (R * α_ea d (‖u‖ ^ 2 / R ^ 2)) • z + β_ea d (‖u‖ ^ 2 / R ^ 2) • U u

noncomputable def eaChartInv (d : ℕ) (_z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R : ℝ) (x : Amb d) : Ed d :=
  let w : Ed d := ContinuousLinearMap.adjoint U.toContinuousLinearMap x
  gamma_ea d (‖w‖ ^ 2 / R ^ 2) • w

noncomputable def z0 (d : ℕ) : Amb d := EuclideanSpace.single (Fin.last d) (1 : ℝ)

noncomputable def U0 (d : ℕ) : Ed d →ₗᵢ[ℝ] Amb d where
  toFun := fun u => WithLp.toLp 2 (Fin.snoc u (0 : ℝ))
  map_add' := fun x y => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' := fun r x => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  norm_map' := fun u => by
    change ‖(WithLp.toLp 2 (Fin.snoc u (0 : ℝ)) : Amb d)‖ = ‖u‖
    have hsq : ‖(WithLp.toLp 2 (Fin.snoc u (0 : ℝ)) : Amb d)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc u (0 : ℝ)) : Amb d), norm_nonneg u]

lemma z0_norm (d : ℕ) : ‖z0 d‖ = 1 := by simp [z0]

lemma U0_orth_z0 (d : ℕ) (u : Ed d) : ⟪U0 d u, z0 d⟫_ℝ = 0 := by
  rw [z0, EuclideanSpace.inner_single_right]; simp [U0]

noncomputable def eaModel (d : ℕ) (u : Ed d) : Amb d := eaChart d (z0 d) (U0 d) 1 u
private noncomputable def eaModelInv (d : ℕ) (w : Ed d) : Ed d := gamma_ea d (‖w‖ ^ 2) • w

noncomputable def frameIso (d : ℕ) (z : Amb d) (hz : ‖z‖ = 1)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) : Amb d ≃ₗᵢ[ℝ] Amb d :=
  LinearIsometry.toLinearIsometryEquiv
    ({ toFun := fun (y : Amb d) =>
        y (Fin.last d) • z + U (WithLp.toLp 2 (fun i : Fin d => y i.castSucc))
       map_add' := fun x y => by
         simp only [PiLp.add_apply, add_smul]
         have : WithLp.toLp 2 (fun i : Fin d => x i.castSucc + y i.castSucc) =
             WithLp.toLp 2 (fun i : Fin d => x i.castSucc) +
             WithLp.toLp 2 (fun i : Fin d => y i.castSucc) := by ext i; simp
         rw [this, map_add]; abel
       map_smul' := fun r x => by
         simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
         have : WithLp.toLp 2 (fun i : Fin d => r * x i.castSucc) =
             r • WithLp.toLp 2 (fun i : Fin d => x i.castSucc) := by ext i; simp
         rw [this, map_smul]
       norm_map' := fun y => by
         set a : ℝ := y (Fin.last d)
         set v : Ed d := WithLp.toLp 2 (fun i : Fin d => y i.castSucc)
         change ‖a • z + U v‖ = ‖y‖
         have hsq : ‖a • z + U v‖ ^ 2 = ‖y‖ ^ 2 := by
           rw [norm_add_sq_real, norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs, U.norm_map,
             inner_smul_left, real_inner_comm (U v) z, hUz v, mul_zero, mul_zero,
             EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
           simp only [Real.norm_eq_abs, sq_abs, v, a]; ring
         nlinarith [norm_nonneg (a • z + U v), norm_nonneg y] } : Amb d →ₗᵢ[ℝ] Amb d) rfl

lemma frameIso_apply_z0 (d : ℕ) (z : Amb d) (hz : ‖z‖ = 1)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) :
    frameIso d z hz U hUz (z0 d) = z := by
  change (z0 d) (Fin.last d) • z + U (WithLp.toLp 2 (fun i : Fin d => (z0 d) i.castSucc)) = z
  have h2 : WithLp.toLp 2 (fun i : Fin d => (z0 d) i.castSucc) = (0 : Ed d) := by
    ext i; simp [z0, Fin.castSucc_ne_last]
  rw [show (z0 d) (Fin.last d) = 1 by simp [z0], h2, one_smul, map_zero, add_zero]

lemma frameIso_apply_U0 (d : ℕ) (z : Amb d) (hz : ‖z‖ = 1)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) (u : Ed d) :
    frameIso d z hz U hUz (U0 d u) = U u := by
  change (U0 d u) (Fin.last d) • z + U (WithLp.toLp 2 (fun i : Fin d => (U0 d u) i.castSucc)) = U u
  have h2 : WithLp.toLp 2 (fun i : Fin d => (U0 d u) i.castSucc) = u := by ext i; simp [U0]
  rw [show (U0 d u) (Fin.last d) = 0 by simp [U0], h2, zero_smul, zero_add]

lemma eaChart_eq_scale_frame (d : ℕ) (z : Amb d) (hz : ‖z‖ = 1)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R) (u : Ed d) :
    eaChart d z U R u = R • frameIso d z hz U hUz (eaModel d (R⁻¹ • u)) := by
  have hnorm : ‖R⁻¹ • u‖ ^ 2 / 1 ^ 2 = ‖u‖ ^ 2 / R ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_pow, inv_pow, one_pow,
      div_one, div_eq_inv_mul]
  dsimp only [eaModel, eaChart]
  rw [hnorm, map_add, map_smul, map_smul, frameIso_apply_z0, frameIso_apply_U0,
    smul_add, smul_smul, map_smul, smul_smul, smul_smul]
  congr 2
  · ring
  · field_simp [hR.ne']

lemma adjoint_U_apply_z {d : ℕ} (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) :
    ContinuousLinearMap.adjoint U.toContinuousLinearMap z = 0 :=
  ext_inner_right ℝ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    change ⟪z, U v⟫_ℝ = 0
    rw [real_inner_comm (U v) z]; exact hUz v

lemma adjoint_U_apply_U {d : ℕ} (U : Ed d →ₗᵢ[ℝ] Amb d) (u : Ed d) :
    ContinuousLinearMap.adjoint U.toContinuousLinearMap (U u) = u :=
  ext_inner_right ℝ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left]; exact U.inner_map_map u v

lemma orth_decomp_amb {d : ℕ} (z : Amb d) (hz : ‖z‖ = 1)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) (x : Amb d) :
    x = ⟪x, z⟫_ℝ • z + U (ContinuousLinearMap.adjoint U.toContinuousLinearMap x) := by
  let J := frameIso d z hz U hUz
  set y : Amb d := J.symm x
  have hxy : x = J y := (J.apply_symm_apply x).symm
  set a : ℝ := y (Fin.last d)
  set v : Ed d := WithLp.toLp 2 (fun i : Fin d => y i.castSucc)
  have hJ : J y = a • z + U v := rfl
  have hxz : ⟪x, z⟫_ℝ = a := by
    rw [hxy, hJ, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hz, hUz v]; simp
  have hxU : ContinuousLinearMap.adjoint U.toContinuousLinearMap x = v := by
    rw [hxy, hJ, map_add, map_smul, adjoint_U_apply_z z U hUz, smul_zero, zero_add, adjoint_U_apply_U]
  rw [hxz, hxU, hxy, hJ]

theorem eaChart_zero (d : ℕ) (hd : 2 ≤ d) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R : ℝ) :
    eaChart d z U R 0 = R • z := by simp [eaChart, alpha_ea_zero d hd]

theorem eaChart_norm (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : ‖u‖ < Real.sqrt (δ_ea d) * R) :
    ‖eaChart d z U R u‖ = R := by
  have hτ_lt : ‖u‖ ^ 2 / R ^ 2 < δ_ea d := by
    rw [div_lt_iff₀ (sq_pos_of_pos hR)]
    have h1 : ‖u‖ ^ 2 < (Real.sqrt (δ_ea d) * R) ^ 2 := by nlinarith [norm_nonneg u, hu]
    rwa [mul_pow, Real.sq_sqrt (delta_ea_pos d hd).le] at h1
  have hsq_id := alpha_beta_ea_sq_sum d hd ⟨by positivity, hτ_lt⟩
  have hsq : ‖eaChart d z U R u‖ ^ 2 = R ^ 2 := by
    dsimp only [eaChart]
    rw [norm_add_sq_real, norm_smul, norm_smul, hz, mul_one, U.norm_map,
      Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
      real_inner_comm (U u) z, hUz u]
    simp only [mul_zero, add_zero, mul_pow, sq_abs]
    have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
    calc R ^ 2 * (α_ea d (‖u‖ ^ 2 / R ^ 2)) ^ 2 + (β_ea d (‖u‖ ^ 2 / R ^ 2)) ^ 2 * ‖u‖ ^ 2
        = R ^ 2 * ((α_ea d (‖u‖ ^ 2 / R ^ 2)) ^ 2 +
            ‖u‖ ^ 2 / R ^ 2 * (β_ea d (‖u‖ ^ 2 / R ^ 2)) ^ 2) := by field_simp [hR2]
      _ = R ^ 2 := by rw [hsq_id, mul_one]
  nlinarith [norm_nonneg (eaChart d z U R u)]

theorem eaChart_chord_dist (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : ‖u‖ < Real.sqrt (δ_ea d) * R) :
    ‖eaChart d z U R u - R • z‖ = R * Real.sqrt (2 * (1 - α_ea d (‖u‖ ^ 2 / R ^ 2))) := by
  have hnorm := eaChart_norm d hd hz hUz hR hu
  have hinner : ⟪eaChart d z U R u, R • z⟫_ℝ = R ^ 2 * α_ea d (‖u‖ ^ 2 / R ^ 2) := by
    dsimp only [eaChart]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hz, hUz u]; simp; ring
  have hsq : ‖eaChart d z U R u - R • z‖ ^ 2 = R ^ 2 * (2 * (1 - α_ea d (‖u‖ ^ 2 / R ^ 2))) := by
    rw [norm_sub_sq_real, hnorm, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hz, mul_one, hinner]; ring
  have hnn : 0 ≤ 2 * (1 - α_ea d (‖u‖ ^ 2 / R ^ 2)) := by
    nlinarith [sq_nonneg ‖eaChart d z U R u - R • z‖, sq_pos_of_pos hR]
  have hsq2 : (R * Real.sqrt (2 * (1 - α_ea d (‖u‖ ^ 2 / R ^ 2)))) ^ 2 =
      R ^ 2 * (2 * (1 - α_ea d (‖u‖ ^ 2 / R ^ 2))) := by rw [mul_pow, Real.sq_sqrt hnn]
  nlinarith [norm_nonneg (eaChart d z U R u - R • z),
    mul_nonneg hR.le (Real.sqrt_nonneg (2 * (1 - α_ea d (‖u‖ ^ 2 / R ^ 2))))]

lemma eaModel_hasFDerivAt (d : ℕ) (hd : 2 ≤ d) {u : Ed d}
    (hu : ‖u‖ < Real.sqrt (δ_ea d)) :
    HasFDerivAt (eaModel d)
      (((2 * deriv (α_ea d) (‖u‖ ^ 2)) • (innerSL ℝ u)).smulRight (z0 d) +
       (β_ea d (‖u‖ ^ 2) • (U0 d).toContinuousLinearMap +
        ((2 * deriv (β_ea d) (‖u‖ ^ 2)) • (innerSL ℝ u)).smulRight (U0 d u))) u := by
  have hτ_lt : ‖u‖ ^ 2 < δ_ea d := by
    have h1 : ‖u‖ ^ 2 < (Real.sqrt (δ_ea d)) ^ 2 := by nlinarith [norm_nonneg u, hu]
    rwa [Real.sq_sqrt (delta_ea_pos d hd).le] at h1
  have hτ_mem : ‖u‖ ^ 2 ∈ Set.Ioo (-δ_ea d) (δ_ea d) := ⟨by nlinarith [delta_ea_pos d hd], hτ_lt⟩
  have hnsq : HasFDerivAt (fun w : Ed d => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    have h := (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    have h2 : (2 : ℕ) • innerSL ℝ u = (2 : ℝ) • innerSL ℝ u :=
      ContinuousLinearMap.ext fun v => by simp [two_smul]
    rwa [h2] at h
  have hα_d : HasDerivAt (α_ea d) (deriv (α_ea d) (‖u‖ ^ 2)) (‖u‖ ^ 2) :=
    (((alpha_ea_contDiffOn d hd).contDiffAt (isOpen_Ioo.mem_nhds hτ_mem)).differentiableAt
      (by simp)).hasDerivAt
  have hβ_d : HasDerivAt (β_ea d) (deriv (β_ea d) (‖u‖ ^ 2)) (‖u‖ ^ 2) :=
    (((beta_ea_contDiffOn d hd).contDiffAt (isOpen_Ioo.mem_nhds hτ_mem)).differentiableAt
      (by simp)).hasDerivAt
  have h1 : HasFDerivAt (fun w : Ed d => α_ea d (‖w‖ ^ 2) • z0 d)
      (((2 * deriv (α_ea d) (‖u‖ ^ 2)) • innerSL ℝ u).smulRight (z0 d)) u := by
    have hc := (hα_d.comp_hasFDerivAt u hnsq).smul_const (z0 d)
    have hL : (deriv (α_ea d) (‖u‖ ^ 2) • (2 : ℝ) • innerSL ℝ u).smulRight (z0 d) =
        ((2 * deriv (α_ea d) (‖u‖ ^ 2)) • innerSL ℝ u).smulRight (z0 d) := by
      rw [smul_smul, mul_comm]
    rwa [hL] at hc
  have h2 : HasFDerivAt (fun w : Ed d => β_ea d (‖w‖ ^ 2) • U0 d w)
      (β_ea d (‖u‖ ^ 2) • (U0 d).toContinuousLinearMap +
       ((2 * deriv (β_ea d) (‖u‖ ^ 2)) • innerSL ℝ u).smulRight (U0 d u)) u := by
    have hβc : HasFDerivAt (fun w : Ed d => β_ea d (‖w‖ ^ 2))
        ((2 * deriv (β_ea d) (‖u‖ ^ 2)) • innerSL ℝ u) u := by
      have hc := hβ_d.comp_hasFDerivAt u hnsq
      have hL : deriv (β_ea d) (‖u‖ ^ 2) • (2 : ℝ) • innerSL ℝ u =
          (2 * deriv (β_ea d) (‖u‖ ^ 2)) • innerSL ℝ u := by rw [smul_smul, mul_comm]
      rwa [hL] at hc
    exact hβc.smul (U0 d).toContinuousLinearMap.hasFDerivAt
  have heq : eaModel d = fun w => α_ea d (‖w‖ ^ 2) • z0 d + β_ea d (‖w‖ ^ 2) • U0 d w :=
    funext fun w => by simp [eaModel, eaChart]
  rw [heq]
  exact h1.add h2

lemma eaModel_fderiv_apply (d : ℕ) (hd : 2 ≤ d) {u : Ed d}
    (hu : ‖u‖ < Real.sqrt (δ_ea d)) (v : Ed d) :
    fderiv ℝ (eaModel d) u v =
      (2 * deriv (α_ea d) (‖u‖ ^ 2) * ⟪u, v⟫_ℝ) • z0 d +
      (2 * deriv (β_ea d) (‖u‖ ^ 2) * ⟪u, v⟫_ℝ) • U0 d u +
      β_ea d (‖u‖ ^ 2) • U0 d v := by
  rw [(eaModel_hasFDerivAt d hd hu).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    LinearIsometry.coe_toContinuousLinearMap, smul_eq_mul]
  abel

private lemma eaModel_fderiv_sub_norm_le_of_bounds (d : ℕ) (hd : 2 ≤ d) {u : Ed d}
    (hu : ‖u‖ < Real.sqrt (δ_ea d)) :
    ‖fderiv ℝ (eaModel d) u - (U0 d).toContinuousLinearMap‖ ≤
      2 * |deriv (α_ea d) (‖u‖ ^ 2)| * ‖u‖ + 2 * |deriv (β_ea d) (‖u‖ ^ 2)| * ‖u‖ ^ 2 +
        |β_ea d (‖u‖ ^ 2) - 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set t1 : Amb d := (2 * deriv (α_ea d) (‖u‖ ^ 2) * ⟪u, v⟫_ℝ) • z0 d
  set t2 : Amb d := (2 * deriv (β_ea d) (‖u‖ ^ 2) * ⟪u, v⟫_ℝ) • U0 d u
  set t3 : Amb d := (β_ea d (‖u‖ ^ 2) - 1) • U0 d v
  have hsplit : (fderiv ℝ (eaModel d) u - (U0 d).toContinuousLinearMap) v = t1 + t2 + t3 := by
    rw [sub_apply, eaModel_fderiv_apply d hd hu]
    dsimp only [t1, t2, t3]; rw [sub_smul, one_smul]
    change _ - U0 d v = _; abel
  rw [hsplit]
  have hcs := abs_real_inner_le_norm u v
  have ht1 : ‖t1‖ ≤ 2 * |deriv (α_ea d) (‖u‖ ^ 2)| * ‖u‖ * ‖v‖ := by
    dsimp only [t1]
    rw [norm_smul, z0_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num)]
    calc 2 * |deriv (α_ea d) (‖u‖ ^ 2)| * |⟪u, v⟫_ℝ|
        ≤ 2 * |deriv (α_ea d) (‖u‖ ^ 2)| * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * |deriv (α_ea d) (‖u‖ ^ 2)| * ‖u‖ * ‖v‖ := by ring
  have ht2 : ‖t2‖ ≤ 2 * |deriv (β_ea d) (‖u‖ ^ 2)| * ‖u‖ ^ 2 * ‖v‖ := by
    dsimp only [t2]
    rw [norm_smul, (U0 d).norm_map, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num)]
    calc 2 * |deriv (β_ea d) (‖u‖ ^ 2)| * |⟪u, v⟫_ℝ| * ‖u‖
        ≤ 2 * |deriv (β_ea d) (‖u‖ ^ 2)| * (‖u‖ * ‖v‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (by positivity)) (norm_nonneg u)
      _ = 2 * |deriv (β_ea d) (‖u‖ ^ 2)| * ‖u‖ ^ 2 * ‖v‖ := by ring
  have ht3 : ‖t3‖ = |β_ea d (‖u‖ ^ 2) - 1| * ‖v‖ := by
    dsimp only [t3]; rw [norm_smul, (U0 d).norm_map, Real.norm_eq_abs]
  have htri : ‖t1 + t2 + t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ := by
    linarith [norm_add_le (t1 + t2) t3, norm_add_le t1 t2]
  nlinarith [norm_nonneg v]

theorem eaChart_bilipschitz (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {u v : Ed d} (hu : u ∈ Metric.closedBall (0 : Ed d) (c_ea d * R))
    (hv : v ∈ Metric.closedBall (0 : Ed d) (c_ea d * R)) :
    (1 / 2) * ‖u - v‖ ≤ ‖eaChart d z U R u - eaChart d z U R v‖ ∧
      ‖eaChart d z U R u - eaChart d z U R v‖ ≤ 2 * ‖u - v‖ := by
  set u1 : Ed d := R⁻¹ • u
  set v1 : Ed d := R⁻¹ • v
  have hmem : ∀ w ∈ Metric.closedBall (0 : Ed d) (c_ea d * R),
      R⁻¹ • w ∈ Metric.closedBall (0 : Ed d) (c_ea d) := fun w hw => by
    simp only [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_le_iff₀ hR]
    exact hw
  have hlt : ∀ w ∈ Metric.closedBall (0 : Ed d) (c_ea d), ‖w‖ < Real.sqrt (δ_ea d) := fun w hw => by
    simp only [Metric.mem_closedBall, dist_zero_right, c_ea] at hw
    linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
  have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) (fun w => eaModel d w - U0 d w)
      (Metric.closedBall (0 : Ed d) (c_ea d)) :=
    Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun w => fderiv ℝ (eaModel d) w - (U0 d).toContinuousLinearMap)
      (fun w hw => by
        have hfd := eaModel_hasFDerivAt d hd (hlt w hw)
        have hfd' : HasFDerivAt (eaModel d) (fderiv ℝ (eaModel d) w) w := by rw [hfd.fderiv]; exact hfd
        exact (hfd'.sub (U0 d).toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt)
      (fun w hw => by
        change ‖fderiv ℝ (eaModel d) w - (U0 d).toContinuousLinearMap‖ ≤ (1 / 2 : ℝ)
        have hτ_lt : ‖w‖ ^ 2 < δ_ea d := by
          have h1 : ‖w‖ ^ 2 < (Real.sqrt (δ_ea d)) ^ 2 := by nlinarith [norm_nonneg w, hlt w hw]
          rwa [Real.sq_sqrt (delta_ea_pos d hd).le] at h1
        have herr := (delta_ea_spec d hd).err_le (‖w‖ ^ 2) ⟨by nlinarith [delta_ea_pos d hd], hτ_lt⟩
        rw [abs_of_nonneg (sq_nonneg ‖w‖), Real.sqrt_sq (norm_nonneg w)] at herr
        exact (eaModel_fderiv_sub_norm_le_of_bounds d hd (hlt w hw)).trans herr)
      (convex_closedBall (0 : Ed d) (c_ea d))
  have hdiff_le : ‖(eaModel d u1 - U0 d u1) - (eaModel d v1 - U0 d v1)‖ ≤ (1 / 2) * ‖u1 - v1‖ := by
    have h := lipschitzOnWith_iff_norm_sub_le.mp hlip (hmem u hu) (hmem v hv)
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h
  have hU_dist : ‖U0 d u1 - U0 d v1‖ = ‖u1 - v1‖ := by rw [← map_sub, (U0 d).norm_map]
  have hmb : (1 / 2) * ‖u1 - v1‖ ≤ ‖eaModel d u1 - eaModel d v1‖ ∧
      ‖eaModel d u1 - eaModel d v1‖ ≤ 2 * ‖u1 - v1‖ := by
    have ht1 : ‖U0 d u1 - U0 d v1‖ - ‖eaModel d u1 - eaModel d v1‖ ≤
        ‖(eaModel d u1 - U0 d u1) - (eaModel d v1 - U0 d v1)‖ := by
      have := norm_sub_norm_le (U0 d u1 - U0 d v1) (eaModel d u1 - eaModel d v1)
      have hsub : (U0 d u1 - U0 d v1) - (eaModel d u1 - eaModel d v1) =
          -((eaModel d u1 - U0 d u1) - (eaModel d v1 - U0 d v1)) := by abel
      rwa [hsub, norm_neg] at this
    have ht2 : ‖eaModel d u1 - eaModel d v1‖ ≤
        ‖U0 d u1 - U0 d v1‖ + ‖(eaModel d u1 - U0 d u1) - (eaModel d v1 - U0 d v1)‖ := by
      rw [show eaModel d u1 - eaModel d v1 =
        (U0 d u1 - U0 d v1) + ((eaModel d u1 - U0 d u1) - (eaModel d v1 - U0 d v1)) by abel]
      exact norm_add_le _ _
    constructor <;> linarith [norm_nonneg (u1 - v1)]
  have hscale_out : ‖eaChart d z U R u - eaChart d z U R v‖ = R * ‖eaModel d u1 - eaModel d v1‖ := by
    rw [eaChart_eq_scale_frame d z hz U hUz hR u, eaChart_eq_scale_frame d z hz U hUz hR v,
      ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, (frameIso d z hz U hUz).norm_map]
  have hscale_in : ‖u1 - v1‖ = R⁻¹ * ‖u - v‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  rw [hscale_out]
  constructor
  · have := mul_le_mul_of_nonneg_left hmb.1 hR.le
    rw [hscale_in, show R * ((1 / 2) * (R⁻¹ * ‖u - v‖)) = (1 / 2) * ‖u - v‖ by field_simp [hR.ne']] at this
    linarith
  · have := mul_le_mul_of_nonneg_left hmb.2 hR.le
    rw [hscale_in, show R * (2 * (R⁻¹ * ‖u - v‖)) = 2 * ‖u - v‖ by field_simp [hR.ne']] at this
    linarith

lemma eaModel_contDiffOn (d : ℕ) (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (eaModel d) (Metric.ball (0 : Ed d) (Real.sqrt (δ_ea d))) := by
  have heq : eaModel d = fun w => α_ea d (‖w‖ ^ 2) • z0 d + β_ea d (‖w‖ ^ 2) • U0 d w :=
    funext fun w => by simp [eaModel, eaChart]
  rw [heq]
  have hmaps : Set.MapsTo (fun w : Ed d => ‖w‖ ^ 2)
      (Metric.ball (0 : Ed d) (Real.sqrt (δ_ea d))) (Set.Ioo (-δ_ea d) (δ_ea d)) := fun w hw => by
    simp only [Metric.mem_ball, dist_zero_right] at hw
    have h1 : ‖w‖ ^ 2 < (Real.sqrt (δ_ea d)) ^ 2 := by nlinarith [norm_nonneg w, hw]
    rw [Real.sq_sqrt (delta_ea_pos d hd).le] at h1
    exact ⟨by nlinarith [delta_ea_pos d hd], h1⟩
  exact (((alpha_ea_contDiffOn d hd).comp (contDiff_norm_sq ℝ).contDiffOn hmaps).smul contDiffOn_const).add
    (((beta_ea_contDiffOn d hd).comp (contDiff_norm_sq ℝ).contDiffOn hmaps).smul
      (U0 d).toContinuousLinearMap.contDiff.contDiffOn)

lemma fderiv_eaChart_eq (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : ‖u‖ < Real.sqrt (δ_ea d) * R) :
    fderiv ℝ (eaChart d z U R) u =
      (frameIso d z hz U hUz).toContinuousLinearMap.comp (fderiv ℝ (eaModel d) (R⁻¹ • u)) := by
  let J := frameIso d z hz U hUz
  set w : Ed d := R⁻¹ • u
  have hw_lt : ‖w‖ < Real.sqrt (δ_ea d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
    exact hu
  have hfd_m := eaModel_hasFDerivAt d hd hw_lt
  have hfd_m' : HasFDerivAt (eaModel d) (fderiv ℝ (eaModel d) w) w := by rw [hfd_m.fderiv]; exact hfd_m
  let Ls : Ed d →L[ℝ] Ed d := R⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
  have h2 : HasFDerivAt (eaChart d z U R)
      (R • (J.toContinuousLinearMap.comp ((fderiv ℝ (eaModel d) w).comp Ls))) u := by
    rw [show eaChart d z U R = fun x => R • J (eaModel d (R⁻¹ • x)) from
      funext fun x => eaChart_eq_scale_frame d z hz U hUz hR x]
    exact (J.toContinuousLinearMap.hasFDerivAt.comp u (hfd_m'.comp u Ls.hasFDerivAt)).const_smul R
  rw [h2.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change R • J (fderiv ℝ (eaModel d) w (R⁻¹ • v)) = J (fderiv ℝ (eaModel d) w v)
  rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

private lemma exists_iteratedFDeriv_bound_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {d : ℕ} {g : Ed d → F} {r R0 : ℝ} (hr : 0 ≤ r) (hrR : r < R0)
    (hg : ContDiffOn ℝ ∞ g (Metric.ball (0 : Ed d) R0)) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ Metric.closedBall (0 : Ed d) r, ‖iteratedFDeriv ℝ j g w‖ ≤ M := by
  have hsub : Metric.closedBall (0 : Ed d) r ⊆ Metric.ball (0 : Ed d) R0 := fun w hw => by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hw ⊢; linarith
  have hcont : ContinuousOn (fun w => ‖iteratedFDeriv ℝ j g w‖) (Metric.closedBall (0 : Ed d) r) :=
    ((hg.continuousOn_iteratedFDerivWithin (m := j) (by simp)
      Metric.isOpen_ball.uniqueDiffOn).mono hsub).norm.congr fun w hw => by
        dsimp only; rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (hsub hw)]
  obtain ⟨w0, _, hw0⟩ := (isCompact_closedBall (0 : Ed d) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr⟩ hcont
  exact ⟨‖iteratedFDeriv ℝ j g w0‖, norm_nonneg _, fun w hw => hw0 hw⟩

private lemma iteratedFDeriv_comp_clm_of_open {G E F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {f : E → F} (hf : ContDiffOn ℝ ∞ f s)
    (g : G →L[ℝ] E) {x : G} (hx : g x ∈ s) (j : ℕ) :
    iteratedFDeriv ℝ j (f ∘ g) x =
      (iteratedFDeriv ℝ j f (g x)).compContinuousLinearMap (fun _ => g) := by
  have hpre : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  rw [← iteratedFDerivWithin_of_isOpen j hpre hx, ← iteratedFDerivWithin_of_isOpen j hs hx]
  exact g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hpre.uniqueDiffOn hx (by simp)

theorem eaChart_contDiff_bounds (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {R : ℝ} (_ : 0 < R) {u : Ed d} (_ : u ∈ Metric.closedBall (0 : Ed d) (c_ea d * R)),
        ContDiffAt ℝ ∞ (eaChart d z U R) u ∧
        (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (eaChart d z U R) u‖ ≤ C * R ^ (1 - (j : ℝ))) ∧
        ‖fderiv ℝ (eaChart d z U R) u - U.toContinuousLinearMap‖ ≤ C * (‖u‖ / R) ∧
        ‖(ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp (fderiv ℝ (eaChart d z U R) u) -
          ContinuousLinearMap.id ℝ (Ed d)‖ ≤ C * (‖u‖ ^ 2 / R ^ 2) := by
  have hc_lt : c_ea d < Real.sqrt (δ_ea d) := by unfold c_ea; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
  choose M hM_nn hM using fun j => exists_iteratedFDeriv_bound_closedBall
    (c_ea_pos d hd).le hc_lt (eaModel_contDiffOn d hd) j
  have hIcc_sub : Set.Icc (0 : ℝ) ((c_ea d) ^ 2) ⊆ Set.Ioo (-δ_ea d) (δ_ea d) := fun τ hτ => by
    have hsq : (c_ea d) ^ 2 = δ_ea d / 4 := by
      simp only [c_ea, div_pow, Real.sq_sqrt (delta_ea_pos d hd).le]; ring
    exact ⟨by linarith [hτ.1, delta_ea_pos d hd], by linarith [hτ.2, hsq, delta_ea_pos d hd]⟩
  obtain ⟨τ1, _, hτ1⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, sq_nonneg _⟩⟩
    ((((alpha_ea_contDiffOn d hd).deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn.mono hIcc_sub).abs)
  obtain ⟨τ2, _, hτ2⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, sq_nonneg _⟩⟩
    ((((beta_ea_contDiffOn d hd).deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn.mono hIcc_sub).abs)
  set Mα : ℝ := |deriv (α_ea d) τ1|
  set Mβ : ℝ := |deriv (β_ea d) τ2|
  set C : ℝ := 1 + (∑ j ∈ Finset.range (k + 1), M j) + 2 * Mα + 3 * Mβ
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j := Finset.sum_nonneg fun j _ => hM_nn j
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {z} hz {U} hUz {R} hR {u} hu => ?_⟩
  let J := frameIso d z hz U hUz
  set w : Ed d := R⁻¹ • u
  have hw_mem : w ∈ Metric.closedBall (0 : Ed d) (c_ea d) := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_le_iff₀ hR]
    exact hu
  have hw_le_c : ‖w‖ ≤ c_ea d := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_mem
  have hw_lt : ‖w‖ < Real.sqrt (δ_ea d) := lt_of_le_of_lt hw_le_c hc_lt
  have hu_lt : ‖u‖ < Real.sqrt (δ_ea d) * R := by
    have : ‖u‖ ≤ c_ea d * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    nlinarith
  have hchart_eq : eaChart d z U R = fun x => R • J (eaModel d (R⁻¹ • x)) :=
    funext fun x => eaChart_eq_scale_frame d z hz U hUz hR x
  have hmodel_cdAt : ContDiffAt ℝ ∞ (eaModel d) w :=
    (eaModel_contDiffOn d hd).contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hw_lt))
  have hchart_cdAt : ContDiffAt ℝ ∞ (eaChart d z U R) u := by
    rw [hchart_eq]
    exact (J.toContinuousLinearMap.contDiff.contDiffAt.comp u
      (hmodel_cdAt.comp u (contDiff_id.const_smul R⁻¹).contDiffAt)).const_smul R
  have hfd_chart := fderiv_eaChart_eq d hd hz hUz hR hu_lt
  have hw_sq_mem : ‖w‖ ^ 2 ∈ Set.Icc (0 : ℝ) ((c_ea d) ^ 2) := ⟨sq_nonneg _, by nlinarith [norm_nonneg w]⟩
  have hβ_sub : |β_ea d (‖w‖ ^ 2) - 1| ≤ Mβ * ‖w‖ ^ 2 := by
    have hftc : β_ea d (‖w‖ ^ 2) - β_ea d 0 = ∫ t in (0 : ℝ)..(‖w‖ ^ 2), deriv (β_ea d) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := β_ea d) (fun t ht => by
        rw [Set.uIcc_of_le (sq_nonneg ‖w‖)] at ht
        have hmem : t ∈ Set.Icc 0 ((c_ea d) ^ 2) := ⟨ht.1, ht.2.trans hw_sq_mem.2⟩
        exact (((beta_ea_contDiffOn d hd).contDiffAt (isOpen_Ioo.mem_nhds (hIcc_sub hmem))).differentiableAt
          (by simp)).hasDerivAt)
        ((((beta_ea_contDiffOn d hd).deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn.mono
          ((Set.Icc_subset_Icc_right hw_sq_mem.2).trans hIcc_sub)).intervalIntegrable_of_Icc
          (sq_nonneg ‖w‖))).symm
    rw [beta_ea_zero d hd] at hftc; rw [hftc]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ‖w‖ ^ 2)
      (f := deriv (β_ea d)) (C := Mβ) fun t ht => by
        rw [Set.uIoc_of_le (sq_nonneg ‖w‖)] at ht
        simpa [Real.norm_eq_abs] using hτ2 ⟨ht.1.le, ht.2.trans hw_sq_mem.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (sq_nonneg ‖w‖)] at hbd
    exact hbd
  have hw_le_one : ‖w‖ ≤ 1 := hw_le_c.trans <| by
    unfold c_ea
    have : Real.sqrt (δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [delta_ea_le d hd])
    linarith
  have hw_norm_eq : ‖w‖ = ‖u‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
  refine ⟨hchart_cdAt, ?_, ?_, ?_⟩
  · intro j _ hjk
    let Ls : Ed d →L[ℝ] Ed d := R⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
    have hinner_eq : iteratedFDeriv ℝ j (fun x : Ed d => eaModel d (R⁻¹ • x)) u =
        (R⁻¹) ^ j • iteratedFDeriv ℝ j (eaModel d) w := by
      change iteratedFDeriv ℝ j (eaModel d ∘ Ls) u = _
      have hLs_mem : Ls u ∈ Metric.ball (0 : Ed d) (Real.sqrt (δ_ea d)) := by
        simpa [Ls, w, Metric.mem_ball, dist_zero_right] using hw_lt
      rw [iteratedFDeriv_comp_clm_of_open Metric.isOpen_ball (eaModel_contDiffOn d hd) Ls hLs_mem j]
      refine ContinuousMultilinearMap.ext fun m => ?_
      simp [Ls, w, ContinuousMultilinearMap.map_smul_univ]
    have hcomp_cd : ContDiffAt ℝ j (fun x : Ed d => eaModel d (R⁻¹ • x)) u :=
      (hmodel_cdAt.comp u (contDiff_id.const_smul R⁻¹).contDiffAt).of_le (by simp)
    have hcdJ : ContDiffAt ℝ j (fun x : Ed d => J (eaModel d (R⁻¹ • x))) u :=
      J.toContinuousLinearMap.contDiff.contDiffAt.comp u hcomp_cd
    rw [hchart_eq, iteratedFDeriv_const_smul_apply' (i := j) (a := R) (x := u) hcdJ, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR]
    have hJnorm : ‖iteratedFDeriv ℝ j (fun x : Ed d => J (eaModel d (R⁻¹ • x))) u‖ =
        ‖iteratedFDeriv ℝ j (fun x : Ed d => eaModel d (R⁻¹ • x)) u‖ := by
      change ‖iteratedFDeriv ℝ j (J ∘ fun x : Ed d => eaModel d (R⁻¹ • x)) u‖ = _
      exact J.norm_iteratedFDeriv_comp_left _ _ _
    rw [hJnorm, hinner_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr hR) j)]
    have hMj_le : M j ≤ C := by
      have := Finset.single_le_sum (fun i _ => hM_nn i) (Finset.mem_range.mpr (by omega) : j ∈ Finset.range (k + 1))
      linarith [abs_nonneg (deriv (α_ea d) τ1), abs_nonneg (deriv (β_ea d) τ2)]
    have hpow : R * (R⁻¹) ^ j = R ^ (1 - (j : ℝ)) := by
      rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    calc R * ((R⁻¹) ^ j * ‖iteratedFDeriv ℝ j (eaModel d) w‖)
        = (R * (R⁻¹) ^ j) * ‖iteratedFDeriv ℝ j (eaModel d) w‖ := by ring
      _ ≤ (R * (R⁻¹) ^ j) * C := mul_le_mul_of_nonneg_left ((hM j w hw_mem).trans hMj_le) (by positivity)
      _ = C * R ^ (1 - (j : ℝ)) := by rw [hpow]; ring
  · have hJ_U0 : J.toContinuousLinearMap.comp (U0 d).toContinuousLinearMap = U.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun v => frameIso_apply_U0 d z hz U hUz v
    rw [hfd_chart, ← hJ_U0, ← ContinuousLinearMap.comp_sub, ← hw_norm_eq]
    have hJ_op : ‖J.toContinuousLinearMap.comp (fderiv ℝ (eaModel d) w - (U0 d).toContinuousLinearMap)‖ ≤
        ‖fderiv ℝ (eaModel d) w - (U0 d).toContinuousLinearMap‖ := by
      calc _ ≤ ‖J.toContinuousLinearMap‖ * ‖fderiv ℝ (eaModel d) w - (U0 d).toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right J.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
        _ = _ := one_mul _
    refine hJ_op.trans ((eaModel_fderiv_sub_norm_le_of_bounds d hd hw_lt).trans ?_)
    have hα_bd : |deriv (α_ea d) (‖w‖ ^ 2)| ≤ Mα := hτ1 hw_sq_mem
    have hβ_bd : |deriv (β_ea d) (‖w‖ ^ 2)| ≤ Mβ := hτ2 hw_sq_mem
    have hw2_le : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    nlinarith [norm_nonneg w, abs_nonneg (deriv (α_ea d) τ1), abs_nonneg (deriv (β_ea d) τ2)]
  · rw [hfd_chart, show ‖u‖ ^ 2 / R ^ 2 = ‖w‖ ^ 2 by rw [hw_norm_eq, div_pow]]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have heval : ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp
        (J.toContinuousLinearMap.comp (fderiv ℝ (eaModel d) w)) -
        ContinuousLinearMap.id ℝ (Ed d)) v =
        (2 * deriv (β_ea d) (‖w‖ ^ 2) * ⟪w, v⟫_ℝ) • w + (β_ea d (‖w‖ ^ 2) - 1) • v := by
      have hJz : J (z0 d) = z := frameIso_apply_z0 d z hz U hUz
      have hJU : ∀ x, J (U0 d x) = U x := frameIso_apply_U0 d z hz U hUz
      have hJfd : J (fderiv ℝ (eaModel d) w v) =
          (2 * deriv (α_ea d) (‖w‖ ^ 2) * ⟪w, v⟫_ℝ) • z +
          (2 * deriv (β_ea d) (‖w‖ ^ 2) * ⟪w, v⟫_ℝ) • U w +
          β_ea d (‖w‖ ^ 2) • U v := by
        rw [eaModel_fderiv_apply d hd hw_lt, J.map_add, J.map_add, J.map_smul, J.map_smul, J.map_smul,
          hJz, hJU, hJU]
      change ContinuousLinearMap.adjoint U.toContinuousLinearMap (J (fderiv ℝ (eaModel d) w v)) - v = _
      simp only [hJfd, map_add, map_smul, adjoint_U_apply_z z U hUz, adjoint_U_apply_U,
        smul_zero, zero_add, sub_smul, one_smul]
      abel
    rw [heval]
    have hcs := abs_real_inner_le_norm w v
    have h1 : ‖(2 * deriv (β_ea d) (‖w‖ ^ 2) * ⟪w, v⟫_ℝ) • w‖ ≤ 2 * Mβ * ‖w‖ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num)]
      have hβ_bd : |deriv (β_ea d) (‖w‖ ^ 2)| ≤ Mβ := hτ2 hw_sq_mem
      calc 2 * |deriv (β_ea d) (‖w‖ ^ 2)| * |⟪w, v⟫_ℝ| * ‖w‖
          ≤ 2 * Mβ * (‖w‖ * ‖v‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hβ_bd (by norm_num)) hcs
              (abs_nonneg _) (by positivity)) (norm_nonneg w)
        _ = 2 * Mβ * ‖w‖ ^ 2 * ‖v‖ := by ring
    have h2 : ‖(β_ea d (‖w‖ ^ 2) - 1) • v‖ ≤ Mβ * ‖w‖ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hβ_sub (norm_nonneg v)
    have htri := norm_add_le ((2 * deriv (β_ea d) (‖w‖ ^ 2) * ⟪w, v⟫_ℝ) • w) ((β_ea d (‖w‖ ^ 2) - 1) • v)
    have hC_ge : 3 * Mβ ≤ C := by linarith [abs_nonneg (deriv (α_ea d) τ1)]
    have hC_mul : 3 * Mβ * (‖w‖ ^ 2 * ‖v‖) ≤ C * (‖w‖ ^ 2 * ‖v‖) :=
      mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (sq_nonneg ‖w‖) (norm_nonneg v))
    linarith

theorem eaChartInv_eaChart (d : ℕ) (hd : 2 ≤ d) (z : Amb d)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : u ∈ Metric.closedBall (0 : Ed d) (c_ea d * R)) :
    eaChartInv d z U R (eaChart d z U R u) = u := by
  have h := delta_ea_spec d hd
  have hτ_lt : ‖u‖ ^ 2 / R ^ 2 < δ_ea d := by
    have h1 : ‖u‖ ≤ c_ea d * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have h3 : (c_ea d) ^ 2 = δ_ea d / 4 := by simp only [c_ea, div_pow, Real.sq_sqrt h.δ_pos.le]; ring
    rw [div_lt_iff₀ (sq_pos_of_pos hR)]
    nlinarith [norm_nonneg u, c_ea_pos d hd, h.δ_pos, sq_pos_of_pos hR]
  have hτ_mem : ‖u‖ ^ 2 / R ^ 2 ∈ Set.Ioo (-δ_ea d) (δ_ea d) :=
    ⟨by linarith [h.δ_pos, show 0 ≤ ‖u‖ ^ 2 / R ^ 2 by positivity], hτ_lt⟩
  have hw : ContinuousLinearMap.adjoint U.toContinuousLinearMap (eaChart d z U R u) =
      β_ea d (‖u‖ ^ 2 / R ^ 2) • u := by
    dsimp only [eaChart]
    rw [map_add, map_smul, map_smul, adjoint_U_apply_z z U hUz, smul_zero, zero_add, adjoint_U_apply_U]
  have hwnorm : ‖β_ea d (‖u‖ ^ 2 / R ^ 2) • u‖ ^ 2 / R ^ 2 = eaRho d (‖u‖ ^ 2 / R ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, eaRho]; ring
  have hβ_pos : 0 < β_ea d (‖u‖ ^ 2 / R ^ 2) := beta_ea_pos d hd ⟨by positivity, hτ_lt⟩
  dsimp only [eaChartInv]
  rw [hw, hwnorm, gamma_ea, h.ri_left _ hτ_mem, smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]

theorem eaChart_eaChartInv (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {x : Amb d} (hx_norm : ‖x‖ = R) (hx_close : ‖x - R • z‖ < c_ea' d * R) :
    eaChart d z U R (eaChartInv d z U R x) = x ∧
      ‖eaChartInv d z U R x‖ < c_ea d * R := by
  have h := delta_ea_spec d hd
  set w : Ed d := ContinuousLinearMap.adjoint U.toContinuousLinearMap x
  have hw_le : ‖w‖ < c_ea' d * R := by
    have hwx : w = ContinuousLinearMap.adjoint U.toContinuousLinearMap (x - R • z) := by
      dsimp only [w]; rw [map_sub, map_smul, adjoint_U_apply_z z U hUz, smul_zero, sub_zero]
    rw [hwx]
    have hadj : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact U.norm_toContinuousLinearMap_le
    calc _ ≤ ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ * ‖x - R • z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - R • z‖ := mul_le_mul_of_nonneg_right hadj (norm_nonneg _)
      _ < c_ea' d * R := by simpa using hx_close
  set s : ℝ := ‖w‖ ^ 2 / R ^ 2
  have hs_lt16 : s < δ_ea d / 16 := by
    dsimp only [s]; rw [div_lt_iff₀ (sq_pos_of_pos hR)]
    have h1 : ‖w‖ ^ 2 < (c_ea' d * R) ^ 2 := by nlinarith [norm_nonneg w, hw_le]
    have h2 : (c_ea' d) ^ 2 = δ_ea d / 16 := by
      simp only [c_ea', c_ea, div_pow, Real.sq_sqrt h.δ_pos.le]; ring
    rwa [mul_pow, h2] at h1
  have hs_mem : s ∈ Set.Ioo (-δ_ea d) (δ_ea d) := ⟨by linarith [h.δ_pos, show 0 ≤ s by positivity], by linarith [h.δ_pos]⟩
  set τ : ℝ := eaRhoInv d s
  have hτ_abs : |τ| ≤ 2 * s := by simpa [abs_of_nonneg (show 0 ≤ s by positivity)] using h.ri_lip s hs_mem
  have hτ_lt4 : τ < δ_ea d / 4 := by linarith [(abs_le.mp hτ_abs).2, hs_lt16, h.δ_pos]
  have hτ_mem : τ ∈ Set.Ioo (-δ_ea d) (δ_ea d) := ⟨by linarith [(abs_le.mp hτ_abs).1, h.δ_pos, hs_lt16], by linarith [h.δ_pos]⟩
  have hrho_τ : τ * (β_ea d τ) ^ 2 = s := h.ri_right s hs_mem
  have hβ_pos : 0 < β_ea d τ := lt_of_lt_of_le (by norm_num) (h.β_ge τ hτ_mem)
  have hτ_nn : 0 ≤ τ := by
    by_contra hneg; push Not at hneg
    linarith [mul_neg_of_neg_of_pos hneg (sq_pos_of_pos hβ_pos), show 0 ≤ s by positivity]
  set u : Ed d := eaChartInv d z U R x
  have hu_eq : u = (β_ea d τ)⁻¹ • w := rfl
  have hu_norm_sq : ‖u‖ ^ 2 / R ^ 2 = τ := by
    rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ_pos), mul_pow, inv_pow]
    have h1 : (β_ea d τ) ^ 2 ≠ 0 := (sq_pos_of_pos hβ_pos).ne'
    calc ((β_ea d τ) ^ 2)⁻¹ * ‖w‖ ^ 2 / R ^ 2 = ((β_ea d τ) ^ 2)⁻¹ * s := by dsimp only [s]; ring
      _ = ((β_ea d τ) ^ 2)⁻¹ * (τ * (β_ea d τ) ^ 2) := by rw [hrho_τ]
      _ = τ := by field_simp [h1]
  have hu_lt : ‖u‖ < c_ea d * R := by
    have hc2 : (c_ea d) ^ 2 = δ_ea d / 4 := by simp only [c_ea, div_pow, Real.sq_sqrt h.δ_pos.le]; ring
    have hsq : ‖u‖ ^ 2 < (c_ea d * R) ^ 2 := by
      rw [mul_pow, hc2, show ‖u‖ ^ 2 = τ * R ^ 2 by rw [← hu_norm_sq]; field_simp [(sq_pos_of_pos hR).ne']]
      exact mul_lt_mul_of_pos_right hτ_lt4 (sq_pos_of_pos hR)
    nlinarith [norm_nonneg u, mul_pos (c_ea_pos d hd) hR]
  refine ⟨?_, hu_lt⟩
  have hdecomp := orth_decomp_amb z hz U hUz x
  have hxz_pos : 0 < ⟪x, z⟫_ℝ := by
    have hsub_sq : ‖x - R • z‖ ^ 2 = 2 * R ^ 2 - 2 * R * ⟪x, z⟫_ℝ := by
      rw [norm_sub_sq_real, hx_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hz, mul_one,
        inner_smul_right]; ring
    have hc'_le : c_ea' d ≤ 1 / 4 := by
      unfold c_ea' c_ea
      have : Real.sqrt (δ_ea d) ≤ 1 / 2 := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_le_sqrt h.δ_le
      linarith
    have hlt_R : ‖x - R • z‖ < R := lt_of_lt_of_le hx_close (by nlinarith)
    have hlt_R2 : ‖x - R • z‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (x - R • z)]
    have h2R : 0 < 2 * R * ⟪x, z⟫_ℝ := by nlinarith [sq_pos_of_pos hR]
    nlinarith
  have hsq_xz : ⟪x, z⟫_ℝ ^ 2 = (R * α_ea d τ) ^ 2 := by
    have hnorm_d : ‖x‖ ^ 2 = ⟪x, z⟫_ℝ ^ 2 + ‖w‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs, U.norm_map,
        inner_smul_left, real_inner_comm (U w) z, hUz w, mul_zero, mul_zero, add_zero]
    have hαβ := alpha_beta_ea_sq_sum d hd ⟨hτ_nn, hτ_mem.2⟩
    have hw2 : ‖w‖ ^ 2 = R ^ 2 * (τ * (β_ea d τ) ^ 2) := by
      rw [hrho_τ]; dsimp only [s]; field_simp [(sq_pos_of_pos hR).ne']
    rw [hx_norm, hw2] at hnorm_d
    linear_combination -hnorm_d - R ^ 2 * hαβ
  have hxz_eq : R * α_ea d τ = ⟪x, z⟫_ℝ := by
    nlinarith [mul_pos hR (alpha_ea_pos d hd ⟨hτ_nn, hτ_mem.2⟩)]
  dsimp only [eaChart]
  rw [hu_norm_sq, hxz_eq, hu_eq, map_smul, smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul]
  exact hdecomp.symm

theorem eaChartInv_contDiff_bounds (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {R : ℝ} (_ : 0 < R) {x : Amb d} (_ : ‖x - R • z‖ ≤ c_ea' d * R),
        ContDiffAt ℝ ∞ (eaChartInv d z U R) x ∧
        (∀ j, 1 ≤ j → j ≤ k →
          ‖iteratedFDeriv ℝ j (eaChartInv d z U R) x‖ ≤ C * R ^ (1 - (j : ℝ))) := by
  have h := delta_ea_spec d hd
  have hmodelInv_cd : ContDiffOn ℝ ∞ (eaModelInv d) (Metric.ball (0 : Ed d) (Real.sqrt (δ_ea d))) :=
    (h.gamma_cd.comp (contDiff_norm_sq ℝ).contDiffOn fun w hw => by
      simp only [Metric.mem_ball, dist_zero_right] at hw
      have h1 : ‖w‖ ^ 2 < (Real.sqrt (δ_ea d)) ^ 2 := by nlinarith [norm_nonneg w, hw]
      rw [Real.sq_sqrt h.δ_pos.le] at h1
      exact ⟨by nlinarith [h.δ_pos], h1⟩).smul contDiffOn_id
  have hc'_lt : c_ea' d < Real.sqrt (δ_ea d) := by
    unfold c_ea' c_ea; linarith [Real.sqrt_pos.mpr h.δ_pos]
  choose M hM_nn hM using fun j => exists_iteratedFDeriv_bound_closedBall
    (c_ea'_pos d hd).le hc'_lt hmodelInv_cd j
  set C : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), M j
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j := Finset.sum_nonneg fun j _ => hM_nn j
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun {z} _ {U} hUz {R} hR {x} hx => ?_⟩
  let A : Amb d →L[ℝ] Ed d := ContinuousLinearMap.adjoint U.toContinuousLinearMap
  have hA_le : ‖A‖ ≤ 1 := by
    dsimp only [A]; rw [LinearIsometryEquiv.norm_map]; exact U.norm_toContinuousLinearMap_le
  set w : Ed d := R⁻¹ • A x
  have hw_mem : w ∈ Metric.closedBall (0 : Ed d) (c_ea' d) := by
    have hAx : A x = A (x - R • z) := by
      dsimp only [A]; rw [map_sub, map_smul, adjoint_U_apply_z z U hUz, smul_zero, sub_zero]
    simp only [Metric.mem_closedBall, dist_zero_right, w]
    rw [hAx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_le_iff₀ hR]
    calc ‖A (x - R • z)‖ ≤ ‖A‖ * ‖x - R • z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - R • z‖ := mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)
      _ ≤ c_ea' d * R := by simpa using hx
  have hinv_eq : eaChartInv d z U R = fun y => R • (eaModelInv d ∘ (R⁻¹ • A)) y := funext fun y => by
    dsimp only [eaChartInv, eaModelInv, Function.comp_apply, A]
    have hnorm : ‖(R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap) y‖ ^ 2 =
        ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap y‖ ^ 2 / R ^ 2 := by
      rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), mul_pow, inv_pow, div_eq_inv_mul]
    rw [hnorm, FunLike.coe_smul, Pi.smul_apply, smul_smul, smul_smul]
    congr 1; field_simp [hR.ne']
  have hcdAt_w : ContDiffAt ℝ ∞ (eaModelInv d) w :=
    hmodelInv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by
      have : ‖w‖ ≤ c_ea' d := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_mem
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt this hc'_lt))
  refine ⟨by rw [hinv_eq]; exact (hcdAt_w.comp x (R⁻¹ • A).contDiff.contDiffAt).const_smul R,
    fun j _ hjk => ?_⟩
  rw [hinv_eq]
  have hcd_comp : ContDiffAt ℝ j (eaModelInv d ∘ (R⁻¹ • A)) x :=
    (hcdAt_w.comp x (R⁻¹ • A).contDiff.contDiffAt).of_le (by simp)
  have hLA_mem : (R⁻¹ • A) x ∈ Metric.ball (0 : Ed d) (Real.sqrt (δ_ea d)) := by
    have : ‖w‖ ≤ c_ea' d := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_mem
    simpa [w, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt this hc'_lt
  rw [iteratedFDeriv_const_smul_apply' (i := j) (a := R) (x := x) hcd_comp,
    iteratedFDeriv_comp_clm_of_open Metric.isOpen_ball hmodelInv_cd (R⁻¹ • A) hLA_mem j,
    norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hL_norm : ‖R⁻¹ • A‖ ≤ R⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    nlinarith [inv_pos.mpr hR]
  have hprod : ∏ _ : Fin j, ‖R⁻¹ • A‖ ≤ (R⁻¹) ^ j := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hL_norm j
  have hMj_le : M j ≤ C := by
    have := Finset.single_le_sum (fun i _ => hM_nn i) (Finset.mem_range.mpr (by omega) : j ∈ Finset.range (k + 1))
    linarith
  have hpow : R * (R⁻¹) ^ j = R ^ (1 - (j : ℝ)) := by
    rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  calc R * ‖(iteratedFDeriv ℝ j (eaModelInv d) ((R⁻¹ • A) x)).compContinuousLinearMap (fun _ => R⁻¹ • A)‖
      ≤ R * (‖iteratedFDeriv ℝ j (eaModelInv d) w‖ * ∏ _ : Fin j, ‖R⁻¹ • A‖) :=
        mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) hR.le
    _ ≤ R * (C * (R⁻¹) ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ((hM j w hw_mem).trans hMj_le) hprod
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC_pos.le) hR.le
    _ = C * R ^ (1 - (j : ℝ)) := by rw [← hpow]; ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
