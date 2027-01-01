import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev

open MeasureTheory Filter Topology BigOperators

namespace GeoFreeBdy
namespace TorusH

noncomputable abbrev twoPi : ℝ := 2 * Real.pi

lemma twoPi_pos : 0 < twoPi := by unfold twoPi; positivity

instance : Fact (0 < twoPi) := ⟨twoPi_pos⟩

/-- 1D Fourier mode `e^{i n x}`. -/
noncomputable def e1 (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (x : ℂ))

/-- 2D Fourier mode `e^{i (k₁ x + k₂ y)}`. -/
noncomputable def e2 (k : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  e1 k.1 p.1 * e1 k.2 p.2

lemma norm_e1 (n : ℤ) (x : ℝ) : ‖e1 n x‖ = 1 := by
  unfold e1
  rw [show Complex.I * ((n : ℝ) : ℂ) * (x : ℂ) = (((n : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma norm_e2 (k : ℤ × ℤ) (p : ℝ × ℝ) : ‖e2 k p‖ = 1 := by
  unfold e2; rw [norm_mul, norm_e1, norm_e1, mul_one]

lemma e1_zero (x : ℝ) : e1 0 x = 1 := by unfold e1; simp

lemma e1_add (m n : ℤ) (x : ℝ) : e1 (m + n) x = e1 m x * e1 n x := by
  unfold e1; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e1_neg (n : ℤ) (x : ℝ) : e1 (-n) x = (e1 n x)⁻¹ := by
  unfold e1; rw [← Complex.exp_neg]; congr 1; push_cast; ring

lemma e1_per (n : ℤ) (x : ℝ) : e1 n (x + twoPi) = e1 n x := by
  unfold e1 twoPi
  rw [show Complex.I * ((n : ℝ) : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * ((n : ℝ) : ℂ) * (x : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma e2_add (j k : ℤ × ℤ) (p : ℝ × ℝ) : e2 (j + k) p = e2 j p * e2 k p := by
  unfold e2; simp only [Prod.fst_add, Prod.snd_add, e1_add]; ring

lemma e2_per (k : ℤ × ℤ) (x y : ℝ) :
    e2 k (x + twoPi, y) = e2 k (x, y) ∧ e2 k (x, y + twoPi) = e2 k (x, y) := by
  unfold e2; exact ⟨by rw [e1_per], by rw [e1_per]⟩

lemma e1_eq_fourier (n : ℤ) (x : ℝ) : e1 n x = fourier n (x : AddCircle twoPi) := by
  rw [fourier_coe_apply]; unfold e1 twoPi; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast; field_simp [hpi]

lemma hasDerivAt_e1 (n : ℤ) (x : ℝ) :
    HasDerivAt (e1 n) (Complex.I * ((n : ℝ) : ℂ) * e1 n x) x := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((n : ℝ) : ℂ) * (t : ℂ))
      (Complex.I * ((n : ℝ) : ℂ)) x := by
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
    simpa [mul_one] using hd.const_mul (Complex.I * ((n : ℝ) : ℂ))
  have hc := Complex.hasDerivAt_exp (Complex.I * ((n : ℝ) : ℂ) * (x : ℂ))
  have hr : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (x : ℂ)) * (Complex.I * ((n : ℝ) : ℂ))) x := by
    have hcomp := (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  exact hr.congr_deriv (mul_comm _ _)

lemma contDiff_e1 (n : ℤ) : ContDiff ℝ smTop (e1 n) := by
  unfold e1
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma contDiff_e2 (k : ℤ × ℤ) : ContDiff ℝ smTop (e2 k) :=
  ((contDiff_e1 k.1).comp contDiff_fst).mul ((contDiff_e1 k.2).comp contDiff_snd)

lemma integral_e1 (n : ℤ) :
    ∫ x in (0 : ℝ)..twoPi, e1 n x = if n = 0 then (twoPi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [e1_zero, twoPi]
  · simp only [hn, ↓reduceIte]
    have hne : Complex.I * ((n : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (Complex.I * ((n : ℝ) : ℂ))⁻¹ * e1 n x) (f' := e1 n)
      (fun x _ => ((hasDerivAt_e1 n x).const_mul (Complex.I * ((n : ℝ) : ℂ))⁻¹).congr_deriv
        (by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]))
      ((contDiff_e1 n).continuous.intervalIntegrable 0 twoPi)
    rw [hftc, show e1 n twoPi = e1 n 0 by simpa using e1_per n 0, sub_self]

/-- 1D Fourier coefficient on `[0, 2π]`. -/
noncomputable def fcoeff1 (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  (twoPi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..twoPi, e1 (-n) x * g x

lemma fcoeff1_eq_fourierCoeffOn (g : ℝ → ℂ) (n : ℤ) :
    fcoeff1 g n = fourierCoeffOn twoPi_pos g n := by
  rw [fourierCoeffOn_eq_integral, fcoeff1]
  simp only [sub_zero, Complex.real_smul, one_div]
  rw [show ((twoPi⁻¹ : ℝ) : ℂ) = (twoPi : ℂ)⁻¹ by push_cast; rfl]
  refine congrArg ((twoPi : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun x _ => ?_)
  have h1 : fourier (-n) (x : AddCircle (twoPi - 0)) = e1 (-n) x := by
    rw [fourier_coe_apply]; unfold e1 twoPi; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast; field_simp [hpi]; ring
  rw [h1, smul_eq_mul]

lemma fcoeff1_e1 (m n : ℤ) : fcoeff1 (e1 m) n = if m = n then 1 else 0 := by
  unfold fcoeff1
  have : ∫ x in (0 : ℝ)..twoPi, e1 (-n) x * e1 m x = ∫ x in (0 : ℝ)..twoPi, e1 (m - n) x :=
    intervalIntegral.integral_congr fun x _ => by rw [← e1_add, show -n + m = m - n by omega]
  rw [this, integral_e1]
  by_cases h : m = n
  · subst h
    have hne : (twoPi : ℂ) ≠ 0 := by exact_mod_cast twoPi_pos.ne'
    simp only [sub_self, ↓reduceIte, inv_mul_cancel₀ hne]
  · simp [h, sub_eq_zero.not.mpr h]

lemma fcoeff1_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Set.Ioc 0 twoPi)] g) :
    fcoeff1 f = fcoeff1 g := by
  funext n; rw [fcoeff1_eq_fourierCoeffOn, fcoeff1_eq_fourierCoeffOn, fourierCoeffOn_congr_ae twoPi_pos h]

lemma hasSum_sq_fcoeff1 {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 twoPi))) :
    HasSum (fun n : ℤ => ‖fcoeff1 g n‖ ^ 2) (twoPi⁻¹ * ∫ x in (0 : ℝ)..twoPi, ‖g x‖ ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn twoPi_pos hg
  simpa only [fcoeff1_eq_fourierCoeffOn, sub_zero, smul_eq_mul] using h

lemma fcoeff1_deriv {g g' : ℝ → ℂ} (hper : g twoPi = g 0)
    (hd : ∀ x ∈ Set.uIcc 0 twoPi, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Set.uIcc 0 twoPi)) (n : ℤ) :
    fcoeff1 g' n = Complex.I * ((n : ℝ) : ℂ) * fcoeff1 g n := by
  unfold fcoeff1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := e1 (-n)) (u' := fun x => Complex.I * (((-n : ℤ) : ℝ) : ℂ) * e1 (-n) x)
    (v := g) (v' := g')
    (fun x _ => hasDerivAt_e1 (-n) x) hd
    ((contDiff_e1 (-n)).continuous.const_mul _ |>.intervalIntegrable 0 twoPi)
    hg'.intervalIntegrable
  have hbd : e1 (-n) twoPi * g twoPi - e1 (-n) 0 * g 0 = 0 := by
    rw [show e1 (-n) twoPi = e1 (-n) 0 by simpa using e1_per (-n) 0, hper, sub_self]
  rw [hbd, zero_sub] at hibp
  rw [hibp, show ∫ x in (0 : ℝ)..twoPi, Complex.I * (((-n : ℤ) : ℝ) : ℂ) * e1 (-n) x * g x =
      -(Complex.I * ((n : ℝ) : ℂ)) * ∫ x in (0 : ℝ)..twoPi, e1 (-n) x * g x by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by push_cast; ring]
  ring

/-- 2D product measure on the torus square `(0, 2π]²`. -/
noncomputable abbrev μT2 : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc 0 twoPi)).prod (volume.restrict (Set.Ioc 0 twoPi))

lemma μT2_eq_restrict : μT2 = (volume.prod volume).restrict (Set.Ioc 0 twoPi ×ˢ Set.Ioc 0 twoPi) :=
  Measure.prod_restrict (Set.Ioc 0 twoPi) (Set.Ioc 0 twoPi)

instance : IsFiniteMeasure μT2 := by
  unfold μT2
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) twoPi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

lemma ae_mem_μT2 : ∀ᵐ p ∂μT2, p ∈ Set.Ioc (0 : ℝ) twoPi ×ˢ Set.Ioc (0 : ℝ) twoPi := by
  rw [μT2_eq_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

lemma integrable_μT2_of_cont {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : Continuous f) : Integrable f μT2 := by
  rw [μT2_eq_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma memLp_μT2_of_cont {f : ℝ × ℝ → ℂ} (hf : Continuous f) : MemLp f 2 μT2 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_mem_μT2] with p hp
  exact hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩

lemma memLp_e2 (k : ℤ × ℤ) : MemLp (e2 k) 2 μT2 :=
  MemLp.of_bound (contDiff_e2 k).continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => (norm_e2 k p).le)

lemma integrable_e2_mul {f : ℝ × ℝ → ℂ} (hf : Integrable f μT2) (k : ℤ × ℤ) :
    Integrable (fun p => e2 k p * f p) μT2 :=
  hf.norm.mono' ((contDiff_e2 k).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => by rw [norm_mul, norm_e2, one_mul])

lemma norm_sq_Lp_eq_integral (f : Lp ℂ 2 μT2) : ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μT2 := by
  have h := congrArg RCLike.re (@L2.inner_def (ℝ × ℝ) ℂ ℂ _ _ _ _ _ f f)
  rw [← integral_re (L2.integrable_inner f f)] at h
  simp only [← norm_sq_eq_re_inner] at h
  exact h

/-- 2D Fourier coefficient on `(0, 2π]²`. -/
noncomputable def fcoeff2 (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  ((twoPi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, e2 (-k) p * f p ∂μT2

lemma fcoeff2_eq_iter {f : ℝ × ℝ → ℂ} (hf : Integrable f μT2) (k : ℤ × ℤ) :
    fcoeff2 f k = fcoeff1 (fun x => fcoeff1 (fun y => f (x, y)) k.2) k.1 := by
  have hint := integrable_e2_mul hf (-k)
  unfold fcoeff2 fcoeff1
  rw [integral_prod _ hint]
  simp only [← intervalIntegral.integral_of_le twoPi_pos.le]
  have h1 : ∀ x : ℝ, ∫ y in (0 : ℝ)..twoPi, e2 (-k) (x, y) * f (x, y) =
      e1 (-k.1) x * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * f (x, y) := fun x => by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by unfold e2; simp only [Prod.fst_neg, Prod.snd_neg]; ring
  simp_rw [h1]
  rw [show (fun x : ℝ => e1 (-k.1) x * ((twoPi : ℂ)⁻¹ * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * f (x, y))) =
      fun x : ℝ => (twoPi : ℂ)⁻¹ * (e1 (-k.1) x * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * f (x, y))
      by ext x; ring, intervalIntegral.integral_const_mul]
  push_cast; ring

lemma fcoeff2_congr_ae {f g : ℝ × ℝ → ℂ} (h : f =ᵐ[μT2] g) : fcoeff2 f = fcoeff2 g := by
  funext k; unfold fcoeff2; congr 1
  exact integral_congr_ae (h.mono fun p hp => by dsimp only; rw [hp])

lemma fcoeff2_add {f g : ℝ × ℝ → ℂ} (hf : Integrable f μT2) (hg : Integrable g μT2) (k : ℤ × ℤ) :
    fcoeff2 (fun p => f p + g p) k = fcoeff2 f k + fcoeff2 g k := by
  unfold fcoeff2
  have : ∫ p, e2 (-k) p * (f p + g p) ∂μT2 =
      (∫ p, e2 (-k) p * f p ∂μT2) + ∫ p, e2 (-k) p * g p ∂μT2 :=
    (integral_congr_ae (Filter.Eventually.of_forall fun p => mul_add _ _ _)).trans
      (integral_add (integrable_e2_mul hf (-k)) (integrable_e2_mul hg (-k)))
  rw [this, mul_add]

lemma fcoeff2_smul (c : ℂ) (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fcoeff2 (fun p => c * f p) k = c * fcoeff2 f k := by
  unfold fcoeff2
  rw [show (fun p => e2 (-k) p * (c * f p)) = fun p => c * (e2 (-k) p * f p) by ext p; ring,
    integral_const_mul]; ring

lemma fcoeff2_sub {f g : ℝ × ℝ → ℂ} (hf : Integrable f μT2) (hg : Integrable g μT2) (k : ℤ × ℤ) :
    fcoeff2 (fun p => f p - g p) k = fcoeff2 f k - fcoeff2 g k := by
  have h1 := fcoeff2_add hf (hg.const_mul (-1)) k
  have h2 := fcoeff2_smul (-1) g k
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h1.trans (congrArg (fcoeff2 f k + ·) h2)

lemma fcoeff2_e2 (j k : ℤ × ℤ) : fcoeff2 (e2 j) k = if j = k then 1 else 0 := by
  rw [fcoeff2_eq_iter (integrable_μT2_of_cont (contDiff_e2 j).continuous)]
  have hinner : ∀ x : ℝ, fcoeff1 (fun y => e2 j (x, y)) k.2 = e1 j.1 x * if j.2 = k.2 then 1 else 0 := fun x => by
    unfold e2 fcoeff1
    have : ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * (e1 j.1 x * e1 j.2 y) =
        e1 j.1 x * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * e1 j.2 y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [this, mul_left_comm]
    exact congrArg (e1 j.1 x * ·) (fcoeff1_e1 j.2 k.2)
  simp_rw [hinner]
  by_cases h2 : j.2 = k.2
  · simp only [h2, ↓reduceIte, mul_one, fcoeff1_e1]
    by_cases h1 : j.1 = k.1
    · have hjk : j = k := Prod.ext h1 h2; simp [hjk]
    · simp [h1, show j ≠ k from fun h => h1 (congrArg Prod.fst h)]
  · simp [h2, fcoeff1, show j ≠ k from fun h => h2 (congrArg Prod.snd h)]

private lemma int_finset_sum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a => ∑ b ∈ s, f b a) μ ∧ ∫ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using integrable_zero α ℝ μ, by simp⟩
  | @insert x t hx ih =>
    have hfx : Integrable (f x) μ := hf x (Finset.mem_insert_self x t)
    have ⟨hst, hsi⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    exact ⟨(hfx.add hst).congr (Filter.Eventually.of_forall fun a => (Finset.sum_insert hx).symm),
      by simpa only [Finset.sum_insert hx] using (integral_add hfx hst).trans (congrArg (∫ a, f x a ∂μ + ·) hsi)⟩

private lemma int_finset_sum_c {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℂ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a => ∑ b ∈ s, f b a) μ ∧ ∫ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using integrable_zero α ℂ μ, by simp⟩
  | @insert x t hx ih =>
    have hfx : Integrable (f x) μ := hf x (Finset.mem_insert_self x t)
    have ⟨hst, hsi⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    exact ⟨(hfx.add hst).congr (Filter.Eventually.of_forall fun a => (Finset.sum_insert hx).symm),
      by simpa only [Finset.sum_insert hx] using (integral_add hfx hst).trans (congrArg (∫ a, f x a ∂μ + ·) hsi)⟩

/-- 2D Parseval identity on `(0, 2π]²`. -/
lemma hasSum_sq_fcoeff2 {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 μT2) :
    HasSum (fun k : ℤ × ℤ => ‖fcoeff2 f k‖ ^ 2) ((twoPi ^ 2)⁻¹ * ∫ p, ‖f p‖ ^ 2 ∂μT2) := by
  let g : ℝ × ℝ → ℂ := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg_ae : f =ᵐ[μT2] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_lp : MemLp g 2 μT2 := hf.ae_eq hfg_ae
  suffices h : HasSum (fun k : ℤ × ℤ => ‖fcoeff2 g k‖ ^ 2) ((twoPi ^ 2)⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2) by
    have h1 := fcoeff2_congr_ae hfg_ae
    have h2 : ∫ p, ‖f p‖ ^ 2 ∂μT2 = ∫ p, ‖g p‖ ^ 2 ∂μT2 :=
      integral_congr_ae (hfg_ae.mono fun p hp => congrArg (fun z : ℂ => ‖z‖ ^ 2) hp)
    rw [h1, h2]; exact h
  have hg_int : Integrable g μT2 := hg_lp.integrable one_le_two
  have hg_sq : Integrable (fun p : ℝ × ℝ => ‖g p‖ ^ 2) μT2 := hg_lp.norm.integrable_sq
  have h_ae_mem : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 twoPi),
      MemLp (fun y => g (x, y)) 2 (volume.restrict (Set.Ioc 0 twoPi)) := by
    filter_upwards [((integrable_prod_iff hg_sq.aestronglyMeasurable).mp hg_sq).1] with x hx
    exact (memLp_norm_iff (hg_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable).mp
      ((memLp_two_iff_integrable_sq ((hg_sm.comp_measurable measurable_prodMk_left).norm).aestronglyMeasurable).mpr hx)
  have h_slice : ∀ k2 : ℤ, MemLp (fun x => fcoeff1 (fun y => g (x, y)) k2) 2
      (volume.restrict (Set.Ioc 0 twoPi)) := fun k2 => by
    have hprod_i := integrable_e2_mul hg_int (0, -k2)
    have hbd_int : Integrable (fun x => fcoeff1 (fun y => g (x, y)) k2) (volume.restrict (Set.Ioc 0 twoPi)) := by
      refine (hprod_i.integral_prod_left.const_mul (twoPi : ℂ)⁻¹).congr
        (Filter.Eventually.of_forall fun x => ?_)
      unfold fcoeff1; simp only [intervalIntegral.integral_of_le twoPi_pos.le]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun y _ => by simp [e2, e1_zero]
    refine (memLp_norm_iff hbd_int.aestronglyMeasurable).mp
      ((memLp_two_iff_integrable_sq hbd_int.aestronglyMeasurable.norm).mpr ?_)
    refine (hg_sq.integral_prod_left.const_mul twoPi⁻¹).mono' (hbd_int.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [h_ae_mem] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hpx := hasSum_sq_fcoeff1 hx
    simp only [intervalIntegral.integral_of_le twoPi_pos.le] at hpx
    exact (hpx.summable.le_tsum k2 (fun _ _ => sq_nonneg _)).trans_eq hpx.tsum_eq
  have hrow : ∀ k2 : ℤ,
      HasSum (fun k1 : ℤ => ‖fcoeff2 g (k1, k2)‖ ^ 2)
        (twoPi⁻¹ * ∫ x in Set.Ioc 0 twoPi, ‖fcoeff1 (fun y => g (x, y)) k2‖ ^ 2) := fun k2 => by
    have h := hasSum_sq_fcoeff1 (h_slice k2)
    simp only [intervalIntegral.integral_of_le twoPi_pos.le] at h
    exact h.congr_fun fun k1 => by rw [fcoeff2_eq_iter hg_int (k1, k2)]
  have hsum_k2 : HasSum (fun k2 : ℤ => twoPi⁻¹ * ∫ x in Set.Ioc 0 twoPi, ‖fcoeff1 (fun y => g (x, y)) k2‖ ^ 2)
      ((twoPi ^ 2)⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2) := by
    have hswap : HasSum (fun k2 : ℤ => ∫ x in Set.Ioc 0 twoPi, ‖fcoeff1 (fun y => g (x, y)) k2‖ ^ 2)
        (∫ x in Set.Ioc 0 twoPi, ∑' k2 : ℤ, ‖fcoeff1 (fun y => g (x, y)) k2‖ ^ 2) := by
      refine hasSum_integral_of_summable_integral_norm
        (fun k2 => (h_slice k2).norm.integrable_sq) ?_
      refine summable_of_sum_le (c := twoPi⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2) (fun _ => by positivity) fun s => ?_
      rw [← (int_finset_sum s fun k2 _ => (h_slice k2).norm.integrable_sq.norm).2]
      calc ∫ x in Set.Ioc 0 twoPi, ∑ k2 ∈ s, ‖‖fcoeff1 (fun y => g (x, y)) k2‖ ^ 2‖
          ≤ ∫ x in Set.Ioc 0 twoPi, twoPi⁻¹ * ∫ y in Set.Ioc 0 twoPi, ‖g (x, y)‖ ^ 2 := by
            refine integral_mono_ae (int_finset_sum s fun k2 _ => (h_slice k2).norm.integrable_sq.norm).1
              (hg_sq.integral_prod_left.const_mul twoPi⁻¹) ?_
            filter_upwards [h_ae_mem] with x hx
            have hpx := hasSum_sq_fcoeff1 hx
            simp only [intervalIntegral.integral_of_le twoPi_pos.le] at hpx
            simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
              (hpx.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hpx.tsum_eq
        _ = twoPi⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2 := by rw [integral_const_mul, ← integral_prod _ hg_sq]
    have hval : ∫ x in Set.Ioc 0 twoPi, ∑' k2 : ℤ, ‖fcoeff1 (fun y => g (x, y)) k2‖ ^ 2 =
        twoPi⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2 := by
      have : (fun x => ∑' k2 : ℤ, ‖fcoeff1 (fun y => g (x, y)) k2‖ ^ 2) =ᵐ[volume.restrict (Set.Ioc 0 twoPi)]
          fun x => twoPi⁻¹ * ∫ y in Set.Ioc 0 twoPi, ‖g (x, y)‖ ^ 2 := by
        filter_upwards [h_ae_mem] with x hx
        simpa only [intervalIntegral.integral_of_le twoPi_pos.le] using (hasSum_sq_fcoeff1 hx).tsum_eq
      rw [integral_congr_ae this, integral_const_mul, ← integral_prod _ hg_sq]
    rw [hval] at hswap
    have hmul := hswap.mul_left twoPi⁻¹
    have hco : twoPi⁻¹ * (twoPi⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2) = (twoPi ^ 2)⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2 := by
      rw [← mul_assoc, ← mul_inv, ← sq]
    rwa [hco] at hmul
  have hswap_sum : Summable (fun p : ℤ × ℤ => ‖fcoeff2 g (p.2, p.1)‖ ^ 2) :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).mpr
      ⟨fun k2 => (hrow k2).summable, hsum_k2.summable.congr fun k2 => ((hrow k2).tsum_eq).symm⟩
  have htot : HasSum (fun p : ℤ × ℤ => ‖fcoeff2 g (p.2, p.1)‖ ^ 2) ((twoPi ^ 2)⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2) := by
    have hts := hswap_sum.tsum_prod' fun k2 => (hrow k2).summable
    have hval : ∑' p : ℤ × ℤ, ‖fcoeff2 g (p.2, p.1)‖ ^ 2 = (twoPi ^ 2)⁻¹ * ∫ p, ‖g p‖ ^ 2 ∂μT2 := by
      rw [hts, show (fun k2 => ∑' k1, ‖fcoeff2 g (k1, k2)‖ ^ 2) =
          fun k2 => twoPi⁻¹ * ∫ x in Set.Ioc 0 twoPi, ‖fcoeff1 (fun y => g (x, y)) k2‖ ^ 2
        from funext fun k2 => (hrow k2).tsum_eq]
      exact hsum_k2.tsum_eq
    exact hval ▸ hswap_sum.hasSum
  exact (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr htot

lemma fcoeff2_eq_zero_imp_integral_sq_zero {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 μT2)
    (h0 : ∀ k, fcoeff2 f k = 0) : ∫ p, ‖f p‖ ^ 2 ∂μT2 = 0 := by
  have h := (hasSum_sq_fcoeff2 hf).congr_fun fun k => by rw [h0 k, norm_zero, zero_pow two_ne_zero]
  have heq : (twoPi ^ 2)⁻¹ * ∫ p, ‖f p‖ ^ 2 ∂μT2 = 0 := h.unique hasSum_zero
  exact (mul_eq_zero.mp heq).resolve_left (inv_ne_zero (pow_ne_zero 2 twoPi_pos.ne'))

private lemma hasDerivAt_slice_x {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (p : ℝ × ℝ) :
    HasDerivAt (fun x => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  (hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma hasDerivAt_slice_y {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (p : ℝ × ℝ) :
    HasDerivAt (fun y => f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 :=
  (hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma fcoeff2_swap_iter (k : ℤ × ℤ) (F : ℝ × ℝ → ℂ) (hFc : Continuous F) :
    ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * ((twoPi : ℂ)⁻¹ * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * F (x, y)) =
    (twoPi : ℂ)⁻¹ * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * F (x, y) := by
  have h1c : Continuous (fun p : ℝ × ℝ => e1 (-k.1) p.1) := (contDiff_e1 (-k.1)).continuous.comp continuous_fst
  have h2c : Continuous (fun p : ℝ × ℝ => e1 (-k.2) p.2) := (contDiff_e1 (-k.2)).continuous.comp continuous_snd
  have hint := integrable_μT2_of_cont ((h1c.mul h2c).mul hFc)
  have hA : ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * ((twoPi : ℂ)⁻¹ * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * F (x, y)) =
      (twoPi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..twoPi, ∫ y in (0 : ℝ)..twoPi, (e1 (-k.1) x * e1 (-k.2) y) * F (x, y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hm : e1 (-k.1) x * ((twoPi : ℂ)⁻¹ * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * F (x, y)) =
        (twoPi : ℂ)⁻¹ * (e1 (-k.1) x * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * F (x, y)) := by ring
    rw [hm, ← intervalIntegral.integral_const_mul (e1 (-k.1) x)]
    exact congrArg ((twoPi : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun y _ => by ring)
  have hB : ∫ x in (0 : ℝ)..twoPi, ∫ y in (0 : ℝ)..twoPi, (e1 (-k.1) x * e1 (-k.2) y) * F (x, y) =
      ∫ y in (0 : ℝ)..twoPi, ∫ x in (0 : ℝ)..twoPi, (e1 (-k.1) x * e1 (-k.2) y) * F (x, y) := by
    simp only [intervalIntegral.integral_of_le twoPi_pos.le]
    exact integral_integral_swap hint
  have hC : ∫ y in (0 : ℝ)..twoPi, ∫ x in (0 : ℝ)..twoPi, (e1 (-k.1) x * e1 (-k.2) y) * F (x, y) =
      ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * F (x, y) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hA, hB, hC]

lemma fcoeff2_dx {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f)
    (hper : ∀ y, f (twoPi, y) = f (0, y)) (k : ℤ × ℤ) :
    fcoeff2 (fun p => deriv (fun x => f (x, p.2)) p.1) k = Complex.I * ((k.1 : ℝ) : ℂ) * fcoeff2 f k := by
  have hc_f := integrable_μT2_of_cont hf.continuous
  have hdx_c : Continuous (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) = fun p => fderiv ℝ f p (1, 0)
      from funext fun p => (hasDerivAt_slice_x hf p).deriv]
    exact (hf.continuous_fderiv smTop_ne_zero).clm_apply continuous_const
  have hc_dx := integrable_μT2_of_cont hdx_c
  rw [fcoeff2_eq_iter hc_dx, fcoeff2_eq_iter hc_f]; unfold fcoeff1
  rw [fcoeff2_swap_iter k _ hdx_c, fcoeff2_swap_iter k _ hf.continuous]
  have h1d : ∀ y : ℝ, ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * deriv (fun x => f (x, y)) x =
      Complex.I * ((k.1 : ℝ) : ℂ) * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * f (x, y) := fun y => by
    have h := fcoeff1_deriv (g := fun x => f (x, y)) (g' := fun x => deriv (fun x => f (x, y)) x)
      (hper y)
      (fun x _ => (hasDerivAt_slice_x hf (x, y)).congr_deriv (hasDerivAt_slice_x hf (x, y)).deriv.symm)
      (hdx_c.comp (continuous_id.prodMk continuous_const)).continuousOn k.1
    unfold fcoeff1 at h
    have hne : (twoPi : ℂ) ≠ 0 := by exact_mod_cast twoPi_pos.ne'
    have hm := congrArg ((twoPi : ℂ) * ·) h
    have hL : (twoPi : ℂ) * ((twoPi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * deriv (fun x => f (x, y)) x) =
        ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * deriv (fun x => f (x, y)) x := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hR : (twoPi : ℂ) * (Complex.I * ((k.1 : ℝ) : ℂ) * ((twoPi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * f (x, y))) =
        Complex.I * ((k.1 : ℝ) : ℂ) * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * f (x, y) := by
      field_simp [hne]
    exact hL.symm.trans (hm.trans hR)
  simp_rw [h1d]
  rw [show (fun y : ℝ => e1 (-k.2) y * (Complex.I * ((k.1 : ℝ) : ℂ) * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * f (x, y))) =
      fun y : ℝ => Complex.I * ((k.1 : ℝ) : ℂ) * (e1 (-k.2) y * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * f (x, y))
      by ext y; ring, intervalIntegral.integral_const_mul]
  ring

lemma fcoeff2_dy {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f)
    (hper : ∀ x, f (x, twoPi) = f (x, 0)) (k : ℤ × ℤ) :
    fcoeff2 (fun p => deriv (fun y => f (p.1, y)) p.2) k = Complex.I * ((k.2 : ℝ) : ℂ) * fcoeff2 f k := by
  have hc_f := integrable_μT2_of_cont hf.continuous
  have hdy_c : Continuous (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) = fun p => fderiv ℝ f p (0, 1)
      from funext fun p => (hasDerivAt_slice_y hf p).deriv]
    exact (hf.continuous_fderiv smTop_ne_zero).clm_apply continuous_const
  have hc_dy := integrable_μT2_of_cont hdy_c
  rw [fcoeff2_eq_iter hc_dy, fcoeff2_eq_iter hc_f]
  have h1d : ∀ x : ℝ, fcoeff1 (fun y => deriv (fun y => f (x, y)) y) k.2 =
      Complex.I * ((k.2 : ℝ) : ℂ) * fcoeff1 (fun y => f (x, y)) k.2 := fun x =>
    fcoeff1_deriv (hper x)
      (fun y _ => (hasDerivAt_slice_y hf (x, y)).congr_deriv (hasDerivAt_slice_y hf (x, y)).deriv.symm)
      (hdy_c.comp (continuous_const.prodMk continuous_id)).continuousOn k.2
  simp_rw [h1d]; unfold fcoeff1
  rw [show ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * (Complex.I * ((k.2 : ℝ) : ℂ) * ((twoPi : ℂ)⁻¹ * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * f (x, y))) =
      Complex.I * ((k.2 : ℝ) : ℂ) * ∫ x in (0 : ℝ)..twoPi, e1 (-k.1) x * ((twoPi : ℂ)⁻¹ * ∫ y in (0 : ℝ)..twoPi, e1 (-k.2) y * f (x, y)) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring]
  ring

/-- Evaluate a Fourier series on `ℝ²`. -/
noncomputable def torusEval (c : ℤ × ℤ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑' k : ℤ × ℤ, c k * e2 k p

lemma continuous_torusEval {c : ℤ × ℤ → ℂ} (hc : Summable (fun k => ‖c k‖)) :
    Continuous (torusEval c) :=
  continuous_tsum (fun k => continuous_const.mul (contDiff_e2 k).continuous) hc
    (fun k p => by rw [norm_mul, norm_e2, mul_one])

lemma fcoeff2_torusEval {c : ℤ × ℤ → ℂ} (hc : Summable (fun k => ‖c k‖)) (k : ℤ × ℤ) :
    fcoeff2 (torusEval c) k = c k := by
  unfold fcoeff2 torusEval
  have h1 : ∀ p, e2 (-k) p * ∑' j, c j * e2 j p = ∑' j, c j * (e2 (-k) p * e2 j p) := fun p => by
    rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
  simp_rw [h1]
  have hne_tsum : (∑' j : ℤ × ℤ, ∫⁻ p, ‖c j * (e2 (-k) p * e2 j p)‖ₑ ∂μT2) ≠ ⊤ := by
    let S : ℝ := ∑' j : ℤ × ℤ, ‖c j‖
    refine ne_top_of_le_ne_top (b := μT2 Set.univ * ENNReal.ofReal S)
      (ENNReal.mul_ne_top (measure_lt_top μT2 Set.univ).ne ENNReal.ofReal_ne_top) ?_
    rw [show ENNReal.ofReal S = ∑' j : ℤ × ℤ, ENNReal.ofReal ‖c j‖ from
      ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hc, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j => ?_
    calc ∫⁻ p, ‖c j * (e2 (-k) p * e2 j p)‖ₑ ∂μT2
        ≤ ∫⁻ _, ENNReal.ofReal ‖c j‖ ∂μT2 := lintegral_mono fun p => by
          rw [← ofReal_norm_eq_enorm, norm_mul, norm_mul, norm_e2, norm_e2, mul_one, mul_one]
      _ = μT2 Set.univ * ENNReal.ofReal ‖c j‖ := by rw [lintegral_const, mul_comm]
  have hswap := integral_tsum (f := fun j p => c j * (e2 (-k) p * e2 j p))
    (fun j => (continuous_const.mul ((contDiff_e2 (-k)).continuous.mul
      (contDiff_e2 j).continuous)).aestronglyMeasurable) hne_tsum
  rw [hswap]
  have hmul_in : ((twoPi ^ 2 : ℝ) : ℂ)⁻¹ * ∑' j, ∫ p, c j * (e2 (-k) p * e2 j p) ∂μT2 =
      ∑' j, ((twoPi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, c j * (e2 (-k) p * e2 j p) ∂μT2 := tsum_mul_left.symm
  rw [hmul_in]
  have hterm : ∀ j : ℤ × ℤ, ((twoPi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, c j * (e2 (-k) p * e2 j p) ∂μT2 =
      if j = k then c j else 0 := fun j => by
    rw [integral_const_mul, mul_left_comm]
    change c j * fcoeff2 (e2 j) k = _
    rw [fcoeff2_e2 j k]; split_ifs <;> simp
  simp_rw [hterm]; simp

lemma torusEval_eq_of_summable {f : ℝ × ℝ → ℂ} (hf_c : Continuous f)
    (hf_per : ∀ x y, f (x + twoPi, y) = f (x, y) ∧ f (x, y + twoPi) = f (x, y))
    (hs : Summable (fun k => ‖fcoeff2 f k‖)) :
    ∀ p : ℝ × ℝ, torusEval (fcoeff2 f) p = f p := by
  let g : ℝ × ℝ → ℂ := fun p => torusEval (fcoeff2 f) p - f p
  have hg_c : Continuous g := (continuous_torusEval hs).sub hf_c
  have hg_per : ∀ x y, g (x + twoPi, y) = g (x, y) ∧ g (x, y + twoPi) = g (x, y) := fun x y =>
    ⟨by dsimp [g, torusEval]; rw [show (fun k => fcoeff2 f k * e2 k (x + twoPi, y)) = fun k => fcoeff2 f k * e2 k (x, y)
        from funext fun k => by rw [(e2_per k x y).1], (hf_per x y).1],
     by dsimp [g, torusEval]; rw [show (fun k => fcoeff2 f k * e2 k (x, y + twoPi)) = fun k => fcoeff2 f k * e2 k (x, y)
        from funext fun k => by rw [(e2_per k x y).2], (hf_per x y).2]⟩
  have hf_lp := memLp_μT2_of_cont hf_c
  have hte_lp := memLp_μT2_of_cont (continuous_torusEval hs)
  have hcoeff0 : ∀ k, fcoeff2 g k = 0 := fun k => by
    rw [fcoeff2_sub (hte_lp.integrable one_le_two) (hf_lp.integrable one_le_two) k,
      fcoeff2_torusEval hs k, sub_self]
  have hint0 := fcoeff2_eq_zero_imp_integral_sq_zero (hte_lp.sub hf_lp) hcoeff0
  have hg_box : ∀ p ∈ Set.Icc (0 : ℝ) twoPi ×ˢ Set.Icc (0 : ℝ) twoPi, g p = 0 := by
    intro p hp; by_contra hne
    have hpos : 0 < ‖g p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const (hg_c.norm.pow 2)) p (by linarith : ‖g p‖ ^ 2 / 2 < ‖g p‖ ^ 2)
    let x1 := max (p.1 - r / 2) 0; let x2 := min (p.1 + r / 2) twoPi
    let y1 := max (p.2 - r / 2) 0; let y2 := min (p.2 + r / 2) twoPi
    have hxlt : x1 < x2 := by
      dsimp [x1, x2]; exact max_lt (lt_min (by linarith) (by linarith [hp.1.2])) (lt_min (by linarith [hp.1.1]) twoPi_pos)
    have hylt : y1 < y2 := by
      dsimp [y1, y2]; exact max_lt (lt_min (by linarith) (by linarith [hp.2.2])) (lt_min (by linarith [hp.2.1]) twoPi_pos)
    have hsub : Set.Ioc x1 x2 ×ˢ Set.Ioc y1 y2 ⊆ Set.Ioc 0 twoPi ×ˢ Set.Ioc 0 twoPi :=
      Set.prod_mono (fun _ hx => ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2.trans (min_le_right _ _)⟩)
        (fun _ hy => ⟨lt_of_le_of_lt (le_max_right _ _) hy.1, hy.2.trans (min_le_right _ _)⟩)
    have hsub_b : ∀ q ∈ Set.Ioc x1 x2 ×ˢ Set.Ioc y1 y2, ‖g p‖ ^ 2 / 2 ≤ ‖g q‖ ^ 2 := fun q hq => by
      have hd : dist q p < r := by
        rw [Prod.dist_eq, max_lt_iff]
        have hdx : |q.1 - p.1| ≤ r / 2 := abs_le.mpr
          ⟨by linarith [le_max_left (p.1 - r / 2) 0, hq.1.1], by linarith [min_le_left (p.1 + r / 2) twoPi, hq.1.2]⟩
        have hdy : |q.2 - p.2| ≤ r / 2 := abs_le.mpr
          ⟨by linarith [le_max_left (p.2 - r / 2) 0, hq.2.1], by linarith [min_le_left (p.2 + r / 2) twoPi, hq.2.2]⟩
        exact ⟨lt_of_le_of_lt (by simpa [Real.dist_eq] using hdx) (by linarith),
          lt_of_le_of_lt (by simpa [Real.dist_eq] using hdy) (by linarith)⟩
      exact (hball hd).le
    have hfin1 : (volume.prod volume) (Set.Ioc x1 x2 ×ˢ Set.Ioc y1 y2) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have h1 := setIntegral_mono_on (integrableOn_const hfin1.ne)
      (((hg_c.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)))
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)))))
      (measurableSet_Ioc.prod measurableSet_Ioc) hsub_b
    have h2 : ∫ q in Set.Ioc x1 x2 ×ˢ Set.Ioc y1 y2, ‖g q‖ ^ 2 ∂(volume.prod volume) ≤ ∫ q, ‖g q‖ ^ 2 ∂μT2 := by
      rw [μT2_eq_restrict]
      exact setIntegral_mono_set
        (((hg_c.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun _ hx => hsub hx)
    rw [setIntegral_const, Measure.real, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith), smul_eq_mul, mul_comm] at h1
    have hle := h1.trans h2; change ∫ q, ‖g q‖ ^ 2 ∂μT2 = 0 at hint0; rw [hint0] at hle
    have : 0 < ‖g p‖ ^ 2 / 2 * ((x2 - x1) * (y2 - y1)) := by positivity
    linarith
  intro p
  let m₁ : ℤ := ⌊p.1 / twoPi⌋; let m₂ : ℤ := ⌊p.2 / twoPi⌋
  have hshift : ∀ (a b : ℤ) (x y : ℝ), g (x + a * twoPi, y + b * twoPi) = g (x, y) := fun a b x y => by
    have h1 : ∀ n : ℤ, ∀ u v, g (u + n * twoPi, v) = g (u, v) := fun n => by
      induction n using Int.induction_on with
      | zero => intro u v; simp
      | succ k ih =>
        intro u v
        have harg : u + (((k : ℤ) + 1 : ℤ) : ℝ) * twoPi = (u + ((k : ℤ) : ℝ) * twoPi) + twoPi := by push_cast; ring
        rw [harg, (hg_per _ _).1]; exact ih u v
      | pred k ih =>
        intro u v
        have hstep := (hg_per (u + ((-k - 1 : ℤ) : ℝ) * twoPi) v).1
        have harg : (u + ((-k - 1 : ℤ) : ℝ) * twoPi) + twoPi = u + ((-k : ℤ) : ℝ) * twoPi := by push_cast; ring
        rw [harg] at hstep; exact hstep.symm.trans (ih u v)
    have h2 : ∀ n : ℤ, ∀ u v, g (u, v + n * twoPi) = g (u, v) := fun n => by
      induction n using Int.induction_on with
      | zero => intro u v; simp
      | succ k ih =>
        intro u v
        have harg : v + (((k : ℤ) + 1 : ℤ) : ℝ) * twoPi = (v + ((k : ℤ) : ℝ) * twoPi) + twoPi := by push_cast; ring
        rw [harg, (hg_per _ _).2]; exact ih u v
      | pred k ih =>
        intro u v
        have hstep := (hg_per u (v + ((-k - 1 : ℤ) : ℝ) * twoPi)).2
        have harg : (v + ((-k - 1 : ℤ) : ℝ) * twoPi) + twoPi = v + ((-k : ℤ) : ℝ) * twoPi := by push_cast; ring
        rw [harg] at hstep; exact hstep.symm.trans (ih u v)
    rw [h1 a x _, h2 b x y]
  have hmem : (p.1 - m₁ * twoPi, p.2 - m₂ * twoPi) ∈ Set.Icc (0 : ℝ) twoPi ×ˢ Set.Icc (0 : ℝ) twoPi := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have := (le_div_iff₀ twoPi_pos).mp (Int.floor_le (p.1 / twoPi)); linarith
    · have := (div_lt_iff₀ twoPi_pos).mp (Int.lt_floor_add_one (p.1 / twoPi)); linarith
    · have := (le_div_iff₀ twoPi_pos).mp (Int.floor_le (p.2 / twoPi)); linarith
    · have := (div_lt_iff₀ twoPi_pos).mp (Int.lt_floor_add_one (p.2 / twoPi)); linarith
  have hg0 : g p = 0 := by
    have := hshift m₁ m₂ (p.1 - m₁ * twoPi) (p.2 - m₂ * twoPi)
    simp only [sub_add_cancel] at this; rw [this, hg_box _ hmem]
  exact sub_eq_zero.mp hg0

/-- Helper: exact Fréchet derivative of a single mode `q ↦ a * e2 k q`. -/
private lemma hasFDerivAt_mode (a : ℂ) (k : ℤ × ℤ) (q : ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ => a * e2 k r)
      ((a * e2 k q) • ((Complex.I * ((k.1 : ℝ) : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (Complex.I * ((k.2 : ℝ) : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) q := by
  have hfx : HasFDerivAt (fun r : ℝ × ℝ => e1 k.1 r.1)
      ((Complex.I * ((k.1 : ℝ) : ℂ) * e1 k.1 q.1) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) q := by
    have h1 := (hasDerivAt_e1 k.1 q.1).hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul, mul_comm])
  have hfy : HasFDerivAt (fun r : ℝ × ℝ => e1 k.2 r.2)
      ((Complex.I * ((k.2 : ℝ) : ℂ) * e1 k.2 q.2) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    have h1 := (hasDerivAt_e1 k.2 q.2).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul, mul_comm])
  refine ((hfx.mul hfy).const_mul a).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.ofRealCLM_apply, smul_eq_mul, e2]; ring

private lemma opNorm_fderiv_mode_le (a : ℂ) (k : ℤ × ℤ) (q : ℝ × ℝ) :
    ‖fderiv ℝ (fun r : ℝ × ℝ => a * e2 k r) q‖ ≤ (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖a‖ := by
  rw [(hasFDerivAt_mode a k q).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.ofRealCLM_apply, smul_eq_mul]
  calc ‖a * e2 k q * (Complex.I * ((k.1 : ℝ) : ℂ) * (v.1 : ℂ) + Complex.I * ((k.2 : ℝ) : ℂ) * (v.2 : ℂ))‖
      = ‖a‖ * ‖Complex.I * ((k.1 : ℝ) : ℂ) * (v.1 : ℂ) + Complex.I * ((k.2 : ℝ) : ℂ) * (v.2 : ℂ)‖ := by
        rw [norm_mul, norm_mul, norm_e2, mul_one]
    _ ≤ ‖a‖ * (|(k.1 : ℝ)| * |v.1| + |(k.2 : ℝ)| * |v.2|) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
        simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]; exact le_rfl
    _ ≤ (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖a‖ * ‖v‖ := by
        have hv1 := mul_le_mul_of_nonneg_left (show |v.1| ≤ ‖v‖ from le_max_left _ _) (abs_nonneg (k.1 : ℝ))
        have hv2 := mul_le_mul_of_nonneg_left (show |v.2| ≤ ‖v‖ from le_max_right _ _) (abs_nonneg (k.2 : ℝ))
        calc ‖a‖ * (|(k.1 : ℝ)| * |v.1| + |(k.2 : ℝ)| * |v.2|)
            ≤ ‖a‖ * (|(k.1 : ℝ)| * ‖v‖ + |(k.2 : ℝ)| * ‖v‖) :=
              mul_le_mul_of_nonneg_left (add_le_add hv1 hv2) (norm_nonneg a)
          _ = (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖a‖ * ‖v‖ := by ring

private lemma summable_grad_norm {c : ℤ × ℤ → ℂ} (hc : ∀ m, InHs m c) :
    Summable (fun k : ℤ × ℤ => (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖c k‖) :=
  ((summable_norm_of_inHs le_rfl (inHs_mul_k1 (hc 3))).add
    (summable_norm_of_inHs le_rfl (inHs_mul_k2 (hc 3)))).congr fun k => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]; ring

private lemma fderiv_torusEval_eq {c : ℤ × ℤ → ℂ} (hc : ∀ m, InHs m c) :
    (∀ p, HasFDerivAt (torusEval c) (∑' k : ℤ × ℤ, fderiv ℝ (fun q => c k * e2 k q) p) p) ∧
    (∀ p, fderiv ℝ (torusEval c) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (torusEval (fun k => Complex.I * ((k.1 : ℝ) : ℂ) * c k) p) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (torusEval (fun k => Complex.I * ((k.2 : ℝ) : ℂ) * c k) p)) := by
  have h1 := summable_norm_of_inHs le_rfl (hc 2)
  have h2 := summable_grad_norm hc
  have hfd : ∀ p, HasFDerivAt (torusEval c) (∑' k : ℤ × ℤ, fderiv ℝ (fun q => c k * e2 k q) p) p := fun p =>
    hasFDerivAt_tsum_of_isPreconnected (f := fun k q => c k * e2 k q)
      (f' := fun k q => fderiv ℝ (fun r => c k * e2 k r) q)
      (u := fun k => (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖c k‖)
      h2 isOpen_univ isPreconnected_univ
      (fun k q _ => ((contDiff_const.mul (contDiff_e2 k)).differentiable smTop_ne_zero q).hasFDerivAt)
      (fun k q _ => opNorm_fderiv_mode_le (c k) k q)
      (Set.mem_univ p)
      (Summable.of_norm (h1.congr fun k => by rw [norm_mul, norm_e2, mul_one]))
      (Set.mem_univ p)
  refine ⟨hfd, fun p => ?_⟩
  apply ContinuousLinearMap.ext; intro v
  rw [(hfd p).fderiv]
  have hs : Summable (fun k => fderiv ℝ (fun q => c k * e2 k q) p) :=
    Summable.of_norm_bounded h2 fun k => opNorm_fderiv_mode_le (c k) k p
  have hsum1 : Summable (fun k : ℤ × ℤ => (Complex.I * ((k.1 : ℝ) : ℂ) * c k * e2 k p) * (v.1 : ℂ)) :=
    (Summable.of_norm ((summable_norm_of_inHs le_rfl (inHs_mul_k1 (hc 3))).congr fun k => by
      rw [norm_mul (Complex.I * ((k.1 : ℝ) : ℂ) * c k), norm_e2, mul_one]; simp [norm_mul])).mul_right (v.1 : ℂ)
  have hsum2 : Summable (fun k : ℤ × ℤ => (Complex.I * ((k.2 : ℝ) : ℂ) * c k * e2 k p) * (v.2 : ℂ)) :=
    (Summable.of_norm ((summable_norm_of_inHs le_rfl (inHs_mul_k2 (hc 3))).congr fun k => by
      rw [norm_mul (Complex.I * ((k.2 : ℝ) : ℂ) * c k), norm_e2, mul_one]; simp [norm_mul])).mul_right (v.2 : ℂ)
  have happ := ((ContinuousLinearMap.apply ℝ ℂ v).hasSum hs.hasSum).tsum_eq
  calc (∑' k : ℤ × ℤ, fderiv ℝ (fun q => c k * e2 k q) p) v
      = (ContinuousLinearMap.apply ℝ ℂ v) (∑' k : ℤ × ℤ, fderiv ℝ (fun q => c k * e2 k q) p) := rfl
    _ = ∑' k : ℤ × ℤ, fderiv ℝ (fun q => c k * e2 k q) p v := happ.symm
    _ = ∑' k : ℤ × ℤ, ((Complex.I * ((k.1 : ℝ) : ℂ) * c k * e2 k p) * (v.1 : ℂ) +
          (Complex.I * ((k.2 : ℝ) : ℂ) * c k * e2 k p) * (v.2 : ℂ)) := by
        refine tsum_congr fun k => ?_
        rw [(hasFDerivAt_mode (c k) k p).fderiv]
        simp only [smul_apply, add_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          Complex.ofRealCLM_apply, smul_eq_mul]; ring
    _ = (∑' k : ℤ × ℤ, (Complex.I * ((k.1 : ℝ) : ℂ) * c k * e2 k p) * (v.1 : ℂ)) +
        (∑' k : ℤ × ℤ, (Complex.I * ((k.2 : ℝ) : ℂ) * c k * e2 k p) * (v.2 : ℂ)) := Summable.tsum_add hsum1 hsum2
    _ = (torusEval (fun k => Complex.I * ((k.1 : ℝ) : ℂ) * c k) p) * (v.1 : ℂ) +
        (torusEval (fun k => Complex.I * ((k.2 : ℝ) : ℂ) * c k) p) * (v.2 : ℂ) := by
        rw [tsum_mul_right, tsum_mul_right]; rfl
    _ = _ := by simp [Complex.real_smul, mul_comm]

/-- Smoothness of `torusEval c` when `c ∈ ⋂_m H^m(𝕋²)`. -/
lemma contDiff_torusEval {c : ℤ × ℤ → ℂ} (hc : ∀ m, InHs m c) :
    ContDiff ℝ smTop (torusEval c) := by
  have hnat : ∀ n : ℕ, ∀ c' : ℤ × ℤ → ℂ, (∀ m, InHs m c') → ContDiff ℝ (n : WithTop ℕ∞) (torusEval c') := by
    intro n; induction n with
    | zero =>
      intro c' hc'; exact contDiff_zero.mpr (continuous_torusEval (summable_norm_of_inHs le_rfl (hc' 2)))
    | succ n ih =>
      intro c' hc'
      have ⟨hfd, heq⟩ := fderiv_torusEval_eq hc'
      have hs1 : ∀ m, InHs m (fun k => Complex.I * ((k.1 : ℝ) : ℂ) * c' k) := fun m =>
        (inHs_mul_k1 (hc' (m + 1))).congr fun k => by push_cast; rfl
      have hs2 : ∀ m, InHs m (fun k => Complex.I * ((k.2 : ℝ) : ℂ) * c' k) := fun m =>
        (inHs_mul_k2 (hc' (m + 1))).congr fun k => by push_cast; rfl
      refine (contDiff_succ_iff_fderiv (n := (n : ℕ∞))).mpr ⟨fun p => (hfd p).differentiableAt, by simp, ?_⟩
      rw [funext heq]
      exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp (ih _ hs1)).add
        ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp (ih _ hs2))
  exact contDiff_infty.mpr fun n => by simpa using hnat n c hc

/-- Riesz-Fischer synthesis on `𝕋²`. -/
lemma torus_l2_of_ell2 {c : ℤ × ℤ → ℂ} (hc : Summable (fun k => ‖c k‖ ^ 2)) :
    ∃ f : Lp ℂ 2 μT2,
      (∀ k, fcoeff2 f k = c k) ∧
      (twoPi ^ 2)⁻¹ * ∫ p, ‖f p‖ ^ 2 ∂μT2 = ∑' k, ‖c k‖ ^ 2 := by
  let box : ℕ → Finset (ℤ × ℤ) := fun N => Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  let poly : ℕ → ℝ × ℝ → ℂ := fun N p => ∑ k ∈ box N, c k * e2 k p
  have hpoly_lp : ∀ N, MemLp (poly N) 2 μT2 := fun N => by
    have hc_p : Continuous (poly N) := by
      have hgen : ∀ s : Finset (ℤ × ℤ), Continuous (fun p : ℝ × ℝ => ∑ k ∈ s, c k * e2 k p) := fun s =>
        Finset.induction_on s continuous_const fun a t ha ih =>
          ((continuous_const.mul (contDiff_e2 a).continuous).add ih).congr fun p => (Finset.sum_insert ha).symm
      exact hgen (box N)
    exact memLp_μT2_of_cont hc_p
  let S : ℕ → Lp ℂ 2 μT2 := fun N => (hpoly_lp N).toLp (poly N)
  have hcoeff_poly : ∀ N k, fcoeff2 (poly N) k = if k ∈ box N then c k else 0 := fun N k => by
    unfold fcoeff2 poly
    have hi : ∀ j ∈ box N, Integrable (fun p => c j * (e2 (-k) p * e2 j p)) μT2 := fun j _ =>
      integrable_μT2_of_cont (continuous_const.mul ((contDiff_e2 (-k)).continuous.mul (contDiff_e2 j).continuous))
    have hsum_i : ∫ p, e2 (-k) p * ∑ j ∈ box N, c j * e2 j p ∂μT2 =
        ∑ j ∈ box N, ∫ p, c j * (e2 (-k) p * e2 j p) ∂μT2 :=
      (integral_congr_ae (Filter.Eventually.of_forall fun p => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring)).trans
        (int_finset_sum_c (box N) hi).2
    rw [hsum_i, Finset.mul_sum]
    have hterm : ∀ j ∈ box N, ((twoPi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, c j * (e2 (-k) p * e2 j p) ∂μT2 =
        if j = k then c j else 0 := fun j _ => by
      rw [integral_const_mul, mul_left_comm]
      change c j * fcoeff2 (e2 j) k = _
      rw [fcoeff2_e2 j k]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]; simp
  have hnorm_diff : ∀ M N, M ≤ N → ‖S N - S M‖ ^ 2 = twoPi ^ 2 * ∑ k ∈ box N \ box M, ‖c k‖ ^ 2 := fun M N hMN => by
    have hMN_sub : box M ⊆ box N := Finset.product_subset_product
      (Finset.Icc_subset_Icc (by omega) (by omega)) (Finset.Icc_subset_Icc (by omega) (by omega))
    have hsub_ae : (S N - S M : Lp ℂ 2 μT2) =ᵐ[μT2] fun p => poly N p - poly M p := by
      filter_upwards [Lp.coeFn_sub (S N) (S M), (hpoly_lp N).coeFn_toLp, (hpoly_lp M).coeFn_toLp] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hsq : ‖S N - S M‖ ^ 2 = ∫ p, ‖poly N p - poly M p‖ ^ 2 ∂μT2 := by
      rw [norm_sq_Lp_eq_integral]; exact integral_congr_ae (hsub_ae.mono fun p hp => by dsimp only; rw [hp])
    have hp := hasSum_sq_fcoeff2 ((hpoly_lp N).sub (hpoly_lp M))
    have hfc : ∀ k, ‖fcoeff2 (poly N - poly M) k‖ ^ 2 =
        if k ∈ box N \ box M then ‖c k‖ ^ 2 else 0 := fun k => by
      change ‖fcoeff2 (fun p => poly N p - poly M p) k‖ ^ 2 = _
      rw [fcoeff2_sub ((hpoly_lp N).integrable one_le_two) ((hpoly_lp M).integrable one_le_two) k,
        hcoeff_poly N k, hcoeff_poly M k]
      by_cases h1 : k ∈ box N <;> by_cases h2 : k ∈ box M
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (hMN_sub h2) h1
      · simp [h1, h2]
    have hp' := hp.congr_fun fun k => (hfc k).symm
    have hfin : (twoPi ^ 2)⁻¹ * ∫ p, ‖(poly N - poly M) p‖ ^ 2 ∂μT2 = ∑ k ∈ box N \ box M, ‖c k‖ ^ 2 := by
      have hts := hp'.tsum_eq
      rw [tsum_eq_sum (s := box N \ box M) fun k hk => by simp [hk]] at hts
      exact hts.symm.trans (Finset.sum_congr rfl fun k hk => by simp [hk])
    rw [hsq]
    have hsq_eq : ∫ p, ‖poly N p - poly M p‖ ^ 2 ∂μT2 = ∫ p, ‖(poly N - poly M) p‖ ^ 2 ∂μT2 := rfl
    rw [hsq_eq, ← hfin, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 twoPi_pos.ne'), one_mul]
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]; intro e he
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hc.hasSum (e ^ 2 / twoPi ^ 2) (by positivity)
    let M := s.sup fun k => max k.1.natAbs k.2.natAbs
    have hs_sub : s ⊆ box M := fun k hk => by
      have hle : max k.1.natAbs k.2.natAbs ≤ M := Finset.le_sup (f := fun k : ℤ × ℤ => max k.1.natAbs k.2.natAbs) hk
      have h1 : k.1.natAbs ≤ M := (le_max_left _ _).trans hle
      have h2 : k.2.natAbs ≤ M := (le_max_right _ _).trans hle
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hsub_s := hs (box M) hs_sub
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hc.sum_le_tsum _ fun _ _ => sq_nonneg _)), neg_sub] at hsub_s
    refine ⟨M, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hsub_le : ∑ k ∈ box n \ box m, ‖c k‖ ^ 2 ≤ (∑' k, ‖c k‖ ^ 2) - ∑ k ∈ box M, ‖c k‖ ^ 2 := by
      have h1 : ∑ k ∈ box n, ‖c k‖ ^ 2 ≤ ∑' k, ‖c k‖ ^ 2 := hc.sum_le_tsum _ fun _ _ => sq_nonneg _
      have h2 : box m ⊆ box n := Finset.product_subset_product
        (Finset.Icc_subset_Icc (by omega) (by omega)) (Finset.Icc_subset_Icc (by omega) (by omega))
      have h3 : box M ⊆ box m := Finset.product_subset_product
        (Finset.Icc_subset_Icc (by omega) (by omega)) (Finset.Icc_subset_Icc (by omega) (by omega))
      have h4 := Finset.sum_le_sum_of_subset_of_nonneg h3 (fun k _ _ => sq_nonneg ‖c k‖)
      linarith [Finset.sum_sdiff h2 (f := fun k => ‖c k‖ ^ 2)]
    rw [dist_eq_norm]; refine lt_of_pow_lt_pow_left₀ 2 he.le ?_; rw [norm_sub_rev, hnorm_diff m n hmn]
    exact (mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hsub_s (sq_pos_of_pos twoPi_pos)).trans_eq (mul_div_cancel₀ _ (pow_ne_zero 2 twoPi_pos.ne')))
  obtain ⟨f, hf_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfc_eq : ∀ k, fcoeff2 f k = c k := fun k => by
    have hfc_tend : Tendsto (fun N => fcoeff2 (S N) k) atTop (𝓝 (fcoeff2 f k)) := by
      rw [Metric.tendsto_atTop]; intro e he
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf_tend (twoPi * e) (by positivity)
      refine ⟨M, fun N hN => ?_⟩
      rw [dist_eq_norm, ← fcoeff2_sub ((Lp.memLp (S N)).integrable one_le_two) ((Lp.memLp f).integrable one_le_two) k]
      have hhp := hasSum_sq_fcoeff2 ((Lp.memLp (S N)).sub (Lp.memLp f))
      have hle := (hhp.summable.le_tsum k (fun _ _ => sq_nonneg _)).trans_eq hhp.tsum_eq
      have hsn : ∫ p, ‖(⇑(S N) - ⇑f) p‖ ^ 2 ∂μT2 = ‖S N - f‖ ^ 2 := by
        rw [norm_sq_Lp_eq_integral]; exact integral_congr_ae ((Lp.coeFn_sub (S N) f).mono fun p hp => by dsimp only [Pi.sub_apply] at hp ⊢; rw [hp])
      rw [hsn] at hle
      have hsq := pow_lt_pow_left₀ (show ‖S N - f‖ < twoPi * e by simpa [dist_eq_norm] using hM N hN) (norm_nonneg _) two_ne_zero
      rw [mul_pow] at hsq
      refine lt_of_pow_lt_pow_left₀ 2 he.le (hle.trans_lt ?_)
      calc (twoPi ^ 2)⁻¹ * ‖S N - f‖ ^ 2 < (twoPi ^ 2)⁻¹ * (twoPi ^ 2 * e ^ 2) := mul_lt_mul_of_pos_left hsq (by positivity)
        _ = e ^ 2 := by field_simp [twoPi_pos.ne']
    exact tendsto_nhds_unique hfc_tend (tendsto_atTop_of_eventually_const (i₀ := max k.1.natAbs k.2.natAbs) fun N hN => by
      rw [fcoeff2_congr_ae (hpoly_lp N).coeFn_toLp, hcoeff_poly N k]
      simp [show k ∈ box N from Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩])
  exact ⟨f, hfc_eq, ((hasSum_sq_fcoeff2 (Lp.memLp f)).congr_fun fun k => by rw [hfc_eq k]).unique hc.hasSum⟩

private lemma rellich_tail_bd {u_n c : ℤ × ℤ → ℂ} {C M : ℝ} (_hC : 0 ≤ C) (hM_pos : 0 < M)
    (h1_sum : InHs 1 u_n) (hc_H1_sum : InHs 1 c)
    (h1_le : ∑' k, wt k * ‖u_n k‖ ^ 2 ≤ C) (hc_le : ∑' k, wt k * ‖c k‖ ^ 2 ≤ C)
    (K : ℤ) (hK_ge : Real.sqrt M ≤ (K : ℝ)) :
    let box : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
    ∑' k : ℤ × ℤ, (if k ∈ box then (0 : ℝ) else ‖u_n k - c k‖ ^ 2) ≤ 4 * C / M := by
  intro box
  have hu_l2 : Summable (fun k => ‖u_n k‖ ^ 2) := (inHs_mono (Nat.zero_le 1) h1_sum).congr fun k => by simp
  have hc_l2 : Summable (fun k => ‖c k‖ ^ 2) := (inHs_mono (Nat.zero_le 1) hc_H1_sum).congr fun k => by simp
  have hs_diff : Summable (fun k => ‖u_n k - c k‖ ^ 2) :=
    ((hu_l2.add hc_l2).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      have ht := norm_sub_le (u_n k) (c k)
      nlinarith [norm_nonneg (u_n k - c k), norm_nonneg (u_n k), norm_nonneg (c k), sq_nonneg (‖u_n k‖ - ‖c k‖)]
  have hs_ind : Summable (fun k => if k ∈ box then (0 : ℝ) else ‖u_n k - c k‖ ^ 2) :=
    hs_diff.of_nonneg_of_le (fun k => by split_ifs; exact le_rfl; exact sq_nonneg _)
      (fun k => by split_ifs; exact sq_nonneg _; exact le_rfl)
  have h1_s : Summable (fun k => wt k * ‖u_n k‖ ^ 2) := h1_sum.congr fun k => by simp
  have hc_s : Summable (fun k => wt k * ‖c k‖ ^ 2) := hc_H1_sum.congr fun k => by simp
  have hs_w : Summable (fun k => (2 / M) * (wt k * ‖u_n k‖ ^ 2 + wt k * ‖c k‖ ^ 2)) :=
    (h1_s.add hc_s).mul_left (2 / M)
  calc ∑' k, (if k ∈ box then (0 : ℝ) else ‖u_n k - c k‖ ^ 2)
      ≤ ∑' k, (2 / M) * (wt k * ‖u_n k‖ ^ 2 + wt k * ‖c k‖ ^ 2) := by
        refine hs_ind.tsum_le_tsum (fun k => ?_) hs_w
        split_ifs with hk
        · exact mul_nonneg (div_nonneg (by norm_num) hM_pos.le)
            (add_nonneg (mul_nonneg (wt_pos k).le (sq_nonneg _)) (mul_nonneg (wt_pos k).le (sq_nonneg _)))
        · have hwt_ge : M ≤ wt k := by
            have hnot : ¬ (|k.1| ≤ K ∧ |k.2| ≤ K) := fun ⟨h1, h2⟩ => hk
              (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [neg_abs_le k.1], by linarith [le_abs_self k.1]⟩,
                Finset.mem_Icc.mpr ⟨by linarith [neg_abs_le k.2], by linarith [le_abs_self k.2]⟩⟩)
            have hbig : (K : ℝ) < |(k.1 : ℝ)| ∨ (K : ℝ) < |(k.2 : ℝ)| := by
              by_contra h; push Not at h; exact hnot ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
            unfold wt
            rcases hbig with h1 | h2
            · nlinarith [Real.sq_sqrt hM_pos.le, sq_abs (k.1 : ℝ), sq_nonneg (k.2 : ℝ), Real.sqrt_nonneg M]
            · nlinarith [Real.sq_sqrt hM_pos.le, sq_abs (k.2 : ℝ), sq_nonneg (k.1 : ℝ), Real.sqrt_nonneg M]
          have hdiff : ‖u_n k - c k‖ ^ 2 ≤ 2 * (‖u_n k‖ ^ 2 + ‖c k‖ ^ 2) := by
            have ht := norm_sub_le (u_n k) (c k)
            nlinarith [norm_nonneg (u_n k - c k), norm_nonneg (u_n k), norm_nonneg (c k), sq_nonneg (‖u_n k‖ - ‖c k‖)]
          have h1 := mul_le_mul_of_nonneg_left ((one_le_div hM_pos).mpr hwt_ge) (sq_nonneg ‖u_n k - c k‖)
          have h2 := mul_le_mul_of_nonneg_right hdiff (div_nonneg (wt_pos k).le hM_pos.le)
          calc ‖u_n k - c k‖ ^ 2 = ‖u_n k - c k‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ 2 * (‖u_n k‖ ^ 2 + ‖c k‖ ^ 2) * (wt k / M) := h1.trans h2
            _ = (2 / M) * (wt k * ‖u_n k‖ ^ 2 + wt k * ‖c k‖ ^ 2) := by ring
    _ = (2 / M) * ((∑' k, wt k * ‖u_n k‖ ^ 2) + ∑' k, wt k * ‖c k‖ ^ 2) := by
        rw [tsum_mul_left, h1_s.tsum_add hc_s]
    _ ≤ (2 / M) * (C + C) := mul_le_mul_of_nonneg_left (add_le_add h1_le hc_le) (by positivity)
    _ = 4 * C / M := by ring

private lemma rellich_diag {α : Type*} [Encodable α] (a : α → ℕ → ℂ) {B : ℝ}
    (hbd : ∀ k n, ‖a k n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (c : α → ℂ), StrictMono φ ∧ ∀ k, Tendsto (fun n => a k (φ n)) atTop (𝓝 (c k)) := by
  have hstep : ∀ (ψ : ℕ → ℕ) (k : α), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (z : ℂ), StrictMono τ ∧ Tendsto (fun n => a k (ψ (τ n))) atTop (𝓝 z) := fun ψ k _ => by
    obtain ⟨z, _, τ, hτ, hlim⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq
      (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact hbd k (ψ n))
    exact ⟨τ, z, hτ, hlim⟩
  -- Build a decreasing chain of subsequences recursively using `Classical.choose` wrapped via a pure spec!
  let nextSub : (ψ : {p : ℕ → ℕ // StrictMono p}) → ℕ → {p : ℕ → ℕ // StrictMono p} := fun ψ m =>
    match Encodable.decode (α := α) m with
    | none => ψ
    | some k => ⟨ψ.1 ∘ Classical.choose (hstep ψ.1 k ψ.2),
        ψ.2.comp (Classical.choose_spec (Classical.choose_spec (hstep ψ.1 k ψ.2))).1⟩
  have hnext_lim : ∀ (ψ : {p : ℕ → ℕ // StrictMono p}) (m : ℕ) (k : α), Encodable.decode (α := α) m = some k →
      ∃ z : ℂ, Tendsto (fun n => a k ((nextSub ψ m).1 n)) atTop (𝓝 z) := fun ψ m k hk => by
    dsimp [nextSub]; rw [hk]
    exact ⟨Classical.choose (Classical.choose_spec (hstep ψ.1 k ψ.2)),
      (Classical.choose_spec (Classical.choose_spec (hstep ψ.1 k ψ.2))).2⟩
  have hnext_fac : ∀ (ψ : {p : ℕ → ℕ // StrictMono p}) (m : ℕ),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (nextSub ψ m).1 = ψ.1 ∘ τ := fun ψ m => by
    dsimp [nextSub]; split
    · exact ⟨id, strictMono_id, rfl⟩
    · rename_i k _
      exact ⟨Classical.choose (hstep ψ.1 k ψ.2),
        (Classical.choose_spec (Classical.choose_spec (hstep ψ.1 k ψ.2))).1, rfl⟩
  let seq : ℕ → {p : ℕ → ℕ // StrictMono p} := Nat.rec ⟨id, strictMono_id⟩ fun m prev => nextSub prev m
  have hfac_all : ∀ m n, m ≤ n → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (seq n).1 = (seq m).1 ∘ ψ := fun m n hmn => by
    induction n with
    | zero => rw [Nat.eq_zero_of_le_zero hmn]; exact ⟨id, strictMono_id, rfl⟩
    | succ n ih =>
      by_cases h : m = n + 1
      · subst h; exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨ψ₁, hψ₁, hf₁⟩ := ih (by omega)
        obtain ⟨τ, hτ, hf₂⟩ := hnext_fac (seq n) n
        exact ⟨ψ₁ ∘ τ, hψ₁.comp hτ, by change (nextSub (seq n) n).1 = _; rw [hf₂, hf₁]; rfl⟩
  let φ : ℕ → ℕ := fun n => (seq n).1 n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    obtain ⟨τ, hτ, hf⟩ := hnext_fac (seq n) n
    have heq : φ (n + 1) = (seq n).1 (τ (n + 1)) := by change (nextSub (seq n) n).1 (n + 1) = _; rw [hf]; rfl
    rw [heq]; exact (seq n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1)))
  have hc_ex : ∀ k : α, ∃ z : ℂ, Tendsto (fun n => a k (φ n)) atTop (𝓝 z) := fun k => by
    let m := Encodable.encode k
    obtain ⟨z, hlim⟩ := hnext_lim (seq m) m k (Encodable.encodek k)
    refine ⟨z, ?_⟩
    rw [Metric.tendsto_atTop] at hlim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨max (m + 1) N, fun n hn => ?_⟩
    obtain ⟨ψ, hψ, hf⟩ := hfac_all (m + 1) n ((le_max_left _ _).trans hn)
    have heq : φ n = (seq (m + 1)).1 (ψ n) := congrFun hf n
    rw [heq]; exact hN (ψ n) (((le_max_right _ _).trans hn).trans (hψ.id_le n))
  choose c hc using hc_ex
  exact ⟨φ, c, hφ_mono, hc⟩

private lemma rellich_split (box : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2)) (hb : Summable (fun k => ‖b k‖ ^ 2)) :
    ∑' k, ‖a k - b k‖ ^ 2 = (∑ k ∈ box, ‖a k - b k‖ ^ 2) +
      ∑' k, (if k ∈ box then (0 : ℝ) else ‖a k - b k‖ ^ 2) := by
  have hs_diff : Summable (fun k => ‖a k - b k‖ ^ 2) :=
    ((ha.add hb).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      have ht := norm_sub_le (a k) (b k)
      nlinarith [norm_nonneg (a k - b k), norm_nonneg (a k), norm_nonneg (b k), sq_nonneg (‖a k‖ - ‖b k‖)]
  have hs1 : Summable (fun k => if k ∈ box then ‖a k - b k‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := box) fun k hk => by simp [hk]
  have hs2 : Summable (fun k => if k ∈ box then (0 : ℝ) else ‖a k - b k‖ ^ 2) :=
    hs_diff.of_nonneg_of_le (fun k => by split_ifs; exact le_rfl; exact sq_nonneg _)
      (fun k => by split_ifs; exact sq_nonneg _; exact le_rfl)
  have hfun : (fun k => ‖a k - b k‖ ^ 2) = fun k =>
      (if k ∈ box then ‖a k - b k‖ ^ 2 else 0) + (if k ∈ box then (0 : ℝ) else ‖a k - b k‖ ^ 2) :=
    funext fun k => by split_ifs <;> ring
  rw [hfun, Summable.tsum_add hs1 hs2, tsum_eq_sum (s := box) fun k hk => by simp [hk]]
  congr 1; exact Finset.sum_congr rfl fun k hk => by simp [hk]

private lemma rellich_finish {u : ℕ → ℝ × ℝ → ℂ} {φ : ℕ → ℕ} {c : ℤ × ℤ → ℂ} {f : Lp ℂ 2 μT2}
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n, MemLp (u n) 2 μT2)
    (hH1 : ∀ n, ∑' k : ℤ × ℤ, wt k * ‖fcoeff2 (u n) k‖ ^ 2 ≤ C)
    (hH1_sum : ∀ n, InHs 1 (fcoeff2 (u n)))
    (hc_tend : ∀ k : ℤ × ℤ, Tendsto (fun n => fcoeff2 (u (φ n)) k) atTop (𝓝 (c k)))
    (hc_H1_sum : InHs 1 c) (hc_l2 : Summable (fun k => ‖c k‖ ^ 2))
    (hc_H1_le : ∑' k, wt k * ‖c k‖ ^ 2 ≤ C) (hf_coeff : ∀ k, fcoeff2 f k = c k) :
    Tendsto (fun n => ∫ p, ‖u (φ n) p - f p‖ ^ 2 ∂μT2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℝ := max 1 (16 * twoPi ^ 2 * (C + 1) / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  let K : ℤ := ⌈Real.sqrt M⌉ + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  have htail_bd : ∀ n, ∑' k : ℤ × ℤ, (if k ∈ box then (0 : ℝ) else ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2) ≤ 4 * C / M := fun n =>
    rellich_tail_bd hC hM_pos (hH1_sum (φ n)) hc_H1_sum (hH1 (φ n)) hc_H1_le K
      (by dsimp [K]; push_cast; linarith [Int.le_ceil (Real.sqrt M)])
  have hbox_tend : Tendsto (fun n => ∑ k ∈ box, ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2) atTop (𝓝 0) := by
    have hgen : ∀ s : Finset (ℤ × ℤ), Tendsto (fun n => ∑ k ∈ s, ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2) atTop (𝓝 0) := fun s =>
      Finset.induction_on s (by simpa using tendsto_const_nhds) fun a t ha ih => by
        simpa [Finset.sum_insert ha] using (((hc_tend a).sub_const (c a)).norm.pow 2).add ih
    exact hgen box
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbox_tend (ε / (2 * twoPi ^ 2)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hsq_eq : ∫ p, ‖u (φ n) p - f p‖ ^ 2 ∂μT2 = twoPi ^ 2 * ∑' k, ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2 := by
    have hp := hasSum_sq_fcoeff2 ((hu (φ n)).sub (Lp.memLp f))
    have hfc : ∀ k : ℤ × ℤ, ‖fcoeff2 (u (φ n) - ⇑f) k‖ ^ 2 = ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2 := fun k => by
      change ‖fcoeff2 (fun p => u (φ n) p - f p) k‖ ^ 2 = ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2
      rw [fcoeff2_sub ((hu (φ n)).integrable one_le_two) ((Lp.memLp f).integrable one_le_two) k, hf_coeff k]
    have ht := (hp.congr_fun fun k => (hfc k).symm).tsum_eq
    have hsub_eq : ∫ p, ‖(u (φ n) - ⇑f) p‖ ^ 2 ∂μT2 = ∫ p, ‖u (φ n) p - f p‖ ^ 2 ∂μT2 := rfl
    rw [hsub_eq] at ht
    rw [ht, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 twoPi_pos.ne'), one_mul]
  have hsplit := rellich_split box (fcoeff2 (u (φ n))) c
    ((inHs_mono (Nat.zero_le 1) (hH1_sum (φ n))).congr fun k => by simp) hc_l2
  have hb_lt : ∑ k ∈ box, ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2 < ε / (2 * twoPi ^ 2) := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  have hM_bd : 4 * C / M < ε / (2 * twoPi ^ 2) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * C) (by positivity) (le_max_right 1 (16 * twoPi ^ 2 * (C + 1) / ε))
    have h2 : 4 * C / (16 * twoPi ^ 2 * (C + 1) / ε) < ε / (2 * twoPi ^ 2) := by
      rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2p : 0 < twoPi ^ 2 := sq_pos_of_pos twoPi_pos
      have hpos : 0 < ε * twoPi ^ 2 := mul_pos hε h2p
      have hle := mul_le_mul_of_nonneg_left (show 8 * C ≤ 16 * (C + 1) by linarith) hpos.le
      nlinarith
    exact h1.trans_lt h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), hsq_eq, hsplit]
  calc twoPi ^ 2 * ((∑ k ∈ box, ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2) +
          ∑' k, (if k ∈ box then (0 : ℝ) else ‖fcoeff2 (u (φ n)) k - c k‖ ^ 2))
      < twoPi ^ 2 * (ε / (2 * twoPi ^ 2) + ε / (2 * twoPi ^ 2)) :=
        mul_lt_mul_of_pos_left (add_lt_add hb_lt ((htail_bd n).trans_lt hM_bd)) (sq_pos_of_pos twoPi_pos)
    _ = ε := by field_simp [twoPi_pos.ne']; ring

/-- Rellich-Kondrachov compactness on `𝕋²`. -/
lemma torus_l2_rellich {u : ℕ → ℝ × ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n, MemLp (u n) 2 μT2)
    (hH1 : ∀ n, ∑' k : ℤ × ℤ, wt k * ‖fcoeff2 (u n) k‖ ^ 2 ≤ C)
    (hH1_sum : ∀ n, InHs 1 (fcoeff2 (u n))) :
    ∃ (φ : ℕ → ℕ) (f : Lp ℂ 2 μT2),
      StrictMono φ ∧ Tendsto (fun n => ∫ p, ‖u (φ n) p - f p‖ ^ 2 ∂μT2) atTop (𝓝 0) := by
  have hH1_sum' : ∀ n, Summable (fun k : ℤ × ℤ => wt k * ‖fcoeff2 (u n) k‖ ^ 2) := fun n =>
    (hH1_sum n).congr fun k => by rw [pow_one]
  have hbd_k : ∀ k n, ‖fcoeff2 (u n) k‖ ≤ Real.sqrt C := fun k n => by
    have h1 : wt k * ‖fcoeff2 (u n) k‖ ^ 2 ≤ ∑' j, wt j * ‖fcoeff2 (u n) j‖ ^ 2 :=
      (hH1_sum' n).le_tsum k fun j _ => mul_nonneg (wt_pos j).le (sq_nonneg _)
    have h2 : ‖fcoeff2 (u n) k‖ ^ 2 ≤ C :=
      (le_mul_of_one_le_left (sq_nonneg _) (wt_ge_one k)).trans (h1.trans (hH1 n))
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h2)
  obtain ⟨φ, c, hφ_mono, hc_tend⟩ := rellich_diag (fun k n => fcoeff2 (u n) k) hbd_k
  have hc_H1 : ∀ s : Finset (ℤ × ℤ), ∑ k ∈ s, wt k * ‖c k‖ ^ 2 ≤ C := fun s => by
    have hfin_t : Tendsto (fun n => ∑ k ∈ s, wt k * ‖fcoeff2 (u (φ n)) k‖ ^ 2) atTop
        (𝓝 (∑ k ∈ s, wt k * ‖c k‖ ^ 2)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        simpa only [Finset.sum_insert ha] using (((hc_tend a).norm.pow 2).const_mul (wt a)).add ih
    exact le_of_tendsto hfin_t (Filter.Eventually.of_forall fun n =>
      ((hH1_sum' (φ n)).sum_le_tsum s fun j _ => mul_nonneg (wt_pos j).le (sq_nonneg _)).trans (hH1 (φ n)))
  have hc_H1_sum' : Summable (fun k : ℤ × ℤ => wt k * ‖c k‖ ^ 2) :=
    summable_of_sum_le (fun k => mul_nonneg (wt_pos k).le (sq_nonneg _)) hc_H1
  have hc_H1_sum : InHs 1 c := hc_H1_sum'.congr fun k => by rw [pow_one]
  have hc_l2 : Summable (fun k : ℤ × ℤ => ‖c k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => le_mul_of_one_le_left (sq_nonneg _) (wt_ge_one k)) hc_H1_sum'
  have hc_H1_le : ∑' k, wt k * ‖c k‖ ^ 2 ≤ C :=
    Real.tsum_le_of_sum_le (fun k => mul_nonneg (wt_pos k).le (sq_nonneg _)) hc_H1
  obtain ⟨f, hf_coeff, _⟩ := torus_l2_of_ell2 hc_l2
  exact ⟨φ, f, hφ_mono, rellich_finish hC hu hH1 hH1_sum hc_tend hc_H1_sum hc_l2 hc_H1_le hf_coeff⟩

/-- 1D periodic Gagliardo-Nirenberg bound on `[0, 2π]`. -/
private lemma sup_sq_le_l1_per {g g' : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgd : ∀ x, HasDerivAt g (g' x) x) (hg'c : Continuous g') {x : ℝ} (hI : x ∈ Set.Icc (0 : ℝ) twoPi) :
    g x ^ 2 ≤ twoPi⁻¹ * (∫ t in (0 : ℝ)..twoPi, g t ^ 2) +
      2 * (∫ t in (0 : ℝ)..twoPi, |g t| * |g' t|) := by
  have havg_c : Continuous (fun t => g t ^ 2) := hg.continuous.pow 2
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, ⟨le_rfl, twoPi_pos.le⟩⟩ : (Set.Icc (0 : ℝ) twoPi).Nonempty) havg_c.continuousOn
  have hmin_le : g t_min ^ 2 ≤ twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, g t ^ 2 := by
    have h1 : ∫ _ in (0 : ℝ)..twoPi, g t_min ^ 2 ≤ ∫ t in (0 : ℝ)..twoPi, g t ^ 2 :=
      intervalIntegral.integral_mono_on twoPi_pos.le intervalIntegrable_const
        (havg_c.intervalIntegrable 0 twoPi) (fun t ht => hmin ht)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    calc g t_min ^ 2 = twoPi⁻¹ * (twoPi * g t_min ^ 2) := by field_simp [twoPi_pos.ne']
      _ ≤ twoPi⁻¹ * ∫ t in (0 : ℝ)..twoPi, g t ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hftc : g x ^ 2 - g t_min ^ 2 = ∫ t in t_min..x, 2 * g t * g' t := by
    have hd : ∀ t ∈ Set.uIcc t_min x, HasDerivAt (fun s => g s ^ 2) (2 * g t * g' t) t := fun t _ =>
      ((hgd t).pow 2).congr_deriv (by ring)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul hg.continuous |>.mul hg'c).intervalIntegrable t_min x)).symm
  have hbd : |∫ t in t_min..x, 2 * g t * g' t| ≤ 2 * ∫ t in (0 : ℝ)..twoPi, |g t| * |g' t| := by
    have hhi : |∫ t in t_min..x, 2 * g t * g' t| ≤ ∫ t in Set.uIoc t_min x, |2 * g t * g' t| := by
      rcases le_total t_min x with h | h
      · rw [Set.uIoc_of_le h, ← intervalIntegral.integral_of_le h]
        exact intervalIntegral.abs_integral_le_integral_abs h
      · rw [intervalIntegral.integral_symm, abs_neg, Set.uIoc_of_ge h, ← intervalIntegral.integral_of_le h]
        exact intervalIntegral.abs_integral_le_integral_abs h
    have hsub : Set.uIoc t_min x ⊆ Set.Ioc 0 twoPi := fun t ht => by
      rcases le_total t_min x with h | h
      · rw [Set.uIoc_of_le h] at ht; exact ⟨lt_of_le_of_lt ht_min.1 ht.1, ht.2.trans hI.2⟩
      · rw [Set.uIoc_of_ge h] at ht; exact ⟨lt_of_le_of_lt hI.1 ht.1, ht.2.trans ht_min.2⟩
    have hmono : ∫ t in Set.uIoc t_min x, |2 * g t * g' t| ≤ ∫ t in Set.Ioc 0 twoPi, |2 * g t * g' t| :=
      setIntegral_mono_set ((continuous_const.mul hg.continuous |>.mul hg'c).abs.continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self) (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall fun _ ht => hsub ht)
    refine hhi.trans (hmono.trans_eq ?_)
    rw [← intervalIntegral.integral_of_le twoPi_pos.le, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hle_diff : g x ^ 2 - g t_min ^ 2 ≤ 2 * ∫ t in (0 : ℝ)..twoPi, |g t| * |g' t| := by
    rw [hftc]; exact (le_abs_self _).trans hbd
  calc g x ^ 2 = g t_min ^ 2 + (g x ^ 2 - g t_min ^ 2) := by ring
    _ ≤ twoPi⁻¹ * (∫ t in (0 : ℝ)..twoPi, g t ^ 2) + 2 * ∫ t in (0 : ℝ)..twoPi, |g t| * |g' t| := add_le_add hmin_le hle_diff

private lemma cs_2d {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    ∫ p, a p * b p ∂μT2 ≤ Real.sqrt (∫ p, a p ^ 2 ∂μT2) * Real.sqrt (∫ p, b p ^ 2 ∂μT2) := by
  have hia := integrable_μT2_of_cont (ha.pow 2)
  have hib := integrable_μT2_of_cont (hb.pow 2)
  have hiab := integrable_μT2_of_cont (ha.mul hb)
  let A := ∫ p, a p ^ 2 ∂μT2; let B := ∫ p, b p ^ 2 ∂μT2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ Real.sqrt A * Real.sqrt B
  have ham : ∀ t : ℝ, 0 < t → ∫ p, a p * b p ∂μT2 ≤ (t / 2) * A + (1 / (2 * t)) * B := fun t ht => by
    calc ∫ p, a p * b p ∂μT2
        ≤ ∫ p, ((t / 2) * a p ^ 2 + (1 / (2 * t)) * b p ^ 2) ∂μT2 :=
          integral_mono hiab ((hia.const_mul _).add (hib.const_mul _)) fun p => by
            have h1 : 2 * t * (a p * b p) ≤ t ^ 2 * a p ^ 2 + b p ^ 2 := by nlinarith [sq_nonneg (t * a p - b p)]
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : 0 ≤ 2 * t))
            have heq1 : (2 * t)⁻¹ * (2 * t * (a p * b p)) = a p * b p := by field_simp [ht.ne']
            have heq2 : (2 * t)⁻¹ * (t ^ 2 * a p ^ 2 + b p ^ 2) = t / 2 * a p ^ 2 + 1 / (2 * t) * b p ^ 2 := by field_simp [ht.ne']
            rwa [heq1, heq2] at h2
      _ = (t / 2) * A + (1 / (2 * t)) * B := by
          have ha := integral_add (hia.const_mul (t / 2)) (hib.const_mul (1 / (2 * t)))
          calc ∫ p, (t / 2 * a p ^ 2 + 1 / (2 * t) * b p ^ 2) ∂μT2
              = (∫ p, t / 2 * a p ^ 2 ∂μT2) + ∫ p, 1 / (2 * t) * b p ^ 2 ∂μT2 := ha
            _ = (t / 2) * A + (1 / (2 * t)) * B := by rw [integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]; refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := ham ((B + 1) / (2 * ε)) (by positivity); rw [hA0, mul_zero, zero_add] at h1
    have h2 : 1 / (2 * ((B + 1) / (2 * ε))) * B ≤ ε := by
      rw [show 1 / (2 * ((B + 1) / (2 * ε))) * B = ε * (B / (B + 1)) by field_simp]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]; refine le_of_forall_pos_le_add fun ε hε => ?_
      have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h1 := ham (2 * ε / A) (by positivity)
      rw [hB0, mul_zero, add_zero, show (2 * ε / A) / 2 * A = ε by field_simp [hAp.ne']] at h1; linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have h1 := ham (Real.sqrt B / Real.sqrt A) (by positivity)
      have hsA := Real.sqrt_pos.mpr hAp; have hsB := Real.sqrt_pos.mpr hBp
      have heq : (Real.sqrt B / Real.sqrt A) / 2 * A + 1 / (2 * (Real.sqrt B / Real.sqrt A)) * B =
          Real.sqrt A * Real.sqrt B := by
        have hAA := (Real.mul_self_sqrt hAp.le).symm; have hBB := (Real.mul_self_sqrt hBp.le).symm
        calc (Real.sqrt B / Real.sqrt A) / 2 * A + 1 / (2 * (Real.sqrt B / Real.sqrt A)) * B
            = (Real.sqrt B / Real.sqrt A) / 2 * (Real.sqrt A * Real.sqrt A) +
              1 / (2 * (Real.sqrt B / Real.sqrt A)) * (Real.sqrt B * Real.sqrt B) := by rw [← hAA, ← hBB]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsA.ne', hsB.ne']; ring
      linarith

private lemma ladyzhenskaya_slice (δ : ℝ) (hδ : 0 < δ) (z df : ℂ) (g : ℝ → ℂ) (t : ℝ)
    (hg : HasDerivAt g df t) (hgt : g t = z) :
    HasDerivAt (fun s => Real.sqrt (‖g s‖ ^ 2 + δ ^ 2))
      ((z.re * df.re + z.im * df.im) / Real.sqrt (‖z‖ ^ 2 + δ ^ 2)) t := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : HasDerivAt (fun s => (g s).re) df.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have him : HasDerivAt (fun s => (g s).im) df.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hsqd : HasDerivAt (fun s => (g s).re ^ 2 + (g s).im ^ 2 + δ ^ 2)
      (2 * (z.re * df.re + z.im * df.im)) t :=
    (((hre.pow 2).add (him.pow 2)).add (hasDerivAt_const t (δ ^ 2))).congr_deriv (by rw [hgt]; ring)
  have hpos : (g t).re ^ 2 + (g t).im ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have hs := (Real.hasDerivAt_sqrt hpos).comp t hsqd
  have hfeq : (fun s => Real.sqrt (‖g s‖ ^ 2 + δ ^ 2)) =
      fun s => Real.sqrt ((g s).re ^ 2 + (g s).im ^ 2 + δ ^ 2) :=
    funext fun s => by rw [hsq (g s)]
  rw [hfeq]
  exact hs.congr_deriv (by rw [hgt, hsq z]; ring)

private lemma ladyzhenskaya_delta {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f)
    (hdx_c : Continuous (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1))
    (hdy_c : Continuous (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2))
    (δ : ℝ) (hδ : 0 < δ) :
    let h : ℝ × ℝ → ℝ := fun p => Real.sqrt (‖f p‖ ^ 2 + δ ^ 2)
    let Iδ := ∫ p, h p ^ 2 ∂μT2
    let Ix := ∫ p, ‖deriv (fun x => f (x, p.2)) p.1‖ ^ 2 ∂μT2
    let Iy := ∫ p, ‖deriv (fun y => f (p.1, y)) p.2‖ ^ 2 ∂μT2
    ∫ p, h p ^ 4 ∂μT2 ≤
      (twoPi⁻¹ * Iδ + 2 * Real.sqrt Iδ * Real.sqrt Ix) *
      (twoPi⁻¹ * Iδ + 2 * Real.sqrt Iδ * Real.sqrt Iy) := by
  intro h Iδ Ix Iy
  have hsq_eq : ∀ p, ‖f p‖ ^ 2 = (f p).re ^ 2 + (f p).im ^ 2 := fun p => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq_cd : ContDiff ℝ 1 (fun p => ‖f p‖ ^ 2 + δ ^ 2) := by
    rw [show (fun p => ‖f p‖ ^ 2 + δ ^ 2) = fun p => (f p).re ^ 2 + (f p).im ^ 2 + δ ^ 2
      from funext fun p => by rw [hsq_eq p]]
    exact (((Complex.reCLM.contDiff.comp (hf.of_le one_le_smTop)).pow 2).add
      ((Complex.imCLM.contDiff.comp (hf.of_le one_le_smTop)).pow 2)).add contDiff_const
  have hh_cd : ContDiff ℝ 1 h := contDiff_iff_contDiffAt.mpr fun p =>
    (Real.contDiffAt_sqrt (by positivity : ‖f p‖ ^ 2 + δ ^ 2 ≠ 0)).comp p hsq_cd.contDiffAt
  have hhh_pos : ∀ p, 0 < h p := fun p => Real.sqrt_pos.mpr (by positivity)
  have hcs_re : ∀ p (df : ℂ), |((f p).re * df.re + (f p).im * df.im) / h p| ≤ ‖df‖ := fun p df => by
    rw [abs_div, abs_of_pos (hhh_pos p), div_le_iff₀ (hhh_pos p)]
    have h1 : ((f p).re * df.re + (f p).im * df.im) ^ 2 ≤ ((f p).re ^ 2 + (f p).im ^ 2) * (df.re ^ 2 + df.im ^ 2) := by
      nlinarith [sq_nonneg ((f p).re * df.im - (f p).im * df.re)]
    have hn2 : df.re ^ 2 + df.im ^ 2 = ‖df‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [← hsq_eq p, hn2, ← mul_pow] at h1
    have h2 := abs_le_of_sq_le_sq h1 (by positivity)
    have hfh : ‖f p‖ ≤ h p := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
    exact h2.trans (mul_le_mul_of_nonneg_right hfh (norm_nonneg _) |>.trans_eq (mul_comm _ _))
  let hx : ℝ × ℝ → ℝ := fun p => ((f p).re * (deriv (fun x => f (x, p.2)) p.1).re +
    (f p).im * (deriv (fun x => f (x, p.2)) p.1).im) / h p
  let hy : ℝ × ℝ → ℝ := fun p => ((f p).re * (deriv (fun y => f (p.1, y)) p.2).re +
    (f p).im * (deriv (fun y => f (p.1, y)) p.2).im) / h p
  have hhx_c : Continuous hx :=
    (((Complex.reCLM.continuous.comp hf.continuous).mul (Complex.reCLM.continuous.comp hdx_c)).add
      ((Complex.imCLM.continuous.comp hf.continuous).mul (Complex.imCLM.continuous.comp hdx_c))).div
      hh_cd.continuous (fun p => (hhh_pos p).ne')
  have hhy_c : Continuous hy :=
    (((Complex.reCLM.continuous.comp hf.continuous).mul (Complex.reCLM.continuous.comp hdy_c)).add
      ((Complex.imCLM.continuous.comp hf.continuous).mul (Complex.imCLM.continuous.comp hdy_c))).div
      hh_cd.continuous (fun p => (hhh_pos p).ne')
  let A : ℝ → ℝ := fun y => twoPi⁻¹ * (∫ x in (0 : ℝ)..twoPi, h (x, y) ^ 2) +
    2 * (∫ x in (0 : ℝ)..twoPi, h (x, y) * |hx (x, y)|)
  let B : ℝ → ℝ := fun x => twoPi⁻¹ * (∫ y in (0 : ℝ)..twoPi, h (x, y) ^ 2) +
    2 * (∫ y in (0 : ℝ)..twoPi, h (x, y) * |hy (x, y)|)
  have hc1 : Continuous (fun p : ℝ × ℝ => h (p.2, p.1) ^ 2) := (hh_cd.continuous.comp continuous_swap).pow 2
  have hc2 : Continuous (fun p : ℝ × ℝ => h (p.2, p.1) * |hx (p.2, p.1)|) :=
    (hh_cd.continuous.comp continuous_swap).mul (hhx_c.abs.comp continuous_swap)
  have hc3 : Continuous (fun p : ℝ × ℝ => h p ^ 2) := hh_cd.continuous.pow 2
  have hc4 : Continuous (fun p : ℝ × ℝ => h p * |hy p|) := hh_cd.continuous.mul hhy_c.abs
  have hA_c : Continuous A :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => h (x, y) ^ 2) hc1 0 twoPi).const_mul _).add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => h (x, y) * |hx (x, y)|) hc2 0 twoPi).const_mul _)
  have hB_c : Continuous B :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x y => h (x, y) ^ 2) hc3 0 twoPi).const_mul _).add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x y => h (x, y) * |hy (x, y)|) hc4 0 twoPi).const_mul _)
  have hprod_le : ∫ p, h p ^ 4 ∂μT2 ≤ (∫ y in Set.Ioc 0 twoPi, A y) * (∫ x in Set.Ioc 0 twoPi, B x) := by
    have hi_BA := integrable_μT2_of_cont ((hB_c.comp continuous_fst).mul (hA_c.comp continuous_snd))
    have hm := integral_mono_ae (integrable_μT2_of_cont (hh_cd.continuous.pow 4)) hi_BA (by
      filter_upwards [ae_mem_μT2] with p hp
      have h1 : h p ^ 2 ≤ A p.2 := by
        simpa [A, abs_of_pos (hhh_pos _)] using sup_sq_le_l1_per
          (hh_cd.comp (contDiff_id.prodMk contDiff_const))
          (fun x => ladyzhenskaya_slice δ hδ (f (x, p.2)) _ (fun s => f (s, p.2)) x
            ((hasDerivAt_slice_x hf (x, p.2)).congr_deriv (hasDerivAt_slice_x hf (x, p.2)).deriv.symm) rfl)
          (hhx_c.comp (continuous_id.prodMk continuous_const)) (Set.Ioc_subset_Icc_self hp.1)
      have h2 : h p ^ 2 ≤ B p.1 := by
        simpa [B, abs_of_pos (hhh_pos _)] using sup_sq_le_l1_per
          (hh_cd.comp (contDiff_const.prodMk contDiff_id))
          (fun y => ladyzhenskaya_slice δ hδ (f (p.1, y)) _ (fun s => f (p.1, s)) y
            ((hasDerivAt_slice_y hf (p.1, y)).congr_deriv (hasDerivAt_slice_y hf (p.1, y)).deriv.symm) rfl)
          (hhy_c.comp (continuous_const.prodMk continuous_id)) (Set.Ioc_subset_Icc_self hp.2)
      calc h p ^ 4 = h p ^ 2 * h p ^ 2 := by ring
        _ ≤ B p.1 * A p.2 := mul_le_mul h2 h1 (sq_nonneg _) (by linarith [sq_nonneg (h p)]))
    rw [integral_prod _ hi_BA] at hm
    have heq : ∫ x in Set.Ioc 0 twoPi, ∫ y in Set.Ioc 0 twoPi, B x * A y =
        (∫ y in Set.Ioc 0 twoPi, A y) * ∫ x in Set.Ioc 0 twoPi, B x := by
      have h1 : ∀ x, ∫ y in Set.Ioc 0 twoPi, B x * A y = B x * ∫ y in Set.Ioc 0 twoPi, A y :=
        fun x => integral_const_mul (B x) A
      simp_rw [h1]; rw [integral_mul_const, mul_comm]
    exact hm.trans_eq heq
  have hIA_le : ∫ y in Set.Ioc 0 twoPi, A y ≤ twoPi⁻¹ * Iδ + 2 * Real.sqrt Iδ * Real.sqrt Ix := by
    have hi_h2 : Integrable (fun p => h p ^ 2) μT2 := integrable_μT2_of_cont hc3
    have hi_hhx : Integrable (fun p => h p * |hx p|) μT2 := integrable_μT2_of_cont (hh_cd.continuous.mul hhx_c.abs)
    have h1 : ∫ y in Set.Ioc 0 twoPi, ∫ x in (0 : ℝ)..twoPi, h (x, y) ^ 2 = Iδ := by
      simp only [intervalIntegral.integral_of_le twoPi_pos.le, Iδ]
      rw [← integral_integral_swap hi_h2, ← integral_prod _ hi_h2]
    have h2 : ∫ y in Set.Ioc 0 twoPi, ∫ x in (0 : ℝ)..twoPi, h (x, y) * |hx (x, y)| = ∫ p, h p * |hx p| ∂μT2 := by
      simp only [intervalIntegral.integral_of_le twoPi_pos.le]
      rw [← integral_integral_swap hi_hhx, ← integral_prod _ hi_hhx]
    have hi1 : IntegrableOn (fun y => ∫ x in (0 : ℝ)..twoPi, h (x, y) ^ 2) (Set.Ioc 0 twoPi) volume :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => h (x, y) ^ 2) hc1 0 twoPi).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun y => ∫ x in (0 : ℝ)..twoPi, h (x, y) * |hx (x, y)|) (Set.Ioc 0 twoPi) volume :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => h (x, y) * |hx (x, y)|) hc2 0 twoPi).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [show ∫ y in Set.Ioc 0 twoPi, A y = twoPi⁻¹ * Iδ + 2 * ∫ p, h p * |hx p| ∂μT2 by
      dsimp [A]; rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul, h1, h2]]
    have hix_le : ∫ p, |hx p| ^ 2 ∂μT2 ≤ Ix :=
      integral_mono (integrable_μT2_of_cont (hhx_c.abs.pow 2)) (integrable_μT2_of_cont (hdx_c.norm.pow 2))
        fun p => pow_le_pow_left₀ (abs_nonneg _) (hcs_re p _) 2
    linarith [(cs_2d hh_cd.continuous hhx_c.abs).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hix_le) (Real.sqrt_nonneg _))]
  have hIB_le : ∫ x in Set.Ioc 0 twoPi, B x ≤ twoPi⁻¹ * Iδ + 2 * Real.sqrt Iδ * Real.sqrt Iy := by
    have hi_h2 : Integrable (fun p => h p ^ 2) μT2 := integrable_μT2_of_cont hc3
    have hi_hhy : Integrable (fun p => h p * |hy p|) μT2 := integrable_μT2_of_cont hc4
    have h1 : ∫ x in Set.Ioc 0 twoPi, ∫ y in (0 : ℝ)..twoPi, h (x, y) ^ 2 = Iδ := by
      simp only [intervalIntegral.integral_of_le twoPi_pos.le, Iδ]; exact (integral_prod _ hi_h2).symm
    have h2 : ∫ x in Set.Ioc 0 twoPi, ∫ y in (0 : ℝ)..twoPi, h (x, y) * |hy (x, y)| = ∫ p, h p * |hy p| ∂μT2 := by
      simp only [intervalIntegral.integral_of_le twoPi_pos.le]; exact (integral_prod _ hi_hhy).symm
    have hi1 : IntegrableOn (fun x => ∫ y in (0 : ℝ)..twoPi, h (x, y) ^ 2) (Set.Ioc 0 twoPi) volume :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => h (x, y) ^ 2) hc3 0 twoPi).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun x => ∫ y in (0 : ℝ)..twoPi, h (x, y) * |hy (x, y)|) (Set.Ioc 0 twoPi) volume :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => h (x, y) * |hy (x, y)|) hc4 0 twoPi).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [show ∫ x in Set.Ioc 0 twoPi, B x = twoPi⁻¹ * Iδ + 2 * ∫ p, h p * |hy p| ∂μT2 by
      dsimp [B]; rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul, h1, h2]]
    have hiy_le : ∫ p, |hy p| ^ 2 ∂μT2 ≤ Iy :=
      integral_mono (integrable_μT2_of_cont (hhy_c.abs.pow 2)) (integrable_μT2_of_cont (hdy_c.norm.pow 2))
        fun p => pow_le_pow_left₀ (abs_nonneg _) (hcs_re p _) 2
    linarith [(cs_2d hh_cd.continuous hhy_c.abs).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hiy_le) (Real.sqrt_nonneg _))]
  exact hprod_le.trans (mul_le_mul hIA_le hIB_le
    (setIntegral_nonneg measurableSet_Ioc fun _ _ => add_nonneg
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg twoPi_pos.le fun _ _ => sq_nonneg _))
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg twoPi_pos.le fun _ _ => mul_nonneg (hhh_pos _).le (abs_nonneg _))))
    (by positivity))

/-- 2D periodic Ladyzhenskaya inequality on `(0, 2π]²`. -/
lemma ladyzhenskaya_torus {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) :
    let I2 := ∫ p, ‖f p‖ ^ 2 ∂μT2
    let Ix := ∫ p, ‖deriv (fun x => f (x, p.2)) p.1‖ ^ 2 ∂μT2
    let Iy := ∫ p, ‖deriv (fun y => f (p.1, y)) p.2‖ ^ 2 ∂μT2
    ∫ p, ‖f p‖ ^ 4 ∂μT2 ≤
      (twoPi⁻¹ * I2 + 2 * Real.sqrt I2 * Real.sqrt Ix) *
      (twoPi⁻¹ * I2 + 2 * Real.sqrt I2 * Real.sqrt Iy) := by
  intro I2 Ix Iy
  have hdx_c : Continuous (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) = fun p => fderiv ℝ f p (1, 0)
      from funext fun p => (hasDerivAt_slice_x hf p).deriv]
    exact (hf.continuous_fderiv smTop_ne_zero).clm_apply continuous_const
  have hdy_c : Continuous (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) = fun p => fderiv ℝ f p (0, 1)
      from funext fun p => (hasDerivAt_slice_y hf p).deriv]
    exact (hf.continuous_fderiv smTop_ne_zero).clm_apply continuous_const
  have hIδ_eq : ∀ δ : ℝ, ∫ p, Real.sqrt (‖f p‖ ^ 2 + δ ^ 2) ^ 2 ∂μT2 = I2 + twoPi ^ 2 * δ ^ 2 := fun δ => by
    have h1 : Integrable (fun p => ‖f p‖ ^ 2) μT2 := integrable_μT2_of_cont (hf.continuous.norm.pow 2)
    have h2 : Integrable (fun _ : ℝ × ℝ => δ ^ 2) μT2 := integrable_const _
    simp_rw [show ∀ p, Real.sqrt (‖f p‖ ^ 2 + δ ^ 2) ^ 2 = ‖f p‖ ^ 2 + δ ^ 2 from fun p => Real.sq_sqrt (by positivity)]
    rw [integral_add h1 h2, integral_const, smul_eq_mul, Measure.real,
      show μT2 Set.univ = ENNReal.ofReal (twoPi * twoPi) by
        rw [μT2, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul twoPi_pos.le],
      ENNReal.toReal_ofReal (by positivity)]; dsimp only [I2]; ring
  have hf4_le : ∀ δ : ℝ, 0 < δ → ∫ p, ‖f p‖ ^ 4 ∂μT2 ≤
      (twoPi⁻¹ * (I2 + twoPi ^ 2 * δ ^ 2) + 2 * Real.sqrt (I2 + twoPi ^ 2 * δ ^ 2) * Real.sqrt Ix) *
      (twoPi⁻¹ * (I2 + twoPi ^ 2 * δ ^ 2) + 2 * Real.sqrt (I2 + twoPi ^ 2 * δ ^ 2) * Real.sqrt Iy) := fun δ hδ => by
    have hi1 : Integrable (fun p => ‖f p‖ ^ 4) μT2 := integrable_μT2_of_cont (hf.continuous.norm.pow 4)
    have hi2 : Integrable (fun p => Real.sqrt (‖f p‖ ^ 2 + δ ^ 2) ^ 4) μT2 :=
      integrable_μT2_of_cont ((Real.continuous_sqrt.comp ((hf.continuous.norm.pow 2).add continuous_const)).pow 4)
    have hmono := integral_mono hi1 hi2 fun p => by
      dsimp only
      rw [show Real.sqrt (‖f p‖ ^ 2 + δ ^ 2) ^ 4 = (Real.sqrt (‖f p‖ ^ 2 + δ ^ 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity), show ‖f p‖ ^ 4 = (‖f p‖ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg δ]) 2
    exact hmono.trans (by simpa only [hIδ_eq δ] using ladyzhenskaya_delta hf hdx_c hdy_c δ hδ)
  have hlim_d : Tendsto (fun n : ℕ =>
      (twoPi⁻¹ * (I2 + twoPi ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) +
        2 * Real.sqrt (I2 + twoPi ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) * Real.sqrt Ix) *
      (twoPi⁻¹ * (I2 + twoPi ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) +
        2 * Real.sqrt (I2 + twoPi ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) * Real.sqrt Iy)) atTop
      (𝓝 ((twoPi⁻¹ * I2 + 2 * Real.sqrt I2 * Real.sqrt Ix) *
          (twoPi⁻¹ * I2 + 2 * Real.sqrt I2 * Real.sqrt Iy))) := by
    have hδ0 : Tendsto (fun n : ℕ => I2 + twoPi ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 I2) := by
      simpa using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (twoPi ^ 2))
    exact (((hδ0.const_mul twoPi⁻¹).add (((Real.continuous_sqrt.tendsto I2).comp hδ0).const_mul 2 |>.mul_const (Real.sqrt Ix))).mul
      ((hδ0.const_mul twoPi⁻¹).add (((Real.continuous_sqrt.tendsto I2).comp hδ0).const_mul 2 |>.mul_const (Real.sqrt Iy))))
  exact ge_of_tendsto hlim_d (Filter.Eventually.of_forall fun n => hf4_le (1 / ((n : ℝ) + 1)) (by positivity))

end TorusH
end GeoFreeBdy
