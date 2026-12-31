import Mathlib
import Conjectures.EdgePublic.FerroLikelihoodSixModes.FixedKTrace
import Conjectures.EdgePublic.FerroLikelihoodSixModes.SixModesCLT

namespace FerroPermCmp

open Finset BigOperators MeasureTheory

section GaussianMollifier

private noncomputable def gaussPDF (v m y : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(y - m) ^ 2 / (2 * v))

private lemma gaussPDF_nonneg {v : ℝ} (m y : ℝ) : 0 ≤ gaussPDF v m y := by
  unfold gaussPDF; positivity

private lemma gaussPDF_symm (v x y : ℝ) : gaussPDF v x y = gaussPDF v y x := by
  unfold gaussPDF
  have h : (y - x) ^ 2 = (x - y) ^ 2 := by ring
  rw [h]

private lemma gaussPDF_integrable {v : ℝ} (hv : 0 < v) (m : ℝ) :
    Integrable (gaussPDF v m) volume := by
  have heq : gaussPDF v m = fun y : ℝ =>
      (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(1 / (2 * v)) * (y - m) ^ 2) := by
    funext y; unfold gaussPDF; congr 2; ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * v))).comp_sub_right m).const_mul _

private lemma gaussPDF_integral_one {v : ℝ} (hv : 0 < v) (m : ℝ) :
    ∫ y : ℝ, gaussPDF v m y = 1 := by
  have hrew : (fun y : ℝ => gaussPDF v m y) =
      fun y : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(1 / (2 * v)) * (y - m) ^ 2) := by
    funext y; unfold gaussPDF; congr 2; ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / (2 * v)) * y ^ 2)) m,
    integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / (1 / (2 * v)) = 2 * Real.pi * v := by field_simp
  rw [hdiv]
  have hs : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma gaussPDF_exp_eq {v : ℝ} (hv : 0 < v) (c m y : ℝ) :
    Real.exp (c * y) * gaussPDF v m y =
      Real.exp (c * m + c ^ 2 * v / 2) * gaussPDF v (m + c * v) y := by
  unfold gaussPDF
  have hv_ne : v ≠ 0 := hv.ne'
  have hexp : c * y + (-(y - m) ^ 2 / (2 * v)) =
      (c * m + c ^ 2 * v / 2) + (-(y - (m + c * v)) ^ 2 / (2 * v)) := by
    field_simp; ring
  calc Real.exp (c * y) * ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(y - m) ^ 2 / (2 * v)))
      = (1 / Real.sqrt (2 * Real.pi * v)) * (Real.exp (c * y) * Real.exp (-(y - m) ^ 2 / (2 * v))) := by ring
    _ = (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (c * y + (-(y - m) ^ 2 / (2 * v))) := by
        rw [Real.exp_add]
    _ = (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp ((c * m + c ^ 2 * v / 2) + (-(y - (m + c * v)) ^ 2 / (2 * v))) := by
        rw [hexp]
    _ = Real.exp (c * m + c ^ 2 * v / 2) *
          ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(y - (m + c * v)) ^ 2 / (2 * v))) := by
        rw [Real.exp_add]; ring

private lemma gaussPDF_exp_integrable {v : ℝ} (hv : 0 < v) (c m : ℝ) :
    Integrable (fun y : ℝ => Real.exp (c * y) * gaussPDF v m y) volume := by
  have h := (gaussPDF_integrable hv (m + c * v)).const_mul (Real.exp (c * m + c ^ 2 * v / 2))
  exact h.congr (Filter.Eventually.of_forall fun y => (gaussPDF_exp_eq hv c m y).symm)

private lemma gaussPDF_exp_integral {v : ℝ} (hv : 0 < v) (c m : ℝ) :
    ∫ y : ℝ, Real.exp (c * y) * gaussPDF v m y = Real.exp (c * m + c ^ 2 * v / 2) := by
  have h : (fun y : ℝ => Real.exp (c * y) * gaussPDF v m y) =
      fun y : ℝ => Real.exp (c * m + c ^ 2 * v / 2) * gaussPDF v (m + c * v) y :=
    funext fun y => gaussPDF_exp_eq hv c m y
  rw [h, integral_const_mul, gaussPDF_integral_one hv, mul_one]

private lemma gaussPDF_eq_fourier {v : ℝ} (hv : 0 < v) (m y : ℝ) :
    gaussPDF v m y =
      (1 / (2 * Real.pi)) *
        (∫ u : ℝ, Complex.exp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (((u * (y - m) : ℝ) : ℂ) * Complex.I)).re := by
  have hb_re : ((-(v / 2 : ℝ) : ℂ)).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re]; linarith
  have hq := integral_cexp_quadratic hb_re (((y - m : ℝ) : ℂ) * Complex.I) 0
  have hfun : (fun u : ℝ => Complex.exp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (((u * (y - m) : ℝ) : ℂ) * Complex.I)) =
      fun u : ℝ => Complex.exp (((-(v / 2 : ℝ) : ℂ)) * (u : ℂ) ^ 2 +
        (((y - m : ℝ) : ℂ) * Complex.I) * (u : ℂ) + 0) := by
    funext u
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfun, hq]
  have hneg : -((-(v / 2 : ℝ) : ℂ)) = ((v / 2 : ℝ) : ℂ) := by push_cast; ring
  have hdiv_r : (Real.pi : ℂ) / ((v / 2 : ℝ) : ℂ) = ((2 * Real.pi / v : ℝ) : ℂ) := by
    have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    push_cast; field_simp
  have hsqrt_c : (((2 * Real.pi / v : ℝ) : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  have hexp_arg : (0 : ℂ) - (((y - m : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * ((-(v / 2 : ℝ) : ℂ))) =
      ((-(y - m) ^ 2 / (2 * v) : ℝ) : ℂ) := by
    have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    rw [mul_pow, Complex.I_sq]
    push_cast; field_simp; ring
  rw [hneg, hdiv_r, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, hsqrt_c, hexp_arg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold gaussPDF
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hfac : (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / v) = 1 / Real.sqrt (2 * Real.pi * v) := by
    rw [Real.sqrt_div hpi2.le, Real.sqrt_mul hpi2.le]
    have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi2).ne'
    have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    field_simp
    exact Real.sq_sqrt hpi2.le
  rw [← mul_assoc, hfac]

private noncomputable def mollExp (c M δ x : ℝ) : ℝ :=
  ∫ y in Set.Icc (-M) M, Real.exp (c * y) * gaussPDF (δ ^ 2) x y

private noncomputable def hatTrunc (c M u : ℝ) : ℂ :=
  ∫ y in Set.Icc (-M) M, (Real.exp (c * y) : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))

private lemma integrable_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hf_j : Integrable (f j) μ := hf j (Finset.mem_insert_self j t)
    have hf_t : Integrable (fun a => ∑ i ∈ t, f i a) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun a => ∑ i ∈ insert j t, f i a) = f j + fun a => ∑ i ∈ t, f i a := by
      funext a; exact Finset.sum_insert hj
    rw [hfun]
    exact hf_j.add hf_t

private lemma integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a : α, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a : α, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hf_j : Integrable (f j) μ := hf j (Finset.mem_insert_self j s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun a => ∑ i ∈ s, f i a) μ :=
      integrable_finset_sum_complex s f hf_s
    simp_rw [Finset.sum_insert hj]
    rw [integral_add hf_j hsum_int, ih hf_s]

private lemma hatTrunc_norm_le (c : ℝ) {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    ‖hatTrunc c M u‖ ≤ (2 * M) * Real.exp (|c| * M) := by
  unfold hatTrunc
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmeas : MeasurableSet (Set.Icc (-M) M) := measurableSet_Icc
  have hle : ∀ y ∈ Set.Icc (-M) M,
      ‖(Real.exp (c * y) : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))‖ ≤ Real.exp (|c| * M) := by
    intro y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hneg : -(((u * y : ℝ) : ℂ) * Complex.I) = (((-(u * y) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hneg, Complex.norm_exp_ofReal_mul_I, mul_one]
    apply Real.exp_le_exp.mpr
    have habs : |y| ≤ M := abs_le.mpr ⟨hy.1, hy.2⟩
    calc c * y ≤ |c * y| := le_abs_self _
      _ = |c| * |y| := abs_mul c y
      _ ≤ |c| * M := mul_le_mul_of_nonneg_left habs (abs_nonneg c)
  have hfi : IntegrableOn (fun y : ℝ => ‖(Real.exp (c * y) : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))‖)
      (Set.Icc (-M) M) volume := by
    have hcont : Continuous (fun y : ℝ => ‖(Real.exp (c * y) : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))‖) :=
      Continuous.norm ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).neg)))
    exact hcont.continuousOn.integrableOn_Icc
  have hci : IntegrableOn (fun _ : ℝ => Real.exp (|c| * M)) (Set.Icc (-M) M) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint := setIntegral_mono_on hfi hci hmeas hle
  refine hint.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma fourier_mollExp_conv (c : ℝ) {M v : ℝ} (_hM : 0 ≤ M) (hv : 0 < v) (m : ℝ) :
    ∫ y in Set.Icc (-M) M, Real.exp (c * y) * gaussPDF v m y =
      (1 / (2 * Real.pi)) *
        (∫ u : ℝ, hatTrunc c M u *
          Complex.exp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (((m * u : ℝ) : ℂ) * Complex.I)).re := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-M) M)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by simp [μ, Real.volume_Icc]⟩
  let g : ℝ → ℝ → ℂ := fun y u =>
    (Real.exp (c * y) : ℂ) *
      (Complex.exp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (((u * (m - y) : ℝ) : ℂ) * Complex.I))
  have hg_cont : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    have h1 : Continuous (fun p : ℝ × ℝ => (Real.exp (c * p.1) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ => Complex.exp (-((v * p.2 ^ 2 / 2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        (((continuous_const.mul (continuous_snd.pow 2)).div_const 2)).neg)
    have h3 : Continuous (fun p : ℝ × ℝ => Complex.exp (((p.2 * (m - p.1) : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_snd.mul (continuous_const.sub continuous_fst))).mul continuous_const)
    exact h1.mul (h2.mul h3)
  have hdom_int : Integrable (fun p : ℝ × ℝ => Real.exp (|c| * M) * Real.exp (-(v / 2) * p.2 ^ 2)) (μ.prod volume) := by
    have h1 : Integrable (fun _ : ℝ => Real.exp (|c| * M)) μ := integrable_const _
    have h2 : Integrable (fun u : ℝ => Real.exp (-(v / 2) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    exact h1.mul_prod h2
  have hg_int : Integrable (Function.uncurry g) (μ.prod volume) := by
    refine hdom_int.mono hg_cont.aestronglyMeasurable ?_
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod volume), p.1 ∈ Set.Icc (-M) M := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬ p.1 ∈ Set.Icc (-M) M} = (Set.Icc (-M) M)ᶜ ×ˢ Set.univ := by
        ext p; simp
      rw [hset, Measure.prod_prod]
      have hμc : μ (Set.Icc (-M) M)ᶜ = 0 := by
        simp [μ, Measure.restrict_apply measurableSet_Icc.compl]
      rw [hμc, zero_mul]
    filter_upwards [hae_prod] with p hp
    dsimp only [Function.uncurry, g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have harg : -(v * p.2 ^ 2 / 2) = -(v / 2) * p.2 ^ 2 := by ring
    rw [harg]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    have habs : |p.1| ≤ M := abs_le.mpr ⟨hp.1, hp.2⟩
    calc c * p.1 ≤ |c * p.1| := le_abs_self _
      _ = |c| * |p.1| := abs_mul c p.1
      _ ≤ |c| * M := mul_le_mul_of_nonneg_left habs (abs_nonneg c)
  have hinner_eq : ∀ y : ℝ, Real.exp (c * y) * gaussPDF v m y =
      (1 / (2 * Real.pi)) * (∫ u : ℝ, g y u).re := by
    intro y
    rw [gaussPDF_symm v m y, gaussPDF_eq_fourier hv y m]
    dsimp only [g]
    rw [integral_const_mul, Complex.re_ofReal_mul]
    ring
  have houter_int : Integrable (fun y : ℝ => ∫ u : ℝ, g y u) μ := hg_int.integral_prod_left
  have hLHS : ∫ y in Set.Icc (-M) M, Real.exp (c * y) * gaussPDF v m y =
      (1 / (2 * Real.pi)) * (∫ y : ℝ, (∫ u : ℝ, g y u) ∂μ).re := by
    change ∫ y : ℝ, Real.exp (c * y) * gaussPDF v m y ∂μ = _
    simp_rw [hinner_eq]
    rw [integral_const_mul]
    congr 1
    exact (Complex.reCLM.integral_comp_comm houter_int)
  rw [hLHS, integral_integral_swap hg_int]
  congr 2
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  have hsplit : ∀ y : ℝ, g y u =
      ((Real.exp (c * y) : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))) *
        (Complex.exp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (((m * u : ℝ) : ℂ) * Complex.I)) := by
    intro y
    dsimp only [g]
    have hexp : Complex.exp (((u * (m - y) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I)) * Complex.exp (((m * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hsplit]
  rw [integral_mul_const]
  change hatTrunc c M u * _ = _
  ring

private lemma mollExp_eq_fourier (c : ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (x : ℝ) :
    mollExp c M δ x =
      (1 / (2 * Real.pi)) *
        (∫ u : ℝ, hatTrunc c M u *
          Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)).re := by
  have h := fourier_mollExp_conv c hM (sq_pos_of_pos hδ) x
  unfold mollExp
  rw [h]
  apply congrArg ((1 / (2 * Real.pi)) * ·)
  apply congrArg Complex.re
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [mul_comm x u]

private lemma hatTrunc_aestronglyMeasurable (c : ℝ) {M : ℝ} (_hM : 0 ≤ M) :
    AEStronglyMeasurable (hatTrunc c M) volume := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-M) M)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by simp [μ, Real.volume_Icc]⟩
  have hcont : Continuous (hatTrunc c M) := by
    apply continuous_of_dominated (bound := fun _ : ℝ => Real.exp (|c| * M))
    · intro u
      have hc : Continuous (fun y : ℝ => (Real.exp (c * y) : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))) := by
        fun_prop
      exact hc.aestronglyMeasurable
    · intro u
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hneg : -(((u * y : ℝ) : ℂ) * Complex.I) = (((-(u * y) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hneg, Complex.norm_exp_ofReal_mul_I, mul_one]
      apply Real.exp_le_exp.mpr
      have habs : |y| ≤ M := abs_le.mpr ⟨hy.1, hy.2⟩
      calc c * y ≤ |c * y| := le_abs_self _
        _ = |c| * |y| := abs_mul c y
        _ ≤ |c| * M := mul_le_mul_of_nonneg_left habs (abs_nonneg c)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun y =>
        (by fun_prop : Continuous fun u : ℝ =>
          (Real.exp (c * y) : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I)))
  exact hcont.aestronglyMeasurable

private lemma tendsto_avg_mollExp (c : ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (m : ℝ)
    (w : ∀ l : ℕ, Equiv.Perm (Torus l) → ℝ)
    (hw_nn : ∀ l σ, 0 ≤ w l σ) (hw_sum : ∀ l, ∑ σ : Equiv.Perm (Torus l), w l σ = 1)
    (hchar : ∀ u : ℝ, Filter.Tendsto
      (fun l : ℕ => ∑ σ : Equiv.Perm (Torus l), (w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds (Complex.exp ((((m * u : ℝ) : ℂ) * Complex.I) - ((3 * u ^ 2 : ℝ) : ℂ))))) :
    Filter.Tendsto
      (fun l : ℕ => ∑ σ : Equiv.Perm (Torus l), w l σ * mollExp c M δ (F_modes l σ))
      Filter.atTop (nhds (∫ y in Set.Icc (-M) M, Real.exp (c * y) * gaussPDF (6 + δ ^ 2) m y)) := by
  have hhat_meas := hatTrunc_aestronglyMeasurable c hM
  let bound : ℝ → ℝ := fun u => (2 * M * Real.exp (|c| * M)) * Real.exp (-(δ ^ 2 / 2) * u ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul _
  let F_seq : ℕ → ℝ → ℂ := fun l u =>
    hatTrunc c M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
      ∑ σ : Equiv.Perm (Torus l), (w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)
  let F_lim : ℝ → ℂ := fun u =>
    hatTrunc c M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
      Complex.exp ((((m * u : ℝ) : ℂ) * Complex.I) - ((3 * u ^ 2 : ℝ) : ℂ))
  have hF_meas : ∀ l : ℕ, AEStronglyMeasurable (F_seq l) volume := fun l => by
    have h2 : Continuous (fun u : ℝ => Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        (((continuous_const.mul (continuous_pow 2)).div_const 2)).neg)
    have h3 : Continuous (fun u : ℝ =>
        ∑ σ : Equiv.Perm (Torus l), (w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact (hhat_meas.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  have hF_bd : ∀ l : ℕ, ∀ᵐ u : ℝ ∂volume, ‖F_seq l u‖ ≤ bound u := fun l =>
    Filter.Eventually.of_forall fun u => by
      dsimp only [F_seq, bound]
      rw [norm_mul, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hchar_bd : ‖∑ σ : Equiv.Perm (Torus l), (w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∑ σ : Equiv.Perm (Torus l), ‖(w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)‖ =
            ∑ σ : Equiv.Perm (Torus l), w l σ := by
          apply Finset.sum_congr rfl; intro σ _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn l σ),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [h1, hw_sum l]
      have harg : -(δ ^ 2 * u ^ 2 / 2) = -(δ ^ 2 / 2) * u ^ 2 := by ring
      rw [harg]
      have h1 := mul_le_mul_of_nonneg_right (hatTrunc_norm_le c hM u) (Real.exp_pos (-(δ ^ 2 / 2) * u ^ 2)).le
      have h2 := mul_le_mul h1 hchar_bd (norm_nonneg _) (by positivity)
      exact h2.trans (le_of_eq (by ring))
  have hF_pt : ∀ᵐ u : ℝ ∂volume, Filter.Tendsto (fun l => F_seq l u) Filter.atTop (nhds (F_lim u)) :=
    Filter.Eventually.of_forall fun u => (hchar u).const_mul _
  have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd hF_pt
  have hre_lim := (Complex.continuous_re.continuousAt.tendsto.comp hdct).const_mul (1 / (2 * Real.pi))
  have htarget : (1 / (2 * Real.pi)) * (∫ u : ℝ, F_lim u).re =
      ∫ y in Set.Icc (-M) M, Real.exp (c * y) * gaussPDF (6 + δ ^ 2) m y := by
    have hv : 0 < 6 + δ ^ 2 := by positivity
    rw [fourier_mollExp_conv c hM hv m]
    apply congrArg ((1 / (2 * Real.pi)) * ·)
    apply congrArg Complex.re
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp only [F_lim]
    rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [htarget] at hre_lim
  refine hre_lim.congr fun l => ?_
  dsimp only [Function.comp_apply]
  have hterm_int : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Torus l))),
      Integrable (fun u : ℝ =>
        hatTrunc c M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
          ((w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I))) volume := by
    intro σ _
    have h2 : Continuous (fun u : ℝ => Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        (((continuous_const.mul (continuous_pow 2)).div_const 2)).neg)
    have h3 : Continuous (fun u : ℝ => (w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))
    refine (hbound_int.const_mul (w l σ)).mono ((hhat_meas.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (hw_nn l σ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : -(δ ^ 2 * u ^ 2 / 2) = -(δ ^ 2 / 2) * u ^ 2 := by ring
    rw [harg]
    have h1 := mul_le_mul_of_nonneg_right (hatTrunc_norm_le c hM u) (Real.exp_pos (-(δ ^ 2 / 2) * u ^ 2)).le
    have h2' := mul_le_mul_of_nonneg_right h1 (hw_nn l σ)
    dsimp only [bound]
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hw_nn l σ; positivity)]
    linarith
  have hF_split : (fun u : ℝ => F_seq l u) =
      fun u : ℝ => ∑ σ : Equiv.Perm (Torus l),
        hatTrunc c M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
          ((w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) := by
    funext u; dsimp only [F_seq]; rw [Finset.mul_sum]
  rw [hF_split, integral_finset_sum_complex _ _ hterm_int, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _
  rw [mollExp_eq_fourier c hM hδ (F_modes l σ)]
  have hpull : (fun u : ℝ => hatTrunc c M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
        ((w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I))) =
      fun u : ℝ => (w l σ : ℂ) * (hatTrunc c M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) := by
    funext u; ring
  rw [hpull, integral_const_mul, Complex.re_ofReal_mul]; ring

end GaussianMollifier

section MomentBounds

private lemma mollExp_le_exp (c : ℝ) {M δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    mollExp c M δ x ≤ Real.exp (c * x + c ^ 2 * δ ^ 2 / 2) := by
  unfold mollExp
  have hint := gaussPDF_exp_integrable (sq_pos_of_pos hδ) c x
  have hnn : 0 ≤ᵐ[volume] fun y : ℝ => Real.exp (c * y) * gaussPDF (δ ^ 2) x y :=
    Filter.Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (gaussPDF_nonneg x y)
  exact (setIntegral_le_integral hint hnn).trans (le_of_eq (gaussPDF_exp_integral (sq_pos_of_pos hδ) c x))

private lemma pi_exp_F_modes_lower (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let z : ℝ := Real.exp (-a)
    ∀ᶠ l : ℕ in Filter.atTop,
      let N : ℕ := (l + 3) ^ 3
      let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
      let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
      Real.exp (6 * z ^ 2) - ε ≤
        ∑ σ : Equiv.Perm (Torus l),
          (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
            Real.exp (z * F_modes l σ - 3 * z ^ 2) := by
  intro z
  have h7 : (0 : ℝ) < 7 := by norm_num
  have hmono : Monotone (fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hunion : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hlim_M : Filter.Tendsto
      (fun n : ℕ => Real.exp (-3 * z ^ 2 - z ^ 2 / 2) *
        ∫ y in Set.Icc (-(n : ℝ)) (n : ℝ), Real.exp (z * y) * gaussPDF 7 (6 * z) y)
      Filter.atTop (nhds (Real.exp (6 * z ^ 2))) := by
    have h1 := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hmono
      (by rw [hunion]; exact (gaussPDF_exp_integrable h7 z (6 * z)).integrableOn)
    rw [hunion, setIntegral_univ, gaussPDF_exp_integral h7 z (6 * z)] at h1
    have h2 := h1.const_mul (Real.exp (-3 * z ^ 2 - z ^ 2 / 2))
    have heq : Real.exp (-3 * z ^ 2 - z ^ 2 / 2) * Real.exp (z * (6 * z) + z ^ 2 * 7 / 2) =
        Real.exp (6 * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rwa [heq] at h2
  obtain ⟨M_nat, hM_gt⟩ := (hlim_M.eventually (lt_mem_nhds (by linarith : Real.exp (6 * z ^ 2) - ε / 2 < Real.exp (6 * z ^ 2)))).exists
  let M : ℝ := (M_nat : ℝ)
  have hM_nn : 0 ≤ M := Nat.cast_nonneg M_nat
  have hlog_lim : Filter.Tendsto (fun l : ℕ => Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have hN : Filter.Tendsto (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun l => by
        have : l ≤ (l + 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 3))
        exact_mod_cast this) tendsto_natCast_atTop_atTop
    exact Real.tendsto_log_atTop.comp hN
  let w : ∀ l : ℕ, Equiv.Perm (Torus l) → ℝ := fun l σ =>
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
    if 0 ≤ t then (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ
    else (deltaVec (1 : Equiv.Perm (Torus l))).ofLp σ
  have hw_nn : ∀ l σ, 0 ≤ w l σ := fun l σ => by
    dsimp only [w]
    split_ifs with ht
    · exact pi_nonneg l ht σ
    · simp only [deltaVec_apply]; split_ifs <;> norm_num
  have hw_sum : ∀ l, ∑ σ : Equiv.Perm (Torus l), w l σ = 1 := fun l => by
    dsimp only [w]
    split_ifs with ht
    · exact pi_sum_one l _
    · rw [Finset.sum_eq_single (1 : Equiv.Perm (Torus l))]
      · simp [deltaVec_apply]
      · intro σ _ hne; simp [deltaVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have ht_pos : ∀ᶠ l : ℕ in Filter.atTop,
      0 ≤ (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))) := by
    filter_upwards [hlog_lim.eventually (Filter.eventually_ge_atTop (2 * |a|))] with l hl
    have hgap_pos : 0 < 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) :=
      lt_of_lt_of_le (by positivity) (gap_ge_eight_div_Rsq l)
    exact div_nonneg (by linarith [neg_abs_le a]) (by positivity)
  have hchar : ∀ u : ℝ, Filter.Tendsto
      (fun l : ℕ => ∑ σ : Equiv.Perm (Torus l), (w l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds (Complex.exp ((((6 * z * u : ℝ) : ℂ) * Complex.I) - ((3 * u ^ 2 : ℝ) : ℂ)))) := by
    intro u
    refine (tendsto_charfun_pi a u).congr' ?_
    filter_upwards [ht_pos] with l ht
    apply Finset.sum_congr rfl; intro σ _
    dsimp only [w]
    simp only [ht, ↓reduceIte]
  have hmoll_lim := (tendsto_avg_mollExp z hM_nn (by norm_num : (0 : ℝ) < 1) (6 * z) w hw_nn hw_sum hchar).const_mul
    (Real.exp (-3 * z ^ 2 - z ^ 2 / 2))
  have h61 : (6 : ℝ) + (1 : ℝ) ^ 2 = 7 := by norm_num
  rw [h61] at hmoll_lim
  have hM_gt' : Real.exp (6 * z ^ 2) - ε <
      Real.exp (-3 * z ^ 2 - z ^ 2 / 2) * ∫ y in Set.Icc (-M) M, Real.exp (z * y) * gaussPDF 7 (6 * z) y := by
    dsimp only [M]; linarith
  filter_upwards [ht_pos, hmoll_lim.eventually (lt_mem_nhds hM_gt')] with l ht hl
  have hpt : ∀ σ : Equiv.Perm (Torus l),
      Real.exp (-3 * z ^ 2 - z ^ 2 / 2) * mollExp z M 1 (F_modes l σ) ≤
        Real.exp (z * F_modes l σ - 3 * z ^ 2) := fun σ => by
    have h1 := mollExp_le_exp z (M := M) (by norm_num : (0 : ℝ) < 1) (F_modes l σ)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-3 * z ^ 2 - z ^ 2 / 2)).le
    refine h2.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  have hsum_le : Real.exp (-3 * z ^ 2 - z ^ 2 / 2) * ∑ σ : Equiv.Perm (Torus l), w l σ * mollExp z M 1 (F_modes l σ) ≤
      ∑ σ : Equiv.Perm (Torus l), w l σ * Real.exp (z * F_modes l σ - 3 * z ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    calc Real.exp (-3 * z ^ 2 - z ^ 2 / 2) * (w l σ * mollExp z M 1 (F_modes l σ))
        = w l σ * (Real.exp (-3 * z ^ 2 - z ^ 2 / 2) * mollExp z M 1 (F_modes l σ)) := by ring
      _ ≤ w l σ * Real.exp (z * F_modes l σ - 3 * z ^ 2) :=
          mul_le_mul_of_nonneg_left (hpt σ) (hw_nn l σ)
  have heq_w : ∑ σ : Equiv.Perm (Torus l), w l σ * Real.exp (z * F_modes l σ - 3 * z ^ 2) =
      ∑ σ : Equiv.Perm (Torus l),
        (heatOp l (permAct l) ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) /
          (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
          Real.exp (z * F_modes l σ - 3 * z ^ 2) := by
    apply Finset.sum_congr rfl; intro σ _; dsimp only [w]; simp only [ht, ↓reduceIte]
  dsimp only
  rw [← heq_w]
  exact hl.le.trans hsum_le

private lemma exp_le_mollExp_add_tail (c : ℝ) {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (x : ℝ) :
    Real.exp (c * x) ≤
      mollExp c M δ x +
      Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + c ^ 2 * δ ^ 2) * Real.exp (c * x) +
      Real.exp (-M / 2) * (Real.exp ((c + 1) * x) + Real.exp ((c - 1) * x)) := by
  by_cases hx : |x| ≤ M / 2
  · have hfull : Real.exp (c * x) ≤ ∫ y : ℝ, Real.exp (c * y) * gaussPDF (δ ^ 2) x y := by
      rw [gaussPDF_exp_integral (sq_pos_of_pos hδ) c x]
      exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ c ^ 2 * δ ^ 2 / 2 by positivity])
    have hsplit : ∫ y : ℝ, Real.exp (c * y) * gaussPDF (δ ^ 2) x y =
        mollExp c M δ x + ∫ y in (Set.Icc (-M) M)ᶜ, Real.exp (c * y) * gaussPDF (δ ^ 2) x y := by
      unfold mollExp
      exact (integral_add_compl measurableSet_Icc (gaussPDF_exp_integrable (sq_pos_of_pos hδ) c x)).symm
    have hcompl_bd : ∫ y in (Set.Icc (-M) M)ᶜ, Real.exp (c * y) * gaussPDF (δ ^ 2) x y ≤
        Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + c ^ 2 * δ ^ 2) * Real.exp (c * x) := by
      have hdom : Integrable (fun y : ℝ =>
          Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) * (Real.exp (c * y) * gaussPDF (2 * δ ^ 2) x y)) volume :=
        (gaussPDF_exp_integrable (by positivity : 0 < 2 * δ ^ 2) c x).const_mul _
      have hpt : ∀ y ∈ (Set.Icc (-M) M)ᶜ,
          Real.exp (c * y) * gaussPDF (δ ^ 2) x y ≤
            Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) * (Real.exp (c * y) * gaussPDF (2 * δ ^ 2) x y) := by
        intro y hy
        have hy_abs : M < |y| := by
          simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
          rcases hy with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hdiff_ge : M / 2 ≤ |y - x| := by
          have := abs_sub_abs_le_abs_sub y x
          linarith
        have hsq_ge : M ^ 2 / 4 ≤ (y - x) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ M / 2) hdiff_ge 2
          rw [sq_abs] at h1
          linarith [show (M / 2) ^ 2 = M ^ 2 / 4 by ring]
        have hexp_le : Real.exp (-(y - x) ^ 2 / (2 * δ ^ 2)) ≤
            Real.exp (-M ^ 2 / (16 * δ ^ 2)) * Real.exp (-(y - x) ^ 2 / (2 * (2 * δ ^ 2))) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
          have hrew1 : -(y - x) ^ 2 / (2 * δ ^ 2) = -(y - x) ^ 2 / (4 * δ ^ 2) + -(y - x) ^ 2 / (2 * (2 * δ ^ 2)) := by
            field_simp; ring
          rw [hrew1]
          have hdiv : M ^ 2 / (16 * δ ^ 2) ≤ (y - x) ^ 2 / (4 * δ ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          rw [neg_div, neg_div, neg_div]
          linarith
        have hsqrt_eq : 1 / Real.sqrt (2 * Real.pi * δ ^ 2) =
            Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi * (2 * δ ^ 2))) := by
          have h1 : 2 * Real.pi * (2 * δ ^ 2) = 2 * (2 * Real.pi * δ ^ 2) := by ring
          rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hsp : Real.sqrt (2 * Real.pi * δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp
        unfold gaussPDF
        rw [hsqrt_eq]
        have hmul := mul_le_mul_of_nonneg_left hexp_le
          (by positivity : 0 ≤ Real.exp (c * y) * (Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi * (2 * δ ^ 2)))))
        calc Real.exp (c * y) * (Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi * (2 * δ ^ 2))) * Real.exp (-(y - x) ^ 2 / (2 * δ ^ 2)))
            = (Real.exp (c * y) * (Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi * (2 * δ ^ 2))))) * Real.exp (-(y - x) ^ 2 / (2 * δ ^ 2)) := by ring
          _ ≤ (Real.exp (c * y) * (Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi * (2 * δ ^ 2))))) *
                (Real.exp (-M ^ 2 / (16 * δ ^ 2)) * Real.exp (-(y - x) ^ 2 / (2 * (2 * δ ^ 2)))) := hmul
          _ = Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) *
                (Real.exp (c * y) * ((1 / Real.sqrt (2 * Real.pi * (2 * δ ^ 2))) * Real.exp (-(y - x) ^ 2 / (2 * (2 * δ ^ 2))))) := by ring
      have h1 := setIntegral_mono_on (gaussPDF_exp_integrable (sq_pos_of_pos hδ) c x).integrableOn
        hdom.integrableOn measurableSet_Icc.compl hpt
      have h2 := setIntegral_le_integral (s := (Set.Icc (-M) M)ᶜ) hdom (Filter.Eventually.of_forall fun y =>
        mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (gaussPDF_nonneg x y)))
      refine (h1.trans h2).trans (le_of_eq ?_)
      rw [integral_const_mul, gaussPDF_exp_integral (by positivity : 0 < 2 * δ ^ 2) c x]
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hnn3 : 0 ≤ Real.exp (-M / 2) * (Real.exp ((c + 1) * x) + Real.exp ((c - 1) * x)) := by positivity
    linarith [hfull, hsplit, hcompl_bd, hnn3]
  · push Not at hx
    have h1 : 1 ≤ Real.exp (|x| - M / 2) := Real.one_le_exp (by linarith)
    have h2 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_nonpos h]; linarith [Real.exp_pos x]
    have h3 : Real.exp (c * x) ≤ Real.exp (-M / 2) * (Real.exp ((c + 1) * x) + Real.exp ((c - 1) * x)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (c * x)).le
      rw [mul_one, show |x| - M / 2 = -M / 2 + |x| by ring, Real.exp_add] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-M / 2)).le)
        (Real.exp_pos (c * x)).le
      refine (hmul.trans hmul2).trans (le_of_eq ?_)
      have ha : Real.exp (c * x) * Real.exp x = Real.exp ((c + 1) * x) := by rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (c * x) * Real.exp (-x) = Real.exp ((c - 1) * x) := by rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (c * x) * (Real.exp (-M / 2) * (Real.exp x + Real.exp (-x)))
          = Real.exp (-M / 2) * (Real.exp (c * x) * Real.exp x + Real.exp (c * x) * Real.exp (-x)) := by ring
        _ = Real.exp (-M / 2) * (Real.exp ((c + 1) * x) + Real.exp ((c - 1) * x)) := by rw [ha, hb]
    have hnn1 : 0 ≤ mollExp c M δ x :=
      setIntegral_nonneg measurableSet_Icc fun y _ => mul_nonneg (Real.exp_pos _).le (gaussPDF_nonneg x y)
    have hnn2 : 0 ≤ Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + c ^ 2 * δ ^ 2) * Real.exp (c * x) := by positivity
    linarith

private lemma U_exp_2zF_upper (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let z : ℝ := Real.exp (-a)
    ∀ᶠ l : ℕ in Filter.atTop,
      let N : ℕ := (l + 3) ^ 3
      (∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ - 6 * z ^ 2)) / (N.factorial : ℝ) ≤
        Real.exp (6 * z ^ 2) + ε := by
  intro z
  have hδ_lim : Filter.Tendsto (fun δ : ℝ => Real.exp (6 * z ^ 2 + 2 * z ^ 2 * δ ^ 2))
      (nhds 0) (nhds (Real.exp (6 * z ^ 2))) := by
    have hcont : Continuous (fun δ : ℝ => Real.exp (6 * z ^ 2 + 2 * z ^ 2 * δ ^ 2)) := by
      fun_prop
    have h := hcont.continuousAt (x := (0 : ℝ)).tendsto
    rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h
    exact h
  have hδ_ev := hδ_lim.eventually (gt_mem_nhds (by linarith : Real.exp (6 * z ^ 2) < Real.exp (6 * z ^ 2) + ε / 3))
  rw [Metric.eventually_nhds_iff] at hδ_ev
  obtain ⟨r, hr_pos, hr_prop⟩ := hδ_ev
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_bd : Real.exp (6 * z ^ 2 + 2 * z ^ 2 * δ ^ 2) < Real.exp (6 * z ^ 2) + ε / 3 := by
    apply hr_prop
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp only [δ]; linarith
  let C1 : ℝ := Real.exp (-6 * z ^ 2) * Real.sqrt 2 * Real.exp (4 * z ^ 2 * δ ^ 2 + 288 * (2 * z) ^ 2)
  let C2 : ℝ := Real.exp (-6 * z ^ 2) * (Real.exp (288 * (2 * z + 1) ^ 2) + Real.exp (288 * (2 * z - 1) ^ 2))
  have hM1_lim : Filter.Tendsto (fun M : ℝ => C1 * Real.exp (-M ^ 2 / (16 * δ ^ 2))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun M : ℝ => -M ^ 2 / (16 * δ ^ 2)) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun M : ℝ => M ^ 2 / (16 * δ ^ 2)) Filter.atTop Filter.atTop :=
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity : 0 < 16 * δ ^ 2))
      have hneg := Filter.tendsto_neg_atTop_atBot.comp hsq
      exact hneg.congr fun M => by simp only [Function.comp_apply, neg_div]
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C1
  have hM2_lim : Filter.Tendsto (fun M : ℝ => C2 * Real.exp (-M / 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun M : ℝ => -M / 2) Filter.atTop Filter.atBot := by
      have hhalf : Filter.Tendsto (fun M : ℝ => M / 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      have hneg := Filter.tendsto_neg_atTop_atBot.comp hhalf
      exact hneg.congr fun M => by simp only [Function.comp_apply, neg_div]
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C2
  obtain ⟨M, hM_pos, hM1, hM2⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
    ((hM1_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).and
     (hM2_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))))).exists
  let wU : ∀ l : ℕ, Equiv.Perm (Torus l) → ℝ := fun l _ => 1 / ((((l + 3) ^ 3).factorial : ℕ) : ℝ)
  have hwU_nn : ∀ l σ, 0 ≤ wU l σ := fun l _ => by dsimp [wU]; positivity
  have hwU_sum : ∀ l, ∑ σ : Equiv.Perm (Torus l), wU l σ = 1 := fun l => by
    dsimp only [wU]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_torus_eq_fact l]
    have hne : ((((l + 3) ^ 3).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  have hcharU : ∀ u : ℝ, Filter.Tendsto
      (fun l : ℕ => ∑ σ : Equiv.Perm (Torus l), (wU l σ : ℂ) * Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds (Complex.exp ((((0 * u : ℝ) : ℂ) * Complex.I) - ((3 * u ^ 2 : ℝ) : ℂ)))) := by
    intro u
    have h0 := tendsto_charfun_U u
    have htarget : Complex.exp (-((3 * u ^ 2 : ℝ) : ℂ)) =
        Complex.exp ((((0 * u : ℝ) : ℂ) * Complex.I) - ((3 * u ^ 2 : ℝ) : ℂ)) := by
      congr 1; simp
    rw [htarget] at h0
    refine h0.congr fun l => ?_
    dsimp only [wU]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  have hmoll_lim := (tendsto_avg_mollExp (2 * z) hM_pos.le hδ_pos 0 wU hwU_nn hwU_sum hcharU).const_mul
    (Real.exp (-6 * z ^ 2))
  have hlim_le : Real.exp (-6 * z ^ 2) *
        (∫ y in Set.Icc (-M) M, Real.exp (2 * z * y) * gaussPDF (6 + δ ^ 2) 0 y) ≤
      Real.exp (6 * z ^ 2 + 2 * z ^ 2 * δ ^ 2) := by
    have h1 := setIntegral_le_integral (s := Set.Icc (-M) M)
      (gaussPDF_exp_integrable (by positivity : 0 < 6 + δ ^ 2) (2 * z) 0)
      (Filter.Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (gaussPDF_nonneg 0 y))
    rw [gaussPDF_exp_integral (by positivity : 0 < 6 + δ ^ 2) (2 * z) 0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-6 * z ^ 2)).le
    refine h2.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  have hlim_lt : Real.exp (-6 * z ^ 2) *
      (∫ y in Set.Icc (-M) M, Real.exp (2 * z * y) * gaussPDF (6 + δ ^ 2) 0 y) <
      Real.exp (6 * z ^ 2) + 2 * ε / 3 := by linarith
  filter_upwards [hmoll_lim.eventually (gt_mem_nhds hlim_lt)] with l hl
  intro N
  have hNf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hrew : (∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ - 6 * z ^ 2)) / (N.factorial : ℝ) =
      Real.exp (-6 * z ^ 2) * ((∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ)) / (N.factorial : ℝ)) := by
    have hterm : ∀ σ : Equiv.Perm (Torus l),
        Real.exp (2 * z * F_modes l σ - 6 * z ^ 2) = Real.exp (-6 * z ^ 2) * Real.exp (2 * z * F_modes l σ) := fun σ => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]
  rw [hrew]
  have hsum_pt : (∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ)) / (N.factorial : ℝ) ≤
      (∑ σ : Equiv.Perm (Torus l), wU l σ * mollExp (2 * z) M δ (F_modes l σ)) +
      Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + (2 * z) ^ 2 * δ ^ 2) *
        ((∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ)) / (N.factorial : ℝ)) +
      Real.exp (-M / 2) *
        (((∑ σ : Equiv.Perm (Torus l), Real.exp ((2 * z + 1) * F_modes l σ)) / (N.factorial : ℝ)) +
         ((∑ σ : Equiv.Perm (Torus l), Real.exp ((2 * z - 1) * F_modes l σ)) / (N.factorial : ℝ))) := by
    have hs := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
      exp_le_mollExp_add_tail (2 * z) hM_pos hδ_pos (F_modes l σ)
    have hdiv := div_le_div_of_nonneg_right hs hNf_pos.le
    refine hdiv.trans (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc, Finset.sum_add_distrib, add_div]
    have hm1 : (∑ σ : Equiv.Perm (Torus l), mollExp (2 * z) M δ (F_modes l σ)) / (N.factorial : ℝ) =
        ∑ σ : Equiv.Perm (Torus l), wU l σ * mollExp (2 * z) M δ (F_modes l σ) := by
      dsimp only [wU, N]; rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    rw [hm1]
  have hmgf0 := U_exp_F_modes_le l (2 * z)
  have hmgfp := U_exp_F_modes_le l (2 * z + 1)
  have hmgfm := U_exp_F_modes_le l (2 * z - 1)
  have hstep1 : Real.exp (-6 * z ^ 2) *
        (Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + (2 * z) ^ 2 * δ ^ 2) *
          ((∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ)) / (N.factorial : ℝ))) ≤
      C1 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hmgf0 (by positivity :
      0 ≤ Real.exp (-6 * z ^ 2) * (Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + (2 * z) ^ 2 * δ ^ 2)))
    refine (by linarith [h1] : Real.exp (-6 * z ^ 2) * (Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + (2 * z) ^ 2 * δ ^ 2) *
        ((∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ)) / (N.factorial : ℝ))) ≤
        Real.exp (-6 * z ^ 2) * (Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + (2 * z) ^ 2 * δ ^ 2)) *
        Real.exp (288 * (2 * z) ^ 2)).trans (le_of_eq ?_)
    dsimp only [C1]
    have hexp : Real.exp (-M ^ 2 / (16 * δ ^ 2) + (2 * z) ^ 2 * δ ^ 2) * Real.exp (288 * (2 * z) ^ 2) =
        Real.exp (4 * z ^ 2 * δ ^ 2 + 288 * (2 * z) ^ 2) * Real.exp (-M ^ 2 / (16 * δ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-6 * z ^ 2) * (Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2) + (2 * z) ^ 2 * δ ^ 2)) *
            Real.exp (288 * (2 * z) ^ 2)
        = Real.exp (-6 * z ^ 2) * Real.sqrt 2 *
            (Real.exp (-M ^ 2 / (16 * δ ^ 2) + (2 * z) ^ 2 * δ ^ 2) * Real.exp (288 * (2 * z) ^ 2)) := by ring
      _ = Real.exp (-6 * z ^ 2) * Real.sqrt 2 *
            (Real.exp (4 * z ^ 2 * δ ^ 2 + 288 * (2 * z) ^ 2) * Real.exp (-M ^ 2 / (16 * δ ^ 2))) := by rw [hexp]
      _ = _ := by ring
  have hstep2 : Real.exp (-6 * z ^ 2) *
        (Real.exp (-M / 2) *
          (((∑ σ : Equiv.Perm (Torus l), Real.exp ((2 * z + 1) * F_modes l σ)) / (N.factorial : ℝ)) +
           ((∑ σ : Equiv.Perm (Torus l), Real.exp ((2 * z - 1) * F_modes l σ)) / (N.factorial : ℝ)))) ≤
      C2 * Real.exp (-M / 2) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hmgfp hmgfm)
      (by positivity : 0 ≤ Real.exp (-6 * z ^ 2) * Real.exp (-M / 2))
    refine (by linarith [h1] : _ ≤ Real.exp (-6 * z ^ 2) * Real.exp (-M / 2) *
      (Real.exp (288 * (2 * z + 1) ^ 2) + Real.exp (288 * (2 * z - 1) ^ 2))).trans (le_of_eq ?_)
    dsimp only [C2]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_pt (Real.exp_pos (-6 * z ^ 2)).le
  linarith [hmul, hstep1, hstep2, hl, hM1, hM2]

end MomentBounds

section MainBridge

private lemma ferro_likelihood_six_modes_core (a : ℝ) :
    let z : ℝ := Real.exp (-a)
    Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        (∑ σ : Equiv.Perm (Torus l),
          ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
            Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2) / (N.factorial : ℝ))
      Filter.atTop (nhds 0) := by
  intro z
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hD2 := perm_D_sq_avg_limsup_le a (show 0 < ε / 4 by positivity)
  have hcross := pi_exp_F_modes_lower a (show 0 < ε / 8 by positivity)
  have hG2 := U_exp_2zF_upper a (show 0 < ε / 4 by positivity)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hD2.and (hcross.and hG2))
  refine ⟨L, fun l hl => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hL l hl
  let N : ℕ := (l + 3) ^ 3
  let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
  let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
  have hNf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hNf_ne : (N.factorial : ℝ) ≠ 0 := hNf_pos.ne'
  have hnn : 0 ≤ (∑ σ : Equiv.Perm (Torus l),
      ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
        Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2) / (N.factorial : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hNf_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsym : ∀ σ : Equiv.Perm (Torus l),
      (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 =
        (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ := by
    intro σ
    have hs := heatOp_isSymmetric l (permAct l) t (deltaVec σ) (deltaVec (1 : Equiv.Perm (Torus l)))
    have hL_in : inner ℝ (heatOp l (permAct l) t (deltaVec σ)) (deltaVec (1 : Equiv.Perm (Torus l))) =
        (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 := by
      rw [inner_eq_sum, Finset.sum_eq_single (1 : Equiv.Perm (Torus l))]
      · simp [deltaVec_apply]
      · intro τ _ hne; simp [deltaVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_in : inner ℝ (deltaVec σ) (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))) =
        (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ := by
      rw [inner_eq_sum, Finset.sum_eq_single σ]
      · simp [deltaVec_apply]
      · intro τ _ hne; simp [deltaVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hL_in, hs, hR_in]
  have hexp_sq : (∑ σ : Equiv.Perm (Torus l),
        ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
          Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2) / (N.factorial : ℝ) =
      (∑ σ : Equiv.Perm (Torus l), ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2) / (N.factorial : ℝ) -
      2 * (∑ σ : Equiv.Perm (Torus l),
        (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
          Real.exp (z * F_modes l σ - 3 * z ^ 2)) +
      (∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ - 6 * z ^ 2)) / (N.factorial : ℝ) := by
    have hterm : ∀ σ : Equiv.Perm (Torus l),
        ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
          Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2 =
        ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2 -
        2 * (N.factorial : ℝ) * ((heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
          Real.exp (z * F_modes l σ - 3 * z ^ 2)) +
        Real.exp (2 * z * F_modes l σ - 6 * z ^ 2) := fun σ => by
      have hsq : (Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2 = Real.exp (2 * z * F_modes l σ - 6 * z ^ 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [← hsym σ]
      linarith [show ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
          Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2 =
          ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2 -
          2 * (N.factorial : ℝ) * ((heatOp l (permAct l) t (deltaVec σ)).ofLp 1 *
            Real.exp (z * F_modes l σ - 3 * z ^ 2)) +
          (Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2 by ring, hsq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [add_div, sub_div]
    have hmid : 2 * (N.factorial : ℝ) *
          (∑ σ : Equiv.Perm (Torus l),
            (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
              Real.exp (z * F_modes l σ - 3 * z ^ 2)) / (N.factorial : ℝ) =
        2 * ∑ σ : Equiv.Perm (Torus l),
          (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
            Real.exp (z * F_modes l σ - 3 * z ^ 2) := by
      field_simp
    rw [hmid]
  rw [hexp_sq]
  linarith [h1, h2, h3]

end MainBridge

end FerroPermCmp

theorem Conjectures.EdgePublic.FerroLikelihoodSixModes : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let F := fun (l : ℕ) (σ : Equiv.Perm (X l)) =>
 (∑ x, ∑ i, 2*Real.cos (2*Real.pi*(((σ x i).val:ℝ)-(x i).val)/R l))/Real.sqrt (V l)
let U := fun (l : ℕ) (f : Equiv.Perm (X l) → ℝ) => (∑ σ, f σ)/((V l).factorial:ℝ)
let D := fun l t (σ : Equiv.Perm (X l)) =>
 ((V l).factorial:ℝ)*bg l t (fun π => if π = σ then 1 else 0)
∀ a : ℝ,
let t := fun l => (Real.log (V l)+2*a)/(2*gap l)
let z := Real.exp (-a)

Filter.Tendsto (fun l => U l (fun σ =>
 (D l (t l) σ-Real.exp (z*F l σ-3*z^2))^2)) Filter.atTop (nhds 0))) := by
  intro X E V tip net len wt tot av R gap bg Z F U D a
  refine (FerroPermCmp.ferro_likelihood_six_modes_core a).congr fun l => ?_
  have hfintype_sum : ∀ {α : Type} {inst₁ inst₂ : Fintype α} (f g : α → ℝ),
      (∀ x, f x = g x) →
      @Finset.sum α ℝ _ (@Finset.univ α inst₁) f = @Finset.sum α ℝ _ (@Finset.univ α inst₂) g := by
    intro α inst₁ inst₂ f g h
    cases Subsingleton.elim inst₁ inst₂
    exact Finset.sum_congr rfl fun x _ => h x
  dsimp only [U, D]
  apply congrArg (· / ((V l).factorial : ℝ))
  refine @hfintype_sum (Equiv.Perm (FerroPermCmp.Torus l)) _ _ _ _ fun σ => ?_
  apply congrArg (· ^ 2)
  have hbg := FerroPermCmp.heatOp_permAct_eq_bg l
    ((Real.log ((V l : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))))
    (fun π => if π = σ then 1 else 0)
  have hdelta : FerroPermCmp.toE (fun π : Equiv.Perm (FerroPermCmp.Torus l) => if π = σ then (1 : ℝ) else 0) =
      FerroPermCmp.deltaVec σ := by
    ext τ
    simp only [FerroPermCmp.toE, FerroPermCmp.deltaVec_apply, WithLp.ofLp_toLp]
  rw [hdelta] at hbg
  have hbg_eq : (FerroPermCmp.heatOp l (FerroPermCmp.permAct l)
        ((Real.log ((V l : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))))
        (FerroPermCmp.deltaVec σ)).ofLp 1 =
      bg l ((Real.log (V l) + 2 * a) / (2 * gap l)) (fun π => if π = σ then 1 else 0) := by
    rw [hbg]
    dsimp only [bg, tot, gap, R]
    apply congrArg (Real.exp (-3 * (V l : ℝ) *
      ((Real.log (V l) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) / 2) * ·)
    refine tsum_congr fun n => ?_
    apply congrArg ((((Real.log (V l) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) / 2) ^ n /
      (n.factorial : ℝ) * ·)
    refine @hfintype_sum (Fin n → FerroPermCmp.Torus l × Fin 3) _ _ _ _ fun e => rfl
  have hF_eq : FerroPermCmp.F_modes l σ = F l σ := rfl
  rw [hbg_eq, hF_eq]
