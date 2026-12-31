import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidAux
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidPoisson

/-!
  Gaussian auxiliary moments (LB6), 2D Fourier inversion, and positivity.
  Follows EDGE-Public D1/paper.md section LB3.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal RealInnerProductSpace FourierTransform

/-! ### Section 2: Moments (LB6), 2D Fourier inversion, and positivity -/

/-- Continuous-plus-discrete Fourier positivity from Schwartz even `f` with `FT ≥ 0`. -/
private lemma aux_positivity_core {f : ℂ → ℝ}
    (hf_sm : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f) (hf_even : ∀ z : ℂ, f (-z) = f z)
    (hf_dec : ∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ j f z‖ ≤ C)
    (hf_int1 : Integrable f)
    (hf_FT_nn : ∀ w : ℂ, 0 ≤ ∫ z : ℂ, f z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)))
    {n : ℕ} (u : Fin n → ℂ) (w : Fin n → ℝ) {L : ℝ} (hL : 0 < L) :
    let φL : ℂ → ℝ := fun z => bumpPhi (z / (L : ℂ))
    0 ≤ (∑ i, ∑ j, w i * w j * f (u i - u j)) -
      (2 / b) * (∑ i, w i * ∫ z : ℂ, f z * φL (u i - z)) +
      b⁻¹ ^ 2 * ∫ x : ℂ, φL x * ∫ z : ℂ, f z * φL (x - z) := by
  let FT : ℂ → ℝ := fun w => ∫ z : ℂ, f z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))
  -- 3. 2D Fourier inversion and positivity!
  obtain ⟨KFT, hKFT_nn, hKFT_bd⟩ := ft_decay_pow_four hf_sm hf_even hf_dec
  have hFT_cont : Continuous FT :=
    continuous_of_dominated (bound := fun z => |f z|)
      (fun w => (hf_sm.continuous.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable)
      (fun w => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      hf_int1.abs (ae_of_all _ fun z => by fun_prop)
  have hFT_int : Integrable FT :=
    (integrable_inv_one_add_norm_pow_four.const_mul KFT).mono' hFT_cont.aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith [hKFT_bd w])
  have hFT_even : ∀ w : ℂ, FT (-w) = FT w := fun w => by
    dsimp only [FT]
    refine integral_congr_ae (ae_of_all _ fun z => congrArg (f z * ·) ?_)
    rw [Complex.neg_re, Complex.neg_im,
      show 2 * Real.pi * (z.re * -w.re + z.im * -w.im) = -(2 * Real.pi * (z.re * w.re + z.im * w.im)) by ring,
      Real.cos_neg]
  have hinv : ∀ z : ℂ, f z = ∫ w : ℂ, FT w * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)) := by
    intro z
    have hF_eq : 𝓕 (Complex.ofReal ∘ f) = fun w => (FT w : ℂ) := by
      ext w; exact fourier_C_real_even hf_even hf_int1 w
    have hFi := Continuous.fourierInv_fourier_eq (Complex.continuous_ofReal.comp hf_sm.continuous)
      hf_int1.ofReal (by rw [hF_eq]; exact hFT_int.ofReal)
    have hval := congrArg Complex.re (congrFun hFi z)
    rw [hF_eq, Real.fourierInv_eq'] at hval
    have hre_eq : (∫ w : ℂ, Complex.exp (↑(2 * Real.pi * (inner ℝ (w) (z))) * Complex.I) • (FT w : ℂ)) =
        ((∫ w : ℂ, FT w * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))) : ℂ) := by
      have hf_eq := fourier_C_real_even hFT_even hFT_int z
      rw [Real.fourier_eq'] at hf_eq
      have hneg := (Measure.measurePreserving_neg volume).integral_comp
        (Homeomorph.neg ℂ).measurableEmbedding
        (fun w : ℂ => Complex.exp (↑(-2 * Real.pi * (inner ℝ (w) (z))) * Complex.I) • (FT w : ℂ))
      have hsw : (∫ w : ℂ, Complex.exp (↑(-2 * Real.pi * (inner ℝ (-w) (z))) * Complex.I) • (FT (-w) : ℂ)) =
          ∫ w : ℂ, Complex.exp (↑(2 * Real.pi * (inner ℝ (w) (z))) * Complex.I) • (FT w : ℂ) :=
        integral_congr_ae (ae_of_all _ fun w => by
          dsimp only
          rw [inner_neg_left, hFT_even w]; congr 3; push_cast; ring)
      rw [← hsw, hneg, hf_eq]
      have hof : Complex.ofReal (∫ z_1 : ℂ, FT z_1 * Real.cos (2 * Real.pi * (z_1.re * z.re + z_1.im * z.im))) =
          ∫ w : ℂ, Complex.ofReal (FT w) * Complex.ofReal (Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))) := by
        calc Complex.ofReal (∫ z_1 : ℂ, FT z_1 * Real.cos (2 * Real.pi * (z_1.re * z.re + z_1.im * z.im)))
            = ∫ z_1 : ℂ, Complex.ofReal (FT z_1 * Real.cos (2 * Real.pi * (z_1.re * z.re + z_1.im * z.im))) :=
              (integral_ofReal (f := fun z_1 : ℂ => FT z_1 * Real.cos (2 * Real.pi * (z_1.re * z.re + z_1.im * z.im)))).symm
          _ = ∫ w : ℂ, Complex.ofReal (FT w) * Complex.ofReal (Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))) :=
              integral_congr_ae (ae_of_all _ fun w => by
                dsimp only; rw [Complex.ofReal_mul]; congr 3; ring)
      exact hof
    have hof2 : (∫ w : ℂ, Complex.ofReal (FT w) * Complex.ofReal (Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)))) =
        Complex.ofReal (∫ w : ℂ, FT w * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))) := by
      have heq : (fun w : ℂ => Complex.ofReal (FT w) * Complex.ofReal (Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)))) =
          fun w => Complex.ofReal (FT w * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))) := by
        ext w; exact (Complex.ofReal_mul _ _).symm
      rw [heq]; exact integral_ofReal (f := fun w : ℂ => FT w * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)))
    have hval' : (∫ w : ℂ, Complex.ofReal (FT w) * Complex.ofReal (Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)))).re = f z := by
      rw [← hre_eq]; exact hval
    rw [hof2, Complex.ofReal_re] at hval'
    exact hval'.symm
  intro φL
  -- Positivity: 0 ≤ ∫ ξ, FT ξ * ‖∑ i, w i * exp(2π i ⟨u i, ξ⟩) - b⁻¹ ∫ φL(y) exp(2π i ⟨y, ξ⟩)‖^2
  let Z : ℂ → ℂ := fun ξ =>
    (∑ i : Fin n, (w i : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (u i) (ξ))) * Complex.I)) -
    (b⁻¹ : ℂ) * ∫ y : ℂ, (φL y : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)
  have hφL_int : Integrable φL := by
    have := (bumpPhi_integrable.comp_smul (inv_ne_zero hL.ne'))
    exact this.congr (ae_of_all _ fun y => by
      dsimp only [φL]; congr 1; rw [Complex.real_smul, div_eq_inv_mul]; push_cast; rfl)
  have hφL_nn : ∀ y, 0 ≤ φL y := fun y => bumpPhi_nonneg _
  have hφL_le : ∀ y, φL y ≤ 1 := fun y => bumpPhi_le_one _
  let Iφ : ℝ := ∫ y : ℂ, φL y
  let Mz : ℝ := (∑ i : Fin n, |w i|) + b⁻¹ * Iφ
  have hφL_cont : Continuous φL := bumpPhi_continuous.comp (continuous_id.div_const _)
  have hcont_sum : ∀ {α : Type} (s : Finset α) (g : α → ℂ → ℂ),
      (∀ a ∈ s, Continuous (g a)) → Continuous (fun ξ : ℂ => ∑ a ∈ s, g a ξ) := by
    intro α s g hg
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hg a (Finset.mem_insert_self a t)).add (ih fun c hc => hg c (Finset.mem_insert_of_mem hc))
  have hint_sum : ∀ {α : Type} (s : Finset α) (g : α → ℂ → ℝ),
      (∀ a ∈ s, Integrable (g a)) → Integrable (fun ξ : ℂ => ∑ a ∈ s, g a ξ) := by
    intro α s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hg a (Finset.mem_insert_self a t)).add (ih fun c hc => hg c (Finset.mem_insert_of_mem hc))
  have hi_sum : ∀ {α : Type} (s : Finset α) (g : α → ℂ → ℝ),
      (∀ a ∈ s, Integrable (g a)) → (∫ ξ : ℂ, ∑ a ∈ s, g a ξ) = ∑ a ∈ s, ∫ ξ : ℂ, g a ξ := by
    intro α s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      have ht := hint_sum t g (fun c hc => hg c (Finset.mem_insert_of_mem hc))
      rw [integral_add (hg a (Finset.mem_insert_self a t)) ht,
        ih fun c hc => hg c (Finset.mem_insert_of_mem hc)]
  have hexp_cont : ∀ v : ℂ, Continuous (fun ξ : ℂ =>
      Complex.exp (↑(2 * Real.pi * (inner ℝ v ξ)) * Complex.I)) := fun v =>
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)
  have hZ_bd : ∀ ξ : ℂ, ‖Z ξ‖ ≤ Mz := fun ξ => by
    dsimp only [Z, Mz]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one])
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg b_pos.le]
      gcongr
      exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => by
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφL_nn y),
          Complex.norm_exp_ofReal_mul_I, mul_one]))
  have hZ_cont : Continuous Z := by
    refine Continuous.sub ?_ (continuous_const.mul ?_)
    · exact hcont_sum Finset.univ _ fun i _ =>
        continuous_const.mul (hexp_cont (u i))
    · exact continuous_of_dominated (bound := φL)
        (fun ξ => (Complex.continuous_ofReal.comp hφL_cont |>.mul (by fun_prop)).aestronglyMeasurable)
        (fun ξ => ae_of_all _ fun y => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφL_nn y),
            Complex.norm_exp_ofReal_mul_I, mul_one])
        hφL_int (ae_of_all _ fun y => by fun_prop)
  have hnn_int : 0 ≤ ∫ ξ : ℂ, FT ξ * ‖Z ξ‖ ^ 2 :=
    integral_nonneg fun ξ => mul_nonneg (hf_FT_nn ξ) (sq_nonneg _)
  -- Expand ‖Z ξ‖^2 = (Z ξ * conj (Z ξ)).re and apply Fubini + hinv!
  have hcos_eq : ∀ (a c : ℂ),
      (∫ ξ : ℂ, FT ξ * Real.cos (2 * Real.pi * (inner ℝ (a - c) (ξ)))) = f (a - c) := fun a c => by
    rw [hinv (a - c)]; refine integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [inner_C_eq])
  have hre_exp : ∀ (a c ξ : ℂ),
      (Complex.exp ((2 * (Real.pi : ℂ) * ((inner ℝ a ξ : ℝ) : ℂ)) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((2 * (Real.pi : ℂ) * ((inner ℝ c ξ : ℝ) : ℂ)) * Complex.I))).re =
      Real.cos (2 * Real.pi * (inner ℝ (a - c) (ξ))) := fun a c ξ => by
    rw [← Complex.exp_conj, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, ← Complex.exp_add]
    have : (2 * (Real.pi : ℂ) * ((inner ℝ a ξ : ℝ) : ℂ)) * Complex.I +
        (2 * (Real.pi : ℂ) * ((inner ℝ c ξ : ℝ) : ℂ)) * -Complex.I =
        ↑(2 * Real.pi * (inner ℝ (a - c) (ξ))) * Complex.I := by
      rw [inner_sub_left]; push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  -- Evaluate the three Fubini terms
  let A : ℂ → ℂ := fun ξ => ∑ i : Fin n, (w i : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (u i) (ξ))) * Complex.I)
  let B : ℂ → ℂ := fun ξ => ∫ y : ℂ, (φL y : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)
  have hA_cont : Continuous A := hcont_sum Finset.univ _ fun i _ => continuous_const.mul (hexp_cont (u i))
  have hB_cont : Continuous B := continuous_of_dominated (bound := φL)
    (fun ξ => (Complex.continuous_ofReal.comp hφL_cont |>.mul (by fun_prop)).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφL_nn y),
        Complex.norm_exp_ofReal_mul_I, mul_one])
    hφL_int (ae_of_all _ fun y => by fun_prop)
  have hA_bd : ∀ ξ, ‖A ξ‖ ≤ ∑ i : Fin n, |w i| := fun ξ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hB_bd : ∀ ξ, ‖B ξ‖ ≤ Iφ := fun ξ =>
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => by
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφL_nn y),
        Complex.norm_exp_ofReal_mul_I, mul_one]))
  have hexpand : ∀ ξ : ℂ, ‖Z ξ‖ ^ 2 =
      (A ξ * starRingEnd ℂ (A ξ)).re - (2 / b) * (A ξ * starRingEnd ℂ (B ξ)).re +
      b⁻¹ ^ 2 * (B ξ * starRingEnd ℂ (B ξ)).re := fun ξ => by
    have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z => by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hZ_eq : Z ξ = A ξ - ((b⁻¹ : ℝ) : ℂ) * B ξ := by
      dsimp only [Z, A, B]; rw [Complex.ofReal_inv]
    rw [hnsq (Z ξ), hZ_eq]
    have hconj : starRingEnd ℂ (A ξ - ((b⁻¹ : ℝ) : ℂ) * B ξ) =
        starRingEnd ℂ (A ξ) - ((b⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (B ξ) := by
      rw [map_sub, map_mul, Complex.conj_ofReal]
    rw [show (A ξ - ((b⁻¹ : ℝ) : ℂ) * B ξ) * starRingEnd ℂ (A ξ - ((b⁻¹ : ℝ) : ℂ) * B ξ) =
        A ξ * starRingEnd ℂ (A ξ) -
        ((b⁻¹ : ℝ) : ℂ) * (A ξ * starRingEnd ℂ (B ξ) + B ξ * starRingEnd ℂ (A ξ)) +
        ((b⁻¹ ^ 2 : ℝ) : ℂ) * (B ξ * starRingEnd ℂ (B ξ)) by rw [hconj]; push_cast; ring]
    rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re]
    have hsym : (B ξ * starRingEnd ℂ (A ξ)).re = (A ξ * starRingEnd ℂ (B ξ)).re := by
      have : starRingEnd ℂ (A ξ * starRingEnd ℂ (B ξ)) = B ξ * starRingEnd ℂ (A ξ) := by
        simp [map_mul]; ring
      rw [← this, Complex.conj_re]
    rw [hsym]; ring
  have h1_int : Integrable (fun ξ => FT ξ * (A ξ * starRingEnd ℂ (A ξ)).re) :=
    (hFT_int.const_mul ((∑ i : Fin n, |w i|) ^ 2)).mono'
      (hFT_cont.mul (Complex.continuous_re.comp (hA_cont.mul (Complex.continuous_conj.comp hA_cont)))).aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_FT_nn ξ)]
        have : |(A ξ * starRingEnd ℂ (A ξ)).re| ≤ (∑ i : Fin n, |w i|) ^ 2 := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hA_bd ξ) 2
        nlinarith [hf_FT_nn ξ])
  have h2_int : Integrable (fun ξ => FT ξ * (A ξ * starRingEnd ℂ (B ξ)).re) :=
    (hFT_int.const_mul ((∑ i : Fin n, |w i|) * Iφ)).mono'
      (hFT_cont.mul (Complex.continuous_re.comp (hA_cont.mul (Complex.continuous_conj.comp hB_cont)))).aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_FT_nn ξ)]
        have : |(A ξ * starRingEnd ℂ (B ξ)).re| ≤ (∑ i : Fin n, |w i|) * Iφ :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hA_bd ξ) (hB_bd ξ) (norm_nonneg _) (by positivity))
        nlinarith [hf_FT_nn ξ])
  have h3_int : Integrable (fun ξ => FT ξ * (B ξ * starRingEnd ℂ (B ξ)).re) :=
    (hFT_int.const_mul (Iφ ^ 2)).mono'
      (hFT_cont.mul (Complex.continuous_re.comp (hB_cont.mul (Complex.continuous_conj.comp hB_cont)))).aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_FT_nn ξ)]
        have : |(B ξ * starRingEnd ℂ (B ξ)).re| ≤ Iφ ^ 2 := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB_bd ξ) 2
        nlinarith [hf_FT_nn ξ])
  have hT1 : (∫ ξ : ℂ, FT ξ * (A ξ * starRingEnd ℂ (A ξ)).re) = ∑ i, ∑ j, w i * w j * f (u i - u j) := by
    have hpt : ∀ ξ : ℂ, FT ξ * (A ξ * starRingEnd ℂ (A ξ)).re =
        ∑ i : Fin n, ∑ j : Fin n, w i * w j * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (u i - u j) (ξ)))) := fun ξ => by
      dsimp only [A]; rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal,
        show (w i : ℂ) * Complex.exp _ * ((w j : ℂ) * starRingEnd ℂ (Complex.exp _)) =
          ((w i * w j : ℝ) : ℂ) * (Complex.exp _ * starRingEnd ℂ (Complex.exp _)) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_exp]; ring
    have hT1_hi : ∀ i j : Fin n, Integrable (fun ξ : ℂ =>
        w i * w j * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (u i - u j) (ξ))))) := fun i j =>
      (hFT_int.norm.mono' (hFT_cont.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun ξ => by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))).const_mul _
    simp_rw [hpt]
    rw [hi_sum Finset.univ _ fun i _ => by
      have : ∀ (t : Finset (Fin n)), Integrable (fun ξ : ℂ => ∑ j ∈ t, w i * w j *
          (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (u i - u j) (ξ))))) := fun t => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a r har ihr => simp_rw [Finset.sum_insert har]; exact (hT1_hi i a).add ihr
      exact this Finset.univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hi_sum Finset.univ _ fun j _ => hT1_hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hcos_eq]
  have hconv_rw : ∀ x : ℂ, (∫ y : ℂ, φL y * f (x - y)) = ∫ z : ℂ, f z * φL (x - z) := fun x => by
    have h1 := (Measure.measurePreserving_neg volume).integral_comp
      (Homeomorph.neg ℂ).measurableEmbedding (fun y => φL y * f (x - y))
    have h2 := (measurePreserving_add_left volume (-x)).integral_comp
      (Homeomorph.addLeft (-x)).measurableEmbedding (fun y => φL (-y) * f (x - (-y)))
    rw [← h1, ← h2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have he1 : -(-x + z) = x - z := by ring
    have he2 : x - (x - z) = z := by ring
    dsimp only; rw [he1, he2, mul_comm]
  have hT2 : (∫ ξ : ℂ, FT ξ * (A ξ * starRingEnd ℂ (B ξ)).re) =
      ∑ i, w i * ∫ z : ℂ, f z * φL (u i - z) := by
    have hpt : ∀ ξ : ℂ, FT ξ * (A ξ * starRingEnd ℂ (B ξ)).re =
        ∑ i : Fin n, w i * ∫ y : ℂ, φL y * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (u i - y) (ξ)))) := fun ξ => by
      dsimp only [A, B]; rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcB : starRingEnd ℂ (∫ y : ℂ, (φL y : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)) =
          ∫ y : ℂ, (φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)) := by
        rw [← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun y => by simp [map_mul, Complex.conj_ofReal])
      have hprod_int : Integrable (fun y : ℂ =>
          (w i : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (u i) (ξ))) * Complex.I) *
          ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)))) :=
        (hφL_int.const_mul |w i|).mono'
          (continuous_const.mul ((Complex.continuous_ofReal.comp hφL_cont).mul
            (Complex.continuous_conj.comp (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const))).mul
                continuous_const))))).aestronglyMeasurable
          (ae_of_all _ fun y => by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, starRingEnd_apply, norm_star,
              Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
              Real.norm_eq_abs, Real.norm_of_nonneg (hφL_nn y)])
      rw [hcB, ← integral_const_mul,
        show (∫ y : ℂ, (w i : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (u i) (ξ))) * Complex.I) *
            ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)))).re =
          ∫ y : ℂ, ((w i : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (u i) (ξ))) * Complex.I) *
            ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)))).re from
          (Complex.reCLM.integral_comp_comm hprod_int).symm]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have harg : (w i : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (u i) (ξ))) * Complex.I) *
          ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I))) =
          ((w i * φL y : ℝ) : ℂ) * (Complex.exp ((2 * (Real.pi : ℂ) * ((inner ℝ (u i) ξ : ℝ) : ℂ)) * Complex.I) *
            starRingEnd ℂ (Complex.exp ((2 * (Real.pi : ℂ) * ((inner ℝ y ξ : ℝ) : ℂ)) * Complex.I))) := by
        push_cast; ring
      rw [harg, Complex.re_ofReal_mul, hre_exp]; ring
    simp_rw [hpt]
    have hi_y : ∀ i : Fin n, Integrable (fun p : ℂ × ℂ =>
        φL p.2 * (FT p.1 * Real.cos (2 * Real.pi * (inner ℝ (u i - p.2) (p.1))))) (volume.prod volume) := fun i =>
      (hFT_int.mul_prod hφL_int).mono'
        ((hφL_cont.comp continuous_snd).mul (hFT_cont.comp continuous_fst |>.mul
          (Real.continuous_cos.comp (continuous_const.mul
            ((continuous_const.sub continuous_snd).inner continuous_fst))))).aestronglyMeasurable
        (ae_of_all _ fun ⟨ξ, y⟩ => by
          dsimp only
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (hφL_nn y), Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hf_FT_nn ξ)]
          calc φL y * (FT ξ * |Real.cos _|)
              ≤ φL y * (FT ξ * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hf_FT_nn ξ)) (hφL_nn y)
            _ = FT ξ * φL y := by ring)
    rw [hi_sum Finset.univ _ fun i _ => (hi_y i).integral_prod_left.const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, MeasureTheory.integral_integral_swap (hi_y i)]
    congr 1; rw [← hconv_rw (u i)]
    refine integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [integral_const_mul, hcos_eq])
  have hT3 : (∫ ξ : ℂ, FT ξ * (B ξ * starRingEnd ℂ (B ξ)).re) =
      ∫ x : ℂ, φL x * ∫ z : ℂ, f z * φL (x - z) := by
    have hpt : ∀ ξ : ℂ, FT ξ * (B ξ * starRingEnd ℂ (B ξ)).re =
        ∫ x : ℂ, φL x * ∫ y : ℂ, φL y * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (x - y) (ξ)))) := fun ξ => by
      dsimp only [B]
      have hB_hi : Integrable (fun x : ℂ => (φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I)) :=
        hφL_int.mono' ((Complex.continuous_ofReal.comp hφL_cont).mul (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφL_nn x), Complex.norm_exp_ofReal_mul_I, mul_one])
      have hcB : starRingEnd ℂ (∫ y : ℂ, (φL y : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)) =
          ∫ y : ℂ, (φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)) := by
        rw [← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun y => by simp [map_mul, Complex.conj_ofReal])
      have hre1 : (∫ x : ℂ, ((φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I)) *
            ∫ y : ℂ, (φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I))).re =
          ∫ x : ℂ, (((φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I)) *
            ∫ y : ℂ, (φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I))).re :=
        (Complex.reCLM.integral_comp_comm (hB_hi.mul_const _)).symm
      have hprod_xy : ∀ x : ℂ, Integrable (fun y : ℂ =>
          (φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I) *
          ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)))) := fun x =>
        (hφL_int.const_mul (φL x)).mono'
          (continuous_const.mul ((Complex.continuous_ofReal.comp hφL_cont).mul
            (Complex.continuous_conj.comp (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const))).mul
                continuous_const))))).aestronglyMeasurable
          (ae_of_all _ fun y => by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, starRingEnd_apply, norm_star,
              Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
              Real.norm_of_nonneg (hφL_nn x), Real.norm_of_nonneg (hφL_nn y)])
      rw [hcB, show ((∫ x : ℂ, (φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I)) *
          ∫ y : ℂ, (φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I))).re =
          ∫ x : ℂ, (((φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I)) *
            ∫ y : ℂ, (φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I))).re by
          rw [← integral_mul_const]; exact hre1, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [show (φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I) *
            ∫ y : ℂ, (φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)) =
            ∫ y : ℂ, (φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I) *
              ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I))) from
            (integral_const_mul _ _).symm,
        show (∫ y : ℂ, (φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I) *
            ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)))).re =
          ∫ y : ℂ, ((φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I) *
            ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I)))).re from
          (Complex.reCLM.integral_comp_comm (hprod_xy x)).symm]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have harg : (φL x : ℂ) * Complex.exp (↑(2 * Real.pi * (inner ℝ (x) (ξ))) * Complex.I) *
          ((φL y : ℂ) * starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (inner ℝ (y) (ξ))) * Complex.I))) =
          ((φL x * φL y : ℝ) : ℂ) * (Complex.exp ((2 * (Real.pi : ℂ) * ((inner ℝ x ξ : ℝ) : ℂ)) * Complex.I) *
            starRingEnd ℂ (Complex.exp ((2 * (Real.pi : ℂ) * ((inner ℝ y ξ : ℝ) : ℂ)) * Complex.I))) := by
        push_cast; ring
      rw [harg, Complex.re_ofReal_mul, hre_exp]; ring
    simp_rw [hpt]
    have htri : Integrable (fun p : (ℂ × ℂ) × ℂ =>
        φL p.1.2 * (φL p.2 * (FT p.1.1 * Real.cos (2 * Real.pi * (inner ℝ (p.1.2 - p.2) (p.1.1))))))
        ((volume.prod volume).prod volume) :=
      ((hFT_int.mul_prod hφL_int).mul_prod hφL_int).mono'
        ((hφL_cont.comp (continuous_snd.comp continuous_fst)).mul
          ((hφL_cont.comp continuous_snd).mul
            ((hFT_cont.comp (continuous_fst.comp continuous_fst)).mul
              (Real.continuous_cos.comp (continuous_const.mul
                (((continuous_snd.comp continuous_fst).sub continuous_snd).inner
                  (continuous_fst.comp continuous_fst))))))).aestronglyMeasurable
        (ae_of_all _ fun ⟨⟨ξ, x⟩, y⟩ => by
          dsimp only
          rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hφL_nn x), Real.norm_of_nonneg (hφL_nn y),
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf_FT_nn ξ)]
          calc φL x * (φL y * (FT ξ * |Real.cos _|))
              ≤ φL x * (φL y * (FT ξ * 1)) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hf_FT_nn ξ))
                  (hφL_nn y)) (hφL_nn x)
            _ = FT ξ * φL x * φL y := by ring)
    have hswap1 : (∫ ξ : ℂ, ∫ x : ℂ, φL x * ∫ y : ℂ, φL y * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (x - y) (ξ))))) =
        ∫ x : ℂ, ∫ ξ : ℂ, φL x * ∫ y : ℂ, φL y * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (x - y) (ξ)))) := by
      refine MeasureTheory.integral_integral_swap ?_
      have hmeas : AEStronglyMeasurable
          (fun p : ℂ × ℂ => φL p.2 * ∫ y : ℂ, φL y * (FT p.1 * Real.cos (2 * Real.pi * (inner ℝ (p.2 - y) (p.1)))))
          (volume.prod volume) :=
        htri.aestronglyMeasurable.integral_prod_right'.congr
          (ae_of_all _ fun ⟨ξ, x⟩ => by dsimp only; rw [integral_const_mul])
      refine ((hFT_int.mul_prod hφL_int).const_mul Iφ).mono' hmeas (ae_of_all _ fun ⟨ξ, x⟩ => ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφL_nn x)]
      have hin : |∫ y : ℂ, φL y * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (x - y) (ξ))))| ≤ FT ξ * Iφ := by
        calc _ ≤ ∫ y : ℂ, |φL y * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (x - y) (ξ))))| :=
                abs_integral_le_integral_abs
          _ ≤ ∫ y : ℂ, FT ξ * φL y := by
              have habs_int : Integrable (fun y : ℂ => |φL y * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (x - y) (ξ))))|) :=
                (hφL_int.const_mul (FT ξ)).mono'
                  (hφL_cont.mul (continuous_const.mul (Real.continuous_cos.comp
                    (continuous_const.mul ((continuous_const.sub continuous_id).inner continuous_const))))).abs.aestronglyMeasurable
                  (ae_of_all _ fun y => by
                    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_mul, abs_of_nonneg (hφL_nn y),
                      abs_of_nonneg (hf_FT_nn ξ)]
                    calc φL y * (FT ξ * |Real.cos _|)
                        ≤ φL y * (FT ξ * 1) := mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hf_FT_nn ξ)) (hφL_nn y)
                      _ = FT ξ * φL y := by ring)
              refine integral_mono habs_int (hφL_int.const_mul _) fun y => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (hφL_nn y), abs_of_nonneg (hf_FT_nn ξ)]
              calc φL y * (FT ξ * |Real.cos _|)
                  ≤ φL y * (FT ξ * 1) := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hf_FT_nn ξ)) (hφL_nn y)
                _ = FT ξ * φL y := by ring
          _ = FT ξ * Iφ := integral_const_mul _ _
      calc φL x * |∫ y : ℂ, φL y * (FT ξ * Real.cos (2 * Real.pi * (inner ℝ (x - y) (ξ))))|
          ≤ φL x * (FT ξ * Iφ) := mul_le_mul_of_nonneg_left hin (hφL_nn x)
        _ = Iφ * (FT ξ * φL x) := by ring
    rw [hswap1]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [integral_const_mul, ← hconv_rw x]; congr 1
    have hxy : Integrable (fun p : ℂ × ℂ =>
        φL p.2 * (FT p.1 * Real.cos (2 * Real.pi * (inner ℝ (x - p.2) (p.1))))) (volume.prod volume) :=
      (hFT_int.mul_prod hφL_int).mono'
        ((hφL_cont.comp continuous_snd).mul (hFT_cont.comp continuous_fst |>.mul
          (Real.continuous_cos.comp (continuous_const.mul
            ((continuous_const.sub continuous_snd).inner continuous_fst))))).aestronglyMeasurable
        (ae_of_all _ fun ⟨ξ, y⟩ => by
          dsimp only
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (hφL_nn y), Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hf_FT_nn ξ)]
          calc φL y * (FT ξ * |Real.cos _|)
              ≤ φL y * (FT ξ * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hf_FT_nn ξ)) (hφL_nn y)
            _ = FT ξ * φL y := by ring)
    rw [MeasureTheory.integral_integral_swap hxy]
    refine integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [integral_const_mul, hcos_eq])
  have heq_all : (∫ ξ : ℂ, FT ξ * ‖Z ξ‖ ^ 2) =
      (∑ i, ∑ j, w i * w j * f (u i - u j)) -
      (2 / b) * (∑ i, w i * ∫ z : ℂ, f z * φL (u i - z)) +
      b⁻¹ ^ 2 * ∫ x : ℂ, φL x * ∫ z : ℂ, f z * φL (x - z) := by
    have hrew : (fun ξ : ℂ => FT ξ * ‖Z ξ‖ ^ 2) =
        fun ξ => (FT ξ * (A ξ * starRingEnd ℂ (A ξ)).re -
          (2 / b) * (FT ξ * (A ξ * starRingEnd ℂ (B ξ)).re)) +
          b⁻¹ ^ 2 * (FT ξ * (B ξ * starRingEnd ℂ (B ξ)).re) := by
      ext ξ; rw [hexpand ξ]; ring
    rw [hrew,
      show (∫ ξ : ℂ, (FT ξ * (A ξ * starRingEnd ℂ (A ξ)).re - (2 / b) * (FT ξ * (A ξ * starRingEnd ℂ (B ξ)).re)) +
          b⁻¹ ^ 2 * (FT ξ * (B ξ * starRingEnd ℂ (B ξ)).re)) =
        (∫ ξ : ℂ, FT ξ * (A ξ * starRingEnd ℂ (A ξ)).re - (2 / b) * (FT ξ * (A ξ * starRingEnd ℂ (B ξ)).re)) +
          ∫ ξ : ℂ, b⁻¹ ^ 2 * (FT ξ * (B ξ * starRingEnd ℂ (B ξ)).re) from
        integral_add (h1_int.sub (h2_int.const_mul _)) (h3_int.const_mul _),
      show (∫ ξ : ℂ, FT ξ * (A ξ * starRingEnd ℂ (A ξ)).re - (2 / b) * (FT ξ * (A ξ * starRingEnd ℂ (B ξ)).re)) =
        (∫ ξ : ℂ, FT ξ * (A ξ * starRingEnd ℂ (A ξ)).re) -
          ∫ ξ : ℂ, (2 / b) * (FT ξ * (A ξ * starRingEnd ℂ (B ξ)).re) from
        integral_sub h1_int (h2_int.const_mul _),
      integral_const_mul, integral_const_mul, hT1, hT2, hT3]
  linarith [hnn_int, heq_all]


/-- Second absolute moment bound from Gaussian majorant and nonnegative raw second moment. -/
private lemma second_moment_le {v : ℝ} (hv : 0 < v) {f : ℂ → ℝ}
    (hf_le : ∀ z : ℂ, f z ≤ Real.exp (-v * ‖z‖ ^ 2))
    (hf_int2 : Integrable (fun z : ℂ => ‖z‖ ^ 2 * |f z|))
    (hf_int2_raw : Integrable (fun z : ℂ => ‖z‖ ^ 2 * f z))
    (hmom_nn : 0 ≤ ∫ z : ℂ, ‖z‖ ^ 2 * f z) :
    (∫ z : ℂ, ‖z‖ ^ 2 * |f z|) ≤ 2 * Real.pi / v ^ 2 := by
  have hi_exp : Integrable (fun z : ℂ => ‖z‖ ^ 2 * Real.exp (-v * ‖z‖ ^ 2)) := by
    have hi_g : Integrable (fun x : ℝ => Real.exp (-v * x ^ 2)) := integrable_exp_neg_mul_sq hv
    have hi_x2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-v * x ^ 2)) :=
      ((integrable_exp_neg_mul_sq (half_pos hv)).const_mul (2 / v)).mono'
        ((continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          have he : v * x ^ 2 / 2 ≤ Real.exp (v * x ^ 2 / 2) := by
            linarith [Real.add_one_le_exp (v * x ^ 2 / 2)]
          calc x ^ 2 * Real.exp (-v * x ^ 2)
              = (2 / v) * (v * x ^ 2 / 2) * Real.exp (-(v * x ^ 2 / 2)) * Real.exp (-(v / 2) * x ^ 2) := by
                rw [mul_assoc (2 / v * _), ← Real.exp_add]; field_simp [hv.ne']; ring_nf
            _ ≤ (2 / v) * Real.exp (v * x ^ 2 / 2) * Real.exp (-(v * x ^ 2 / 2)) * Real.exp (-(v / 2) * x ^ 2) := by gcongr
            _ = (2 / v) * Real.exp (-(v / 2) * x ^ 2) := by
                rw [mul_assoc (2 / v), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    have hprod := (hi_x2.mul_prod hi_g).add (hi_g.mul_prod hi_x2)
    have hc := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod
    refine hc.congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp_apply, Pi.add_apply, Complex.measurableEquivRealProd_apply]
    rw [Complex.sq_norm, Complex.normSq_apply]
    have he : Real.exp (-v * (z.re * z.re + z.im * z.im)) =
        Real.exp (-v * z.re ^ 2) * Real.exp (-v * z.im ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  have hpt : ∀ z : ℂ, ‖z‖ ^ 2 * |f z| ≤ 2 * (‖z‖ ^ 2 * Real.exp (-v * ‖z‖ ^ 2)) - ‖z‖ ^ 2 * f z := by
    intro z
    have habs : |f z| ≤ 2 * Real.exp (-v * ‖z‖ ^ 2) - f z := by
      by_cases h0 : 0 ≤ f z
      · rw [abs_of_nonneg h0]; linarith [hf_le z]
      · rw [abs_of_neg (lt_of_not_ge h0)]; linarith [Real.exp_pos (-v * ‖z‖ ^ 2)]
    nlinarith [sq_nonneg ‖z‖]
  have hle := integral_mono hf_int2 ((hi_exp.const_mul 2).sub hf_int2_raw) hpt
  have hsub : (∫ z : ℂ, 2 * (‖z‖ ^ 2 * Real.exp (-v * ‖z‖ ^ 2)) - ‖z‖ ^ 2 * f z) =
      2 * (∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-v * ‖z‖ ^ 2)) - ∫ z : ℂ, ‖z‖ ^ 2 * f z := by
    rw [integral_sub (hi_exp.const_mul 2) hf_int2_raw, integral_const_mul]
  have hle' : (∫ z : ℂ, ‖z‖ ^ 2 * |f z|) ≤
      ∫ z : ℂ, 2 * (‖z‖ ^ 2 * Real.exp (-v * ‖z‖ ^ 2)) - ‖z‖ ^ 2 * f z := hle
  rw [hsub, integral_sq_gauss_C hv, ← mul_div_assoc] at hle'
  linarith [hle', hmom_nn]

/-- Exact `aux` consequence: LB6 (`FT(0)/b - f(0) = Theta v - 1`, `∫ ‖z‖^2 |f| ≤ 2π/v^2`)
    plus continuous-plus-discrete Fourier positivity (`aux_positivity`). -/
lemma aux_moments_and_positivity (haux : AuxProp) {v : ℝ} (hv : 0 < v) :
    ∃ f : ℂ → ℝ,
      Continuous f ∧
      (∀ x y : ℂ, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ z : ℂ, f z ≤ Real.exp (-v * ‖z‖ ^ 2)) ∧
      (∀ p : ℤ × ℤ, p ≠ (0, 0) → f (latL p) = Real.exp (-v * ‖latL p‖ ^ 2)) ∧
      Integrable f ∧
      Integrable (fun z : ℂ => ‖z‖ ^ 2 * |f z|) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 * |f z|) ≤ 2 * Real.pi / v ^ 2 ∧
      (∃ B : ℝ, ∀ z : ℂ, |f z| ≤ B) ∧
      (∫ z : ℂ, f z) / b - f 0 = Theta v - 1 ∧
      (∀ {n : ℕ} (u : Fin n → ℂ) (w : Fin n → ℝ) {L : ℝ} (_hL : 0 < L),
        let φL : ℂ → ℝ := fun z => bumpPhi (z / (L : ℂ))
        0 ≤ (∑ i, ∑ j, w i * w j * f (u i - u j)) -
          (2 / b) * (∑ i, w i * ∫ z : ℂ, f z * φL (u i - z)) +
          b⁻¹ ^ 2 * ∫ x : ℂ, φL x * ∫ z : ℂ, f z * φL (x - z)) := by
  obtain ⟨f, hf_sm, hf_dec, hf_rad, hf_le, hf_lat, hf_FT_nn, hf_FT_zero⟩ := haux v hv
  let FT : ℂ → ℝ := fun w => ∫ z : ℂ, f z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))
  have hf_even : ∀ z : ℂ, f (-z) = f z := fun z => hf_rad (-z) z (norm_neg z)
  have hf_int1 : Integrable f :=
    (rapid_decay_integrable hf_sm.continuous (fun k => let ⟨C, hC⟩ := hf_dec 0 k;
      ⟨C, fun z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC z⟩) 0).mono'
      hf_sm.continuous.aestronglyMeasurable (ae_of_all _ fun z => by simp)
  have hf_int2 : Integrable (fun z : ℂ => ‖z‖ ^ 2 * |f z|) :=
    (rapid_decay_integrable hf_sm.continuous (fun k => let ⟨C, hC⟩ := hf_dec 0 k;
      ⟨C, fun z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC z⟩) 2).mono'
      ((continuous_norm.pow 2).mul hf_sm.continuous.abs).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr; nlinarith [norm_nonneg z])
  have hf_int2_raw : Integrable (fun z : ℂ => ‖z‖ ^ 2 * f z) :=
    hf_int2.mono' ((continuous_norm.pow 2).mul hf_sm.continuous).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)])
  -- 1. Poisson summation on f gives FT 0 / b - f 0 = Theta v - 1
  obtain ⟨hf_sumL, hf_sumD, hf_pois⟩ := poisson_latL_even hf_sm hf_even hf_dec
  have hFT_sum_eq : (∑' q : ℤ × ℤ, FT (dualL q)) = FT 0 := by
    rw [tsum_eq_single (0, 0) fun q hq => hf_FT_zero q hq]
    change FT (dualL (0, 0)) = FT 0
    congr 1; simp [dualL]
  have hf_sumL_eq : (∑' p : ℤ × ℤ, f (latL p)) = f 0 + (Theta v - 1) := by
    have hlat_sum := summable_latL hv
    have hsub : (∑' p : ℤ × ℤ, (f (latL p) - Real.exp (-v * ‖latL p‖ ^ 2))) = f 0 - 1 := by
      rw [tsum_eq_single (0, 0) fun p hp => by rw [hf_lat p hp, sub_self]]
      simp [latL]
    have ht := hsub.symm.trans (hf_sumL.tsum_sub hlat_sum)
    have hTh : Theta v = ∑' p : ℤ × ℤ, Real.exp (-v * ‖latL p‖ ^ 2) := rfl
    linarith
  have hlb6_eq : (∫ z : ℂ, f z) / b - f 0 = Theta v - 1 := by
    have hFT0 : FT 0 = ∫ z : ℂ, f z := by simp [FT]
    rw [hFT_sum_eq, hFT0] at hf_pois
    linarith [show b⁻¹ * ∫ z : ℂ, f z = (∫ z : ℂ, f z) / b from (div_eq_inv_mul _ _).symm]
  -- 2. Poisson summation on g(z) = ‖z‖^2 * f(z) gives ∫ ‖z‖^2 * f z ≥ 0
  let qnorm : ℂ → ℝ := fun z => ‖z‖ ^ 2
  have hqnorm_eq : qnorm = fun z => z.re ^ 2 + z.im ^ 2 := by
    ext z; dsimp only [qnorm]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hqnorm_sm : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) qnorm := by
    rw [hqnorm_eq]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  let g : ℂ → ℝ := fun z => qnorm z * f z
  have hg_sm : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g := hqnorm_sm.mul hf_sm
  have hg_even : ∀ z : ℂ, g (-z) = g z := fun z => by simp [g, qnorm, hf_even z]
  have hq_fderiv : ∀ u : ℂ,
      HasFDerivAt qnorm ((2 * u.re) • Complex.reCLM + (2 * u.im) • Complex.imCLM) u := fun u => by
    rw [hqnorm_eq]
    have h := ((Complex.reCLM.hasFDerivAt (x := u)).pow 2).add ((Complex.imCLM.hasFDerivAt (x := u)).pow 2)
    exact h.congr_fderiv (by ext w; simp)
  have hfd1_eq : fderiv ℝ qnorm = fun u => (2 * u.re) • Complex.reCLM + (2 * u.im) • Complex.imCLM :=
    funext fun u => (hq_fderiv u).fderiv
  let Tq : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    ((2 : ℝ) • Complex.reCLM).smulRight Complex.reCLM +
    ((2 : ℝ) • Complex.imCLM).smulRight Complex.imCLM
  have hfd2_eq : fderiv ℝ (fderiv ℝ qnorm) = fun _ => Tq :=
    funext fun u => by
      rw [hfd1_eq]
      have heq : (fun x : ℂ => (2 * x.re) • Complex.reCLM + (2 * x.im) • Complex.imCLM) = ⇑Tq := by
        ext x w; simp [Tq]
      rw [heq]; exact Tq.hasFDerivAt.fderiv
  have hg_dec : ∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ j g z‖ ≤ C := by
    intro j k
    -- qnorm has bounded derivatives of all orders divided by (1 + ‖z‖)^2
    have hq_bd : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, ‖iteratedFDeriv ℝ m qnorm z‖ ≤ D * (1 + ‖z‖) ^ 2 := by
      intro m
      match m with
      | 0 => refine ⟨1, zero_le_one, fun z => ?_⟩
             rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (sq_nonneg _)]
             nlinarith [norm_nonneg z]
      | 1 => refine ⟨4, by norm_num, fun z => ?_⟩
             rw [norm_iteratedFDeriv_one, (hq_fderiv z).fderiv]
             calc ‖(2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM‖
                 ≤ ‖(2 * z.re) • Complex.reCLM‖ + ‖(2 * z.im) • Complex.imCLM‖ := norm_add_le _ _
               _ ≤ |2 * z.re| * 1 + |2 * z.im| * 1 := by
                   rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
                   gcongr
                   · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
                       simpa using Complex.abs_re_le_norm w
                   · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
                       simpa using Complex.abs_im_le_norm w
               _ ≤ 4 * (1 + ‖z‖) ^ 2 := by
                   have h1 := Complex.abs_re_le_norm z; have h2 := Complex.abs_im_le_norm z
                   rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
                   nlinarith [norm_nonneg z]
      | 2 => refine ⟨8, by norm_num, fun z => ?_⟩
             rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfd2_eq]
             have hTn : ‖Tq‖ ≤ 4 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u =>
               ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
                 change |2 * u.re * w.re + 2 * u.im * w.im| ≤ 4 * ‖u‖ * ‖w‖
                 have h1 := Complex.abs_re_le_norm u; have h2 := Complex.abs_im_le_norm u
                 have h3 := Complex.abs_re_le_norm w; have h4 := Complex.abs_im_le_norm w
                 calc |2 * u.re * w.re + 2 * u.im * w.im|
                     ≤ |2 * u.re * w.re| + |2 * u.im * w.im| := abs_add_le _ _
                   _ = 2 * |u.re| * |w.re| + 2 * |u.im| * |w.im| := by simp [abs_mul]
                   _ ≤ 2 * ‖u‖ * ‖w‖ + 2 * ‖u‖ * ‖w‖ := by gcongr
                   _ = 4 * ‖u‖ * ‖w‖ := by ring
             have hpow : (1 : ℝ) ≤ (1 + ‖z‖) ^ (1 + 1) := one_le_pow₀ (by linarith [norm_nonneg z])
             nlinarith
      | m + 3 => refine ⟨0, le_rfl, fun z => ?_⟩
                 rw [show m + 3 = (m + 2) + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
                   show m + 2 = (m + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv, hfd2_eq,
                   iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
                 simp
    choose D hD_nn hD_bd using hq_bd
    have hcoeff : ∀ i ∈ Finset.range (j + 1), ∃ E : ℝ, 0 ≤ E ∧ ∀ z : ℂ,
        (1 + ‖z‖) ^ k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i qnorm z‖ *
          ‖iteratedFDeriv ℝ (j - i) f z‖) ≤ E := by
      intro i _
      obtain ⟨C, hC⟩ := hf_dec (j - i) (k + 2)
      have hDD : 0 ≤ (j.choose i : ℝ) * D i := mul_nonneg (Nat.cast_nonneg _) (hD_nn i)
      refine ⟨(j.choose i : ℝ) * D i * max C 0, mul_nonneg hDD (le_max_right _ _), fun z => ?_⟩
      calc (1 + ‖z‖) ^ k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i qnorm z‖ *
              ‖iteratedFDeriv ℝ (j - i) f z‖)
          ≤ (1 + ‖z‖) ^ k * ((j.choose i : ℝ) * (D i * (1 + ‖z‖) ^ 2) *
              ‖iteratedFDeriv ℝ (j - i) f z‖) := by gcongr; exact hD_bd i z
        _ = (j.choose i : ℝ) * D i * ((1 + ‖z‖) ^ (k + 2) * ‖iteratedFDeriv ℝ (j - i) f z‖) := by
              rw [pow_add]; ring
        _ ≤ (j.choose i : ℝ) * D i * max C 0 :=
              mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left _ _)) hDD
    choose E hE_nn hE_bd using hcoeff
    refine ⟨∑ i ∈ Finset.range (j + 1), if h : i ∈ Finset.range (j + 1) then E i h else 0, fun z => ?_⟩
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := j) hqnorm_sm hf_sm z
      (show ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
    calc (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ j g z‖
        ≤ (1 + ‖z‖) ^ k * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i qnorm z‖ * ‖iteratedFDeriv ℝ (j - i) f z‖ := by gcongr
      _ = ∑ i ∈ Finset.range (j + 1), (1 + ‖z‖) ^ k * ((j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i qnorm z‖ * ‖iteratedFDeriv ℝ (j - i) f z‖) := Finset.mul_sum ..
      _ ≤ ∑ i ∈ Finset.range (j + 1), if h : i ∈ Finset.range (j + 1) then E i h else 0 :=
          Finset.sum_le_sum fun i hi => by rw [dite_eq_left hi]; exact hE_bd i hi z
  obtain ⟨hg_sumL, hg_sumD, hg_pois⟩ := poisson_latL_even hg_sm hg_even hg_dec
  let FTg : ℂ → ℝ := fun w => ∫ z : ℂ, g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))
  -- Second derivative of t ↦ FT (w0 + t * u) at t = 0 equals -4π^2 ∫ (z·u)^2 f(z) cos(2π z·w0)
  have hFT_d2_nn : ∀ (w0 u : ℂ), FT w0 = 0 →
      0 ≤ ∫ z : ℂ, f z * (-(2 * Real.pi * (z.re * u.re + z.im * u.im)) ^ 2) *
        Real.cos (2 * Real.pi * (z.re * w0.re + z.im * w0.im)) := by
    intro w0 u hw0
    let α : ℂ → ℝ := fun z => 2 * Real.pi * (z.re * u.re + z.im * u.im)
    let β : ℂ → ℝ := fun z => 2 * Real.pi * (z.re * w0.re + z.im * w0.im)
    let γ : ℝ → ℝ := fun t => FT (w0 + (t : ℂ) * u)
    let γ' : ℝ → ℝ := fun t => ∫ z : ℂ, -(f z * α z * Real.sin (β z + t * α z))
    let γ'' : ℝ → ℝ := fun t => ∫ z : ℂ, f z * (-(α z) ^ 2) * Real.cos (β z + t * α z)
    have hα_bd : ∀ z : ℂ, |α z| ≤ 2 * Real.pi * ‖u‖ * (1 + ‖z‖) := fun z => by
      dsimp only [α]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h1 := Complex.abs_re_le_norm z; have h2 := Complex.abs_im_le_norm z
      have h3 := Complex.abs_re_le_norm u; have h4 := Complex.abs_im_le_norm u
      have hcs : |z.re * u.re + z.im * u.im| ≤ ‖u‖ * ‖z‖ := by
        have hsq : |z.re * u.re + z.im * u.im| ^ 2 ≤ (‖u‖ * ‖z‖) ^ 2 := by
          rw [sq_abs, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          nlinarith [sq_nonneg (z.re * u.im - z.im * u.re)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
      nlinarith [Real.pi_pos, norm_nonneg u]
    have hdom1 : Integrable (fun z : ℂ => 2 * Real.pi * ‖u‖ * ((1 + ‖z‖) ^ 1 * |f z|)) :=
      (rapid_decay_integrable hf_sm.continuous (fun k => let ⟨C, hC⟩ := hf_dec 0 k;
        ⟨C, fun z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC z⟩) 1).const_mul _
    have hdom2 : Integrable (fun z : ℂ => (2 * Real.pi * ‖u‖) ^ 2 * ((1 + ‖z‖) ^ 2 * |f z|)) :=
      (rapid_decay_integrable hf_sm.continuous (fun k => let ⟨C, hC⟩ := hf_dec 0 k;
        ⟨C, fun z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC z⟩) 2).const_mul _
    have hphase : ∀ (z : ℂ) (t : ℝ),
        2 * Real.pi * (z.re * (w0 + (t : ℂ) * u).re + z.im * (w0 + (t : ℂ) * u).im) = β z + t * α z := by
      intro z t; dsimp only [α, β]; simp; ring
    have hd1 : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t => by
      have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s z => f z * Real.cos (β z + s * α z))
        (F' := fun s z => -(f z * α z * Real.sin (β z + s * α z)))
        (bound := fun z => 2 * Real.pi * ‖u‖ * ((1 + ‖z‖) ^ 1 * |f z|)) (x₀ := t) (s := univ)
        Filter.univ_mem
        (Filter.Eventually.of_forall fun s =>
          (hf_sm.continuous.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable)
        (hf_int1.norm.mono' (hf_sm.continuous.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
        ((hf_sm.continuous.mul (by fun_prop) |>.mul (Real.continuous_sin.comp (by fun_prop))).neg.aestronglyMeasurable)
        (ae_of_all _ fun z s _ => by
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
          calc |f z| * |α z| * |Real.sin _|
              ≤ |f z| * (2 * Real.pi * ‖u‖ * (1 + ‖z‖)) * 1 := by
                gcongr; exact hα_bd z; exact Real.abs_sin_le_one _
            _ = 2 * Real.pi * ‖u‖ * ((1 + ‖z‖) ^ 1 * |f z|) := by ring)
        hdom1
        (ae_of_all _ fun z s _ =>
          ((((hasDerivAt_id s).mul_const (α z)).const_add (β z)).cos.const_mul (f z)).congr_deriv (by
            dsimp only [id]; ring))
      have hγeq : γ = fun s => ∫ z : ℂ, f z * Real.cos (β z + s * α z) := by
        ext s; dsimp only [γ, FT]; refine integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [hphase])
      rw [hγeq]; exact hres.2
    have hd2 : ∀ t : ℝ, HasDerivAt γ' (γ'' t) t := fun t => by
      have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s z => -(f z * α z * Real.sin (β z + s * α z)))
        (F' := fun s z => f z * (-(α z) ^ 2) * Real.cos (β z + s * α z))
        (bound := fun z => (2 * Real.pi * ‖u‖) ^ 2 * ((1 + ‖z‖) ^ 2 * |f z|)) (x₀ := t) (s := univ)
        Filter.univ_mem
        (Filter.Eventually.of_forall fun s =>
          ((hf_sm.continuous.mul (by fun_prop) |>.mul (Real.continuous_sin.comp (by fun_prop))).neg).aestronglyMeasurable)
        (hdom1.mono' ((hf_sm.continuous.mul (by fun_prop) |>.mul (Real.continuous_sin.comp (by fun_prop))).neg).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
            calc |f z| * |α z| * |Real.sin _|
                ≤ |f z| * (2 * Real.pi * ‖u‖ * (1 + ‖z‖)) * 1 := by
                  gcongr; exact hα_bd z; exact Real.abs_sin_le_one _
              _ = 2 * Real.pi * ‖u‖ * ((1 + ‖z‖) ^ 1 * |f z|) := by ring))
        ((hf_sm.continuous.mul (by fun_prop) |>.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun z s _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (α z))]
          have hα2 : α z ^ 2 ≤ (2 * Real.pi * ‖u‖ * (1 + ‖z‖)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hα_bd z) 2
          calc |f z| * α z ^ 2 * |Real.cos _|
              ≤ |f z| * (2 * Real.pi * ‖u‖ * (1 + ‖z‖)) ^ 2 * 1 := by
                gcongr; exact Real.abs_cos_le_one _
            _ = (2 * Real.pi * ‖u‖) ^ 2 * ((1 + ‖z‖) ^ 2 * |f z|) := by ring)
        hdom2
        (ae_of_all _ fun z s _ =>
          (((((hasDerivAt_id s).mul_const (α z)).const_add (β z)).sin.const_mul (f z * α z)).neg).congr_deriv (by
            dsimp only [id]; ring))
      exact hres.2
    have hc2 : Continuous γ'' :=
      continuous_of_dominated (bound := fun z => (2 * Real.pi * ‖u‖) ^ 2 * ((1 + ‖z‖) ^ 2 * |f z|))
        (fun s => (hf_sm.continuous.mul (by fun_prop) |>.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable)
        (fun s => ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (α z))]
          have hα2 : α z ^ 2 ≤ (2 * Real.pi * ‖u‖ * (1 + ‖z‖)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hα_bd z) 2
          calc |f z| * α z ^ 2 * |Real.cos _|
              ≤ |f z| * (2 * Real.pi * ‖u‖ * (1 + ‖z‖)) ^ 2 * 1 := by
                gcongr; exact Real.abs_cos_le_one _
            _ = (2 * Real.pi * ‖u‖) ^ 2 * ((1 + ‖z‖) ^ 2 * |f z|) := by ring)
        hdom2
        (ae_of_all _ fun z => by fun_prop)
    have hnn := second_deriv_nonneg_of_min hd1 hd2 hc2 (fun t => hf_FT_nn _) (by simpa [γ] using hw0)
    simpa [γ'', α, β] using hnn
  have hFTg_nonpos : ∀ q : ℤ × ℤ, q ≠ (0, 0) → FTg (dualL q) ≤ 0 := by
    intro q hq
    have h1 := hFT_d2_nn (dualL q) 1 (hf_FT_zero q hq)
    have h2 := hFT_d2_nn (dualL q) Complex.I (hf_FT_zero q hq)
    have hi1 : Integrable (fun z : ℂ => f z * (-(2 * Real.pi * (z.re * (1 : ℂ).re + z.im * (1 : ℂ).im)) ^ 2) *
        Real.cos (2 * Real.pi * (z.re * (dualL q).re + z.im * (dualL q).im))) :=
      (hf_int2.const_mul (4 * Real.pi ^ 2)).mono' (hf_sm.continuous.mul (by fun_prop) |>.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z => by
          simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_nonneg (sq_nonneg (2 * Real.pi * z.re))]
          calc |f z| * (2 * Real.pi * z.re) ^ 2 * |Real.cos _|
              ≤ |f z| * (4 * Real.pi ^ 2 * ‖z‖ ^ 2) * 1 := by
                gcongr
                · have hz : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
                  calc (2 * Real.pi * z.re) ^ 2 = 4 * Real.pi ^ 2 * z.re ^ 2 := by ring
                    _ ≤ 4 * Real.pi ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hz (by positivity)
                · exact Real.abs_cos_le_one _
            _ = 4 * Real.pi ^ 2 * (‖z‖ ^ 2 * |f z|) := by ring)
    have hi2 : Integrable (fun z : ℂ => f z * (-(2 * Real.pi * (z.re * Complex.I.re + z.im * Complex.I.im)) ^ 2) *
        Real.cos (2 * Real.pi * (z.re * (dualL q).re + z.im * (dualL q).im))) :=
      (hf_int2.const_mul (4 * Real.pi ^ 2)).mono' (hf_sm.continuous.mul (by fun_prop) |>.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z => by
          simp only [Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_nonneg (sq_nonneg (2 * Real.pi * z.im))]
          calc |f z| * (2 * Real.pi * z.im) ^ 2 * |Real.cos _|
              ≤ |f z| * (4 * Real.pi ^ 2 * ‖z‖ ^ 2) * 1 := by
                gcongr
                · have hz : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
                  calc (2 * Real.pi * z.im) ^ 2 = 4 * Real.pi ^ 2 * z.im ^ 2 := by ring
                    _ ≤ 4 * Real.pi ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hz (by positivity)
                · exact Real.abs_cos_le_one _
            _ = 4 * Real.pi ^ 2 * (‖z‖ ^ 2 * |f z|) := by ring)
    have hsum : (∫ z : ℂ, f z * (-(2 * Real.pi * (z.re * (1 : ℂ).re + z.im * (1 : ℂ).im)) ^ 2) *
          Real.cos (2 * Real.pi * (z.re * (dualL q).re + z.im * (dualL q).im))) +
        (∫ z : ℂ, f z * (-(2 * Real.pi * (z.re * Complex.I.re + z.im * Complex.I.im)) ^ 2) *
          Real.cos (2 * Real.pi * (z.re * (dualL q).re + z.im * (dualL q).im))) =
        -4 * Real.pi ^ 2 * FTg (dualL q) := by
      rw [← integral_add hi1 hi2, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [g, qnorm]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have : 0 ≤ -4 * Real.pi ^ 2 * FTg (dualL q) := by linarith
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hmom_nn : 0 ≤ ∫ z : ℂ, ‖z‖ ^ 2 * f z := by
    have hlhs : 0 ≤ ∑' p : ℤ × ℤ, g (latL p) :=
      tsum_nonneg fun p => by
        by_cases hp : p = (0, 0)
        · subst hp; simp [g, qnorm, latL]
        · dsimp only [g, qnorm]; rw [hf_lat p hp]; positivity
    have hrhs : (∑' q : ℤ × ℤ, FTg (dualL q)) ≤ FTg 0 := by
      have h1 : (∑' q : ℤ × ℤ, (FTg (dualL q) - if q = (0, 0) then FTg 0 else 0)) ≤ 0 :=
        tsum_nonpos fun q => by
          by_cases hq : q = (0, 0)
          · subst hq; simp [dualL]
          · simp only [hq, ↓reduceIte, sub_zero]; exact hFTg_nonpos q hq
      have h2 : Summable (fun q : ℤ × ℤ => if q = (0, 0) then FTg 0 else 0) :=
        (hasSum_ite_eq (0, 0) (FTg 0)).summable
      rw [hg_sumD.tsum_sub h2, tsum_ite_eq] at h1; linarith
    have hFTg0 : FTg 0 = ∫ z : ℂ, ‖z‖ ^ 2 * f z := by simp [FTg, g, qnorm]
    have hpos_b : 0 < b⁻¹ := inv_pos.mpr b_pos
    nlinarith [hg_pois]
  have hmom_bd : (∫ z : ℂ, ‖z‖ ^ 2 * |f z|) ≤ 2 * Real.pi / v ^ 2 :=
    second_moment_le hv hf_le hf_int2 hf_int2_raw hmom_nn
  have hf_abs_bd : ∃ B : ℝ, ∀ z : ℂ, |f z| ≤ B := by
    obtain ⟨C0, hC0⟩ := hf_dec 0 0
    exact ⟨C0, fun z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC0 z⟩
  refine ⟨f, hf_sm.continuous, hf_rad, hf_le, hf_lat, hf_int1, hf_int2, hmom_bd, hf_abs_bd, hlb6_eq, ?_⟩
  intro n u w L hL
  exact aux_positivity_core hf_sm hf_even hf_dec hf_int1 hf_FT_nn u w hL

