import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Gaussian mollification kernel on ℂ with variance parameter ε > 0. -/
noncomputable def gaussKernel (ε : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * ε)⁻¹ * Real.exp (-(z.re ^ 2 + z.im ^ 2) / ε)

/-- Gaussian mollification of a real-valued function on ℂ. -/
noncomputable def gaussMollify (ε : ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ w : ℂ, φ w * gaussKernel ε (z - w)

/-- Gaussian mollification of a complex-valued function on ℂ. -/
noncomputable def gaussMollifyC (ε : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (gaussMollify ε (fun w => (φ w).re) z : ℂ) +
    Complex.I * (gaussMollify ε (fun w => (φ w).im) z : ℂ)

lemma gaussKernel_pos {ε : ℝ} (hε : 0 < ε) (z : ℂ) : 0 < gaussKernel ε z := by
  unfold gaussKernel; positivity

lemma gaussKernel_cont (ε : ℝ) : Continuous (gaussKernel ε) := by
  unfold gaussKernel
  exact continuous_const.mul (Real.continuous_exp.comp
    ((((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)).neg).div_const ε))

lemma gaussKernel_eq_norm_sq (ε : ℝ) (z : ℂ) :
    gaussKernel ε z = (Real.pi * ε)⁻¹ * Real.exp (-(‖z‖ ^ 2) / ε) := by
  unfold gaussKernel; rw [norm_sq_eq_re_im]

lemma integral_gaussKernel_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ w : ℂ, gaussKernel ε w = 1 := by
  have hvp := Complex.volume_preserving_equiv_real_prod.symm
  have heq : (∫ w : ℂ, gaussKernel ε w) =
      ∫ p : ℝ × ℝ, (Real.pi * ε)⁻¹ * (Real.exp (-(p.1 ^ 2 / ε)) * Real.exp (-(p.2 ^ 2 / ε))) := by
    rw [← hvp.integral_comp']
    congr 1; funext p
    unfold gaussKernel
    rw [show -((Complex.measurableEquivRealProd.symm p).re ^ 2 +
        (Complex.measurableEquivRealProd.symm p).im ^ 2) / ε =
        -(p.1 ^ 2 / ε) + -(p.2 ^ 2 / ε) by
      change -(p.1 ^ 2 + p.2 ^ 2) / ε = _; ring, Real.exp_add]
  rw [heq, integral_const_mul]
  change (Real.pi * ε)⁻¹ * ∫ p : ℝ × ℝ, Real.exp (-(p.1 ^ 2 / ε)) * Real.exp (-(p.2 ^ 2 / ε)) ∂(volume.prod volume) = 1
  rw [integral_prod_mul (f := fun x : ℝ => Real.exp (-(x ^ 2 / ε)))
    (g := fun y : ℝ => Real.exp (-(y ^ 2 / ε)))]
  have hg : ∫ x : ℝ, Real.exp (-(x ^ 2 / ε)) = Real.sqrt (Real.pi * ε) := by
    have h := integral_gaussian (ε⁻¹)
    have hrew : (fun x : ℝ => Real.exp (-ε⁻¹ * x ^ 2)) = fun x : ℝ => Real.exp (-(x ^ 2 / ε)) := by
      funext x; congr 1; ring
    rw [hrew] at h
    rw [h, show Real.pi / ε⁻¹ = Real.pi * ε by field_simp [hε.ne']]
  rw [hg, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

lemma integrable_gaussKernel {ε : ℝ} (hε : 0 < ε) : Integrable (gaussKernel ε) volume := by
  have hvp := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hvp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have heq : (gaussKernel ε ∘ Complex.measurableEquivRealProd.symm) =
      fun p : ℝ × ℝ => (Real.pi * ε)⁻¹ * (Real.exp (-(p.1 ^ 2 / ε)) * Real.exp (-(p.2 ^ 2 / ε))) := by
    funext p; change gaussKernel ε (Complex.measurableEquivRealProd.symm p) = _
    unfold gaussKernel
    rw [show -((Complex.measurableEquivRealProd.symm p).re ^ 2 +
        (Complex.measurableEquivRealProd.symm p).im ^ 2) / ε =
        -(p.1 ^ 2 / ε) + -(p.2 ^ 2 / ε) by
      change -(p.1 ^ 2 + p.2 ^ 2) / ε = _; ring, Real.exp_add]
  have h1 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / ε))) volume := by
    have h := integrable_exp_neg_mul_sq (inv_pos.2 hε)
    convert h using 1; funext x; congr 1; ring
  rw [heq]
  exact (h1.mul_prod h1).const_mul _

lemma integral_gaussKernel_outside {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∫ w in {w : ℂ | δ ≤ ‖w‖}, gaussKernel ε w ≤ 2 * Real.exp (-(δ ^ 2 / (2 * ε))) := by
  have hbd : ∀ w ∈ {w : ℂ | δ ≤ ‖w‖},
      gaussKernel ε w ≤ Real.exp (-(δ ^ 2 / (2 * ε))) * (2 * gaussKernel (2 * ε) w) := fun w hw => by
    have hw2 : δ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hδ.le hw 2
    rw [gaussKernel_eq_norm_sq, gaussKernel_eq_norm_sq]
    have hexp : Real.exp (-(‖w‖ ^ 2) / ε) ≤ Real.exp (-(δ ^ 2 / (2 * ε))) * Real.exp (-(‖w‖ ^ 2) / (2 * ε)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have h1 : -(‖w‖ ^ 2) / ε = -(‖w‖ ^ 2 / (2 * ε)) + -(‖w‖ ^ 2 / (2 * ε)) := by ring
      have h2 : -(‖w‖ ^ 2) / (2 * ε) = -(‖w‖ ^ 2 / (2 * ε)) := by ring
      rw [h1, h2]
      have : δ ^ 2 / (2 * ε) ≤ ‖w‖ ^ 2 / (2 * ε) := div_le_div_of_nonneg_right hw2 (by positivity)
      linarith
    calc (Real.pi * ε)⁻¹ * Real.exp (-(‖w‖ ^ 2) / ε)
        ≤ (Real.pi * ε)⁻¹ * (Real.exp (-(δ ^ 2 / (2 * ε))) * Real.exp (-(‖w‖ ^ 2) / (2 * ε))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = Real.exp (-(δ ^ 2 / (2 * ε))) * (2 * ((Real.pi * (2 * ε))⁻¹ * Real.exp (-(‖w‖ ^ 2) / (2 * ε)))) := by
          field_simp [hε.ne', Real.pi_pos.ne']
  have h1 := setIntegral_mono_on (integrable_gaussKernel hε).integrableOn
    (((integrable_gaussKernel (by positivity : 0 < 2 * ε)).const_mul 2).const_mul _).integrableOn
    (isClosed_le continuous_const continuous_norm).measurableSet hbd
  have h2 : ∫ w in {w : ℂ | δ ≤ ‖w‖}, Real.exp (-(δ ^ 2 / (2 * ε))) * (2 * gaussKernel (2 * ε) w) ≤
      ∫ w : ℂ, Real.exp (-(δ ^ 2 / (2 * ε))) * (2 * gaussKernel (2 * ε) w) :=
    setIntegral_le_integral
      (((integrable_gaussKernel (by positivity : 0 < 2 * ε)).const_mul 2).const_mul _)
      (Eventually.of_forall fun w => by have := gaussKernel_pos (by positivity : 0 < 2 * ε) w; positivity)
  have hval : ∫ w : ℂ, Real.exp (-(δ ^ 2 / (2 * ε))) * (2 * gaussKernel (2 * ε) w) =
      2 * Real.exp (-(δ ^ 2 / (2 * ε))) := by
    rw [integral_const_mul, integral_const_mul, integral_gaussKernel_eq_one (by positivity : 0 < 2 * ε)]
    ring
  linarith

/-- Real inner product functional w ↦ (z ↦ z.re * w.re + z.im * w.im) as a continuous ℝ-linear map. -/
noncomputable def innerCLM (w : ℂ) : ℂ →L[ℝ] ℝ :=
  w.re • Complex.reCLM + w.im • Complex.imCLM

lemma innerCLM_apply (w z : ℂ) : innerCLM w z = z.re * w.re + z.im * w.im := by
  simp [innerCLM, mul_comm]

lemma innerCLM_norm_le (w : ℂ) : ‖innerCLM w‖ ≤ 2 * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [innerCLM_apply, Real.norm_eq_abs]
  have hr1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hi1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hr2 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hi2 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  calc |z.re * w.re + z.im * w.im|
      ≤ |z.re| * |w.re| + |z.im| * |w.im| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ ‖z‖ * ‖w‖ + ‖z‖ * ‖w‖ := by gcongr
    _ = 2 * ‖w‖ * ‖z‖ := by ring

/-- Pointwise degree-m multilinear term (a^m / m!) * ∏ i, innerCLM w (v i). -/
noncomputable def expLinearTerm (a : ℝ) (w : ℂ) (m : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℂ) ℝ :=
  (a ^ m / (m.factorial : ℝ)) •
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ m ℝ).compContinuousLinearMap (fun _ => innerCLM w)

lemma expLinearTerm_apply (a : ℝ) (w : ℂ) (m : ℕ) (v : Fin m → ℂ) :
    expLinearTerm a w m v = (a ^ m / (m.factorial : ℝ)) * ∏ i : Fin m, innerCLM w (v i) := by
  unfold expLinearTerm
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn]

private lemma prod_le_prod_fin {k : ℕ} {f g : Fin k → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : Fin k, f i ≤ ∏ i : Fin k, g i := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (ih (fun i => hf i.succ) (fun i => hfg i.succ))
      (Finset.prod_nonneg fun i _ => hf i.succ) ((hf 0).trans (hfg 0))

lemma expLinearTerm_norm_le {a R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) (m : ℕ) :
    ‖expLinearTerm a w m‖ ≤ (2 * |a| * R) ^ m / (m.factorial : ℝ) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [expLinearTerm_apply, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos m : (0 : ℝ) < m.factorial), Finset.abs_prod]
  have hprod : ∏ i : Fin m, |innerCLM w (v i)| ≤ ∏ i : Fin m, (2 * R * ‖v i‖) :=
    prod_le_prod_fin (fun i => abs_nonneg _) (fun i => by
      have h1 := (innerCLM w).le_opNorm (v i)
      rw [Real.norm_eq_abs] at h1
      have h2 := innerCLM_norm_le w
      nlinarith [norm_nonneg (v i)])
  have hsplit : ∏ i : Fin m, (2 * R * ‖v i‖) = (2 * R) ^ m * ∏ i : Fin m, ‖v i‖ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  calc |a| ^ m / (m.factorial : ℝ) * ∏ i : Fin m, |innerCLM w (v i)|
      ≤ |a| ^ m / (m.factorial : ℝ) * ((2 * R) ^ m * ∏ i : Fin m, ‖v i‖) := by
          gcongr; exact hprod.trans_eq hsplit
    _ = (2 * |a| * R) ^ m / (m.factorial : ℝ) * ∏ i : Fin m, ‖v i‖ := by
          rw [mul_pow, mul_pow]; ring

lemma expLinearTerm_cont (a : ℝ) (m : ℕ) :
    Continuous (fun w : ℂ => expLinearTerm a w m) := by
  have hprod_diff : ∀ (k : ℕ) (f g : Fin k → ℝ) (P Q : ℝ), 0 ≤ P → 0 ≤ Q →
      (∀ i, |f i| ≤ P) → (∀ i, |g i| ≤ P) → (∀ i, |f i - g i| ≤ Q) →
      |∏ i : Fin k, f i - ∏ i : Fin k, g i| ≤ (k : ℝ) * P ^ (k - 1) * Q := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ _ _; simp
    | succ n ih =>
      intro f g P Q hP hQ hf hg hfg
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hrew : f 0 * ∏ i : Fin n, f i.succ - g 0 * ∏ i : Fin n, g i.succ =
          (f 0 - g 0) * ∏ i : Fin n, f i.succ + g 0 * (∏ i : Fin n, f i.succ - ∏ i : Fin n, g i.succ) := by ring
      rw [hrew]
      have h1 : |f 0 - g 0| * |∏ i : Fin n, f i.succ| ≤ Q * P ^ n := by
        rw [Finset.abs_prod]
        have hp : ∏ i : Fin n, |f i.succ| ≤ P ^ n :=
          (prod_le_prod_fin (fun i => abs_nonneg (f i.succ)) (fun i => hf i.succ)).trans_eq (by simp)
        exact mul_le_mul (hfg 0) hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) hQ
      have h2 : |g 0| * |∏ i : Fin n, f i.succ - ∏ i : Fin n, g i.succ| ≤ P * ((n : ℝ) * P ^ (n - 1) * Q) :=
        mul_le_mul (hg 0) (ih (fun i => f i.succ) (fun i => g i.succ) P Q hP hQ
          (fun i => hf i.succ) (fun i => hg i.succ) (fun i => hfg i.succ)) (abs_nonneg _) hP
      have htri := (abs_add_le ((f 0 - g 0) * ∏ i : Fin n, f i.succ)
        (g 0 * (∏ i : Fin n, f i.succ - ∏ i : Fin n, g i.succ))).trans_eq (by rw [abs_mul, abs_mul])
      cases n with
      | zero => simp at h1 h2 htri ⊢; linarith
      | succ r =>
        have hpn : P * ((r + 1 : ℕ) * P ^ r * Q) = ((r + 1 : ℕ) : ℝ) * P ^ (r + 1) * Q := by
          rw [pow_succ]; ring
        simp only [Nat.add_sub_cancel] at h2 ⊢
        rw [hpn] at h2
        have hstep : |f 0 - g 0| * |∏ i : Fin (r + 1), f i.succ| + |g 0| * |∏ i : Fin (r + 1), f i.succ - ∏ i : Fin (r + 1), g i.succ| ≤
            Q * P ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * P ^ (r + 1) * Q := add_le_add h1 h2
        have heq : Q * P ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * P ^ (r + 1) * Q = ((r + 1 + 1 : ℕ) : ℝ) * P ^ (r + 1) * Q := by
          push_cast; ring
        exact htri.trans (hstep.trans_eq heq)
  have hlip : ∀ w₁ w₂ : ℂ, ‖expLinearTerm a w₁ m - expLinearTerm a w₂ m‖ ≤
      (|a| ^ m / (m.factorial : ℝ)) * (m : ℝ) * (2 * max ‖w₁‖ ‖w₂‖) ^ (m - 1) * (2 * ‖w₁ - w₂‖) := by
    intro w₁ w₂
    set B : ℝ := 2 * max ‖w₁‖ ‖w₂‖
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [sub_apply, expLinearTerm_apply, expLinearTerm_apply,
      ← mul_sub, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos m : (0 : ℝ) < m.factorial)]
    have hfin := hprod_diff m
      (fun i => if ‖v i‖ = 0 then 0 else innerCLM w₁ (v i) / ‖v i‖)
      (fun i => if ‖v i‖ = 0 then 0 else innerCLM w₂ (v i) / ‖v i‖)
      B (2 * ‖w₁ - w₂‖) (by positivity) (by positivity)
      (fun i => by
        split_ifs with hz
        · rw [abs_zero]; positivity
        · have hp : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
          have h1 := (innerCLM w₁).le_opNorm (v i); rw [Real.norm_eq_abs] at h1
          have h2 := innerCLM_norm_le w₁
          have h3 : ‖w₁‖ ≤ max ‖w₁‖ ‖w₂‖ := le_max_left _ _
          nlinarith)
      (fun i => by
        split_ifs with hz
        · rw [abs_zero]; positivity
        · have hp : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
          have h1 := (innerCLM w₂).le_opNorm (v i); rw [Real.norm_eq_abs] at h1
          have h2 := innerCLM_norm_le w₂
          have h3 : ‖w₂‖ ≤ max ‖w₁‖ ‖w₂‖ := le_max_right _ _
          nlinarith)
      (fun i => by
        split_ifs with hz
        · rw [sub_self, abs_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)
        · have hp : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
          have hsub : innerCLM w₁ (v i) - innerCLM w₂ (v i) = innerCLM (w₁ - w₂) (v i) := by
            simp [innerCLM_apply]; ring
          rw [hsub]
          have h1 := (innerCLM (w₁ - w₂)).le_opNorm (v i); rw [Real.norm_eq_abs] at h1
          have h2 := innerCLM_norm_le (w₁ - w₂)
          nlinarith)
    by_cases hv : ∃ i : Fin m, ‖v i‖ = 0
    · obtain ⟨i, hi⟩ := hv
      have hvi : v i = 0 := norm_eq_zero.1 hi
      have hp1 : ∏ j : Fin m, innerCLM w₁ (v j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hvi])
      have hp2 : ∏ j : Fin m, innerCLM w₂ (v j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hvi])
      have hpv : ∏ j : Fin m, ‖v j‖ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [hp1, hp2, hpv]
    · push Not at hv
      have hscale : ∀ w : ℂ, ∏ i : Fin m, innerCLM w (v i) =
          (∏ i : Fin m, (if ‖v i‖ = 0 then 0 else innerCLM w (v i) / ‖v i‖)) * ∏ i : Fin m, ‖v i‖ := fun w => by
        rw [← Finset.prod_mul_distrib]
        congr 1; funext i; rw [ite_eq_right (hv i), div_mul_cancel₀ _ (hv i)]
      rw [hscale w₁, hscale w₂, ← sub_mul, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg (v i))]
      have hprod_nn : 0 ≤ ∏ i : Fin m, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg (v i)
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hfin hprod_nn)
        (by positivity : 0 ≤ |a| ^ m / (m.factorial : ℝ))
      exact hm.trans_eq (by ring)
  rw [Metric.continuous_iff]
  intro w₀ ε hε
  set K0 : ℝ := (|a| ^ m / (m.factorial : ℝ)) * (m : ℝ) * (2 * (‖w₀‖ + 1)) ^ (m - 1) * 2
  refine ⟨min 1 (ε / (1 + K0)), by positivity, fun w hw => ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have hw1 : ‖w‖ ≤ ‖w₀‖ + 1 := by
    have := norm_sub_norm_le w w₀; linarith [lt_of_lt_of_le hw (min_le_left _ _)]
  have hmax : max ‖w‖ ‖w₀‖ ≤ ‖w₀‖ + 1 := max_le hw1 (by linarith)
  have h1 := hlip w w₀
  have h2 : (|a| ^ m / (m.factorial : ℝ)) * (m : ℝ) * (2 * max ‖w‖ ‖w₀‖) ^ (m - 1) * (2 * ‖w - w₀‖) ≤ K0 * ‖w - w₀‖ := by
    unfold K0
    have hpow : (2 * max ‖w‖ ‖w₀‖) ^ (m - 1) ≤ (2 * (‖w₀‖ + 1)) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (m - 1)
    have hfac : (|a| ^ m / (m.factorial : ℝ)) * (m : ℝ) * (2 * max ‖w‖ ‖w₀‖) ^ (m - 1) * 2 ≤
        (|a| ^ m / (m.factorial : ℝ)) * (m : ℝ) * (2 * (‖w₀‖ + 1)) ^ (m - 1) * 2 := by
      gcongr
    have := mul_le_mul_of_nonneg_right hfac (norm_nonneg (w - w₀))
    linarith
  have h3 : K0 * ‖w - w₀‖ < ε := by
    have hlt := lt_of_lt_of_le hw (min_le_right _ _)
    have hK0_nn : 0 ≤ K0 := by unfold K0; positivity
    have hmul := (lt_div_iff₀ (by linarith : 0 < 1 + K0)).1 hlt
    nlinarith [norm_nonneg (w - w₀)]
  exact lt_of_le_of_lt (h1.trans h2) h3

/-- Analyticity (hence ContDiff ℝ ⊤ = C^ω) of z ↦ ∫_{closedBall 0 R} ψ(w) exp(a * ⟨z, w⟩) dw. -/
lemma contDiff_top_integral_exp_linear {R a : ℝ} (hR : 0 ≤ R) {ψ : ℂ → ℝ} (hψ : Continuous ψ) :
    ContDiff ℝ ⊤ (fun z : ℂ =>
      ∫ w in closedBall (0 : ℂ) R, ψ w * Real.exp (a * innerCLM w z)) := by
  have han : AnalyticOnNhd ℝ (fun z : ℂ =>
      ∫ w in closedBall (0 : ℂ) R, ψ w * Real.exp (a * innerCLM w z)) Set.univ := by
    intro z₀ _
    set ψ₀ : ℂ → ℝ := fun w => ψ w * Real.exp (a * innerCLM w z₀)
    have hψ₀_c : Continuous ψ₀ := hψ.mul (Real.continuous_exp.comp
      (continuous_const.mul ((Complex.continuous_re.mul continuous_const).add
        (Complex.continuous_im.mul continuous_const))))
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hψ₀_c.continuousOn
    set M0 : ℝ := max M 0
    have hfin : volume (closedBall (0 : ℂ) R) < ⊤ := (isCompact_closedBall (0 : ℂ) R).measure_lt_top
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    set V : ℝ := volume.real (closedBall (0 : ℂ) R)
    set p : FormalMultilinearSeries ℝ ℂ ℝ := fun m =>
      ∫ w in closedBall (0 : ℂ) R, ψ₀ w • expLinearTerm a w m
    have hint_p : ∀ m : ℕ, Integrable (fun w : ℂ => ψ₀ w • expLinearTerm a w m)
        (volume.restrict (closedBall (0 : ℂ) R)) := fun m =>
      (hψ₀_c.smul (expLinearTerm_cont a m)).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)
    have hp_norm : ∀ m : ℕ, ‖p m‖ ≤ M0 * V * (2 * |a| * R) ^ m / (m.factorial : ℝ) := fun m => by
      calc ‖∫ w in closedBall (0 : ℂ) R, ψ₀ w • expLinearTerm a w m‖
          ≤ ∫ w in closedBall (0 : ℂ) R, ‖ψ₀ w • expLinearTerm a w m‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in closedBall (0 : ℂ) R, M0 * ((2 * |a| * R) ^ m / (m.factorial : ℝ)) := by
            refine setIntegral_mono_on (hint_p m).norm (integrable_const _) measurableSet_closedBall fun w hw => ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hw
            have hpw : |ψ₀ w| ≤ M0 := (show |ψ₀ w| ≤ M by simpa [Real.norm_eq_abs] using hM w hw).trans (le_max_left _ _)
            exact mul_le_mul hpw (expLinearTerm_norm_le hR hwR m) (norm_nonneg _) (le_max_right _ _)
        _ = M0 * V * (2 * |a| * R) ^ m / (m.factorial : ℝ) := by
            rw [setIntegral_const, smul_eq_mul]; unfold V; ring
    have hrad : p.radius = ⊤ := by
      refine eq_top_iff.2 (le_of_forall_lt fun r hr => ?_)
      set s : NNReal := r.toNNReal + 1
      have hsum : Summable (fun m : ℕ => M0 * V * ((2 * |a| * R * (s : ℝ)) ^ m / (m.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (2 * |a| * R * (s : ℝ))).mul_left (M0 * V)
      have hbd : ∀ m : ℕ, ‖p m‖ * (s : ℝ) ^ m ≤
          ∑' k : ℕ, M0 * V * ((2 * |a| * R * (s : ℝ)) ^ k / (k.factorial : ℝ)) := fun m => by
        calc ‖p m‖ * (s : ℝ) ^ m
            ≤ (M0 * V * (2 * |a| * R) ^ m / (m.factorial : ℝ)) * (s : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right (hp_norm m) (pow_nonneg s.coe_nonneg m)
          _ = M0 * V * ((2 * |a| * R * (s : ℝ)) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring
          _ ≤ _ := hsum.le_tsum m fun k _ => by positivity
      have hle := p.le_radius_of_bound _ hbd
      have hlt : r < (s : ENNReal) := by
        rw [← ENNReal.coe_toNNReal hr.ne]; exact ENNReal.coe_lt_coe.2 (lt_add_one _)
      exact lt_of_lt_of_le hlt hle
    have hfps : HasFPowerSeriesOnBall
        (fun z : ℂ => ∫ w in closedBall (0 : ℂ) R, ψ w * Real.exp (a * innerCLM w z)) p z₀ ⊤ := by
      refine ⟨by rw [hrad], ENNReal.zero_lt_top, fun {y} _ => ?_⟩
      have hterm_eq : ∀ m : ℕ, p m (fun _ => y) =
          ∫ w in closedBall (0 : ℂ) R, ψ₀ w * ((a * innerCLM w y) ^ m / (m.factorial : ℝ)) := fun m => by
        unfold p
        rw [ContinuousMultilinearMap.integral_apply (hint_p m)]
        congr 1; funext w
        simp only [smul_apply, smul_eq_mul, expLinearTerm_apply,
          Finset.prod_const, Finset.card_fin]
        rw [mul_pow]; ring
      have hsum_bd : Summable (fun m : ℕ =>
          ∫ w in closedBall (0 : ℂ) R, ‖ψ₀ w * ((a * innerCLM w y) ^ m / (m.factorial : ℝ))‖) := by
        refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
          (fun m => ?_) ((Real.summable_pow_div_factorial (2 * |a| * R * ‖y‖)).mul_left (M0 * V))
        calc ∫ w in closedBall (0 : ℂ) R, ‖ψ₀ w * ((a * innerCLM w y) ^ m / (m.factorial : ℝ))‖
            ≤ ∫ _ in closedBall (0 : ℂ) R, M0 * ((2 * |a| * R * ‖y‖) ^ m / (m.factorial : ℝ)) := by
              refine setIntegral_mono_on ?_ (integrable_const _) measurableSet_closedBall fun w hw => ?_
              · exact (hψ₀_c.mul (((continuous_const.mul ((Complex.continuous_re.mul continuous_const).add
                  (Complex.continuous_im.mul continuous_const))).pow m).div_const _)).norm.continuousOn.integrableOn_compact
                  (isCompact_closedBall (0 : ℂ) R)
              · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
                  abs_of_pos (by exact_mod_cast Nat.factorial_pos m : (0 : ℝ) < m.factorial)]
                have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hw
                have hpw : |ψ₀ w| ≤ M0 := (show |ψ₀ w| ≤ M by simpa [Real.norm_eq_abs] using hM w hw).trans (le_max_left _ _)
                have hin : |innerCLM w y| ≤ 2 * R * ‖y‖ := by
                  have h1 := (innerCLM w).le_opNorm y; rw [Real.norm_eq_abs] at h1
                  have h2 := innerCLM_norm_le w; nlinarith [norm_nonneg y]
                have hpow : |a * innerCLM w y| ^ m ≤ (2 * |a| * R * ‖y‖) ^ m := by
                  rw [abs_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg a]) m
                exact mul_le_mul hpw (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity) (le_max_right _ _)
          _ = M0 * V * ((2 * |a| * R * ‖y‖) ^ m / (m.factorial : ℝ)) := by
              rw [setIntegral_const, smul_eq_mul]; unfold V; ring
      have hhas := hasSum_integral_of_summable_integral_norm
        (fun m => (hψ₀_c.mul (((continuous_const.mul ((Complex.continuous_re.mul continuous_const).add
          (Complex.continuous_im.mul continuous_const))).pow m).div_const _)).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : ℂ) R))
        hsum_bd
      simp_rw [hterm_eq]
      have htsum_eq : (∫ w in closedBall (0 : ℂ) R, ψ w * Real.exp (a * innerCLM w (z₀ + y))) =
          ∫ w in closedBall (0 : ℂ) R, ∑' m : ℕ, ψ₀ w * ((a * innerCLM w y) ^ m / (m.factorial : ℝ)) := by
        refine setIntegral_congr_fun measurableSet_closedBall fun w _ => ?_
        have hlin : innerCLM w (z₀ + y) = innerCLM w z₀ + innerCLM w y := map_add (innerCLM w) z₀ y
        rw [hlin, mul_add, Real.exp_add]
        have hexp_eq : Real.exp (a * innerCLM w y) = ∑' m : ℕ, (a * innerCLM w y) ^ m / (m.factorial : ℝ) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [show ψ w * (Real.exp (a * innerCLM w z₀) * Real.exp (a * innerCLM w y)) =
            ψ₀ w * Real.exp (a * innerCLM w y) by unfold ψ₀; ring, hexp_eq, tsum_mul_left]
      exact htsum_eq.symm ▸ hhas
    exact hfps.analyticAt_of_mem (by simp)
  exact han.contDiff

lemma gaussMollify_contDiff_top {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) {φ : ℂ → ℝ}
    (hφ_c : Continuous φ) (hφ_supp : ∀ w : ℂ, R < ‖w‖ → φ w = 0) :
    ContDiff ℝ ⊤ (gaussMollify ε φ) := by
  set ψ : ℂ → ℝ := fun w => φ w * Real.exp (-(w.re ^ 2 + w.im ^ 2) / ε)
  have hψ_c : Continuous ψ := hφ_c.mul (Real.continuous_exp.comp
    ((((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)).neg).div_const ε))
  have heq : gaussMollify ε φ = fun z : ℂ =>
      (Real.pi * ε)⁻¹ * Real.exp (-(z.re ^ 2 + z.im ^ 2) / ε) *
        ∫ w in closedBall (0 : ℂ) R, ψ w * Real.exp ((2 / ε) * innerCLM w z) := by
    funext z
    unfold gaussMollify
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : ℂ) R) fun w hw => by
      have : R < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw
      rw [hφ_supp w this, zero_mul]]
    rw [← integral_const_mul]
    congr 1; funext w
    unfold gaussKernel ψ
    rw [innerCLM_apply]
    have hexp : -((z - w).re ^ 2 + (z - w).im ^ 2) / ε =
        -(z.re ^ 2 + z.im ^ 2) / ε + (-(w.re ^ 2 + w.im ^ 2) / ε + (2 / ε) * (z.re * w.re + z.im * w.im)) := by
      simp only [Complex.sub_re, Complex.sub_im]; field_simp [hε.ne']; ring
    rw [hexp, Real.exp_add, Real.exp_add]; ring
  rw [heq]
  have hpref : ContDiff ℝ ⊤ (fun z : ℂ => (Real.pi * ε)⁻¹ * Real.exp (-(z.re ^ 2 + z.im ^ 2) / ε)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      ((((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).neg).div_const ε))
  exact hpref.mul (contDiff_top_integral_exp_linear hR hψ_c)

lemma gaussMollifyC_contDiff_top {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) {φ : ℂ → ℂ}
    (hφ_c : Continuous φ) (hφ_supp : ∀ w : ℂ, R < ‖w‖ → φ w = 0) :
    ContDiff ℝ ⊤ (gaussMollifyC ε φ) := by
  unfold gaussMollifyC
  have h1 := gaussMollify_contDiff_top hε hR (Complex.continuous_re.comp hφ_c) fun w hw => by
    simp [hφ_supp w hw]
  have h2 := gaussMollify_contDiff_top hε hR (Complex.continuous_im.comp hφ_c) fun w hw => by
    simp [hφ_supp w hw]
  exact (Complex.ofRealCLM.contDiff.comp h1).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2))

lemma gaussMollify_unif_close {φ : ℂ → ℝ} {R η : ℝ} (_hR : 0 ≤ R) (hη : 0 < η)
    (hφ_c : Continuous φ) (hφ_supp : ∀ w : ℂ, R < ‖w‖ → φ w = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ z : ℂ, |gaussMollify ε φ z - φ z| ≤ η := by
  have huc : UniformContinuous φ := by
    have hcs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) R) fun w hw => by
        by_contra hn; exact hw (hφ_supp w (by simpa [mem_closedBall_zero_iff] using hn))
    exact hcs.uniformContinuous_of_continuous hφ_c
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.1 huc (η / 2) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hφ_c.continuousOn
  set M0 : ℝ := max M 1
  have hM_all : ∀ w : ℂ, |φ w| ≤ M0 := fun w => by
    by_cases hw : w ∈ closedBall (0 : ℂ) R
    · exact (show |φ w| ≤ M by simpa [Real.norm_eq_abs] using hM w hw).trans (le_max_left _ _)
    · rw [hφ_supp w (by simpa [mem_closedBall_zero_iff] using hw), abs_zero]; positivity
  set L : ℝ := max 1 (Real.log (8 * M0 / η))
  refine ⟨δ ^ 2 / (2 * L), by positivity, fun ε hε hε_lt z => ?_⟩
  have hshift : gaussMollify ε φ z = ∫ u : ℂ, φ (z - u) * gaussKernel ε u := by
    unfold gaussMollify
    have h1 := integral_sub_left_eq_self (fun w => φ w * gaussKernel ε (z - w)) volume z
    simpa [sub_sub_cancel] using h1.symm
  have hsub : gaussMollify ε φ z - φ z = ∫ u : ℂ, (φ (z - u) - φ z) * gaussKernel ε u := by
    rw [hshift]
    have hconst : φ z = ∫ u : ℂ, φ z * gaussKernel ε u := by
      rw [integral_const_mul, integral_gaussKernel_eq_one hε, mul_one]
    have hint1 : Integrable (fun u : ℂ => φ (z - u) * gaussKernel ε u) volume :=
      Integrable.mono' ((integrable_gaussKernel hε).const_mul M0)
        ((hφ_c.comp (continuous_const.sub continuous_id)).mul (gaussKernel_cont ε)).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hε u)]
          exact mul_le_mul_of_nonneg_right (hM_all _) (gaussKernel_pos hε u).le)
    have hint2 : Integrable (fun u : ℂ => φ z * gaussKernel ε u) volume :=
      (integrable_gaussKernel hε).const_mul (φ z)
    conv_lhs => rw [hconst]
    rw [← integral_sub hint1 hint2]
    congr 1; funext u; ring
  rw [hsub]
  have hint_diff : Integrable (fun u : ℂ => (φ (z - u) - φ z) * gaussKernel ε u) volume :=
    Integrable.mono' ((integrable_gaussKernel hε).const_mul (2 * M0))
      (((hφ_c.comp (continuous_const.sub continuous_id)).sub continuous_const).mul (gaussKernel_cont ε)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hε u)]
        have : |φ (z - u) - φ z| ≤ 2 * M0 :=
          (abs_sub _ _).trans (by linarith [hM_all (z - u), hM_all z])
        exact mul_le_mul_of_nonneg_right this (gaussKernel_pos hε u).le)
  have hnorm_eq : (fun u : ℂ => ‖(φ (z - u) - φ z) * gaussKernel ε u‖) =
      fun u => |φ (z - u) - φ z| * gaussKernel ε u :=
    funext fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hε u)]
  calc |∫ u : ℂ, (φ (z - u) - φ z) * gaussKernel ε u|
      ≤ ∫ u : ℂ, ‖(φ (z - u) - φ z) * gaussKernel ε u‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = ∫ u : ℂ, |φ (z - u) - φ z| * gaussKernel ε u := by rw [hnorm_eq]
    _ = (∫ u in {u : ℂ | ‖u‖ < δ}, |φ (z - u) - φ z| * gaussKernel ε u) +
        (∫ u in {u : ℂ | δ ≤ ‖u‖}, |φ (z - u) - φ z| * gaussKernel ε u) := by
          have hcompl : {u : ℂ | δ ≤ ‖u‖} = {u : ℂ | ‖u‖ < δ}ᶜ := by ext u; simp [not_lt]
          have hint_abs : Integrable (fun u : ℂ => |φ (z - u) - φ z| * gaussKernel ε u) volume := by
            rw [← hnorm_eq]; exact hint_diff.norm
          rw [hcompl, integral_add_compl (isOpen_lt continuous_norm continuous_const).measurableSet hint_abs]
    _ ≤ η / 2 + 2 * M0 * (2 * Real.exp (-(δ ^ 2 / (2 * ε)))) := by
          have hint_abs : Integrable (fun u : ℂ => |φ (z - u) - φ z| * gaussKernel ε u) volume := by
            rw [← hnorm_eq]; exact hint_diff.norm
          apply add_le_add
          · have h1 := setIntegral_mono_on hint_abs.integrableOn
              ((integrable_gaussKernel hε).const_mul (η / 2)).integrableOn
              (isOpen_lt continuous_norm continuous_const).measurableSet
              fun u hu => by
                have hd : dist (z - u) z < δ := by simpa [dist_eq_norm] using hu
                have hfd : |φ (z - u) - φ z| ≤ η / 2 := (show |φ (z - u) - φ z| < η / 2 by simpa [Real.dist_eq] using hδ hd).le
                exact mul_le_mul_of_nonneg_right hfd (gaussKernel_pos hε u).le
            have h2 := setIntegral_le_integral (s := {u : ℂ | ‖u‖ < δ})
              ((integrable_gaussKernel hε).const_mul (η / 2))
              (Eventually.of_forall fun u => mul_nonneg (by linarith) (gaussKernel_pos hε u).le)
            have hval : ∫ u : ℂ, η / 2 * gaussKernel ε u = η / 2 := by
              rw [integral_const_mul, integral_gaussKernel_eq_one hε, mul_one]
            linarith
          · have h1 := setIntegral_mono_on (s := {u : ℂ | δ ≤ ‖u‖}) hint_abs.integrableOn
              ((integrable_gaussKernel hε).const_mul (2 * M0)).integrableOn
              (isClosed_le continuous_const continuous_norm).measurableSet
              fun u _ => mul_le_mul_of_nonneg_right
                ((abs_sub _ _).trans (by linarith [hM_all (z - u), hM_all z])) (gaussKernel_pos hε u).le
            rw [integral_const_mul] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (integral_gaussKernel_outside hε hδ_pos) (by positivity))
    _ ≤ η := by
          have hlog : Real.log (8 * M0 / η) ≤ δ ^ 2 / (2 * ε) := by
            have h1 : L < δ ^ 2 / (2 * ε) := by
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).1 hε_lt
              rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]; linarith
            exact (le_max_right _ _).trans h1.le
          have hexp : Real.exp (-(δ ^ 2 / (2 * ε))) ≤ η / (8 * M0) := by
            have h1 := Real.exp_le_exp.2 (neg_le_neg hlog)
            have hM0_pos : 0 < M0 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right M 1)
            have h2 : Real.exp (-Real.log (8 * M0 / η)) = η / (8 * M0) := by
              rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hη), inv_div]
            linarith
          have hprod : 2 * M0 * (2 * Real.exp (-(δ ^ 2 / (2 * ε)))) ≤ η / 2 := by
            have hM0_ne : M0 ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right M 1)).ne'
            calc 2 * M0 * (2 * Real.exp (-(δ ^ 2 / (2 * ε))))
                ≤ 2 * M0 * (2 * (η / (8 * M0))) := by gcongr
              _ = η / 2 := by field_simp [hM0_ne]; ring
          linarith

lemma gaussMollify_dx {ε R : ℝ} (hε : 0 < ε) (_hR : 0 ≤ R) {φ : ℂ → ℝ}
    (hφ_d : ContDiff ℝ 1 φ) (hφ_supp : ∀ w : ℂ, R < ‖w‖ → φ w = 0) (z : ℂ) :
    dx (gaussMollify ε φ) z = gaussMollify ε (dx φ) z := by
  have hshift : (fun t : ℝ => gaussMollify ε φ (z + (t : ℂ))) =
      fun t : ℝ => ∫ u : ℂ, φ (z + (t : ℂ) - u) * gaussKernel ε u := by
    funext t; unfold gaussMollify
    have h1 := integral_sub_left_eq_self (fun w => φ w * gaussKernel ε (z + (t : ℂ) - w)) volume (z + (t : ℂ))
    simpa [sub_sub_cancel] using h1.symm
  have hshift_dx : gaussMollify ε (dx φ) z = ∫ u : ℂ, dx φ (z - u) * gaussKernel ε u := by
    unfold gaussMollify
    have h1 := integral_sub_left_eq_self (fun w => dx φ w * gaussKernel ε (z - w)) volume z
    simpa [sub_sub_cancel] using h1.symm
  have hdx_c : Continuous (dx φ) := by
    rw [show dx φ = fun w => (fderiv ℝ φ w) 1 from funext fun w =>
      dx_eq_fderiv ((hφ_d.differentiable (by norm_num)).differentiableAt)]
    exact (hφ_d.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn hdx_c.continuousOn
  set M0 : ℝ := max M 0
  have hdx_all : ∀ w : ℂ, |dx φ w| ≤ M0 := fun w => by
    by_cases hw : w ∈ closedBall (0 : ℂ) (R + 1)
    · exact (show |dx φ w| ≤ M by simpa [Real.norm_eq_abs] using hM w hw).trans (le_max_left _ _)
    · have hgt : R + 1 < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw
      have h0 : dx φ w = 0 := by
        unfold dx
        have heq : (fun t : ℝ => φ (w + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
          apply hφ_supp
          have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
          have := norm_sub_norm_le w (-(t : ℂ))
          simp only [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
          linarith
        rw [heq.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact le_max_right _ _
  obtain ⟨Mφ, hMφ_b⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hφ_d.continuous.continuousOn
  set Mφ0 : ℝ := max Mφ 0
  have hMφ : ∀ w : ℂ, |φ w| ≤ Mφ0 := fun w => by
    by_cases hw : w ∈ closedBall (0 : ℂ) R
    · exact (show |φ w| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ_b w hw).trans (le_max_left _ _)
    · rw [hφ_supp w (by simpa [mem_closedBall_zero_iff] using hw), abs_zero]; exact le_max_right _ _
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball (0 : ℝ) 1) (ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    (F := fun (t : ℝ) (u : ℂ) => φ (z + (t : ℂ) - u) * gaussKernel ε u)
    (F' := fun (t : ℝ) (u : ℂ) => dx φ (z + (t : ℂ) - u) * gaussKernel ε u)
    (bound := fun u : ℂ => M0 * gaussKernel ε u)
    (Eventually.of_forall fun t : ℝ =>
      ((hφ_d.continuous.comp (continuous_const.sub continuous_id)).mul
        (gaussKernel_cont ε)).aestronglyMeasurable)
    (Integrable.mono' ((integrable_gaussKernel hε).const_mul Mφ0)
      ((hφ_d.continuous.comp (continuous_const.sub continuous_id)).mul (gaussKernel_cont ε)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hε u)]
        exact mul_le_mul_of_nonneg_right (hMφ _) (gaussKernel_pos hε u).le))
    ((hdx_c.comp (continuous_const.sub continuous_id)).mul (gaussKernel_cont ε)).aestronglyMeasurable
    (Eventually.of_forall fun u (t : ℝ) _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hε u)]
      exact mul_le_mul_of_nonneg_right (hdx_all _) (gaussKernel_pos hε u).le)
    ((integrable_gaussKernel hε).const_mul M0)
    (Eventually.of_forall fun u (t : ℝ) _ => by
      have hlin : HasDerivAt (fun s : ℝ => z + (s : ℂ) - u) 1 t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_add z).sub_const u
      have hφat := (hφ_d.differentiable (by norm_num)).differentiableAt (x := z + (t : ℂ) - u)
      have hcomp := hφat.hasFDerivAt.comp_hasDerivAt t hlin
      rw [← dx_eq_fderiv hφat] at hcomp
      exact hcomp.mul_const (gaussKernel ε u))
  change deriv (fun t : ℝ => gaussMollify ε φ (z + (t : ℂ))) 0 = gaussMollify ε (dx φ) z
  rw [hshift, hshift_dx]
  simpa using hres.2.deriv

lemma gaussMollify_dy {ε R : ℝ} (hε : 0 < ε) (_hR : 0 ≤ R) {φ : ℂ → ℝ}
    (hφ_d : ContDiff ℝ 1 φ) (hφ_supp : ∀ w : ℂ, R < ‖w‖ → φ w = 0) (z : ℂ) :
    dy (gaussMollify ε φ) z = gaussMollify ε (dy φ) z := by
  have hshift : (fun t : ℝ => gaussMollify ε φ (z + Complex.I * (t : ℂ))) =
      fun t : ℝ => ∫ u : ℂ, φ (z + Complex.I * (t : ℂ) - u) * gaussKernel ε u := by
    funext t; unfold gaussMollify
    have h1 := integral_sub_left_eq_self (fun w => φ w * gaussKernel ε (z + Complex.I * (t : ℂ) - w))
      volume (z + Complex.I * (t : ℂ))
    simpa [sub_sub_cancel] using h1.symm
  have hshift_dy : gaussMollify ε (dy φ) z = ∫ u : ℂ, dy φ (z - u) * gaussKernel ε u := by
    unfold gaussMollify
    have h1 := integral_sub_left_eq_self (fun w => dy φ w * gaussKernel ε (z - w)) volume z
    simpa [sub_sub_cancel] using h1.symm
  have hdy_c : Continuous (dy φ) := by
    rw [show dy φ = fun w => (fderiv ℝ φ w) Complex.I from funext fun w =>
      dy_eq_fderiv ((hφ_d.differentiable (by norm_num)).differentiableAt)]
    exact (hφ_d.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn hdy_c.continuousOn
  set M0 : ℝ := max M 0
  have hdy_all : ∀ w : ℂ, |dy φ w| ≤ M0 := fun w => by
    by_cases hw : w ∈ closedBall (0 : ℂ) (R + 1)
    · exact (show |dy φ w| ≤ M by simpa [Real.norm_eq_abs] using hM w hw).trans (le_max_left _ _)
    · have hgt : R + 1 < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw
      have h0 : dy φ w = 0 := by
        unfold dy
        have heq : (fun t : ℝ => φ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
          apply hφ_supp
          have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
          have := norm_sub_norm_le w (-(Complex.I * (t : ℂ)))
          simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs] at this
          linarith
        rw [heq.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact le_max_right _ _
  obtain ⟨Mφ, hMφ_b⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hφ_d.continuous.continuousOn
  set Mφ0 : ℝ := max Mφ 0
  have hMφ : ∀ w : ℂ, |φ w| ≤ Mφ0 := fun w => by
    by_cases hw : w ∈ closedBall (0 : ℂ) R
    · exact (show |φ w| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ_b w hw).trans (le_max_left _ _)
    · rw [hφ_supp w (by simpa [mem_closedBall_zero_iff] using hw), abs_zero]; exact le_max_right _ _
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball (0 : ℝ) 1) (ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    (F := fun (t : ℝ) (u : ℂ) => φ (z + Complex.I * (t : ℂ) - u) * gaussKernel ε u)
    (F' := fun (t : ℝ) (u : ℂ) => dy φ (z + Complex.I * (t : ℂ) - u) * gaussKernel ε u)
    (bound := fun u : ℂ => M0 * gaussKernel ε u)
    (Eventually.of_forall fun t : ℝ =>
      ((hφ_d.continuous.comp (continuous_const.sub continuous_id)).mul
        (gaussKernel_cont ε)).aestronglyMeasurable)
    (Integrable.mono' ((integrable_gaussKernel hε).const_mul Mφ0)
      ((hφ_d.continuous.comp (continuous_const.sub continuous_id)).mul (gaussKernel_cont ε)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hε u)]
        exact mul_le_mul_of_nonneg_right (hMφ _) (gaussKernel_pos hε u).le))
    ((hdy_c.comp (continuous_const.sub continuous_id)).mul (gaussKernel_cont ε)).aestronglyMeasurable
    (Eventually.of_forall fun u (t : ℝ) _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos hε u)]
      exact mul_le_mul_of_nonneg_right (hdy_all _) (gaussKernel_pos hε u).le)
    ((integrable_gaussKernel hε).const_mul M0)
    (Eventually.of_forall fun u (t : ℝ) _ => by
      have hlin : HasDerivAt (fun s : ℝ => z + Complex.I * (s : ℂ) - u) Complex.I t := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).const_add z).sub_const u
      have hφat := (hφ_d.differentiable (by norm_num)).differentiableAt (x := z + Complex.I * (t : ℂ) - u)
      have hcomp := hφat.hasFDerivAt.comp_hasDerivAt t hlin
      rw [← dy_eq_fderiv hφat] at hcomp
      exact hcomp.mul_const (gaussKernel ε u))
  change deriv (fun t : ℝ => gaussMollify ε φ (z + Complex.I * (t : ℂ))) 0 = gaussMollify ε (dy φ) z
  rw [hshift, hshift_dy]
  simpa using hres.2.deriv

lemma gaussMollify_c1_approx {φ : ℂ → ℝ} {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hφ_d : ContDiff ℝ 1 φ) (hφ_supp : ∀ w : ℂ, R < ‖w‖ → φ w = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ z : ℂ, |gaussMollify ε φ z - φ z| ≤ η ∧
        |dx (gaussMollify ε φ) z - dx φ z| ≤ η ∧
        |dy (gaussMollify ε φ) z - dy φ z| ≤ η := by
  have hdx_c : Continuous (dx φ) := by
    rw [show dx φ = fun w => (fderiv ℝ φ w) 1 from funext fun w =>
      dx_eq_fderiv ((hφ_d.differentiable (by norm_num)).differentiableAt)]
    exact (hφ_d.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdy_c : Continuous (dy φ) := by
    rw [show dy φ = fun w => (fderiv ℝ φ w) Complex.I from funext fun w =>
      dy_eq_fderiv ((hφ_d.differentiable (by norm_num)).differentiableAt)]
    exact (hφ_d.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdx_supp : ∀ w : ℂ, R + 1 < ‖w‖ → dx φ w = 0 := fun w hw => by
    unfold dx
    have heq : (fun t : ℝ => φ (w + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
      apply hφ_supp
      have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
      have := norm_sub_norm_le w (-(t : ℂ))
      simp only [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    rw [heq.deriv_eq, deriv_const]
  have hdy_supp : ∀ w : ℂ, R + 1 < ‖w‖ → dy φ w = 0 := fun w hw => by
    unfold dy
    have heq : (fun t : ℝ => φ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
      apply hφ_supp
      have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
      have := norm_sub_norm_le w (-(Complex.I * (t : ℂ)))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    rw [heq.deriv_eq, deriv_const]
  obtain ⟨ε₁, hε₁, h1⟩ := gaussMollify_unif_close hR hη hφ_d.continuous hφ_supp
  obtain ⟨ε₂, hε₂, h2⟩ := gaussMollify_unif_close (by linarith) hη hdx_c hdx_supp
  obtain ⟨ε₃, hε₃, h3⟩ := gaussMollify_unif_close (by linarith) hη hdy_c hdy_supp
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun ε hε hlt z => ?_⟩
  refine ⟨h1 ε hε (lt_of_lt_of_le hlt (min_le_left _ _)) z, ?_, ?_⟩
  · rw [gaussMollify_dx hε hR hφ_d hφ_supp z]
    exact h2 ε hε (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))) z
  · rw [gaussMollify_dy hε hR hφ_d hφ_supp z]
    exact h3 ε hε (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))) z

end SingleWellRefute
