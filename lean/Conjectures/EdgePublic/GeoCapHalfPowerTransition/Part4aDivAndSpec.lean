import Mathlib

open scoped InnerProductSpace Topology ContDiff BigOperators
open MeasureTheory Set Filter

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Amb (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private lemma ed_single_apply {d : ℕ} (i j : Fin d) (a : ℝ) :
    (EuclideanSpace.single i a : Ed d) j = if j = i then a else 0 := by simp

private lemma ed_proj_apply {d : ℕ} (i : Fin d) (x : Ed d) :
    (EuclideanSpace.proj i : Ed d →L[ℝ] ℝ) x = x i := rfl

private lemma iteratedFDeriv_zero_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun _ : E => (0 : F)) x = 0 := by
  cases n with
  | zero => ext; simp
  | succ n =>
    exact congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero n) (0 : F)) x

/-! ## Section 2: Explicit 1D-Inductive Divergence Right-Inverse on Flat Boxes -/

noncomputable def eucDiv (d : ℕ) (v : Ed d → Ed d) (x : Ed d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => v y i) x (EuclideanSpace.single i (1 : ℝ))

private noncomputable def stdBumpRaw : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma stdBumpRaw_integral_pos : 0 < ∫ t : ℝ, stdBumpRaw t := by
  have hint : Integrable (fun t : ℝ => stdBumpRaw t) :=
    stdBumpRaw.continuous.integrable_of_hasCompactSupport stdBumpRaw.hasCompactSupport
  have hle : ∫ t in Set.Icc (-(1 / 4) : ℝ) (1 / 4), (1 : ℝ) ≤ ∫ t : ℝ, stdBumpRaw t := by
    calc ∫ t in Set.Icc (-(1 / 4) : ℝ) (1 / 4), (1 : ℝ)
        = ∫ t in Set.Icc (-(1 / 4) : ℝ) (1 / 4), stdBumpRaw t := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          symm; apply stdBumpRaw.one_of_mem_closedBall
          simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, stdBumpRaw]
          exact abs_le.mpr ht
      _ ≤ ∫ t : ℝ, stdBumpRaw t :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ => stdBumpRaw.nonneg)
  have hvol : ∫ t in Set.Icc (-(1 / 4) : ℝ) (1 / 4), (1 : ℝ) = 1 / 2 := by
    simp only [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num : (-(1 / 4) : ℝ) ≤ 1 / 4)]
    norm_num
  linarith

private noncomputable def stdBump1D (t : ℝ) : ℝ :=
  (∫ s : ℝ, stdBumpRaw s)⁻¹ * stdBumpRaw t

private lemma stdBump1D_contDiff : ContDiff ℝ ∞ stdBump1D :=
  contDiff_const.mul stdBumpRaw.contDiff

private lemma stdBump1D_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : stdBump1D t = 0 := by
  have h0 : stdBumpRaw t = 0 := by
    by_contra hne
    have hmem : t ∈ Function.support stdBumpRaw := hne
    rw [stdBumpRaw.support_eq] at hmem
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, stdBumpRaw] at hmem
    linarith
  simp [stdBump1D, h0]

private lemma stdBump1D_intervalIntegral_eq_one : ∫ t in (-1 : ℝ)..1, stdBump1D t = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [stdBump1D, integral_const_mul]
    exact inv_mul_cancel₀ stdBumpRaw_integral_pos.ne'
  · intro t ht
    apply stdBump1D_eq_zero_of_abs_ge
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

private lemma stdBump1D_deriv_bound (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ j ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ j stdBump1D t‖ ≤ M := by
  have hbdd : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ j stdBump1D t‖ ≤ Cj := by
    intro j
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, by norm_num⟩ (stdBump1D_contDiff.continuous_iteratedFDeriv (by simp)).norm.continuousOn
    refine ⟨‖iteratedFDeriv ℝ j stdBump1D t₀‖, norm_nonneg _, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · exact ht₀ ht
    · have hgt : 1 / 2 < |t| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hopen : IsOpen {s : ℝ | (1 / 2 : ℝ) < |s|} := isOpen_lt continuous_const continuous_abs
      have hev : stdBump1D =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hgt] with s hs
        exact stdBump1D_eq_zero_of_abs_ge (le_of_lt hs)
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_const, norm_zero]
      exact norm_nonneg _
  choose C hC_nonneg hC using hbdd
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), C j, by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), C j := Finset.sum_nonneg fun j _ => hC_nonneg j
    linarith, fun j hj t => ?_⟩
  have hle : C j ≤ ∑ i ∈ Finset.range (k + 1), C i :=
    Finset.single_le_sum (fun i _ => hC_nonneg i) (Finset.mem_range.mpr (by omega))
  linarith [hC j t]

private lemma iteratedFDeriv_intervalIntegral_of_uniform_bound
    {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {F : H → ℝ → E}
    (hF : ∀ t ∈ Set.Ioc a b, ContDiff ℝ ∞ (fun x => F x t))
    (hcont : ∀ (i : ℕ) (x : H), ContinuousOn (fun t => iteratedFDeriv ℝ i (fun y => F y t) x) (Set.Ioc a b))
    {M : ℕ → ℝ} (hM : ∀ (i : ℕ) (x : H), ∀ t ∈ Set.Ioc a b,
      ‖iteratedFDeriv ℝ i (fun y => F y t) x‖ ≤ M i) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, F x t) ∧
      ∀ (i : ℕ) (x : H),
        ‖iteratedFDeriv ℝ i (fun y => ∫ t in a..b, F y t) x‖ ≤ (b - a) * M i := by
  have h_eq : (fun x => ∫ t in a..b, F x t) = fun x => ∫ t in Set.Ioc a b, F x t :=
    funext fun x => intervalIntegral.integral_of_le hab
  rw [h_eq]
  have htaylor : HasFTaylorSeriesUpToOn (∞ : WithTop ℕ∞)
      (fun x => ∫ t in Set.Ioc a b, F x t)
      (fun x i => ∫ t in Set.Ioc a b, iteratedFDeriv ℝ i (fun y => F y t) x) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume.restrict (Set.Ioc a b))
      (bound := fun i _ => M i) isOpen_univ
      (fun x _ i _ => (hcont i x).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x _ i _ => hM i x t ht)
      (fun _ _ => integrableOn_const (by simp [Real.volume_Ioc]))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        have hts := (contDiffOn_univ.mpr (hF t ht)).ftaylorSeriesWithin uniqueDiffOn_univ
        rw [ftaylorSeriesWithin_univ] at hts; exact hts)
  refine ⟨contDiffOn_univ.mp htaylor.contDiffOn, fun i x => ?_⟩
  have hderiv : iteratedFDeriv ℝ i (fun y => ∫ t in Set.Ioc a b, F y t) x =
      ∫ t in Set.Ioc a b, iteratedFDeriv ℝ i (fun y => F y t) x := by
    rw [← iteratedFDerivWithin_univ]
    exact (htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_univ
      (mem_univ x)).symm
  rw [hderiv]
  simpa [Real.volume_real_Ioc_of_le hab, mul_comm] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc a b) (C := M i)
      (by simp [Real.volume_Ioc]) (fun t ht => hM i x t ht)

private noncomputable def headProj (d : ℕ) : Ed (d + 1) →L[ℝ] ℝ := EuclideanSpace.proj 0

private noncomputable def tailProj (d : ℕ) : Ed (d + 1) →L[ℝ] Ed d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin d => x i.succ)
      map_add' := fun _ _ => by ext i; simp
      map_smul' := fun _ _ => by ext i; simp }

private lemma tailProj_apply (d : ℕ) (x : Ed (d + 1)) (i : Fin d) :
    tailProj d x i = x i.succ := rfl

private lemma opNorm_tailProj_le (d : ℕ) : ‖tailProj d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖tailProj d x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg (tailProj d x), norm_nonneg x]

private lemma opNorm_headProj_le (d : ℕ) : ‖headProj d‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact PiLp.norm_apply_le x 0

private noncomputable def tailEmbed (d : ℕ) : Ed d →ₗᵢ[ℝ] Ed (d + 1) where
  toFun := fun x' => WithLp.toLp 2 (Fin.cons 0 x')
  map_add' := fun _ _ => by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' := fun _ _ => by ext i; refine Fin.cases ?_ ?_ i <;> simp
  norm_map' := fun x => by
    change ‖(WithLp.toLp 2 (Fin.cons (0 : ℝ) x) : Ed (d + 1))‖ = ‖x‖
    have hsq : ‖(WithLp.toLp 2 (Fin.cons (0 : ℝ) x) : Ed (d + 1))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (0 : ℝ) x) : Ed (d + 1)), norm_nonneg x]

private noncomputable def consVec (d : ℕ) (t : ℝ) (x' : Ed d) : Ed (d + 1) :=
  WithLp.toLp 2 (Fin.cons t x')

private lemma consVec_eq_smul_add (d : ℕ) (t : ℝ) (x' : Ed d) :
    consVec d t x' = t • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) + tailEmbed d x' := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [consVec, tailEmbed]

private lemma consVec_head_tail (d : ℕ) (x : Ed (d + 1)) :
    consVec d (x 0) (tailProj d x) = x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [consVec, tailProj_apply]

private lemma integral_ed_succ_eq_fubini {d : ℕ} {f : Ed (d + 1) → ℝ} (hf : Integrable f) :
    ∫ x : Ed (d + 1), f x = ∫ x' : Ed d, ∫ t : ℝ, f (consVec d t x') := by
  let e1 : Ed (d + 1) ≃ᵐ (Fin (d + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  let e2 : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e3 : (Fin d → ℝ) ≃ᵐ Ed d := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let e : Ed (d + 1) ≃ᵐ ℝ × Ed d := (e1.trans e2).trans ((MeasurableEquiv.refl ℝ).prodCongr e3)
  have hmp : MeasurePreserving e volume volume :=
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin d))).comp
      ((volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).comp
        (PiLp.volume_preserving_toLp (Fin (d + 1))).symm)
  have hinv : ∀ p : ℝ × Ed d, e.symm p = consVec d p.1 p.2 := by
    rintro ⟨t, x'⟩; ext i
    refine Fin.cases ?_ ?_ i
    · change (Fin.cons t (WithLp.ofLp x') : Fin (d + 1) → ℝ) 0 = _; rfl
    · intro j; change (Fin.cons t (WithLp.ofLp x') : Fin (d + 1) → ℝ) j.succ = _; rfl
  have hint_prod : Integrable (fun p : ℝ × Ed d => f (consVec d p.1 p.2)) := by
    simpa [Function.comp_def, hinv] using
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  calc ∫ x : Ed (d + 1), f x = ∫ p : ℝ × Ed d, f (e.symm p) := (hmp.symm.integral_comp' f).symm
    _ = ∫ p : ℝ × Ed d, f (consVec d p.1 p.2) := by simp_rw [hinv]
    _ = ∫ x' : Ed d, ∫ t : ℝ, f (consVec d t x') := integral_prod_symm _ hint_prod

private lemma integral_ed_one_eq {f : Ed 1 → ℝ} :
    ∫ x : Ed 1, f x = ∫ t : ℝ, f (WithLp.toLp 2 (fun _ : Fin 1 => t)) := by
  let e1 : Ed 1 ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
  let e : Ed 1 ≃ᵐ ℝ := e1.trans (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))
  have hmp1 : MeasurePreserving e1 volume volume := (PiLp.volume_preserving_toLp (Fin 1)).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp hmp1
  have hinv : ∀ t : ℝ, e.symm t = WithLp.toLp 2 (fun _ : Fin 1 => t) := fun t => by
    ext i; simp [e, e1, Fin.eq_zero i]
  calc ∫ x : Ed 1, f x = ∫ t : ℝ, f (e.symm t) := (hmp.symm.integral_comp' f).symm
    _ = ∫ t : ℝ, f (WithLp.toLp 2 (fun _ : Fin 1 => t)) := by simp_rw [hinv]

private lemma norm_iteratedFDeriv_comp_clm_le_one
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E₁ →L[ℝ] E₂} (hL : ‖L‖ ≤ 1) {f : E₂ → F} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E₁) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _ : Fin j, ‖L‖ ≤ 1 := by
    calc ∏ _ : Fin j, ‖L‖ = ‖L‖ ^ j := by simp
      _ ≤ 1 ^ j := pow_le_pow_left₀ (norm_nonneg _) hL j
      _ = 1 := one_pow j
  calc ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _ : Fin j, ‖L‖
      ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j f (L x)‖ := mul_one _

private lemma norm_iteratedFDeriv_smul_le_pow {d k : ℕ}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F1 : Ed d → ℝ} {F2 : Ed d → E'}
    (hF1 : ContDiff ℝ ∞ F1) (hF2 : ContDiff ℝ ∞ F2)
    {M1 M2 : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (h1 : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j F1 x‖ ≤ M1)
    (h2 : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j F2 x‖ ≤ M2)
    (j : ℕ) (hj : j ≤ k) (x : Ed d) :
    ‖iteratedFDeriv ℝ j (fun y => F1 y • F2 y) x‖ ≤ (2 ^ k : ℝ) * M1 * M2 := by
  refine (norm_iteratedFDeriv_smul_le hF1 hF2 x (n := j) (by simp)).trans ?_
  calc ∑ m ∈ Finset.range (j + 1),
        (j.choose m : ℝ) * ‖iteratedFDeriv ℝ m F1 x‖ * ‖iteratedFDeriv ℝ (j - m) F2 x‖
      ≤ ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * M1 * M2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h1 m (by omega) x) (Nat.cast_nonneg _))
          (h2 (j - m) (by omega) x) (norm_nonneg _) (by positivity)
    _ = (∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ)) * (M1 * M2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (2 ^ j : ℝ) * (M1 * M2) := by
        rw [show (∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ)) = (2 ^ j : ℝ) by
          exact_mod_cast Nat.sum_range_choose j]
    _ ≤ (2 ^ k : ℝ) * (M1 * M2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = (2 ^ k : ℝ) * M1 * M2 := by ring

private lemma exists_uniform_iteratedFDeriv_bound_of_box_supp {d : ℕ} {f : Ed d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hsupp : ∀ x : Ed d, (∃ i : Fin d, 1 ≤ |x i|) → f x = 0) :
    ∀ i : ℕ, ∃ Mi : ℝ, ∀ x : Ed d, ‖iteratedFDeriv ℝ i f x‖ ≤ Mi := by
  intro i
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Ed d) (Real.sqrt (d : ℝ) + 2)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (hf.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  refine ⟨max (‖iteratedFDeriv ℝ i f x₀‖) 0, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Ed d) (Real.sqrt (d : ℝ) + 2)
  · exact (hx₀ hx).trans (le_max_left _ _)
  · have hex : ∃ idx : Fin d, 1 < |x idx| := by
      by_contra hno; push Not at hno
      have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ idx : Fin d, ‖x idx‖ ^ 2 ≤ ∑ _idx : Fin d, (1 : ℝ) :=
              Finset.sum_le_sum fun idx _ => by
                rw [Real.norm_eq_abs]; nlinarith [hno idx, abs_nonneg (x idx)]
          _ = (d : ℝ) := by simp
      have hle : ‖x‖ ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hsq
      apply hx; simp only [Metric.mem_closedBall, dist_zero_right]; linarith
    rcases hex with ⟨idx, hidx⟩
    have hopen : IsOpen {y : Ed d | (1 : ℝ) < |y idx|} :=
      isOpen_lt continuous_const (EuclideanSpace.proj idx : Ed d →L[ℝ] ℝ).continuous.abs
    have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hidx] with y hy
      exact hsupp y ⟨idx, le_of_lt hy⟩
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero_const, norm_zero]
    exact le_max_right _ _

private lemma antideriv0_box {d1 k : ℕ} {M : ℝ} (hM : 0 ≤ M) {g : Ed (d1 + 1) → ℝ}
    (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : ∀ x : Ed (d1 + 1), (∃ i : Fin (d1 + 1), 1 ≤ |x i|) → g x = 0)
    (hg_line : ∀ x' : Ed d1, ∫ t in (-1 : ℝ)..1, g (consVec d1 t x') = 0)
    (hg_bd : ∀ j ≤ k, ∀ x : Ed (d1 + 1), ‖iteratedFDeriv ℝ j g x‖ ≤ M) :
    let v0 : Ed (d1 + 1) → ℝ := fun x =>
      ∫ t in (-1 : ℝ)..(x 0), g (consVec d1 t (tailProj d1 x))
    ContDiff ℝ ∞ v0 ∧
      (∀ x : Ed (d1 + 1), (∃ i : Fin (d1 + 1), 1 ≤ |x i|) → v0 x = 0) ∧
      (∀ x : Ed (d1 + 1), fderiv ℝ v0 x (EuclideanSpace.single 0 (1 : ℝ)) = g x) ∧
      (∀ j ≤ k, ∀ x : Ed (d1 + 1), ‖iteratedFDeriv ℝ j v0 x‖ ≤ 4 * M) := by
  intro v0
  let e0 : Ed (d1 + 1) := EuclideanSpace.single (0 : Fin (d1 + 1)) (1 : ℝ)
  let gTrans : Ed (d1 + 1) → ℝ := fun x => ∫ u in (-4 : ℝ)..0, g (x + u • e0)
  have hcont_gline : ∀ x : Ed (d1 + 1), Continuous (fun t : ℝ => g (consVec d1 t (tailProj d1 x))) := by
    intro x
    have : (fun t : ℝ => g (consVec d1 t (tailProj d1 x))) =
        fun t => g (t • e0 + tailEmbed d1 (tailProj d1 x)) :=
      funext fun t => congrArg g (consVec_eq_smul_add d1 t (tailProj d1 x))
    rw [this]
    exact hg_cd.continuous.comp ((continuous_id.smul continuous_const).add continuous_const)
  have hv0_eq_trans : ∀ x : Ed (d1 + 1), |x 0| < 2 → v0 x = gTrans x := by
    intro x hx
    have hcomp : gTrans x = ∫ t in (x 0 - 4 : ℝ)..(x 0), g (consVec d1 t (tailProj d1 x)) := by
      have harg : ∀ u : ℝ, x + u • e0 = consVec d1 (x 0 + u) (tailProj d1 x) := fun u => by
        ext i; refine Fin.cases ?_ ?_ i
        · simp [e0, consVec]
        · intro j; simp [e0, consVec, tailProj_apply]
      dsimp only [gTrans]; simp_rw [harg]
      simpa [sub_eq_add_neg] using intervalIntegral.integral_comp_add_left
        (f := fun t => g (consVec d1 t (tailProj d1 x))) (x 0) (a := (-4 : ℝ)) (b := 0)
    rw [hcomp]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := x 0 - 4) (b := -1) (c := x 0)
      ((hcont_gline x).intervalIntegrable _ _) ((hcont_gline x).intervalIntegrable _ _)).symm
    have hzero : ∫ t in (x 0 - 4 : ℝ)..(-1), g (consVec d1 t (tailProj d1 x)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [(abs_lt.mp hx).2])]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg_supp _ ⟨0, ?_⟩
      change 1 ≤ |t|; rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    dsimp only [v0]; rw [hsplit, hzero, zero_add]
  have hv0_supp_head : ∀ x : Ed (d1 + 1), 1 ≤ |x 0| → v0 x = 0 := by
    intro x hx; dsimp only [v0]
    rcases le_or_gt (x 0) (-1) with hle | hgt
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle]
      have h0 : ∫ t in Set.Ioc (x 0) (-1 : ℝ), g (consVec d1 t (tailProj d1 x)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg_supp _ ⟨0, ?_⟩
        change 1 ≤ |t|; rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
      rw [h0, neg_zero]
    · have hge : 1 ≤ x 0 := by rcases le_abs.mp hx with h1 | h2 <;> linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := (1 : ℝ))
        ((hcont_gline x).intervalIntegrable _ _) ((hcont_gline x).intervalIntegrable _ _),
        hg_line (tailProj d1 x), zero_add, intervalIntegral.integral_of_le hge]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg_supp _ ⟨0, ?_⟩
      change 1 ≤ |t|; rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
  choose Mg hMg using exists_uniform_iteratedFDeriv_bound_of_box_supp hg_cd hg_supp
  let Mg_eff : ℕ → ℝ := fun i => if i ≤ k then M else Mg i
  have hgTrans := iteratedFDeriv_intervalIntegral_of_uniform_bound
    (a := (-4 : ℝ)) (b := 0) (by norm_num) (F := fun x u => g (x + u • e0))
    (fun u _ => hg_cd.comp (contDiff_id.add contDiff_const))
    (fun i x => by
      have h1 : (fun u : ℝ => iteratedFDeriv ℝ i (fun y => g (y + u • e0)) x) =
          fun u : ℝ => iteratedFDeriv ℝ i g (x + u • e0) :=
        funext fun u => iteratedFDeriv_comp_add_right i (u • e0) x
      rw [h1]
      exact ((hg_cd.continuous_iteratedFDeriv (by simp)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
    (M := Mg_eff) (fun i x u _ => by
      rw [iteratedFDeriv_comp_add_right]; dsimp only [Mg_eff]
      split_ifs with hik
      · exact hg_bd i hik _
      · exact hMg i _)
  have hopen_lt2 : IsOpen {y : Ed (d1 + 1) | |y 0| < (2 : ℝ)} :=
    isOpen_lt (headProj d1).continuous.abs continuous_const
  have hopen_gt1 : IsOpen {y : Ed (d1 + 1) | (1 : ℝ) < |y 0|} :=
    isOpen_lt continuous_const (headProj d1).continuous.abs
  have hv0_cd : ContDiff ℝ ∞ v0 := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : |x 0| < 2
    · exact hgTrans.1.contDiffAt.congr_of_eventuallyEq
        (by filter_upwards [hopen_lt2.mem_nhds hx] with y hy; exact hv0_eq_trans y hy)
    · have hgt : 1 < |x 0| := by linarith
      exact contDiffAt_const.congr_of_eventuallyEq
        (by filter_upwards [hopen_gt1.mem_nhds hgt] with y hy; exact hv0_supp_head y (le_of_lt hy))
  refine ⟨hv0_cd, ?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩
    refine Fin.cases (fun h0 => hv0_supp_head x h0) (fun j hj => ?_) i hi
    dsimp only [v0]
    have hz : ∀ t : ℝ, g (consVec d1 t (tailProj d1 x)) = 0 := fun t =>
      hg_supp _ ⟨j.succ, by simpa [consVec, tailProj_apply] using hj⟩
    simp_rw [hz]; simp
  · intro x
    have hdiff : DifferentiableAt ℝ v0 x := (hv0_cd.differentiable (by simp)).differentiableAt
    have hline : HasDerivAt (fun s : ℝ => v0 (x + s • e0)) (g x) 0 := by
      have heq_line : (fun s : ℝ => v0 (x + s • e0)) =
          fun s : ℝ => ∫ t in (-1 : ℝ)..(x 0 + s), g (consVec d1 t (tailProj d1 x)) := by
        ext s
        have htail : tailProj d1 (x + s • e0) = tailProj d1 x := by
          ext j; simp [tailProj_apply, e0]
        simp [v0, e0, htail]
      rw [heq_line]
      have hftc := intervalIntegral.integral_hasDerivAt_right
        ((hcont_gline x).intervalIntegrable (-1) (x 0))
        ((hcont_gline x).stronglyMeasurableAtFilter volume (𝓝 (x 0))) (hcont_gline x).continuousAt
      have hftc' : HasDerivAt (fun u => ∫ t in (-1 : ℝ)..u, g (consVec d1 t (tailProj d1 x)))
          (g (consVec d1 (x 0) (tailProj d1 x))) (x 0 + 0) := by simpa using hftc
      have hadd : HasDerivAt (fun s : ℝ => x 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      have hch := hftc'.comp (0 : ℝ) hadd
      rw [consVec_head_tail, mul_one] at hch; exact hch
    have hfd : HasDerivAt (fun s : ℝ => v0 (x + s • e0)) (fderiv ℝ v0 x e0) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • e0) e0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x
      have hdiff' : HasFDerivAt v0 (fderiv ℝ v0 x) (x + (0 : ℝ) • e0) := by
        rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt (0 : ℝ) h1
    exact hfd.unique hline
  · intro j hj x
    by_cases hx : |x 0| < 2
    · have hev : v0 =ᶠ[𝓝 x] gTrans := by
        filter_upwards [hopen_lt2.mem_nhds hx] with y hy; exact hv0_eq_trans y hy
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      have hb := hgTrans.2 j x
      have hval : (0 - (-4 : ℝ)) * Mg_eff j = 4 * M := by simp only [Mg_eff, hj, ite_true]; ring
      linarith
    · have hgt : 1 < |x 0| := by linarith
      have hev : v0 =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen_gt1.mem_nhds hgt] with y hy; exact hv0_supp_head y (le_of_lt hy)
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_const, norm_zero]
      positivity

private lemma exists_div_right_inverse_unit_box_one (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ) (_ : 0 ≤ B) (ψ : Ed 1 → ℝ),
        ContDiff ℝ ∞ ψ →
        (∀ x : Ed 1, (∃ i : Fin 1, 1 ≤ |x i|) → ψ x = 0) →
        (∫ x : Ed 1, ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed 1, ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
        ∃ v : Ed 1 → Ed 1,
          ContDiff ℝ ∞ v ∧
          (∀ x : Ed 1, (∃ i : Fin 1, 1 ≤ |x i|) → v x = 0) ∧
          (∀ x : Ed 1, eucDiv 1 v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed 1, ‖iteratedFDeriv ℝ j v x‖ ≤ C * B) := by
  refine ⟨4, by norm_num, fun B hB ψ hψ_cd hψ_supp hψ_int hψ_bd => ?_⟩
  have hline : ∀ x' : Ed 0, ∫ t in (-1 : ℝ)..1, ψ (consVec 0 t x') = 0 := by
    intro x'
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have h1d : (∫ t : ℝ, ψ (consVec 0 t x')) = ∫ y : Ed 1, ψ y := by
        rw [integral_ed_one_eq]
        refine integral_congr_ae (Eventually.of_forall fun t => congrArg ψ ?_)
        ext i; rw [Fin.eq_zero i]; rfl
      rw [h1d, hψ_int]
    · intro t ht
      apply hψ_supp _ ⟨0, ?_⟩
      change 1 ≤ |t|
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨hv0_cd, hv0_supp, hv0_deriv, hv0_bd⟩ :=
    antideriv0_box hB hψ_cd hψ_supp hline hψ_bd
  let e0 : Ed 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let v0 : Ed 1 → ℝ := fun x => ∫ t in (-1 : ℝ)..(x 0), ψ (consVec 0 t (tailProj 0 x))
  refine ⟨fun x => v0 x • e0, hv0_cd.smul contDiff_const,
    fun x hx => by
      have hv0x : v0 x = 0 := hv0_supp x hx
      change v0 x • e0 = 0; rw [hv0x, zero_smul], ?_, fun j hj x => ?_⟩
  · intro x
    simp only [eucDiv, Fin.sum_univ_one]
    have hcomp : (fun y : Ed 1 => (v0 y • e0) 0) = v0 := funext fun y => by simp [e0]
    rw [hcomp]; exact hv0_deriv x
  · rw [iteratedFDeriv_smul_const_apply (i := j) (v := e0) (x := x)
      (hf := hv0_cd.contDiffAt.of_le (by simp))]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hL : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight e0‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [norm_smul, e0]
    calc ‖(ContinuousLinearMap.id ℝ ℝ).smulRight e0‖ * ‖iteratedFDeriv ℝ j v0 x‖
        ≤ 1 * ‖iteratedFDeriv ℝ j v0 x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ j v0 x‖ := one_mul _
      _ ≤ 4 * B := hv0_bd j hj x

private lemma exists_div_right_inverse_unit_box_step (d1 k : ℕ)
    (Cd : ℝ) (hCd_pos : 0 < Cd)
    (hCd : ∀ (B : ℝ) (_ : 0 ≤ B) (ψ : Ed d1 → ℝ),
      ContDiff ℝ ∞ ψ →
      (∀ x : Ed d1, (∃ i : Fin d1, 1 ≤ |x i|) → ψ x = 0) →
      (∫ x : Ed d1, ψ x = 0) →
      (∀ j ≤ k, ∀ x : Ed d1, ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
      ∃ v : Ed d1 → Ed d1,
        ContDiff ℝ ∞ v ∧
        (∀ x : Ed d1, (∃ i : Fin d1, 1 ≤ |x i|) → v x = 0) ∧
        (∀ x : Ed d1, eucDiv d1 v x = ψ x) ∧
        (∀ j ≤ k, ∀ x : Ed d1, ‖iteratedFDeriv ℝ j v x‖ ≤ Cd * B)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ) (_ : 0 ≤ B) (ψ : Ed (d1 + 1) → ℝ),
        ContDiff ℝ ∞ ψ →
        (∀ x : Ed (d1 + 1), (∃ i : Fin (d1 + 1), 1 ≤ |x i|) → ψ x = 0) →
        (∫ x : Ed (d1 + 1), ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed (d1 + 1), ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
        ∃ v : Ed (d1 + 1) → Ed (d1 + 1),
          ContDiff ℝ ∞ v ∧
          (∀ x : Ed (d1 + 1), (∃ i : Fin (d1 + 1), 1 ≤ |x i|) → v x = 0) ∧
          (∀ x : Ed (d1 + 1), eucDiv (d1 + 1) v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed (d1 + 1), ‖iteratedFDeriv ℝ j v x‖ ≤ C * B) := by
  obtain ⟨Mη, hMη_pos, hMη⟩ := stdBump1D_deriv_bound k
  let C_new : ℝ := 4 * (1 + 2 * (2 ^ k : ℝ) * Mη) + (2 ^ k : ℝ) * Mη * (Cd * 2)
  refine ⟨C_new, by positivity, fun B hB ψ hψ_cd hψ_supp hψ_int hψ_bd => ?_⟩
  let e0 : Ed (d1 + 1) := EuclideanSpace.single (0 : Fin (d1 + 1)) (1 : ℝ)
  let ψbar : Ed d1 → ℝ := fun x' => ∫ t in (-1 : ℝ)..1, ψ (consVec d1 t x')
  choose Mψ hMψ using exists_uniform_iteratedFDeriv_bound_of_box_supp hψ_cd hψ_supp
  let Mψ_eff : ℕ → ℝ := fun i => if i ≤ k then B else Mψ i
  have hψbar_info := iteratedFDeriv_intervalIntegral_of_uniform_bound
    (a := (-1 : ℝ)) (b := 1) (by norm_num) (F := fun x' t => ψ (consVec d1 t x'))
    (fun t _ => by
      rw [show (fun x' => ψ (consVec d1 t x')) = fun x' => ψ (t • e0 + tailEmbed d1 x') from
        funext fun x' => congrArg ψ (consVec_eq_smul_add d1 t x')]
      exact hψ_cd.comp (contDiff_const.add (tailEmbed d1).toContinuousLinearMap.contDiff))
    (fun i x' => by
      have h1 : (fun t : ℝ => iteratedFDeriv ℝ i (fun y' => ψ (consVec d1 t y')) x') =
          fun t : ℝ => (iteratedFDeriv ℝ i ψ (consVec d1 t x')).compContinuousLinearMap
            (fun _ => (tailEmbed d1).toContinuousLinearMap) := by
        funext t
        have hfun : (fun y' => ψ (consVec d1 t y')) =
            (fun z => ψ (t • e0 + z)) ∘ (tailEmbed d1).toContinuousLinearMap :=
          funext fun y' => congrArg ψ (consVec_eq_smul_add d1 t y')
        have hcd_shift : ContDiff ℝ ∞ (fun z : Ed (d1 + 1) => ψ (t • e0 + z)) :=
          hψ_cd.comp (contDiff_const.add contDiff_id)
        rw [hfun, (tailEmbed d1).toContinuousLinearMap.iteratedFDeriv_comp_right hcd_shift x'
          (by simp), iteratedFDeriv_comp_add_left,
          show t • e0 + (tailEmbed d1).toContinuousLinearMap x' = consVec d1 t x' from
            (consVec_eq_smul_add d1 t x').symm]
      rw [h1]
      have hcont_cons : Continuous (fun t : ℝ => consVec d1 t x') := by
        rw [show (fun t : ℝ => consVec d1 t x') = fun t => t • e0 + tailEmbed d1 x' from
          funext fun t => consVec_eq_smul_add d1 t x']
        exact (continuous_id.smul continuous_const).add continuous_const
      exact ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin i => (tailEmbed d1).toContinuousLinearMap)).continuous.comp
        ((hψ_cd.continuous_iteratedFDeriv (by simp)).comp hcont_cons)).continuousOn)
    (M := Mψ_eff) (fun i x' t _ => by
      have hfun : (fun y' => ψ (consVec d1 t y')) =
          (fun z => ψ (t • e0 + z)) ∘ (tailEmbed d1).toContinuousLinearMap :=
        funext fun y' => congrArg ψ (consVec_eq_smul_add d1 t y')
      have hcd_shift : ContDiff ℝ ∞ (fun z : Ed (d1 + 1) => ψ (t • e0 + z)) :=
        hψ_cd.comp (contDiff_const.add contDiff_id)
      rw [hfun]
      have hle1 := norm_iteratedFDeriv_comp_clm_le_one
        (tailEmbed d1).norm_toContinuousLinearMap_le hcd_shift i x'
      rw [iteratedFDeriv_comp_add_left,
        show t • e0 + (tailEmbed d1).toContinuousLinearMap x' = consVec d1 t x' from
          (consVec_eq_smul_add d1 t x').symm] at hle1
      refine hle1.trans ?_
      dsimp only [Mψ_eff]; split_ifs with hik
      · exact hψ_bd i hik _
      · exact hMψ i _)
  have hψbar_cd : ContDiff ℝ ∞ ψbar := hψbar_info.1
  have hψbar_supp : ∀ x' : Ed d1, (∃ i : Fin d1, 1 ≤ |x' i|) → ψbar x' = 0 := by
    rintro x' ⟨i, hi⟩; dsimp only [ψbar]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t _ =>
      hψ_supp (consVec d1 t x') ⟨i.succ, by simpa [consVec] using hi⟩
  have hψ_intble : Integrable ψ := by
    refine hψ_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Ed (d1 + 1)) (Real.sqrt (d1 + 1 : ℝ))) fun x hx => ?_)
    have hle : ∀ i : Fin (d1 + 1), |x i| ≤ 1 := fun i => by
      by_contra hgt; push Not at hgt; exact hx (hψ_supp x ⟨i, hgt.le⟩)
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (d1 + 1 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (d1 + 1), ‖x i‖ ^ 2 ≤ ∑ _i : Fin (d1 + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; nlinarith [hle i, abs_nonneg (x i)]
        _ = (d1 + 1 : ℝ) := by simp
    rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hsq
  have hψbar_int : ∫ x' : Ed d1, ψbar x' = 0 := by
    have h1 : ∀ x' : Ed d1, ψbar x' = ∫ t : ℝ, ψ (consVec d1 t x') := fun x' => by
      dsimp only [ψbar]; rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hψ_supp _ ⟨0, ?_⟩
      change 1 ≤ |t|; simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp_rw [h1]; rw [← integral_ed_succ_eq_fubini hψ_intble, hψ_int]
  have hψbar_bd : ∀ j ≤ k, ∀ x' : Ed d1, ‖iteratedFDeriv ℝ j ψbar x'‖ ≤ 2 * B := fun j hj x' => by
    have hb := hψbar_info.2 j x'
    have hval : (1 - (-1 : ℝ)) * Mψ_eff j = 2 * B := by simp only [Mψ_eff, hj, ite_true]; ring
    linarith
  obtain ⟨w, hw_cd, hw_supp, hw_div, hw_bd⟩ :=
    hCd (2 * B) (by positivity) ψbar hψbar_cd hψbar_supp hψbar_int hψbar_bd
  let ηHead : Ed (d1 + 1) → ℝ := fun x => stdBump1D (x 0)
  let ψbarTail : Ed (d1 + 1) → ℝ := fun x => ψbar (tailProj d1 x)
  let wTail : Ed (d1 + 1) → Ed (d1 + 1) := fun x => tailEmbed d1 (w (tailProj d1 x))
  have hηHead_cd : ContDiff ℝ ∞ ηHead := stdBump1D_contDiff.comp (headProj d1).contDiff
  have hψbarTail_cd : ContDiff ℝ ∞ ψbarTail := hψbar_cd.comp (tailProj d1).contDiff
  have hwTail_cd : ContDiff ℝ ∞ wTail :=
    (tailEmbed d1).toContinuousLinearMap.contDiff.comp (hw_cd.comp (tailProj d1).contDiff)
  let g : Ed (d1 + 1) → ℝ := fun x => ψ x - ηHead x * ψbarTail x
  have hg_cd : ContDiff ℝ ∞ g := hψ_cd.sub (hηHead_cd.mul hψbarTail_cd)
  have hg_supp : ∀ x : Ed (d1 + 1), (∃ i : Fin (d1 + 1), 1 ≤ |x i|) → g x = 0 := by
    rintro x ⟨i, hi⟩
    refine Fin.cases (fun h0 => by
      simp [g, hψ_supp x ⟨0, h0⟩, show ηHead x = 0 from stdBump1D_eq_zero_of_abs_ge (by linarith)])
      (fun j hj => by
        simp [g, hψ_supp x ⟨j.succ, hj⟩,
          show ψbarTail x = 0 from hψbar_supp (tailProj d1 x) ⟨j, by simpa [tailProj_apply] using hj⟩])
      i hi
  have hg_line : ∀ x' : Ed d1, ∫ t in (-1 : ℝ)..1, g (consVec d1 t x') = 0 := by
    intro x'
    have harg : ∀ t : ℝ, g (consVec d1 t x') = ψ (consVec d1 t x') - stdBump1D t * ψbar x' := fun t => by
      have ht : tailProj d1 (consVec d1 t x') = x' := by ext i; rfl
      dsimp only [g, ηHead, ψbarTail]
      rw [ht]; rfl
    simp_rw [harg]
    have hcont1 : Continuous (fun t : ℝ => ψ (consVec d1 t x')) := by
      rw [show (fun t : ℝ => ψ (consVec d1 t x')) = fun t => ψ (t • e0 + tailEmbed d1 x') from
        funext fun t => congrArg ψ (consVec_eq_smul_add d1 t x')]
      exact hψ_cd.continuous.comp ((continuous_id.smul continuous_const).add continuous_const)
    have hcont2 : Continuous (fun t : ℝ => stdBump1D t * ψbar x') :=
      stdBump1D_contDiff.continuous.mul continuous_const
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, stdBump1D_intervalIntegral_eq_one, one_mul]
    exact sub_self (ψbar x')
  have hcomp_head : ∀ j ≤ k, ∀ x : Ed (d1 + 1), ‖iteratedFDeriv ℝ j ηHead x‖ ≤ Mη :=
    fun j hj x => (norm_iteratedFDeriv_comp_clm_le_one (opNorm_headProj_le d1)
      stdBump1D_contDiff j x).trans (hMη j hj _)
  have hcomp_ψbar : ∀ j ≤ k, ∀ x : Ed (d1 + 1), ‖iteratedFDeriv ℝ j ψbarTail x‖ ≤ 2 * B :=
    fun j hj x => (norm_iteratedFDeriv_comp_clm_le_one (opNorm_tailProj_le d1)
      hψbar_cd j x).trans (hψbar_bd j hj _)
  have hcomp_w : ∀ j ≤ k, ∀ x : Ed (d1 + 1), ‖iteratedFDeriv ℝ j wTail x‖ ≤ Cd * (2 * B) := by
    intro j hj x
    change ‖iteratedFDeriv ℝ j (tailEmbed d1 ∘ (w ∘ tailProj d1)) x‖ ≤ _
    rw [(tailEmbed d1).norm_iteratedFDeriv_comp_left
      (hw_cd.comp (tailProj d1).contDiff).contDiffAt (by simp)]
    exact (norm_iteratedFDeriv_comp_clm_le_one (opNorm_tailProj_le d1) hw_cd j x).trans (hw_bd j hj _)
  have hg_bd : ∀ j ≤ k, ∀ x : Ed (d1 + 1),
      ‖iteratedFDeriv ℝ j g x‖ ≤ (1 + 2 * (2 ^ k : ℝ) * Mη) * B := by
    intro j hj x
    change ‖iteratedFDeriv ℝ j (ψ - fun y => ηHead y * ψbarTail y) x‖ ≤ _
    rw [congr_fun (iteratedFDeriv_sub (hψ_cd.of_le (by simp))
      ((hηHead_cd.mul hψbarTail_cd).of_le (by simp))) x, Pi.sub_apply]
    have h1 := hψ_bd j hj x
    have h2 : ‖iteratedFDeriv ℝ j (fun y => ηHead y * ψbarTail y) x‖ ≤ (2 ^ k : ℝ) * Mη * (2 * B) :=
      norm_iteratedFDeriv_smul_le_pow hηHead_cd hψbarTail_cd hMη_pos.le (by positivity)
        hcomp_head hcomp_ψbar j hj x
    have h3 := norm_sub_le (iteratedFDeriv ℝ j ψ x)
      (iteratedFDeriv ℝ j (fun y => ηHead y * ψbarTail y) x)
    linarith [show (2 ^ k : ℝ) * Mη * (2 * B) = 2 * (2 ^ k : ℝ) * Mη * B by ring,
      show B + 2 * (2 ^ k : ℝ) * Mη * B = (1 + 2 * (2 ^ k : ℝ) * Mη) * B by ring]
  obtain ⟨hv0_cd, hv0_supp, hv0_deriv, hv0_bd⟩ :=
    antideriv0_box (by positivity) hg_cd hg_supp hg_line hg_bd
  let v0 : Ed (d1 + 1) → ℝ := fun x => ∫ t in (-1 : ℝ)..(x 0), g (consVec d1 t (tailProj d1 x))
  let v1 : Ed (d1 + 1) → Ed (d1 + 1) := fun x => v0 x • e0
  let v2 : Ed (d1 + 1) → Ed (d1 + 1) := fun x => ηHead x • wTail x
  let v : Ed (d1 + 1) → Ed (d1 + 1) := fun x => v1 x + v2 x
  have hv1_cd : ContDiff ℝ ∞ v1 := hv0_cd.smul contDiff_const
  have hv2_cd : ContDiff ℝ ∞ v2 := hηHead_cd.smul hwTail_cd
  refine ⟨v, hv1_cd.add hv2_cd, ?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩
    have h1 : v0 x = 0 := hv0_supp x ⟨i, hi⟩
    refine Fin.cases (fun h0 => by
      simp [v, v1, v2, h1, show ηHead x = 0 from stdBump1D_eq_zero_of_abs_ge (by linarith)])
      (fun j hj => by
        simp [v, v1, v2, wTail, h1,
          hw_supp (tailProj d1 x) ⟨j, by simpa [tailProj_apply] using hj⟩]) i hi
  · intro x
    simp only [eucDiv, Fin.sum_univ_succ]
    have hcomp0 : (fun y : Ed (d1 + 1) => v y 0) = v0 := funext fun y => by
      simp [v, v1, v2, wTail, e0, tailEmbed]
    have hderiv_succ : ∀ i : Fin d1,
        fderiv ℝ (fun y => v y i.succ) x (EuclideanSpace.single i.succ (1 : ℝ)) =
        stdBump1D (x 0) *
          fderiv ℝ (fun y' => w y' i) (tailProj d1 x) (EuclideanSpace.single i (1 : ℝ)) := by
      intro i
      have hcompi : (fun y : Ed (d1 + 1) => v y i.succ) = fun y => ηHead y * w (tailProj d1 y) i :=
        funext fun y => by simp [v, v1, v2, wTail, e0, tailEmbed]
      rw [hcompi]
      let f_w : Ed d1 → ℝ := fun y' => w y' i
      have hdiff_v : DifferentiableAt ℝ (fun y : Ed (d1 + 1) => ηHead y * f_w (tailProj d1 y)) x :=
        ((hηHead_cd.mul (((EuclideanSpace.proj i : Ed d1 →L[ℝ] ℝ).contDiff.comp hw_cd).comp
          (tailProj d1).contDiff)).differentiable (by simp)).differentiableAt
      have hdiff_w : DifferentiableAt ℝ f_w (tailProj d1 x) :=
        (((EuclideanSpace.proj i : Ed d1 →L[ℝ] ℝ).contDiff.comp hw_cd).differentiable
          (by simp)).differentiableAt
      let ei : Ed (d1 + 1) := EuclideanSpace.single i.succ (1 : ℝ)
      let ei' : Ed d1 := EuclideanSpace.single i (1 : ℝ)
      have hdiff_v' : HasFDerivAt (fun y => ηHead y * f_w (tailProj d1 y))
          (fderiv ℝ (fun y => ηHead y * f_w (tailProj d1 y)) x) (x + (0 : ℝ) • ei) := by
        rw [zero_smul, add_zero]; exact hdiff_v.hasFDerivAt
      have hdiff_w' : HasFDerivAt f_w (fderiv ℝ f_w (tailProj d1 x))
          (tailProj d1 x + (0 : ℝ) • ei') := by
        rw [zero_smul, add_zero]; exact hdiff_w.hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ => x + s • ei) ei 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
      have h1' : HasDerivAt (fun s : ℝ => tailProj d1 x + s • ei') ei' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei').const_add (tailProj d1 x)
      have hline_lhs : HasDerivAt
          (fun s : ℝ => ηHead (x + s • ei) * f_w (tailProj d1 (x + s • ei)))
          (fderiv ℝ (fun y => ηHead y * f_w (tailProj d1 y)) x ei) 0 := by
        change HasDerivAt ((fun y => ηHead y * f_w (tailProj d1 y)) ∘ fun s => x + s • ei) _ 0
        exact hdiff_v'.comp_hasDerivAt (0 : ℝ) h1
      have heq_s : (fun s : ℝ => ηHead (x + s • ei) * f_w (tailProj d1 (x + s • ei))) =
          fun s : ℝ => stdBump1D (x 0) * f_w (tailProj d1 x + s • ei') := funext fun s => by
        have h0 : (x + s • ei) 0 = x 0 := by simp [ei]
        have ht : tailProj d1 (x + s • ei) = tailProj d1 x + s • ei' := by
          ext j; simp [tailProj_apply, ei, ei', Fin.succ_inj]
        simp [ηHead, h0, ht]
      have h2 : HasDerivAt (fun s : ℝ => f_w (tailProj d1 x + s • ei'))
          (fderiv ℝ f_w (tailProj d1 x) ei') 0 := by
        change HasDerivAt (f_w ∘ fun s => tailProj d1 x + s • ei') _ 0
        exact hdiff_w'.comp_hasDerivAt (0 : ℝ) h1'
      have hline_rhs : HasDerivAt
          (fun s : ℝ => ηHead (x + s • ei) * f_w (tailProj d1 (x + s • ei)))
          (stdBump1D (x 0) * fderiv ℝ f_w (tailProj d1 x) ei') 0 := by
        rw [heq_s]; exact h2.const_mul (stdBump1D (x 0))
      exact hline_lhs.unique hline_rhs
    rw [hcomp0, hv0_deriv x]
    simp_rw [hderiv_succ, ← Finset.mul_sum]
    have hsum_div : (∑ i : Fin d1,
        fderiv ℝ (fun y' => w y' i) (tailProj d1 x) (EuclideanSpace.single i (1 : ℝ))) =
        ψbar (tailProj d1 x) := hw_div (tailProj d1 x)
    rw [hsum_div]; dsimp only [g, ηHead, ψbarTail]; ring
  · intro j hj x
    have hterm1 : ‖iteratedFDeriv ℝ j v1 x‖ ≤ 4 * ((1 + 2 * (2 ^ k : ℝ) * Mη) * B) := by
      dsimp only [v1]
      rw [iteratedFDeriv_smul_const_apply (i := j) (v := e0) (x := x)
        (hf := hv0_cd.contDiffAt.of_le (by simp))]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      have hL : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight e0‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [norm_smul, e0]
      calc ‖(ContinuousLinearMap.id ℝ ℝ).smulRight e0‖ * ‖iteratedFDeriv ℝ j v0 x‖
          ≤ 1 * ‖iteratedFDeriv ℝ j v0 x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ j v0 x‖ := one_mul _
        _ ≤ _ := hv0_bd j hj x
    have hterm2 : ‖iteratedFDeriv ℝ j v2 x‖ ≤ (2 ^ k : ℝ) * Mη * (Cd * (2 * B)) :=
      norm_iteratedFDeriv_smul_le_pow hηHead_cd hwTail_cd
        hMη_pos.le (by positivity) hcomp_head hcomp_w j hj x
    change ‖iteratedFDeriv ℝ j (v1 + v2) x‖ ≤ _
    rw [congr_fun (iteratedFDeriv_add (hv1_cd.of_le (by simp)) (hv2_cd.of_le (by simp))) x,
      Pi.add_apply]
    have htri := norm_add_le (iteratedFDeriv ℝ j v1 x) (iteratedFDeriv ℝ j v2 x)
    dsimp only [C_new]
    linarith [show (2 ^ k : ℝ) * Mη * (Cd * (2 * B)) = (2 ^ k : ℝ) * Mη * (Cd * 2) * B by ring]

private lemma exists_div_right_inverse_unit_box (d : ℕ) (hd : 1 ≤ d) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ) (_ : 0 ≤ B) (ψ : Ed d → ℝ),
        ContDiff ℝ ∞ ψ →
        (∀ x : Ed d, (∃ i : Fin d, 1 ≤ |x i|) → ψ x = 0) →
        (∫ x : Ed d, ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed d, ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
        ∃ v : Ed d → Ed d,
          ContDiff ℝ ∞ v ∧
          (∀ x : Ed d, (∃ i : Fin d, 1 ≤ |x i|) → v x = 0) ∧
          (∀ x : Ed d, eucDiv d v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed d, ‖iteratedFDeriv ℝ j v x‖ ≤ C * B) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact exists_div_right_inverse_unit_box_one
    | succ d' =>
      intro k
      obtain ⟨Cd, hCd_pos, hCd⟩ := ih (by omega) k
      exact exists_div_right_inverse_unit_box_step (d' + 1) k Cd hCd_pos hCd

theorem exists_div_right_inverse_box (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T B : ℝ) (_ : 0 < T) (_ : 0 ≤ B) (ψ : Ed d → ℝ),
        ContDiff ℝ ∞ ψ →
        (∀ x : Ed d, (∃ i : Fin d, T ≤ |x i|) → ψ x = 0) →
        (∫ x : Ed d, ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed d, ‖iteratedFDeriv ℝ j ψ x‖ ≤ B * T ^ (-(j : ℝ))) →
        ∃ v : Ed d → Ed d,
          ContDiff ℝ ∞ v ∧
          (∀ x : Ed d, (∃ i : Fin d, T ≤ |x i|) → v x = 0) ∧
          (∀ x : Ed d, eucDiv d v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed d, ‖iteratedFDeriv ℝ j v x‖ ≤ C * B * T ^ (1 - (j : ℝ))) := by
  obtain ⟨C, hC_pos, hunit⟩ := exists_div_right_inverse_unit_box d hd k
  refine ⟨C, hC_pos, fun T B hT hB ψ hψ_cd hψ_supp hψ_int hψ_bd => ?_⟩
  let ψ1 : Ed d → ℝ := fun y => ψ (T • y)
  have hψ1_cd : ContDiff ℝ ∞ ψ1 := hψ_cd.comp (contDiff_id.const_smul T)
  have hψ1_supp : ∀ y : Ed d, (∃ i : Fin d, 1 ≤ |y i|) → ψ1 y = 0 := by
    rintro y ⟨i, hi⟩
    refine hψ_supp (T • y) ⟨i, ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hT]; nlinarith
  have hψ1_int : ∫ y : Ed d, ψ1 y = 0 := by
    dsimp only [ψ1]
    rw [Measure.integral_comp_smul (μ := (volume : Measure (Ed d))) ψ T, hψ_int, smul_zero]
  have hψ1_bd : ∀ j ≤ k, ∀ y : Ed d, ‖iteratedFDeriv ℝ j ψ1 y‖ ≤ B := by
    intro j hj y
    have hderiv := congr_fun (iteratedFDeriv_comp_const_smul (i := j) T (hψ_cd.of_le (by simp))) y
    change ‖iteratedFDeriv ℝ j (fun z => ψ (T • z)) y‖ ≤ B
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hT j)]
    calc T ^ j * ‖iteratedFDeriv ℝ j ψ (T • y)‖
        ≤ T ^ j * (B * T ^ (-(j : ℝ))) := mul_le_mul_of_nonneg_left (hψ_bd j hj (T • y)) (by positivity)
      _ = B * (T ^ (j : ℝ) * T ^ (-(j : ℝ))) := by rw [Real.rpow_natCast]; ring
      _ = B := by rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero, mul_one]
  obtain ⟨v1, hv1_cd, hv1_supp, hv1_div, hv1_bd⟩ :=
    hunit B hB ψ1 hψ1_cd hψ1_supp hψ1_int hψ1_bd
  let v : Ed d → Ed d := fun x => T • v1 (T⁻¹ • x)
  refine ⟨v, (hv1_cd.comp (contDiff_id.const_smul T⁻¹)).const_smul T, ?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩
    have h1 : 1 ≤ |(T⁻¹ • x) i| := by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hT)]
      rw [inv_mul_eq_div, one_le_div hT]; exact hi
    simp [v, hv1_supp (T⁻¹ • x) ⟨i, h1⟩]
  · intro x
    have hcomp : ∀ i : Fin d,
        fderiv ℝ (fun y => v y i) x (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (fun y => v1 y i) (T⁻¹ • x) (EuclideanSpace.single i (1 : ℝ)) := by
      intro i
      have hdiff1 : DifferentiableAt ℝ (fun y => v1 y i) (T⁻¹ • x) :=
        (((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).contDiff.comp hv1_cd).differentiable
          (by simp)).differentiableAt
      let Lscale : Ed d →L[ℝ] Ed d := T⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
      have hfd1 : HasFDerivAt (fun y : Ed d => v1 (T⁻¹ • y) i)
          ((fderiv ℝ (fun y => v1 y i) (T⁻¹ • x)).comp Lscale) x :=
        hdiff1.hasFDerivAt.comp x Lscale.hasFDerivAt
      have hfd2 : HasFDerivAt (fun y : Ed d => v y i)
          (T • ((fderiv ℝ (fun y => v1 y i) (T⁻¹ • x)).comp Lscale)) x := by
        simpa [v, PiLp.smul_apply, smul_eq_mul] using hfd1.const_mul T
      rw [hfd2.fderiv]
      simp [Lscale, smul_smul, mul_inv_cancel₀ hT.ne']
    dsimp only [eucDiv]; simp_rw [hcomp]
    have hdiv := hv1_div (T⁻¹ • x); dsimp only [eucDiv] at hdiv
    rw [hdiv]; simp [ψ1, smul_smul, mul_inv_cancel₀ hT.ne']
  · intro j hj x
    have hinner := congr_fun
      (iteratedFDeriv_comp_const_smul (i := j) T⁻¹ (hv1_cd.of_le (by simp))) x
    have houter := iteratedFDeriv_const_smul_apply' (i := j) (a := T) (x := x)
      (f := fun z => v1 (T⁻¹ • z))
      (hf := (hv1_cd.comp (contDiff_id.const_smul T⁻¹)).contDiffAt.of_le (by simp))
    change ‖iteratedFDeriv ℝ j (fun z => T • v1 (T⁻¹ • z)) x‖ ≤ _
    rw [houter, hinner, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hT, abs_of_pos (pow_pos (inv_pos.mpr hT) j)]
    have hpow : T * (T⁻¹) ^ j = T ^ (1 - (j : ℝ)) := by
      rw [Real.rpow_sub hT, Real.rpow_one, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    calc T * ((T⁻¹) ^ j * ‖iteratedFDeriv ℝ j v1 (T⁻¹ • x)‖)
        = (T * (T⁻¹) ^ j) * ‖iteratedFDeriv ℝ j v1 (T⁻¹ • x)‖ := by ring
      _ ≤ (T * (T⁻¹) ^ j) * (C * B) := mul_le_mul_of_nonneg_left (hv1_bd j hj (T⁻¹ • x)) (by positivity)
      _ = C * B * T ^ (1 - (j : ℝ)) := by rw [hpow]; ring

/-! ## Section 3: Quadratic Markov Gradient Inequality on Balls -/

private lemma quad_hasFDerivAt (d : ℕ) (c₀ : ℝ) (c₁ : Ed d)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.transpose = Q) (z : Ed d) :
    HasFDerivAt
      (fun w : Ed d => c₀ + ⟪c₁, w⟫_ℝ + ∑ i : Fin d, ∑ j : Fin d, Q i j * w i * w j)
      ((innerSL ℝ c₁) +
        ∑ i : Fin d, ∑ j : Fin d,
          (2 * Q i j * z i) • (EuclideanSpace.proj j : Ed d →L[ℝ] ℝ)) z := by
  have hlin : HasFDerivAt (fun w : Ed d => c₀ + ⟪c₁, w⟫_ℝ) (innerSL ℝ c₁) z := by
    simpa [innerSL_apply_apply] using (hasFDerivAt_const c₀ z).fun_add (innerSL ℝ c₁).hasFDerivAt
  have hquad : HasFDerivAt
      (fun w : Ed d => ∑ i : Fin d, ∑ j : Fin d, Q i j * w i * w j)
      (∑ i : Fin d, ∑ j : Fin d,
        (2 * Q i j * z i) • (EuclideanSpace.proj j : Ed d →L[ℝ] ℝ)) z := by
    have hraw : HasFDerivAt
        (fun w : Ed d => ∑ i : Fin d, ∑ j : Fin d, Q i j * w i * w j)
        (∑ i : Fin d, ∑ j : Fin d,
          ((Q i j * z j) • (EuclideanSpace.proj i : Ed d →L[ℝ] ℝ) +
           (Q i j * z i) • (EuclideanSpace.proj j : Ed d →L[ℝ] ℝ))) z := by
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      have hmul := ((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).hasFDerivAt (x := z) |>.const_mul (Q i j)).fun_mul
        ((EuclideanSpace.proj j : Ed d →L[ℝ] ℝ).hasFDerivAt (x := z))
      have heq_f : ((Q i j * z j) • (EuclideanSpace.proj i : Ed d →L[ℝ] ℝ) +
          (Q i j * z i) • (EuclideanSpace.proj j : Ed d →L[ℝ] ℝ)) =
          ((Q i j * (EuclideanSpace.proj i : Ed d →L[ℝ] ℝ) z) • (EuclideanSpace.proj j : Ed d →L[ℝ] ℝ) +
          (EuclideanSpace.proj j : Ed d →L[ℝ] ℝ) z • Q i j • (EuclideanSpace.proj i : Ed d →L[ℝ] ℝ)) := by
        ext v; simp; ring
      rw [heq_f]; exact hmul
    convert hraw using 1; ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, ed_proj_apply, smul_eq_mul]
    have hsym : ∀ i j : Fin d, Q i j = Q j i := fun i j => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ j) i
    have hswap : (∑ i : Fin d, ∑ j : Fin d, Q i j * z j * v i) =
        ∑ i : Fin d, ∑ j : Fin d, Q i j * z i * v j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
    simp_rw [Finset.sum_add_distrib]
    rw [hswap, ← two_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  exact hlin.fun_add hquad

theorem quad_grad_le_ball (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L M : ℝ) (_ : 0 < L) (c₀ : ℝ) (c₁ : Ed d)
        (Q : Matrix (Fin d) (Fin d) ℝ) (_ : Q.transpose = Q),
        let P : Ed d → ℝ := fun z =>
          c₀ + ⟪c₁, z⟫_ℝ + ∑ i : Fin d, ∑ j : Fin d, Q i j * z i * z j
        (∀ z ∈ Metric.closedBall (0 : Ed d) L, |P z| ≤ M) →
        ∀ z ∈ Metric.closedBall (0 : Ed d) L, ‖fderiv ℝ P z‖ ≤ C * L⁻¹ * M := by
  refine ⟨(d : ℝ) + 4 * (d : ℝ) ^ 2, by positivity, ?_⟩
  intro L M hL c₀ c₁ Q hQ P hM z hz
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (P 0)) (hM 0 (Metric.mem_closedBall_self hL.le))
  have hsym : ∀ i j : Fin d, Q i j = Q j i := fun i j => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ j) i
  have h_e : ∀ (i : Fin d) (t : ℝ),
      P (t • EuclideanSpace.single i (1 : ℝ)) = c₀ + t * c₁ i + t ^ 2 * Q i i := fun i t => by
    have hq : (∑ a : Fin d, ∑ b : Fin d,
        Q a b * (t • EuclideanSpace.single i (1 : ℝ) : Ed d) a *
          (t • EuclideanSpace.single i (1 : ℝ) : Ed d) b) = t ^ 2 * Q i i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp; ring
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [P]; rw [hq, inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [RCLike.conj_to_real, one_mul]
  have h_norm_e : ∀ (i : Fin d) (t : ℝ), ‖t • EuclideanSpace.single i (1 : ℝ)‖ = |t| :=
    fun _ _ => by simp [norm_smul]
  have hc1 : ∀ i : Fin d, |c₁ i| ≤ M / L := fun i => by
    have hpos : |P (L • EuclideanSpace.single i (1 : ℝ))| ≤ M :=
      hM _ (by simp [Metric.mem_closedBall, dist_zero_right, h_norm_e, abs_of_pos hL])
    have hneg : |P ((-L) • EuclideanSpace.single i (1 : ℝ))| ≤ M :=
      hM _ (by simp [Metric.mem_closedBall, dist_zero_right, h_norm_e, abs_of_pos hL])
    have heq : c₁ i = (P (L • EuclideanSpace.single i (1 : ℝ)) -
        P ((-L) • EuclideanSpace.single i (1 : ℝ))) / (2 * L) := by
      rw [h_e, h_e]; field_simp [hL.ne']; ring
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * L), div_le_div_iff₀ (by positivity) hL]
    nlinarith [abs_sub (P (L • EuclideanSpace.single i (1 : ℝ)))
      (P ((-L) • EuclideanSpace.single i (1 : ℝ)))]
  have hQdiag : ∀ i : Fin d, |Q i i| ≤ 2 * M / L ^ 2 := fun i => by
    have hpos : |P (L • EuclideanSpace.single i (1 : ℝ))| ≤ M :=
      hM _ (by simp [Metric.mem_closedBall, dist_zero_right, h_norm_e, abs_of_pos hL])
    have hneg : |P ((-L) • EuclideanSpace.single i (1 : ℝ))| ≤ M :=
      hM _ (by simp [Metric.mem_closedBall, dist_zero_right, h_norm_e, abs_of_pos hL])
    have h0 := hM 0 (Metric.mem_closedBall_self hL.le)
    have heq : Q i i = (P (L • EuclideanSpace.single i (1 : ℝ)) +
        P ((-L) • EuclideanSpace.single i (1 : ℝ)) - 2 * P 0) / (2 * L ^ 2) := by
      rw [h_e, h_e, show P 0 = c₀ by simp [P]]; field_simp [hL.ne']; ring
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * L ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := abs_sub (P (L • EuclideanSpace.single i (1 : ℝ)) +
      P ((-L) • EuclideanSpace.single i (1 : ℝ))) (2 * P 0)
    have h2 := abs_add_le (P (L • EuclideanSpace.single i (1 : ℝ)))
      (P ((-L) • EuclideanSpace.single i (1 : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    nlinarith
  have hQoff : ∀ i j : Fin d, i ≠ j → |Q i j| ≤ M / L ^ 2 := fun i j hij => by
    set s : ℝ := L / Real.sqrt 2
    have hs2 : s ^ 2 = L ^ 2 / 2 := by
      simp only [s, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h_pair_norm : ∀ (σ₁ σ₂ : ℝ), |σ₁| = 1 → |σ₂| = 1 →
        ‖(σ₁ * s) • EuclideanSpace.single i (1 : ℝ) +
          (σ₂ * s) • EuclideanSpace.single j (1 : ℝ)‖ = L := fun σ₁ σ₂ hσ₁ hσ₂ => by
      have hsq : ‖(σ₁ * s) • EuclideanSpace.single i (1 : ℝ) +
          (σ₂ * s) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = L ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ k : Fin d,
            ‖((σ₁ * s) • EuclideanSpace.single i (1 : ℝ) +
              (σ₂ * s) • EuclideanSpace.single j (1 : ℝ)) k‖ ^ 2 =
            (if k = i then s ^ 2 else 0) + (if k = j then s ^ 2 else 0) := fun k => by
          simp only [PiLp.add_apply, PiLp.smul_apply, ed_single_apply, smul_eq_mul,
            Real.norm_eq_abs, sq_abs]
          by_cases hki : k = i
          · subst hki; simp [hij, mul_pow, show σ₁ ^ 2 = 1 by nlinarith [sq_abs σ₁]]
          · by_cases hkj : k = j
            · subst hkj; simp [hki, mul_pow, show σ₂ ^ 2 = 1 by nlinarith [sq_abs σ₂]]
            · simp [hki, hkj]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        linarith [hs2]
      nlinarith [norm_nonneg ((σ₁ * s) • EuclideanSpace.single i (1 : ℝ) +
        (σ₂ * s) • EuclideanSpace.single j (1 : ℝ))]
    have heval1 : ∀ (a b : ℝ),
        P (a • EuclideanSpace.single i (1 : ℝ) + b • EuclideanSpace.single j (1 : ℝ)) =
        c₀ + (a * c₁ i + b * c₁ j) + (a ^ 2 * Q i i + b ^ 2 * Q j j + 2 * a * b * Q i j) := fun a b => by
      simp only [P, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right,
        PiLp.add_apply, PiLp.smul_apply, ed_single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        RCLike.conj_to_real, one_mul]
      have hpair : ∀ (x y : Fin d) (r u : ℝ),
          (∑ p : Fin d, ∑ q : Fin d,
            if p = x then (if q = y then Q p q * r * u else 0) else 0) = Q x y * r * u := fun x y r u => by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hq : (∑ p : Fin d, ∑ q : Fin d,
          Q p q * ((if p = i then a else 0) + (if p = j then b else 0)) *
            ((if q = i then a else 0) + (if q = j then b else 0))) =
          a ^ 2 * Q i i + b ^ 2 * Q j j + 2 * a * b * Q i j := by
        have hexp : ∀ p q : Fin d,
            Q p q * ((if p = i then a else 0) + (if p = j then b else 0)) *
              ((if q = i then a else 0) + (if q = j then b else 0)) =
            (if p = i then (if q = i then Q p q * a * a else 0) else 0) +
            (if p = i then (if q = j then Q p q * a * b else 0) else 0) +
            (if p = j then (if q = i then Q p q * b * a else 0) else 0) +
            (if p = j then (if q = j then Q p q * b * b else 0) else 0) := fun p q => by
          split_ifs <;> ring
        simp_rw [hexp, Finset.sum_add_distrib, hpair]; rw [hsym j i]; ring
      rw [hq]
    set u₁ : Ed d := (1 * s) • EuclideanSpace.single i (1 : ℝ) + (1 * s) • EuclideanSpace.single j (1 : ℝ)
    set u₂ : Ed d := (-1 * s) • EuclideanSpace.single i (1 : ℝ) + (-1 * s) • EuclideanSpace.single j (1 : ℝ)
    set u₃ : Ed d := (1 * s) • EuclideanSpace.single i (1 : ℝ) + ((-1) * s) • EuclideanSpace.single j (1 : ℝ)
    set u₄ : Ed d := (-1 * s) • EuclideanSpace.single i (1 : ℝ) + (-(-1) * s) • EuclideanSpace.single j (1 : ℝ)
    have hm1 : |P u₁| ≤ M := hM u₁ (by rw [Metric.mem_closedBall, dist_zero_right]; exact (h_pair_norm 1 1 (by norm_num) (by norm_num)).le)
    have hm2 : |P u₂| ≤ M := hM u₂ (by rw [Metric.mem_closedBall, dist_zero_right]; exact (h_pair_norm (-1) (-1) (by norm_num) (by norm_num)).le)
    have hm3 : |P u₃| ≤ M := hM u₃ (by rw [Metric.mem_closedBall, dist_zero_right]; exact (h_pair_norm 1 (-1) (by norm_num) (by norm_num)).le)
    have hm4 : |P u₄| ≤ M := hM u₄ (by rw [Metric.mem_closedBall, dist_zero_right]; exact (h_pair_norm (-1) (-(-1)) (by norm_num) (by norm_num)).le)
    have hQeq : Q i j = (P u₁ + P u₂ - (P u₃ + P u₄)) / (4 * L ^ 2) := by
      have hdiff : P u₁ + P u₂ - (P u₃ + P u₄) = 4 * L ^ 2 * Q i j := by
        simp only [u₁, u₂, u₃, u₄, heval1]
        have hstep : c₀ + (1 * s * c₁ i + 1 * s * c₁ j) +
              ((1 * s) ^ 2 * Q i i + (1 * s) ^ 2 * Q j j + 2 * (1 * s) * (1 * s) * Q i j) +
            (c₀ + (-1 * s * c₁ i + -1 * s * c₁ j) +
              ((-1 * s) ^ 2 * Q i i + (-1 * s) ^ 2 * Q j j + 2 * (-1 * s) * (-1 * s) * Q i j)) -
            (c₀ + (1 * s * c₁ i + -1 * s * c₁ j) +
              ((1 * s) ^ 2 * Q i i + (-1 * s) ^ 2 * Q j j + 2 * (1 * s) * (-1 * s) * Q i j) +
            (c₀ + (-1 * s * c₁ i + - -1 * s * c₁ j) +
              ((-1 * s) ^ 2 * Q i i + (- -1 * s) ^ 2 * Q j j + 2 * (-1 * s) * (- -1 * s) * Q i j))) =
            8 * s ^ 2 * Q i j := by ring
        rw [hstep, hs2]; ring
      rw [hdiff]; field_simp [hL.ne']
    rw [hQeq, abs_div, abs_of_pos (by positivity : 0 < 4 * L ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_sub (P u₁ + P u₂) (P u₃ + P u₄), abs_add_le (P u₁) (P u₂), abs_add_le (P u₃) (P u₄)]
  have hQall : ∀ i j : Fin d, |Q i j| ≤ 2 * M / L ^ 2 := fun i j => by
    by_cases hij : i = j
    · subst hij; exact hQdiag i
    · exact (hQoff i j hij).trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  rw [(quad_hasFDerivAt d c₀ c₁ Q hQ z).fderiv]
  have hz_norm : ‖z‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, innerSL_apply_apply, ed_proj_apply, smul_eq_mul, Real.norm_eq_abs]
  have hinner : |⟪c₁, v⟫_ℝ| ≤ (d : ℝ) * (M / L) * ‖v‖ := by
    rw [PiLp.inner_apply]
    calc |∑ i : Fin d, ⟪c₁ i, v i⟫_ℝ|
        ≤ ∑ i : Fin d, |v i * c₁ i| := by
          simpa [RCLike.inner_apply, conj_trivial] using
            Finset.abs_sum_le_sum_abs (f := fun i : Fin d => v i * c₁ i) Finset.univ
      _ ≤ ∑ _i : Fin d, (M / L) * ‖v‖ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (hc1 i) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
            (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * (M / L) * ‖v‖ := by simp [mul_assoc]
  have hquad_bound : |∑ i : Fin d, ∑ j : Fin d, 2 * Q i j * z i * v j| ≤
      4 * (d : ℝ) ^ 2 * (M / L) * ‖v‖ := by
    calc |∑ i : Fin d, ∑ j : Fin d, 2 * Q i j * z i * v j|
        ≤ ∑ i : Fin d, ∑ j : Fin d, |2 * Q i j * z i * v j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (4 * M / L) * ‖v‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have hzi : |z i| ≤ L := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) hz_norm
            have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
            rw [show |2 * Q i j * z i * v j| = 2 * |Q i j| * |z i| * |v j| by simp [abs_mul]]
            have hstep1 : 2 * |Q i j| * |z i| ≤ 4 * M / L := by
              have h1 : 2 * |Q i j| ≤ 4 * M / L ^ 2 := by linarith [hQall i j, show 2 * (2 * M / L ^ 2) = 4 * M / L ^ 2 by ring]
              have h2 := mul_le_mul h1 hzi (abs_nonneg _) (by positivity)
              have h3 : (4 * M / L ^ 2) * L = 4 * M / L := by field_simp [hL.ne']
              linarith
            exact mul_le_mul hstep1 hvj (abs_nonneg _) (by positivity)
      _ = 4 * (d : ℝ) ^ 2 * (M / L) * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htot := abs_add_le (⟪c₁, v⟫_ℝ) (∑ i : Fin d, ∑ j : Fin d, 2 * Q i j * z i * v j)
  have hfinal : (d : ℝ) * (M / L) * ‖v‖ + 4 * (d : ℝ) ^ 2 * (M / L) * ‖v‖ =
      ((d : ℝ) + 4 * (d : ℝ) ^ 2) * L⁻¹ * M * ‖v‖ := by rw [div_eq_mul_inv]; ring
  linarith

theorem quad_grad_le_ball_sSup (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℝ) (_ : 0 < L) (c₀ : ℝ) (c₁ : Ed d)
        (Q : Matrix (Fin d) (Fin d) ℝ) (_ : Q.transpose = Q),
        let P : Ed d → ℝ := fun z =>
          c₀ + ⟪c₁, z⟫_ℝ + ∑ i : Fin d, ∑ j : Fin d, Q i j * z i * z j
        let M : ℝ := sSup ((fun z => |P z|) '' Metric.closedBall (0 : Ed d) L)
        ∀ z ∈ Metric.closedBall (0 : Ed d) L, ‖fderiv ℝ P z‖ ≤ C * L⁻¹ * M := by
  obtain ⟨C, hC, hbound⟩ := quad_grad_le_ball d hd
  refine ⟨C, hC, ?_⟩
  intro L hL c₀ c₁ Q hQ P M z hz
  have hPcont : Continuous P := by dsimp only [P]; fun_prop
  have hbdd : BddAbove ((fun w => |P w|) '' Metric.closedBall (0 : Ed d) L) :=
    ((isCompact_closedBall (0 : Ed d) L).image hPcont.abs).bddAbove
  exact hbound L M hL c₀ c₁ Q hQ (fun w hw => le_csSup hbdd ⟨w, hw, rfl⟩) z hz

/-! ## Section 4: Symmetric Traceless Spectral Decomposition -/

def rankTwoDiag (d : ℕ) (hd : 2 ≤ d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then 1
    else if i = ⟨1, by omega⟩ ∧ j = ⟨1, by omega⟩ then -1
    else 0

private def permMat {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private lemma permMat_orth {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (permMat σ).transpose * permMat σ = 1 ∧ permMat σ * (permMat σ).transpose = 1 := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMat_conj_single {d : ℕ} (σ : Equiv.Perm (Fin d)) (a : Fin d) :
    permMat σ * Matrix.single a a (1 : ℝ) * (permMat σ).transpose =
      Matrix.single (σ a) (σ a) (1 : ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · by_cases hi : i = σ a
      · by_cases hj : j = σ a
        · simp [hi, hj]
        · simp [hi, hj, Ne.symm hj]
      · by_cases hj : j = σ a
        · simp [hi, hj, Ne.symm hi]
        · simp [hi, hj, Ne.symm hi, Ne.symm hj]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    have : (∑ k : Fin d, (if i = σ k then (1 : ℝ) else 0) *
        if a = k ∧ a = l then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [Ne.symm hl]
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma rankTwoDiag_eq_sub (d : ℕ) (hd : 2 ≤ d) :
    rankTwoDiag d hd = Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ (1 : ℝ) -
      Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ (1 : ℝ) := by
  ext i j
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  simp only [rankTwoDiag, Matrix.of_apply, Matrix.sub_apply, Matrix.single_apply]
  by_cases h0 : i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩
  · simp [h0, h01, eq_comm]
  · by_cases h1 : i = ⟨1, by omega⟩ ∧ j = ⟨1, by omega⟩ <;> simp [h0, h1, eq_comm]

private def pairPerm (d : ℕ) (hd : 2 ≤ d) (a b : Fin d) : Equiv.Perm (Fin d) :=
  let τ1 := Equiv.swap (⟨0, by omega⟩ : Fin d) a
  τ1.trans (Equiv.swap (τ1 ⟨1, by omega⟩) b)

private lemma pairPerm_apply {d : ℕ} (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    pairPerm d hd a b ⟨0, by omega⟩ = a ∧ pairPerm d hd a b ⟨1, by omega⟩ = b := by
  refine ⟨?_, Equiv.swap_apply_left _ _⟩
  dsimp only [pairPerm, Equiv.trans_apply]
  have h01 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have hτ1 : Equiv.swap (⟨0, by omega⟩ : Fin d) a ⟨0, by omega⟩ = a := Equiv.swap_apply_left _ _
  have hne : a ≠ Equiv.swap (⟨0, by omega⟩ : Fin d) a ⟨1, by omega⟩ := fun h =>
    h01 ((Equiv.swap (⟨0, by omega⟩ : Fin d) a).injective (hτ1.trans h)).symm
  rw [hτ1, Equiv.swap_apply_of_ne_of_ne hne hab]

theorem symm_traceless_decomp (d : ℕ) (hd : 2 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.transpose = M) (htr : M.trace = 0) :
    ∃ (c : Fin (d - 1) → ℝ) (O : Fin (d - 1) → Matrix (Fin d) (Fin d) ℝ),
      (∀ k, (O k).transpose * O k = 1 ∧ O k * (O k).transpose = 1) ∧
      M = ∑ k : Fin (d - 1), c k • (O k * rankTwoDiag d hd * (O k).transpose) ∧
      (∀ k, |c k| ≤ (d : ℝ) * Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2)) ∧
      (∀ k, |c k| ≤ (d : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |M i j|) := by
  have hH : M.IsHermitian := by
    change M.conjTranspose = M
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let μ : Fin d → ℝ := hH.eigenvalues
  have hUtU : U.transpose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUt : U * U.transpose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal μ * U.transpose := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hH.spectral_theorem
  have hsum_μ : ∑ i : Fin d, μ i = 0 := by
    simpa [μ, htr] using hH.trace_eq_sum_eigenvalues.symm
  let c : Fin (d - 1) → ℝ := fun k => ∑ i : Fin d, if i.1 ≤ k.1 then μ i else 0
  let σ : Fin (d - 1) → Equiv.Perm (Fin d) := fun k =>
    pairPerm d hd ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
  let O : Fin (d - 1) → Matrix (Fin d) (Fin d) ℝ := fun k => U * permMat (σ k)
  have hfrob : ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 = ∑ i : Fin d, (μ i) ^ 2 := by
    have h1 : (M.transpose * M).trace = ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : M.transpose * M = U * Matrix.diagonal (fun i => (μ i) ^ 2) * U.transpose := by
      rw [hspec]
      have htr_s : (U * Matrix.diagonal μ * U.transpose).transpose = U * Matrix.diagonal μ * U.transpose := by
        simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [htr_s]
      calc U * Matrix.diagonal μ * U.transpose * (U * Matrix.diagonal μ * U.transpose)
          = U * Matrix.diagonal μ * (U.transpose * U) * Matrix.diagonal μ * U.transpose := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal μ * Matrix.diagonal μ) * U.transpose := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (μ i) ^ 2) * U.transpose := by rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
    have h3 : (M.transpose * M).trace = ∑ i : Fin d, (μ i) ^ 2 := by
      rw [h2, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    linarith
  have hc_frob : ∀ k, |c k| ≤ (d : ℝ) * Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2) := fun k => by
    rw [hfrob]
    calc |c k| ≤ ∑ i : Fin d, |if i.1 ≤ k.1 then μ i else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (μ j) ^ 2) := Finset.sum_le_sum fun i _ => by
          by_cases hik : i.1 ≤ k.1
          · simp only [hik, ite_true]; rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (μ j)) (Finset.mem_univ i))
          · simp [hik, Real.sqrt_nonneg]
      _ = (d : ℝ) * Real.sqrt (∑ j : Fin d, (μ j) ^ 2) := by simp
  refine ⟨c, O, fun k => ?_, ?_, hc_frob, ?_⟩
  · constructor
    · calc (O k).transpose * O k
          = (permMat (σ k)).transpose * (U.transpose * U) * permMat (σ k) := by simp [O, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUtU, Matrix.mul_one, (permMat_orth (σ k)).1]
    · calc O k * (O k).transpose
          = U * (permMat (σ k) * (permMat (σ k)).transpose) * U.transpose := by simp [O, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [(permMat_orth (σ k)).2, Matrix.mul_one, hUUt]
  · have hdiag : Matrix.diagonal μ =
        ∑ k : Fin (d - 1), c k • (permMat (σ k) * rankTwoDiag d hd * (permMat (σ k)).transpose) := by
      have hconj : ∀ k : Fin (d - 1),
          permMat (σ k) * rankTwoDiag d hd * (permMat (σ k)).transpose =
          Matrix.single ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ (1 : ℝ) -
          Matrix.single ⟨k.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ (1 : ℝ) := fun k => by
        rw [rankTwoDiag_eq_sub, Matrix.mul_sub, Matrix.sub_mul, permMat_conj_single, permMat_conj_single]
        have hp := pairPerm_apply hd (a := ⟨k.1, by omega⟩) (b := ⟨k.1 + 1, by omega⟩) (by simp [Fin.ext_iff])
        simp only [σ, hp.1, hp.2]
      simp_rw [hconj]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, and_self, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
        have hs1 : (∑ k : Fin (d - 1), if (⟨k.1, by omega⟩ : Fin d) = i then c k else 0) =
            if h : i.1 < d - 1 then c ⟨i.1, h⟩ else 0 := by
          by_cases hi : i.1 < d - 1
          · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1, hi⟩]
            · simp
            · intro k _ hk
              have hne : (⟨k.1, by omega⟩ : Fin d) ≠ i := fun h =>
                hk (Fin.ext (by have := congr_arg Fin.val h; simpa using this))
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dite_eq_right hi]
            exact Finset.sum_eq_zero fun k _ => by
              have hne : (⟨k.1, by omega⟩ : Fin d) ≠ i := fun h =>
                hi (by have := congr_arg Fin.val h; dsimp at this; omega)
              simp [hne]
        have hs2 : (∑ k : Fin (d - 1), if (⟨k.1 + 1, by omega⟩ : Fin d) = i then c k else 0) =
            if h : 0 < i.1 then c ⟨i.1 - 1, by omega⟩ else 0 := by
          by_cases hi : 0 < i.1
          · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
            · have heq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (d - 1)).1 + 1, by omega⟩ : Fin d) = i :=
                Fin.ext (by dsimp; omega)
              rw [ite_eq_left heq]
            · intro k _ hk
              have hne : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ i := fun h =>
                hk (Fin.ext (by have hval := congr_arg Fin.val h; dsimp at hval ⊢; omega))
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dite_eq_right hi]
            exact Finset.sum_eq_zero fun k _ => by
              have hne : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ i := fun h =>
                hi (by have := congr_arg Fin.val h; dsimp at this; omega)
              simp [hne]
        rw [hs1, hs2]
        by_cases hi_lt : i.1 < d - 1
        · by_cases hi_pos : 0 < i.1
          · rw [dite_eq_left hi_lt, dite_eq_left hi_pos]
            simp only [c, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single i]
            · have : ¬ i.1 ≤ i.1 - 1 := by omega
              simp [this]
            · intro l _ hl
              have hval : l.1 ≠ i.1 := fun h => hl (Fin.ext h)
              by_cases hle : l.1 ≤ i.1
              · simp [hle, show l.1 ≤ i.1 - 1 by omega]
              · simp [hle, show ¬ l.1 ≤ i.1 - 1 by omega]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dite_eq_left hi_lt, dite_eq_right hi_pos, sub_zero]
            simp only [c]; rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hl; have hval : l.1 ≠ i.1 := fun h => hl (Fin.ext h); simp [show ¬ l.1 ≤ i.1 by omega]
            · intro h; exact absurd (Finset.mem_univ _) h
        · have hi_pos : 0 < i.1 := by omega
          rw [dite_eq_right hi_lt, dite_eq_left hi_pos, zero_sub]
          simp only [c]
          have hcomp : (∑ l : Fin d, if l.1 ≤ i.1 - 1 then μ l else 0) + μ i = ∑ l : Fin d, μ l := by
            rw [add_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ite_eq_right (by omega : ¬ i.1 ≤ i.1 - 1), zero_add,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            congr 1
            refine Finset.sum_congr rfl fun l hl => ?_
            have hne : l.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
            simp [show l.1 ≤ i.1 - 1 by omega]
          linarith
      · simp only [hij, ite_false]; symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have h1 : ¬ ((⟨k.1, by omega⟩ : Fin d) = i ∧ (⟨k.1, by omega⟩ : Fin d) = j) := by
          rintro ⟨rfl, h⟩; exact hij h
        have h2 : ¬ ((⟨k.1 + 1, by omega⟩ : Fin d) = i ∧ (⟨k.1 + 1, by omega⟩ : Fin d) = j) := by
          rintro ⟨rfl, h⟩; exact hij h
        simp [h1, h2]
    rw [hspec, hdiag, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [O, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  · have hle : Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2) ≤
        ∑ i : Fin d, ∑ j : Fin d, |M i j| := by
      rw [Real.sqrt_le_iff]
      refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
      exact le_trans
        (Finset.sum_le_sum fun i _ => by
          simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            (f := fun j : Fin d => |M i j|) (fun _ _ => abs_nonneg _))
        (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i : Fin d => ∑ j : Fin d, |M i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
    intro k
    exact (hc_frob k).trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d))

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
