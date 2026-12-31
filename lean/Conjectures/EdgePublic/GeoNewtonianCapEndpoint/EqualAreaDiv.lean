import Mathlib

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def edProj (d : ℕ) (i : Fin d) : Ed d →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma edProj_apply (d : ℕ) (i : Fin d) (u : Ed d) : edProj d i u = u.ofLp i := rfl

/-! ### Smooth 1D Bump, Smooth Step, Euclidean Divergence, and Integration by Parts -/

theorem exists_smooth_bump_Ioo :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ t, 0 ≤ η t) ∧
      (∀ t, 1 / 2 ≤ |t| → η t = 0) ∧ ∫ t : ℝ, η t ∂volume = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.nonneg_normed, fun t ht => ?_, b.integral_normed⟩
  have hnot : t ∉ Function.support (b.normed volume) := by
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    change ¬|t| < 1 / 2
    linarith
  exact Function.notMem_support.mp hnot

theorem exists_smooth_step :
    ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (∀ t ≤ 0, θ t = 0) ∧ (∀ t ≥ 1, θ t = 1) :=
  ⟨Real.smoothTransition, Real.smoothTransition.contDiff,
    fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩,
    fun _ ht => Real.smoothTransition.zero_of_nonpos ht,
    fun _ ht => Real.smoothTransition.one_of_one_le ht⟩

/-- Euclidean divergence of a vector field on `Ed d`. -/
def eucDiv (d : ℕ) (v : Ed d → Ed d) (x : Ed d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i

private lemma integral_fderiv_single_eq_zero {d : ℕ} (hd : 1 ≤ d) {g : Ed d → ℝ}
    (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) (i : Fin d) :
    ∫ x : Ed d, fderiv ℝ g x (EuclideanSpace.single i 1) ∂volume = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  let e : (ℝ × (Fin m → ℝ)) ≃ᵐ Ed (m + 1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
  have he_apply : ∀ (p : ℝ × (Fin m → ℝ)) (j : Fin (m + 1)),
      (e p).ofLp j = i.insertNth (α := fun _ => ℝ) p.1 p.2 j := fun p j => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hmp : MeasurePreserving e volume volume := by
    have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)
    exact (PiLp.volume_preserving_toLp (Fin (m + 1))).comp h1
  have hcont : Continuous (fun x : Ed (m + 1) => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs' : HasCompactSupport (fun x : Ed (m + 1) => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
    (hcs.fderiv ℝ).comp_left (g := fun L : Ed (m + 1) →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
  have hint : Integrable (fun x : Ed (m + 1) => fderiv ℝ g x (EuclideanSpace.single i 1)) volume :=
    hcont.integrable_of_hasCompactSupport hcs'
  have hint_e : Integrable (fun p : ℝ × (Fin m → ℝ) => fderiv ℝ g (e p) (EuclideanSpace.single i 1))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [← hmp.integral_comp e.measurableEmbedding (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)),
    Measure.volume_eq_prod, integral_prod_symm _ hint_e]
  obtain ⟨R0, hR0⟩ := hcs.isBounded.subset_closedBall (0 : Ed (m + 1))
  let R : ℝ := max R0 0 + 1
  have hR_pos : 0 < R := by positivity
  have hg_zero : ∀ x : Ed (m + 1), R ≤ ‖x‖ → g x = 0 := fun x hx => by
    have hnot : x ∉ tsupport g := fun hm => by
      have h1 : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hm
      have : R0 < R := by simp only [R]; linarith [le_max_left R0 0]
      linarith
    exact image_eq_zero_of_notMem_tsupport hnot
  have hslice_zero : ∀ y : Fin m → ℝ,
      ∫ t : ℝ, fderiv ℝ g (e (t, y)) (EuclideanSpace.single i 1) ∂volume = 0 := by
    intro y
    have he_add : ∀ t : ℝ, e (t, y) = e (0, y) + t • EuclideanSpace.single i 1 := by
      intro t; ext j
      rw [PiLp.add_apply, PiLp.smul_apply, he_apply, he_apply]
      refine Fin.succAboveCases i ?_ ?_ j
      · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        simp [EuclideanSpace.single]
      · intro k
        have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        simp [EuclideanSpace.single, hne]
    let h : ℝ → ℝ := fun t => g (e (t, y))
    have hh_deriv : ∀ t : ℝ, HasDerivAt h (fderiv ℝ g (e (t, y)) (EuclideanSpace.single i 1)) t := by
      intro t
      have he_d : HasDerivAt (fun s : ℝ => e (s, y)) (EuclideanSpace.single i 1) t := by
        have hfun : (fun s : ℝ => e (s, y)) = fun s => e (0, y) + s • EuclideanSpace.single i 1 :=
          funext he_add
        rw [hfun]
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)).const_add (e (0, y))
      exact (hg.differentiable one_ne_zero (e (t, y))).hasFDerivAt.comp_hasDerivAt t he_d
    have hh_zero : ∀ t : ℝ, R ≤ |t| → h t = 0 := fun t ht => by
      apply hg_zero
      have hcoord : |t| ≤ ‖e (t, y)‖ := by
        have h1 := PiLp.norm_apply_le (e (t, y)) i
        rw [he_apply, Fin.insertNth_apply_same, Real.norm_eq_abs] at h1
        exact h1
      exact ht.trans hcoord
    have hderiv_zero : ∀ t : ℝ, t ∉ Set.Icc (-R) R → deriv h t = 0 := by
      intro t ht
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have hev : h =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        rcases ht with hlt | hgt
        · filter_upwards [gt_mem_nhds hlt] with s hs
          exact hh_zero s (by rw [abs_of_neg (by linarith)]; linarith)
        · filter_upwards [lt_mem_nhds hgt] with s hs
          exact hh_zero s (by rw [abs_of_pos (by linarith)]; linarith)
      rw [hev.deriv_eq, deriv_const]
    have hrew : (fun t : ℝ => fderiv ℝ g (e (t, y)) (EuclideanSpace.single i 1)) = deriv h :=
      funext fun t => (hh_deriv t).deriv.symm
    have hcont_line : Continuous (fun s : ℝ => e (s, y)) := by
      have hfun : (fun s : ℝ => e (s, y)) = fun s => e (0, y) + s • EuclideanSpace.single i 1 :=
        funext he_add
      rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)
    rw [hrew, ← setIntegral_eq_integral_of_forall_compl_eq_zero hderiv_zero,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_deriv_eq_sub (fun t _ => (hh_deriv t).differentiableAt)
        ((by rw [← hrew]; exact (hcont.comp hcont_line).intervalIntegrable _ _))]
    rw [hh_zero R (by rw [abs_of_pos hR_pos]), hh_zero (-R) (by rw [abs_neg, abs_of_pos hR_pos]), sub_self]
  simp_rw [hslice_zero]
  simp

theorem integral_mul_eucDiv (d : ℕ) (hd : 1 ≤ d) {v : Ed d → Ed d}
    (hv : ContDiff ℝ 1 v) (hvcs : HasCompactSupport v) {f : Ed d → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ x : Ed d, f x * eucDiv d v x ∂volume =
      - ∑ i : Fin d, ∫ x : Ed d, fderiv ℝ f x (EuclideanSpace.single i 1) * (v x).ofLp i ∂volume := by
  have hint_a : ∀ i : Fin d, Integrable (fun x : Ed d => f x * (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i) volume := by
    intro i
    have hcont : Continuous (fun x : Ed d => f x * (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i) :=
      hf.continuous.mul ((edProj d i).continuous.comp ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    have hcs : HasCompactSupport (fun x : Ed d => f x * (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i) :=
      ((hvcs.fderiv ℝ).comp_left
        (g := fun L : Ed d →L[ℝ] Ed d => (L (EuclideanSpace.single i 1)).ofLp i) rfl).mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_b : ∀ i : Fin d, Integrable (fun x : Ed d => fderiv ℝ f x (EuclideanSpace.single i 1) * (v x).ofLp i) volume := by
    intro i
    have hcont : Continuous (fun x : Ed d => fderiv ℝ f x (EuclideanSpace.single i 1) * (v x).ofLp i) :=
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul ((edProj d i).continuous.comp hv.continuous)
    have hcs : HasCompactSupport (fun x : Ed d => fderiv ℝ f x (EuclideanSpace.single i 1) * (v x).ofLp i) :=
      (hvcs.comp_left (g := edProj d i) (map_zero (edProj d i))).mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  have hcoord : ∀ i : Fin d,
      ∫ x : Ed d, f x * (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i ∂volume +
        ∫ x : Ed d, fderiv ℝ f x (EuclideanSpace.single i 1) * (v x).ofLp i ∂volume = 0 := by
    intro i
    let g : Ed d → ℝ := fun x => f x * (v x).ofLp i
    have hg : ContDiff ℝ 1 g := hf.mul ((edProj d i).contDiff.comp hv)
    have hgcs : HasCompactSupport g :=
      (hvcs.comp_left (g := edProj d i) (map_zero (edProj d i))).mul_left
    have hderiv : ∀ x : Ed d, fderiv ℝ g x (EuclideanSpace.single i 1) =
        f x * (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i +
          fderiv ℝ f x (EuclideanSpace.single i 1) * (v x).ofLp i := by
      intro x
      have hf' := (hf.differentiable one_ne_zero x).hasFDerivAt
      have hv' := (edProj d i).hasFDerivAt.comp x (hv.differentiable one_ne_zero x).hasFDerivAt
      have hmul := hf'.fun_mul hv'
      have happ := congrArg (fun L : Ed d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hmul.fderiv
      simpa [g, edProj_apply, add_comm, mul_comm] using happ
    rw [← integral_add (hint_a i) (hint_b i)]
    simp_rw [← hderiv]
    exact integral_fderiv_single_eq_zero hd hg hgcs i
  have hsum : ∫ x : Ed d, f x * eucDiv d v x ∂volume =
      ∑ i : Fin d, ∫ x : Ed d, f x * (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i ∂volume := by
    simp_rw [eucDiv, Finset.mul_sum]
    exact integral_finsetSum Finset.univ fun i _ => hint_a i
  rw [hsum]
  have htot : (∑ i : Fin d, ∫ x : Ed d, f x * (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i ∂volume) +
      (∑ i : Fin d, ∫ x : Ed d, fderiv ℝ f x (EuclideanSpace.single i 1) * (v x).ofLp i ∂volume) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => hcoord i
  linarith

theorem integral_eucDiv_eq_zero (d : ℕ) (hd : 1 ≤ d) {v : Ed d → Ed d}
    (hv : ContDiff ℝ 1 v) (hvcs : HasCompactSupport v) :
    ∫ x : Ed d, eucDiv d v x ∂volume = 0 := by
  have h := integral_mul_eucDiv d hd hv hvcs (contDiff_const (c := (1 : ℝ)))
  simp at h
  exact h

/-! ### 1D-Inductive Divergence Right-Inverse -/

private lemma norm_iteratedFDeriv_comp_affine_le
    {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E' → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (L : E →L[ℝ] E') (b : E') (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => f (L y + b)) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x + b)‖ * ‖L‖ ^ j := by
  have heq : (fun y => f (L y + b)) = (fun z => f (z + b)) ∘ L := rfl
  have hf_shift : ContDiff ℝ (⊤ : ℕ∞) (fun z => f (z + b)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [heq, L.iteratedFDeriv_comp_right hf_shift x (by simp), iteratedFDeriv_comp_add_right]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by simp)

private lemma norm_iteratedFDeriv_setIntegral_Icc_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : E → ℝ → F} (hH : ContDiff ℝ (⊤ : ℕ∞) H.uncurry)
    {a b : ℝ} (hab : a ≤ b) (j : ℕ) (x₀ : E) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ s ∈ Set.Icc a b, ‖iteratedFDeriv ℝ j (fun y => H y s) x₀‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun x => ∫ s in Set.Icc a b, H x s ∂volume) x₀‖ ≤ (b - a) * M := by
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  have hexC : ∀ i : ℕ, ∃ C : ℝ, ∀ p ∈ Metric.closedBall x₀ 1 ×ˢ Set.Icc a b,
      ‖ftaylorSeries ℝ H.uncurry p i‖ ≤ C := fun i =>
    hK.exists_bound_of_continuousOn (hH.continuous_iteratedFDeriv (by simp)).continuousOn
  choose C hC using hexC
  have hft : HasFTaylorSeriesUpToOn (j : ℕ∞) H.uncurry (ftaylorSeries ℝ H.uncurry)
      (Metric.ball x₀ 1 ×ˢ Set.Icc a b) :=
    ((contDiff_iff_ftaylorSeries.mp (hH.of_le (by simp : ((j : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))).hasFTaylorSeriesUpToOn _).mono
      (subset_univ _)
  have hint_ft := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (C := C)
    (μ := volume) (Metric.isOpen_ball (x := x₀) (ε := 1)) isCompact_Icc.isSeparable
    measurableSet_Icc (by simp) hft (fun x hx s hs i _ =>
      hC i (x, s) ⟨Metric.ball_subset_closedBall hx, hs⟩)
  have heq_j : iteratedFDeriv ℝ j (fun x => ∫ s in Set.Icc a b, H x s ∂volume) x₀ =
      ∫ s in Set.Icc a b, (ftaylorSeries ℝ H.uncurry (x₀, s) j).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) ∂volume := by
    have hx₀ : x₀ ∈ Metric.ball x₀ 1 := Metric.mem_ball_self zero_lt_one
    rw [← iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hx₀,
      ← hint_ft.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl Metric.isOpen_ball.uniqueDiffOn hx₀]
  rw [heq_j]
  have hintegrand : ∀ s : ℝ,
      (ftaylorSeries ℝ H.uncurry (x₀, s) j).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) = iteratedFDeriv ℝ j (fun y => H y s) x₀ := by
    intro s
    have hfun : (fun y : E => H y s) = (fun z : E × ℝ => H.uncurry (z + ((0 : E), s))) ∘
        ContinuousLinearMap.inl ℝ E ℝ := by
      funext y; simp [Function.uncurry]
    have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun z : E × ℝ => H.uncurry (z + ((0 : E), s))) :=
      hH.comp (contDiff_id.add contDiff_const)
    rw [hfun, (ContinuousLinearMap.inl ℝ E ℝ).iteratedFDeriv_comp_right hshift x₀ (by simp),
      iteratedFDeriv_comp_add_right]
    simp [ftaylorSeries]
  simp_rw [hintegrand]
  have hnorm_le := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc a b) (C := M)
    (measure_Icc_lt_top (μ := volume)) (fun s hs => hbound s hs)
  rw [Real.volume_real_Icc_of_le hab, mul_comm] at hnorm_le
  exact hnorm_le

private lemma iteratedFDeriv_eq_zero_of_eventuallyEq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} (hf : f =ᶠ[𝓝 x₀] 0) (j : ℕ) :
    iteratedFDeriv ℝ j f x₀ = 0 := by
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hf j).eq_of_nhds]
  ext v
  induction j with
  | zero => simp
  | succ k _ => simp

private def initEd (m : ℕ) : Ed (m + 1) →L[ℝ] Ed m :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin m => edProj (m + 1) i.castSucc)

private def lastEd (m : ℕ) : Ed (m + 1) →L[ℝ] ℝ :=
  edProj (m + 1) (Fin.last m)

private def snocLeft (m : ℕ) : Ed m →ₗᵢ[ℝ] Ed (m + 1) where
  toLinearMap :=
    { toFun := fun u => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => u.ofLp i) (0 : ℝ))
      map_add' := fun u v => by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
      map_smul' := fun c u => by ext j; refine Fin.lastCases ?_ ?_ j <;> simp }
  norm_map' := fun u => by
    change ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => u.ofLp i) (0 : ℝ))‖ = ‖u‖
    have hsq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => u.ofLp i) (0 : ℝ))‖ ^ 2 =
        ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => u.ofLp i) (0 : ℝ))),
      norm_nonneg u]

private lemma snocLeft_last (m : ℕ) (u : Ed m) :
    (snocLeft m u).ofLp (Fin.last m) = 0 := by simp [snocLeft]

private lemma snocLeft_castSucc (m : ℕ) (u : Ed m) (i : Fin m) :
    (snocLeft m u).ofLp i.castSucc = u.ofLp i := by simp [snocLeft]

private def snocEd (m : ℕ) (x' : Ed m) (t : ℝ) : Ed (m + 1) :=
  snocLeft m x' + t • EuclideanSpace.single (Fin.last m) 1

private lemma initEd_apply (m : ℕ) (x : Ed (m + 1)) (i : Fin m) :
    (initEd m x).ofLp i = x.ofLp i.castSucc := rfl

private lemma lastEd_apply (m : ℕ) (x : Ed (m + 1)) :
    lastEd m x = x.ofLp (Fin.last m) := rfl

private lemma snocEd_castSucc (m : ℕ) (x' : Ed m) (t : ℝ) (i : Fin m) :
    (snocEd m x' t).ofLp i.castSucc = x'.ofLp i := by
  have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
  simp [snocEd, snocLeft_castSucc, EuclideanSpace.single, hne]

private lemma snocEd_last (m : ℕ) (x' : Ed m) (t : ℝ) :
    (snocEd m x' t).ofLp (Fin.last m) = t := by
  simp [snocEd, snocLeft_last, EuclideanSpace.single]

private lemma snocEd_init_last (m : ℕ) (x : Ed (m + 1)) :
    snocEd m (initEd m x) (lastEd m x) = x := by
  ext j; refine Fin.lastCases ?_ ?_ j
  · rw [snocEd_last, lastEd_apply]
  · intro i; rw [snocEd_castSucc, initEd_apply]

private lemma norm_initEd_le_one (m : ℕ) : ‖initEd m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖initEd m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [initEd_apply, le_add_iff_nonneg_right]
    positivity
  nlinarith [norm_nonneg (initEd m x), norm_nonneg x]

private lemma norm_lastEd_le_one (m : ℕ) : ‖lastEd m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le x (Fin.last m)

private lemma norm_iteratedFDeriv_mul_affine_le {m k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {F : Ed (m + 1) → ℝ} (hF_s : ContDiff ℝ (⊤ : ℕ∞) F)
    {x : Ed (m + 1)} (hx : |lastEd m x| ≤ 1)
    (hF_bd : ∀ q ≤ k, ‖iteratedFDeriv ℝ q F x‖ ≤ B)
    {j : ℕ} (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j (fun y => (lastEd m y + 1) * F y) x‖ ≤ (2 + (k : ℝ)) * B := by
  let a : Ed (m + 1) → ℝ := fun y => lastEd m y + 1
  have ha_s : ContDiff ℝ (⊤ : ℕ∞) a := (lastEd m).contDiff.add contDiff_const
  have ha0 : ‖iteratedFDeriv ℝ 0 a x‖ ≤ 2 := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    rw [abs_le] at hx ⊢; constructor <;> linarith
  have ha1 : ‖iteratedFDeriv ℝ 1 a x‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_one]
    have hfd : fderiv ℝ a x = lastEd m := by
      have h1 := ((lastEd m).hasFDerivAt (x := x)).add (hasFDerivAt_const (1 : ℝ) x)
      rw [add_zero] at h1
      exact h1.fderiv
    rw [hfd]; exact norm_lastEd_le_one m
  have ha_ge2 : ∀ r, 2 ≤ r → iteratedFDeriv ℝ r a x = 0 := by
    intro r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    have hfd_eq : fderiv ℝ a = fun _ => lastEd m := funext fun y => by
      have h1 := ((lastEd m).hasFDerivAt (x := y)).add (hasFDerivAt_const (1 : ℝ) y)
      rw [add_zero] at h1
      exact h1.fderiv
    rw [show r' + 2 = (r' + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply, hfd_eq, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r'),
      Pi.zero_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ (r' + 1) (Ed (m + 1)) ℝ).symm.map_zero
  refine (norm_iteratedFDeriv_mul_le ha_s hF_s x (n := j) (by simp)).trans ?_
  cases j with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero]
    calc ‖iteratedFDeriv ℝ 0 a x‖ * ‖iteratedFDeriv ℝ 0 F x‖
        ≤ 2 * B := mul_le_mul ha0 (hF_bd 0 (Nat.zero_le k)) (norm_nonneg _) (by norm_num)
      _ ≤ (2 + (k : ℝ)) * B := by nlinarith
  | succ j' =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ r ∈ Finset.range j', ((j' + 1).choose (r + 2) : ℝ) *
        ‖iteratedFDeriv ℝ (r + 2) a x‖ * ‖iteratedFDeriv ℝ (j' + 1 - (r + 2)) F x‖ = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [ha_ge2 (r + 2) (by omega), norm_zero, mul_zero, zero_mul]
    rw [hrest, zero_add]
    have h01 : (0 : ℕ) + 1 = 1 := rfl
    simp only [h01, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    have hterm0 : ‖iteratedFDeriv ℝ 0 a x‖ * ‖iteratedFDeriv ℝ (j' + 1) F x‖ ≤ 2 * B :=
      mul_le_mul ha0 (hF_bd (j' + 1) hj) (norm_nonneg _) (by norm_num)
    have hterm1 : ((j' + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 a x‖ * ‖iteratedFDeriv ℝ j' F x‖ ≤
        (k : ℝ) * B := by
      have hjk : ((j' + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
      calc ((j' + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 a x‖ * ‖iteratedFDeriv ℝ j' F x‖
          ≤ (k : ℝ) * 1 * B :=
            mul_le_mul (mul_le_mul hjk ha1 (norm_nonneg _) (by positivity))
              (hF_bd j' (by omega)) (norm_nonneg _) (by positivity)
        _ = (k : ℝ) * B := by ring
    change ((j' + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 a x‖ * ‖iteratedFDeriv ℝ j' F x‖ +
        ‖iteratedFDeriv ℝ 0 a x‖ * ‖iteratedFDeriv ℝ (j' + 1) F x‖ ≤ (2 + (k : ℝ)) * B
    linarith

private def antiderivLastCoordFn (m : ℕ) (h : Ed (m + 1) → ℝ) (x : Ed (m + 1)) : ℝ :=
  ∫ s in (-1 : ℝ)..(lastEd m x), h (snocEd m (initEd m x) s)

private lemma antiderivLastCoordFn_supp (m : ℕ) {h : Ed (m + 1) → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hsupp : ∀ x : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x.ofLp i|) → h x = 0)
    (hmean : ∀ x' : Ed m, ∫ s in Set.Icc (-1 : ℝ) 1, h (snocEd m x' s) ∂volume = 0) :
    ∀ x : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x.ofLp i|) → antiderivLastCoordFn m h x = 0 := by
  rintro x ⟨i, hi⟩
  refine Fin.lastCases ?_ ?_ i hi
  · intro hlast
    rcases le_or_gt (x.ofLp (Fin.last m)) (-1) with hle | hgt
    · have hz : ∫ s in (-1 : ℝ)..(lastEd m x), h (snocEd m (initEd m x) s) =
          ∫ _s in (-1 : ℝ)..(lastEd m x), (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => by
          apply hsupp; refine ⟨Fin.last m, ?_⟩
          rw [snocEd_last]; rw [lastEd_apply, Set.uIcc_of_ge hle] at hs
          rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]
      unfold antiderivLastCoordFn
      rw [hz, intervalIntegral.integral_zero]
    · have hge : 1 ≤ x.ofLp (Fin.last m) := by
        rcases le_total 0 (x.ofLp (Fin.last m)) with h0 | h0
        · rwa [abs_of_nonneg h0] at hlast
        · rw [abs_of_nonpos h0] at hlast; linarith
      have hcont_s : Continuous (fun s : ℝ => h (snocEd m (initEd m x) s)) :=
        hh.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_s.intervalIntegrable (μ := volume) (-1) 1)
        (hcont_s.intervalIntegrable (μ := volume) 1 (lastEd m x))
      unfold antiderivLastCoordFn
      rw [← hsplit]
      have hpart1 : ∫ s in (-1 : ℝ)..1, h (snocEd m (initEd m x) s) = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact hmean (initEd m x)
      have hpart2 : ∫ s in (1 : ℝ)..(lastEd m x), h (snocEd m (initEd m x) s) = 0 := by
        have hz : ∫ s in (1 : ℝ)..(lastEd m x), h (snocEd m (initEd m x) s) =
            ∫ _s in (1 : ℝ)..(lastEd m x), (0 : ℝ) :=
          intervalIntegral.integral_congr fun s hs => by
            apply hsupp; refine ⟨Fin.last m, ?_⟩
            rw [snocEd_last]; rw [lastEd_apply, Set.uIcc_of_le hge] at hs
            rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1
        rw [hz, intervalIntegral.integral_zero]
      rw [hpart1, hpart2, add_zero]
  · intro i' hi'
    have hz : ∫ s in (-1 : ℝ)..(lastEd m x), h (snocEd m (initEd m x) s) =
        ∫ _s in (-1 : ℝ)..(lastEd m x), (0 : ℝ) :=
      intervalIntegral.integral_congr fun s _ => by
        apply hsupp; refine ⟨i'.castSucc, ?_⟩; rwa [snocEd_castSucc, initEd_apply]
    unfold antiderivLastCoordFn
    rw [hz, intervalIntegral.integral_zero]

private lemma antiderivLastCoordFn_deriv (m : ℕ) {h : Ed (m + 1) → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hV_smooth : ContDiff ℝ (⊤ : ℕ∞) (antiderivLastCoordFn m h)) (x : Ed (m + 1)) :
    fderiv ℝ (antiderivLastCoordFn m h) x (EuclideanSpace.single (Fin.last m) 1) = h x := by
  have hline : ∀ t : ℝ, antiderivLastCoordFn m h (x + t • EuclideanSpace.single (Fin.last m) 1) =
      ∫ s in (-1 : ℝ)..(lastEd m x + t), h (snocEd m (initEd m x) s) := by
    intro t
    have hinit : initEd m (x + t • EuclideanSpace.single (Fin.last m) 1) = initEd m x := by
      ext i; have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      rw [initEd_apply, initEd_apply, PiLp.add_apply, PiLp.smul_apply]
      simp [EuclideanSpace.single, hne]
    have hlast : lastEd m (x + t • EuclideanSpace.single (Fin.last m) 1) = lastEd m x + t := by
      rw [lastEd_apply, lastEd_apply, PiLp.add_apply, PiLp.smul_apply]
      simp [EuclideanSpace.single]
    unfold antiderivLastCoordFn
    rw [hinit, hlast]
  have hcont_s : Continuous (fun s : ℝ => h (snocEd m (initEd m x) s)) :=
    hh.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hftc : HasDerivAt (fun t : ℝ => ∫ s in (-1 : ℝ)..(lastEd m x + t), h (snocEd m (initEd m x) s))
      (h (snocEd m (initEd m x) (lastEd m x))) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => ∫ s in (-1 : ℝ)..u, h (snocEd m (initEd m x) s))
        (h (snocEd m (initEd m x) (lastEd m x))) (lastEd m x + 0) := by
      rw [add_zero]
      exact intervalIntegral.integral_hasDerivAt_right
        (hcont_s.intervalIntegrable (μ := volume) (-1) (lastEd m x))
        (hcont_s.stronglyMeasurableAtFilter volume (𝓝 (lastEd m x))) hcont_s.continuousAt
    have h2 := h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (lastEd m x))
    rw [mul_one] at h2
    exact h2
  have hcomp : HasDerivAt (fun t : ℝ => antiderivLastCoordFn m h (x + t • EuclideanSpace.single (Fin.last m) 1))
      (fderiv ℝ (antiderivLastCoordFn m h) x (EuclideanSpace.single (Fin.last m) 1)) 0 := by
    have hdir : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single (Fin.last m) 1)
        (EuclideanSpace.single (Fin.last m) 1) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (Fin.last m) 1)).const_add x
      rw [one_smul] at h1
      exact h1
    have hV_at : HasFDerivAt (antiderivLastCoordFn m h) (fderiv ℝ (antiderivLastCoordFn m h) x)
        (x + (0 : ℝ) • EuclideanSpace.single (Fin.last m) 1) := by
      rw [zero_smul, add_zero]
      exact (hV_smooth.differentiable (by simp) x).hasFDerivAt
    exact hV_at.comp_hasDerivAt 0 hdir
  rw [show (fun t : ℝ => antiderivLastCoordFn m h (x + t • EuclideanSpace.single (Fin.last m) 1)) =
    fun t => ∫ s in (-1 : ℝ)..(lastEd m x + t), h (snocEd m (initEd m x) s) from funext hline] at hcomp
  rw [hcomp.unique hftc, snocEd_init_last]

private lemma antiderivLastCoord (m k : ℕ) {B : ℝ} (hB : 0 ≤ B) {h : Ed (m + 1) → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hsupp : ∀ x : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x.ofLp i|) → h x = 0)
    (hmean : ∀ x' : Ed m, ∫ s in Set.Icc (-1 : ℝ) 1, h (snocEd m x' s) ∂volume = 0)
    (hderiv : ∀ j ≤ k, ∀ x : Ed (m + 1), ‖iteratedFDeriv ℝ j h x‖ ≤ B) :
    ∃ V : Ed (m + 1) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) V ∧
      (∀ x : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x.ofLp i|) → V x = 0) ∧
      (∀ x : Ed (m + 1), fderiv ℝ V x (EuclideanSpace.single (Fin.last m) 1) = h x) ∧
      (∀ j ≤ k, ∀ x : Ed (m + 1), ‖iteratedFDeriv ℝ j V x‖ ≤ (2 + (k : ℝ)) * B) := by
  let L_u : ℝ → (Ed (m + 1) →L[ℝ] Ed (m + 1)) := fun u =>
    (snocLeft m).toContinuousLinearMap.comp (initEd m) +
      (u • lastEd m).smulRight (EuclideanSpace.single (Fin.last m) 1)
  have hL_norm : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖L_u u‖ ≤ 1 := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖L_u u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m, ‖(L_u u x).ofLp i.castSucc‖ ^ 2 = ‖x.ofLp i.castSucc‖ ^ 2 := by
        intro i
        have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
        simp [L_u, snocLeft_castSucc, initEd_apply, EuclideanSpace.single, hne]
      have hlast : ‖(L_u u x).ofLp (Fin.last m)‖ ^ 2 ≤ ‖x.ofLp (Fin.last m)‖ ^ 2 := by
        have hval : (L_u u x).ofLp (Fin.last m) = u * x.ofLp (Fin.last m) := by
          simp [L_u, snocLeft_last, lastEd_apply, EuclideanSpace.single]
        rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
        have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        nlinarith [sq_nonneg (x.ofLp (Fin.last m))]
      rw [Finset.sum_congr rfl fun i _ => hcast i]
      linarith
    nlinarith [norm_nonneg (L_u u x), norm_nonneg x]
  let A : Ed (m + 1) → ℝ → Ed (m + 1) := fun x u =>
    L_u u x + (u - 1) • EuclideanSpace.single (Fin.last m) 1
  have hA_eq : ∀ x u, A x u = snocEd m (initEd m x) (-1 + (lastEd m x + 1) * u) := by
    intro x u; ext j; refine Fin.lastCases ?_ ?_ j
    · simp only [A, L_u, snocEd_last, PiLp.add_apply, PiLp.smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        LinearIsometry.coe_toContinuousLinearMap, snocLeft_last, EuclideanSpace.single,
        PiLp.single_apply, ite_true, smul_eq_mul, mul_one, zero_add]
      ring
    · intro i
      have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      simp [A, L_u, snocEd_castSucc, snocLeft_castSucc, initEd_apply, EuclideanSpace.single, hne]
  let F : Ed (m + 1) → ℝ := fun x => ∫ u in Set.Icc (0 : ℝ) 1, h (A x u) ∂volume
  have hV_eq : ∀ x : Ed (m + 1), antiderivLastCoordFn m h x = (lastEd m x + 1) * F x := by
    intro x
    have hsub := intervalIntegral.smul_integral_comp_add_mul
      (f := fun s => h (snocEd m (initEd m x) s)) (a := (0 : ℝ)) (b := 1) (lastEd m x + 1) (-1)
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hsub
    have hlim : -1 + (lastEd m x + 1) = lastEd m x := by ring
    rw [hlim] at hsub
    rw [show antiderivLastCoordFn m h x = ∫ s in (-1 : ℝ)..(lastEd m x), h (snocEd m (initEd m x) s) from rfl, ← hsub,
      intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun u _ => by rw [hA_eq]
  have hA_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry A) := by
    have hfun : Function.uncurry A = fun p : Ed (m + 1) × ℝ =>
        (snocLeft m).toContinuousLinearMap (initEd m p.1) +
          (p.2 * lastEd m p.1 + (p.2 - 1)) • EuclideanSpace.single (Fin.last m) 1 := by
      funext ⟨x, u⟩
      simp only [Function.uncurry, A, L_u, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, add_assoc, ← add_smul]
    rw [hfun]
    exact (((snocLeft m).toContinuousLinearMap.comp (initEd m)).contDiff.comp contDiff_fst).add
      (((contDiff_snd.mul ((lastEd m).contDiff.comp contDiff_fst)).add
        (contDiff_snd.sub contDiff_const)).smul contDiff_const)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    (hh.comp hA_smooth).parametric_integral isCompact_Icc subset_rfl (by simp)
  have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) (antiderivLastCoordFn m h) := by
    have hfun : antiderivLastCoordFn m h = fun x => (lastEd m x + 1) * F x := funext hV_eq
    rw [hfun]
    exact ((lastEd m).contDiff.add contDiff_const).mul hF_smooth
  have hV_supp := antiderivLastCoordFn_supp m hh hsupp hmean
  have hV_deriv := antiderivLastCoordFn_deriv m hh hV_smooth
  have hHA_s : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun y u => h (A y u)) := hh.comp hA_smooth
  have hV_bound : ∀ j ≤ k, ∀ x : Ed (m + 1), ‖iteratedFDeriv ℝ j (antiderivLastCoordFn m h) x‖ ≤ (2 + (k : ℝ)) * B := by
    intro j hj x
    by_cases hx : |lastEd m x| ≤ 1
    · have hF_bd : ∀ q ≤ k, ‖iteratedFDeriv ℝ q F x‖ ≤ B := by
        intro q hq
        have h1 := norm_iteratedFDeriv_setIntegral_Icc_le (H := fun y u => h (A y u))
          hHA_s zero_le_one q x hB (fun u hu => by
            have hcomp := norm_iteratedFDeriv_comp_affine_le hh (L_u u)
              ((u - 1) • EuclideanSpace.single (Fin.last m) 1) q x
            have hpow : ‖L_u u‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) (hL_norm u hu)
            calc ‖iteratedFDeriv ℝ q (fun y => h (A y u)) x‖
                ≤ ‖iteratedFDeriv ℝ q h (A x u)‖ * ‖L_u u‖ ^ q := hcomp
              _ ≤ B * 1 := mul_le_mul (hderiv q hq (A x u)) hpow (by positivity) hB
              _ = B := mul_one B)
        have h1' : (1 - (0 : ℝ)) * B = B := by ring
        rw [h1'] at h1
        exact h1
      rw [show antiderivLastCoordFn m h = fun y => (lastEd m y + 1) * F y from funext hV_eq]
      exact norm_iteratedFDeriv_mul_affine_le hB hF_smooth hx hF_bd hj
    · push Not at hx
      have hopen : IsOpen {y : Ed (m + 1) | 1 < |lastEd m y|} :=
        isOpen_lt continuous_const (continuous_abs.comp (lastEd m).continuous)
      have hev : antiderivLastCoordFn m h =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact hV_supp y ⟨Fin.last m, le_of_lt hy⟩
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev j, norm_zero]
      positivity
  exact ⟨antiderivLastCoordFn m h, hV_smooth, hV_supp, hV_deriv, hV_bound⟩

private lemma exists_bump_deriv_bound {η : ℝ → ℝ} (hη_s : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_supp : ∀ t, 1 / 2 ≤ |t| → η t = 0) (k : ℕ) :
    ∃ M > 0, ∀ r ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ r η t‖ ≤ M := by
  have hex_r : ∀ r : ℕ, ∃ M_r : ℝ, ∀ t : ℝ, ‖iteratedFDeriv ℝ r η t‖ ≤ M_r := by
    intro r
    have hcont : Continuous (iteratedFDeriv ℝ r η) := hη_s.continuous_iteratedFDeriv (by simp)
    obtain ⟨M_r, hM_r⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M_r 0, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · exact (hM_r t ht).trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have hev : η =ᶠ[𝓝 t] 0 := by
        rcases ht with hlt | hgt
        · filter_upwards [gt_mem_nhds hlt] with s hs
          exact hη_supp s (by rw [abs_of_neg (by linarith)]; linarith)
        · filter_upwards [lt_mem_nhds hgt] with s hs
          exact hη_supp s (by rw [abs_of_pos (by linarith)]; linarith)
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev r, norm_zero]
      exact le_max_right _ _
  choose M_r hM_r using hex_r
  refine ⟨(Finset.range (k + 1)).sup' ⟨0, by simp⟩ (fun r => max (M_r r) 1), ?_, fun r hr t => ?_⟩
  · exact lt_of_lt_of_le zero_lt_one
      ((le_max_right (M_r 0) 1).trans (Finset.le_sup' (fun r => max (M_r r) 1) (by simp)))
  · exact (hM_r r t).trans
      ((le_max_left _ 1).trans (Finset.le_sup' (fun r => max (M_r r) 1)
        (Finset.mem_range.mpr (by omega))))

private lemma hasCompactSupport_of_box {n : ℕ} (hn : 1 ≤ n) {ψ : Ed n → ℝ}
    (hsupp : ∀ x : Ed n, (∃ i : Fin n, 1 ≤ |x.ofLp i|) → ψ x = 0) :
    HasCompactSupport ψ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed n) (n : ℝ))
    fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin n, |x.ofLp i| ≤ 1 := by
    intro i; by_contra hgt; push Not at hgt
    exact hx (hsupp x ⟨i, hgt.le⟩)
  have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]; nlinarith [hcoord i, abs_nonneg (x.ofLp i)]
      _ = (n : ℝ) := by simp
  have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq2 : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  exact le_of_sq_le_sq hsq2 (by positivity)

private def snocMeasEquiv (n : ℕ) : (Ed n × ℝ) ≃ᵐ Ed (n + 1) :=
  ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans
    ((MeasurableEquiv.prodComm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))))

private lemma volume_preserving_snocMeasEquiv (n : ℕ) :
    MeasurePreserving (snocMeasEquiv n) (volume.prod volume) volume := by
  have h1 := (PiLp.volume_preserving_ofLp (Fin n)).prod (MeasurePreserving.id (volume : Measure ℝ))
  have h2 := Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → ℝ)))
    (ν := (volume : Measure ℝ))
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  have h4 := PiLp.volume_preserving_toLp (Fin (n + 1))
  exact h4.comp (h3.comp (h2.comp h1))

private lemma snocEd_eq_snocMeasEquiv (n : ℕ) (p : Ed n × ℝ) :
    snocEd n p.1 p.2 = snocMeasEquiv n p := by
  rcases p with ⟨x', s⟩
  ext j
  refine Fin.lastCases ?_ ?_ j
  · rw [snocEd_last]
    simp [snocMeasEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.prodComm,
      MeasurableEquiv.prodCongr, MeasurableEquiv.refl]
  · intro i
    rw [snocEd_castSucc]
    have h : (snocMeasEquiv n (x', s)).ofLp i.castSucc =
        (Fin.last n).insertNth (α := fun _ => ℝ) s x'.ofLp i.castSucc := by
      simp [snocMeasEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.prodComm,
        MeasurableEquiv.prodCongr, MeasurableEquiv.refl]
    rw [h, ← congrFun Fin.succAbove_last i, Fin.insertNth_apply_succAbove]

private lemma norm_iteratedFDeriv_smul_eta_le {m k : ℕ} {M_η B_w : ℝ} (hM_η : 0 ≤ M_η) (hBw : 0 ≤ B_w)
    {η : ℝ → ℝ} (hη_s : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bd : ∀ r ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ r η t‖ ≤ M_η)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Ed (m + 1) → F} (hw_s : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_bd : ∀ q ≤ k, ∀ x' : Ed (m + 1), ‖iteratedFDeriv ℝ q w x'‖ ≤ B_w)
    {j : ℕ} (hj : j ≤ k) (x : Ed (m + 2)) :
    ‖iteratedFDeriv ℝ j (fun y => η (lastEd (m + 1) y) • w (initEd (m + 1) y)) x‖ ≤
      (2 ^ k : ℝ) * M_η * B_w := by
  have hη_c : ContDiff ℝ (⊤ : ℕ∞) (fun y : Ed (m + 2) => η (lastEd (m + 1) y)) :=
    hη_s.comp (lastEd (m + 1)).contDiff
  have hw_c : ContDiff ℝ (⊤ : ℕ∞) (fun y : Ed (m + 2) => w (initEd (m + 1) y)) :=
    hw_s.comp (initEd (m + 1)).contDiff
  refine (norm_iteratedFDeriv_smul_le hη_c hw_c x (n := j) (by simp)).trans ?_
  have hsum_le : ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
      ‖iteratedFDeriv ℝ r (fun y => η (lastEd (m + 1) y)) x‖ *
      ‖iteratedFDeriv ℝ (j - r) (fun y => w (initEd (m + 1) y)) x‖ ≤
      ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (M_η * B_w) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hη_r : ‖iteratedFDeriv ℝ r (fun y => η (lastEd (m + 1) y)) x‖ ≤ M_η := by
      have h1 := norm_iteratedFDeriv_comp_affine_le hη_s (lastEd (m + 1)) 0 r x
      simp only [add_zero] at h1
      calc _ ≤ ‖iteratedFDeriv ℝ r η (lastEd (m + 1) x)‖ * ‖lastEd (m + 1)‖ ^ r := h1
        _ ≤ M_η * 1 := mul_le_mul (hη_bd r (by omega) _)
            (pow_le_one₀ (norm_nonneg _) (norm_lastEd_le_one _)) (by positivity) hM_η
        _ = M_η := mul_one M_η
    have hw_r : ‖iteratedFDeriv ℝ (j - r) (fun y => w (initEd (m + 1) y)) x‖ ≤ B_w := by
      have h1 := norm_iteratedFDeriv_comp_affine_le hw_s (initEd (m + 1)) 0 (j - r) x
      simp only [add_zero] at h1
      calc _ ≤ ‖iteratedFDeriv ℝ (j - r) w (initEd (m + 1) x)‖ * ‖initEd (m + 1)‖ ^ (j - r) := h1
        _ ≤ B_w * 1 := mul_le_mul (hw_bd (j - r) (by omega) _)
            (pow_le_one₀ (norm_nonneg _) (norm_initEd_le_one _)) (by positivity) hBw
        _ = B_w := mul_one B_w
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hη_r hw_r (norm_nonneg _) hM_η) (by positivity)
  refine hsum_le.trans ?_
  rw [← Finset.sum_mul]
  have hbin : ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) = (2 ^ j : ℝ) := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hbin]
  have hpow : (2 ^ j : ℝ) ≤ (2 ^ k : ℝ) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  calc (2 ^ j : ℝ) * (M_η * B_w) ≤ (2 ^ k : ℝ) * (M_η * B_w) :=
        mul_le_mul_of_nonneg_right hpow (mul_nonneg hM_η hBw)
    _ = (2 ^ k : ℝ) * M_η * B_w := by ring

private lemma exists_div_right_inverse_unit_zero (k : ℕ) :
    ∃ C > 0, ∀ (B : ℝ), 0 ≤ B →
      ∀ ψ : Ed 1 → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ x : Ed 1, (∃ i : Fin 1, 1 ≤ |x.ofLp i|) → ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed 1, ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
        ∫ x : Ed 1, ψ x ∂volume = 0 →
        ∃ v : Ed 1 → Ed 1,
          ContDiff ℝ (⊤ : ℕ∞) v ∧
          (∀ x : Ed 1, (∃ i : Fin 1, 1 ≤ |x.ofLp i|) → v x = 0) ∧
          (∀ x : Ed 1, eucDiv 1 v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed 1, ‖iteratedFDeriv ℝ j v x‖ ≤ C * B) := by
  refine ⟨2 + (k : ℝ), by positivity, fun B hB ψ hψ hsupp hderiv hint => ?_⟩
  have hmean : ∀ x' : Ed 0, ∫ s in Set.Icc (-1 : ℝ) 1, ψ (snocEd 0 x' s) ∂volume = 0 := by
    intro x'
    let e0 : ℝ ≃ᵐ Ed 1 :=
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
    have hmp0 : MeasurePreserving e0 volume volume :=
      (PiLp.volume_preserving_toLp (Fin 1)).comp
        ((volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ))
    have heq0 : ∀ s : ℝ, snocEd 0 x' s = e0 s := fun s => by
      ext i; fin_cases i
      change (snocEd 0 x' s).ofLp (Fin.last 0) = (e0 s).ofLp 0
      rw [snocEd_last]
      simp [e0, MeasurableEquiv.funUnique]
    simp_rw [heq0]
    have hcompl : ∀ s : ℝ, s ∉ Set.Icc (-1 : ℝ) 1 → ψ (e0 s) = 0 := fun s hs => by
      apply hsupp; refine ⟨0, ?_⟩
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      have hval : (e0 s).ofLp 0 = s := by simp [e0, MeasurableEquiv.funUnique]
      rw [hval]
      rcases hs with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      hmp0.integral_comp e0.measurableEmbedding ψ, hint]
  obtain ⟨V, hV_s, hV_supp, hV_d, hV_bd⟩ := antiderivLastCoord 0 k hB hψ hsupp hmean hderiv
  let e0_iso : ℝ →ₗᵢ[ℝ] Ed 1 :=
    { toLinearMap := (LinearMap.id (R := ℝ) (M := ℝ)).smulRight (EuclideanSpace.single 0 1)
      norm_map' := fun t => by simp [norm_smul, EuclideanSpace.single, PiLp.norm_single] }
  refine ⟨fun x => e0_iso (V x), e0_iso.toContinuousLinearMap.contDiff.comp hV_s,
    fun x hx => by simp [hV_supp x hx], fun x => ?_, fun j hj x => ?_⟩
  · simp only [eucDiv]
    have hfd : fderiv ℝ (fun y => e0_iso (V y)) x =
        e0_iso.toContinuousLinearMap.comp (fderiv ℝ V x) :=
      (e0_iso.toContinuousLinearMap.hasFDerivAt.comp x
        (hV_s.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hfd]
    simpa [e0_iso, EuclideanSpace.single] using hV_d x
  · change ‖iteratedFDeriv ℝ j (e0_iso ∘ V) x‖ ≤ (2 + (k : ℝ)) * B
    rw [e0_iso.norm_iteratedFDeriv_comp_left hV_s.contDiffAt (by simp)]
    exact hV_bd j hj x

private lemma exists_div_right_inverse_unit_succ (m k : ℕ) {C_prev : ℝ} (hC_prev_pos : 0 < C_prev)
    (hC_prev : ∀ (B : ℝ), 0 ≤ B →
      ∀ ψ : Ed (m + 1) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ x : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x.ofLp i|) → ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed (m + 1), ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
        ∫ x : Ed (m + 1), ψ x ∂volume = 0 →
        ∃ v : Ed (m + 1) → Ed (m + 1),
          ContDiff ℝ (⊤ : ℕ∞) v ∧
          (∀ x : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x.ofLp i|) → v x = 0) ∧
          (∀ x : Ed (m + 1), eucDiv (m + 1) v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed (m + 1), ‖iteratedFDeriv ℝ j v x‖ ≤ C_prev * B)) :
    ∃ C > 0, ∀ (B : ℝ), 0 ≤ B →
      ∀ ψ : Ed (m + 2) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ x : Ed (m + 2), (∃ i : Fin (m + 2), 1 ≤ |x.ofLp i|) → ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed (m + 2), ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
        ∫ x : Ed (m + 2), ψ x ∂volume = 0 →
        ∃ v : Ed (m + 2) → Ed (m + 2),
          ContDiff ℝ (⊤ : ℕ∞) v ∧
          (∀ x : Ed (m + 2), (∃ i : Fin (m + 2), 1 ≤ |x.ofLp i|) → v x = 0) ∧
          (∀ x : Ed (m + 2), eucDiv (m + 2) v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed (m + 2), ‖iteratedFDeriv ℝ j v x‖ ≤ C * B) := by
  obtain ⟨η, hη_s, _hη_nn, hη_supp, hη_int⟩ := exists_smooth_bump_Ioo
  obtain ⟨M_η, hM_η_pos, hM_η⟩ := exists_bump_deriv_bound hη_s hη_supp k
  let B_h_fac : ℝ := 1 + 2 * (2 ^ k : ℝ) * M_η
  let C_new : ℝ := (2 ^ k : ℝ) * M_η * (2 * C_prev) + (2 + (k : ℝ)) * B_h_fac
  refine ⟨C_new, by positivity, fun B hB ψ hψ hsupp hderiv hint => ?_⟩
  let φ : Ed (m + 1) → ℝ := fun x' => ∫ s in Set.Icc (-1 : ℝ) 1, ψ (snocEd (m + 1) x' s) ∂volume
  have hsnoc_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (snocEd (m + 1))) :=
    ((snocLeft (m + 1)).toContinuousLinearMap.contDiff.comp contDiff_fst).add
      (contDiff_snd.smul contDiff_const)
  have hφ_s : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (hψ.comp hsnoc_smooth).parametric_integral isCompact_Icc subset_rfl (by simp)
  have hφ_supp : ∀ x' : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x'.ofLp i|) → φ x' = 0 := by
    rintro x' ⟨i, hi⟩
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ => ?_
    apply hsupp; refine ⟨i.castSucc, ?_⟩; rwa [snocEd_castSucc]
  have hφ_bd : ∀ j ≤ k, ∀ x' : Ed (m + 1), ‖iteratedFDeriv ℝ j φ x'‖ ≤ 2 * B := by
    intro j hj x'
    have h1 := norm_iteratedFDeriv_setIntegral_Icc_le (H := fun y s => ψ (snocEd (m + 1) y s))
      (hψ.comp hsnoc_smooth) (by norm_num : (-1 : ℝ) ≤ 1) j x' hB (fun s _ => by
        have haff := norm_iteratedFDeriv_comp_affine_le hψ (snocLeft (m + 1)).toContinuousLinearMap
          (s • EuclideanSpace.single (Fin.last (m + 1)) 1) j x'
        have hnormL : ‖(snocLeft (m + 1)).toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
            simp [(snocLeft (m + 1)).norm_map]
        calc ‖iteratedFDeriv ℝ j (fun y => ψ (snocEd (m + 1) y s)) x'‖
            ≤ ‖iteratedFDeriv ℝ j ψ (snocEd (m + 1) x' s)‖ *
              ‖(snocLeft (m + 1)).toContinuousLinearMap‖ ^ j := haff
          _ ≤ B * 1 := mul_le_mul (hderiv j hj _) (pow_le_one₀ (norm_nonneg _) hnormL) (by positivity) hB
          _ = B := mul_one B)
    linarith
  have hφ_int : ∫ x' : Ed (m + 1), φ x' ∂volume = 0 := by
    have hφ_eq_full : ∀ x' : Ed (m + 1), φ x' = ∫ s : ℝ, ψ (snocEd (m + 1) x' s) ∂volume := by
      intro x'
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
      apply hsupp; refine ⟨Fin.last (m + 1), ?_⟩
      rw [snocEd_last]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp_rw [hφ_eq_full]
    have hψ_int : Integrable ψ volume :=
      hψ.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_box (by omega) hsupp)
    have hprod_int : Integrable (fun p : Ed (m + 1) × ℝ => ψ (snocEd (m + 1) p.1 p.2))
        (volume.prod volume) := by
      simp_rw [snocEd_eq_snocMeasEquiv]
      exact ((volume_preserving_snocMeasEquiv (m + 1)).integrable_comp_emb
        (snocMeasEquiv (m + 1)).measurableEmbedding).mpr hψ_int
    rw [← integral_prod _ hprod_int]
    simp_rw [snocEd_eq_snocMeasEquiv]
    rw [(volume_preserving_snocMeasEquiv (m + 1)).integral_comp
      (snocMeasEquiv (m + 1)).measurableEmbedding ψ, hint]
  obtain ⟨w, hw_s, hw_supp, hw_div, hw_bd⟩ := hC_prev (2 * B) (by positivity) φ hφ_s hφ_supp hφ_bd hφ_int
  let h : Ed (m + 2) → ℝ := fun x => ψ x - η (lastEd (m + 1) x) * φ (initEd (m + 1) x)
  have hη_comp_s : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed (m + 2) => η (lastEd (m + 1) x)) :=
    hη_s.comp (lastEd (m + 1)).contDiff
  have hh_s : ContDiff ℝ (⊤ : ℕ∞) h := hψ.sub (hη_comp_s.mul (hφ_s.comp (initEd (m + 1)).contDiff))
  have hh_supp : ∀ x : Ed (m + 2), (∃ i : Fin (m + 2), 1 ≤ |x.ofLp i|) → h x = 0 := by
    rintro x ⟨i, hi⟩
    have hψ0 : ψ x = 0 := hsupp x ⟨i, hi⟩
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      have hη0 : η (lastEd (m + 1) x) = 0 := hη_supp (lastEd (m + 1) x) (by rw [lastEd_apply]; linarith)
      simp [h, hψ0, hη0]
    · intro i' hi'
      have hφ0 : φ (initEd (m + 1) x) = 0 := hφ_supp (initEd (m + 1) x) ⟨i', by rwa [initEd_apply]⟩
      simp [h, hψ0, hφ0]
  have hh_mean : ∀ x' : Ed (m + 1), ∫ s in Set.Icc (-1 : ℝ) 1, h (snocEd (m + 1) x' s) ∂volume = 0 := by
    intro x'
    have hη_Icc : ∫ s in Set.Icc (-1 : ℝ) 1, η s ∂volume = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h1 | h2
        · exact hη_supp s (by rw [abs_of_neg (by linarith)]; linarith)
        · exact hη_supp s (by rw [abs_of_pos (by linarith)]; linarith)]
      exact hη_int
    have hrew : ∀ s : ℝ, h (snocEd (m + 1) x' s) = ψ (snocEd (m + 1) x' s) - η s * φ x' := fun s => by
      have hinit : initEd (m + 1) (snocEd (m + 1) x' s) = x' := by
        ext i; rw [initEd_apply, snocEd_castSucc]
      simp [h, hinit, lastEd_apply, snocEd_last]
    simp_rw [hrew]
    have hcont1 : Continuous (fun s => ψ (snocEd (m + 1) x' s)) :=
      hψ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hcont2 : Continuous (fun s => η s * φ x') := hη_s.continuous.mul continuous_const
    rw [integral_sub hcont1.continuousOn.integrableOn_Icc hcont2.continuousOn.integrableOn_Icc,
      integral_mul_const, hη_Icc, one_mul, sub_self]
  have hh_bd : ∀ j ≤ k, ∀ x : Ed (m + 2), ‖iteratedFDeriv ℝ j h x‖ ≤ B_h_fac * B := by
    intro j hj x
    have hsub_fd : iteratedFDeriv ℝ j h x =
        iteratedFDeriv ℝ j ψ x -
          iteratedFDeriv ℝ j (fun y => η (lastEd (m + 1) y) * φ (initEd (m + 1) y)) x := by
      change iteratedFDeriv ℝ j (ψ - fun y => η (lastEd (m + 1) y) * φ (initEd (m + 1) y)) x = _
      exact iteratedFDeriv_sub_apply (hψ.contDiffAt.of_le (by simp))
        ((hη_comp_s.mul (hφ_s.comp (initEd (m + 1)).contDiff)).contDiffAt.of_le (by simp))
    rw [hsub_fd]
    have hprod_bd : ‖iteratedFDeriv ℝ j (fun y => η (lastEd (m + 1) y) * φ (initEd (m + 1) y)) x‖ ≤
        (2 ^ k : ℝ) * M_η * (2 * B) := by
      simpa only [smul_eq_mul] using
        norm_iteratedFDeriv_smul_eta_le hM_η_pos.le (by positivity) hη_s hM_η hφ_s hφ_bd hj x
    calc ‖iteratedFDeriv ℝ j ψ x -
            iteratedFDeriv ℝ j (fun y => η (lastEd (m + 1) y) * φ (initEd (m + 1) y)) x‖
        ≤ ‖iteratedFDeriv ℝ j ψ x‖ +
            ‖iteratedFDeriv ℝ j (fun y => η (lastEd (m + 1) y) * φ (initEd (m + 1) y)) x‖ :=
          norm_sub_le _ _
      _ ≤ B + (2 ^ k : ℝ) * M_η * (2 * B) := add_le_add (hderiv j hj x) hprod_bd
      _ = B_h_fac * B := by simp only [B_h_fac]; ring
  obtain ⟨V, hV_s, hV_supp, hV_d, hV_bd⟩ := antiderivLastCoord (m + 1) k (by positivity) hh_s hh_supp hh_mean hh_bd
  let e_last_iso : ℝ →ₗᵢ[ℝ] Ed (m + 2) :=
    { toLinearMap := (LinearMap.id (R := ℝ) (M := ℝ)).smulRight
        (EuclideanSpace.single (Fin.last (m + 1)) 1)
      norm_map' := fun t => by simp [norm_smul, EuclideanSpace.single, PiLp.norm_single] }
  let v1 : Ed (m + 2) → Ed (m + 1) := fun x => η (lastEd (m + 1) x) • w (initEd (m + 1) x)
  let v : Ed (m + 2) → Ed (m + 2) := fun x => snocLeft (m + 1) (v1 x) + e_last_iso (V x)
  have hv1_s : ContDiff ℝ (⊤ : ℕ∞) v1 := hη_comp_s.smul (hw_s.comp (initEd (m + 1)).contDiff)
  have hv_s : ContDiff ℝ (⊤ : ℕ∞) v :=
    ((snocLeft (m + 1)).toContinuousLinearMap.contDiff.comp hv1_s).add
      (e_last_iso.toContinuousLinearMap.contDiff.comp hV_s)
  refine ⟨v, hv_s, ?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩
    have hV0 : V x = 0 := hV_supp x ⟨i, hi⟩
    have hv10 : v1 x = 0 := by
      refine Fin.lastCases ?_ ?_ i hi
      · intro hlast
        have hη0 : η (lastEd (m + 1) x) = 0 := hη_supp (lastEd (m + 1) x) (by rw [lastEd_apply]; linarith)
        simp [v1, hη0]
      · intro i' hi'
        have hw0 : w (initEd (m + 1) x) = 0 := hw_supp (initEd (m + 1) x) ⟨i', by rwa [initEd_apply]⟩
        simp [v1, hw0]
    simp [v, hv10, hV0]
  · intro x
    unfold eucDiv
    rw [Fin.sum_univ_castSucc]
    have hfd_v : fderiv ℝ v x =
        (snocLeft (m + 1)).toContinuousLinearMap.comp (fderiv ℝ v1 x) +
          e_last_iso.toContinuousLinearMap.comp (fderiv ℝ V x) := by
      have h1 := (snocLeft (m + 1)).toContinuousLinearMap.hasFDerivAt.comp x
        (hv1_s.differentiable (by simp) x).hasFDerivAt
      have h2 := e_last_iso.toContinuousLinearMap.hasFDerivAt.comp x
        (hV_s.differentiable (by simp) x).hasFDerivAt
      exact (h1.fun_add h2).fderiv
    have hlast_term : (fderiv ℝ v x (EuclideanSpace.single (Fin.last (m + 1)) 1)).ofLp (Fin.last (m + 1)) =
        h x := by
      rw [hfd_v]
      simp only [add_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        PiLp.add_apply, snocLeft_last, zero_add, e_last_iso, LinearIsometry.coe_mk,
        LinearMap.smulRight_apply, LinearMap.id_apply, PiLp.smul_apply, EuclideanSpace.single,
        PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
      exact hV_d x
    have hcast_term : ∀ i : Fin (m + 1),
        (fderiv ℝ v x (EuclideanSpace.single i.castSucc 1)).ofLp i.castSucc =
          η (lastEd (m + 1) x) * (fderiv ℝ w (initEd (m + 1) x) (EuclideanSpace.single i 1)).ofLp i := by
      intro i
      have hne : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
      have hfd_v1 : fderiv ℝ v1 x (EuclideanSpace.single i.castSucc 1) =
          η (lastEd (m + 1) x) • fderiv ℝ w (initEd (m + 1) x) (EuclideanSpace.single i 1) := by
        have hη' := (hη_s.differentiable (by simp) (lastEd (m + 1) x)).hasFDerivAt.comp x
          (lastEd (m + 1)).hasFDerivAt
        have hw' := (hw_s.differentiable (by simp) (initEd (m + 1) x)).hasFDerivAt.comp x
          (initEd (m + 1)).hasFDerivAt
        have happ := congrArg (fun L : Ed (m + 2) →L[ℝ] Ed (m + 1) =>
          L (EuclideanSpace.single i.castSucc 1)) (hη'.fun_smul hw').fderiv
        have hlast0 : lastEd (m + 1) (EuclideanSpace.single i.castSucc 1) = 0 := by
          simp [lastEd_apply, EuclideanSpace.single, hne.symm]
        have hinit_e : initEd (m + 1) (EuclideanSpace.single i.castSucc 1) = EuclideanSpace.single i 1 := by
          ext k; simp [initEd_apply, EuclideanSpace.single]
        simpa [v1, hlast0, hinit_e] using happ
      rw [hfd_v]
      simp only [add_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        PiLp.add_apply, hfd_v1, snocLeft_castSucc, e_last_iso, LinearIsometry.coe_mk,
        LinearMap.smulRight_apply, LinearMap.id_apply, PiLp.smul_apply, EuclideanSpace.single,
        PiLp.single_apply, hne, ite_false, smul_eq_mul, mul_zero, add_zero]
    rw [hlast_term, Finset.sum_congr rfl fun i _ => hcast_term i, ← Finset.mul_sum]
    change η (lastEd (m + 1) x) * eucDiv (m + 1) w (initEd (m + 1) x) + h x = ψ x
    rw [hw_div (initEd (m + 1) x)]
    simp only [h]; ring
  · intro j hj x
    have hadd_fd : iteratedFDeriv ℝ j v x =
        iteratedFDeriv ℝ j (fun y => snocLeft (m + 1) (v1 y)) x +
          iteratedFDeriv ℝ j (fun y => e_last_iso (V y)) x := by
      change iteratedFDeriv ℝ j
        ((fun y => snocLeft (m + 1) (v1 y)) + fun y => e_last_iso (V y)) x = _
      exact iteratedFDeriv_add_apply
        (((snocLeft (m + 1)).toContinuousLinearMap.contDiff.comp hv1_s).contDiffAt.of_le (by simp))
        ((e_last_iso.toContinuousLinearMap.contDiff.comp hV_s).contDiffAt.of_le (by simp))
    rw [hadd_fd]
    have h1 : ‖iteratedFDeriv ℝ j (fun y => snocLeft (m + 1) (v1 y)) x‖ ≤
        (2 ^ k : ℝ) * M_η * (C_prev * (2 * B)) := by
      change ‖iteratedFDeriv ℝ j (snocLeft (m + 1) ∘ v1) x‖ ≤ _
      rw [(snocLeft (m + 1)).norm_iteratedFDeriv_comp_left hv1_s.contDiffAt (by simp)]
      exact norm_iteratedFDeriv_smul_eta_le hM_η_pos.le (by positivity) hη_s hM_η hw_s hw_bd hj x
    have h2 : ‖iteratedFDeriv ℝ j (fun y => e_last_iso (V y)) x‖ ≤
        (2 + (k : ℝ)) * (B_h_fac * B) := by
      change ‖iteratedFDeriv ℝ j (e_last_iso ∘ V) x‖ ≤ _
      rw [e_last_iso.norm_iteratedFDeriv_comp_left hV_s.contDiffAt (by simp)]
      exact hV_bd j hj x
    calc ‖iteratedFDeriv ℝ j (fun y => snocLeft (m + 1) (v1 y)) x +
            iteratedFDeriv ℝ j (fun y => e_last_iso (V y)) x‖
        ≤ ‖iteratedFDeriv ℝ j (fun y => snocLeft (m + 1) (v1 y)) x‖ +
            ‖iteratedFDeriv ℝ j (fun y => e_last_iso (V y)) x‖ := norm_add_le _ _
      _ ≤ (2 ^ k : ℝ) * M_η * (C_prev * (2 * B)) + (2 + (k : ℝ)) * (B_h_fac * B) := by
          exact add_le_add h1 h2
      _ = C_new * B := by simp only [C_new]; ring

private lemma exists_div_right_inverse_unit (m k : ℕ) :
    ∃ C > 0, ∀ (B : ℝ), 0 ≤ B →
      ∀ ψ : Ed (m + 1) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ x : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x.ofLp i|) → ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed (m + 1), ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
        ∫ x : Ed (m + 1), ψ x ∂volume = 0 →
        ∃ v : Ed (m + 1) → Ed (m + 1),
          ContDiff ℝ (⊤ : ℕ∞) v ∧
          (∀ x : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |x.ofLp i|) → v x = 0) ∧
          (∀ x : Ed (m + 1), eucDiv (m + 1) v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed (m + 1), ‖iteratedFDeriv ℝ j v x‖ ≤ C * B) := by
  induction m with
  | zero => exact exists_div_right_inverse_unit_zero k
  | succ m ih =>
    obtain ⟨C_prev, hC_prev_pos, hC_prev⟩ := ih
    exact exists_div_right_inverse_unit_succ m k hC_prev_pos hC_prev

theorem exists_div_right_inverse (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
    ∃ C > 0, ∀ (T B : ℝ), 0 < T → 0 ≤ B →
      ∀ ψ : Ed d → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ x : Ed d, (∃ i : Fin d, T ≤ |x.ofLp i|) → ψ x = 0) →
        (∀ j ≤ k, ∀ x : Ed d, ‖iteratedFDeriv ℝ j ψ x‖ ≤ B * T ^ (-(j : ℝ))) →
        ∫ x : Ed d, ψ x ∂volume = 0 →
        ∃ v : Ed d → Ed d,
          ContDiff ℝ (⊤ : ℕ∞) v ∧
          (∀ x : Ed d, (∃ i : Fin d, T ≤ |x.ofLp i|) → v x = 0) ∧
          (∀ x : Ed d, eucDiv d v x = ψ x) ∧
          (∀ j ≤ k, ∀ x : Ed d, ‖iteratedFDeriv ℝ j v x‖ ≤ C * B * T ^ (1 - (j : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_div_right_inverse_unit m k
  refine ⟨C, hC_pos, fun T B hT hB ψ hψ hsupp hderiv hint => ?_⟩
  let S_T : Ed (m + 1) →L[ℝ] Ed (m + 1) := T • ContinuousLinearMap.id ℝ (Ed (m + 1))
  let S_inv : Ed (m + 1) →L[ℝ] Ed (m + 1) := T⁻¹ • ContinuousLinearMap.id ℝ (Ed (m + 1))
  let ψ₁ : Ed (m + 1) → ℝ := fun y => ψ (T • y)
  have hψ₁_s : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := hψ.comp S_T.contDiff
  have hψ₁_supp : ∀ y : Ed (m + 1), (∃ i : Fin (m + 1), 1 ≤ |y.ofLp i|) → ψ₁ y = 0 := by
    rintro y ⟨i, hi⟩
    apply hsupp; refine ⟨i, ?_⟩
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hT]
    nlinarith
  have hψ₁_bd : ∀ j ≤ k, ∀ y : Ed (m + 1), ‖iteratedFDeriv ℝ j ψ₁ y‖ ≤ B := by
    intro j hj y
    have haff := norm_iteratedFDeriv_comp_affine_le hψ S_T 0 j y
    simp only [add_zero] at haff
    have hST_norm : ‖S_T‖ ≤ T :=
      ContinuousLinearMap.opNorm_le_bound _ hT.le fun z => by simp [S_T, norm_smul, abs_of_pos hT]
    have hpow : T ^ (-(j : ℝ)) * T ^ j = 1 := by
      rw [← Real.rpow_natCast T j, ← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero]
    calc ‖iteratedFDeriv ℝ j ψ₁ y‖
        ≤ ‖iteratedFDeriv ℝ j ψ (T • y)‖ * ‖S_T‖ ^ j := haff
      _ ≤ (B * T ^ (-(j : ℝ))) * T ^ j :=
          mul_le_mul (hderiv j hj (T • y)) (pow_le_pow_left₀ (norm_nonneg _) hST_norm j)
            (by positivity) (by positivity)
      _ = B * (T ^ (-(j : ℝ)) * T ^ j) := by ring
      _ = B := by rw [hpow, mul_one]
  have hψ₁_int : ∫ y : Ed (m + 1), ψ₁ y ∂volume = 0 := by
    have hsc := Measure.integral_comp_smul (volume : Measure (Ed (m + 1))) ψ T
    simp only [ψ₁, hsc, hint, smul_zero]
  obtain ⟨v₁, hv₁_s, hv₁_supp, hv₁_div, hv₁_bd⟩ := hC B hB ψ₁ hψ₁_s hψ₁_supp hψ₁_bd hψ₁_int
  let v : Ed (m + 1) → Ed (m + 1) := fun x => T • v₁ (T⁻¹ • x)
  have hv_s : ContDiff ℝ (⊤ : ℕ∞) v := (hv₁_s.comp S_inv.contDiff).const_smul T
  refine ⟨v, hv_s, ?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩
    have hv10 : v₁ (T⁻¹ • x) = 0 := by
      apply hv₁_supp; refine ⟨i, ?_⟩
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hT), inv_mul_eq_div,
        one_le_div hT]
      exact hi
    simp [v, hv10]
  · intro x
    have hfd : fderiv ℝ v x = fderiv ℝ v₁ (T⁻¹ • x) := by
      have h1 : HasFDerivAt v (T • ((fderiv ℝ v₁ (T⁻¹ • x)).comp S_inv)) x :=
        ((hv₁_s.differentiable (by simp) (T⁻¹ • x)).hasFDerivAt.comp x S_inv.hasFDerivAt).const_smul T
      rw [h1.fderiv]
      ext z i
      simp only [smul_apply, ContinuousLinearMap.comp_apply, S_inv, ContinuousLinearMap.id_apply,
        map_smul, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    have hdiv : eucDiv (m + 1) v x = eucDiv (m + 1) v₁ (T⁻¹ • x) := by simp [eucDiv, hfd]
    rw [hdiv, hv₁_div (T⁻¹ • x)]
    simp [ψ₁, smul_smul, mul_inv_cancel₀ hT.ne']
  · intro j hj x
    have hsmul_fd : iteratedFDeriv ℝ j v x =
        T • iteratedFDeriv ℝ j (fun y => v₁ (T⁻¹ • y)) x := by
      change iteratedFDeriv ℝ j (T • (v₁ ∘ S_inv)) x = T • iteratedFDeriv ℝ j (v₁ ∘ S_inv) x
      exact iteratedFDeriv_const_smul_apply ((hv₁_s.comp S_inv.contDiff).contDiffAt.of_le (by simp))
    rw [hsmul_fd, norm_smul, Real.norm_eq_abs, abs_of_pos hT]
    have haff := norm_iteratedFDeriv_comp_affine_le hv₁_s S_inv 0 j x
    simp only [add_zero] at haff
    have hSinv_norm : ‖S_inv‖ ≤ T⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hT.le) fun z => by
        simp [S_inv, norm_smul, abs_of_pos hT]
    have hpow_eq' : T * (T⁻¹) ^ j = T ^ (1 - (j : ℝ)) := by
      rw [Real.rpow_sub hT, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
    calc T * ‖iteratedFDeriv ℝ j (fun y => v₁ (T⁻¹ • y)) x‖
        ≤ T * (‖iteratedFDeriv ℝ j v₁ (T⁻¹ • x)‖ * ‖S_inv‖ ^ j) :=
          mul_le_mul_of_nonneg_left haff hT.le
      _ ≤ T * ((C * B) * (T⁻¹) ^ j) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hv₁_bd j hj (T⁻¹ • x))
              (pow_le_pow_left₀ (norm_nonneg _) hSinv_norm j) (by positivity) (by positivity)) hT.le
      _ = C * B * (T * (T⁻¹) ^ j) := by ring
      _ = C * B * T ^ (1 - (j : ℝ)) := by rw [hpow_eq']

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
