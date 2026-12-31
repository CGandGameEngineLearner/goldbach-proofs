import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal ContDiff
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aDivInv

private lemma continuous_sum_aux {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 2. Euclidean IBP on `Ed d` and Spherical Divergence Right-Inverse via `eaChart` -/

/-- Euclidean integration by parts on `Ed d` (`d ≥ 2`):
`∫ u, φ u * eucDiv d w u = - ∫ u, fderiv ℝ φ u (w u)`. -/
lemma eucDiv_ed_ibp {d : ℕ} (hd : 2 ≤ d) {φ : Ed d → ℝ} {w : Ed d → Ed d}
    (hφ : ContDiff ℝ 1 φ) (hw : ContDiff ℝ 1 w) (hw_supp : HasCompactSupport w) :
    ∫ u : Ed d, φ u * Part4aEqualAreaAndDiv.eucDiv d w u =
      -∫ u : Ed d, fderiv ℝ φ u (w u) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  -- Ed (d' + 1) is definitionally Amb d', and eucDiv (d' + 1) is definitionally ambDiv!
  let φ' : Amb d' → ℝ := φ
  let w' : Amb d' → Amb d' := w
  have hφ' : ContDiff ℝ 1 φ' := hφ
  have hw' : ContDiff ℝ 1 w' := hw
  have hprod_cd : ContDiff ℝ 1 (fun u : Amb d' => φ' u • w' u) := hφ'.smul hw'
  have hprod_supp : HasCompactSupport (fun u : Amb d' => φ' u • w' u) :=
    HasCompactSupport.of_support_subset_isCompact hw_supp.isCompact fun u hu => by
      by_contra hnot
      have hw0 : w' u = 0 := by by_contra hne; exact hnot (subset_tsupport w hne)
      exact hu (by simp [hw0])
  have hzero : ∫ u : Amb d', ambDiv (fun y => φ' y • w' y) u = 0 :=
    eucDiv_integral_zero hprod_cd hprod_supp
  have heuc_eq_amb : ∀ u : Amb d', Part4aEqualAreaAndDiv.eucDiv (d' + 1) w u = ambDiv w' u := fun u => by
    unfold Part4aEqualAreaAndDiv.eucDiv ambDiv
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfd : HasFDerivAt (fun y : Amb d' => w' y i)
        ((EuclideanSpace.proj i : Amb d' →L[ℝ] ℝ).comp (fderiv ℝ w' u)) u :=
      (EuclideanSpace.proj i : Amb d' →L[ℝ] ℝ).hasFDerivAt.comp u
        (hw'.differentiable (by simp) u).hasFDerivAt
    rw [hfd.fderiv]
  have hpt : ∀ u : Amb d', ambDiv (fun y => φ' y • w' y) u =
      fderiv ℝ φ' u (w' u) + φ' u * Part4aEqualAreaAndDiv.eucDiv (d' + 1) w u := fun u => by
    rw [heuc_eq_amb u]
    exact ambDiv_smul (hφ'.differentiable (by simp) u) (hw'.differentiable (by simp) u)
  have hint1 : Integrable (fun u : Amb d' => fderiv ℝ φ' u (w' u)) volume := by
    have hc : Continuous (fun u : Amb d' => fderiv ℝ φ' u (w' u)) :=
      (hφ'.continuous_fderiv (by simp)).clm_apply hw'.continuous
    have hs : HasCompactSupport (fun u : Amb d' => fderiv ℝ φ' u (w' u)) :=
      HasCompactSupport.of_support_subset_isCompact hw_supp.isCompact fun u hu => by
        by_contra hnot
        have hw0 : w' u = 0 := by
          by_contra hne; exact hnot (subset_tsupport w hne)
        exact hu (by simp [hw0])
    exact hc.integrable_of_hasCompactSupport hs
  have hint2 : Integrable (fun u : Amb d' => φ' u * Part4aEqualAreaAndDiv.eucDiv (d' + 1) w u) volume := by
    have hdiv_cont : Continuous (Part4aEqualAreaAndDiv.eucDiv (d' + 1) w) := by
      rw [show Part4aEqualAreaAndDiv.eucDiv (d' + 1) w = ambDiv w' from funext heuc_eq_amb]
      unfold ambDiv
      exact continuous_sum_aux _ fun i _ =>
        ((((EuclideanSpace.proj i : Amb d' →L[ℝ] ℝ).contDiff.comp hw').continuous_fderiv (by simp)).clm_apply
          (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
    have hdiv_supp : HasCompactSupport (Part4aEqualAreaAndDiv.eucDiv (d' + 1) w) := by
      refine HasCompactSupport.of_support_subset_isCompact hw_supp.isCompact fun u hu => ?_
      by_contra hnot
      have hev : w' =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hnot] with y hy
        by_contra hne; exact hy (subset_tsupport w hne)
      have h0 : Part4aEqualAreaAndDiv.eucDiv (d' + 1) w u = 0 := by
        unfold Part4aEqualAreaAndDiv.eucDiv
        refine Finset.sum_eq_zero fun i _ => ?_
        have hevi : (fun y : Amb d' => w' y i) =ᶠ[𝓝 u] fun _ => 0 := hev.mono fun y hy => by simp [hy]
        rw [hevi.fderiv_eq]; simp
      exact hu h0
    exact (hφ'.continuous.mul hdiv_cont).integrable_of_hasCompactSupport hdiv_supp.mul_left
  simp_rw [hpt] at hzero
  rw [integral_add hint1 hint2] at hzero
  linarith

/-- The differential of `eaChart` maps `Ed d` into the tangent space of `S_R^d`. -/
private lemma eaChart_fderiv_tangent {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫ = 0) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R) (ξ : Ed d) :
    ⟪fderiv ℝ (Part4aEqualAreaAndDiv.eaChart d z U R) u ξ, Part4aEqualAreaAndDiv.eaChart d z U R u⟫ = 0 := by
  let P := Part4aEqualAreaAndDiv.eaChart d z U R
  have hP_cd : ContDiffAt ℝ ∞ P u :=
    (Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 1).choose_spec.2 hz hUz hR
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu.le) |>.1
  have hP_fd : HasFDerivAt P (fderiv ℝ P u) u := (hP_cd.differentiableAt (by simp)).hasFDerivAt
  have hnsq_fd : HasFDerivAt (fun w : Ed d => ‖P w‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (P u)).comp (fderiv ℝ P u))) u := by
    have h1 := hP_fd.inner ℝ hP_fd
    have heq : (fun w : Ed d => ‖P w‖ ^ 2) = fun w => ⟪P w, P w⟫ :=
      funext fun w => (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    convert h1 using 1
    ext η; simp [innerSL_apply_apply, real_inner_comm (P u)]; ring
  have hconst_ev : (fun w : Ed d => ‖P w‖ ^ 2) =ᶠ[𝓝 u] fun _ => R ^ 2 := by
    have hmem : u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hu
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
    have hw_lt : ‖w‖ < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) * R := by
      have hw1 : ‖w‖ < Part4aEqualAreaAndDiv.c_ea d * R := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      unfold Part4aEqualAreaAndDiv.c_ea at hw1
      have hsqp : 0 < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) * R :=
        mul_pos (Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)) hR
      linarith
    rw [Part4aEqualAreaAndDiv.eaChart_norm d hd hz hUz hR hw_lt]
  have h0 : HasFDerivAt (fun w : Ed d => ‖P w‖ ^ 2) (0 : Ed d →L[ℝ] ℝ) u :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := Ed d) (R ^ 2) u).congr_of_eventuallyEq hconst_ev
  have heq_clm := hnsq_fd.unique h0
  have heval := congr_arg (fun L : Ed d →L[ℝ] ℝ => L ξ) heq_clm
  change (2 : ℝ) * ⟪P u, fderiv ℝ P u ξ⟫ = 0 at heval
  rw [real_inner_comm] at heval
  linarith

/-- Safe ambient radius factor for the local divergence right-inverse on `S_R^d`. -/
noncomputable def c_div (d : ℕ) : ℝ :=
  Part4aEqualAreaAndDiv.c_ea' d / (64 * Real.sqrt (d : ℝ))

lemma c_div_pos {d : ℕ} (hd : 2 ≤ d) : 0 < c_div d := by
  unfold c_div
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact div_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos))

/-- Helper: `eaChartInv` at `R • z` is `0` and maps `closedBall (R • z) (r * R)` into `closedBall 0 (c_ea d * R / 2)`
for `r ≤ c_ea' d / 2` sufficiently small (actually `‖eaChartInv d z U R a‖ ≤ 2 * ‖a - R • z‖` works
whenever `‖a - R • z‖ ≤ c_ea' d * R` directly by `eaChart_bilipschitz` on `S_R^d` and MVT off `S_R^d`!). -/
private lemma eaChartInv_zero_and_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ r_safe : ℝ, 0 < r_safe ∧ r_safe ≤ Part4aEqualAreaAndDiv.c_ea' d / 2 ∧
      ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫ = 0)
        {R : ℝ} (_ : 0 < R) {a : Amb d} (_ : ‖a - R • z‖ ≤ r_safe * R),
        ‖Part4aEqualAreaAndDiv.eaChartInv d z U R a‖ ≤ Part4aEqualAreaAndDiv.c_ea d * R / 2 := by
  obtain ⟨C1, hC1, hinv1⟩ := Part4aEqualAreaAndDiv.eaChartInv_contDiff_bounds d hd 1
  let r_safe : ℝ := min (Part4aEqualAreaAndDiv.c_ea' d / 2) (Part4aEqualAreaAndDiv.c_ea d / (2 * C1))
  have hr_pos : 0 < r_safe := lt_min
    (div_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) two_pos)
    (div_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) (mul_pos two_pos hC1))
  refine ⟨r_safe, hr_pos, min_le_left _ _, fun {z} hz {U} hUz {R} hR {a} ha => ?_⟩
  have h0 : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • z) = 0 := by
    have h1 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR
      (u := (0 : Ed d)) (Metric.mem_closedBall_self (mul_nonneg (Part4aEqualAreaAndDiv.c_ea_pos d hd).le hR.le))
    rwa [Part4aEqualAreaAndDiv.eaChart_zero d hd z U R] at h1
  have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := Part4aEqualAreaAndDiv.eaChartInv d z U R) (C := C1)
    (s := Metric.closedBall (R • z) (Part4aEqualAreaAndDiv.c_ea' d * R))
    (fun y hy => ((hinv1 hz hUz hR (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)).1.differentiableAt (by simp)))
    (fun y hy => by
      have hbd := (hinv1 hz hUz hR (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)).2 1 le_rfl le_rfl
      rw [norm_iteratedFDeriv_one, Nat.cast_one, sub_self, Real.rpow_zero, mul_one] at hbd
      exact hbd)
    (convex_closedBall _ _)
    (Metric.mem_closedBall_self (mul_nonneg (Part4aEqualAreaAndDiv.c_ea'_pos d hd).le hR.le))
    (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hle : r_safe ≤ Part4aEqualAreaAndDiv.c_ea' d := (min_le_left _ _).trans (by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd])
      exact ha.trans (mul_le_mul_of_nonneg_right hle hR.le))
  rw [h0, sub_zero] at hlip
  have hle2 : r_safe ≤ Part4aEqualAreaAndDiv.c_ea d / (2 * C1) := min_le_right _ _
  calc ‖Part4aEqualAreaAndDiv.eaChartInv d z U R a‖
      ≤ C1 * ‖a - R • z‖ := hlip
    _ ≤ C1 * (r_safe * R) := mul_le_mul_of_nonneg_left ha hC1.le
    _ ≤ C1 * ((Part4aEqualAreaAndDiv.c_ea d / (2 * C1)) * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle2 hR.le) hC1.le
    _ = Part4aEqualAreaAndDiv.c_ea d * R / 2 := by field_simp [hC1.ne']

/-- Helper: `iteratedFDeriv` bound for `L y (ξ y)` on an open set `s` via `norm_iteratedFDerivWithin_clm_apply`. -/
private lemma norm_iteratedFDeriv_clm_apply_open_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : E → (F →L[ℝ] G)} {ξ : E → F} {s : Set E} {x : E} {n : ℕ}
    (hs_open : IsOpen s) (hx : x ∈ s)
    (hL : ContDiffOn ℝ (n : ℕ) L s) (hξ : ContDiffOn ℝ (n : ℕ) ξ s) :
    ‖iteratedFDeriv ℝ n (fun y => L y (ξ y)) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i L x‖ * ‖iteratedFDeriv ℝ (n - i) ξ x‖ := by
  have h1 := norm_iteratedFDerivWithin_clm_apply hL hξ hs_open.uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hs_open hx] at h1
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [iteratedFDerivWithin_of_isOpen i hs_open hx, iteratedFDerivWithin_of_isOpen (n - i) hs_open hx]

/-- Helper: `iteratedFDeriv` bound for `φ y • g y` on an open set `s`. -/
private lemma norm_iteratedFDeriv_smul_open_le {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E → ℝ} {g : E → G} {s : Set E} {x : E} {n : ℕ}
    (hs_open : IsOpen s) (hx : x ∈ s)
    (hφ : ContDiffOn ℝ (n : ℕ) φ s) (hg : ContDiffOn ℝ (n : ℕ) g s) :
    ‖iteratedFDeriv ℝ n (fun y => φ y • g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  let B : ℝ →L[ℝ] G →L[ℝ] G := ContinuousLinearMap.lsmul ℝ ℝ
  have hB : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [one_mul]; exact (norm_smul c v).le
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hφ hg hs_open.uniqueDiffOn hx le_rfl hB
  rw [iteratedFDerivWithin_of_isOpen n hs_open hx] at h1
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [iteratedFDerivWithin_of_isOpen i hs_open hx, iteratedFDerivWithin_of_isOpen (n - i) hs_open hx]

/-- Helper: `iteratedFDeriv` of `u ↦ fderiv ℝ P u` has norm equal to `iteratedFDeriv ℝ (j + 1) P u`. -/
private lemma norm_iteratedFDeriv_fderiv_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    LinearIsometryEquiv.norm_map]

/-- Helper: `iteratedFDeriv` of `z ↦ f (a • z)` at `x` when `f` is locally `C^i` at `a • x`. -/
private lemma iteratedFDeriv_comp_const_smul_at {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : ℝ} {i : ℕ} {x : E}
    (hf : ContDiffAt ℝ (i : ℕ) f (a • x)) :
    iteratedFDeriv ℝ i (fun z => f (a • z)) x = a ^ i • iteratedFDeriv ℝ i f (a • x) := by
  induction i generalizing x with
  | zero => ext; simp
  | succ i hi =>
    have hev : (fun z => iteratedFDeriv ℝ i (fun w => f (a • w)) z) =ᶠ[𝓝 x]
        fun z => a ^ i • iteratedFDeriv ℝ i f (a • z) := by
      have hopen := hf.eventually (by simp)
      have hpre : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ((i + 1 : ℕ) : ℕ∞) f (a • z) :=
        (continuous_const_smul a).continuousAt.eventually hopen
      exact hpre.mono fun z hz => hi (hz.of_le (by exact_mod_cast Nat.le_succ i))
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ i f) (a • x) :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self i)
    have hfd : HasFDerivAt (fun z => a ^ i • iteratedFDeriv ℝ i f (a • z))
        (a ^ i • ((fderiv ℝ (iteratedFDeriv ℝ i f) (a • x)).comp (a • ContinuousLinearMap.id ℝ E))) x :=
      (hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)).const_smul (a ^ i)
    ext v
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply]
    rw [hev.fderiv_eq, hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_succ,
      continuousMultilinearCurryLeftEquiv_symm_apply]

/-- Helper: scaled Faà di Bruno bound for `g ∘ f` on open sets `s, t`. -/
private lemma norm_iteratedFDeriv_comp_scale_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {s : Set E} {t : Set F} {x : E} {n : ℕ} {lam C D : ℝ}
    (hlam : 0 < lam) (hs_open : IsOpen s) (ht_open : IsOpen t)
    (hst : Set.MapsTo f s t) (hx : x ∈ s)
    (hg : ContDiffOn ℝ (n : ℕ) g t) (hf : ContDiffOn ℝ (n : ℕ) f s)
    (_hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hg_bd : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C * lam ^ (-(i : ℝ)))
    (hf_bd : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i * lam ^ (1 - (i : ℝ))) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial : ℝ) * C * D ^ n * lam ^ (-(n : ℝ)) := by
  let s1 : Set E := (fun u : E => lam • u) ⁻¹' s
  let t1 : Set F := (fun y : F => lam • y) ⁻¹' t
  let g1 : F → G := fun y => g (lam • y)
  let f1 : E → F := fun u => lam⁻¹ • f (lam • u)
  let x1 : E := lam⁻¹ • x
  have hs1_open : IsOpen s1 := hs_open.preimage (continuous_const_smul lam)
  have ht1_open : IsOpen t1 := ht_open.preimage (continuous_const_smul lam)
  have hx1 : x1 ∈ s1 := by
    show lam • (lam⁻¹ • x) ∈ s
    rwa [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hst1 : Set.MapsTo f1 s1 t1 := fun u hu => by
    show lam • (lam⁻¹ • f (lam • u)) ∈ t
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    exact hst hu
  have hg1 : ContDiffOn ℝ (n : ℕ) g1 t1 :=
    hg.comp (contDiff_id.const_smul lam).contDiffOn fun _ h => h
  have hf1 : ContDiffOn ℝ (n : ℕ) f1 s1 :=
    (hf.comp (contDiff_id.const_smul lam).contDiffOn fun _ h => h).const_smul lam⁻¹
  have hfx1 : lam • f1 x1 = f x := by
    dsimp only [f1, x1]
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hgf_eq : g1 ∘ f1 = fun u => (g ∘ f) (lam • u) := funext fun u => by
    dsimp only [Function.comp_apply, g1, f1]
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hgf_cd : ContDiffAt ℝ (n : ℕ) (g ∘ f) (lam • x1) := by
    have hx_eq : lam • x1 = x := by dsimp only [x1]; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    rw [hx_eq]
    exact (hg.contDiffAt (ht_open.mem_nhds (hst hx))).comp x (hf.contDiffAt (hs_open.mem_nhds hx))
  have hbound := norm_iteratedFDerivWithin_comp_le hg1 hf1 le_rfl
    ht1_open.uniqueDiffOn hs1_open.uniqueDiffOn hst1 hx1 (C := C) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i ht1_open (hst1 hx1)]
      have hgi : ContDiffAt ℝ (i : ℕ) g (lam • f1 x1) := by
        rw [hfx1]
        exact (hg.contDiffAt (ht_open.mem_nhds (hst hx))).of_le (by exact_mod_cast hi)
      rw [iteratedFDeriv_comp_const_smul_at hgi, hfx1, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam.le i)]
      calc lam ^ i * ‖iteratedFDeriv ℝ i g (f x)‖
          ≤ lam ^ i * (C * lam ^ (-(i : ℝ))) := mul_le_mul_of_nonneg_left (hg_bd i hi) (pow_nonneg hlam.le i)
        _ = C * (lam ^ (i : ℝ) * lam ^ (-(i : ℝ))) := by rw [Real.rpow_natCast]; ring
        _ = C := by rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, mul_one])
    (fun i hi1 hin => by
      rw [iteratedFDerivWithin_of_isOpen i hs1_open hx1]
      have hfi_at : ContDiffAt ℝ (i : ℕ) f (lam • x1) := by
        have hx_eq : lam • x1 = x := by dsimp only [x1]; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
        rw [hx_eq]
        exact (hf.contDiffAt (hs_open.mem_nhds hx)).of_le (by exact_mod_cast hin)
      have hfi_comp : ContDiffAt ℝ (i : ℕ) (fun u => f (lam • u)) x1 :=
        hfi_at.comp x1 (contDiffAt_id.const_smul lam)
      have hsmul := iteratedFDeriv_const_smul_apply' (a := lam⁻¹) hfi_comp
      have hx_eq : lam • x1 = x := by dsimp only [x1]; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      change ‖iteratedFDeriv ℝ i (fun u => lam⁻¹ • f (lam • u)) x1‖ ≤ D ^ i
      rw [hsmul, iteratedFDeriv_comp_const_smul_at hfi_at, hx_eq, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), Real.norm_of_nonneg (pow_nonneg hlam.le i)]
      calc lam⁻¹ * (lam ^ i * ‖iteratedFDeriv ℝ i f x‖)
          ≤ lam⁻¹ * (lam ^ i * (D ^ i * lam ^ (1 - (i : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf_bd i hi1 hin) (pow_nonneg hlam.le i))
              (inv_nonneg.mpr hlam.le)
        _ = D ^ i * (lam ^ (-1 : ℝ) * lam ^ (i : ℝ) * lam ^ (1 - (i : ℝ))) := by
            rw [Real.rpow_neg_one, Real.rpow_natCast]; ring
        _ = D ^ i := by
            rw [← Real.rpow_add hlam, ← Real.rpow_add hlam,
              show (-1 : ℝ) + (i : ℝ) + (1 - (i : ℝ)) = 0 by ring, Real.rpow_zero, mul_one])
  rw [iteratedFDerivWithin_of_isOpen n hs1_open hx1, hgf_eq,
    iteratedFDeriv_comp_const_smul_at hgf_cd, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam.le n)] at hbound
  have hx_eq : lam • x1 = x := by dsimp only [x1]; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  rw [hx_eq] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hlam.le (-(n : ℝ)))
  have hcancel : lam ^ n * ‖iteratedFDeriv ℝ n (g ∘ f) x‖ * lam ^ (-(n : ℝ)) =
      ‖iteratedFDeriv ℝ n (g ∘ f) x‖ := by
    rw [mul_comm (lam ^ n), mul_assoc, ← Real.rpow_natCast lam n, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, mul_one]
  rwa [hcancel] at hmul

/-- Exact divergence identity `sphereDiv R v (R • y) = ψ (R • y)` for the equal-area pushforward
`v` of a compactly supported `w : Ed d → Ed d` solving `eucDiv d w = ψ ∘ P`. -/
private lemma pushforward_sphereDiv_eq {d : ℕ} (hd : 2 ≤ d)
    {z : S d} {R : ℝ} (hR : 0 < R)
    {ψ : Amb d → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : ∀ y : S d, R • (y : Amb d) ∉ Part4aEqualAreaAndDiv.eaChart d (z : Amb d) (tangentFrame z) R ''
      Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) → ψ (R • (y : Amb d)) = 0)
    {w : Ed d → Ed d} (hw_cd : ContDiff ℝ 1 w) (hw_supp : HasCompactSupport w)
    (hw_in : ∀ u : Ed d, Part4aEqualAreaAndDiv.c_ea d * R / 2 ≤ ‖u‖ → w u = 0)
    (hw_div : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
      Part4aEqualAreaAndDiv.eucDiv d w u = ψ (Part4aEqualAreaAndDiv.eaChart d (z : Amb d) (tangentFrame z) R u))
    {v : Amb d → Amb d} (hv_cd : ContDiff ℝ 2 v)
    (hv_tan : ∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0)
    (hv_supp : ∀ y : S d, R • (y : Amb d) ∉ Part4aEqualAreaAndDiv.eaChart d (z : Amb d) (tangentFrame z) R ''
      Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
      v (R • (y : Amb d)) = 0 ∧ sphereDiv R v (R • (y : Amb d)) = 0)
    (hv_chart : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
      v (Part4aEqualAreaAndDiv.eaChart d (z : Amb d) (tangentFrame z) R u) =
        fderiv ℝ (Part4aEqualAreaAndDiv.eaChart d (z : Amb d) (tangentFrame z) R) u (w u)) :
    ∀ y : S d, sphereDiv R v (R • (y : Amb d)) = ψ (R • (y : Amb d)) := by
  let U := tangentFrame z
  have hUz := tangentFrame_ortho z
  have hz : ‖(z : Amb d)‖ = 1 := by simp
  let P := Part4aEqualAreaAndDiv.eaChart d (z : Amb d) U R
  have hP_cd_ball : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R), ContDiffAt ℝ ∞ P u :=
    fun u hu => (Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 1).choose_spec.2 hz hUz hR
      (Metric.ball_subset_closedBall hu) |>.1
  have hsd_c : Continuous (fun y : S d => sphereDiv R v (R • (y : Amb d))) := by
    unfold sphereDiv ambDiv
    have hRy_cont : Continuous fun y : S d => R • (y : Amb d) :=
      (continuous_const (y := R)).smul continuous_subtype_val
    have h1 : Continuous fun y : S d =>
        ∑ i : Fin (d + 1), (fderiv ℝ (fun x : Amb d => (v x).ofLp i) (R • (y : Amb d)))
          (EuclideanSpace.single i (1 : ℝ)) :=
      continuous_sum_aux Finset.univ fun i _ =>
        ((((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff.comp hv_cd).continuous_fderiv
          (by simp)).comp hRy_cont).clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
    have h2 : Continuous fun y : S d =>
        R ^ (-2 : ℤ) * ⟪(fderiv ℝ v (R • (y : Amb d))) (R • (y : Amb d)), R • (y : Amb d)⟫ :=
      (continuous_const (y := R ^ (-2 : ℤ))).mul
        ((((hv_cd.continuous_fderiv (by simp)).comp hRy_cont).clm_apply hRy_cont).inner hRy_cont)
    exact h1.sub h2
  -- Step 1: For ANY C^1 test φ : Amb d → ℝ, ∫_S φ(Ry) * (sphereDiv R v (Ry) - ψ(Ry)) dS = 0
  have horth : ∀ φ : Amb d → ℝ, ContDiff ℝ 1 φ →
      ∫ y : S d, φ (R • (y : Amb d)) * (sphereDiv R v (R • (y : Amb d)) - ψ (R • (y : Amb d)))
        ∂(surfMeasure d) = 0 := by
    intro φ hφ
    have hdiv_th := sphere_div_theorem hR hφ (hv_cd.of_le (by norm_num)) hv_tan
    -- First compute R^d * ∫ φ * sphereDiv R v = - R^d * ∫ fderiv φ (v)
    have h1 : R ^ d * ∫ y : S d, φ (R • (y : Amb d)) * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) =
        -(R ^ d * ∫ y : S d, ⟪sphereGrad R φ (R • (y : Amb d)), v (R • (y : Amb d))⟫ ∂(surfMeasure d)) := by
      have hc1 : Continuous (fun y : S d => ⟪sphereGrad R φ (R • (y : Amb d)), v (R • (y : Amb d))⟫) := by
        have heq : (fun y : S d => ⟪sphereGrad R φ (R • (y : Amb d)), v (R • (y : Amb d))⟫) =
            fun y : S d => fderiv ℝ φ (R • (y : Amb d)) (v (R • (y : Amb d))) := funext fun y => by
          have htan : ⟪v (R • (y : Amb d)), R • (y : Amb d)⟫ = 0 := by
            rw [real_inner_smul_right, hv_tan y, mul_zero]
          exact inner_sphereGrad_of_tangent φ htan
        rw [heq]
        have hRy_cont : Continuous fun y : S d => R • (y : Amb d) :=
          (continuous_const (y := R)).smul continuous_subtype_val
        exact ((hφ.continuous_fderiv (by simp)).comp hRy_cont).clm_apply
          (hv_cd.continuous.comp hRy_cont)
      have hc2 : Continuous (fun y : S d => φ (R • (y : Amb d)) * sphereDiv R v (R • (y : Amb d))) :=
        (hφ.continuous.comp ((continuous_const (y := R)).smul continuous_subtype_val)).mul hsd_c
      rw [integral_add
        (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hdiv_th
      linarith [congr_arg (R ^ d * ·) hdiv_th]
    -- Rewrite both sphere integrals as Euclidean integrals on ball 0 (c_ea d * R) via eaChart_toSphere_integral_of_support
    have hP_norm_ball : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R), ‖P u‖ = R := by
      intro u hu
      have hu_lt : ‖u‖ < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) * R := by
        have h1 : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R := by simpa [Metric.mem_ball, dist_zero_right] using hu
        unfold Part4aEqualAreaAndDiv.c_ea at h1
        have hsqp := mul_pos (Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)) hR
        linarith
      exact Part4aEqualAreaAndDiv.eaChart_norm d hd hz hUz hR hu_lt
    have hgrad_chart : R ^ d * ∫ y : S d, ⟪sphereGrad R φ (R • (y : Amb d)), v (R • (y : Amb d))⟫
        ∂(surfMeasure d) = ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
          fderiv ℝ φ (P u) (fderiv ℝ P u (w u)) := by
      let fg : Amb d → ℝ := fun a => if ‖a‖ = R then ⟪sphereGrad R φ a, v a⟫ else 0
      have hfg_supp : ∀ a : Amb d, a ∉ P '' Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) → fg a = 0 := by
        intro a ha
        dsimp only [fg]
        split_ifs with hn
        · let y : S d := ⟨R⁻¹ • a, by
            simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hn,
              inv_mul_cancel₀ hR.ne']⟩
          have hRy : R • (y : Amb d) = a := by
            show R • (R⁻¹ • a) = a; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
          rw [← hRy, (hv_supp y (by rwa [hRy])).1, inner_zero_right]
        · rfl
      have hcov := Part4aEqualAreaAndDiv.eaChart_toSphere_integral_of_support d hd hz hUz hR hfg_supp
      have hLHS_fg : ∫ y : S d, ⟪sphereGrad R φ (R • (y : Amb d)), v (R • (y : Amb d))⟫ ∂(surfMeasure d) =
          ∫ y : S d, fg (R • (y : Amb d)) ∂(surfMeasure d) :=
        integral_congr_ae (ae_of_all _ fun y => by
          have hy : ‖R • (y : Amb d)‖ = R := by
            rw [norm_smul, Real.norm_of_nonneg hR.le, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
          simp [fg, hy])
      rw [hLHS_fg, hcov]
      refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
      change fg (P u) = fderiv ℝ φ (P u) (fderiv ℝ P u (w u))
      simp only [fg, hP_norm_ball u hu, ↓reduceIte]
      have htan : ⟪v (P u), P u⟫ = 0 := by
        rw [hv_chart u hu]
        exact eaChart_fderiv_tangent hd hz hUz hR (by simpa [Metric.mem_ball, dist_zero_right] using hu) (w u)
      rw [inner_sphereGrad_of_tangent φ htan, hv_chart u hu]
    -- Construct a global C^1 function φ_E agreeing with φ ∘ P on closedBall 0 (3/4 * c_ea d * R)
    let cutE : Ed d → ℝ := fun u =>
      Part6bCapDiscrepancy.capCut (0 : Amb d) (Part4aEqualAreaAndDiv.c_ea d * R * 5 / 8)
        (Part4aEqualAreaAndDiv.c_ea d * R * 3 / 4) (U u)
    have hcutE_cd : ContDiff ℝ (⊤ : ℕ∞) cutE :=
      (Part6bCapDiscrepancy.capCut_contDiff _ _ _).comp U.toContinuousLinearMap.contDiff
    let φE : Ed d → ℝ := fun u => if ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R then cutE u * φ (P u) else 0
    have hφE_cd : ContDiff ℝ 1 φE := by
      rw [contDiff_iff_contDiffAt]
      intro u
      by_cases hu : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R * 7 / 8
      · have hopen : IsOpen {q : Ed d | ‖q‖ < Part4aEqualAreaAndDiv.c_ea d * R} :=
          isOpen_lt continuous_norm continuous_const
        have hu_in : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R := by
          have := mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR; linarith
        have hev : φE =ᶠ[𝓝 u] fun q => cutE q * φ (P q) := by
          filter_upwards [hopen.mem_nhds hu_in] with q hq; simp [φE, hq]
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        exact (hcutE_cd.of_le (by simp)).contDiffAt.mul
          (hφ.contDiffAt.comp u ((hP_cd_ball u (by simpa [Metric.mem_ball, dist_zero_right] using hu_in)).of_le (by simp)))
      · push Not at hu
        have hopen : IsOpen {q : Ed d | Part4aEqualAreaAndDiv.c_ea d * R * 3 / 4 < ‖q‖} :=
          isOpen_lt continuous_const continuous_norm
        have hu_gt : Part4aEqualAreaAndDiv.c_ea d * R * 3 / 4 < ‖u‖ := by
          have := mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR; linarith
        have hev : φE =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hu_gt] with q hq
          by_cases hq' : ‖q‖ < Part4aEqualAreaAndDiv.c_ea d * R
          · simp only [φE, hq', ↓reduceIte, cutE]
            have hnorm_U : ‖U q - (0 : Amb d)‖ = ‖q‖ := by rw [sub_zero, U.norm_map]
            have hceaR_pos : 0 < Part4aEqualAreaAndDiv.c_ea d * R :=
              mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR
            rw [Part6bCapDiscrepancy.capCut_eq_zero (0 : Amb d) (by linarith) (by linarith)
              (by rw [hnorm_U]; exact hq.le), zero_mul]
          · simp [φE, hq']
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hφE_on_supp : ∀ u : Ed d, ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R * 5 / 8 →
        φE u = φ (P u) ∧ fderiv ℝ φE u = (fderiv ℝ φ (P u)).comp (fderiv ℝ P u) := by
      intro u hu
      have hu_lt : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R := by
        have := mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR; linarith
      have hev : φE =ᶠ[𝓝 u] fun q => φ (P q) := by
        have hopen : IsOpen {q : Ed d | ‖q‖ < Part4aEqualAreaAndDiv.c_ea d * R * 5 / 8} :=
          isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds hu] with q hq
        have hq_lt : ‖q‖ < Part4aEqualAreaAndDiv.c_ea d * R := by
          have := mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR; linarith
        simp only [φE, hq_lt, ↓reduceIte, cutE]
        have hnorm_U : ‖U q - (0 : Amb d)‖ = ‖q‖ := by rw [sub_zero, U.norm_map]
        have hceaR_pos : 0 < Part4aEqualAreaAndDiv.c_ea d * R :=
          mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR
        rw [Part6bCapDiscrepancy.capCut_eq_one (0 : Amb d) (by linarith) (by linarith)
          (by rw [hnorm_U]; exact hq.le), one_mul]
      refine ⟨hev.self_of_nhds, ?_⟩
      rw [hev.fderiv_eq]
      exact ((hφ.differentiable one_ne_zero (P u)).hasFDerivAt.comp u
        ((hP_cd_ball u (by simpa [Metric.mem_ball, dist_zero_right] using hu_lt)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hibp := eucDiv_ed_ibp hd hφE_cd hw_cd hw_supp
    have hLHS_ibp : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
          fderiv ℝ φ (P u) (fderiv ℝ P u (w u)) =
        ∫ u : Ed d, fderiv ℝ φE u (w u) := by
      have hzero_out : ∀ u : Ed d, u ∉ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
          fderiv ℝ φE u (w u) = 0 := fun u hu => by
        have hge : Part4aEqualAreaAndDiv.c_ea d * R / 2 ≤ ‖u‖ := by
          have h1 : Part4aEqualAreaAndDiv.c_ea d * R ≤ ‖u‖ := by
            simpa [Metric.mem_ball, dist_zero_right, not_lt] using hu
          linarith [mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR]
        rw [hw_in u hge, map_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
      by_cases hu5 : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R * 5 / 8
      · rw [(hφE_on_supp u hu5).2, ContinuousLinearMap.comp_apply]
      · push Not at hu5
        have hge : Part4aEqualAreaAndDiv.c_ea d * R / 2 ≤ ‖u‖ := by
          linarith [mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR]
        rw [hw_in u hge, map_zero, map_zero, map_zero]
    have hRHS_ibp : ∫ u : Ed d, φE u * Part4aEqualAreaAndDiv.eucDiv d w u =
        R ^ d * ∫ y : S d, φ (R • (y : Amb d)) * ψ (R • (y : Amb d)) ∂(surfMeasure d) := by
      let fψ : Amb d → ℝ := fun a => if ‖a‖ = R then φ a * ψ a else 0
      have hfψ_supp : ∀ a : Amb d, a ∉ P '' Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) → fψ a = 0 := by
        intro a ha
        dsimp only [fψ]
        split_ifs with hn
        · let y : S d := ⟨R⁻¹ • a, by
            simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hn,
              inv_mul_cancel₀ hR.ne']⟩
          have hRy : R • (y : Amb d) = a := by
            show R • (R⁻¹ • a) = a; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
          rw [← hRy, hψ_supp y (by rwa [hRy]), mul_zero]
        · rfl
      have hcov_ψ := Part4aEqualAreaAndDiv.eaChart_toSphere_integral_of_support d hd hz hUz hR hfψ_supp
      have hRHS_eq : ∫ y : S d, φ (R • (y : Amb d)) * ψ (R • (y : Amb d)) ∂(surfMeasure d) =
          ∫ y : S d, fψ (R • (y : Amb d)) ∂(surfMeasure d) :=
        integral_congr_ae (ae_of_all _ fun y => by
          have hy : ‖R • (y : Amb d)‖ = R := by
            rw [norm_smul, Real.norm_of_nonneg hR.le, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
          simp [fψ, hy])
      rw [hRHS_eq, hcov_ψ]
      have hzero_out : ∀ u : Ed d, u ∉ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
          φE u * Part4aEqualAreaAndDiv.eucDiv d w u = 0 := fun u hu => by
        have hgt : Part4aEqualAreaAndDiv.c_ea d * R / 2 < ‖u‖ := by
          have h1 : Part4aEqualAreaAndDiv.c_ea d * R ≤ ‖u‖ := by
            simpa [Metric.mem_ball, dist_zero_right, not_lt] using hu
          linarith [mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR]
        have hev : w =ᶠ[𝓝 u] 0 := by
          have hopen : IsOpen {q : Ed d | Part4aEqualAreaAndDiv.c_ea d * R / 2 < ‖q‖} :=
            isOpen_lt continuous_const continuous_norm
          filter_upwards [hopen.mem_nhds hgt] with q hq
          exact hw_in q hq.le
        have hdiv0 : Part4aEqualAreaAndDiv.eucDiv d w u = 0 := by
          unfold Part4aEqualAreaAndDiv.eucDiv
          refine Finset.sum_eq_zero fun i _ => ?_
          have hevi : (fun y : Ed d => w y i) =ᶠ[𝓝 u] 0 := hev.mono fun y hy => by simp [hy]
          rw [hevi.fderiv_eq]; simp
        rw [hdiv0, mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
      change φE u * Part4aEqualAreaAndDiv.eucDiv d w u = fψ (P u)
      simp only [fψ, hP_norm_ball u hu, ↓reduceIte]
      rw [hw_div u hu]
      by_cases hu5 : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R * 5 / 8
      · rw [(hφE_on_supp u hu5).1]
      · push Not at hu5
        have hgt : Part4aEqualAreaAndDiv.c_ea d * R / 2 < ‖u‖ := by
          linarith [mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR]
        have hev : w =ᶠ[𝓝 u] 0 := by
          have hopen : IsOpen {q : Ed d | Part4aEqualAreaAndDiv.c_ea d * R / 2 < ‖q‖} :=
            isOpen_lt continuous_const continuous_norm
          filter_upwards [hopen.mem_nhds hgt] with q hq
          exact hw_in q hq.le
        have hdiv0 : Part4aEqualAreaAndDiv.eucDiv d w u = 0 := by
          unfold Part4aEqualAreaAndDiv.eucDiv
          refine Finset.sum_eq_zero fun i _ => ?_
          have hevi : (fun y : Ed d => w y i) =ᶠ[𝓝 u] 0 := hev.mono fun y hy => by simp [hy]
          rw [hevi.fderiv_eq]; simp
        have hψ0 : ψ (P u) = 0 := by rw [← hw_div u hu, hdiv0]
        rw [hψ0, mul_zero, mul_zero]
    have hEq_R : R ^ d * ∫ y : S d, φ (R • (y : Amb d)) * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) =
        R ^ d * ∫ y : S d, φ (R • (y : Amb d)) * ψ (R • (y : Amb d)) ∂(surfMeasure d) := by
      rw [h1, hgrad_chart, hLHS_ibp, ← hRHS_ibp]; linarith
    have hEq := mul_left_cancel₀ (pow_pos hR d).ne' hEq_R
    have hsub_int : ∫ y : S d, φ (R • (y : Amb d)) * (sphereDiv R v (R • (y : Amb d)) - ψ (R • (y : Amb d)))
        ∂(surfMeasure d) =
        (∫ y : S d, φ (R • (y : Amb d)) * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d)) -
        (∫ y : S d, φ (R • (y : Amb d)) * ψ (R • (y : Amb d)) ∂(surfMeasure d)) := by
      simp_rw [mul_sub]
      have hRy_cont : Continuous fun y : S d => R • (y : Amb d) :=
        (continuous_const (y := R)).smul continuous_subtype_val
      exact integral_sub
        (((hφ.continuous.comp hRy_cont).mul hsd_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((hφ.continuous.comp hRy_cont).mul (hψ_cd.continuous.comp hRy_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    rw [hsub_int, hEq, sub_self]
  -- Step 2: Plug in φ := sphereDiv R v - ψ (which is C^1 since v is C^2 and ψ is C^1!)
  have hsd_cd1 : ContDiff ℝ 1 (sphereDiv R v) := by
    unfold sphereDiv ambDiv
    have hfd_cd : ContDiff ℝ 1 (fderiv ℝ v) := hv_cd.fderiv_right (by norm_num)
    refine (ContDiff.sum fun i _ =>
      ((((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff.comp hv_cd).fderiv_right
        (by norm_num)).clm_apply contDiff_const)).sub
      (contDiff_const.mul ((hfd_cd.clm_apply contDiff_id).inner ℝ contDiff_id))
  have hφ_cd1 : ContDiff ℝ 1 (fun a : Amb d => sphereDiv R v a - ψ a) := hsd_cd1.sub hψ_cd
  have hsq_zero := horth (fun a => sphereDiv R v a - ψ a) hφ_cd1
  have hRy_cont : Continuous fun y : S d => R • (y : Amb d) :=
    (continuous_const (y := R)).smul continuous_subtype_val
  have hsq_cont : Continuous (fun y : S d =>
      (sphereDiv R v (R • (y : Amb d)) - ψ (R • (y : Amb d))) *
        (sphereDiv R v (R • (y : Amb d)) - ψ (R • (y : Amb d)))) :=
    (hφ_cd1.continuous.comp hRy_cont).mul (hφ_cd1.continuous.comp hRy_cont)
  have hae_zero : (fun y : S d =>
      (sphereDiv R v (R • (y : Amb d)) - ψ (R • (y : Amb d))) *
        (sphereDiv R v (R • (y : Amb d)) - ψ (R • (y : Amb d)))) =ᵐ[surfMeasure d] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg _)
      (hsq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hsq_zero
  intro y
  by_contra hne
  have hpos : 0 < (sphereDiv R v (R • (y : Amb d)) - ψ (R • (y : Amb d))) *
      (sphereDiv R v (R • (y : Amb d)) - ψ (R • (y : Amb d))) :=
    mul_self_pos.mpr (sub_ne_zero.mpr hne)
  have hopen : IsOpen {q : S d | 0 < (sphereDiv R v (R • (q : Amb d)) - ψ (R • (q : Amb d))) *
      (sphereDiv R v (R • (q : Amb d)) - ψ (R • (q : Amb d)))} :=
    isOpen_lt continuous_const hsq_cont
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hopen y hpos
  have hmeas_pos : 0 < surfMeasure d (Metric.ball y δ) := by
    have hlt : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hcap_pos : 0 < sigma d (Metric.closedBall y (min δ 1 / 2)) := by
      have hr_le : min δ 1 / 2 ≤ 2 := by linarith [min_le_right δ 1]
      have hcb_eq : Metric.closedBall y (min δ 1 / 2) =
          {q : S d | ‖(q : Amb d) - (y : Amb d)‖ ≤ min δ 1 / 2} := by
        ext q; simp [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      rw [hcb_eq, sigma_closedBall_eq_capArea hd y (by positivity) hr_le]
      obtain ⟨c₁, _, hc₁, _, hcap⟩ := capArea_bounds hd
      exact ENNReal.ofReal_pos.mpr
        (lt_of_lt_of_le (mul_pos hc₁ (pow_pos (by positivity) d)) (hcap (min δ 1 / 2) (by positivity) hr_le).1)
    have hsub : Metric.closedBall y (min δ 1 / 2) ⊆ Metric.ball y δ := fun q hq => by
      rw [Metric.mem_ball]
      have h1 := Metric.mem_closedBall.mp hq
      linarith [min_le_left δ 1]
    have hsig_pos : 0 < sigma d (Metric.ball y δ) := lt_of_lt_of_le hcap_pos (measure_mono hsub)
    simp only [sigma, smul_apply, smul_eq_mul] at hsig_pos
    by_contra h0; push Not at h0
    have hsurf0 : surfMeasure d (Metric.ball y δ) = 0 := le_antisymm h0 bot_le
    rw [hsurf0, mul_zero] at hsig_pos
    exact lt_irrefl 0 hsig_pos
  have hmeas0 : surfMeasure d (Metric.ball y δ) = 0 := by
    refine le_antisymm ?_ bot_le
    have hsub : Metric.ball y δ ⊆ {q : S d | (sphereDiv R v (R • (q : Amb d)) - ψ (R • (q : Amb d))) *
        (sphereDiv R v (R • (q : Amb d)) - ψ (R • (q : Amb d))) ≠ 0} := fun q hq =>
      (hball_sub hq).ne'
    calc surfMeasure d (Metric.ball y δ)
        ≤ surfMeasure d {q : S d | (sphereDiv R v (R • (q : Amb d)) - ψ (R • (q : Amb d))) *
            (sphereDiv R v (R • (q : Amb d)) - ψ (R • (q : Amb d))) ≠ 0} := measure_mono hsub
      _ = 0 := hae_zero
  exact hmeas_pos.ne' hmeas0

/-- Local spherical divergence right-inverse (§15): for any zero-mean `C^∞` scalar `ψ` supported
in `‖a - R • z‖ ≤ T` (`0 < T ≤ c_div d * R`), there exists a `C^∞` tangent vector field `v`
supported in `‖a - R • z‖ ≤ 6 * √d * T` with `sphereDiv R v (R • y) = ψ (R • y)` on `S d` and
`‖iteratedFDeriv ℝ j v a‖ ≤ C_inv * B * (6 * √d * T)^(1 - j)` for `j ≤ k`. -/
theorem exists_sphereDiv_right_inverse_local {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∃ (c_loc C_inv : ℝ), 0 < c_loc ∧ c_loc ≤ c_div d ∧ 0 < C_inv ∧
      ∀ {R T B : ℝ} (z : S d) (ψ : Amb d → ℝ),
        0 < R → 0 < T → T ≤ c_loc * R → 0 ≤ B →
        ContDiff ℝ (⊤ : ℕ∞) ψ →
        (∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → ψ a = 0) →
        (∫ y : S d, ψ (R • (y : Amb d)) ∂(surfMeasure d) = 0) →
        (∀ j ≤ k + 1, ∀ a : Amb d, ‖iteratedFDeriv ℝ j ψ a‖ ≤ B * T ^ (-(j : ℝ))) →
        ∃ v : Amb d → Amb d,
          ContDiff ℝ (⊤ : ℕ∞) v ∧
          (∀ a : Amb d, 6 * Real.sqrt (d : ℝ) * T < ‖a - R • (z : Amb d)‖ → v a = 0) ∧
          (∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0) ∧
          (∀ y : S d, sphereDiv R v (R • (y : Amb d)) = ψ (R • (y : Amb d))) ∧
          (∀ j ≤ k, ∀ a : Amb d,
            ‖iteratedFDeriv ℝ j v a‖ ≤ C_inv * B * (6 * Real.sqrt (d : ℝ) * T) ^ (1 - (j : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsqd_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
  obtain ⟨r_safe, hr_safe_pos, hr_safe_le, hinv_safe⟩ := eaChartInv_zero_and_bound hd
  obtain ⟨C_ea, hCea_pos, hea_bd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd (k + 1)
  obtain ⟨C_eai, hCeai_pos, heai_bd⟩ := Part4aEqualAreaAndDiv.eaChartInv_contDiff_bounds d hd (k + 1)
  obtain ⟨C_box, hCbox_pos, hbox⟩ := Part4aEqualAreaAndDiv.exists_div_right_inverse_box d (by omega) (k + 1)
  obtain ⟨C_cut, hCcut_pos, hcut_bd⟩ := Part6bCapDiscrepancy.capCut_iteratedFDeriv_le d k
  let c_loc : ℝ := min (c_div d) (r_safe / (16 * Real.sqrt (d : ℝ)))
  have hcloc_pos : 0 < c_loc := lt_min (c_div_pos hd) (div_pos hr_safe_pos (by positivity))
  -- Assemble clean uniform constants for ψ_E, w, pushforward, and final cutoff product
  let D_ea : ℝ := max C_ea 1
  have hDea_ge1 : 1 ≤ D_ea := le_max_right _ _
  let C_pull : ℝ := max 1 (((k + 1).factorial : ℝ) * D_ea ^ (k + 1)) * (2 : ℝ) ^ (k + 1)
  have hCpull_pos : 0 < C_pull := by positivity
  let D_eai : ℝ := max C_eai 1
  have hDeai_ge1 : 1 ≤ D_eai := le_max_right _ _
  let C_L : ℝ := max C_ea (((k).factorial : ℝ) * C_ea * D_eai ^ k)
  let C_w : ℝ := max (C_box * C_pull * 2)
    ((k.factorial : ℝ) * (C_box * C_pull * 2) * D_eai ^ k)
  let C_push : ℝ := (2 : ℝ) ^ k * C_L * C_w
  let C_inv : ℝ := (2 : ℝ) ^ k * C_cut * C_push * (3 * Real.sqrt (d : ℝ)) ^ k * (6 * Real.sqrt (d : ℝ)) ^ k
  have hCinv_pos : 0 < C_inv := by
    have hCL_pos : 0 < C_L := lt_of_lt_of_le hCea_pos (le_max_left _ _)
    have hCw_pos : 0 < C_w := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    positivity
  refine ⟨c_loc, C_inv, hcloc_pos, min_le_left _ _, hCinv_pos,
    fun {R T B} z ψ hR hT hT_le hB hψ_cd hψ_supp hψ_int hψ_der => ?_⟩
  let U := tangentFrame z
  have hUz := tangentFrame_ortho z
  have hz : ‖(z : Amb d)‖ = 1 := by simp
  let P := Part4aEqualAreaAndDiv.eaChart d (z : Amb d) U R
  let Pinv := Part4aEqualAreaAndDiv.eaChartInv d (z : Amb d) U R
  have hT_le_cdiv : T ≤ c_div d * R := hT_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have hT_le_rsafe : 16 * Real.sqrt (d : ℝ) * T ≤ r_safe * R := by
    have h1 : T ≤ r_safe / (16 * Real.sqrt (d : ℝ)) * R :=
      hT_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
    have hsq : 0 < 16 * Real.sqrt (d : ℝ) := by positivity
    calc 16 * Real.sqrt (d : ℝ) * T ≤ 16 * Real.sqrt (d : ℝ) * (r_safe / (16 * Real.sqrt (d : ℝ)) * R) :=
          mul_le_mul_of_nonneg_left h1 hsq.le
      _ = r_safe * R := by field_simp [hsq.ne']
  have hT_le_R : T ≤ R := by
    have hcea1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
      unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
      have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
        calc Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt ((Part4aEqualAreaAndDiv.delta_ea_le d hd).trans (by norm_num))
          _ = 1 := Real.sqrt_one
      linarith
    have hcd1 : c_div d ≤ 1 := by
      unfold c_div; rw [div_le_one (by positivity)]; linarith [hcea1, hsqd_ge1]
    exact hT_le_cdiv.trans (mul_le_of_le_one_left hR.le hcd1)
  have hsqdT_pos : 0 < Real.sqrt (d : ℝ) * T := by positivity
  have h2T_lt_cea : 2 * T < Part4aEqualAreaAndDiv.c_ea d * R / 2 := by
    have hc' : Part4aEqualAreaAndDiv.c_ea' d = Part4aEqualAreaAndDiv.c_ea d / 2 := rfl
    have h1 : 64 * Real.sqrt (d : ℝ) * T ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
      unfold c_div at hT_le_cdiv
      have hpos : (0 : ℝ) < 64 * Real.sqrt (d : ℝ) := by positivity
      calc 64 * Real.sqrt (d : ℝ) * T ≤ 64 * Real.sqrt (d : ℝ) * (Part4aEqualAreaAndDiv.c_ea' d / (64 * Real.sqrt (d : ℝ)) * R) :=
            mul_le_mul_of_nonneg_left hT_le_cdiv hpos.le
        _ = Part4aEqualAreaAndDiv.c_ea' d * R := by field_simp [hpos.ne']
    have hT_le_sq : T ≤ Real.sqrt (d : ℝ) * T := by nlinarith only [hsqd_ge1, hT]
    rw [hc'] at h1
    linarith [h1, hT_le_sq, hsqdT_pos]
  -- Step 1: Pullback ψ_E(u) = ψ(P u) inside ball 0 (c_ea d * R), extended by 0 outside
  let ψE : Ed d → ℝ := fun u => if ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R then ψ (P u) else 0
  have hψE_zero_gt : ∀ u : Ed d, 2 * T < ‖u‖ → ψE u = 0 := fun u hu => by
    by_cases hlt : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R
    · simp only [ψE, hlt, ↓reduceIte]
      have hbi := Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR
        (Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
        (Metric.mem_closedBall_self (mul_nonneg (Part4aEqualAreaAndDiv.c_ea_pos d hd).le hR.le))
      rw [Part4aEqualAreaAndDiv.eaChart_zero d hd (z : Amb d) U R, sub_zero] at hbi
      exact hψ_supp (P u) (by linarith [hbi.1])
    · simp [ψE, hlt]
  have hψE_cd : ContDiff ℝ ∞ ψE := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : ‖u‖ < 3 * T
    · have hu_lt : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R := by linarith [mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR]
      have hev : ψE =ᶠ[𝓝 u] fun q => ψ (P q) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hu_lt)] with q hq
        have hq' : ‖q‖ < Part4aEqualAreaAndDiv.c_ea d * R := by simpa [Metric.mem_ball, dist_zero_right] using hq
        simp [ψE, hq']
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact hψ_cd.contDiffAt.comp u (hea_bd hz hUz hR
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu_lt.le)).1
    · push Not at hu
      have hev : ψE =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : 2 * T < ‖u‖)]
          with q hq
        exact hψE_zero_gt q hq
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψE_supp_box : ∀ u : Ed d, (∃ i : Fin d, 2 * T ≤ |u i|) → ψE u = 0 := by
    rintro u ⟨i, hi⟩
    by_cases hgt : 2 * T < ‖u‖
    · exact hψE_zero_gt u hgt
    · have hseq : Tendsto (fun n : ℕ => (1 + ((n : ℝ) + 1)⁻¹) • u) atTop (nhds u) := by
        have ht : Tendsto (fun n : ℕ => (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (nhds 1) := by
          have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          rwa [add_zero] at h0
        have hsm : Tendsto (fun n : ℕ => (1 + ((n : ℝ) + 1)⁻¹) • u) atTop (nhds ((1 : ℝ) • u)) :=
          ((continuous_id.smul (continuous_const (y := u))).tendsto (1 : ℝ)).comp ht
        rwa [one_smul] at hsm
      have hval0 : ∀ n : ℕ, ψE ((1 + ((n : ℝ) + 1)⁻¹) • u) = 0 := fun n => by
        apply hψE_zero_gt
        have hu_ge : 2 * T ≤ ‖u‖ := hi.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        nlinarith only [hu_ge, hpos, hT]
      have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds (ψE u)) :=
        ((hψE_cd.continuous.tendsto u).comp hseq).congr (fun n => hval0 n)
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hψE_int : ∫ u : Ed d, ψE u = 0 := by
    have hzero_out : ∀ u : Ed d, u ∉ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) → ψE u = 0 :=
      fun u hu => by
        have hge : Part4aEqualAreaAndDiv.c_ea d * R ≤ ‖u‖ := by
          simpa [Metric.mem_ball, dist_zero_right, not_lt] using hu
        simp [ψE, not_lt.mpr hge]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    let fψ : Amb d → ℝ := fun a => if ‖a‖ = R then ψ a else 0
    have hfψ_supp : ∀ a : Amb d, a ∉ P '' Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) → fψ a = 0 := by
      intro a ha
      dsimp only [fψ]
      split_ifs with hn
      · by_cases hclose : ‖a - R • (z : Amb d)‖ ≤ T
        · exfalso
          have hclose' : ‖a - R • (z : Amb d)‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
            have h1 : 16 * Real.sqrt (d : ℝ) * T ≤ Part4aEqualAreaAndDiv.c_ea' d / 2 * R :=
              hT_le_rsafe.trans (mul_le_mul_of_nonneg_right hr_safe_le hR.le)
            have hpos : 0 < Part4aEqualAreaAndDiv.c_ea' d * R :=
              mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR
            have hT_le_sq : T ≤ Real.sqrt (d : ℝ) * T := by nlinarith only [hsqd_ge1, hT]
            linarith
          obtain ⟨hPPinv, hPinv_lt⟩ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR hn hclose'
          exact ha ⟨Pinv a, by simpa [Metric.mem_ball, dist_zero_right] using hPinv_lt, hPPinv⟩
        · exact hψ_supp a (lt_of_not_ge hclose)
      · rfl
    have hcov := Part4aEqualAreaAndDiv.eaChart_toSphere_integral_of_support d hd hz hUz hR hfψ_supp
    have hP_norm_ball : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R), ‖P u‖ = R := by
      intro u hu
      have hu_lt : ‖u‖ < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) * R := by
        have h1 : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R := by simpa [Metric.mem_ball, dist_zero_right] using hu
        unfold Part4aEqualAreaAndDiv.c_ea at h1
        have hsqp := mul_pos (Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)) hR
        linarith
      exact Part4aEqualAreaAndDiv.eaChart_norm d hd hz hUz hR hu_lt
    have hcongr : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R), ψE u =
        ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R), fψ (P u) :=
      setIntegral_congr_fun measurableSet_ball fun u hu => by
        have hlt : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R := by simpa [Metric.mem_ball, dist_zero_right] using hu
        simp [ψE, fψ, hlt, hP_norm_ball u hu]
    rw [hcongr, ← hcov]
    have hS_eq : ∫ y : S d, fψ (R • (y : Amb d)) ∂(surfMeasure d) =
        ∫ y : S d, ψ (R • (y : Amb d)) ∂(surfMeasure d) :=
      integral_congr_ae (ae_of_all _ fun y => by
        have hy : ‖R • (y : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg hR.le, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
        simp [fψ, hy])
    rw [hS_eq, hψ_int, mul_zero]
  -- Step 2: Derivative bounds on ψE via scaled Faà di Bruno (`norm_iteratedFDeriv_comp_scale_le`)
  have hP_cd_open : ContDiffOn ℝ ∞ P (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) :=
    fun u hu => (hea_bd hz hUz hR (Metric.ball_subset_closedBall hu)).1.contDiffWithinAt
  have hψE_der : ∀ j ≤ k + 1, ∀ u : Ed d,
      ‖iteratedFDeriv ℝ j ψE u‖ ≤ (C_pull * B) * (2 * T) ^ (-(j : ℝ)) := by
    intro j hj u
    by_cases hu : 2 * T < ‖u‖
    · have hev : ψE =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu] with q hq
        exact hψE_zero_gt q hq
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      have hz0 : ‖iteratedFDeriv ℝ j (0 : Ed d → ℝ) u‖ = 0 := by
        cases j with
        | zero => simp
        | succ m =>
          change ‖iteratedFDeriv ℝ (m + 1) (fun _ : Ed d => (0 : ℝ)) u‖ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
      rw [hz0]; positivity
    · push Not at hu
      have hu_in : u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR]
      have hev : ψE =ᶠ[𝓝 u] ψ ∘ P := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu_in] with q hq
        have hq' : ‖q‖ < Part4aEqualAreaAndDiv.c_ea d * R := by simpa [Metric.mem_ball, dist_zero_right] using hq
        simp [ψE, hq']
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      have hcomp := norm_iteratedFDeriv_comp_scale_le (g := ψ) (f := P)
        (s := Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) (t := Set.univ) (x := u) (n := j)
        (lam := T) (C := B) (D := D_ea) hT Metric.isOpen_ball isOpen_univ (fun _ _ => Set.mem_univ _) hu_in
        (hψ_cd.of_le (by simp)).contDiffOn (hP_cd_open.of_le (by simp)) hB (by positivity)
        (fun i hi => hψ_der i (by omega) (P u))
        (fun i hi1 hij => by
          have hP_i := (hea_bd hz hUz hR (Metric.ball_subset_closedBall hu_in)).2.1 i hi1 (by omega)
          have hC_le : C_ea ≤ D_ea ^ i := by
            calc C_ea ≤ D_ea := le_max_left _ _
              _ = D_ea ^ 1 := (pow_one D_ea).symm
              _ ≤ D_ea ^ i := pow_le_pow_right₀ hDea_ge1 hi1
          have hR_le : R ^ (1 - (i : ℝ)) ≤ T ^ (1 - (i : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hT hT_le_R (by
              have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
              linarith)
          exact hP_i.trans (mul_le_mul hC_le hR_le (by positivity) (by positivity)))
      have hjfac : (j.factorial : ℝ) * D_ea ^ j ≤ ((k + 1).factorial : ℝ) * D_ea ^ (k + 1) :=
        mul_le_mul (by exact_mod_cast Nat.factorial_le hj) (pow_le_pow_right₀ hDea_ge1 hj)
          (by positivity) (by positivity)
      have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
      have hT_rew : T ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (2 * T) ^ (-(j : ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT.le, ← mul_assoc,
          ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      calc ‖iteratedFDeriv ℝ j (ψ ∘ P) u‖
          ≤ (j.factorial : ℝ) * B * D_ea ^ j * T ^ (-(j : ℝ)) := hcomp
        _ = ((j.factorial : ℝ) * D_ea ^ j * (2 : ℝ) ^ (j : ℝ)) * B * (2 * T) ^ (-(j : ℝ)) := by
            rw [hT_rew]; ring
        _ ≤ ((((k + 1).factorial : ℝ) * D_ea ^ (k + 1)) * (2 : ℝ) ^ (k + 1)) * B * (2 * T) ^ (-(j : ℝ)) := by
            gcongr
        _ ≤ (C_pull * B) * (2 * T) ^ (-(j : ℝ)) := by
            have h1 : (((k + 1).factorial : ℝ) * D_ea ^ (k + 1)) * (2 : ℝ) ^ (k + 1) ≤ C_pull := by
              dsimp only [C_pull]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
            gcongr
  -- Step 3: Solve eucDiv d w = ψE in the box [-2T, 2T]^d
  obtain ⟨w, hw_cd, hw_supp_box, hw_div, hw_der⟩ :=
    hbox (2 * T) (C_pull * B) (by positivity) (by positivity) ψE hψE_cd hψE_supp_box hψE_int hψE_der
  have hw_zero_ball : ∀ u : Ed d, 2 * Real.sqrt (d : ℝ) * T ≤ ‖u‖ → w u = 0 := by
    intro u hu
    apply hw_supp_box
    by_contra hall; push Not at hall
    have hsq : ‖u‖ ^ 2 < (2 * Real.sqrt (d : ℝ) * T) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_lt : ∑ i : Fin d, ‖u i‖ ^ 2 < ∑ _i : Fin d, (2 * T) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ => by
          rw [Real.norm_eq_abs]
          exact sq_lt_sq' (by linarith [abs_nonneg (u i)]) (hall i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      have hrhs : (d : ℝ) * (2 * T) ^ 2 = (2 * Real.sqrt (d : ℝ) * T) ^ 2 := by
        calc (d : ℝ) * (2 * T) ^ 2 = (Real.sqrt (d : ℝ)) ^ 2 * (2 * T) ^ 2 := by rw [Real.sq_sqrt hd_pos.le]
          _ = (2 * Real.sqrt (d : ℝ) * T) ^ 2 := by ring
      rwa [hrhs] at hsum_lt
    have hge_sq : (2 * Real.sqrt (d : ℝ) * T) ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hu 2
    linarith
  have h2sqT_lt : 2 * Real.sqrt (d : ℝ) * T < Part4aEqualAreaAndDiv.c_ea d * R / 2 := by
    have hc' : Part4aEqualAreaAndDiv.c_ea' d = Part4aEqualAreaAndDiv.c_ea d / 2 := rfl
    have h1 : 64 * Real.sqrt (d : ℝ) * T ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
      unfold c_div at hT_le_cdiv
      have hpos : (0 : ℝ) < 64 * Real.sqrt (d : ℝ) := by positivity
      calc 64 * Real.sqrt (d : ℝ) * T ≤
            64 * Real.sqrt (d : ℝ) * (Part4aEqualAreaAndDiv.c_ea' d / (64 * Real.sqrt (d : ℝ)) * R) :=
          mul_le_mul_of_nonneg_left hT_le_cdiv hpos.le
        _ = Part4aEqualAreaAndDiv.c_ea' d * R := by field_simp [hpos.ne']
    have hpos : 0 < Part4aEqualAreaAndDiv.c_ea' d * R :=
      mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR
    rw [hc'] at h1
    linarith [h1, hsqdT_pos, hpos]
  have hw_in : ∀ u : Ed d, Part4aEqualAreaAndDiv.c_ea d * R / 2 ≤ ‖u‖ → w u = 0 := fun u hu =>
    hw_zero_ball u (by linarith)
  have hw_supp : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Ed d) (2 * Real.sqrt (d : ℝ) * T)) fun u hu => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hu (hw_zero_ball u hnot.le)
  -- Step 4: Push forward w onto Amb d using Pinv and smooth cutoff χ
  let χ : Amb d → ℝ := fun a =>
    Part6bCapDiscrepancy.capCut (R • (z : Amb d)) (9 / 2 * Real.sqrt (d : ℝ) * T)
      (6 * Real.sqrt (d : ℝ) * T) a
  let v_raw : Amb d → Amb d := fun a =>
    if ‖a - R • (z : Amb d)‖ < r_safe * R then fderiv ℝ P (Pinv a) (w (Pinv a)) else 0
  let v : Amb d → Amb d := fun a => χ a • v_raw a
  have hχ_cd : ContDiff ℝ ∞ χ := Part6bCapDiscrepancy.capCut_contDiff _ _ _
  have hPinv_cd_open : ContDiffOn ℝ ∞ Pinv (Metric.ball (R • (z : Amb d)) (r_safe * R)) :=
    fun a ha => by
      have ha_le : ‖a - R • (z : Amb d)‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
        have h1 : ‖a - R • (z : Amb d)‖ < r_safe * R := by simpa [Metric.mem_ball, dist_eq_norm] using ha
        have h2 : r_safe ≤ Part4aEqualAreaAndDiv.c_ea' d :=
          hr_safe_le.trans (by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd])
        exact h1.le.trans (mul_le_mul_of_nonneg_right h2 hR.le)
      exact (heai_bd hz hUz hR ha_le).1.contDiffWithinAt
  have hPinv_maps : Set.MapsTo Pinv (Metric.ball (R • (z : Amb d)) (r_safe * R))
      (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) := fun a ha => by
    have h1 : ‖a - R • (z : Amb d)‖ ≤ r_safe * R := (by simpa [Metric.mem_ball, dist_eq_norm] using ha : _ < _).le
    have hbd := hinv_safe hz hUz hR h1
    rw [Metric.mem_ball, dist_zero_right]
    linarith [mul_pos (Part4aEqualAreaAndDiv.c_ea_pos d hd) hR]
  have hL_cd_open : ContDiffOn ℝ ∞ (fun a => fderiv ℝ P (Pinv a))
      (Metric.ball (R • (z : Amb d)) (r_safe * R)) := by
    have hfdP_open : ContDiffOn ℝ ∞ (fderiv ℝ P) (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) := by
      intro u hu
      have h1 : ContDiffAt ℝ ∞ P u := hP_cd_open.contDiffAt (Metric.isOpen_ball.mem_nhds hu)
      exact (h1.fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact hfdP_open.comp hPinv_cd_open hPinv_maps
  have hξ_cd_open : ContDiffOn ℝ ∞ (fun a => w (Pinv a))
      (Metric.ball (R • (z : Amb d)) (r_safe * R)) :=
    hw_cd.comp_contDiffOn hPinv_cd_open
  have hv_supp_amb : ∀ a : Amb d, 6 * Real.sqrt (d : ℝ) * T < ‖a - R • (z : Amb d)‖ → v a = 0 := by
    intro a ha
    have hχ0 : χ a = 0 := Part6bCapDiscrepancy.capCut_eq_zero (R • (z : Amb d)) (by positivity)
      (by linarith [hsqdT_pos]) ha.le
    simp [v, hχ0]
  have hv_cd : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro a
    by_cases ha : ‖a - R • (z : Amb d)‖ < 8 * Real.sqrt (d : ℝ) * T
    · have ha_safe : a ∈ Metric.ball (R • (z : Amb d)) (r_safe * R) := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith [hsqdT_pos, hT_le_rsafe]
      have hev : v =ᶠ[𝓝 a] fun q => χ q • (fderiv ℝ P (Pinv q) (w (Pinv q))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ha_safe] with q hq
        have hq' : ‖q - R • (z : Amb d)‖ < r_safe * R := by simpa [Metric.mem_ball, dist_eq_norm] using hq
        simp [v, v_raw, hq']
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact hχ_cd.contDiffAt.smul
        ((hL_cd_open.contDiffAt (Metric.isOpen_ball.mem_nhds ha_safe)).clm_apply
          (hξ_cd_open.contDiffAt (Metric.isOpen_ball.mem_nhds ha_safe)))
    · push Not at ha
      have hev : v =ᶠ[𝓝 a] 0 := by
        have hopen : IsOpen {q : Amb d | 6 * Real.sqrt (d : ℝ) * T < ‖q - R • (z : Amb d)‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds (by linarith [hsqdT_pos] : 6 * Real.sqrt (d : ℝ) * T < ‖a - R • (z : Amb d)‖)]
          with q hq
        exact hv_supp_amb q hq
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hv_tan : ∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0 := by
    intro y
    by_cases hy : ‖R • (y : Amb d) - R • (z : Amb d)‖ < r_safe * R
    · have hy_norm : ‖R • (y : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR.le, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
      have hy_close : ‖R • (y : Amb d) - R • (z : Amb d)‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
        have h2 : r_safe ≤ Part4aEqualAreaAndDiv.c_ea' d :=
          hr_safe_le.trans (by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd])
        exact hy.trans_le (mul_le_mul_of_nonneg_right h2 hR.le)
      obtain ⟨hPPinv, hPinv_lt⟩ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR hy_norm hy_close
      have htan := eaChart_fderiv_tangent hd hz hUz hR hPinv_lt (w (Pinv (R • (y : Amb d))))
      rw [hPPinv, real_inner_smul_right] at htan
      have h0 : ⟪fderiv ℝ P (Pinv (R • (y : Amb d))) (w (Pinv (R • (y : Amb d)))), (y : Amb d)⟫ = 0 :=
        (mul_eq_zero.mp htan).resolve_left hR.ne'
      simp only [v, v_raw, hy, ↓reduceIte, real_inner_smul_left, h0, mul_zero]
    · push Not at hy
      have hv0 : v (R • (y : Amb d)) = 0 := hv_supp_amb _ (by linarith [hsqdT_pos, hT_le_rsafe])
      rw [hv0, inner_zero_left]
  have hv_div : ∀ y : S d, sphereDiv R v (R • (y : Amb d)) = ψ (R • (y : Amb d)) := by
    refine pushforward_sphereDiv_eq hd (z := z) hR (hψ_cd.of_le (by simp)) ?_ (hw_cd.of_le (by simp))
      hw_supp hw_in (fun u hu => by
        rw [hw_div u]
        have hu' : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R := by simpa [Metric.mem_ball, dist_zero_right] using hu
        simp [ψE, hu', P, U])
      (hv_cd.of_le (by simp)) hv_tan ?_ ?_
    · intro y hy
      apply hψ_supp
      by_contra hle; push Not at hle
      have hy_norm : ‖R • (y : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR.le, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
      have hy_close : ‖R • (y : Amb d) - R • (z : Amb d)‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
        have h1 : 16 * Real.sqrt (d : ℝ) * T ≤ Part4aEqualAreaAndDiv.c_ea' d / 2 * R :=
          hT_le_rsafe.trans (mul_le_mul_of_nonneg_right hr_safe_le hR.le)
        have hpos : 0 < Part4aEqualAreaAndDiv.c_ea' d * R :=
          mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR
        have hT_le_sq : T ≤ Real.sqrt (d : ℝ) * T := by nlinarith only [hsqd_ge1, hT]
        linarith
      obtain ⟨hPPinv, hPinv_lt⟩ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR hy_norm hy_close
      exact hy ⟨Pinv (R • (y : Amb d)), by simpa [Metric.mem_ball, dist_zero_right] using hPinv_lt, hPPinv⟩
    · intro y hy
      have hgt : 6 * Real.sqrt (d : ℝ) * T < ‖R • (y : Amb d) - R • (z : Amb d)‖ := by
        by_contra hle; push Not at hle
        have hy_norm : ‖R • (y : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg hR.le, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
        have hy_close : ‖R • (y : Amb d) - R • (z : Amb d)‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
          have h1 : 16 * Real.sqrt (d : ℝ) * T ≤ Part4aEqualAreaAndDiv.c_ea' d / 2 * R :=
            hT_le_rsafe.trans (mul_le_mul_of_nonneg_right hr_safe_le hR.le)
          have hpos : 0 < Part4aEqualAreaAndDiv.c_ea' d * R :=
            mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR
          linarith [h1, hsqdT_pos, hpos]
        obtain ⟨hPPinv, hPinv_lt⟩ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR hy_norm hy_close
        exact hy ⟨Pinv (R • (y : Amb d)), by simpa [Metric.mem_ball, dist_zero_right] using hPinv_lt, hPPinv⟩
      have hev : v =ᶠ[𝓝 (R • (y : Amb d))] fun _ => 0 := by
        have hopen : IsOpen {q : Amb d | 6 * Real.sqrt (d : ℝ) * T < ‖q - R • (z : Amb d)‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds hgt] with q hq
        exact hv_supp_amb q hq
      refine ⟨hev.self_of_nhds, ?_⟩
      unfold sphereDiv ambDiv
      rw [hev.fderiv_eq, fderiv_const_apply, zero_apply,
        inner_zero_left, mul_zero, sub_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hevi : (fun q : Amb d => v q i) =ᶠ[𝓝 (R • (y : Amb d))] fun _ => 0 :=
        hev.mono fun q hq => by simp [hq]
      rw [hevi.fderiv_eq, fderiv_const_apply, zero_apply]
    · intro u hu
      change v (P u) = fderiv ℝ P u (w u)
      have hPinvP : Pinv (P u) = u :=
        Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd (z : Amb d) hUz hR (Metric.ball_subset_closedBall hu)
      by_cases hu_sm : ‖u‖ < 2 * Real.sqrt (d : ℝ) * T
      · have hbi := Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR
          (Metric.ball_subset_closedBall hu)
          (Metric.mem_closedBall_self (mul_nonneg (Part4aEqualAreaAndDiv.c_ea_pos d hd).le hR.le))
        rw [Part4aEqualAreaAndDiv.eaChart_zero d hd (z : Amb d) U R, sub_zero] at hbi
        have hdist_lt : ‖P u - R • (z : Amb d)‖ ≤ 9 / 2 * Real.sqrt (d : ℝ) * T := by linarith [hbi.2]
        have hdist_safe : ‖P u - R • (z : Amb d)‖ < r_safe * R := by linarith
        have hχ1 : χ (P u) = 1 := Part6bCapDiscrepancy.capCut_eq_one (R • (z : Amb d)) (by positivity)
          (by linarith [hsqdT_pos]) hdist_lt
        simp only [v, v_raw, hχ1, one_smul, hdist_safe, ↓reduceIte, hPinvP]
      · push Not at hu_sm
        have hw0 : w u = 0 := hw_zero_ball u hu_sm
        rw [hw0, map_zero]
        dsimp only [v, v_raw]
        split_ifs with hsafe
        · rw [hPinvP, hw0, map_zero, smul_zero]
        · rw [smul_zero]
  -- Step 5: Derivative bounds on v for j ≤ k
  have hv_der : ∀ j ≤ k, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ j v a‖ ≤ C_inv * B * (6 * Real.sqrt (d : ℝ) * T) ^ (1 - (j : ℝ)) := by
    intro j hj a
    by_cases ha : 6 * Real.sqrt (d : ℝ) * T < ‖a - R • (z : Amb d)‖
    · have hev : v =ᶠ[𝓝 a] 0 := by
        have hopen : IsOpen {q : Amb d | 6 * Real.sqrt (d : ℝ) * T < ‖q - R • (z : Amb d)‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds ha] with q hq
        exact hv_supp_amb q hq
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      have hz0 : ‖iteratedFDeriv ℝ j (0 : Amb d → Amb d) a‖ = 0 := by
        cases j with
        | zero => simp
        | succ m =>
          change ‖iteratedFDeriv ℝ (m + 1) (fun _ : Amb d => (0 : Amb d)) a‖ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
      rw [hz0]; positivity
    · push Not at ha
      have ha_safe : a ∈ Metric.ball (R • (z : Amb d)) (r_safe * R) := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith [hsqdT_pos, hT_le_rsafe]
      have ha_eai : ‖a - R • (z : Amb d)‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
        have h2 : r_safe ≤ Part4aEqualAreaAndDiv.c_ea' d :=
          hr_safe_le.trans (by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd])
        exact (by linarith [hsqdT_pos, hT_le_rsafe] : ‖a - R • (z : Amb d)‖ ≤ r_safe * R).trans
          (mul_le_mul_of_nonneg_right h2 hR.le)
      have hev : v =ᶠ[𝓝 a] fun q => χ q • (fderiv ℝ P (Pinv q) (w (Pinv q))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ha_safe] with q hq
        have hq' : ‖q - R • (z : Amb d)‖ < r_safe * R := by simpa [Metric.mem_ball, dist_eq_norm] using hq
        simp [v, v_raw, hq']
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      -- Bound L(q) = fderiv ℝ P (Pinv q) at a
      have hL_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun q => fderiv ℝ P (Pinv q)) a‖ ≤
          C_L * T ^ (-(m : ℝ)) := by
        intro m hm
        have hfdP_open : ContDiffOn ℝ (m : ℕ) (fderiv ℝ P) (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) :=
          fun u hu => (((hP_cd_open.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).fderiv_right
            (m := ∞) (by simp)).of_le (by simp)).contDiffWithinAt
        have hcomp := norm_iteratedFDeriv_comp_scale_le (g := fderiv ℝ P) (f := Pinv)
          (s := Metric.ball (R • (z : Amb d)) (r_safe * R))
          (t := Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) (x := a) (n := m)
          (lam := R) (C := C_ea) (D := D_eai) hR Metric.isOpen_ball Metric.isOpen_ball hPinv_maps ha_safe
          hfdP_open (hPinv_cd_open.of_le (by simp)) hCea_pos.le (by positivity)
          (fun i hi => by
            rw [norm_iteratedFDeriv_fderiv_eq]
            have hPi := (hea_bd hz hUz hR (Metric.ball_subset_closedBall (hPinv_maps ha_safe))).2.1
              (i + 1) (by omega) (by omega)
            rwa [show 1 - ((i + 1 : ℕ) : ℝ) = -(i : ℝ) by push_cast; ring] at hPi)
          (fun i hi1 him => by
            have hI := (heai_bd hz hUz hR ha_eai).2 i hi1 (by omega)
            have hCe : C_eai ≤ D_eai ^ i := by
              calc C_eai ≤ D_eai := le_max_left _ _
                _ = D_eai ^ 1 := (pow_one D_eai).symm
                _ ≤ D_eai ^ i := pow_le_pow_right₀ hDeai_ge1 hi1
            exact hI.trans (mul_le_mul_of_nonneg_right hCe (by positivity)))
        have hR_le : R ^ (-(m : ℝ)) ≤ T ^ (-(m : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hT hT_le_R (neg_nonpos.mpr (Nat.cast_nonneg m))
        have hCL_ge : (m.factorial : ℝ) * C_ea * D_eai ^ m ≤ C_L := by
          have h1 : (m.factorial : ℝ) * C_ea * D_eai ^ m ≤ (k.factorial : ℝ) * C_ea * D_eai ^ k := by
            have hf : (m.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hm
            have hd' : D_eai ^ m ≤ D_eai ^ k := pow_le_pow_right₀ hDeai_ge1 hm
            gcongr
          exact h1.trans (le_max_right _ _)
        calc ‖iteratedFDeriv ℝ m (fun q => fderiv ℝ P (Pinv q)) a‖
            ≤ (m.factorial : ℝ) * C_ea * D_eai ^ m * R ^ (-(m : ℝ)) := hcomp
          _ ≤ C_L * T ^ (-(m : ℝ)) :=
              mul_le_mul hCL_ge hR_le (by positivity) (lt_of_lt_of_le hCea_pos (le_max_left _ _)).le
      -- Bound ξ(q) = w (Pinv q) at a
      have hξ_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun q => w (Pinv q)) a‖ ≤
          C_w * B * T ^ (1 - (m : ℝ)) := by
        intro m hm
        have h2T_le_R : 2 * T ≤ R := by
          have hcea_le : Part4aEqualAreaAndDiv.c_ea d ≤ 1 := by
            unfold Part4aEqualAreaAndDiv.c_ea
            have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
              calc Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ Real.sqrt 1 :=
                    Real.sqrt_le_sqrt ((Part4aEqualAreaAndDiv.delta_ea_le d hd).trans (by norm_num))
                _ = 1 := Real.sqrt_one
            linarith
          have hhalf : Part4aEqualAreaAndDiv.c_ea d * R / 2 ≤ R := by nlinarith only [hcea_le, hR]
          linarith [h2T_lt_cea, hhalf]
        have hcomp := norm_iteratedFDeriv_comp_scale_le (g := w) (f := Pinv)
          (s := Metric.ball (R • (z : Amb d)) (r_safe * R)) (t := Set.univ) (x := a) (n := m)
          (lam := 2 * T) (C := C_box * (C_pull * B) * (2 * T)) (D := D_eai)
          (by positivity) Metric.isOpen_ball isOpen_univ (fun _ _ => Set.mem_univ _) ha_safe
          (hw_cd.of_le (by simp)).contDiffOn (hPinv_cd_open.of_le (by simp)) (by positivity) (by positivity)
          (fun i hi => by
            have hwi := hw_der i (by omega) (Pinv a)
            calc ‖iteratedFDeriv ℝ i w (Pinv a)‖
                ≤ C_box * (C_pull * B) * (2 * T) ^ (1 - (i : ℝ)) := hwi
              _ = C_box * (C_pull * B) * (2 * T) * (2 * T) ^ (-(i : ℝ)) := by
                  rw [show (1 - (i : ℝ)) = (1 : ℝ) + -(i : ℝ) by ring,
                    Real.rpow_add (by positivity : (0 : ℝ) < 2 * T), Real.rpow_one]; ring)
          (fun i hi1 him => by
            have hI := (heai_bd hz hUz hR ha_eai).2 i hi1 (by omega)
            have hCe : C_eai ≤ D_eai ^ i := by
              calc C_eai ≤ D_eai := le_max_left _ _
                _ = D_eai ^ 1 := (pow_one D_eai).symm
                _ ≤ D_eai ^ i := pow_le_pow_right₀ hDeai_ge1 hi1
            have hR_le : R ^ (1 - (i : ℝ)) ≤ (2 * T) ^ (1 - (i : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h2T_le_R (by
                have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
                linarith)
            exact hI.trans (mul_le_mul hCe hR_le (by positivity) (by positivity)))
        have h2_le : (2 : ℝ) ^ (1 - (m : ℝ)) ≤ 2 := by
          calc (2 : ℝ) ^ (1 - (m : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
            _ = 2 := Real.rpow_one 2
        have hCw_ge : (m.factorial : ℝ) * (C_box * C_pull * 2) * D_eai ^ m ≤ C_w := by
          have h1 : (m.factorial : ℝ) * (C_box * C_pull * 2) * D_eai ^ m ≤
              (k.factorial : ℝ) * (C_box * C_pull * 2) * D_eai ^ k := by
            have hf : (m.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hm
            have hd' : D_eai ^ m ≤ D_eai ^ k := pow_le_pow_right₀ hDeai_ge1 hm
            gcongr
          exact h1.trans (le_max_right _ _)
        have h2T_split : (2 * T) * (2 * T) ^ (-(m : ℝ)) = (2 : ℝ) ^ (1 - (m : ℝ)) * T ^ (1 - (m : ℝ)) := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT.le,
            show (1 - (m : ℝ)) = (1 : ℝ) + -(m : ℝ) by ring,
            Real.rpow_add (by positivity : (0 : ℝ) < 2 * T), Real.rpow_one]
        calc ‖iteratedFDeriv ℝ m (fun q => w (Pinv q)) a‖
            ≤ (m.factorial : ℝ) * (C_box * (C_pull * B) * (2 * T)) * D_eai ^ m * (2 * T) ^ (-(m : ℝ)) := hcomp
          _ = (m.factorial : ℝ) * (C_box * C_pull) * D_eai ^ m * B * ((2 * T) * (2 * T) ^ (-(m : ℝ))) := by ring
          _ = (m.factorial : ℝ) * (C_box * C_pull) * D_eai ^ m * B * ((2 : ℝ) ^ (1 - (m : ℝ)) * T ^ (1 - (m : ℝ))) := by
              rw [h2T_split]
          _ ≤ (m.factorial : ℝ) * (C_box * C_pull) * D_eai ^ m * B * (2 * T ^ (1 - (m : ℝ))) := by gcongr
          _ = ((m.factorial : ℝ) * (C_box * C_pull * 2) * D_eai ^ m) * B * T ^ (1 - (m : ℝ)) := by ring
          _ ≤ C_w * B * T ^ (1 - (m : ℝ)) := by gcongr
      -- Bound pushforward g(q) = fderiv ℝ P (Pinv q) (w (Pinv q)) at a via norm_iteratedFDeriv_clm_apply_open_le
      have hpush_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun q => fderiv ℝ P (Pinv q) (w (Pinv q))) a‖ ≤
          C_push * B * T ^ (1 - (m : ℝ)) := by
        intro m hm
        have hleib := norm_iteratedFDeriv_clm_apply_open_le Metric.isOpen_ball ha_safe
          (hL_cd_open.of_le (by simp)) (hξ_cd_open.of_le (by simp)) (n := m)
        have hsum_c : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = (2 : ℝ) ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hm
        calc ‖iteratedFDeriv ℝ m (fun q => fderiv ℝ P (Pinv q) (w (Pinv q))) a‖
            ≤ ∑ i ∈ Finset.range (m + 1),
                (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => fderiv ℝ P (Pinv q)) a‖ *
                  ‖iteratedFDeriv ℝ (m - i) (fun q => w (Pinv q)) a‖ := hleib
          _ ≤ ∑ i ∈ Finset.range (m + 1),
                (m.choose i : ℝ) * (C_L * T ^ (-(i : ℝ))) * (C_w * B * T ^ (1 - ((m - i : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 := hL_bd i (by omega)
              have h2 := hξ_bd (m - i) (by omega)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by
                have : 0 < C_L := lt_of_lt_of_le hCea_pos (le_max_left _ _); positivity)
          _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_L * C_w * B * T ^ (1 - (m : ℝ))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi => ?_
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hTp : T ^ (-(i : ℝ)) * T ^ (1 - ((m - i : ℕ) : ℝ)) = T ^ (1 - (m : ℝ)) := by
                rw [← Real.rpow_add hT]; congr 1; rw [Nat.cast_sub him]; ring
              calc (m.choose i : ℝ) * (C_L * T ^ (-(i : ℝ))) * (C_w * B * T ^ (1 - ((m - i : ℕ) : ℝ)))
                  = (m.choose i : ℝ) * (C_L * C_w * B * (T ^ (-(i : ℝ)) * T ^ (1 - ((m - i : ℕ) : ℝ)))) := by ring
                _ = _ := by rw [hTp]
          _ = (2 : ℝ) ^ m * C_L * C_w * B * T ^ (1 - (m : ℝ)) := by rw [hsum_c]; ring
          _ ≤ (2 : ℝ) ^ k * C_L * C_w * B * T ^ (1 - (m : ℝ)) := by
              have hCL_pos : 0 < C_L := lt_of_lt_of_le hCea_pos (le_max_left _ _)
              have hCw_pos : 0 < C_w := lt_of_lt_of_le (by positivity) (le_max_left _ _)
              gcongr
          _ = C_push * B * T ^ (1 - (m : ℝ)) := rfl
      -- Multiply by χ via bilinear lsmul (`ContinuousLinearMap.lsmul ℝ ℝ`)
      have hχ_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i χ a‖ ≤ C_cut * T ^ (-(i : ℝ)) := fun i hi => by
        have h1 := hcut_bd (R • (z : Amb d)) (a := 9 / 2 * Real.sqrt (d : ℝ) * T)
          (b := 6 * Real.sqrt (d : ℝ) * T) (by positivity) (by linarith [hsqdT_pos]) i hi a
        have hdiff : 6 * Real.sqrt (d : ℝ) * T - 9 / 2 * Real.sqrt (d : ℝ) * T =
            3 / 2 * Real.sqrt (d : ℝ) * T := by ring
        rw [hdiff] at h1
        have hT_le_sq : T ≤ Real.sqrt (d : ℝ) * T := by nlinarith only [hsqd_ge1, hT]
        have hpow_le : (3 / 2 * Real.sqrt (d : ℝ) * T) ^ (-(i : ℝ)) ≤ T ^ (-(i : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hT (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg i))
        exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by linarith : (0 : ℝ) ≤ C_cut))
      have hsmul_leib := norm_iteratedFDeriv_smul_open_le Metric.isOpen_ball ha_safe
        (hχ_cd.of_le (by simp)).contDiffOn
        ((hL_cd_open.clm_apply hξ_cd_open).of_le (by simp)) (n := j)
      have hsum_c : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
      have hT_to_6 : T ^ (1 - (j : ℝ)) ≤ (6 * Real.sqrt (d : ℝ)) ^ k * (6 * Real.sqrt (d : ℝ) * T) ^ (1 - (j : ℝ)) := by
        have h6ge1 : 1 ≤ 6 * Real.sqrt (d : ℝ) := by linarith
        have hpow_ge : (6 * Real.sqrt (d : ℝ)) ^ ((j : ℝ) - 1) ≤ (6 * Real.sqrt (d : ℝ)) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h6ge1 (by
            have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
            linarith)
        rw [Real.rpow_natCast] at hpow_ge
        calc T ^ (1 - (j : ℝ))
            = (6 * Real.sqrt (d : ℝ)) ^ ((j : ℝ) - 1) * (6 * Real.sqrt (d : ℝ) * T) ^ (1 - (j : ℝ)) := by
              rw [Real.mul_rpow (by positivity) hT.le, ← mul_assoc, ← Real.rpow_add (by positivity),
                show (j : ℝ) - 1 + (1 - (j : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
          _ ≤ (6 * Real.sqrt (d : ℝ)) ^ k * (6 * Real.sqrt (d : ℝ) * T) ^ (1 - (j : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      have hCL_pos : 0 < C_L := lt_of_lt_of_le hCea_pos (le_max_left _ _)
      have hCw_pos : 0 < C_w := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hCpush_pos : 0 < C_push := by dsimp only [C_push]; positivity
      have h3ge1 : (1 : ℝ) ≤ (3 * Real.sqrt (d : ℝ)) ^ k := one_le_pow₀ (by linarith)
      calc ‖iteratedFDeriv ℝ j (fun q => χ q • (fderiv ℝ P (Pinv q) (w (Pinv q)))) a‖
          ≤ ∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ a‖ *
                  ‖iteratedFDeriv ℝ (j - i) (fun q => fderiv ℝ P (Pinv q) (w (Pinv q))) a‖ := hsmul_leib
        _ ≤ ∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * (C_cut * T ^ (-(i : ℝ))) * (C_push * B * T ^ (1 - ((j - i : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd i (by omega)) (Nat.cast_nonneg _))
                (hpush_bd (j - i) (by omega)) (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (C_cut * C_push * B * T ^ (1 - (j : ℝ))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hTp : T ^ (-(i : ℝ)) * T ^ (1 - ((j - i : ℕ) : ℝ)) = T ^ (1 - (j : ℝ)) := by
                rw [← Real.rpow_add hT]; congr 1; rw [Nat.cast_sub hij]; ring
              calc (j.choose i : ℝ) * (C_cut * T ^ (-(i : ℝ))) * (C_push * B * T ^ (1 - ((j - i : ℕ) : ℝ)))
                  = (j.choose i : ℝ) * (C_cut * C_push * B * (T ^ (-(i : ℝ)) * T ^ (1 - ((j - i : ℕ) : ℝ)))) := by ring
                _ = _ := by rw [hTp]
        _ = (2 : ℝ) ^ j * C_cut * C_push * B * T ^ (1 - (j : ℝ)) := by rw [hsum_c]; ring
        _ ≤ (2 : ℝ) ^ k * C_cut * C_push * B * ((6 * Real.sqrt (d : ℝ)) ^ k * (6 * Real.sqrt (d : ℝ) * T) ^ (1 - (j : ℝ))) := by
              gcongr
        _ = ((2 : ℝ) ^ k * C_cut * C_push * 1 * (6 * Real.sqrt (d : ℝ)) ^ k) * B *
              (6 * Real.sqrt (d : ℝ) * T) ^ (1 - (j : ℝ)) := by ring
        _ ≤ C_inv * B * (6 * Real.sqrt (d : ℝ) * T) ^ (1 - (j : ℝ)) := by
              dsimp only [C_inv]; gcongr
  exact ⟨v, hv_cd, hv_supp_amb, hv_tan, hv_div, hv_der⟩

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aDivInv
