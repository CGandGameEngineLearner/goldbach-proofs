import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CapEndpoint

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff Convolution
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
  (eucDiv exists_smooth_bump_Ioo exists_div_right_inverse)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CapEndpoint (PotentialAvgHyp)

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialAvgLift

/-! ### Section 1: Eq. (20) Interface, Shared Helpers, and Unit-Mass Bump -/

/-- Eq. (20) hypothesis on divergence-form potential averages with `k ≤ 2` derivative control. -/
def DivAvgHyp (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (c_div C20 : ℝ) (N0 : ℕ), 0 < c_div ∧ c_div ≤ 1 / 16 ∧ 0 < C20 ∧ 2 ≤ N0 ∧
    ∀ {N : ℕ}, N0 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T B : ℝ}, 1 ≤ T → T ≤ c_div * R_scale d N → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, (∃ i : Fin d, T ≤ |u.ofLp i|) → w u = 0) →
          (∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k w u‖ ≤ B * T ^ (1 - (k : ℝ))) →
          |∫ u : Ed d, (R_scale d N ^ (-((d : ℝ) - 1)) *
            (U_full d N x (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u)).1 - (N : ℝ))) *
            eucDiv d w u ∂volume| ≤ C20 * B * T ^ ((d : ℝ) - 1 / 80)

private def F_flat (d : ℕ) (hd : 2 ≤ d) (N : ℕ) (x : Fin N → Sphere d)
    (U : E d ≃ₗᵢ[ℝ] E d) (u : Ed d) : ℝ :=
  R_scale d N ^ (-((d : ℝ) - 1)) *
    (U_full d N x (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u)).1 - (N : ℝ))

private def ZeroMeanProp (d : ℕ) (hd : 2 ≤ d) (c_div C_zm : ℝ) (N0 : ℕ) : Prop :=
  ∀ {N : ℕ}, N0 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
    ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T B : ℝ}, 1 ≤ T → T ≤ c_div * R_scale d N → 0 ≤ B →
      ∀ {φ : Ed d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ →
        (∀ u : Ed d, (∃ i : Fin d, T ≤ |u.ofLp i|) → φ u = 0) →
        (∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k φ u‖ ≤ B * T ^ (-(k : ℝ))) →
        ∫ u : Ed d, φ u ∂volume = 0 →
        |∫ u : Ed d, F_flat d hd N x U u * φ u ∂volume| ≤ C_zm * B * T ^ ((d : ℝ) - 1 / 80)

private lemma inv_smul_norm_le_half {d : ℕ} {R : ℝ} (hR : 0 < R) {u : Ed d} (hu : ‖u‖ ≤ R / 2) :
    ‖R⁻¹ • u‖ ≤ 1 / 2 := by
  rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h1 : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
  linarith [mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hR.le)]

private lemma inv_smul_norm_lt_half {d : ℕ} {R : ℝ} (hR : 0 < R) {u : Ed d} (hu : ‖u‖ < R / 2) :
    ‖R⁻¹ • u‖ < 1 / 2 := by
  rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h1 : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
  linarith [mul_lt_mul_of_pos_left hu (inv_pos.mpr hR)]

private lemma hasCompactSupport_of_norm_ge {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [ProperSpace E'] {f : E' → ℝ} {T : ℝ} (h : ∀ u : E', T ≤ ‖u‖ → f u = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 T) fun u hu => by
    rw [mem_closedBall, dist_zero_right]; by_contra hgt; exact hu (h u (le_of_not_ge hgt))

private lemma iteratedFDeriv_eq_zero_of_ev {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ} {u : E'} (hev : f =ᶠ[𝓝 u] 0) (k : ℕ) :
    iteratedFDeriv ℝ k f u = 0 := by
  rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
  ext v; induction k with | zero => simp | succ _ _ => simp

private lemma chart_img_measurableSet (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ ball 0 (R / 2)) :
    MeasurableSet ((Subtype.val : Sphere d → E d) ⁻¹'
      (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))) := by
  let S' : Set (Ed d) := (fun u : Ed d => R⁻¹ • u) '' S
  have hS'_eq : S' = (fun v : Ed d => R • v) ⁻¹' S := by
    ext v; simp only [S', mem_image, mem_preimage]
    exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, smul_inv_smul₀ hR.ne']; exact hu,
           fun hv => ⟨R • v, hv, inv_smul_smul₀ hR.ne' v⟩⟩
  have hS'_m : MeasurableSet S' := by rw [hS'_eq]; exact hSm.preimage (continuous_const_smul R).measurable
  have hS'_sub : S' ⊆ ball 0 (1 / 2) := by
    rintro _ ⟨u, hu, rfl⟩; rw [mem_ball, dist_zero_right]
    exact inv_smul_norm_lt_half hR (by simpa [mem_ball, dist_zero_right] using hS hu)
  have hpre : (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' S') =
      (restrictSphere U).symm ⁻¹' ((Subtype.val : Sphere d → E d) ⁻¹' (eaChart0 d hd '' S')) := by
    ext y; change y.1 ∈ eaUnit d hd U '' S' ↔ U.symm y.1 ∈ eaChart0 d hd '' S'
    simp only [eaUnit, mem_image]
    exact ⟨fun ⟨z, hz, heq⟩ => ⟨z, hz, by rw [← heq, U.symm_apply_apply]⟩,
           fun ⟨z, hz, heq⟩ => ⟨z, hz, by rw [heq, U.apply_symm_apply]⟩⟩
  rw [hpre]
  exact (eaChart0_sphere_preimage_measurableSet d hd hS'_m hS'_sub).preimage
    (restrictSphere U).symm.continuous.measurable

private lemma mem_eaUnit_ball_of_close (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}
    (hR : 0 < R) {y : Sphere d} (hy : ‖U.symm y.1 - (e0 d).1‖ < 1 / 8) :
    y ∈ (Subtype.val : Sphere d → E d) ⁻¹'
      (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' ball (0 : Ed d) (R / 4))) := by
  have hinv := eaChart0_eaChart0Inv d hd (x := U.symm y.1)
    (by rw [U.symm.norm_map, norm_sphere_val y]) (by change ‖U.symm y.1 - (e0 d).1‖ ≤ 1 / 4; linarith)
  have hbi := (eaChart0_bilipschitz d hd (eaChart0Inv d hd (U.symm y.1))
    (by simpa [mem_closedBall, dist_zero_right] using hinv.2)
    (0 : Ed d) (mem_closedBall_self (by norm_num))).1
  rw [sub_zero, hinv.1, eaChart0_zero] at hbi
  have hv_lt : ‖eaChart0Inv d hd (U.symm y.1)‖ < 1 / 4 := by
    change (1 / 2) * ‖eaChart0Inv d hd (U.symm y.1)‖ ≤ ‖U.symm y.1 - (e0 d).1‖ at hbi; linarith
  refine ⟨eaChart0Inv d hd (U.symm y.1), ⟨R • eaChart0Inv d hd (U.symm y.1), ?_, inv_smul_smul₀ hR.ne' _⟩, ?_⟩
  · rw [mem_ball, dist_zero_right, norm_smul, norm_eq_abs, abs_of_pos hR]; nlinarith
  · unfold eaUnit; rw [hinv.1, U.apply_symm_apply]

private lemma integrable_U_full_sub {d N : ℕ} (hd : 2 ≤ d) (x : Fin N → Sphere d) :
    Integrable (fun y : Sphere d => U_full d N x y.1 - (N : ℝ)) (σ d) :=
  (integrable_finsetSum Finset.univ fun j _ =>
    (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
      (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])).sub (integrable_const _)

private lemma flat_zero_mean_bound {d : ℕ} (hd : 2 ≤ d) {c_div C20 : ℝ} {N0 : ℕ} (hC20 : 0 < C20)
    (hDiv : ∀ {N : ℕ}, N0 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T B : ℝ}, 1 ≤ T → T ≤ c_div * R_scale d N → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, (∃ i : Fin d, T ≤ |u.ofLp i|) → w u = 0) →
          (∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k w u‖ ≤ B * T ^ (1 - (k : ℝ))) →
          |∫ u : Ed d, F_flat d hd N x U u * eucDiv d w u ∂volume| ≤ C20 * B * T ^ ((d : ℝ) - 1 / 80)) :
    ∃ C_zm > 0, ZeroMeanProp d hd c_div C_zm N0 := by
  obtain ⟨C_inv, hCinv_pos, hinv⟩ := exists_div_right_inverse d (by omega) 2
  refine ⟨C20 * C_inv, mul_pos hC20 hCinv_pos,
    fun {N} hN {x} hx U {T B} hT1 hTR hB {φ} hφ hsupp hbd hint => ?_⟩
  obtain ⟨w, hw_s, hw_supp, hw_div, hw_bd⟩ := hinv T B (by linarith) hB φ hφ hsupp hbd hint
  have h1 := hDiv hN hx U hT1 hTR (mul_nonneg hCinv_pos.le hB) hw_s hw_supp hw_bd
  simp_rw [hw_div] at h1
  exact h1.trans_eq (by ring)

private structure BumpData (d : ℕ) where
  Φ0 : Ed d → ℝ
  M : ℝ
  hM : 1 ≤ M
  hs : ContDiff ℝ (⊤ : ℕ∞) Φ0
  hnn : ∀ u : Ed d, 0 ≤ Φ0 u
  hsupp : ∀ u : Ed d, 1 / 2 ≤ ‖u‖ → Φ0 u = 0
  hint : ∫ u : Ed d, Φ0 u ∂volume = 1
  hbd : ∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k Φ0 u‖ ≤ M

private lemma contDiff_finset_prod_real {E' ι : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (s : Finset ι) {f : ι → E' → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E' => (1 : ℝ)))
  | @insert a s ha ih =>
    rw [show (fun u => ∏ i ∈ insert a s, f i u) = fun u => f a u * ∏ i ∈ s, f i u from
      funext fun u => Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma exists_bumpData (d : ℕ) (hd : 2 ≤ d) : Nonempty (BumpData d) := by
  obtain ⟨η, hη_s, hη_nn, hη_supp, hη_int⟩ := exists_smooth_bump_Ioo
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let ηd : ℝ → ℝ := fun t => (d : ℝ) * η ((d : ℝ) * t)
  let Φ0 : Ed d → ℝ := fun u => ∏ i : Fin d, ηd (u.ofLp i)
  have hproj : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun u : Ed d => u.ofLp i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : Ed d →L[ℝ] ℝ).contDiff
  have hΦ_s : ContDiff ℝ (⊤ : ℕ∞) Φ0 :=
    contDiff_finset_prod_real Finset.univ fun i _ =>
      contDiff_const.mul (hη_s.comp (contDiff_const.mul (hproj i)))
  have hΦ_nn : ∀ u : Ed d, 0 ≤ Φ0 u := fun u =>
    Finset.prod_nonneg fun i _ => mul_nonneg hd_pos.le (hη_nn _)
  have hΦ_supp : ∀ u : Ed d, 1 / 2 ≤ ‖u‖ → Φ0 u = 0 := fun u hu => by
    have hex : ∃ i : Fin d, 1 / (2 * (d : ℝ)) ≤ |u.ofLp i| := by
      by_contra hall; push Not at hall
      have hsq : ‖u‖ ^ 2 < 1 / 4 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 ≤ (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 := by
          calc ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, (1 / (2 * (d : ℝ))) ^ 2 :=
                Finset.sum_le_sum fun i _ => by
                  rw [norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall i).le 2
            _ = (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 := by simp
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        rw [show (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 = 1 / (4 * (d : ℝ)) by field_simp [hd_pos.ne']; ring] at hsum
        have hlt4 : 1 / (4 * (d : ℝ)) < 1 / 4 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      nlinarith [norm_nonneg u]
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hmul : 1 / 2 ≤ |(d : ℝ) * u.ofLp i| := by
      rw [abs_mul, abs_of_pos hd_pos]
      have h2 : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by field_simp [hd_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hi hd_pos.le]
    simp [ηd, hη_supp _ hmul]
  have hηd_int : ∫ t : ℝ, ηd t ∂volume = 1 := by
    dsimp only [ηd]
    rw [integral_const_mul, Measure.integral_comp_mul_left (g := η) (d : ℝ),
      smul_eq_mul, abs_inv, abs_of_pos hd_pos, hη_int, mul_one, mul_inv_cancel₀ hd_pos.ne']
  have hΦ_int : ∫ u : Ed d, Φ0 u ∂volume = 1 := by
    have h1 := (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun f : Fin d → ℝ => ∏ i : Fin d, ηd (f i))
    dsimp only [Φ0]
    rw [h1, integral_fintype_prod_volume_eq_pow ηd, hηd_int, one_pow]
  have hexM : ∀ k : ℕ, ∃ Mk ≥ 0, ∀ u : Ed d, ‖iteratedFDeriv ℝ k Φ0 u‖ ≤ Mk := fun k => by
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Ed d) 1).exists_bound_of_continuousOn
      (hΦ_s.continuous_iteratedFDeriv (by simp)).continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : u ∈ closedBall (0 : Ed d) 1
    · exact (hM0 u hu).trans (le_max_left _ _)
    · rw [mem_closedBall, dist_zero_right, not_le] at hu
      have hev : Φ0 =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) continuous_norm).mem_nhds
          (by change (1 / 2 : ℝ) < ‖u‖; linarith)] with z hz; exact hΦ_supp z hz.le
      rw [iteratedFDeriv_eq_zero_of_ev hev k, norm_zero]; exact le_max_right _ _
  choose Mk _ hMk using hexM
  let M : ℝ := max 1 (max (Mk 0) (max (Mk 1) (Mk 2)))
  refine ⟨⟨Φ0, M, le_max_left _ _, hΦ_s, hΦ_nn, hΦ_supp, hΦ_int, fun k hk u => ?_⟩⟩
  exact (hMk k u).trans (by interval_cases k <;> simp [M])

private def bumpScale (d : ℕ) (P : BumpData d) (s : ℝ) (u : Ed d) : ℝ :=
  s ^ (-(d : ℝ)) * P.Φ0 (s⁻¹ • u)

private lemma bumpScale_contDiff {d : ℕ} (P : BumpData d) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpScale d P s) :=
  contDiff_const.mul (P.hs.comp (contDiff_id.const_smul s⁻¹))

private lemma bumpScale_nonneg {d : ℕ} (P : BumpData d) {s : ℝ} (hs : 0 < s) (u : Ed d) :
    0 ≤ bumpScale d P s u := mul_nonneg (Real.rpow_nonneg hs.le _) (P.hnn _)

private lemma bumpScale_supp {d : ℕ} (P : BumpData d) {s : ℝ} (hs : 0 < s) {u : Ed d}
    (hu : s / 2 ≤ ‖u‖) : bumpScale d P s u = 0 := by
  unfold bumpScale
  have h1 : 1 / 2 ≤ ‖s⁻¹ • u‖ := by
    rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have h2 : s⁻¹ * (s / 2) = 1 / 2 := by field_simp [hs.ne']
    linarith [mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hs.le)]
  rw [P.hsupp _ h1, mul_zero]

private lemma bumpScale_hasCompactSupport {d : ℕ} (P : BumpData d) {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (bumpScale d P s) :=
  hasCompactSupport_of_norm_ge fun _ hu => bumpScale_supp P hs hu

private lemma bumpScale_integral {d : ℕ} (P : BumpData d) {s : ℝ} (hs : 0 < s) :
    ∫ u : Ed d, bumpScale d P s u ∂volume = 1 := by
  unfold bumpScale
  rw [integral_const_mul, Measure.integral_comp_smul (volume : Measure (Ed d)) P.Φ0 s⁻¹,
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hs d), smul_eq_mul, P.hint,
    mul_one, ← Real.rpow_natCast s d, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]

private lemma bumpScale_deriv_bound {d : ℕ} (P : BumpData d) {s : ℝ} (hs : 0 < s)
    {k : ℕ} (hk : k ≤ 2) (u : Ed d) :
    ‖iteratedFDeriv ℝ k (bumpScale d P s) u‖ ≤ P.M * s ^ (-(d : ℝ) - (k : ℝ)) := by
  let L : Ed d →L[ℝ] Ed d := s⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
  have hL : ‖L‖ ≤ s⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le)
    fun v => by simp [L, norm_smul, abs_of_pos hs]
  rw [show bumpScale d P s = fun y => s ^ (-(d : ℝ)) • (P.Φ0 ∘ L) y from rfl,
    iteratedFDeriv_const_smul_apply' ((P.hs.comp L.contDiff).contDiffAt.of_le (by simp)),
    norm_smul, norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs _),
    L.iteratedFDeriv_comp_right P.hs u (by simp)]
  have hc := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k P.Φ0 (L u)) (fun _ : Fin k => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  have hpow : s ^ (-(d : ℝ)) * (s⁻¹) ^ k = s ^ (-(d : ℝ) - (k : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast s k, ← Real.rpow_neg hs.le, ← Real.rpow_add hs, sub_eq_add_neg]
  calc _ ≤ s ^ (-(d : ℝ)) * (‖iteratedFDeriv ℝ k P.Φ0 (L u)‖ * ‖L‖ ^ k) :=
        mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hs.le _)
    _ ≤ s ^ (-(d : ℝ)) * (P.M * (s⁻¹) ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (P.hbd k hk _)
          (pow_le_pow_left₀ (norm_nonneg _) hL k) (by positivity) (by linarith [P.hM]))
          (Real.rpow_nonneg hs.le _)
    _ = P.M * s ^ (-(d : ℝ) - (k : ℝ)) := by rw [← hpow]; ring

/-! ### Section 2: Integrability, Sphere-to-Flat Pullback, and Zero-Blowup Mollification -/

private lemma integrableOn_F_flat {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d) {S : Set (Ed d)}
    (hSm : MeasurableSet S) (hS : S ⊆ ball 0 (R_scale d N / 2)) :
    IntegrableOn (F_flat d hd N x U) S volume := by
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos hN
  let S' : Set (Ed d) := (fun u : Ed d => R⁻¹ • u) '' S
  have hS'_eq : S' = (fun v : Ed d => R • v) ⁻¹' S := by
    ext v; simp only [S', mem_image, mem_preimage]
    exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, smul_inv_smul₀ hR.ne']; exact hu,
           fun hv => ⟨R • v, hv, inv_smul_smul₀ hR.ne' v⟩⟩
  have hS'_m : MeasurableSet S' := by rw [hS'_eq]; exact hSm.preimage (continuous_const_smul R).measurable
  have hS'_sub : S' ⊆ ball 0 (1 / 2) := by
    rintro _ ⟨u, hu, rfl⟩; rw [mem_ball, dist_zero_right]
    exact inv_smul_norm_lt_half hR (by simpa [mem_ball, dist_zero_right] using hS hu)
  have hU_int_σ : Integrable (fun y : Sphere d => U_full d N x (U y.1) - (N : ℝ)) (σ d) :=
    ((measurePreserving_restrictSphere U).integrable_comp_emb (restrictSphere U).measurableEmbedding).mpr
      (integrable_U_full_sub hd x)
  have hU_toSph : Integrable (fun y : Sphere d => U_full d N x (U y.1) - (N : ℝ))
      ((volume : Measure (E d)).toSphere) := by
    have hsm : ((volume : Measure (E d)).toSphere univ) • σ d = (volume : Measure (E d)).toSphere := by
      unfold σ; rw [smul_smul, ENNReal.mul_inv_cancel (toSphere_univ_ne_zero d) (toSphere_univ_ne_top d), one_smul]
    rw [← hsm]; exact hU_int_σ.smul_measure (toSphere_univ_ne_top d)
  have hint_S' : IntegrableOn (fun v : Ed d => U_full d N x (eaUnit d hd U v) - (N : ℝ)) S' volume :=
    (integrableOn_eaChart0_iff d hd hS'_m hS'_sub (f := fun z => U_full d N x (U z) - (N : ℝ))
      hU_toSph.integrableOn.aestronglyMeasurable).mpr hU_toSph.integrableOn
  have hcomp : IntegrableOn (fun u : Ed d => U_full d N x (eaUnit d hd U (R⁻¹ • u)) - (N : ℝ)) S volume := by
    rw [← integrable_indicator_iff hSm]
    rw [← integrable_indicator_iff hS'_m] at hint_S'
    refine (hint_S'.comp_smul (inv_ne_zero hR.ne')).congr (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ S
    · have hu' : R⁻¹ • u ∈ S' := ⟨u, hu, rfl⟩
      simp only [indicator_of_mem hu, indicator_of_mem hu']
    · have hu' : R⁻¹ • u ∉ S' := fun h => by
        rw [hS'_eq, mem_preimage, smul_inv_smul₀ hR.ne'] at h; exact hu h
      simp only [indicator_of_notMem hu, indicator_of_notMem hu']
  refine (hcomp.const_mul (R ^ (-((d : ℝ) - 1)))).congr ?_
  filter_upwards [ae_restrict_mem hSm] with u hu
  have hu' : ‖(R_scale d N)⁻¹ • u‖ ≤ 1 / 2 :=
    inv_smul_norm_le_half hR (by simpa [mem_ball, dist_zero_right] using hS hu : ‖u‖ < R / 2).le
  dsimp only [F_flat, R]; rw [eaUnitSphere_val_of_le d hd U hu']

private lemma integrable_F_flat_mul {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d) {T : ℝ} (hTR : T < R_scale d N / 2)
    {φ : Ed d → ℝ} (hφ_c : Continuous φ) (hφ_supp : ∀ u : Ed d, T ≤ ‖u‖ → φ u = 0) :
    Integrable (fun u : Ed d => F_flat d hd N x U u * φ u) volume := by
  let S : Set (Ed d) := closedBall 0 T
  have hS_m : MeasurableSet S := isClosed_closedBall.measurableSet
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Ed d) T).exists_bound_of_continuousOn hφ_c.continuousOn
  have hF_int : Integrable (S.indicator (F_flat d hd N x U)) volume :=
    (integrable_indicator_iff hS_m).mpr (integrableOn_F_flat hd hN x U hS_m (closedBall_subset_ball hTR))
  refine (hF_int.norm.const_mul (max M 0)).mono' ?_ ?_
  · refine (hF_int.aestronglyMeasurable.mul hφ_c.aestronglyMeasurable).congr (Eventually.of_forall fun u => ?_)
    dsimp only [Pi.mul_apply]
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, zero_mul,
        hφ_supp u (by simpa [S, mem_closedBall, dist_zero_right] using hu : T < ‖u‖).le, mul_zero]
  · refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, norm_mul, mul_comm (max M 0)]
      exact mul_le_mul_of_nonneg_left ((hM u hu).trans (le_max_left _ _)) (norm_nonneg _)
    · rw [indicator_of_notMem hu, norm_zero, mul_zero,
        hφ_supp u (by simpa [S, mem_closedBall, dist_zero_right] using hu : T < ‖u‖).le,
        mul_zero, norm_zero]

private lemma N_mul_R_rpow_neg_s {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    (N : ℝ) * R_scale d N ^ (-((d : ℝ) - 1)) = R_scale d N := by
  have hR : 0 < R_scale d N := R_scale_pos hN
  rw [← R_scale_pow_d (d := d) (N := N) (by omega) hN, ← Real.rpow_natCast (R_scale d N) d,
    ← Real.rpow_add hR, show (d : ℝ) + -((d : ℝ) - 1) = 1 by ring, Real.rpow_one]

private lemma F_flat_sphere_pullback {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ ball 0 (R_scale d N / 2))
    {g : E d → ℝ} (hg_c : Continuous g)
    (hg_out : ∀ y : Sphere d,
      y ∉ (Subtype.val : Sphere d → E d) ⁻¹'
        (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S)) → g y.1 = 0) :
    ρ_sph d * ∫ u in S, F_flat d hd N x U u * g (eaUnit d hd U ((R_scale d N)⁻¹ • u)) ∂volume =
      R_scale d N * ∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * g y.1 ∂(σ d) := by
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos hN
  let A : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹'
    (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))
  have hA_m : MeasurableSet A := chart_img_measurableSet d hd U hR hSm hS
  let fg : E d → ℝ := fun z => (U_full d N x z - (N : ℝ)) * g z
  have hcongr_S : ∫ u in S, F_flat d hd N x U u * g (eaUnit d hd U (R⁻¹ • u)) ∂volume =
      ∫ u in S, R ^ (-((d : ℝ) - 1)) * fg (eaUnit d hd U (R⁻¹ • u)) ∂volume := by
    refine setIntegral_congr_fun hSm fun u hu => ?_
    have hu' : ‖(R_scale d N)⁻¹ • u‖ ≤ 1 / 2 :=
      inv_smul_norm_le_half hR (by simpa [mem_ball, dist_zero_right] using hS hu : ‖u‖ < R / 2).le
    dsimp only [F_flat, fg, R]; rw [eaUnitSphere_val_of_le d hd U hu']; ring
  have hmeas : AEStronglyMeasurable (fun y : Sphere d => fg y.1) ((σ d).restrict A) :=
    ((by unfold U_full; fun_prop : Measurable fun y : Sphere d => U_full d N x y.1 - (N : ℝ)).mul
      (hg_c.comp continuous_subtype_val).measurable).aestronglyMeasurable
  rw [hcongr_S, integral_const_mul, ← mul_assoc, mul_comm (ρ_sph d), mul_assoc,
    integral_eaMicro_eq_sigma d N hd hN U hSm hS (f := fg) hmeas, ← mul_assoc, mul_comm (R ^ _),
    N_mul_R_rpow_neg_s hd hN]
  congr 1; rw [← integral_indicator hA_m]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]; dsimp only [fg]; rw [hg_out y hy, mul_zero]

private lemma norm_iteratedFDeriv_comp_scale_le2 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₂ → ℝ} {g : E₁ → E₂} {u : E₁}
    (hf : ContDiffAt ℝ 2 f (g u)) (hg : ContDiffAt ℝ 2 g u)
    {Bf Cg r R : ℝ} (hBf : 0 ≤ Bf) (hCg : 1 ≤ Cg) (hr : 0 < r) (hr1 : r ≤ 1) (hR : 0 < R)
    (hf_bd : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f (g u)‖ ≤ Bf * r ^ (-(k : ℤ)))
    (hg_bd : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g u‖ ≤ Cg * R ^ (-(k : ℤ))) :
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (f ∘ g) u‖ ≤ (2 * Cg ^ 2 * Bf) * (r * R) ^ (-(k : ℝ)) := by
  have hCg2 : Cg ≤ Cg ^ 2 := by nlinarith
  have h1f : ‖fderiv ℝ f (g u)‖ ≤ Bf * r⁻¹ := by
    simpa [norm_iteratedFDeriv_one, zpow_neg_one] using hf_bd 1 (by omega)
  have h1g : ‖fderiv ℝ g u‖ ≤ Cg * R⁻¹ := by
    simpa [norm_iteratedFDeriv_one, zpow_neg_one] using hg_bd 1 (by omega)
  intro k hk
  have hk_c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_c with rfl | rfl | rfl
  · simp only [norm_iteratedFDeriv_zero, Function.comp_apply, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    exact (by simpa [norm_iteratedFDeriv_zero] using hf_bd 0 (by omega) : ‖f (g u)‖ ≤ Bf).trans (by nlinarith)
  · rw [norm_iteratedFDeriv_one, Nat.cast_one, Real.rpow_neg_one,
      ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp u
        (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    calc _ ≤ (Bf * r⁻¹) * (Cg * R⁻¹) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1f h1g (norm_nonneg _) (by positivity))
      _ = (Cg * Bf) * (r * R)⁻¹ := by rw [mul_inv]; ring
      _ ≤ (2 * Cg ^ 2 * Bf) * (r * R)⁻¹ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · have hfd_eq : fderiv ℝ (f ∘ g) =ᶠ[𝓝 u] fun z => (fderiv ℝ f (g z)).comp (fderiv ℝ g z) := by
      filter_upwards [hg.continuousAt.preimage_mem_nhds (hf.eventually (by simp)),
        hg.eventually (by simp)] with z hfz hgz
      have hfz' : ContDiffAt ℝ 2 f (g z) := hfz
      exact ((hfz'.differentiableAt (by norm_num)).hasFDerivAt.comp z
        (hgz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hdf_at : DifferentiableAt ℝ (fun z => fderiv ℝ f (g z)) u :=
      ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).comp u (hg.differentiableAt (by norm_num))
    have hdg_at : DifferentiableAt ℝ (fderiv ℝ g) u := (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hfd2 := ((hdf_at.hasFDerivAt.clm_comp hdg_at.hasFDerivAt).congr_of_eventuallyEq hfd_eq).fderiv
    have hchain_f : fderiv ℝ (fun z => fderiv ℝ f (g z)) u =
        (fderiv ℝ (fderiv ℝ f) (g u)).comp (fderiv ℝ g u) :=
      (((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp u
        (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one (𝕜 := ℝ), hfd2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    have h2f : ‖fderiv ℝ (fderiv ℝ f) (g u)‖ ≤ Bf * (r ^ 2)⁻¹ := by
      have h := hf_bd 2 (by omega)
      rwa [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one (𝕜 := ℝ), zpow_neg, zpow_natCast] at h
    have h2g : ‖fderiv ℝ (fderiv ℝ g) u‖ ≤ Cg * (R ^ 2)⁻¹ := by
      have h := hg_bd 2 (by omega)
      rwa [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one (𝕜 := ℝ), zpow_neg, zpow_natCast] at h
    have hpow2 : (r * R) ^ (-(2 : ℝ)) = (r ^ 2)⁻¹ * (R ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, mul_pow, mul_inv]
    have hr_le : r⁻¹ ≤ (r ^ 2)⁻¹ := by rw [inv_le_inv₀ hr (sq_pos_of_pos hr)]; nlinarith
    have ht1 : ‖(fderiv ℝ f (g u)).comp (fderiv ℝ (fderiv ℝ g) u v)‖ ≤
        Cg ^ 2 * Bf * (r * R) ^ (-(2 : ℝ)) * ‖v‖ := by
      rw [hpow2]
      calc _ ≤ ‖fderiv ℝ f (g u)‖ * (‖fderiv ℝ (fderiv ℝ g) u‖ * ‖v‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ g) u).le_opNorm v) (norm_nonneg _))
        _ ≤ (Bf * (r ^ 2)⁻¹) * (Cg * (R ^ 2)⁻¹ * ‖v‖) :=
            mul_le_mul (h1f.trans (mul_le_mul_of_nonneg_left hr_le hBf))
              (mul_le_mul_of_nonneg_right h2g (norm_nonneg _)) (by positivity) (by positivity)
        _ = (Cg * Bf) * ((r ^ 2)⁻¹ * (R ^ 2)⁻¹) * ‖v‖ := by ring
        _ ≤ (Cg ^ 2 * Bf) * ((r ^ 2)⁻¹ * (R ^ 2)⁻¹) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg2 hBf)
              (by positivity)) (norm_nonneg _)
    have ht2 : ‖(fderiv ℝ (fun z => fderiv ℝ f (g z)) u v).comp (fderiv ℝ g u)‖ ≤
        Cg ^ 2 * Bf * (r * R) ^ (-(2 : ℝ)) * ‖v‖ := by
      rw [hchain_f, hpow2]
      calc _ ≤ (‖fderiv ℝ (fderiv ℝ f) (g u)‖ * (‖fderiv ℝ g u‖ * ‖v‖)) * ‖fderiv ℝ g u‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ f) (g u)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((fderiv ℝ g u).le_opNorm v) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ (Bf * (r ^ 2)⁻¹ * (Cg * R⁻¹ * ‖v‖)) * (Cg * R⁻¹) :=
            mul_le_mul (mul_le_mul h2f (mul_le_mul_of_nonneg_right h1g (norm_nonneg _))
              (by positivity) (by positivity)) h1g (norm_nonneg _) (by positivity)
        _ = Cg ^ 2 * Bf * ((r ^ 2)⁻¹ * (R ^ 2)⁻¹) * ‖v‖ := by ring
    simpa [Nat.cast_ofNat] using (norm_add_le _ _).trans (by linarith : _ ≤ 2 * Cg ^ 2 * Bf * (r * R) ^ (-(2 : ℝ)) * ‖v‖)

private lemma eaUnit_scale_deriv_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_ea ≥ 1, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 0 < R →
      ∀ u ∈ closedBall (0 : Ed d) (R / 2), ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k (fun v : Ed d => eaUnit d hd U (R⁻¹ • v)) u‖ ≤
          C_ea * R ^ (-(k : ℤ)) := by
  obtain ⟨C0, _, hC0⟩ := eaUnit_iteratedFDeriv_bound d hd 0
  obtain ⟨C1, _, hC1⟩ := eaUnit_iteratedFDeriv_bound d hd 1
  obtain ⟨C2, _, hC2⟩ := eaUnit_iteratedFDeriv_bound d hd 2
  let C_ea : ℝ := max 1 (max C0 (max C1 C2))
  have hCea_ge1 : 1 ≤ C_ea := le_max_left _ _
  have hC0_le : C0 ≤ C_ea := (le_max_left _ _).trans (le_max_right _ _)
  have hC1_le : C1 ≤ C_ea := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC2_le : C2 ≤ C_ea := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C_ea, hCea_ge1, fun U R hR u hu k hk => ?_⟩
  let L : Ed d →L[ℝ] Ed d := R⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
  have hL : ‖L‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le)
    fun v => by simp [L, norm_smul, abs_of_pos hR]
  have hu' : R⁻¹ • u ∈ closedBall (0 : Ed d) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right] at hu ⊢; exact inv_smul_norm_le_half hR hu
  have hcd2 : ContDiffOn ℝ 2 (eaUnit d hd U) (ball 0 (3 / 4)) :=
    (eaUnit_contDiffOn d hd U).of_le (by simp)
  have hda : ∀ z ∈ ball (0 : Ed d) (3 / 4 * R),
      DifferentiableAt ℝ (eaUnit d hd U) (R⁻¹ • z) := fun z hz => by
    have hz' : R⁻¹ • z ∈ ball (0 : Ed d) (3 / 4) := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      have h1 : R⁻¹ * (3 / 4 * R) = 3 / 4 := by field_simp [hR.ne']
      linarith [mul_lt_mul_of_pos_left hz (inv_pos.mpr hR)]
    exact (hcd2.differentiableOn (by norm_num) _ hz').differentiableAt (isOpen_ball.mem_nhds hz')
  have hfd1_eq : ∀ z ∈ ball (0 : Ed d) (3 / 4 * R),
      fderiv ℝ (fun v : Ed d => eaUnit d hd U (R⁻¹ • v)) z =
        (fderiv ℝ (eaUnit d hd U) (R⁻¹ • z)).comp L := fun z hz =>
    ((hda z hz).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have hu_lt : u ∈ ball (0 : Ed d) (3 / 4 * R) := by
    rw [mem_closedBall, dist_zero_right] at hu
    rw [mem_ball, dist_zero_right]; linarith
  have hk_c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_c with rfl | rfl | rfl
  · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have h0 : ‖eaUnit d hd U (R⁻¹ • u)‖ ≤ C0 := by simpa [norm_iteratedFDeriv_zero] using hC0 U _ hu'
    exact h0.trans hC0_le
  · rw [norm_iteratedFDeriv_one, hfd1_eq u hu_lt, Nat.cast_one, zpow_neg_one]
    have h1 : ‖fderiv ℝ (eaUnit d hd U) (R⁻¹ • u)‖ ≤ C1 := by
      simpa [norm_iteratedFDeriv_one] using hC1 U _ hu'
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (h1.trans hC1_le) hL (norm_nonneg _) (by linarith))
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have hev : fderiv ℝ (fun v : Ed d => eaUnit d hd U (R⁻¹ • v)) =ᶠ[𝓝 u]
        fun z => ((ContinuousLinearMap.compL ℝ (Ed d) (Ed d) (E d)).flip L)
          (fderiv ℝ (eaUnit d hd U) (L z)) := by
      filter_upwards [isOpen_ball.mem_nhds hu_lt] with z hz
      rw [hfd1_eq z hz]; rfl
    have hfd1_cd : ContDiffOn ℝ 1 (fderiv ℝ (eaUnit d hd U)) (ball 0 (3 / 4)) :=
      hcd2.fderiv_of_isOpen isOpen_ball (by norm_num)
    have hu'_b : R⁻¹ • u ∈ ball (0 : Ed d) (3 / 4) := closedBall_subset_ball (by norm_num) hu'
    have hda2 : DifferentiableAt ℝ (fderiv ℝ (eaUnit d hd U)) (L u) :=
      (hfd1_cd.differentiableOn one_ne_zero _ hu'_b).differentiableAt (isOpen_ball.mem_nhds hu'_b)
    let M : (Ed d →L[ℝ] E d) →L[ℝ] (Ed d →L[ℝ] E d) :=
      (ContinuousLinearMap.compL ℝ (Ed d) (Ed d) (E d)).flip L
    have hM_le : ‖M‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun A =>
      (ContinuousLinearMap.opNorm_comp_le A L).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg A))
    have hfd2 : fderiv ℝ (fderiv ℝ (fun v : Ed d => eaUnit d hd U (R⁻¹ • v))) u =
        (M.comp (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (L u))).comp L := by
      rw [hev.fderiv_eq]
      exact (M.hasFDerivAt.comp u (hda2.hasFDerivAt.comp u L.hasFDerivAt)).fderiv
    rw [hfd2]
    have h2 : ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (L u)‖ ≤ C2 := by
      have h := hC2 U _ hu'
      rwa [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one (𝕜 := ℝ)] at h
    calc ‖(M.comp (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (L u))).comp L‖
        ≤ (‖M‖ * ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (L u)‖) * ‖L‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (R⁻¹ * C_ea) * R⁻¹ :=
          mul_le_mul (mul_le_mul hM_le (h2.trans hC2_le)
            (norm_nonneg (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (L u))) (inv_nonneg.mpr hR.le))
            hL (norm_nonneg L) (by positivity)
      _ = C_ea * R ^ (-((2 : ℕ) : ℤ)) := by rw [zpow_neg, zpow_natCast, sq, mul_inv]; ring

private lemma pullback_C2_props {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {C_ea : ℝ} (hCea : 1 ≤ C_ea)
    (hCea_bd : ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 0 < R →
      ∀ u ∈ closedBall (0 : Ed d) (R / 2), ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k (fun v : Ed d => eaUnit d hd U (R⁻¹ • v)) u‖ ≤ C_ea * R ^ (-(k : ℤ)))
    (x : Fin N → Sphere d) (z0 : Sphere d) (U : E d ≃ₗᵢ[ℝ] E d) (hU : U (e0 d).1 = z0.1)
    {r B : ℝ} (hhr : hScale d N ≤ r) (hr16 : r ≤ 1 / 16) (hB : 0 ≤ B)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_supp : ∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → ψ ζ.1 = 0)
    (hψ_bd : ∀ k ≤ 2, ∀ u : E d, ‖iteratedFDeriv ℝ k ψ u‖ ≤ B * r ^ (-(k : ℤ))) :
    let R := R_scale d N
    let t0 := r * R
    let ψ_flat : Ed d → ℝ :=
      (ball (0 : Ed d) (R / 4)).indicator (fun u => ψ (eaUnit d hd U (R⁻¹ • u)))
    ContDiff ℝ 2 ψ_flat ∧
    (∀ u : Ed d, 2 * t0 < ‖u‖ → ψ_flat u = 0) ∧
    (∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k ψ_flat u‖ ≤ (2 * C_ea ^ 2 * B) * t0 ^ (-(k : ℝ))) ∧
    ∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * ψ y.1 ∂(σ d) =
      (ρ_sph d / R) * ∫ u : Ed d, F_flat d hd N x U u * ψ_flat u ∂volume := by
  intro R t0 ψ_flat
  have hR : 0 < R := R_scale_pos (by omega)
  have hr_pos : 0 < r := lt_of_lt_of_le (hScale_pos (by omega)) hhr
  have ht0_ge1 : 1 ≤ t0 := by
    dsimp [t0, R, R_scale]
    have h1 := mul_le_mul_of_nonneg_right hhr (inv_nonneg.mpr (hScale_pos (d := d) (N := N) (by omega)).le)
    rwa [mul_inv_cancel₀ (hScale_pos (d := d) (N := N) (by omega)).ne'] at h1
  have h2t0_lt : 2 * t0 < R / 4 := by dsimp [t0]; nlinarith
  have hsupp_flat : ∀ u : Ed d, 2 * t0 < ‖u‖ → ψ_flat u = 0 := fun u hu => by
    dsimp [ψ_flat]
    by_cases hub : u ∈ ball (0 : Ed d) (R / 4)
    · rw [indicator_of_mem hub]
      have hu_lt : ‖u‖ < R / 4 := by simpa [mem_ball, dist_zero_right] using hub
      have hv_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := inv_smul_norm_le_half hR (by linarith)
      have hbi := (eaUnit_bilipschitz d hd U
        (by simpa [mem_closedBall, dist_zero_right] using hv_le)
        (mem_closedBall_self (by norm_num))).1
      rw [sub_zero, eaUnit_zero, hU, norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hbi
      have h1 : R⁻¹ * (2 * t0) = 2 * r := by dsimp [t0]; field_simp [hR.ne']
      have hr_lt : r < ‖eaUnit d hd U (R⁻¹ • u) - z0.1‖ := by
        linarith [mul_lt_mul_of_pos_left hu (inv_pos.mpr hR)]
      rw [← eaUnitSphere_val_of_le d hd U hv_le] at hr_lt ⊢
      exact hψ_supp (eaUnitSphere d hd U (R⁻¹ • u)) hr_lt
    · exact indicator_of_notMem hub _
  have hmaps : MapsTo (fun v : Ed d => R⁻¹ • v) (ball 0 (R / 2)) (ball 0 (3 / 4)) := fun v hv => by
    rw [mem_ball, dist_zero_right] at hv ⊢
    exact (inv_smul_norm_lt_half hR hv).trans (by norm_num)
  have hcd_ea : ContDiffOn ℝ 2 (fun v : Ed d => eaUnit d hd U (R⁻¹ • v)) (ball 0 (R / 2)) :=
    ((eaUnit_contDiffOn d hd U).of_le (by simp)).comp (contDiffOn_id.const_smul R⁻¹) hmaps
  have hcd_flat : ContDiff ℝ 2 ψ_flat := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u‖ < R / 4
    · have hev : ψ_flat =ᶠ[𝓝 u] fun v => ψ (eaUnit d hd U (R⁻¹ • v)) := by
        filter_upwards [isOpen_ball.mem_nhds
          (show u ∈ ball (0 : Ed d) (R / 4) by simpa [mem_ball, dist_zero_right] using hu)]
          with v hv; exact indicator_of_mem hv _
      exact (hψ.contDiffAt.comp u (hcd_ea.contDiffAt (isOpen_ball.mem_nhds
        (by rw [mem_ball, dist_zero_right]; linarith)))).congr_of_eventuallyEq hev
    · have hev : ψ_flat =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 2 * t0 < ‖u‖ by linarith [le_of_not_gt hu])] with v hv; exact hsupp_flat v hv
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hbd_flat : ∀ k ≤ 2, ∀ u : Ed d,
      ‖iteratedFDeriv ℝ k ψ_flat u‖ ≤ (2 * C_ea ^ 2 * B) * t0 ^ (-(k : ℝ)) := fun k hk u => by
    by_cases hu : ‖u‖ < R / 4
    · have hev : ψ_flat =ᶠ[𝓝 u] fun v => ψ (eaUnit d hd U (R⁻¹ • v)) := by
        filter_upwards [isOpen_ball.mem_nhds
          (show u ∈ ball (0 : Ed d) (R / 4) by simpa [mem_ball, dist_zero_right] using hu)]
          with v hv; exact indicator_of_mem hv _
      rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      exact norm_iteratedFDeriv_comp_scale_le2 hψ.contDiffAt
        (hcd_ea.contDiffAt (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; linarith)))
        hB hCea hr_pos (by linarith) hR (fun j hj => hψ_bd j hj _)
        (fun j hj => hCea_bd U hR u (by rw [mem_closedBall, dist_zero_right]; linarith) j hj) k hk
    · have hev : ψ_flat =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 2 * t0 < ‖u‖ by linarith [le_of_not_gt hu])] with v hv; exact hsupp_flat v hv
      rw [iteratedFDeriv_eq_zero_of_ev hev k, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  refine ⟨hcd_flat, hsupp_flat, hbd_flat, ?_⟩
  let S : Set (Ed d) := ball 0 (R / 4)
  have hS_m : MeasurableSet S := isOpen_ball.measurableSet
  have hψ_out : ∀ y : Sphere d,
      y ∉ (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S)) →
      ψ y.1 = 0 := fun y hy => by
    apply hψ_supp y; by_contra hle; push Not at hle; apply hy
    have hnorm_e0 : ‖U.symm y.1 - (e0 d).1‖ = ‖y.1 - z0.1‖ := by
      rw [← U.norm_map, map_sub, U.apply_symm_apply, hU]
    exact mem_eaUnit_ball_of_close d hd U hR (by linarith)
  have hpb := F_flat_sphere_pullback hd (by omega) x U hS_m (ball_subset_ball (by linarith))
    hψ.continuous hψ_out
  have hint_eq : ∫ u in S, F_flat d hd N x U u * ψ (eaUnit d hd U (R⁻¹ • u)) ∂volume =
      ∫ u : Ed d, F_flat d hd N x U u * ψ_flat u ∂volume := by
    rw [← integral_indicator hS_m]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [ψ_flat]
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]; dsimp only [S] at hu; rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]; dsimp only [S] at hu; rw [indicator_of_notMem hu, mul_zero]
  rw [hint_eq] at hpb
  rw [div_mul_eq_mul_div, hpb, mul_div_cancel_left₀ _ hR.ne']

private lemma fderiv_conv_norm_le {d : ℕ} (P : BumpData d) {δ M : ℝ} (hδ : 0 < δ) (_hM : 0 ≤ M)
    {g : Ed d → ℝ} (hg : ContDiff ℝ 1 g) (hcs_g : HasCompactSupport g)
    (hg1 : ∀ y : Ed d, ‖fderiv ℝ g y‖ ≤ M) (u : Ed d) :
    ‖fderiv ℝ (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] bumpScale d P δ) u‖ ≤ M := by
  let φ : Ed d → ℝ := bumpScale d P δ
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := bumpScale_contDiff P δ
  have hint_φ : Integrable φ volume :=
    hφ_cd.continuous.integrable_of_hasCompactSupport (bumpScale_hasCompactSupport P hδ)
  have hφ_shift : ∫ y : Ed d, φ (u - y) ∂volume = 1 := by
    rw [integral_sub_left_eq_self φ volume u, bumpScale_integral P hδ]
  let L1 := (ContinuousLinearMap.mul ℝ ℝ).precompL (Ed d)
  have hfd1 := (hcs_g.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    hg (hφ_cd.continuous.locallyIntegrable (μ := volume)) u).fderiv
  rw [hfd1]; simp only [convolution_def]
  have hL1 : ∀ (A : Ed d →L[ℝ] ℝ) (c : ℝ), ‖L1 A c‖ ≤ ‖A‖ * |c| := fun A c =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      change ‖A v * c‖ ≤ ‖A‖ * |c| * ‖v‖; rw [norm_eq_abs, abs_mul]
      have h1 : |A v| ≤ ‖A‖ * ‖v‖ := by simpa [norm_eq_abs] using A.le_opNorm v
      calc |A v| * |c| ≤ (‖A‖ * ‖v‖) * |c| := mul_le_mul_of_nonneg_right h1 (abs_nonneg c)
        _ = ‖A‖ * |c| * ‖v‖ := by ring
  have hint1 : Integrable (fun y : Ed d => L1 (fderiv ℝ g y) (φ (u - y))) volume :=
    ((L1.continuous.comp (hg.continuous_fderiv one_ne_zero)).clm_apply
      (hφ_cd.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcs_g.fderiv ℝ).isCompact fun y hy => by
        by_contra hnot; apply hy; dsimp only [Function.comp_apply]
        rw [image_eq_zero_of_notMem_tsupport hnot, map_zero, zero_apply])
  calc ‖∫ y : Ed d, L1 (fderiv ℝ g y) (φ (u - y)) ∂volume‖
      ≤ ∫ y : Ed d, ‖L1 (fderiv ℝ g y) (φ (u - y))‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Ed d, M * φ (u - y) ∂volume :=
        integral_mono hint1.norm ((hint_φ.comp_sub_left u).const_mul M) fun y =>
          (hL1 _ _).trans (by
            rw [abs_of_nonneg (bumpScale_nonneg P hδ _)]
            exact mul_le_mul_of_nonneg_right (hg1 y) (bumpScale_nonneg P hδ _))
    _ = M := by rw [integral_const_mul, hφ_shift, mul_one]

private lemma mollify_C2 {d : ℕ} (P : BumpData d) {t0 B1 : ℝ} (ht0 : 1 ≤ t0) (hB1 : 0 ≤ B1)
    {f : Ed d → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_supp : ∀ u : Ed d, 2 * t0 < ‖u‖ → f u = 0)
    (hf_bd : ∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k f u‖ ≤ B1 * t0 ^ (-(k : ℝ))) :
    let δ : ℝ := t0 * t0 ^ (-(1 : ℝ) / 80)
    let f_sm : Ed d → ℝ := f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] bumpScale d P δ
    ContDiff ℝ (⊤ : ℕ∞) f_sm ∧
    (∀ u : Ed d, 3 * t0 ≤ ‖u‖ → f_sm u = 0) ∧
    (∀ u : Ed d, |f u - f_sm u| ≤ B1 * t0 ^ (-(1 : ℝ) / 80)) ∧
    (∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k f_sm u‖ ≤ B1 * t0 ^ (-(k : ℝ))) := by
  intro δ f_sm
  have ht0_pos : 0 < t0 := by linarith
  have hδ_pos : 0 < δ := mul_pos ht0_pos (Real.rpow_pos_of_pos ht0_pos _)
  have hδ_le : δ ≤ t0 := by
    have h1 : t0 ^ (-(1 : ℝ) / 80) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht0 (by norm_num)
    dsimp [δ]; nlinarith
  let φ : Ed d → ℝ := bumpScale d P δ
  have hcs_f : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed d) (2 * t0))
      fun u hu => by rw [mem_closedBall, dist_zero_right]; by_contra hgt; exact hu (hf_supp u (lt_of_not_ge hgt))
  have hcs_φ : HasCompactSupport φ := bumpScale_hasCompactSupport P hδ_pos
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := bumpScale_contDiff P δ
  have hint_φ : Integrable φ volume := hφ_cd.continuous.integrable_of_hasCompactSupport hcs_φ
  have hsm_cd : ContDiff ℝ (⊤ : ℕ∞) f_sm :=
    hcs_φ.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf.continuous.locallyIntegrable hφ_cd
  have hsm_flip : ∀ u : Ed d, f_sm u = ∫ z : Ed d, f (u - z) * φ z ∂volume := fun u => by
    have h1 := congrFun (convolution_flip (L := ContinuousLinearMap.mul ℝ ℝ)
      (μ := (volume : Measure (Ed d))) (f := f) (g := φ)).symm u
    rw [show f_sm u = (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) u from rfl, h1]
    simp only [convolution_def, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', mul_comm]
  have hsm_supp : ∀ u : Ed d, 3 * t0 ≤ ‖u‖ → f_sm u = 0 := fun u hu => by
    rw [hsm_flip u]; refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hz : ‖z‖ < δ / 2
    · have htri : ‖u‖ ≤ ‖u - z‖ + ‖z‖ := by simpa using norm_add_le (u - z) z
      rw [hf_supp (u - z) (by linarith), zero_mul]
    · dsimp only [φ]; rw [bumpScale_supp P hδ_pos (le_of_not_gt hz), mul_zero]
  have hsm_approx : ∀ u : Ed d, |f u - f_sm u| ≤ B1 * t0 ^ (-(1 : ℝ) / 80) := fun u => by
    have hlip : ∀ z : Ed d, |f u - f (u - z)| ≤ B1 * t0⁻¹ * ‖z‖ := fun z => by
      have hf1 : ∀ w : Ed d, ‖fderiv ℝ f w‖ ≤ B1 * t0⁻¹ := fun w => by
        simpa [norm_iteratedFDeriv_one, Real.rpow_neg_one] using hf_bd 1 (by omega) w
      simpa [norm_eq_abs, sub_sub_cancel] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hf.differentiable (by norm_num) w) (fun w _ => hf1 w)
        convex_univ (mem_univ (u - z)) (mem_univ u)
    have hint_prod : Integrable (fun z : Ed d => f (u - z) * φ z) volume :=
      ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hφ_cd.continuous).integrable_of_hasCompactSupport
        hcs_φ.mul_left
    have hdiff_eq : f u - f_sm u = ∫ z : Ed d, (f u - f (u - z)) * φ z ∂volume := by
      rw [hsm_flip u]
      nth_rw 1 [show f u = ∫ z : Ed d, f u * φ z ∂volume by
        rw [integral_const_mul, bumpScale_integral P hδ_pos, mul_one]]
      rw [← integral_sub (hint_φ.const_mul (f u)) hint_prod]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    have hint_d : Integrable (fun z : Ed d => (f u - f (u - z)) * φ z) volume :=
      ((hint_φ.const_mul (f u)).sub hint_prod).congr (Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)
    rw [hdiff_eq, ← norm_eq_abs]
    calc ‖∫ z : Ed d, (f u - f (u - z)) * φ z ∂volume‖
        ≤ ∫ z : Ed d, ‖(f u - f (u - z)) * φ z‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ z : Ed d, (B1 * t0 ^ (-(1 : ℝ) / 80)) * φ z ∂volume :=
          integral_mono hint_d.norm (hint_φ.const_mul (B1 * t0 ^ (-(1 : ℝ) / 80))) fun z => by
            rw [norm_eq_abs, abs_mul, abs_of_nonneg (bumpScale_nonneg P hδ_pos z)]
            by_cases hz : ‖z‖ < δ / 2
            · refine mul_le_mul_of_nonneg_right ?_ (bumpScale_nonneg P hδ_pos z)
              calc |f u - f (u - z)| ≤ B1 * t0⁻¹ * ‖z‖ := hlip z
                _ ≤ B1 * t0⁻¹ * δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = B1 * t0 ^ (-(1 : ℝ) / 80) := by dsimp [δ]; field_simp [ht0_pos.ne']
            · dsimp only [φ]; rw [bumpScale_supp P hδ_pos (le_of_not_gt hz), mul_zero, mul_zero]
      _ = B1 * t0 ^ (-(1 : ℝ) / 80) := by rw [integral_const_mul, bumpScale_integral P hδ_pos, mul_one]
  have hsm_bd : ∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k f_sm u‖ ≤ B1 * t0 ^ (-(k : ℝ)) := fun k hk u => by
    have hk_c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_c with rfl | rfl | rfl
    · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      rw [hsm_flip u]
      have h0 : ∀ z : Ed d, |f z| ≤ B1 := fun z => by
        simpa [norm_iteratedFDeriv_zero, norm_eq_abs] using hf_bd 0 (by omega) z
      have hint_prod : Integrable (fun z : Ed d => f (u - z) * φ z) volume :=
        ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hφ_cd.continuous).integrable_of_hasCompactSupport
          hcs_φ.mul_left
      calc _ ≤ ∫ z : Ed d, ‖f (u - z) * φ z‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ z : Ed d, B1 * φ z ∂volume := integral_mono hint_prod.norm (hint_φ.const_mul B1) fun z => by
            rw [norm_eq_abs, abs_mul, abs_of_nonneg (bumpScale_nonneg P hδ_pos z)]
            exact mul_le_mul_of_nonneg_right (h0 _) (bumpScale_nonneg P hδ_pos z)
        _ = B1 := by rw [integral_const_mul, bumpScale_integral P hδ_pos, mul_one]
    · rw [norm_iteratedFDeriv_one, Nat.cast_one, Real.rpow_neg_one]
      exact fderiv_conv_norm_le P hδ_pos (by positivity) (hf.of_le (by simp)) hcs_f
        (fun y => by simpa [norm_iteratedFDeriv_one, Real.rpow_neg_one] using hf_bd 1 (by omega) y) u
    · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one (𝕜 := ℝ)]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      let ev : (Ed d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hev_le : ‖ev‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun A => by
        rw [mul_comm]; exact A.le_opNorm v
      let gv : Ed d → ℝ := fun z => fderiv ℝ f z v
      have hgv_cd : ContDiff ℝ 1 gv := (ev.contDiff (n := 1)).comp (hf.fderiv_right (by norm_num))
      have hgv_cs : HasCompactSupport gv := (hcs_f.fderiv ℝ).comp_left (g := ev) (map_zero _)
      have hgv_fd : ∀ y : Ed d, ‖fderiv ℝ gv y‖ ≤ (B1 * t0 ^ (-(2 : ℝ))) * ‖v‖ := fun y => by
        have hfd : fderiv ℝ gv y = ev.comp (fderiv ℝ (fderiv ℝ f) y) :=
          (ev.hasFDerivAt.comp y ((hf.fderiv_right (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv
        rw [hfd]
        have h2y : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B1 * t0 ^ (-(2 : ℝ)) := by
          have h := hf_bd 2 (by omega) y
          rwa [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one (𝕜 := ℝ), Nat.cast_ofNat] at h
        calc ‖ev.comp (fderiv ℝ (fderiv ℝ f) y)‖ ≤ ‖ev‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖v‖ * (B1 * t0 ^ (-(2 : ℝ))) :=
              mul_le_mul hev_le h2y (norm_nonneg (fderiv ℝ (fderiv ℝ f) y)) (norm_nonneg v)
          _ = (B1 * t0 ^ (-(2 : ℝ))) * ‖v‖ := mul_comm _ _
      have heq_fun : (fun z : Ed d => fderiv ℝ f_sm z v) =
          gv ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] bumpScale d P δ := by
        funext z
        let L1 := (ContinuousLinearMap.mul ℝ ℝ).precompL (Ed d)
        have hfd1 := (hcs_f.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
          (hf.of_le (by simp)) (hφ_cd.continuous.locallyIntegrable (μ := volume)) z).fderiv
        have hint1 : Integrable (fun y : Ed d => L1 (fderiv ℝ f y) (φ (z - y))) volume :=
          ((L1.continuous.comp (hf.continuous_fderiv (by norm_num))).clm_apply
            (hφ_cd.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hcs_f.fderiv ℝ).isCompact fun y hy => by
              by_contra hnot; apply hy; dsimp only [Function.comp_apply]
              rw [image_eq_zero_of_notMem_tsupport hnot, map_zero, zero_apply])
        rw [show f_sm = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ from rfl, hfd1]
        simp only [convolution_def, ContinuousLinearMap.mul_apply']
        exact ContinuousLinearMap.integral_apply hint1 v
      have hfd_lhs : fderiv ℝ (fun z : Ed d => fderiv ℝ f_sm z v) u =
          ev.comp (fderiv ℝ (fderiv ℝ f_sm) u) :=
        (ev.hasFDerivAt.comp u (((hsm_cd.of_le (by simp) : ContDiff ℝ 2 f_sm).fderiv_right
          (by norm_num)).differentiable one_ne_zero u).hasFDerivAt).fderiv
      have hbd_ev : ‖ev.comp (fderiv ℝ (fderiv ℝ f_sm) u)‖ ≤ (B1 * t0 ^ (-(2 : ℝ))) * ‖v‖ := by
        rw [← hfd_lhs, heq_fun]
        exact fderiv_conv_norm_le P hδ_pos (by positivity) hgv_cd hgv_cs hgv_fd u
      have hw_le : ‖(fderiv ℝ (fderiv ℝ f_sm) u w) v‖ ≤ ‖ev.comp (fderiv ℝ (fderiv ℝ f_sm) u)‖ * ‖w‖ :=
        (ev.comp (fderiv ℝ (fderiv ℝ f_sm) u)).le_opNorm w
      calc ‖(fderiv ℝ (fderiv ℝ f_sm) u w) v‖
          ≤ ((B1 * t0 ^ (-(2 : ℝ))) * ‖v‖) * ‖w‖ := hw_le.trans (mul_le_mul_of_nonneg_right hbd_ev (norm_nonneg w))
        _ = B1 * t0 ^ (-((2 : ℕ) : ℝ)) * ‖w‖ * ‖v‖ := by rw [Nat.cast_ofNat]; ring
  exact ⟨hsm_cd, hsm_supp, hsm_approx, hsm_bd⟩

private lemma F_flat_L1_ball_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_L1f > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {t : ℝ}, 1 ≤ t → t ≤ R_scale d N / 4 →
        ∫ u in closedBall (0 : Ed d) t, |F_flat d hd N x U u| ∂volume ≤ C_L1f * t ^ d := by
  obtain ⟨C_L1, hCL1_pos, hL1⟩ := local_L1_F_bound hd
  refine ⟨(ρ_sph d)⁻¹ * C_L1 * ((2 : ℝ) ^ d + 2), by have := ρ_sph_pos d; positivity,
    fun {N} hN {x} hx U {t} ht1 htR => ?_⟩
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos (by omega)
  let S : Set (Ed d) := closedBall 0 t
  have hS_m : MeasurableSet S := isClosed_closedBall.measurableSet
  have hS_sub : S ⊆ ball 0 (R / 2) := closedBall_subset_ball (by linarith)
  let A : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹'
    (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))
  let z0 : Sphere d := restrictSphere U (e0 d)
  let Cap : Set (Sphere d) := {y : Sphere d | ‖y.1 - z0.1‖ ≤ 2 * t / R}
  have hA_sub_Cap : A ⊆ Cap := by
    rintro y ⟨_, ⟨u, huS, rfl⟩, hy⟩
    have hu_le : ‖u‖ ≤ t := by simpa [S, mem_closedBall, dist_zero_right] using huS
    have hv_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := inv_smul_norm_le_half hR (by linarith)
    have hbi := (eaUnit_bilipschitz d hd U
      (by simpa [mem_closedBall, dist_zero_right] using hv_le)
      (mem_closedBall_self (by norm_num))).2
    rw [sub_zero, eaUnit_zero, hy, norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hbi
    change ‖y.1 - z0.1‖ ≤ 2 * t / R
    calc ‖y.1 - z0.1‖ ≤ 2 * (R⁻¹ * ‖u‖) := hbi
      _ ≤ 2 * (R⁻¹ * t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hR.le)) (by norm_num)
      _ = 2 * t / R := by ring
  let fabs : E d → ℝ := fun z => |U_full d N x z - (N : ℝ)|
  have hrew : ∫ u in S, |F_flat d hd N x U u| ∂volume =
      R ^ (-((d : ℝ) - 1)) * ∫ u in S, fabs (eaUnit d hd U (R⁻¹ • u)) ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hS_m fun u hu => ?_
    have hu_le : ‖u‖ ≤ t := by simpa [S, mem_closedBall, dist_zero_right] using hu
    dsimp only [F_flat, fabs, R]
    rw [eaUnitSphere_val_of_le d hd U (inv_smul_norm_le_half hR (by linarith)),
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _)]
  have hmeas : AEStronglyMeasurable (fun y : Sphere d => fabs y.1) ((σ d).restrict A) :=
    (by dsimp [fabs, U_full]; fun_prop : Measurable (fun y : Sphere d => fabs y.1)).aestronglyMeasurable
  have heq_σ := integral_eaMicro_eq_sigma d N hd (by omega) U hS_m hS_sub (f := fabs) hmeas
  have hmono : ∫ y in A, fabs y.1 ∂(σ d) ≤ ∫ y in Cap, fabs y.1 ∂(σ d) :=
    setIntegral_mono_set (integrable_U_full_sub hd x).abs.integrableOn
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hA_sub_Cap)
  have halg : R * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 * t / R) ^ d + 2 * t / R) ≤
      ((2 : ℝ) ^ d + 2) * t ^ d := by
    rw [← R_scale_pow_sub_one hd (by omega), div_pow, mul_pow, mul_add]
    have h1 : R * (R ^ (d - 1) * ((2 : ℝ) ^ d * t ^ d / R ^ d)) = (2 : ℝ) ^ d * t ^ d := by
      have hp : R * R ^ (d - 1) = R ^ d := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc _ = (R * R ^ (d - 1)) * ((2 : ℝ) ^ d * t ^ d) / R ^ d := by ring
        _ = R ^ d * ((2 : ℝ) ^ d * t ^ d) / R ^ d := by rw [hp]
        _ = (2 : ℝ) ^ d * t ^ d := mul_div_cancel_left₀ _ (pow_pos hR d).ne'
    have h2 : R * (2 * t / R) = 2 * t := by field_simp [hR.ne']
    have ht_le_td : t ≤ t ^ d := (pow_one t).symm.trans_le (pow_le_pow_right₀ ht1 (by omega))
    rw [h1, h2]; nlinarith
  have hρ_pos : 0 < ρ_sph d := ρ_sph_pos d
  calc ∫ u in S, |F_flat d hd N x U u| ∂volume
      = (ρ_sph d)⁻¹ * (R ^ (-((d : ℝ) - 1)) * (ρ_sph d * ∫ u in S, fabs (eaUnit d hd U (R⁻¹ • u)) ∂volume)) := by
        rw [hrew]; field_simp [hρ_pos.ne']
    _ = (ρ_sph d)⁻¹ * (R * ∫ y in A, fabs y.1 ∂(σ d)) := by
        rw [heq_σ, ← mul_assoc (R ^ _), mul_comm (R ^ _), N_mul_R_rpow_neg_s hd (by omega)]
    _ ≤ (ρ_sph d)⁻¹ * (R * (C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 * t / R) ^ d + 2 * t / R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hmono.trans (hL1 hN hx z0 (by positivity))) hR.le) (inv_nonneg.mpr hρ_pos.le)
    _ = (ρ_sph d)⁻¹ * C_L1 * (R * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 * t / R) ^ d + 2 * t / R)) := by ring
    _ ≤ ((ρ_sph d)⁻¹ * C_L1 * ((2 : ℝ) ^ d + 2)) * t ^ d := by
        rw [mul_assoc ((ρ_sph d)⁻¹ * C_L1)]; exact mul_le_mul_of_nonneg_left halg (by positivity)

/-! ### Section 3: Top Macro Scale Average via Radial Kernel and Finite Geodesic Hop Chain -/

private def radBump (ρ0 t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - (ρ0 / 2) ^ 2) / (ρ0 ^ 2 - (ρ0 / 2) ^ 2))

private lemma radBump_props {ρ0 : ℝ} (hρ0 : 0 < ρ0) :
    ContDiff ℝ (⊤ : ℕ∞) (radBump ρ0) ∧
    (∀ t, 0 ≤ radBump ρ0 t ∧ radBump ρ0 t ≤ 1) ∧
    (∀ t, t ≤ (ρ0 / 2) ^ 2 → radBump ρ0 t = 1) ∧
    (∀ t, ρ0 ^ 2 ≤ t → radBump ρ0 t = 0) := by
  have hD : 0 < ρ0 ^ 2 - (ρ0 / 2) ^ 2 := by nlinarith
  refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)), fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · unfold radBump
    exact ⟨by linarith [Real.smoothTransition.le_one ((t - (ρ0 / 2) ^ 2) / (ρ0 ^ 2 - (ρ0 / 2) ^ 2))],
           by linarith [Real.smoothTransition.nonneg ((t - (ρ0 / 2) ^ 2) / (ρ0 ^ 2 - (ρ0 / 2) ^ 2))]⟩
  · unfold radBump
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le), sub_zero]
  · unfold radBump
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hD).mpr (by linarith)), sub_self]

private def topNorm (d : ℕ) (ρ0 : ℝ) : ℝ :=
  ∫ y : Sphere d, radBump ρ0 (‖y.1 - (e0 d).1‖ ^ 2) ∂(σ d)

private lemma topNorm_pos {d : ℕ} (hd : 2 ≤ d) {ρ0 : ℝ} (hρ0 : 0 < ρ0) : 0 < topNorm d ρ0 := by
  have hbp := radBump_props hρ0
  let s : Set (Sphere d) := {y : Sphere d | ‖y.1 - (e0 d).1‖ < ρ0 / 2}
  have hs_m : MeasurableSet s :=
    (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  have hint : Integrable (fun y : Sphere d => radBump ρ0 (‖y.1 - (e0 d).1‖ ^ 2)) (σ d) :=
    (hbp.1.continuous.comp ((continuous_subtype_val.sub continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle1 : ∫ y in s, (1 : ℝ) ∂(σ d) ≤ ∫ y in s, radBump ρ0 (‖y.1 - (e0 d).1‖ ^ 2) ∂(σ d) :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hs_m fun y hy => by
      rw [hbp.2.2.1 _ (pow_le_pow_left₀ (norm_nonneg _) (show ‖y.1 - (e0 d).1‖ < ρ0 / 2 from hy).le 2)]
  have hle2 : ∫ y in s, radBump ρ0 (‖y.1 - (e0 d).1‖ ^ 2) ∂(σ d) ≤ topNorm d ρ0 :=
    setIntegral_le_integral hint (Eventually.of_forall fun y => (hbp.2.1 _).1)
  rw [setIntegral_const, smul_eq_mul, mul_one] at hle1
  have hs_pos : 0 < (σ d).real s :=
    ENNReal.toReal_pos (sigma_openCap_pos hd (e0 d) (half_pos hρ0)).ne' (measure_ne_top _ _)
  linarith

private def topKernel (d : ℕ) (ρ0 : ℝ) (z y : Sphere d) : ℝ :=
  (topNorm d ρ0)⁻¹ * radBump ρ0 (‖y.1 - z.1‖ ^ 2)

private lemma topKernel_symm (d : ℕ) (ρ0 : ℝ) (z y : Sphere d) :
    topKernel d ρ0 z y = topKernel d ρ0 y z := by simp only [topKernel, norm_sub_rev]

private lemma topKernel_integral_eq_one {d : ℕ} (hd : 2 ≤ d) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (z : Sphere d) : ∫ y : Sphere d, topKernel d ρ0 z y ∂(σ d) = 1 := by
  obtain ⟨Q, hQ⟩ := exists_isometry_map (e0 d) z
  unfold topKernel
  rw [integral_const_mul, ← (measurePreserving_restrictSphere Q).integral_comp
    (restrictSphere Q).measurableEmbedding (fun y : Sphere d => radBump ρ0 (‖y.1 - z.1‖ ^ 2))]
  have heq : ∫ y : Sphere d, radBump ρ0 (‖(restrictSphere Q y).1 - z.1‖ ^ 2) ∂(σ d) = topNorm d ρ0 :=
    integral_congr_ae (Eventually.of_forall fun y => by
      change radBump ρ0 (‖Q y.1 - z.1‖ ^ 2) = radBump ρ0 (‖y.1 - (e0 d).1‖ ^ 2)
      rw [← hQ, ← map_sub, Q.norm_map])
  rw [heq, inv_mul_cancel₀ (topNorm_pos hd hρ0).ne']

private def kappaFlat (d : ℕ) (hd : 2 ≤ d) (ρ0 : ℝ) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ)
    (z : Sphere d) (u : Ed d) : ℝ :=
  ρ_sph d * R ^ (-(d : ℝ)) *
    (ball (0 : Ed d) (R / 4)).indicator
      (fun v => (topNorm d ρ0)⁻¹ * radBump ρ0 (‖eaUnit d hd U (R⁻¹ • v) - z.1‖ ^ 2)) u

private def KappaProp (d : ℕ) (hd : 2 ≤ d) (r_top C_κ : ℝ) : Prop :=
  ∀ {N : ℕ}, 2 ≤ N → ∀ (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d)
    (z : Sphere d), ‖z.1 - U (e0 d).1‖ ≤ r_top →
    let R := R_scale d N
    let S3 := 3 * (r_top * R)
    ContDiff ℝ (⊤ : ℕ∞) (kappaFlat d hd (r_top / 8) U R z) ∧
    (∀ u : Ed d, S3 ≤ ‖u‖ → kappaFlat d hd (r_top / 8) U R z u = 0) ∧
    ∫ u : Ed d, kappaFlat d hd (r_top / 8) U R z u ∂volume = 1 ∧
    (∀ k ≤ 2, ∀ u : Ed d,
      ‖iteratedFDeriv ℝ k (kappaFlat d hd (r_top / 8) U R z) u‖ ≤ C_κ * S3 ^ (-(d : ℝ) - (k : ℝ))) ∧
    ∫ u : Ed d, F_flat d hd N x U u * kappaFlat d hd (r_top / 8) U R z u ∂volume =
      R ^ (-((d : ℝ) - 1)) * ∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * topKernel d (r_top / 8) z y ∂(σ d)

private def AvgTopProp (d : ℕ) (_hd : 2 ≤ d) (r_top C_top : ℝ) (N0 : ℕ) : Prop :=
  ∀ {N : ℕ}, max N0 2 ≤ N → 1 ≤ 3 * (r_top * R_scale d N) →
    ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x → ∀ z0 : Sphere d,
      |R_scale d N ^ (-((d : ℝ) - 1)) *
        ∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * topKernel d (r_top / 8) z0 y ∂(σ d)| ≤
        C_top * R_scale d N ^ (-(1 : ℝ) / 80)

private lemma kappaFlat_props {d : ℕ} (hd : 2 ≤ d) {r_top : ℝ} (hr_pos : 0 < r_top)
    (hr_le : r_top ≤ 1 / 64) : ∃ C_κ > 0, KappaProp d hd r_top C_κ := by
  let ρ0 : ℝ := r_top / 8
  have hρ0 : 0 < ρ0 := by dsimp [ρ0]; positivity
  have hbp := radBump_props hρ0
  have htn_pos : 0 < topNorm d ρ0 := topNorm_pos hd hρ0
  obtain ⟨C_ea, hCea, hCea_bd⟩ := eaUnit_scale_deriv_bounds d hd
  let G0 : E d → ℝ := fun p => (topNorm d ρ0)⁻¹ * radBump ρ0 (inner ℝ p p)
  have hG0_s : ContDiff ℝ (⊤ : ℕ∞) G0 := contDiff_const.mul (hbp.1.comp (contDiff_id.inner ℝ contDiff_id))
  have hG0_zero : ∀ p : E d, ρ0 ≤ ‖p‖ → G0 p = 0 := fun p hp => by
    dsimp [G0]; rw [real_inner_self_eq_norm_sq, hbp.2.2.2 _ (pow_le_pow_left₀ hρ0.le hp 2), mul_zero]
  have hexMG : ∀ k : ℕ, ∃ Mk ≥ 0, ∀ p : E d, ‖iteratedFDeriv ℝ k G0 p‖ ≤ Mk := fun k => by
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : E d) (ρ0 + 1)).exists_bound_of_continuousOn
      (hG0_s.continuous_iteratedFDeriv (by simp)).continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun p => ?_⟩
    by_cases hp : p ∈ closedBall (0 : E d) (ρ0 + 1)
    · exact (hM0 p hp).trans (le_max_left _ _)
    · rw [mem_closedBall, dist_zero_right, not_le] at hp
      have hev : G0 =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show ρ0 < ‖p‖ by linarith)]
          with q hq; exact hG0_zero q hq.le
      rw [iteratedFDeriv_eq_zero_of_ev hev k, norm_zero]; exact le_max_right _ _
  choose MG _ hMG using hexMG
  let M_G : ℝ := max 1 (max (MG 0) (max (MG 1) (MG 2)))
  let C_κ : ℝ := ρ_sph d * (2 * C_ea ^ 2 * M_G)
  have hCκ_pos : 0 < C_κ := by have := ρ_sph_pos d; positivity
  refine ⟨C_κ, hCκ_pos, fun {N} hN x U z hz => ?_⟩
  intro R S3
  have hR : 0 < R := R_scale_pos (by omega)
  have hS3_pos : 0 < S3 := by dsimp [S3]; positivity
  have hS3_lt : S3 < R / 4 := by dsimp [S3]; nlinarith
  have hsupp : ∀ u : Ed d, S3 ≤ ‖u‖ → kappaFlat d hd ρ0 U R z u = 0 := fun u hu => by
    unfold kappaFlat
    by_cases hub : u ∈ ball (0 : Ed d) (R / 4)
    · rw [indicator_of_mem hub]
      have hu_lt : ‖u‖ < R / 4 := by simpa [mem_ball, dist_zero_right] using hub
      have hv_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := inv_smul_norm_le_half hR (by linarith)
      have hbi := (eaUnit_bilipschitz d hd U
        (by simpa [mem_closedBall, dist_zero_right] using hv_le)
        (mem_closedBall_self (by norm_num))).1
      rw [sub_zero, eaUnit_zero] at hbi
      have hge3 : 3 * r_top ≤ ‖R⁻¹ • u‖ := by
        rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        have h1 : R⁻¹ * S3 = 3 * r_top := by dsimp [S3]; field_simp [hR.ne']
        linarith [mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hR.le)]
      have htri : ‖eaUnit d hd U (R⁻¹ • u) - U (e0 d).1‖ ≤
          ‖eaUnit d hd U (R⁻¹ • u) - z.1‖ + ‖z.1 - U (e0 d).1‖ := by
        have := norm_add_le (eaUnit d hd U (R⁻¹ • u) - z.1) (z.1 - U (e0 d).1); rwa [sub_add_sub_cancel] at this
      rw [hbp.2.2.2 _ (pow_le_pow_left₀ hρ0.le (by dsimp [ρ0]; linarith : ρ0 ≤ _) 2), mul_zero, mul_zero]
    · rw [indicator_of_notMem hub, mul_zero]
  have hmaps : MapsTo (fun v : Ed d => R⁻¹ • v) (ball 0 (R / 2)) (ball 0 (3 / 4)) := fun v hv => by
    rw [mem_ball, dist_zero_right] at hv ⊢
    exact (inv_smul_norm_lt_half hR hv).trans (by norm_num)
  have hcd_ea : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : Ed d => eaUnit d hd U (R⁻¹ • v)) (ball 0 (R / 2)) :=
    (eaUnit_contDiffOn d hd U).comp (contDiffOn_id.const_smul R⁻¹) hmaps
  let Gz : E d → ℝ := fun y => G0 (y - z.1)
  have hGz_s : ContDiff ℝ (⊤ : ℕ∞) Gz := hG0_s.comp (contDiff_id.sub contDiff_const)
  have hGz_eq : ∀ y : E d, Gz y = (topNorm d ρ0)⁻¹ * radBump ρ0 (‖y - z.1‖ ^ 2) := fun y => by simp [Gz, G0]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (kappaFlat d hd ρ0 U R z) := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u‖ < R / 4
    · have hev : kappaFlat d hd ρ0 U R z =ᶠ[𝓝 u] fun v =>
          (ρ_sph d * R ^ (-(d : ℝ))) * Gz (eaUnit d hd U (R⁻¹ • v)) := by
        filter_upwards [isOpen_ball.mem_nhds
          (show u ∈ ball (0 : Ed d) (R / 4) by simpa [mem_ball, dist_zero_right] using hu)]
          with v hv; simp only [kappaFlat, indicator_of_mem hv, hGz_eq]
      exact (contDiffAt_const.mul (hGz_s.contDiffAt.comp u (hcd_ea.contDiffAt
        (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; linarith))))).congr_of_eventuallyEq hev
    · have hev : kappaFlat d hd ρ0 U R z =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show S3 < ‖u‖ by linarith [le_of_not_gt hu])] with v hv; exact hsupp v hv.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hbd : ∀ k ≤ 2, ∀ u : Ed d,
      ‖iteratedFDeriv ℝ k (kappaFlat d hd ρ0 U R z) u‖ ≤ C_κ * S3 ^ (-(d : ℝ) - (k : ℝ)) := fun k hk u => by
    by_cases hu : ‖u‖ < R / 4
    · have hev : kappaFlat d hd ρ0 U R z =ᶠ[𝓝 u] fun v =>
          (ρ_sph d * R ^ (-(d : ℝ))) • (Gz ∘ fun w => eaUnit d hd U (R⁻¹ • w)) v := by
        filter_upwards [isOpen_ball.mem_nhds
          (show u ∈ ball (0 : Ed d) (R / 4) by simpa [mem_ball, dist_zero_right] using hu)]
          with v hv; simp only [kappaFlat, indicator_of_mem hv, hGz_eq, Function.comp_apply, smul_eq_mul]
      rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      have hea_at : ContDiffAt ℝ 2 (fun v : Ed d => eaUnit d hd U (R⁻¹ • v)) u :=
        (hcd_ea.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; linarith))
      rw [iteratedFDeriv_const_smul_apply' (((hGz_s.of_le (by simp)).contDiffAt.comp u hea_at).of_le
        (by change ((k : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞); exact_mod_cast hk)),
        norm_smul, norm_eq_abs, abs_of_pos (mul_pos (ρ_sph_pos d) (Real.rpow_pos_of_pos hR _))]
      have hGz_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j Gz (eaUnit d hd U (R⁻¹ • u))‖ ≤ M_G * (1 : ℝ) ^ (-(j : ℤ)) := fun j hj => by
        rw [one_zpow, mul_one]
        have htr : iteratedFDeriv ℝ j Gz (eaUnit d hd U (R⁻¹ • u)) =
            iteratedFDeriv ℝ j G0 (eaUnit d hd U (R⁻¹ • u) - z.1) := by
          change iteratedFDeriv ℝ j (fun y => G0 (y + (-z.1))) _ = _
          rw [iteratedFDeriv_comp_add_right, sub_eq_add_neg]
        rw [htr]; exact (hMG j _).trans (by interval_cases j <;> simp [M_G])
      have hcomp := norm_iteratedFDeriv_comp_scale_le2 (hGz_s.of_le (by simp)).contDiffAt hea_at
        (by positivity) hCea zero_lt_one le_rfl hR hGz_bd
        (fun j hj => hCea_bd U hR u (by rw [mem_closedBall, dist_zero_right]; linarith) j hj) k hk
      rw [one_mul] at hcomp
      have hpow_le : R ^ (-(d : ℝ)) * R ^ (-(k : ℝ)) ≤ S3 ^ (-(d : ℝ) - (k : ℝ)) := by
        rw [← Real.rpow_add hR, ← sub_eq_add_neg]
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact Real.rpow_le_rpow_of_nonpos hS3_pos (by dsimp [S3]; nlinarith) (by linarith)
      calc _ ≤ (ρ_sph d * R ^ (-(d : ℝ))) * ((2 * C_ea ^ 2 * M_G) * R ^ (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left hcomp (by have := ρ_sph_pos d; positivity)
        _ = C_κ * (R ^ (-(d : ℝ)) * R ^ (-(k : ℝ))) := by dsimp [C_κ]; ring
        _ ≤ C_κ * S3 ^ (-(d : ℝ) - (k : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hCκ_pos.le
    · have hev : kappaFlat d hd ρ0 U R z =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show S3 < ‖u‖ by linarith [le_of_not_gt hu])] with v hv; exact hsupp v hv.le
      rw [iteratedFDeriv_eq_zero_of_ev hev k, norm_zero]
      exact mul_nonneg hCκ_pos.le (Real.rpow_nonneg hS3_pos.le _)
  let S : Set (Ed d) := ball 0 (R / 4)
  have hS_m : MeasurableSet S := isOpen_ball.measurableSet
  have hS_sub : S ⊆ ball 0 (R / 2) := ball_subset_ball (by linarith)
  have hGz_out : ∀ y : Sphere d,
      y ∉ (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S)) →
      Gz y.1 = 0 := fun y hy => by
    rw [hGz_eq]; by_contra hne
    have hlt : ‖y.1 - z.1‖ < ρ0 := by
      by_contra hge; push Not at hge
      exact hne (by rw [hbp.2.2.2 _ (pow_le_pow_left₀ hρ0.le hge 2), mul_zero])
    have hy_e0 : ‖U.symm y.1 - (e0 d).1‖ < 1 / 8 := by
      rw [← U.norm_map, map_sub, U.apply_symm_apply]
      have htri : ‖y.1 - U (e0 d).1‖ ≤ ‖y.1 - z.1‖ + ‖z.1 - U (e0 d).1‖ := by
        have := norm_add_le (y.1 - z.1) (z.1 - U (e0 d).1); rwa [sub_add_sub_cancel] at this
      dsimp [ρ0] at hlt; linarith
    exact hy (mem_eaUnit_ball_of_close d hd U hR hy_e0)
  have hint_one : ∫ u : Ed d, kappaFlat d hd ρ0 U R z u ∂volume = 1 := by
    have hrew : ∫ u : Ed d, kappaFlat d hd ρ0 U R z u ∂volume =
        R ^ (-(d : ℝ)) * (ρ_sph d * ∫ u in S, Gz (eaUnit d hd U (R⁻¹ • u)) ∂volume) := by
      unfold kappaFlat; rw [integral_const_mul, integral_indicator hS_m,
        setIntegral_congr_fun hS_m fun u _ => (hGz_eq _).symm]; ring
    rw [hrew, integral_eaMicro_eq_sigma d N hd (by omega) U hS_m hS_sub (f := Gz)
      (hGz_s.continuous.comp continuous_subtype_val).aestronglyMeasurable]
    let A : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹'
      (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))
    have hA_m : MeasurableSet A := chart_img_measurableSet d hd U hR hS_m hS_sub
    have hint_A : ∫ y in A, Gz y.1 ∂(σ d) = ∫ y : Sphere d, topKernel d ρ0 z y ∂(σ d) := by
      rw [← integral_indicator hA_m]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, hGz_eq]; rfl
      · rw [indicator_of_notMem hy]; change 0 = (topNorm d ρ0)⁻¹ * radBump ρ0 (‖y.1 - z.1‖ ^ 2)
        rw [← hGz_eq, hGz_out y hy]
    rw [hint_A, topKernel_integral_eq_one hd hρ0 z, mul_one,
      ← R_scale_pow_d (d := d) (N := N) (by omega) (by omega),
      ← Real.rpow_natCast R d, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  have havg : ∫ u : Ed d, F_flat d hd N x U u * kappaFlat d hd ρ0 U R z u ∂volume =
      R ^ (-((d : ℝ) - 1)) * ∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * topKernel d ρ0 z y ∂(σ d) := by
    have hpb := F_flat_sphere_pullback hd (by omega) x U hS_m hS_sub hGz_s.continuous hGz_out
    have hrew : ∫ u : Ed d, F_flat d hd N x U u * kappaFlat d hd ρ0 U R z u ∂volume =
        R ^ (-(d : ℝ)) * (ρ_sph d * ∫ u in S, F_flat d hd N x U u * Gz (eaUnit d hd U (R⁻¹ • u)) ∂volume) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_indicator hS_m]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu : u ∈ S
      · rw [indicator_of_mem hu]; dsimp only [S] at hu; unfold kappaFlat; rw [indicator_of_mem hu, ← hGz_eq]; ring
      · rw [indicator_of_notMem hu]; dsimp only [S] at hu; unfold kappaFlat; rw [indicator_of_notMem hu, mul_zero, mul_zero]
    rw [hrew, hpb, ← mul_assoc,
      show R ^ (-(d : ℝ)) * R = R ^ (-((d : ℝ) - 1)) by rw [← Real.rpow_add_one hR.ne']; congr 1; ring]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hGz_eq]; rfl)
  exact ⟨hcd, hsupp, hint_one, hbd, havg⟩

private lemma sphere_chord_chain_hemi {d : ℕ} {r_top : ℝ} (hr : 0 < r_top)
    (a b : Sphere d) (hab : 0 ≤ inner ℝ a.1 b.1) :
    let K : ℕ := Nat.ceil (4 / r_top) + 1
    ∃ γ : ℕ → Sphere d, γ 0 = a ∧ γ K = b ∧
      ∀ j < K, ‖(γ j).1 - (γ (j + 1)).1‖ ≤ r_top := by
  intro K
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have h4K : 4 / (K : ℝ) ≤ r_top := by
    rw [div_le_iff₀ hK_pos]
    have h1 : 4 / r_top ≤ (K : ℝ) := by have := Nat.le_ceil (4 / r_top); dsimp [K]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hr.le; rwa [mul_div_cancel₀ _ hr.ne'] at h2
  let seg : ℝ → E d := fun t => (1 - t) • a.1 + t • b.1
  have hseg_norm : ∀ t ∈ Icc (0 : ℝ) 1, 1 / Real.sqrt 2 ≤ ‖seg t‖ := fun t ht => by
    have hsq : 1 / 2 ≤ ‖seg t‖ ^ 2 := by
      dsimp [seg]
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_eq_abs, norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1, norm_sphere_val a, norm_sphere_val b,
        mul_one, mul_one, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      have hmid : 0 ≤ 2 * (1 - t) * t * inner ℝ a.1 b.1 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) ht.1) hab
      nlinarith [sq_nonneg (2 * t - 1)]
    have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have hseg_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖seg t‖ := fun t ht => lt_of_lt_of_le (by positivity) (hseg_norm t ht)
  let γ : ℕ → Sphere d := fun j =>
    let t : ℝ := min 1 ((j : ℝ) / (K : ℝ))
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    ⟨‖seg t‖⁻¹ • seg t, by
      simp only [Sphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hseg_pos t ht))]; exact inv_mul_cancel₀ (hseg_pos t ht).ne'⟩
  refine ⟨γ, ?_, ?_, fun j hj => ?_⟩
  · apply Subtype.ext; change ‖seg (min 1 ((0 : ℝ) / (K : ℝ)))‖⁻¹ • seg (min 1 ((0 : ℝ) / (K : ℝ))) = a.1
    rw [zero_div, min_eq_right zero_le_one]; simp [seg, norm_sphere_val a]
  · apply Subtype.ext; change ‖seg (min 1 ((K : ℝ) / (K : ℝ)))‖⁻¹ • seg (min 1 ((K : ℝ) / (K : ℝ))) = b.1
    rw [div_self hK_pos.ne', min_self]; simp [seg, norm_sphere_val b]
  · let t1 : ℝ := (j : ℝ) / (K : ℝ); let t2 : ℝ := ((j + 1 : ℕ) : ℝ) / (K : ℝ)
    have ht1 : t1 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast hj.le)⟩
    have ht2 : t2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast hj)⟩
    have hn1 : 0 < ‖seg t1‖ := hseg_pos t1 ht1; have hn2 : 0 < ‖seg t2‖ := hseg_pos t2 ht2
    have hunit_lip : ‖‖seg t1‖⁻¹ • seg t1 - ‖seg t2‖⁻¹ • seg t2‖ ≤ 2 * ‖seg t1 - seg t2‖ / ‖seg t1‖ := by
      rw [show ‖seg t1‖⁻¹ • seg t1 - ‖seg t2‖⁻¹ • seg t2 =
        ‖seg t1‖⁻¹ • (seg t1 - seg t2) + (‖seg t1‖⁻¹ - ‖seg t2‖⁻¹) • seg t2 by rw [smul_sub, sub_smul]; abel]
      have h1 : ‖‖seg t1‖⁻¹ • (seg t1 - seg t2)‖ = ‖seg t1 - seg t2‖ / ‖seg t1‖ := by
        rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hn1), inv_mul_eq_div]
      have h2 : ‖(‖seg t1‖⁻¹ - ‖seg t2‖⁻¹) • seg t2‖ ≤ ‖seg t1 - seg t2‖ / ‖seg t1‖ := by
        rw [norm_smul, norm_eq_abs,
          show ‖seg t1‖⁻¹ - ‖seg t2‖⁻¹ = (‖seg t2‖ - ‖seg t1‖) / (‖seg t1‖ * ‖seg t2‖) by field_simp [hn1.ne', hn2.ne'],
          abs_div, abs_of_pos (mul_pos hn1 hn2),
          show |‖seg t2‖ - ‖seg t1‖| / (‖seg t1‖ * ‖seg t2‖) * ‖seg t2‖ = |‖seg t2‖ - ‖seg t1‖| / ‖seg t1‖ by
            field_simp [hn1.ne', hn2.ne']]
        exact div_le_div_of_nonneg_right (by simpa [norm_sub_rev] using abs_norm_sub_norm_le (seg t2) (seg t1)) hn1.le
      exact (norm_add_le _ _).trans (by rw [h1, mul_div_assoc]; linarith)
    have hseg_diff : ‖seg t1 - seg t2‖ = (1 / (K : ℝ)) * ‖b.1 - a.1‖ := by
      have ht12 : t1 - t2 = -(1 / (K : ℝ)) := by dsimp [t1, t2]; push_cast; field_simp [hK_pos.ne']; ring
      have hvec : seg t1 - seg t2 = (-((1 : ℝ) / (K : ℝ))) • (b.1 - a.1) := by
        dsimp [seg]; rw [show (1 - t1) • a.1 + t1 • b.1 - ((1 - t2) • a.1 + t2 • b.1) = (t1 - t2) • (b.1 - a.1) by module, ht12]
      rw [hvec, norm_smul, norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hab_norm : ‖b.1 - a.1‖ ≤ Real.sqrt 2 :=
      Real.le_sqrt_of_sq_le (by rw [norm_sub_sq_sphere b a, real_inner_comm]; linarith)
    change ‖‖seg (min 1 t1)‖⁻¹ • seg (min 1 t1) - ‖seg (min 1 t2)‖⁻¹ • seg (min 1 t2)‖ ≤ r_top
    rw [min_eq_right ht1.2, min_eq_right ht2.2]
    calc _ ≤ 2 * ‖seg t1 - seg t2‖ / ‖seg t1‖ := hunit_lip
      _ ≤ 2 * ((1 / (K : ℝ)) * Real.sqrt 2) / (1 / Real.sqrt 2) := by
          rw [hseg_diff]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab_norm (by positivity)) (by norm_num))
            (by positivity) (hseg_norm t1 ht1)
      _ = 2 * (1 / (K : ℝ)) * (Real.sqrt 2) ^ 2 := by field_simp [(Real.sqrt_pos.mpr two_pos).ne']
      _ = 4 / (K : ℝ) := by rw [Real.sq_sqrt (by norm_num)]; ring
      _ ≤ r_top := h4K

private lemma avg_top_bound {d : ℕ} (hd : 2 ≤ d) {c_div C_zm r_top C_κ : ℝ} {N0 : ℕ}
    (hCzm : 0 < C_zm) (hr_pos : 0 < r_top) (hr_le : r_top ≤ 1 / 64)
    (h3rt : 3 * r_top ≤ c_div) (hCκ : 0 < C_κ)
    (hZM : ZeroMeanProp d hd c_div C_zm N0) (hκ : KappaProp d hd r_top C_κ) :
    ∃ C_top > 0, AvgTopProp d hd r_top C_top N0 := by
  let K : ℕ := Nat.ceil (4 / r_top) + 1
  let ρ0 : ℝ := r_top / 8
  have hρ0 : 0 < ρ0 := by dsimp [ρ0]; positivity
  let C_hop : ℝ := C_zm * (2 * C_κ) * (3 * r_top) ^ (-(1 : ℝ) / 80)
  let C_top : ℝ := (2 * (K : ℝ)) * C_hop
  have hChop_pos : 0 < C_hop := by
    have : 0 < (3 * r_top) ^ (-(1 : ℝ) / 80) := Real.rpow_pos_of_pos (by positivity) _; positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hCtop_pos : 0 < C_top := by positivity
  refine ⟨C_top, hCtop_pos, fun {N} hN hS3_ge1 {x} hx z0 => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let S3 := 3 * (r_top * R); have hS3_pos : 0 < S3 := by linarith
  have hS3_le : S3 ≤ c_div * R := by dsimp [S3]; nlinarith
  let avg : Sphere d → ℝ := fun ζ =>
    R ^ (-((d : ℝ) - 1)) * ∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * topKernel d ρ0 ζ y ∂(σ d)
  have hhop : ∀ p q : Sphere d, ‖p.1 - q.1‖ ≤ r_top → |avg p - avg q| ≤ C_hop * R ^ (-(1 : ℝ) / 80) := fun p q hpq => by
    obtain ⟨U_p, hUp⟩ := exists_isometry_map (e0 d) p
    have hp_κ := hκ hN2 x U_p p (by rw [hUp, sub_self, norm_zero]; exact hr_pos.le)
    have hq_κ := hκ hN2 x U_p q (by rw [hUp, norm_sub_rev]; exact hpq)
    let φ : Ed d → ℝ := fun u => kappaFlat d hd ρ0 U_p R p u - kappaFlat d hd ρ0 U_p R q u
    have hφ_supp : ∀ u : Ed d, (∃ i : Fin d, S3 ≤ |u.ofLp i|) → φ u = 0 := by
      rintro u ⟨i, hi⟩
      have hnu : S3 ≤ ‖u‖ := hi.trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le u i)
      dsimp only [φ, ρ0, R, S3] at hnu ⊢; rw [hp_κ.2.1 u hnu, hq_κ.2.1 u hnu, sub_self]
    have hφ_bd : ∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k φ u‖ ≤ (2 * C_κ * S3 ^ (-(d : ℝ))) * S3 ^ (-(k : ℝ)) := fun k hk u => by
      rw [show iteratedFDeriv ℝ k φ u =
          iteratedFDeriv ℝ k (kappaFlat d hd ρ0 U_p R p) u -
          iteratedFDeriv ℝ k (kappaFlat d hd ρ0 U_p R q) u from
        iteratedFDeriv_sub_apply (hp_κ.1.contDiffAt.of_le (by simp)) (hq_κ.1.contDiffAt.of_le (by simp))]
      have hpow : S3 ^ (-(d : ℝ) - (k : ℝ)) = S3 ^ (-(d : ℝ)) * S3 ^ (-(k : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hS3_pos]
      exact ((norm_sub_le _ _).trans (add_le_add (hp_κ.2.2.2.1 k hk u) (hq_κ.2.2.2.1 k hk u))).trans_eq
        (by rw [hpow]; ring)
    have hφ_int : ∫ u : Ed d, φ u ∂volume = 0 := by
      rw [integral_sub (hp_κ.1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_norm_ge hp_κ.2.1))
          (hq_κ.1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_norm_ge hq_κ.2.1)),
        hp_κ.2.2.1, hq_κ.2.2.1, sub_self]
    have hS3_lt : 3 * (r_top * R_scale d N) < R_scale d N / 2 := by nlinarith
    have hdiff_avg : avg p - avg q = ∫ u : Ed d, F_flat d hd N x U_p u * φ u ∂volume := by
      have hp_fi := integrable_F_flat_mul hd (by omega) x U_p hS3_lt hp_κ.1.continuous hp_κ.2.1
      have hq_fi := integrable_F_flat_mul hd (by omega) x U_p hS3_lt hq_κ.1.continuous hq_κ.2.1
      dsimp only [avg]; rw [← hp_κ.2.2.2.2, ← hq_κ.2.2.2.2, ← integral_sub hp_fi hq_fi]
      exact integral_congr_ae (Eventually.of_forall fun u => by simp only [φ]; ring)
    rw [hdiff_avg]
    refine (hZM hN0 hx U_p hS3_ge1 hS3_le (by positivity) (hp_κ.1.sub hq_κ.1) hφ_supp hφ_bd hφ_int).trans_eq ?_
    have hpow1 : S3 ^ (-(d : ℝ)) * S3 ^ ((d : ℝ) - 1 / 80) = S3 ^ (-(1 : ℝ) / 80) := by
      rw [← Real.rpow_add hS3_pos]; congr 1; ring
    have hpow2 : S3 ^ (-(1 : ℝ) / 80) = (3 * r_top) ^ (-(1 : ℝ) / 80) * R ^ (-(1 : ℝ) / 80) := by
      rw [show S3 = (3 * r_top) * R by dsimp [S3]; ring, Real.mul_rpow (by positivity) hR.le]
    calc _ = C_zm * (2 * C_κ) * (S3 ^ (-(d : ℝ)) * S3 ^ ((d : ℝ) - 1 / 80)) := by ring
      _ = C_hop * R ^ (-(1 : ℝ) / 80) := by rw [hpow1, hpow2]; dsimp [C_hop]; ring
  have hhemi : ∀ a b : Sphere d, 0 ≤ inner ℝ a.1 b.1 →
      |avg a - avg b| ≤ (K : ℝ) * C_hop * R ^ (-(1 : ℝ) / 80) := fun a b hab => by
    obtain ⟨γ, hγ0, hγK, hγ_step⟩ := sphere_chord_chain_hemi hr_pos a b hab
    have htel : avg a - avg b = ∑ j ∈ Finset.range K, (avg (γ j) - avg (γ (j + 1))) := by
      have h := Finset.sum_range_sub' (fun j => avg (γ j)) K; rw [hγ0, hγK] at h; exact h.symm
    rw [htel]
    calc _ ≤ ∑ j ∈ Finset.range K, |avg (γ j) - avg (γ (j + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range K, (C_hop * R ^ (-(1 : ℝ) / 80)) :=
          Finset.sum_le_sum fun j hj => hhop _ _ (hγ_step j (Finset.mem_range.mp hj))
      _ = (K : ℝ) * C_hop * R ^ (-(1 : ℝ) / 80) := by simp [mul_assoc]
  have hall : ∀ ζ : Sphere d, |avg z0 - avg ζ| ≤ C_top * R ^ (-(1 : ℝ) / 80) := fun ζ => by
    by_cases hnn : 0 ≤ inner ℝ z0.1 ζ.1
    · refine (hhemi z0 ζ hnn).trans ?_
      dsimp [C_top]; nlinarith [Real.rpow_nonneg hR.le (-(1 : ℝ) / 80), hChop_pos]
    · obtain ⟨U0, hU0⟩ := exists_isometry_map (e0 d) z0
      let e1 : Sphere d := ⟨EuclideanSpace.single ⟨1, by omega⟩ 1, by
        simp [Sphere, EuclideanSpace.single, PiLp.norm_single]⟩
      let m0 : Sphere d := restrictSphere U0 e1
      have hm0_orth : inner ℝ z0.1 m0.1 = 0 := by
        change inner ℝ z0.1 (U0 e1.1) = 0
        rw [← hU0, U0.inner_map_map, real_inner_comm, inner_e0_eq]; simp [e1, EuclideanSpace.single]
      let m : Sphere d := if 0 ≤ inner ℝ m0.1 ζ.1 then m0 else ⟨-m0.1, by simp [Sphere, norm_sphere_val m0]⟩
      have hm_z0 : 0 ≤ inner ℝ z0.1 m.1 := by
        dsimp [m]; split_ifs
        · rw [hm0_orth]
        · change 0 ≤ inner ℝ z0.1 (-m0.1); rw [inner_neg_right, hm0_orth, neg_zero]
      have hm_ζ : 0 ≤ inner ℝ m.1 ζ.1 := by
        dsimp [m]; split_ifs with h
        · exact h
        · change 0 ≤ inner ℝ (-m0.1) ζ.1; rw [inner_neg_left]; linarith [lt_of_not_ge h]
      have htri : |avg z0 - avg ζ| ≤ |avg z0 - avg m| + |avg m - avg ζ| := by
        rw [show avg z0 - avg ζ = (avg z0 - avg m) + (avg m - avg ζ) by ring]; exact abs_add_le _ _
      dsimp [C_top]; linarith [hhemi z0 m hm_z0, hhemi m ζ hm_ζ]
  have hbp := radBump_props hρ0
  have hK_cont : Continuous (fun p : Sphere d × Sphere d => topKernel d ρ0 p.1 p.2) :=
    continuous_const.mul (hbp.1.continuous.comp
      (((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst)).norm.pow 2))
  have hF_int := integrable_U_full_sub hd x
  have hF_zero : ∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) ∂(σ d) = 0 := by
    have hU_int : Integrable (fun y : Sphere d => U_full d N x y.1) (σ d) :=
      integrable_finsetSum Finset.univ fun j _ =>
        (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
          (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])
    rw [integral_sub hU_int (integrable_const _)]
    have hU_val : ∫ y : Sphere d, U_full d N x y.1 ∂(σ d) = (N : ℝ) := by
      unfold U_full
      rw [integral_finsetSum Finset.univ fun j _ =>
        (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
          (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])]
      have heach : ∀ j : Fin N, ∫ y : Sphere d, ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) = 1 := fun j => by
        simpa only [norm_sub_rev] using (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).2
      simp_rw [heach]; simp
    rw [hU_val]; simp
  have hprod_int : Integrable (fun p : Sphere d × Sphere d =>
      (U_full d N x p.2.1 - (N : ℝ)) * topKernel d ρ0 p.1 p.2) ((σ d).prod (σ d)) := by
    have hK_bd : ∀ p : Sphere d × Sphere d, ‖topKernel d ρ0 p.1 p.2‖ ≤ (topNorm d ρ0)⁻¹ := fun p => by
      unfold topKernel
      rw [norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (topNorm_pos hd hρ0)), abs_of_nonneg (hbp.2.1 _).1]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (topNorm_pos hd hρ0).le) (hbp.2.1 _).2
    refine ((hF_int.norm.const_mul (topNorm d ρ0)⁻¹).comp_snd (σ d)).mono'
      (hF_int.aestronglyMeasurable.comp_snd.mul hK_cont.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, mul_comm (topNorm d ρ0)⁻¹]; exact mul_le_mul_of_nonneg_left (hK_bd p) (norm_nonneg _)
  have havg_int : Integrable avg (σ d) := hprod_int.integral_prod_left.const_mul _
  have havg_mean : ∫ ζ : Sphere d, avg ζ ∂(σ d) = 0 := by
    dsimp only [avg]; rw [integral_const_mul, integral_integral_swap hprod_int]
    have hinner : ∀ y : Sphere d,
        ∫ ζ : Sphere d, (U_full d N x y.1 - (N : ℝ)) * topKernel d ρ0 ζ y ∂(σ d) = U_full d N x y.1 - (N : ℝ) := fun y => by
      rw [integral_const_mul, show ∫ ζ : Sphere d, topKernel d ρ0 ζ y ∂(σ d) = 1 by
        simp_rw [topKernel_symm d ρ0 _ y]; exact topKernel_integral_eq_one hd hρ0 y, mul_one]
    simp_rw [hinner]; rw [hF_zero, mul_zero]
  have hrep : avg z0 = ∫ ζ : Sphere d, (avg z0 - avg ζ) ∂(σ d) := by
    rw [integral_sub (integrable_const _) havg_int, havg_mean, sub_zero]; simp
  change |avg z0| ≤ C_top * R ^ (-(1 : ℝ) / 80)
  rw [hrep, ← norm_eq_abs]
  calc _ ≤ ∫ ζ : Sphere d, ‖avg z0 - avg ζ‖ ∂(σ d) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ζ : Sphere d, C_top * R ^ (-(1 : ℝ) / 80) ∂(σ d) :=
        integral_mono ((integrable_const _).sub havg_int).norm (integrable_const _)
          fun ζ => by rw [norm_eq_abs]; exact hall ζ
    _ = C_top * R ^ (-(1 : ℝ) / 80) := by simp

/-! ### Section 4: Dyadic Bump Chain and Main Theorem `potential_avg_of_div_bound` -/

private lemma exists_dyadic_steps {s0 lim : ℝ} (hs0 : 0 < s0) (hle : s0 ≤ lim) :
    ∃ M : ℕ, (2 : ℝ) ^ M * s0 ≤ lim ∧ lim < (2 : ℝ) ^ (M + 1) * s0 := by
  have hex : ∃ n : ℕ, lim < (2 : ℝ) ^ n * s0 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (lim / s0)
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact ⟨n, (div_lt_iff₀ hs0).mp (lt_of_lt_of_le hn h1)⟩
  let n0 := Nat.find hex
  have hn0 : lim < (2 : ℝ) ^ n0 * s0 := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra h0; have : n0 = 0 := by omega
    rw [this, pow_zero, one_mul] at hn0; linarith
  refine ⟨n0 - 1, ?_, by rwa [Nat.sub_add_cancel hn0_pos]⟩
  by_contra hgt; push Not at hgt; exact Nat.find_min hex (by omega : n0 - 1 < n0) hgt

private lemma geom_sum_rpow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne, show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
    have h1 : q - 1 ≠ 0 := by linarith
    have h2 : 1 - q ≠ 0 := by linarith
    field_simp [h1, h2]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) (by linarith)

private lemma bump_diff_bound {d : ℕ} (hd : 2 ≤ d) (P : BumpData d) {c_div C_zm : ℝ} {N0 : ℕ}
    (_hCzm : 0 < C_zm) (hZM : ZeroMeanProp d hd c_div C_zm N0)
    {N : ℕ} (hN0 : N0 ≤ N) {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d) {s1 s2 : ℝ} (hs1 : 1 ≤ s1) (hs12 : s1 ≤ s2)
    (hrat : s2 ≤ 4 * s1) (hs2R : s2 ≤ c_div * R_scale d N) :
    |∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P s1 u - bumpScale d P s2 u) ∂volume| ≤
      (C_zm * (2 * (4 : ℝ) ^ (d + 2) * P.M)) * s2 ^ (-(1 : ℝ) / 80) := by
  have hs1_pos : 0 < s1 := by linarith
  have hs2_pos : 0 < s2 := by linarith
  let φ : Ed d → ℝ := fun u => bumpScale d P s1 u - bumpScale d P s2 u
  have hφ_supp : ∀ u : Ed d, (∃ i : Fin d, s2 ≤ |u.ofLp i|) → φ u = 0 := by
    rintro u ⟨i, hi⟩
    have hnu : s2 ≤ ‖u‖ := hi.trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le u i)
    simp only [φ, bumpScale_supp P hs1_pos (u := u) (by linarith),
      bumpScale_supp P hs2_pos (u := u) (by linarith), sub_self]
  have hφ_bd : ∀ k ≤ 2, ∀ u : Ed d,
      ‖iteratedFDeriv ℝ k φ u‖ ≤ ((2 * (4 : ℝ) ^ (d + 2) * P.M) * s2 ^ (-(d : ℝ))) * s2 ^ (-(k : ℝ)) := fun k hk u => by
    rw [show iteratedFDeriv ℝ k φ u =
        iteratedFDeriv ℝ k (bumpScale d P s1) u - iteratedFDeriv ℝ k (bumpScale d P s2) u from
      iteratedFDeriv_sub_apply ((bumpScale_contDiff P s1).contDiffAt.of_le (by simp))
        ((bumpScale_contDiff P s2).contDiffAt.of_le (by simp))]
    have hsc : s1 ^ (-(d : ℝ) - (k : ℝ)) ≤ (4 : ℝ) ^ (d + 2) * s2 ^ (-(d : ℝ) - (k : ℝ)) := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (4 * s1) ^ (-(d : ℝ) - (k : ℝ)) ≤ s2 ^ (-(d : ℝ) - (k : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hs2_pos hrat (by linarith)
      rw [Real.mul_rpow (by norm_num) hs1_pos.le] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) ((d : ℝ) + (k : ℝ))).le
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        show (d : ℝ) + (k : ℝ) + (-(d : ℝ) - (k : ℝ)) = 0 by ring, Real.rpow_zero, one_mul] at hmul
      refine hmul.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs2_pos.le _))
      rw [← Real.rpow_natCast (4 : ℝ) (d + 2), Nat.cast_add, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : d + k ≤ d + 2))
    have hpow : s2 ^ (-(d : ℝ) - (k : ℝ)) = s2 ^ (-(d : ℝ)) * s2 ^ (-(k : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hs2_pos]
    have hb1 := (bumpScale_deriv_bound P hs1_pos hk u).trans (mul_le_mul_of_nonneg_left hsc (by linarith [P.hM]))
    have hb2 := (bumpScale_deriv_bound P hs2_pos hk u).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_nonneg hs2_pos.le _)
        (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (4 : ℝ) ^ (d + 2))) (by linarith [P.hM]))
    exact ((norm_sub_le _ _).trans (add_le_add hb1 hb2)).trans_eq (by rw [hpow]; ring)
  have hφ_int : ∫ u : Ed d, φ u ∂volume = 0 := by
    rw [integral_sub ((bumpScale_contDiff P s1).continuous.integrable_of_hasCompactSupport (bumpScale_hasCompactSupport P hs1_pos))
        ((bumpScale_contDiff P s2).continuous.integrable_of_hasCompactSupport (bumpScale_hasCompactSupport P hs2_pos)),
      bumpScale_integral P hs1_pos, bumpScale_integral P hs2_pos, sub_self]
  refine (hZM hN0 hx U (by linarith) hs2R (by have := P.hM; positivity)
    ((bumpScale_contDiff P s1).sub (bumpScale_contDiff P s2)) hφ_supp hφ_bd hφ_int).trans_eq ?_
  have hpow : s2 ^ (-(d : ℝ)) * s2 ^ ((d : ℝ) - 1 / 80) = s2 ^ (-(1 : ℝ) / 80) := by
    rw [← Real.rpow_add hs2_pos]; congr 1; ring
  calc _ = C_zm * (2 * (4 : ℝ) ^ (d + 2) * P.M) * (s2 ^ (-(d : ℝ)) * s2 ^ ((d : ℝ) - 1 / 80)) := by ring
    _ = _ := by rw [hpow]

private lemma dyadic_bump_bound {d N : ℕ} (hd : 2 ≤ d) (P : BumpData d)
    {c_div C_zm r_top C_κ C_top : ℝ} {N0 : ℕ}
    (hcdiv_le : c_div ≤ 1 / 16) (hCzm : 0 < C_zm) (hrtop_pos : 0 < r_top)
    (h3rt_le : 3 * r_top ≤ c_div) (hCκ : 0 < C_κ) (hCtop : 0 < C_top)
    (hN0 : N0 ≤ N) (hN2 : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (z0 : Sphere d) (U : E d ≃ₗᵢ[ℝ] E d) (hU : U (e0 d).1 = z0.1)
    {s0 : ℝ} (hs0_ge1 : 1 ≤ s0) (hs0_le : s0 ≤ r_top * R_scale d N / 2)
    (hZM : ZeroMeanProp d hd c_div C_zm N0) (hκ : KappaProp d hd r_top C_κ)
    (hAvgTop : AvgTopProp d hd r_top C_top N0) :
    let q : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 80)
    let C_step : ℝ := C_zm * (2 * (4 : ℝ) ^ (d + 2) * P.M)
    let C_bridge : ℝ := C_zm * ((3 : ℝ) ^ (d + 2) * P.M + C_κ) * (3 : ℝ) ^ (-(1 : ℝ) / 80)
    let C_dyad : ℝ := C_step * (1 / (1 - q)) + C_step + C_bridge + C_top * r_top ^ (1 / 80 : ℝ)
    |∫ u : Ed d, F_flat d hd N x U u * bumpScale d P s0 u ∂volume| ≤
      C_dyad * s0 ^ (-(1 : ℝ) / 80) := by
  intro q C_step C_bridge C_dyad
  let R : ℝ := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let S_top : ℝ := r_top * R; let S3 : ℝ := 3 * S_top
  have hs0_pos : 0 < s0 := by linarith
  have hStop_pos : 0 < S_top := by linarith
  have hS3_ge1 : 1 ≤ S3 := by dsimp [S3]; linarith
  have hS3_le : S3 ≤ c_div * R := by dsimp [S3, S_top]; nlinarith
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨M, hM_le, hM_gt⟩ := exists_dyadic_steps hs0_pos hs0_le
  let s : ℕ → ℝ := fun m => (2 : ℝ) ^ m * s0
  have hs_ge1 : ∀ m : ℕ, 1 ≤ s m := fun m => by
    dsimp [s]; have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith
  have hfi : ∀ t : ℝ, 0 < t → t < R / 2 →
      Integrable (fun u : Ed d => F_flat d hd N x U u * bumpScale d P t u) volume := fun t ht htR =>
    integrable_F_flat_mul hd (by omega) x U htR (bumpScale_contDiff P t).continuous
      (fun u hu => bumpScale_supp P ht (u := u) (by linarith))
  have hI_s : ∀ m ≤ M, s m < R / 2 := fun m hm => by
    have h1 : s m ≤ s M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hs0_pos.le
    dsimp [s, R] at h1 ⊢; nlinarith
  have htel : (∫ u : Ed d, F_flat d hd N x U u * bumpScale d P s0 u ∂volume) -
      (∫ u : Ed d, F_flat d hd N x U u * bumpScale d P (s M) u ∂volume) =
      ∑ m ∈ Finset.range M,
        ∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P (s m) u - bumpScale d P (s (m + 1)) u) ∂volume := by
    have hsum_tel := Finset.sum_range_sub'
      (fun m => ∫ u : Ed d, F_flat d hd N x U u * bumpScale d P (s m) u ∂volume) M
    rw [show s 0 = s0 by simp [s]] at hsum_tel; rw [← hsum_tel]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < M := Finset.mem_range.mp hm
    rw [← integral_sub (hfi (s m) (by linarith [hs_ge1 m]) (hI_s m hm_lt.le))
      (hfi (s (m + 1)) (by linarith [hs_ge1 (m + 1)]) (hI_s (m + 1) hm_lt))]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  have hdyad_sum : |∑ m ∈ Finset.range M,
      ∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P (s m) u - bumpScale d P (s (m + 1)) u) ∂volume| ≤
      (C_step * (1 / (1 - q))) * s0 ^ (-(1 : ℝ) / 80) := by
    calc _ ≤ ∑ m ∈ Finset.range M,
          |∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P (s m) u - bumpScale d P (s (m + 1)) u) ∂volume| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range M, C_step * (s (m + 1)) ^ (-(1 : ℝ) / 80) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_lt : m < M := Finset.mem_range.mp hm
          have hs_le : s (m + 1) ≤ c_div * R := by
            have h1 : s (m + 1) ≤ s M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm_lt) hs0_pos.le
            dsimp [s, R] at h1 ⊢; nlinarith
          exact bump_diff_bound hd P hCzm hZM hN0 hx U (s1 := s m) (s2 := s (m + 1)) (hs_ge1 m)
            (by dsimp [s]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m])
            (by dsimp [s]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]) hs_le
      _ ≤ ∑ m ∈ Finset.range M, C_step * s0 ^ (-(1 : ℝ) / 80) * q ^ m := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hpow : (s (m + 1)) ^ (-(1 : ℝ) / 80) ≤ s0 ^ (-(1 : ℝ) / 80) * q ^ m := by
            have hge : s m ≤ s (m + 1) := by dsimp [s]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
            calc (s (m + 1)) ^ (-(1 : ℝ) / 80)
                ≤ (s m) ^ (-(1 : ℝ) / 80) := Real.rpow_le_rpow_of_nonpos (by linarith [hs_ge1 m]) hge (by norm_num)
              _ = ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 80) * s0 ^ (-(1 : ℝ) / 80) := Real.mul_rpow (by positivity) hs0_pos.le
              _ = s0 ^ (-(1 : ℝ) / 80) * q ^ m := by
                  rw [mul_comm, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
                    mul_comm (m : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          calc C_step * (s (m + 1)) ^ (-(1 : ℝ) / 80) ≤ C_step * (s0 ^ (-(1 : ℝ) / 80) * q ^ m) :=
                mul_le_mul_of_nonneg_left hpow (by have := P.hM; positivity)
            _ = _ := by ring
      _ = (C_step * s0 ^ (-(1 : ℝ) / 80)) * ∑ m ∈ Finset.range M, q ^ m := by rw [Finset.mul_sum]
      _ ≤ (C_step * s0 ^ (-(1 : ℝ) / 80)) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (geom_sum_rpow_le hq0 hq1 M) (by have := P.hM; positivity)
      _ = _ := by ring
  have hstep_top : |∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P (s M) u - bumpScale d P S_top u) ∂volume| ≤
      C_step * s0 ^ (-(1 : ℝ) / 80) := by
    have h1 := bump_diff_bound hd P hCzm hZM hN0 hx U (s1 := s M) (s2 := S_top) (hs_ge1 M)
      (by dsimp [s, S_top, R]; linarith) (by dsimp [s, S_top, R] at hM_gt ⊢; rw [pow_succ] at hM_gt; linarith)
      (by dsimp [S_top, R]; nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs0_pos (by dsimp [S_top, R]; linarith) (by norm_num))
      (by have := P.hM; positivity))
  have hκ0 := hκ hN2 x U z0 (by rw [hU, sub_self, norm_zero]; exact hrtop_pos.le)
  have hbridge : |∫ u : Ed d, F_flat d hd N x U u *
      (bumpScale d P S_top u - kappaFlat d hd (r_top / 8) U R z0 u) ∂volume| ≤
      C_bridge * s0 ^ (-(1 : ℝ) / 80) := by
    let φ : Ed d → ℝ := fun u => bumpScale d P S_top u - kappaFlat d hd (r_top / 8) U R z0 u
    have hφ_supp : ∀ u : Ed d, (∃ i : Fin d, S3 ≤ |u.ofLp i|) → φ u = 0 := by
      rintro u ⟨i, hi⟩
      have hnu : S3 ≤ ‖u‖ := hi.trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le u i)
      dsimp only [φ, R, S3] at hnu ⊢
      rw [bumpScale_supp P hStop_pos (u := u) (by dsimp [S_top, R]; linarith), hκ0.2.1 u hnu, sub_self]
    have hφ_bd : ∀ k ≤ 2, ∀ u : Ed d,
        ‖iteratedFDeriv ℝ k φ u‖ ≤ (((3 : ℝ) ^ (d + 2) * P.M + C_κ) * S3 ^ (-(d : ℝ))) * S3 ^ (-(k : ℝ)) := fun k hk u => by
      rw [show iteratedFDeriv ℝ k φ u =
          iteratedFDeriv ℝ k (bumpScale d P S_top) u - iteratedFDeriv ℝ k (kappaFlat d hd (r_top / 8) U R z0) u from
        iteratedFDeriv_sub_apply ((bumpScale_contDiff P S_top).contDiffAt.of_le (by simp))
          (hκ0.1.contDiffAt.of_le (by simp))]
      have hsc : S_top ^ (-(d : ℝ) - (k : ℝ)) ≤ (3 : ℝ) ^ (d + 2) * S3 ^ (-(d : ℝ) - (k : ℝ)) := by
        dsimp [S3]; rw [Real.mul_rpow (by norm_num) hStop_pos.le, ← mul_assoc]
        have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ (d + 2) * (3 : ℝ) ^ (-(d : ℝ) - (k : ℝ)) := by
          rw [← Real.rpow_natCast (3 : ℝ) (d + 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
            Nat.cast_add, Nat.cast_ofNat]
          have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
          exact Real.one_le_rpow (by norm_num) (by linarith)
        nlinarith [Real.rpow_nonneg hStop_pos.le (-(d : ℝ) - (k : ℝ))]
      have hpow : S3 ^ (-(d : ℝ) - (k : ℝ)) = S3 ^ (-(d : ℝ)) * S3 ^ (-(k : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
      have hb1 := (bumpScale_deriv_bound P hStop_pos hk u).trans (mul_le_mul_of_nonneg_left hsc (by linarith [P.hM]))
      exact ((norm_sub_le _ _).trans (add_le_add hb1 (hκ0.2.2.2.1 k hk u))).trans_eq (by rw [hpow]; ring)
    have hφ_int : ∫ u : Ed d, φ u ∂volume = 0 := by
      rw [integral_sub ((bumpScale_contDiff P S_top).continuous.integrable_of_hasCompactSupport (bumpScale_hasCompactSupport P hStop_pos))
          (hκ0.1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_norm_ge hκ0.2.1)),
        bumpScale_integral P hStop_pos, hκ0.2.2.1, sub_self]
    have hzm := hZM hN0 hx U hS3_ge1 hS3_le (by have := P.hM; positivity)
      ((bumpScale_contDiff P S_top).sub hκ0.1) hφ_supp hφ_bd hφ_int
    have hpow : S3 ^ (-(d : ℝ)) * S3 ^ ((d : ℝ) - 1 / 80) = S3 ^ (-(1 : ℝ) / 80) := by
      rw [← Real.rpow_add (by linarith : 0 < S3)]; congr 1; ring
    have hS3_rpow : S3 ^ (-(1 : ℝ) / 80) ≤ (3 : ℝ) ^ (-(1 : ℝ) / 80) * s0 ^ (-(1 : ℝ) / 80) := by
      dsimp [S3]; rw [Real.mul_rpow (by norm_num) hStop_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs0_pos (by linarith) (by norm_num)) (by positivity)
    calc |∫ u : Ed d, F_flat d hd N x U u * φ u ∂volume|
        ≤ C_zm * (((3 : ℝ) ^ (d + 2) * P.M + C_κ) * S3 ^ (-(d : ℝ))) * S3 ^ ((d : ℝ) - 1 / 80) := hzm
      _ = C_zm * ((3 : ℝ) ^ (d + 2) * P.M + C_κ) * S3 ^ (-(1 : ℝ) / 80) := by
          rw [show C_zm * (((3 : ℝ) ^ (d + 2) * P.M + C_κ) * S3 ^ (-(d : ℝ))) * S3 ^ ((d : ℝ) - 1 / 80) =
            C_zm * ((3 : ℝ) ^ (d + 2) * P.M + C_κ) * (S3 ^ (-(d : ℝ)) * S3 ^ ((d : ℝ) - 1 / 80)) by ring, hpow]
      _ ≤ C_zm * ((3 : ℝ) ^ (d + 2) * P.M + C_κ) * ((3 : ℝ) ^ (-(1 : ℝ) / 80) * s0 ^ (-(1 : ℝ) / 80)) :=
          mul_le_mul_of_nonneg_left hS3_rpow (by have := P.hM; positivity)
      _ = C_bridge * s0 ^ (-(1 : ℝ) / 80) := by dsimp [C_bridge]; ring
  have htop_bd : |∫ u : Ed d, F_flat d hd N x U u * kappaFlat d hd (r_top / 8) U R z0 u ∂volume| ≤
      (C_top * r_top ^ (1 / 80 : ℝ)) * s0 ^ (-(1 : ℝ) / 80) := by
    rw [hκ0.2.2.2.2]
    have h1 := hAvgTop (max_le hN0 hN2) hS3_ge1 hx z0
    have hR_le : R ^ (-(1 : ℝ) / 80) ≤ r_top ^ (1 / 80 : ℝ) * s0 ^ (-(1 : ℝ) / 80) := by
      have h2 : S_top ^ (-(1 : ℝ) / 80) ≤ s0 ^ (-(1 : ℝ) / 80) :=
        Real.rpow_le_rpow_of_nonpos hs0_pos (by linarith) (by norm_num)
      dsimp [S_top] at h2; rw [Real.mul_rpow hrtop_pos.le hR.le] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hrtop_pos.le (1 / 80 : ℝ))
      rw [← mul_assoc, ← Real.rpow_add hrtop_pos, show (1 / 80 : ℝ) + -(1 : ℝ) / 80 = 0 by norm_num,
        Real.rpow_zero, one_mul] at hmul; exact hmul
    exact h1.trans ((mul_le_mul_of_nonneg_left hR_le hCtop.le).trans_eq (by ring))
  have hI_top := hfi S_top hStop_pos (by dsimp [S_top]; nlinarith)
  have hI_M := hfi (s M) (by linarith [hs_ge1 M]) (hI_s M le_rfl)
  have hI_κ := integrable_F_flat_mul hd (by omega) x U (show 3 * (r_top * R) < R / 2 by nlinarith)
    hκ0.1.continuous hκ0.2.1
  have hsplit : ∫ u : Ed d, F_flat d hd N x U u * bumpScale d P s0 u ∂volume =
      (∑ m ∈ Finset.range M,
        ∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P (s m) u - bumpScale d P (s (m + 1)) u) ∂volume) +
      (∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P (s M) u - bumpScale d P S_top u) ∂volume) +
      (∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P S_top u - kappaFlat d hd (r_top / 8) U R z0 u) ∂volume) +
      (∫ u : Ed d, F_flat d hd N x U u * kappaFlat d hd (r_top / 8) U R z0 u ∂volume) := by
    rw [← htel]
    have h1 : ∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P (s M) u - bumpScale d P S_top u) ∂volume =
        (∫ u : Ed d, F_flat d hd N x U u * bumpScale d P (s M) u ∂volume) -
        (∫ u : Ed d, F_flat d hd N x U u * bumpScale d P S_top u ∂volume) := by
      rw [← integral_sub hI_M hI_top]; exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    have h2 : ∫ u : Ed d, F_flat d hd N x U u * (bumpScale d P S_top u - kappaFlat d hd (r_top / 8) U R z0 u) ∂volume =
        (∫ u : Ed d, F_flat d hd N x U u * bumpScale d P S_top u ∂volume) -
        (∫ u : Ed d, F_flat d hd N x U u * kappaFlat d hd (r_top / 8) U R z0 u ∂volume) := by
      rw [← integral_sub hI_top hI_κ]; exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    rw [h1, h2]; ring
  rw [hsplit]
  have htri : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  calc _ ≤ (C_step * (1 / (1 - q))) * s0 ^ (-(1 : ℝ) / 80) + C_step * s0 ^ (-(1 : ℝ) / 80) +
        C_bridge * s0 ^ (-(1 : ℝ) / 80) + (C_top * r_top ^ (1 / 80 : ℝ)) * s0 ^ (-(1 : ℝ) / 80) :=
        (htri _ _ _ _).trans (add_le_add (add_le_add (add_le_add hdyad_sum hstep_top) hbridge) htop_bd)
    _ = C_dyad * s0 ^ (-(1 : ℝ) / 80) := by dsimp [C_dyad]; ring

private lemma mass_box_bound {d : ℕ} {s0 B1 : ℝ} (hs0 : 0 < s0)
    {f : Ed d → ℝ} (hf_c : Continuous f) (hf_supp : ∀ u : Ed d, s0 ≤ ‖u‖ → f u = 0)
    (hf0 : ∀ u : Ed d, |f u| ≤ B1) :
    |∫ u : Ed d, f u ∂volume| ≤ (2 * s0) ^ d * B1 := by
  let BoxE : Set (Ed d) := (WithLp.equiv 2 (Fin d → ℝ)).symm ''
    (Set.pi univ fun _ : Fin d => Icc (-s0) s0)
  have hBox_eq : BoxE = {u : Ed d | ∀ i : Fin d, |u.ofLp i| ≤ s0} := by
    ext u; simp only [BoxE, mem_image, mem_univ_pi, mem_Icc, mem_ofPred_eq]
    exact ⟨fun ⟨_, hf, heq⟩ i => heq ▸ abs_le.mpr (hf i), fun hu => ⟨u.ofLp, fun i => abs_le.mp (hu i), rfl⟩⟩
  have hBox_m : MeasurableSet BoxE := by
    rw [hBox_eq, show {u : Ed d | ∀ i : Fin d, |u.ofLp i| ≤ s0} =
      ⋂ i : Fin d, {u : Ed d | |u.ofLp i| ≤ s0} by ext u; simp]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const).measurableSet
  have hpre : WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin d => Icc (-s0) s0) = BoxE := by
    ext u; rw [hBox_eq]; simp only [mem_preimage, mem_univ_pi, mem_Icc, mem_ofPred_eq, abs_le]
  have hBox_vol_enn : volume BoxE = ENNReal.ofReal (2 * s0) ^ d := by
    rw [← hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hBox_lt_top : volume BoxE < ⊤ := by rw [hBox_vol_enn]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hBox_vol : volume.real BoxE = (2 * s0) ^ d := by
    rw [Measure.real, hBox_vol_enn, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * s0)]
  have hf_int : Integrable f volume := hf_c.integrable_of_hasCompactSupport (hasCompactSupport_of_norm_ge hf_supp)
  have hB1_int : Integrable (BoxE.indicator (fun _ : Ed d => B1)) volume :=
    (integrable_indicator_iff hBox_m).mpr (integrableOn_const (hs := hBox_lt_top.ne))
  have hle : |∫ u : Ed d, f u ∂volume| ≤ ∫ u : Ed d, BoxE.indicator (fun _ => B1) u ∂volume := by
    rw [← norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hf_int.norm hB1_int fun u => ?_)
    by_cases hu : u ∈ BoxE
    · rw [indicator_of_mem hu, norm_eq_abs]; exact hf0 u
    · rw [indicator_of_notMem hu, norm_eq_abs]
      rw [hBox_eq, mem_ofPred_eq] at hu; push Not at hu; obtain ⟨i, hi⟩ := hu
      rw [hf_supp u (hi.le.trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le u i)), abs_zero]
  rw [integral_indicator hBox_m, setIntegral_const, smul_eq_mul, hBox_vol] at hle
  exact hle

private lemma zero_mean_mollified_bound {d N : ℕ} (hd : 2 ≤ d) (P : BumpData d)
    {c_div C_zm : ℝ} {N0 : ℕ} (_hCzm : 0 < C_zm) (hZM : ZeroMeanProp d hd c_div C_zm N0)
    (hN0 : N0 ≤ N) {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d) {t0 B1 : ℝ} (ht0 : 1 ≤ t0) (hs0R : 3 * t0 ≤ c_div * R_scale d N)
    (hB1 : 0 ≤ B1) {ψ_sm : Ed d → ℝ} (hsm_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_sm)
    (hsm_supp : ∀ u : Ed d, 3 * t0 ≤ ‖u‖ → ψ_sm u = 0)
    (hsm_bd : ∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k ψ_sm u‖ ≤ B1 * t0 ^ (-(k : ℝ))) :
    let s0 := 3 * t0
    let mass := ∫ u : Ed d, ψ_sm u ∂volume
    |∫ u : Ed d, F_flat d hd N x U u * (ψ_sm u - mass * bumpScale d P s0 u) ∂volume| ≤
      (C_zm * (9 + (2 : ℝ) ^ d * P.M) * (3 : ℝ) ^ ((d : ℝ) - 1 / 80)) * B1 * t0 ^ ((d : ℝ) - 1 / 80) := by
  intro s0 mass
  have ht0_pos : 0 < t0 := by linarith
  have hs0_pos : 0 < s0 := by dsimp [s0]; linarith
  have hmass_bd : |mass| ≤ (6 : ℝ) ^ d * B1 * t0 ^ d := by
    have h0 : ∀ u : Ed d, |ψ_sm u| ≤ B1 := fun u => by
      simpa [norm_iteratedFDeriv_zero, norm_eq_abs] using hsm_bd 0 (by omega) u
    exact (mass_box_bound hs0_pos hsm_cd.continuous hsm_supp h0).trans_eq
      (by dsimp [s0]; rw [show 2 * (3 * t0) = 6 * t0 by ring, mul_pow]; ring)
  let ψ0 : Ed d → ℝ := fun u => ψ_sm u - mass * bumpScale d P s0 u
  have hψ0_supp : ∀ u : Ed d, (∃ i : Fin d, s0 ≤ |u.ofLp i|) → ψ0 u = 0 := by
    rintro u ⟨i, hi⟩
    have hnu : s0 ≤ ‖u‖ := hi.trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le u i)
    dsimp only [ψ0]; rw [hsm_supp u hnu, bumpScale_supp P hs0_pos (u := u) (by linarith), mul_zero, sub_self]
  have hψ0_bd : ∀ k ≤ 2, ∀ u : Ed d,
      ‖iteratedFDeriv ℝ k ψ0 u‖ ≤ ((9 + (2 : ℝ) ^ d * P.M) * B1) * s0 ^ (-(k : ℝ)) := fun k hk u => by
    have hsub : iteratedFDeriv ℝ k ψ0 u =
        iteratedFDeriv ℝ k ψ_sm u - mass • iteratedFDeriv ℝ k (bumpScale d P s0) u := by
      have h1 := iteratedFDeriv_sub_apply (hsm_cd.contDiffAt.of_le (by simp))
        (((contDiff_const (c := mass)).mul (bumpScale_contDiff P s0)).contDiffAt.of_le (by simp)) (x := u) (i := k)
      have h2 : iteratedFDeriv ℝ k (fun z => mass * bumpScale d P s0 z) u =
          mass • iteratedFDeriv ℝ k (bumpScale d P s0) u :=
        iteratedFDeriv_const_smul_apply' (a := mass) (i := k) (x := u) ((bumpScale_contDiff P s0).contDiffAt.of_le (by simp))
      exact h1.trans (by rw [h2])
    rw [hsub]
    have ht1 : ‖iteratedFDeriv ℝ k ψ_sm u‖ ≤ (9 * B1) * s0 ^ (-(k : ℝ)) := by
      have hsc : t0 ^ (-(k : ℝ)) ≤ 9 * s0 ^ (-(k : ℝ)) := by
        dsimp [s0]; rw [Real.mul_rpow (by norm_num) ht0_pos.le, ← mul_assoc]
        have h3k : (1 : ℝ) ≤ 9 * (3 : ℝ) ^ (-(k : ℝ)) := by
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
        nlinarith [Real.rpow_nonneg ht0_pos.le (-(k : ℝ))]
      exact (hsm_bd k hk u).trans (by nlinarith)
    have ht2 : ‖mass • iteratedFDeriv ℝ k (bumpScale d P s0) u‖ ≤ ((2 : ℝ) ^ d * P.M * B1) * s0 ^ (-(k : ℝ)) := by
      rw [norm_smul, norm_eq_abs]
      have hpow : t0 ^ d * s0 ^ (-(d : ℝ) - (k : ℝ)) = (3 : ℝ) ^ (-(d : ℝ)) * s0 ^ (-(k : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hs0_pos, ← mul_assoc]; congr 1
        dsimp [s0]; rw [Real.mul_rpow (by norm_num) ht0_pos.le, ← Real.rpow_natCast t0 d,
          mul_comm ((3 : ℝ) ^ _), ← mul_assoc, ← Real.rpow_add ht0_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      have h63 : (6 : ℝ) ^ d * (3 : ℝ) ^ (-(d : ℝ)) = (2 : ℝ) ^ d := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]; norm_num
      calc |mass| * ‖iteratedFDeriv ℝ k (bumpScale d P s0) u‖
          ≤ ((6 : ℝ) ^ d * B1 * t0 ^ d) * (P.M * s0 ^ (-(d : ℝ) - (k : ℝ))) :=
            mul_le_mul hmass_bd (bumpScale_deriv_bound P hs0_pos hk u) (norm_nonneg _) (by positivity)
        _ = ((6 : ℝ) ^ d * (3 : ℝ) ^ (-(d : ℝ))) * P.M * B1 * s0 ^ (-(k : ℝ)) := by
            rw [show (6 : ℝ) ^ d * B1 * t0 ^ d * (P.M * s0 ^ (-(d : ℝ) - (k : ℝ))) =
              (6 : ℝ) ^ d * P.M * B1 * (t0 ^ d * s0 ^ (-(d : ℝ) - (k : ℝ))) by ring, hpow]; ring
        _ = ((2 : ℝ) ^ d * P.M * B1) * s0 ^ (-(k : ℝ)) := by rw [h63]
    exact ((norm_sub_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
  have hψ0_int : ∫ u : Ed d, ψ0 u ∂volume = 0 := by
    rw [integral_sub (hsm_cd.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_norm_ge hsm_supp))
        (((bumpScale_contDiff P s0).continuous.integrable_of_hasCompactSupport (bumpScale_hasCompactSupport P hs0_pos)).const_mul mass),
      integral_const_mul, bumpScale_integral P hs0_pos, mul_one, sub_self]
  refine (hZM hN0 hx U (by linarith) hs0R (by have := P.hM; positivity)
    (hsm_cd.sub ((contDiff_const (c := mass)).mul (bumpScale_contDiff P s0))) hψ0_supp hψ0_bd hψ0_int).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) ht0_pos.le]; ring

/-- Main theorem of Section 15 (Eq. 20 → Eq. 21): lifts divergence-form potential bounds to
`CapEndpoint.PotentialAvgHyp d` with zero exponent loss (`-1/80`). -/
theorem potential_avg_of_div_bound (d : ℕ) (hd : 2 ≤ d) :
    DivAvgHyp d hd → CapEndpoint.PotentialAvgHyp d := by
  rintro ⟨c_div, C20, N0, hcdiv_pos, hcdiv_le, hC20_pos, hN0_ge2, hDiv⟩
  obtain ⟨C_zm, hCzm_pos, hZM⟩ := flat_zero_mean_bound hd hC20_pos hDiv
  obtain ⟨P⟩ := exists_bumpData d hd
  obtain ⟨C_ea, hCea, hCea_bd⟩ := eaUnit_scale_deriv_bounds d hd
  obtain ⟨C_L1f, hCL1f_pos, hL1f⟩ := F_flat_L1_ball_bound hd
  let r_top : ℝ := c_div / 64
  have hrtop_pos : 0 < r_top := by dsimp [r_top]; positivity
  have hrtop_le : r_top ≤ 1 / 64 := by dsimp [r_top]; linarith
  have h3rt_le : 3 * r_top ≤ c_div := by dsimp [r_top]; linarith
  obtain ⟨C_κ, hCκ_pos, hκ⟩ := kappaFlat_props hd hrtop_pos hrtop_le
  obtain ⟨C_top, hCtop_pos, hAvgTop⟩ := avg_top_bound hd hCzm_pos hrtop_pos hrtop_le h3rt_le hCκ_pos hZM hκ
  let c0 : ℝ := r_top / 16
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hc0_le : c0 ≤ 1 / 16 := by dsimp [c0]; linarith
  let N_min : ℕ := Nat.ceil ((16 / r_top) ^ d) + 2
  let N0' : ℕ := max N0 N_min
  have hN0'_ge2 : 2 ≤ N0' := le_trans (by dsimp [N_min]; omega) (le_max_right _ _)
  let q : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 80)
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C_step : ℝ := C_zm * (2 * (4 : ℝ) ^ (d + 2) * P.M)
  let C_bridge : ℝ := C_zm * ((3 : ℝ) ^ (d + 2) * P.M + C_κ) * (3 : ℝ) ^ (-(1 : ℝ) / 80)
  let C_dyad : ℝ := C_step * (1 / (1 - q)) + C_step + C_bridge + C_top * r_top ^ (1 / 80 : ℝ)
  let C_pb : ℝ := 2 * C_ea ^ 2
  let C_zm0 : ℝ := C_zm * (9 + (2 : ℝ) ^ d * P.M) * (3 : ℝ) ^ ((d : ℝ) - 1 / 80)
  let C_flat : ℝ := (C_L1f * (3 : ℝ) ^ d + C_zm0 + (6 : ℝ) ^ d * C_dyad) * C_pb
  let C21 : ℝ := ρ_sph d * C_flat
  have hCdyad_pos : 0 < C_dyad := by
    have : 0 < 1 - q := by linarith
    have : 0 < r_top ^ (1 / 80 : ℝ) := Real.rpow_pos_of_pos hrtop_pos _
    have : 0 < (3 : ℝ) ^ (-(1 : ℝ) / 80) := Real.rpow_pos_of_pos (by norm_num) _
    have := P.hM; positivity
  have hC21_pos : 0 < C21 := by
    have := ρ_sph_pos d; have := P.hM
    have : 0 < (3 : ℝ) ^ ((d : ℝ) - 1 / 80) := Real.rpow_pos_of_pos (by norm_num) _; positivity
  refine ⟨c0, C21, N0', hc0_pos, hc0_le, hC21_pos, hN0'_ge2,
    fun {N} hN {x} hx z0 {r B} hhr hrc0 hB {ψ} hψ hψ_supp hψ_bd => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans hN0'_ge2 hN
  let R : ℝ := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  have hR_large : 16 / r_top ≤ R := by
    have h1 : (16 / r_top) ^ d ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right N0 N_min) hN))
    rw [← R_scale_pow_d (d := d) (N := N) (by omega) (by omega)] at h1
    exact le_of_pow_le_pow_left₀ (by omega) hR.le h1
  let t0 : ℝ := r * R
  have ht0_ge1 : 1 ≤ t0 := by
    dsimp [t0, R, R_scale]
    have h1 := mul_le_mul_of_nonneg_right hhr (inv_nonneg.mpr (hScale_pos (d := d) (N := N) (by omega)).le)
    rwa [mul_inv_cancel₀ (hScale_pos (d := d) (N := N) (by omega)).ne'] at h1
  have ht0_pos : 0 < t0 := by linarith
  have hStop_ge16 : 16 ≤ r_top * R := by
    have h1 := mul_le_mul_of_nonneg_left hR_large hrtop_pos.le; rwa [mul_div_cancel₀ _ hrtop_pos.ne'] at h1
  let s0 : ℝ := 3 * t0
  have hs0_ge1 : 1 ≤ s0 := by dsimp [s0]; linarith
  have hs0_pos : 0 < s0 := by linarith
  have hs0_le_half : s0 ≤ r_top * R / 2 := by dsimp [s0, t0, c0] at hrc0 ⊢; nlinarith
  obtain ⟨U, hU⟩ := exists_isometry_map (e0 d) z0
  obtain ⟨hψf_cd, hψf_supp, hψf_bd, hpb_eq⟩ :=
    pullback_C2_props hd hN2 hCea hCea_bd x z0 U hU hhr (hrc0.trans hc0_le) hB hψ hψ_supp hψ_bd
  let ψ_flat : Ed d → ℝ :=
    (ball (0 : Ed d) (R / 4)).indicator (fun u => ψ (eaUnit d hd U (R⁻¹ • u)))
  let B1 : ℝ := C_pb * B; have hB1 : 0 ≤ B1 := by positivity
  let δ : ℝ := t0 * t0 ^ (-(1 : ℝ) / 80)
  let ψ_sm : Ed d → ℝ := ψ_flat ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] bumpScale d P δ
  obtain ⟨hsm_cd, hsm_supp, hsm_approx, hsm_bd⟩ := mollify_C2 P ht0_ge1 hB1 hψf_cd hψf_supp hψf_bd
  have hs0_ltR2 : s0 < R / 2 := by dsimp [s0]; nlinarith
  have hflat_int : Integrable (fun u : Ed d => F_flat d hd N x U u * ψ_flat u) volume :=
    integrable_F_flat_mul hd (by omega) x U hs0_ltR2 hψf_cd.continuous
      (fun u hu => hψf_supp u (by dsimp [s0] at hu; linarith))
  have hsm_int : Integrable (fun u : Ed d => F_flat d hd N x U u * ψ_sm u) volume :=
    integrable_F_flat_mul hd (by omega) x U hs0_ltR2 hsm_cd.continuous hsm_supp
  have herr_moll : |∫ u : Ed d, F_flat d hd N x U u * (ψ_flat u - ψ_sm u) ∂volume| ≤
      (C_L1f * (3 : ℝ) ^ d) * B1 * t0 ^ ((d : ℝ) - 1 / 80) := by
    let B3 : Set (Ed d) := closedBall 0 s0
    have hB3_m : MeasurableSet B3 := isClosed_closedBall.measurableSet
    have hdiff_int : Integrable (fun u : Ed d => F_flat d hd N x U u * (ψ_flat u - ψ_sm u)) volume :=
      (hflat_int.sub hsm_int).congr (Eventually.of_forall fun u => by dsimp only [Pi.sub_apply]; ring)
    have hdom_int : Integrable (B3.indicator fun u : Ed d =>
        (B1 * t0 ^ (-(1 : ℝ) / 80)) * |F_flat d hd N x U u|) volume :=
      (integrable_indicator_iff hB3_m).mpr
        ((integrableOn_F_flat hd (by omega) x U hB3_m (closedBall_subset_ball hs0_ltR2)).abs.const_mul _)
    rw [← norm_eq_abs]
    calc _ ≤ ∫ u : Ed d, ‖F_flat d hd N x U u * (ψ_flat u - ψ_sm u)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ u : Ed d, B3.indicator (fun u => (B1 * t0 ^ (-(1 : ℝ) / 80)) * |F_flat d hd N x U u|) u ∂volume :=
          integral_mono hdiff_int.norm hdom_int fun u => by
            by_cases hu : u ∈ B3
            · rw [indicator_of_mem hu, norm_eq_abs, abs_mul, mul_comm |F_flat d hd N x U u|]
              exact mul_le_mul_of_nonneg_right (hsm_approx u) (abs_nonneg _)
            · rw [indicator_of_notMem hu]
              have hgt : s0 < ‖u‖ := by simpa [B3, mem_closedBall, dist_zero_right] using hu
              dsimp only [ψ_flat, ψ_sm, R, t0, s0] at hgt ⊢
              rw [hψf_supp u (by linarith), hsm_supp u hgt.le, sub_self, mul_zero, norm_zero]
      _ = (B1 * t0 ^ (-(1 : ℝ) / 80)) * ∫ u in B3, |F_flat d hd N x U u| ∂volume := by
          rw [integral_indicator hB3_m, integral_const_mul]
      _ ≤ (B1 * t0 ^ (-(1 : ℝ) / 80)) * (C_L1f * s0 ^ d) :=
          mul_le_mul_of_nonneg_left (hL1f hN2 hx U hs0_ge1 (by nlinarith)) (by positivity)
      _ = (C_L1f * (3 : ℝ) ^ d) * B1 * t0 ^ ((d : ℝ) - 1 / 80) := by
          dsimp [s0]; rw [mul_pow, ← Real.rpow_natCast t0 d]
          have hpow : t0 ^ (-(1 : ℝ) / 80) * t0 ^ (d : ℝ) = t0 ^ ((d : ℝ) - 1 / 80) := by
            rw [← Real.rpow_add ht0_pos]; congr 1; ring
          calc _ = (C_L1f * (3 : ℝ) ^ d) * B1 * (t0 ^ (-(1 : ℝ) / 80) * t0 ^ (d : ℝ)) := by ring
            _ = _ := by rw [hpow]
  let mass : ℝ := ∫ u : Ed d, ψ_sm u ∂volume
  have hmass_bd : |mass| ≤ (6 : ℝ) ^ d * B1 * t0 ^ d := by
    have h0 : ∀ u : Ed d, |ψ_sm u| ≤ B1 := fun u => by
      simpa [norm_iteratedFDeriv_zero, norm_eq_abs] using hsm_bd 0 (by omega) u
    exact (mass_box_bound hs0_pos hsm_cd.continuous hsm_supp h0).trans_eq
      (by dsimp [s0]; rw [show 2 * (3 * t0) = 6 * t0 by ring, mul_pow]; ring)
  have hψ0_bound := zero_mean_mollified_bound hd P hCzm_pos hZM hN0 hx U ht0_ge1 (by nlinarith) hB1
    hsm_cd hsm_supp hsm_bd
  have hbump_s0_bound := dyadic_bump_bound hd P hcdiv_le hCzm_pos hrtop_pos h3rt_le hCκ_pos hCtop_pos
    hN0 hN2 hx z0 U hU hs0_ge1 hs0_le_half hZM hκ hAvgTop
  have hI_s0 : Integrable (fun u : Ed d => F_flat d hd N x U u * bumpScale d P s0 u) volume :=
    integrable_F_flat_mul hd (by omega) x U hs0_ltR2 (bumpScale_contDiff P s0).continuous
      (fun u hu => bumpScale_supp P hs0_pos (u := u) (by linarith))
  have hflat_split : ∫ u : Ed d, F_flat d hd N x U u * ψ_flat u ∂volume =
      (∫ u : Ed d, F_flat d hd N x U u * (ψ_flat u - ψ_sm u) ∂volume) +
      (∫ u : Ed d, F_flat d hd N x U u * (ψ_sm u - mass * bumpScale d P s0 u) ∂volume) +
      mass * (∫ u : Ed d, F_flat d hd N x U u * bumpScale d P s0 u ∂volume) := by
    have h1 : ∫ u : Ed d, F_flat d hd N x U u * (ψ_flat u - ψ_sm u) ∂volume =
        (∫ u : Ed d, F_flat d hd N x U u * ψ_flat u ∂volume) -
        (∫ u : Ed d, F_flat d hd N x U u * ψ_sm u ∂volume) := by
      rw [← integral_sub hflat_int hsm_int]; exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    have h2 : ∫ u : Ed d, F_flat d hd N x U u * (ψ_sm u - mass * bumpScale d P s0 u) ∂volume =
        (∫ u : Ed d, F_flat d hd N x U u * ψ_sm u ∂volume) -
        mass * (∫ u : Ed d, F_flat d hd N x U u * bumpScale d P s0 u ∂volume) := by
      rw [← integral_const_mul, ← integral_sub hsm_int (hI_s0.const_mul mass)]
      exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    rw [h1, h2]; ring
  have hmass_term : |mass * ∫ u : Ed d, F_flat d hd N x U u * bumpScale d P s0 u ∂volume| ≤
      ((6 : ℝ) ^ d * C_dyad) * B1 * t0 ^ ((d : ℝ) - 1 / 80) := by
    rw [abs_mul]
    have hs0_le_t0 : s0 ^ (-(1 : ℝ) / 80) ≤ t0 ^ (-(1 : ℝ) / 80) :=
      Real.rpow_le_rpow_of_nonpos ht0_pos (by dsimp [s0]; linarith) (by norm_num)
    have hpow : t0 ^ d * t0 ^ (-(1 : ℝ) / 80) = t0 ^ ((d : ℝ) - 1 / 80) := by
      rw [← Real.rpow_natCast t0 d, ← Real.rpow_add ht0_pos]; congr 1; ring
    calc _ ≤ ((6 : ℝ) ^ d * B1 * t0 ^ d) * (C_dyad * t0 ^ (-(1 : ℝ) / 80)) :=
          mul_le_mul hmass_bd (hbump_s0_bound.trans (mul_le_mul_of_nonneg_left hs0_le_t0 hCdyad_pos.le))
            (abs_nonneg _) (by positivity)
      _ = ((6 : ℝ) ^ d * C_dyad) * B1 * (t0 ^ d * t0 ^ (-(1 : ℝ) / 80)) := by ring
      _ = _ := by rw [hpow]
  have htotal_flat : |∫ u : Ed d, F_flat d hd N x U u * ψ_flat u ∂volume| ≤
      C_flat * B * t0 ^ ((d : ℝ) - 1 / 80) := by
    rw [hflat_split]
    have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc _ ≤ (C_L1f * (3 : ℝ) ^ d) * B1 * t0 ^ ((d : ℝ) - 1 / 80) +
          C_zm0 * B1 * t0 ^ ((d : ℝ) - 1 / 80) +
          ((6 : ℝ) ^ d * C_dyad) * B1 * t0 ^ ((d : ℝ) - 1 / 80) :=
          (htri _ _ _).trans (add_le_add (add_le_add herr_moll hψ0_bound) hmass_term)
      _ = C_flat * B * t0 ^ ((d : ℝ) - 1 / 80) := by dsimp [C_flat, B1]; ring
  rw [hpb_eq, abs_mul, abs_of_pos (div_pos (ρ_sph_pos d) hR)]
  calc _ ≤ (ρ_sph d / R) * (C_flat * B * t0 ^ ((d : ℝ) - 1 / 80)) :=
        mul_le_mul_of_nonneg_left htotal_flat (by have := ρ_sph_pos d; positivity)
    _ = C21 * B * (N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d * (r / hScale d N) ^ (-(1 : ℝ) / 80) := by
        have ht0_eq : t0 = r / hScale d N := by dsimp [t0, R, R_scale]; rw [div_eq_mul_inv]
        have ht0_pow : t0 ^ ((d : ℝ) - 1 / 80) = (r ^ d * R ^ d) * (r / hScale d N) ^ (-(1 : ℝ) / 80) := by
          rw [show (d : ℝ) - 1 / 80 = (d : ℝ) + -(1 : ℝ) / 80 by ring, Real.rpow_add ht0_pos,
            Real.rpow_natCast, ← ht0_eq]; dsimp [t0]; rw [mul_pow]
        have hR_div : R ^ d / R = (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          rw [← R_scale_pow_sub_one hd (by omega),
            show R ^ d = R ^ (d - 1) * R by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
            mul_div_cancel_right₀ _ hR.ne']
        rw [ht0_pow]; dsimp [C21]
        calc _ = (ρ_sph d * C_flat) * B * (R ^ d / R) * r ^ d * (r / hScale d N) ^ (-(1 : ℝ) / 80) := by
              field_simp [hR.ne']
          _ = _ := by rw [hR_div]

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialAvgLift
