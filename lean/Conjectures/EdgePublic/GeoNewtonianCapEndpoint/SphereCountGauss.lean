import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv (exists_smooth_step)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss

/-! ### Section 1: Product Rule for `C^2` Functions and Global Sphere Smooth Count Bound -/

private lemma norm_fderiv_fderiv_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (f : E₁ → E₂) (x : E₁) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]

private lemma iteratedFDeriv_const_sub_two {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ} {c : ℝ} {x : E'} (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 (fun u => c - f u) x = -iteratedFDeriv ℝ 2 f x := by
  have h1 := iteratedFDeriv_sub_apply (f := fun _ : E' => c) (g := f) (x := x) (i := 2)
    contDiffAt_const hf
  have h0 : iteratedFDeriv ℝ 2 (fun _ : E' => c) x = 0 := by rw [iteratedFDeriv_succ_const]; rfl
  change iteratedFDeriv ℝ 2 ((fun _ : E' => c) - f) x = -iteratedFDeriv ℝ 2 f x
  rw [h1, h0, zero_sub]

private lemma iteratedFDeriv_sub_two {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f g : E' → ℝ} {x : E'} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedFDeriv ℝ 2 (fun u => f u - g u) x = iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x := by
  change iteratedFDeriv ℝ 2 (f - g) x = iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x
  exact iteratedFDeriv_sub_apply hf hg

private lemma fderiv_const_sub {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ} {c : ℝ} {x : E'} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun u => c - f u) x = -fderiv ℝ f x := by
  have h1 := ((hasFDerivAt_const c x).sub hf.hasFDerivAt).fderiv
  change fderiv ℝ ((fun _ : E' => c) - f) x = -fderiv ℝ f x
  rw [h1, zero_sub]

/-- `C^2` product bound on `E d` (for `k = 0, 1, 2`). -/
lemma norm_iteratedFDeriv_mul_le_two {d : ℕ} {f g : E d → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {Bf Bg r : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hr : 0 < r)
    (hf0 : ∀ y : E d, |f y| ≤ Bf)
    (hf1 : ∀ y : E d, ‖fderiv ℝ f y‖ ≤ Bf * r⁻¹)
    (hf2 : ∀ y : E d, ‖iteratedFDeriv ℝ 2 f y‖ ≤ Bf * r ^ (-2 : ℝ))
    (hg0 : ∀ y : E d, |g y| ≤ Bg)
    (hg1 : ∀ y : E d, ‖fderiv ℝ g y‖ ≤ Bg * r⁻¹)
    (hg2 : ∀ y : E d, ‖iteratedFDeriv ℝ 2 g y‖ ≤ Bg * r ^ (-2 : ℝ)) :
    (∀ y : E d, |f y * g y| ≤ 4 * (Bf * Bg)) ∧
    (∀ y : E d, ‖fderiv ℝ (fun u => f u * g u) y‖ ≤ (4 * (Bf * Bg)) * r⁻¹) ∧
    (∀ y : E d, ‖iteratedFDeriv ℝ 2 (fun u => f u * g u) y‖ ≤ (4 * (Bf * Bg)) * r ^ (-2 : ℝ)) := by
  have hr2_eq : r⁻¹ * r⁻¹ = r ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast, sq, mul_inv]
  have hmul_le : ∀ (k : ℕ) (hk : k ≤ 2) (y : E d),
      ‖iteratedFDeriv ℝ k (fun u => f u * g u) y‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (k - i) g y‖ := by
    intro k hk y
    simpa [smul_eq_mul] using norm_iteratedFDeriv_smul_le hf hg y (by exact_mod_cast hk)
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [abs_mul]
    calc |f y| * |g y| ≤ Bf * Bg := mul_le_mul (hf0 y) (hg0 y) (abs_nonneg _) hBf
      _ ≤ 4 * (Bf * Bg) := by nlinarith [mul_nonneg hBf hBg]
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    refine (hmul_le 1 (by omega) y).trans ?_
    have hsum1 : (∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
        ‖iteratedFDeriv ℝ (1 - i) g y‖) =
        |f y| * ‖fderiv ℝ g y‖ + ‖fderiv ℝ f y‖ * |g y| := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
        Nat.sub_zero, Nat.sub_self, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
        norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
      simp only [Nat.cast_one, one_mul, Real.norm_eq_abs]
    rw [hsum1]
    have h1 : |f y| * ‖fderiv ℝ g y‖ ≤ Bf * (Bg * r⁻¹) := mul_le_mul (hf0 y) (hg1 y) (norm_nonneg _) hBf
    have h2 : ‖fderiv ℝ f y‖ * |g y| ≤ (Bf * r⁻¹) * Bg := mul_le_mul (hf1 y) (hg0 y) (abs_nonneg _) (by positivity)
    linarith [mul_nonneg (mul_nonneg hBf hBg) (inv_nonneg.mpr hr.le)]
  · refine (hmul_le 2 le_rfl y).trans ?_
    have hsum2 : (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
        ‖iteratedFDeriv ℝ (2 - i) g y‖) =
        |f y| * ‖iteratedFDeriv ℝ 2 g y‖ + 2 * ‖fderiv ℝ f y‖ * ‖fderiv ℝ g y‖ +
          ‖iteratedFDeriv ℝ 2 f y‖ * |g y| := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.choose_zero_right, Nat.choose_self, show (2 : ℕ).choose 1 = 2 by rfl,
        Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
        norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
      simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, Real.norm_eq_abs]
    rw [hsum2]
    have h02 : |f y| * ‖iteratedFDeriv ℝ 2 g y‖ ≤ Bf * (Bg * r ^ (-2 : ℝ)) :=
      mul_le_mul (hf0 y) (hg2 y) (norm_nonneg _) hBf
    have h11 : ‖fderiv ℝ f y‖ * ‖fderiv ℝ g y‖ ≤ (Bf * Bg) * r ^ (-2 : ℝ) := by
      calc ‖fderiv ℝ f y‖ * ‖fderiv ℝ g y‖ ≤ (Bf * r⁻¹) * (Bg * r⁻¹) :=
            mul_le_mul (hf1 y) (hg1 y) (norm_nonneg _) (by positivity)
        _ = (Bf * Bg) * (r⁻¹ * r⁻¹) := by ring
        _ = (Bf * Bg) * r ^ (-2 : ℝ) := by rw [hr2_eq]
    have h20 : ‖iteratedFDeriv ℝ 2 f y‖ * |g y| ≤ (Bf * r ^ (-2 : ℝ)) * Bg :=
      mul_le_mul (hf2 y) (hg0 y) (abs_nonneg _) (by positivity)
    linarith

private lemma smooth_step_deriv_bounds :
    ∃ (θ : ℝ → ℝ) (Mθ1 Mθ2 : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (∀ t ≤ 0, θ t = 0) ∧ (∀ t ≥ 1, θ t = 1) ∧
      0 < Mθ1 ∧ 0 < Mθ2 ∧
      ContDiff ℝ (⊤ : ℕ∞) (deriv θ) ∧
      (∀ t : ℝ, |deriv θ t| ≤ Mθ1) ∧
      (∀ t : ℝ, |deriv (deriv θ) t| ≤ Mθ2) := by
  obtain ⟨θ, hθ_cd, hθ_01, hθ_0, hθ_1⟩ := exists_smooth_step
  have hθ1_eq : deriv θ = fun t => fderiv ℝ θ t 1 := funext fun t => by
    rw [fderiv_eq_smul_deriv, one_smul]
  have hθ1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv θ) := by
    rw [hθ1_eq]; exact (hθ_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hθ1_c : Continuous (deriv θ) := hθ1_cd.continuous
  have hθ2_c : Continuous (deriv (deriv θ)) := hθ1_cd.continuous_deriv (by simp)
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hθ1_c.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hθ2_c.continuousOn
  let Mθ1 : ℝ := max M1 1
  let Mθ2 : ℝ := max M2 1
  have hMθ1_pos : 0 < Mθ1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMθ2_pos : 0 < Mθ2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd1_bd : ∀ t : ℝ, |deriv θ t| ≤ Mθ1 := fun t => by
    by_cases h0 : t < 0
    · have hev : θ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := Filter.eventually_of_mem (Iio_mem_nhds h0) fun u hu => hθ_0 u (le_of_lt hu)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMθ1_pos.le
    · by_cases h1 : 1 < t
      · have hev : θ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := Filter.eventually_of_mem (Ioi_mem_nhds h1) fun u hu => hθ_1 u (le_of_lt hu)
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMθ1_pos.le
      · push Not at h0 h1
        have hb := hM1 t ⟨h0, h1⟩
        rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
  have hd2_bd : ∀ t : ℝ, |deriv (deriv θ) t| ≤ Mθ2 := fun t => by
    have hd1_zero_l : ∀ u < 0, deriv θ u = 0 := fun u hu => by
      have hev : θ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := Filter.eventually_of_mem (Iio_mem_nhds hu) fun s hs => hθ_0 s (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    have hd1_zero_r : ∀ u, 1 < u → deriv θ u = 0 := fun u hu => by
      have hev : θ =ᶠ[𝓝 u] fun _ => (1 : ℝ) := Filter.eventually_of_mem (Ioi_mem_nhds hu) fun s hs => hθ_1 s (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    by_cases h0 : t < 0
    · have hev : deriv θ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := Filter.eventually_of_mem (Iio_mem_nhds h0) fun u hu => hd1_zero_l u hu
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMθ2_pos.le
    · by_cases h1 : 1 < t
      · have hev : deriv θ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := Filter.eventually_of_mem (Ioi_mem_nhds h1) fun u hu => hd1_zero_r u hu
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMθ2_pos.le
      · push Not at h0 h1
        have hb := hM2 t ⟨h0, h1⟩
        rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
  exact ⟨θ, Mθ1, Mθ2, hθ_cd, hθ_01, hθ_0, hθ_1, hMθ1_pos, hMθ2_pos, hθ1_cd, hd1_bd, hd2_bd⟩

private lemma radial_step_d2_bound {d : ℕ} {θ : ℝ → ℝ} {Mθ1 Mθ2 : ℝ}
    (hMθ1_pos : 0 < Mθ1) (hMθ2_pos : 0 < Mθ2)
    (hθ1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv θ))
    (hd1_bd : ∀ t : ℝ, |deriv θ t| ≤ Mθ1)
    (hd2_bd : ∀ t : ℝ, |deriv (deriv θ) t| ≤ Mθ2)
    (z : E d) {r : ℝ} (hr : 0 < r)
    (q : E d → ℝ) (ρ : E d → ℝ)
    (hq_cd : ContDiff ℝ (⊤ : ℕ∞) q)
    (hq_fd : ∀ y : E d, fderiv ℝ q y = (2 / (3 * r ^ 2)) • innerSL ℝ (y - z))
    (hρ_fd : ∀ y : E d, fderiv ℝ ρ y = (deriv θ (q y) * (2 / (3 * r ^ 2))) • innerSL ℝ (y - z))
    (hρ_1 : ∀ y : E d, 2 * r ≤ ‖y - z‖ → ρ y = 1) :
    ∀ y : E d, ‖iteratedFDeriv ℝ 2 ρ y‖ ≤ (4 * Mθ2 + 4 * Mθ1 + 1) * r ^ (-2 : ℝ) := by
  let C_rc : ℝ := 4 * Mθ2 + 4 * Mθ1 + 1
  intro y
  by_cases hy2 : 2 * r < ‖y - z‖
  · have hev : ρ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {x : E d | 2 * r < ‖x - z‖} := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      exact Filter.eventually_of_mem (hopen.mem_nhds hy2) fun x hx => hρ_1 x (le_of_lt hx)
    rw [(EventuallyEq.iteratedFDeriv ℝ hev 2).eq_of_nhds]
    have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (1 : ℝ)) y = 0 := by
      rw [iteratedFDeriv_succ_const]; rfl
    rw [h0, norm_zero]; positivity
  · push Not at hy2
    rw [← norm_fderiv_fderiv_eq]
    let α : E d → ℝ := fun x => deriv θ (q x) * (2 / (3 * r ^ 2))
    let β : E d → (E d →L[ℝ] ℝ) := fun x => innerSL ℝ (x - z)
    have hfun : fderiv ℝ ρ = fun x => α x • β x := funext hρ_fd
    rw [hfun]
    have hα_d : HasFDerivAt α ((deriv (deriv θ) (q y) * (2 / (3 * r ^ 2))) • fderiv ℝ q y) y := by
      have hθd1 : HasDerivAt (deriv θ) (deriv (deriv θ) (q y)) (q y) :=
        (hθ1_cd.differentiable (by simp) (q y)).hasDerivAt
      have hqd : HasFDerivAt q (fderiv ℝ q y) y := (hq_cd.differentiable (by simp) y).hasFDerivAt
      have hcomp := (hθd1.comp_hasFDerivAt y hqd).mul_const (2 / (3 * r ^ 2))
      refine hcomp.congr_fderiv ?_
      ext h; simp only [smul_apply, smul_eq_mul]; ring
    have hβ_d : HasFDerivAt β (innerSL ℝ (E := E d)) y := by
      have hid : HasFDerivAt (fun x : E d => x - z) (ContinuousLinearMap.id ℝ (E d)) y :=
        (hasFDerivAt_id y).sub_const z
      exact ((innerSL ℝ (E := E d)).hasFDerivAt.comp y hid).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hprod_d := hα_d.smul hβ_d
    change ‖fderiv ℝ (α • β) y‖ ≤ C_rc * r ^ (-2 : ℝ)
    rw [hprod_d.fderiv]
    have hnorm_in : ‖innerSL ℝ (E := E d)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change |inner ℝ u v| ≤ 1 * ‖u‖ * ‖v‖; rw [one_mul]; exact abs_real_inner_le_norm u v
    have hnorm_βy : ‖β y‖ ≤ 2 * r := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_).trans hy2
      change |inner ℝ (y - z) h| ≤ ‖y - z‖ * ‖h‖
      exact abs_real_inner_le_norm _ _
    have hnorm_fq : ‖fderiv ℝ q y‖ ≤ 4 / (3 * r) := by
      rw [hq_fd y, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (2 / (3 * r ^ 2)) * ‖innerSL ℝ (y - z)‖ ≤ (2 / (3 * r ^ 2)) * (2 * r) :=
            mul_le_mul_of_nonneg_left hnorm_βy (by positivity)
        _ = 4 / (3 * r) := by field_simp [hr.ne']; ring
    have hr2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
    have hterm1 : ‖α y • innerSL ℝ (E := E d)‖ ≤ (2 / 3) * Mθ1 * r ^ (-2 : ℝ) := by
      have hα_bd : |α y| ≤ (2 / 3) * Mθ1 * r ^ (-2 : ℝ) := by
        dsimp only [α]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (3 * r ^ 2))]
        calc |deriv θ (q y)| * (2 / (3 * r ^ 2))
            ≤ Mθ1 * (2 / (3 * r ^ 2)) := mul_le_mul_of_nonneg_right (hd1_bd (q y)) (by positivity)
          _ = (2 / 3) * Mθ1 * r ^ (-2 : ℝ) := by rw [hr2]; field_simp [hr.ne']
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change |α y * inner ℝ u v| ≤ _
      rw [abs_mul]
      calc |α y| * |inner ℝ u v|
          ≤ ((2 / 3) * Mθ1 * r ^ (-2 : ℝ)) * (‖u‖ * ‖v‖) :=
            mul_le_mul hα_bd (abs_real_inner_le_norm u v) (abs_nonneg _) (by positivity)
        _ = (2 / 3) * Mθ1 * r ^ (-2 : ℝ) * ‖u‖ * ‖v‖ := by ring
    have hterm2 : ‖(((deriv (deriv θ) (q y) * (2 / (3 * r ^ 2))) • fderiv ℝ q y)).smulRight (β y)‖ ≤
        (16 / 9) * Mθ2 * r ^ (-2 : ℝ) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 2 / (3 * r ^ 2))]
      calc |deriv (deriv θ) (q y)| * (2 / (3 * r ^ 2)) * ‖fderiv ℝ q y‖ * ‖β y‖
          ≤ Mθ2 * (2 / (3 * r ^ 2)) * (4 / (3 * r)) * (2 * r) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hd2_bd (q y)) (by positivity))
              hnorm_fq (norm_nonneg _) (by positivity)) hnorm_βy (norm_nonneg _) (by positivity)
        _ = (16 / 9) * Mθ2 * r ^ (-2 : ℝ) := by rw [hr2]; field_simp [hr.ne']; ring
    have htri := norm_add_le (α y • innerSL ℝ (E := E d))
      ((((deriv (deriv θ) (q y) * (2 / (3 * r ^ 2))) • fderiv ℝ q y)).smulRight (β y))
    have hr2_nn : 0 ≤ r ^ (-2 : ℝ) := Real.rpow_nonneg hr.le _
    calc ‖α y • innerSL ℝ (E := E d) + _‖
        ≤ (2 / 3) * Mθ1 * r ^ (-2 : ℝ) + (16 / 9) * Mθ2 * r ^ (-2 : ℝ) := htri.trans (add_le_add hterm1 hterm2)
      _ = ((2 / 3) * Mθ1 + (16 / 9) * Mθ2) * r ^ (-2 : ℝ) := by ring
      _ ≤ C_rc * r ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right (by dsimp [C_rc]; linarith) hr2_nn

/-- Uniform `C^2` bounds for a radial smooth cutoff `y ↦ 1 - θ((‖y - z‖^2 - r^2) / (3 * r^2))`
(or `θ(...)`), scaling as `C_rc * r ^ (-k)` for `k = 0, 1, 2`. -/
lemma radial_step_deriv_bounds (d : ℕ) :
    ∃ (θ : ℝ → ℝ) (C_rc : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (∀ t ≤ 0, θ t = 0) ∧ (∀ t ≥ 1, θ t = 1) ∧ 0 < C_rc ∧
      ∀ (z : E d) {r : ℝ}, 0 < r →
        let ρ : E d → ℝ := fun y => θ ((inner ℝ (y - z) (y - z) - r ^ 2) / (3 * r ^ 2))
        ContDiff ℝ (⊤ : ℕ∞) ρ ∧
        (∀ y : E d, 0 ≤ ρ y ∧ ρ y ≤ 1) ∧
        (∀ y : E d, ‖y - z‖ ≤ r → ρ y = 0) ∧
        (∀ y : E d, 2 * r ≤ ‖y - z‖ → ρ y = 1) ∧
        (∀ y : E d, ‖fderiv ℝ ρ y‖ ≤ C_rc * r⁻¹) ∧
        (∀ y : E d, ‖iteratedFDeriv ℝ 2 ρ y‖ ≤ C_rc * r ^ (-2 : ℝ)) := by
  obtain ⟨θ, Mθ1, Mθ2, hθ_cd, hθ_01, hθ_0, hθ_1, hMθ1_pos, hMθ2_pos, hθ1_cd, hd1_bd, hd2_bd⟩ :=
    smooth_step_deriv_bounds
  let C_rc : ℝ := 4 * Mθ2 + 4 * Mθ1 + 1
  refine ⟨θ, C_rc, hθ_cd, hθ_01, hθ_0, hθ_1, by positivity, fun z {r} hr => ?_⟩
  dsimp only
  let q : E d → ℝ := fun y => (inner ℝ (y - z) (y - z) - r ^ 2) / (3 * r ^ 2)
  let ρ : E d → ℝ := fun y => θ (q y)
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    (((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := hθ_cd.comp hq_cd
  have hq_fd : ∀ y : E d, fderiv ℝ q y = (2 / (3 * r ^ 2)) • innerSL ℝ (y - z) := fun y => by
    have h1 : HasFDerivAt (fun x : E d => inner ℝ (x - z) (x - z)) ((2 : ℝ) • innerSL ℝ (y - z)) y := by
      have hid : HasFDerivAt (fun x : E d => x - z) (ContinuousLinearMap.id ℝ (E d)) y :=
        (hasFDerivAt_id y).sub_const z
      refine (hid.inner ℝ hid).congr_fderiv ?_
      ext h
      have hcomm : inner ℝ h (y - z) = inner ℝ (y - z) h := real_inner_comm (y - z) h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        fderivInnerCLM_apply, smul_apply, smul_eq_mul]
      change inner ℝ (y - z) h + inner ℝ h (y - z) = 2 * inner ℝ (y - z) h
      linarith
    have h2 : HasFDerivAt q ((3 * r ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (y - z))) y := by
      have hq_eq : q = fun x => (3 * r ^ 2)⁻¹ * (inner ℝ (x - z) (x - z) - r ^ 2) :=
        funext fun x => by dsimp only [q]; ring
      rw [hq_eq]
      exact (h1.sub_const (r ^ 2)).const_mul (3 * r ^ 2)⁻¹
    rw [h2.fderiv, smul_smul]; congr 1; ring
  have hρ_fd : ∀ y : E d, fderiv ℝ ρ y = (deriv θ (q y) * (2 / (3 * r ^ 2))) • innerSL ℝ (y - z) := fun y => by
    have h1 : HasFDerivAt ρ ((deriv θ (q y)) • fderiv ℝ q y) y := by
      have hθd : HasDerivAt θ (deriv θ (q y)) (q y) := (hθ_cd.differentiable (by simp) (q y)).hasDerivAt
      have hqd : HasFDerivAt q (fderiv ℝ q y) y := (hq_cd.differentiable (by simp) y).hasFDerivAt
      refine (hθd.comp_hasFDerivAt y hqd).congr_fderiv ?_
      ext h; simp only [smul_apply, smul_eq_mul]
    rw [h1.fderiv, hq_fd y, smul_smul]
  have hρ_0 : ∀ y : E d, ‖y - z‖ ≤ r → ρ y = 0 := fun y hy => by
    refine hθ_0 (q y) (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg (y - z)]
  have hρ_1 : ∀ y : E d, 2 * r ≤ ‖y - z‖ → ρ y = 1 := fun y hy => by
    refine hθ_1 (q y) ?_
    change 1 ≤ (inner ℝ (y - z) (y - z) - r ^ 2) / (3 * r ^ 2)
    rw [le_div_iff₀ (by positivity), real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (y - z)]
  have hfd_bd : ∀ y : E d, ‖fderiv ℝ ρ y‖ ≤ C_rc * r⁻¹ := fun y => by
    by_cases hy2 : 2 * r < ‖y - z‖
    · have hev : ρ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        have hopen : IsOpen {x : E d | 2 * r < ‖x - z‖} := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        exact Filter.eventually_of_mem (hopen.mem_nhds hy2) fun x hx => hρ_1 x (le_of_lt hx)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
    · push Not at hy2
      rw [hρ_fd y, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / (3 * r ^ 2))]
      have hin : ‖innerSL ℝ (y - z)‖ ≤ ‖y - z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
        change |inner ℝ (y - z) h| ≤ ‖y - z‖ * ‖h‖; exact abs_real_inner_le_norm _ _
      calc |deriv θ (q y)| * (2 / (3 * r ^ 2)) * ‖innerSL ℝ (y - z)‖
          ≤ Mθ1 * (2 / (3 * r ^ 2)) * (2 * r) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hd1_bd (q y)) (by positivity)) (hin.trans hy2) (norm_nonneg _) (by positivity)
        _ = (4 / 3) * Mθ1 * r⁻¹ := by field_simp [hr.ne']; ring
        _ ≤ C_rc * r⁻¹ := mul_le_mul_of_nonneg_right (by dsimp [C_rc]; linarith) (inv_nonneg.mpr hr.le)
  have hd2_ρ_bd : ∀ y : E d, ‖iteratedFDeriv ℝ 2 ρ y‖ ≤ C_rc * r ^ (-2 : ℝ) :=
    radial_step_d2_bound hMθ1_pos hMθ2_pos hθ1_cd hd1_bd hd2_bd z hr q ρ hq_cd hq_fd hρ_fd hρ_1
  exact ⟨hρ_cd, fun y => hθ_01 (q y), hρ_0, hρ_1, hfd_bd, hd2_ρ_bd⟩

/-- Global sphere smooth count bound via a fixed finite partition of unity on `S^d`. -/
theorem sphere_global_count_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_glob > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ {B : ℝ}, 0 ≤ B → ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
        (∀ y : E d, |F y| ≤ B) →
        (∀ y : E d, ‖fderiv ℝ F y‖ ≤ B) →
        (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ B) →
        |(∑ j : Fin N, F (x j).1) - (N : ℝ) * ∫ η : Sphere d, F η.1 ∂(σ d)| ≤
          C_glob * B * (R_scale d N) ^ (d - 1) := by
  obtain ⟨C12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨θ, C_rc, hθ_cd, hθ_01, hθ_0, hθ_1, hCrc_pos, hrad⟩ := radial_step_deriv_bounds d
  -- Compact cover of `Metric.sphere (0 : E d) 1` by open balls of radius `1 / 8`
  have hcomp : IsCompact (Metric.sphere (0 : E d) 1) := isCompact_sphere (0 : E d) 1
  have hcov : Metric.sphere (0 : E d) 1 ⊆ ⋃ z ∈ Metric.sphere (0 : E d) 1, Metric.ball z (1 / 8) :=
    fun z hz => mem_biUnion hz (Metric.mem_ball_self (by norm_num))
  obtain ⟨s_cov_set, hs_sub, hs_fin, hs_cov⟩ := hcomp.elim_finite_subcover_image
    (fun z _ => Metric.isOpen_ball) hcov
  let s_cov : Finset (E d) := hs_fin.toFinset
  -- Smooth bumps `ψ z y = 1 - θ((‖y - z‖^2 - (1/8)^2) / (3 * (1/8)^2))`
  let ψ : E d → E d → ℝ := fun z y => 1 - θ ((inner ℝ (y - z) (y - z) - (1 / 8 : ℝ) ^ 2) / (3 * (1 / 8 : ℝ) ^ 2))
  let S : E d → ℝ := fun y => ∑ z ∈ s_cov, ψ z y
  let D : E d → ℝ := fun y => S y + θ (2 - 4 * S y)
  let φ : E d → E d → ℝ := fun z y => ψ z y / D y
  have hψ_props : ∀ z : E d, ContDiff ℝ (⊤ : ℕ∞) (ψ z) ∧ (∀ y, 0 ≤ ψ z y ∧ ψ z y ≤ 1) ∧
      (∀ y, ‖y - z‖ ≤ 1 / 8 → ψ z y = 1) ∧ (∀ y, 1 / 4 ≤ ‖y - z‖ → ψ z y = 0) := fun z => by
    obtain ⟨hcd, h01, h0, h1, _, _⟩ := hrad z (r := 1 / 8) (by norm_num)
    dsimp only at hcd h01 h0 h1
    refine ⟨contDiff_const.sub hcd, fun y => by
        dsimp only [ψ]; have hy := h01 y; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩,
      fun y hy => by dsimp only [ψ]; rw [h0 y hy, sub_zero],
      fun y hy => by dsimp only [ψ]; rw [h1 y (by linarith), sub_self]⟩
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := ContDiff.sum fun z _ => (hψ_props z).1
  have hD_cd : ContDiff ℝ (⊤ : ℕ∞) D := hS_cd.add (hθ_cd.comp (contDiff_const.sub (contDiff_const.mul hS_cd)))
  have hD_ge : ∀ y : E d, (1 / 4 : ℝ) ≤ D y := fun y => by
    have hS_nn : 0 ≤ S y := Finset.sum_nonneg fun z _ => ((hψ_props z).2.1 y).1
    have hθ_nn : 0 ≤ θ (2 - 4 * S y) := (hθ_01 _).1
    by_cases hS : S y ≤ 1 / 4
    · have h1 : θ (2 - 4 * S y) = 1 := hθ_1 _ (by linarith)
      dsimp [D]; linarith
    · push Not at hS; dsimp [D]; linarith
  have hS_sph : ∀ ζ : Sphere d, 1 ≤ S ζ.1 := fun ζ => by
    have hmem : ζ.1 ∈ ⋃ z ∈ s_cov_set, Metric.ball z (1 / 8) :=
      hs_cov (by rw [mem_sphere_zero_iff_norm]; exact norm_sphere_val ζ)
    rw [mem_iUnion₂] at hmem
    obtain ⟨z0, hz0_set, hball⟩ := hmem
    have hz0 : z0 ∈ s_cov := hs_fin.mem_toFinset.mpr hz0_set
    have h1 : ψ z0 ζ.1 = 1 := (hψ_props z0).2.2.1 ζ.1 (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hball).le)
    calc (1 : ℝ) = ψ z0 ζ.1 := h1.symm
      _ ≤ ∑ z ∈ s_cov, ψ z ζ.1 := Finset.single_le_sum (fun z _ => ((hψ_props z).2.1 ζ.1).1) hz0
  have hφ_sum : ∀ ζ : Sphere d, ∑ z ∈ s_cov, φ z ζ.1 = 1 := fun ζ => by
    have hS1 := hS_sph ζ
    have hD_eq : D ζ.1 = S ζ.1 := by dsimp [D]; rw [hθ_0 _ (by linarith), add_zero]
    simp only [φ, hD_eq, ← Finset.sum_div]
    exact div_self (by linarith)
  have hφ_cd : ∀ z : E d, ContDiff ℝ 2 (φ z) := fun z =>
    ((hψ_props z).1.div hD_cd fun y => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (hD_ge y)).ne').of_le (by simp)
  -- Uniform `C^2` bound `M_φ` on every `φ z` (`z ∈ s_cov`) using compact support in `closedBall z (1 / 4)`
  have hex_M : ∀ z : E d, ∃ Mz > 0, (∀ y, |φ z y| ≤ Mz) ∧ (∀ y, ‖fderiv ℝ (φ z) y‖ ≤ Mz) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 (φ z) y‖ ≤ Mz) := fun z => by
    have hcd := hφ_cd z
    obtain ⟨b0, hb0⟩ := (isCompact_closedBall z (1 / 2)).exists_bound_of_continuousOn hcd.continuous.continuousOn
    obtain ⟨b1, hb1⟩ := (isCompact_closedBall z (1 / 2)).exists_bound_of_continuousOn
      (hcd.continuous_fderiv (by norm_num)).continuousOn
    obtain ⟨b2, hb2⟩ := (isCompact_closedBall z (1 / 2)).exists_bound_of_continuousOn
      (hcd.continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousOn
    let Mz : ℝ := max 1 (max b0 (max b1 b2))
    have hMz_pos : 0 < Mz := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hev_zero : ∀ y : E d, 1 / 2 < ‖y - z‖ → φ z =ᶠ[𝓝 y] 0 := fun y hy => by
      have hopen : IsOpen {x : E d | 1 / 4 < ‖x - z‖} := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      exact Filter.eventually_of_mem (hopen.mem_nhds (show 1 / 4 < ‖y - z‖ by linarith)) fun x hx => by
        dsimp [φ]; rw [(hψ_props z).2.2.2 x (le_of_lt hx), zero_div]
    refine ⟨Mz, hMz_pos, fun y => ?_, fun y => ?_, fun y => ?_⟩
    · by_cases hy : ‖y - z‖ ≤ 1 / 2
      · have h := hb0 y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
        rw [Real.norm_eq_abs] at h; exact h.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · push Not at hy; rw [(hev_zero y hy).eq_of_nhds, Pi.zero_apply, abs_zero]; exact hMz_pos.le
    · by_cases hy : ‖y - z‖ ≤ 1 / 2
      · exact (hb1 y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)).trans
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · push Not at hy
        rw [(hev_zero y hy).fderiv_eq, show (0 : E d → ℝ) = fun _ => (0 : ℝ) from rfl, fderiv_const_apply,
          norm_zero]
        exact hMz_pos.le
    · by_cases hy : ‖y - z‖ ≤ 1 / 2
      · exact (hb2 y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)).trans
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · push Not at hy
        rw [(EventuallyEq.iteratedFDeriv ℝ (hev_zero y hy) 2).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ 2 (0 : E d → ℝ) y = 0 := by
          rw [show (0 : E d → ℝ) = fun _ => (0 : ℝ) from rfl, iteratedFDeriv_succ_const]; rfl
        rw [h0, norm_zero]; exact hMz_pos.le
  choose Mz hMz_pos hMz_bd using hex_M
  let M_all : ℝ := 1 + ∑ z ∈ s_cov, Mz z
  have hM_all_pos : 0 < M_all := by
    have : 0 ≤ ∑ z ∈ s_cov, Mz z := Finset.sum_nonneg fun z _ => (hMz_pos z).le
    linarith
  let C_glob : ℝ := (s_cov.card : ℝ) * C12 * (4 * (16 * M_all)) * (2 : ℝ) ^ (d - 1) + 1
  refine ⟨C_glob, by positivity, fun {N} hN {x} hx {B} hB {F} hF hF0 hF1 hF2 => ?_⟩
  have hR_ge1 : 1 ≤ R_scale d N := R_scale_ge_one (by omega)
  have hsplit : (∑ j : Fin N, F (x j).1) - (N : ℝ) * ∫ η : Sphere d, F η.1 ∂(σ d) =
      ∑ z ∈ s_cov, ((∑ j : Fin N, φ z (x j).1 * F (x j).1) -
        (N : ℝ) * ∫ η : Sphere d, φ z η.1 * F η.1 ∂(σ d)) := by
    have hsum1 : ∑ j : Fin N, F (x j).1 = ∑ z ∈ s_cov, ∑ j : Fin N, φ z (x j).1 * F (x j).1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hφ_sum (x j), one_mul]
    have hsum2 : ∫ η : Sphere d, F η.1 ∂(σ d) = ∑ z ∈ s_cov, ∫ η : Sphere d, φ z η.1 * F η.1 ∂(σ d) := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Eventually.of_forall fun η => ?_)
        dsimp only; rw [← Finset.sum_mul, hφ_sum η, one_mul]
      · intro z _
        exact (((hφ_cd z).continuous.mul hF.continuous).comp continuous_subtype_val).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hsum1, hsum2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ z ∈ s_cov,
      |(∑ j : Fin N, φ z (x j).1 * F (x j).1) - (N : ℝ) * ∫ η : Sphere d, φ z η.1 * F η.1 ∂(σ d)| ≤
        C12 * (4 * (16 * M_all) * B) * (2 * R_scale d N) ^ (d - 1) := fun z hz => by
    have hz_sph : ‖z‖ = 1 := by
      have := hs_sub (hs_fin.mem_toFinset.mp hz); rwa [mem_sphere_zero_iff_norm] at this
    let z0 : Sphere d := ⟨z, by rw [mem_sphere_zero_iff_norm]; exact hz_sph⟩
    have hMz_le : Mz z ≤ M_all := by
      have h1 : Mz z ≤ ∑ w ∈ s_cov, Mz w := Finset.single_le_sum (fun w _ => (hMz_pos w).le) hz
      dsimp [M_all]; linarith
    have hr14 : (0 : ℝ) < 1 / 4 := by norm_num
    have hmul := norm_iteratedFDeriv_mul_le_two (hφ_cd z) hF (Bf := 16 * M_all) (Bg := B) (r := 1 / 4)
      (by positivity) hB hr14
      (fun y => (hMz_bd z).1 y |>.trans (by linarith))
      (fun y => (hMz_bd z).2.1 y |>.trans (by rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]; linarith))
      (fun y => (hMz_bd z).2.2 y |>.trans (by rw [show (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 by norm_num]; linarith))
      hF0
      (fun y => (hF1 y).trans (by rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]; linarith))
      (fun y => (hF2 y).trans (by rw [show (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 by norm_num]; linarith))
    have hcc := hC12 hN hx z0 (r := 1 / 4) (B := 4 * ((16 * M_all) * B)) hr14 le_rfl (by positivity)
      ((hφ_cd z).mul hF)
      (fun ζ hζ => by dsimp [φ]; rw [(hψ_props z).2.2.2 ζ.1 hζ.le, zero_div, zero_mul])
      hmul.1 hmul.2.1 hmul.2.2
    have h1r : 1 + (1 / 4 : ℝ) / hScale d N ≤ 2 * R_scale d N := by
      have hEq : (1 / 4 : ℝ) / hScale d N = (1 / 4) * R_scale d N := by
        unfold R_scale; rw [div_eq_mul_inv]
      rw [hEq]; linarith
    have hpow : (1 + (1 / 4 : ℝ) / hScale d N) ^ (d - 1) ≤ (2 * R_scale d N) ^ (d - 1) :=
      pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) h1r (d - 1)
    calc _ ≤ C12 * (4 * ((16 * M_all) * B)) * (1 + (1 / 4 : ℝ) / hScale d N) ^ (d - 1) := hcc
      _ ≤ C12 * (4 * (16 * M_all) * B) * (2 * R_scale d N) ^ (d - 1) := by
          rw [mul_assoc (4 : ℝ) (16 * M_all) B]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
  calc ∑ z ∈ s_cov, _ ≤ ∑ _z ∈ s_cov, C12 * (4 * (16 * M_all) * B) * (2 * R_scale d N) ^ (d - 1) :=
        Finset.sum_le_sum hterm
    _ = (s_cov.card : ℝ) * C12 * (4 * (16 * M_all)) * (2 : ℝ) ^ (d - 1) * B * (R_scale d N) ^ (d - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow]; ring
    _ ≤ C_glob * B * (R_scale d N) ^ (d - 1) := by
        have hle : (s_cov.card : ℝ) * C12 * (4 * (16 * M_all)) * (2 : ℝ) ^ (d - 1) ≤ C_glob := by
          dsimp [C_glob]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hB) (pow_nonneg (by linarith) _)

private lemma pt_prod_C2_bound {d : ℕ} {f g : E d → ℝ} {y : E d} {bf0 bf1 bf2 bg0 bg1 bg2 : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hbf0 : 0 ≤ bf0) (hbf1 : 0 ≤ bf1) (hbf2 : 0 ≤ bf2)
    (_hbg0 : 0 ≤ bg0) (_hbg1 : 0 ≤ bg1) (_hbg2 : 0 ≤ bg2)
    (hf0 : |f y| ≤ bf0) (hf1 : ‖fderiv ℝ f y‖ ≤ bf1) (hf2 : ‖iteratedFDeriv ℝ 2 f y‖ ≤ bf2)
    (hg0 : |g y| ≤ bg0) (hg1 : ‖fderiv ℝ g y‖ ≤ bg1) (hg2 : ‖iteratedFDeriv ℝ 2 g y‖ ≤ bg2) :
    |f y * g y| ≤ bf0 * bg0 ∧
    ‖fderiv ℝ (fun u => f u * g u) y‖ ≤ bf0 * bg1 + bf1 * bg0 ∧
    ‖iteratedFDeriv ℝ 2 (fun u => f u * g u) y‖ ≤ bf0 * bg2 + 2 * bf1 * bg1 + bf2 * bg0 := by
  have hmul_le : ∀ (k : ℕ) (hk : k ≤ 2),
      ‖iteratedFDeriv ℝ k (fun u => f u * g u) y‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (k - i) g y‖ :=
    fun k hk => by simpa [smul_eq_mul] using norm_iteratedFDeriv_smul_le hf hg y (by exact_mod_cast hk)
  refine ⟨by rw [abs_mul]; exact mul_le_mul hf0 hg0 (abs_nonneg _) hbf0, ?_, ?_⟩
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    refine (hmul_le 1 (by omega)).trans ?_
    have hsum1 : (∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
        ‖iteratedFDeriv ℝ (1 - i) g y‖) =
        |f y| * ‖fderiv ℝ g y‖ + ‖fderiv ℝ f y‖ * |g y| := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
        Nat.sub_zero, Nat.sub_self, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
        norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
      simp only [Nat.cast_one, one_mul, Real.norm_eq_abs]
    rw [hsum1]
    linarith [mul_le_mul hf0 hg1 (norm_nonneg _) hbf0, mul_le_mul hf1 hg0 (abs_nonneg _) hbf1]
  · refine (hmul_le 2 le_rfl).trans ?_
    have hsum2 : (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
        ‖iteratedFDeriv ℝ (2 - i) g y‖) =
        |f y| * ‖iteratedFDeriv ℝ 2 g y‖ + 2 * ‖fderiv ℝ f y‖ * ‖fderiv ℝ g y‖ +
          ‖iteratedFDeriv ℝ 2 f y‖ * |g y| := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.choose_zero_right, Nat.choose_self, show (2 : ℕ).choose 1 = 2 by rfl,
        Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
        norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
      simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, Real.norm_eq_abs]
    rw [hsum2]
    linarith [mul_le_mul hf0 hg2 (norm_nonneg _) hbf0,
      mul_le_mul hf1 hg1 (norm_nonneg _) hbf1, mul_le_mul hf2 hg0 (abs_nonneg _) hbf2]

private lemma sphere_gauss_annulus_bound {d : ℕ} (hd : 2 ≤ d)
    {c_g C12 C_rc C_ann : ℝ} (hc_g : 0 < c_g) (hC12_pos : 0 < C12) (hCrc_pos : 0 < C_rc)
    (hC12 : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (ζ : Sphere d) {r B : ℝ}, 0 < r → r ≤ 1 / 4 → 0 ≤ B →
        ∀ {g : E d → ℝ}, ContDiff ℝ 2 g →
          (∀ η : Sphere d, r < ‖η.1 - ζ.1‖ → g η.1 = 0) →
          (∀ y : E d, |g y| ≤ B) →
          (∀ y : E d, ‖fderiv ℝ g y‖ ≤ B * r⁻¹) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 g y‖ ≤ B * r ^ (-2 : ℝ)) →
          |(∑ j : Fin N, g (x j).1) - (N : ℝ) * ∫ η : Sphere d, g η.1 ∂(σ d)| ≤
            C12 * B * (1 + r / hScale d N) ^ (d - 1))
    (hCann : ∀ u : ℝ, 0 ≤ u → u ^ (d + 2) * Real.exp (-(1 / (4 * c_g) * u ^ 2)) ≤ C_ann)
    {N : ℕ} (hN : 2 ≤ N) {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (ζ : Sphere d) {t M : ℝ} (ht1 : 1 ≤ t) (hM : 0 ≤ M)
    {F : E d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF0 : ∀ y : E d, |F y| ≤ M * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)))
    (hF1 : ∀ y : E d, ‖fderiv ℝ F y‖ ≤ M * (t / R_scale d N)⁻¹ * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)))
    (hF2 : ∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ M * (t / R_scale d N) ^ (-2 : ℝ) * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)))
    {K : ℕ} (hK_le : (2 : ℝ) ^ K * (t / R_scale d N) ≤ 1 / 8)
    {ρ : ℕ → E d → ℝ}
    (hρ_all : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ρ n) ∧ (∀ y, 0 ≤ ρ n y ∧ ρ n y ≤ 1) ∧
      (∀ y, ‖y - ζ.1‖ ≤ (2 : ℝ) ^ n * (t / R_scale d N) → ρ n y = 0) ∧
      (∀ y, 2 * ((2 : ℝ) ^ n * (t / R_scale d N)) ≤ ‖y - ζ.1‖ → ρ n y = 1) ∧
      (∀ y, ‖fderiv ℝ (ρ n) y‖ ≤ C_rc * ((2 : ℝ) ^ n * (t / R_scale d N))⁻¹) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 (ρ n) y‖ ≤ C_rc * ((2 : ℝ) ^ n * (t / R_scale d N)) ^ (-2 : ℝ)))
    {n : ℕ} (hn_lt : n < K) :
    let K_cut : ℝ := 1 + 2 * C_rc
    let C_ann_c : ℝ := C12 * (64 * K_cut) * 16 * (8 : ℝ) ^ (d - 1)
    let χ : E d → ℝ := fun y => ρ n y - ρ (n + 1) y
    |(∑ j : Fin N, χ (x j).1 * F (x j).1) - (N : ℝ) * ∫ η : Sphere d, χ η.1 * F η.1 ∂(σ d)| ≤
      C_ann_c * C_ann * M * t ^ (d - 1) * (1 / 2 : ℝ) ^ n := by
  dsimp only
  let K_cut : ℝ := 1 + 2 * C_rc
  let C_ann_c : ℝ := C12 * (64 * K_cut) * 16 * (8 : ℝ) ^ (d - 1)
  let χ : E d → ℝ := fun y => ρ n y - ρ (n + 1) y
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  let r : ℝ := t / R
  have hr_pos : 0 < r := div_pos ht_pos hR_pos
  let rn : ℝ := (2 : ℝ) ^ n * r
  have hrn_pos : 0 < rn := by positivity
  have h4rn_pos : 0 < 4 * rn := by positivity
  have h4rn_14 : 4 * rn ≤ 1 / 4 := by
    have h2n : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul := mul_le_mul_of_nonneg_right h2n hr_pos.le
    have heq : 4 * rn = 2 * ((2 : ℝ) ^ (n + 1) * r) := by dsimp [rn]; rw [pow_succ]; ring
    rw [heq]; linarith
  have hχn_cd : ContDiff ℝ 2 χ := ((hρ_all n).1.sub (hρ_all (n + 1)).1).of_le (by simp)
  let En : ℝ := Real.exp (-((2 : ℝ) ^ n) ^ 2 / c_g)
  have hEn_pos : 0 < En := Real.exp_pos _
  let Bn : ℝ := (64 * K_cut) * M * (4 * (2 : ℝ) ^ n) ^ 2 * En
  have hBn_nn : 0 ≤ Bn := by positivity
  have hprod_n : (∀ y : E d, |χ y * F y| ≤ Bn) ∧
      (∀ y : E d, ‖fderiv ℝ (fun u => χ u * F u) y‖ ≤ Bn * (4 * rn)⁻¹) ∧
      (∀ y : E d, ‖iteratedFDeriv ℝ 2 (fun u => χ u * F u) y‖ ≤ Bn * (4 * rn) ^ (-2 : ℝ)) := by
    have hzero_in : ∀ y : E d, ‖y - ζ.1‖ < rn → (fun u => χ u * F u) =ᶠ[𝓝 y] 0 := fun y hy => by
      have hopen : IsOpen {u : E d | ‖u - ζ.1‖ < rn} := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      refine Filter.eventually_of_mem (hopen.mem_nhds hy) fun u hu => ?_
      have hu' : ‖u - ζ.1‖ < rn := hu
      have h1 : ρ n u = 0 := (hρ_all n).2.2.1 u (le_of_lt hu')
      have h2 : ρ (n + 1) u = 0 := (hρ_all (n + 1)).2.2.1 u (by
        have : rn ≤ (2 : ℝ) ^ (n + 1) * r := by dsimp [rn]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        linarith [hu'])
      simp [χ, h1, h2]
    have hge_bd : ∀ y : E d, rn ≤ ‖y - ζ.1‖ →
        |χ y * F y| ≤ Bn ∧
        ‖fderiv ℝ (fun u => χ u * F u) y‖ ≤ Bn * (4 * rn)⁻¹ ∧
        ‖iteratedFDeriv ℝ 2 (fun u => χ u * F u) y‖ ≤ Bn * (4 * rn) ^ (-2 : ℝ) := fun y hy => by
      have hexp_le : Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) ≤ En := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (2 : ℝ) ^ n * t ≤ R * ‖y - ζ.1‖ := by
          have := mul_le_mul_of_nonneg_left hy hR_pos.le
          have hEq : R * rn = (2 : ℝ) ^ n * t := by dsimp [rn, r]; field_simp [hR_pos.ne']
          linarith
        have hsq : ((2 : ℝ) ^ n) ^ 2 * t ^ 2 ≤ (R * ‖y - ζ.1‖) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h1 2
          linarith [show ((2 : ℝ) ^ n * t) ^ 2 = ((2 : ℝ) ^ n) ^ 2 * t ^ 2 by ring]
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hc_g (by positivity)]
        nlinarith
      have h4inv : rn⁻¹ = 4 * (4 * rn)⁻¹ := by field_simp [hrn_pos.ne']
      have h4m2 : rn ^ (-2 : ℝ) = 16 * (4 * rn) ^ (-2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hrn_pos.le]; norm_num; ring
      have h2inv : ((2 : ℝ) ^ (n + 1) * r)⁻¹ = 2 * (4 * rn)⁻¹ := by
        have : (2 : ℝ) ^ (n + 1) * r = 2 * rn := by dsimp [rn]; rw [pow_succ]; ring
        rw [this]; field_simp [hrn_pos.ne']; ring
      have h2m2 : ((2 : ℝ) ^ (n + 1) * r) ^ (-2 : ℝ) = 4 * (4 * rn) ^ (-2 : ℝ) := by
        have : (2 : ℝ) ^ (n + 1) * r = 2 * rn := by dsimp [rn]; rw [pow_succ]; ring
        rw [this, Real.mul_rpow (by norm_num) hrn_pos.le, Real.mul_rpow (by norm_num) hrn_pos.le]; norm_num; ring
      have hr_inv_eq : r⁻¹ = (4 * (2 : ℝ) ^ n) * (4 * rn)⁻¹ := by dsimp [rn]; field_simp [hr_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
      have hr_m2_eq : r ^ (-2 : ℝ) = (4 * (2 : ℝ) ^ n) ^ 2 * (4 * rn) ^ (-2 : ℝ) := by
        have h1 : 4 * rn = (4 * (2 : ℝ) ^ n) * r := by dsimp [rn]; ring
        rw [h1, Real.mul_rpow (by positivity) hr_pos.le]
        have h2 : (4 * (2 : ℝ) ^ n) ^ 2 * (4 * (2 : ℝ) ^ n) ^ (-2 : ℝ) = 1 := by
          rw [← Real.rpow_natCast (4 * (2 : ℝ) ^ n) 2, ← Real.rpow_add (by positivity)]; norm_num
        calc r ^ (-2 : ℝ) = 1 * r ^ (-2 : ℝ) := (one_mul _).symm
          _ = ((4 * (2 : ℝ) ^ n) ^ 2 * (4 * (2 : ℝ) ^ n) ^ (-2 : ℝ)) * r ^ (-2 : ℝ) := by rw [h2]
          _ = _ := by ring
      have hχ0_y : |χ y| ≤ K_cut := by
        have h1 := (hρ_all n).2.1 y; have h2 := (hρ_all (n + 1)).2.1 y
        dsimp [χ, K_cut]; rw [abs_le]; constructor <;> linarith
      have hχ1_y : ‖fderiv ℝ χ y‖ ≤ (4 * K_cut) * (4 * rn)⁻¹ := by
        have hfd : fderiv ℝ χ y = fderiv ℝ (ρ n) y - fderiv ℝ (ρ (n + 1)) y :=
          (((hρ_all n).1.differentiable (by simp) y).hasFDerivAt.sub
            ((hρ_all (n + 1)).1.differentiable (by simp) y).hasFDerivAt).fderiv
        rw [hfd]
        refine (norm_sub_le _ _).trans ?_
        have h1 := (hρ_all n).2.2.2.2.1 y; have h2 := (hρ_all (n + 1)).2.2.2.2.1 y
        change ‖fderiv ℝ (ρ n) y‖ ≤ C_rc * rn⁻¹ at h1
        rw [h4inv] at h1; rw [h2inv] at h2
        dsimp [K_cut]; nlinarith [inv_pos.mpr h4rn_pos]
      have hχ2_y : ‖iteratedFDeriv ℝ 2 χ y‖ ≤ (16 * K_cut) * (4 * rn) ^ (-2 : ℝ) := by
        have hd2 : iteratedFDeriv ℝ 2 χ y = iteratedFDeriv ℝ 2 (ρ n) y - iteratedFDeriv ℝ 2 (ρ (n + 1)) y :=
          iteratedFDeriv_sub_two ((hρ_all n).1.contDiffAt.of_le (by simp))
            ((hρ_all (n + 1)).1.contDiffAt.of_le (by simp))
        rw [hd2]
        refine (norm_sub_le _ _).trans ?_
        have h1 := (hρ_all n).2.2.2.2.2 y; have h2 := (hρ_all (n + 1)).2.2.2.2.2 y
        change ‖iteratedFDeriv ℝ 2 (ρ n) y‖ ≤ C_rc * rn ^ (-2 : ℝ) at h1
        rw [h4m2] at h1; rw [h2m2] at h2
        dsimp [K_cut]; nlinarith [Real.rpow_pos_of_pos h4rn_pos (-2 : ℝ)]
      have hF0_y : |F y| ≤ M * En := (hF0 y).trans (mul_le_mul_of_nonneg_left hexp_le hM)
      have hF1_y : ‖fderiv ℝ F y‖ ≤ M * (4 * (2 : ℝ) ^ n) * En * (4 * rn)⁻¹ := by
        calc ‖fderiv ℝ F y‖
            ≤ M * r⁻¹ * Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) := hF1 y
          _ ≤ M * r⁻¹ * En := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = M * (4 * (2 : ℝ) ^ n) * En * (4 * rn)⁻¹ := by rw [hr_inv_eq]; ring
      have hF2_y : ‖iteratedFDeriv ℝ 2 F y‖ ≤ M * (4 * (2 : ℝ) ^ n) ^ 2 * En * (4 * rn) ^ (-2 : ℝ) := by
        calc ‖iteratedFDeriv ℝ 2 F y‖
            ≤ M * r ^ (-2 : ℝ) * Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) := hF2 y
          _ ≤ M * r ^ (-2 : ℝ) * En := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = M * (4 * (2 : ℝ) ^ n) ^ 2 * En * (4 * rn) ^ (-2 : ℝ) := by rw [hr_m2_eq]; ring
      have hpr := pt_prod_C2_bound hχn_cd hF (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hχ0_y hχ1_y hχ2_y hF0_y hF1_y hF2_y
      have h4ge1 : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ n := by
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith only [h2p]
      have h4sq : 4 * (2 : ℝ) ^ n ≤ (4 * (2 : ℝ) ^ n) ^ 2 := by nlinarith only [h4ge1]
      have h4sq1 : (1 : ℝ) ≤ (4 * (2 : ℝ) ^ n) ^ 2 := by nlinarith only [h4ge1]
      have hME_nn : 0 ≤ M * En := by positivity
      have hK_nn : 0 ≤ K_cut := by positivity
      have hinv_nn : 0 ≤ (4 * rn)⁻¹ := by positivity
      have hm2_nn : 0 ≤ (4 * rn) ^ (-2 : ℝ) := by positivity
      refine ⟨hpr.1.trans ?_, hpr.2.1.trans ?_, hpr.2.2.trans ?_⟩
      · dsimp only [Bn]
        have h1 : K_cut * (M * En) ≤ (64 * K_cut) * M * (4 * (2 : ℝ) ^ n) ^ 2 * En := by
          have h64 : (1 : ℝ) ≤ 64 * (4 * (2 : ℝ) ^ n) ^ 2 := by linarith only [h4sq1]
          have hmul := mul_le_mul_of_nonneg_left h64 (mul_nonneg hK_nn hME_nn)
          linarith only [hmul]
        exact h1
      · dsimp only [Bn]
        have h1 : K_cut * (M * (4 * (2 : ℝ) ^ n) * En * (4 * rn)⁻¹) +
            (4 * K_cut) * (4 * rn)⁻¹ * (M * En) =
            K_cut * (M * En) * (4 * rn)⁻¹ * (4 * (2 : ℝ) ^ n + 4) := by ring
        rw [h1]
        have h2 : 4 * (2 : ℝ) ^ n + 4 ≤ 64 * (4 * (2 : ℝ) ^ n) ^ 2 := by nlinarith only [h4ge1, h4sq, h4sq1]
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hK_nn hME_nn) hinv_nn)
        linarith only [h3]
      · dsimp only [Bn]
        have h1 : K_cut * (M * (4 * (2 : ℝ) ^ n) ^ 2 * En * (4 * rn) ^ (-2 : ℝ)) +
            2 * ((4 * K_cut) * (4 * rn)⁻¹) * (M * (4 * (2 : ℝ) ^ n) * En * (4 * rn)⁻¹) +
            (16 * K_cut) * (4 * rn) ^ (-2 : ℝ) * (M * En) =
            K_cut * (M * En) * (4 * rn) ^ (-2 : ℝ) * ((4 * (2 : ℝ) ^ n) ^ 2 + 8 * (4 * (2 : ℝ) ^ n) + 16) := by
          have hr2 : (4 * rn)⁻¹ * (4 * rn)⁻¹ = (4 * rn) ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h4rn_pos.le, Real.rpow_natCast]
            field_simp [h4rn_pos.ne']
          calc _ = K_cut * (M * En) * (4 * (2 : ℝ) ^ n) ^ 2 * (4 * rn) ^ (-2 : ℝ) +
                8 * K_cut * (M * En) * (4 * (2 : ℝ) ^ n) * ((4 * rn)⁻¹ * (4 * rn)⁻¹) +
                16 * K_cut * (M * En) * (4 * rn) ^ (-2 : ℝ) := by ring
            _ = _ := by rw [hr2]; ring
        rw [h1]
        have h2 : (4 * (2 : ℝ) ^ n) ^ 2 + 8 * (4 * (2 : ℝ) ^ n) + 16 ≤ 64 * (4 * (2 : ℝ) ^ n) ^ 2 := by
          nlinarith only [h4ge1, h4sq, h4sq1]
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hK_nn hME_nn) hm2_nn)
        linarith only [h3]
    refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
    · by_cases hy : ‖y - ζ.1‖ < rn
      · rw [(hzero_in y hy).eq_of_nhds, Pi.zero_apply, abs_zero]; exact hBn_nn
      · push Not at hy; exact (hge_bd y hy).1
    · by_cases hy : ‖y - ζ.1‖ < rn
      · rw [(hzero_in y hy).fderiv_eq, show (0 : E d → ℝ) = fun _ => (0 : ℝ) from rfl, fderiv_const_apply, norm_zero]; positivity
      · push Not at hy; exact (hge_bd y hy).2.1
    · by_cases hy : ‖y - ζ.1‖ < rn
      · rw [(EventuallyEq.iteratedFDeriv ℝ (hzero_in y hy) 2).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ 2 (0 : E d → ℝ) y = 0 := by
          rw [show (0 : E d → ℝ) = fun _ => (0 : ℝ) from rfl, iteratedFDeriv_succ_const]; rfl
        rw [h0, norm_zero]; positivity
      · push Not at hy; exact (hge_bd y hy).2.2
  have hcc := hC12 hN hx ζ (r := 4 * rn) (B := Bn) h4rn_pos h4rn_14 hBn_nn
    (hχn_cd.mul hF)
    (fun η hη => by
      have h1 : ρ n η.1 = 1 := (hρ_all n).2.2.2.1 η.1 (by linarith)
      have h2 : ρ (n + 1) η.1 = 1 := (hρ_all (n + 1)).2.2.2.1 η.1 (by
        have : 2 * ((2 : ℝ) ^ (n + 1) * r) = 4 * rn := by dsimp [rn]; rw [pow_succ]; ring
        linarith)
      dsimp [χ]; rw [h1, h2, sub_self, zero_mul])
    hprod_n.1 hprod_n.2.1 hprod_n.2.2
  have h1r : 1 + (4 * rn) / hScale d N ≤ 8 * (2 : ℝ) ^ n * t := by
    have hEq : (4 * rn) / hScale d N = 4 * (2 : ℝ) ^ n * t := by
      dsimp [rn, r, R, R_scale]; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
    rw [hEq]
    have h2t : 1 ≤ (2 : ℝ) ^ n * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ht1
    linarith
  have hpow : (1 + (4 * rn) / hScale d N) ^ (d - 1) ≤ (8 * (2 : ℝ) ^ n * t) ^ (d - 1) :=
    pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) h1r (d - 1)
  have hgp_n : ((2 : ℝ) ^ n) ^ (d + 1) * En ≤ C_ann * (1 / 2 : ℝ) ^ n := by
    have h1 := hCann ((2 : ℝ) ^ n) (by positivity)
    have hexp_le : En ≤ Real.exp (-(1 / (4 * c_g) * ((2 : ℝ) ^ n) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ ((2 : ℝ) ^ n) ^ 2 / c_g := by positivity
      have heq : 1 / (4 * c_g) * ((2 : ℝ) ^ n) ^ 2 = (((2 : ℝ) ^ n) ^ 2 / c_g) / 4 := by field_simp [hc_g.ne']
      rw [neg_div, heq]; linarith only [hnn]
    have h2 : ((2 : ℝ) ^ n) ^ (d + 2) * En ≤ C_ann :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans h1
    have h3 : ((2 : ℝ) ^ n) ^ (d + 1) * En = (((2 : ℝ) ^ n) ^ (d + 2) * En) * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ, one_div, inv_pow]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
      rw [← pow_add, add_comm]
    rw [h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  calc _ ≤ C12 * Bn * (8 * (2 : ℝ) ^ n * t) ^ (d - 1) :=
        hcc.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = C_ann_c * M * t ^ (d - 1) * (((2 : ℝ) ^ n) ^ (d + 1) * En) := by
        dsimp [Bn, C_ann_c]
        rw [mul_pow, mul_pow, mul_pow]
        have hpow2 : ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n) ^ (d - 1) = ((2 : ℝ) ^ n) ^ (d + 1) := by
          rw [← pow_add]; congr 1; omega
        calc C12 * (64 * K_cut * M * (4 ^ 2 * ((2 : ℝ) ^ n) ^ 2) * En) *
              ((8 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ n) ^ (d - 1) * t ^ (d - 1))
            = C12 * (64 * K_cut) * 16 * (8 : ℝ) ^ (d - 1) * M * t ^ (d - 1) *
                (((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n) ^ (d - 1) * En) := by ring
          _ = _ := by rw [hpow2]
    _ ≤ C_ann_c * M * t ^ (d - 1) * (C_ann * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hgp_n (by positivity)
    _ = C_ann_c * C_ann * M * t ^ (d - 1) * (1 / 2 : ℝ) ^ n := by ring

private lemma sphere_gauss_outer_bound {d : ℕ} (hd : 2 ≤ d)
    {c_g C_glob C_rc C_out : ℝ} (hc_g : 0 < c_g) (hCglob_pos : 0 < C_glob) (hCrc_pos : 0 < C_rc)
    (hCglob : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ {B : ℝ}, 0 ≤ B → ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
        (∀ y : E d, |F y| ≤ B) →
        (∀ y : E d, ‖fderiv ℝ F y‖ ≤ B) →
        (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ B) →
        |(∑ j : Fin N, F (x j).1) - (N : ℝ) * ∫ η : Sphere d, F η.1 ∂(σ d)| ≤
          C_glob * B * (R_scale d N) ^ (d - 1))
    (hCout : ∀ u : ℝ, 0 ≤ u → u ^ (d + 1) * Real.exp (-(1 / (256 * c_g) * u ^ 2)) ≤ C_out)
    {N : ℕ} (hN : 2 ≤ N) {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (ζ : Sphere d) {t M : ℝ} (ht1 : 1 ≤ t) (htR : t ≤ R_scale d N / 16) (hM : 0 ≤ M)
    {F : E d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF0 : ∀ y : E d, |F y| ≤ M * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)))
    (hF1 : ∀ y : E d, ‖fderiv ℝ F y‖ ≤ M * (t / R_scale d N)⁻¹ * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)))
    (hF2 : ∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ M * (t / R_scale d N) ^ (-2 : ℝ) * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)))
    {K : ℕ} (hK_ge : (1 / 16 : ℝ) ≤ (2 : ℝ) ^ K * (t / R_scale d N))
    {χ_out : E d → ℝ}
    (hχ_out : ContDiff ℝ (⊤ : ℕ∞) χ_out ∧ (∀ y, 0 ≤ χ_out y ∧ χ_out y ≤ 1) ∧
      (∀ y, ‖y - ζ.1‖ ≤ (2 : ℝ) ^ K * (t / R_scale d N) → χ_out y = 0) ∧
      (∀ y, 2 * ((2 : ℝ) ^ K * (t / R_scale d N)) ≤ ‖y - ζ.1‖ → χ_out y = 1) ∧
      (∀ y, ‖fderiv ℝ χ_out y‖ ≤ C_rc * ((2 : ℝ) ^ K * (t / R_scale d N))⁻¹) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 χ_out y‖ ≤ C_rc * ((2 : ℝ) ^ K * (t / R_scale d N)) ^ (-2 : ℝ))) :
    let K_cut : ℝ := 1 + 2 * C_rc
    |(∑ j : Fin N, χ_out (x j).1 * F (x j).1) - (N : ℝ) * ∫ η : Sphere d, χ_out η.1 * F η.1 ∂(σ d)| ≤
      C_glob * (300 * K_cut) * C_out * M * t ^ (d - 1) := by
  dsimp only
  let K_cut : ℝ := 1 + 2 * C_rc
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  let r : ℝ := t / R
  have hr_pos : 0 < r := div_pos ht_pos hR_pos
  let Eout : ℝ := Real.exp (-(1 / (256 * c_g) * (R / t) ^ 2))
  have hEout_pos : 0 < Eout := Real.exp_pos _
  let Bout : ℝ := (300 * K_cut) * M * (R / t) ^ 2 * Eout
  have hBout_nn : 0 ≤ Bout := by positivity
  have hχo_cd : ContDiff ℝ 2 χ_out := hχ_out.1.of_le (by simp)
  have hzero_in : ∀ y : E d, ‖y - ζ.1‖ < (2 : ℝ) ^ K * r → (fun u => χ_out u * F u) =ᶠ[𝓝 y] 0 := fun y hy => by
    have hopen : IsOpen {u : E d | ‖u - ζ.1‖ < (2 : ℝ) ^ K * r} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    refine Filter.eventually_of_mem (hopen.mem_nhds hy) fun u hu => ?_
    simp [hχ_out.2.2.1 u (le_of_lt hu)]
  have hge_bd : ∀ y : E d, (2 : ℝ) ^ K * r ≤ ‖y - ζ.1‖ →
      |χ_out y * F y| ≤ Bout ∧
      ‖fderiv ℝ (fun u => χ_out u * F u) y‖ ≤ Bout ∧
      ‖iteratedFDeriv ℝ 2 (fun u => χ_out u * F u) y‖ ≤ Bout := fun y hy => by
    have hy_16 : (1 / 16 : ℝ) ≤ ‖y - ζ.1‖ := le_trans hK_ge hy
    have hexp_le : Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) ≤ Eout := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : R / 16 ≤ R * ‖y - ζ.1‖ := by nlinarith
      have hsq : R ^ 2 / 256 ≤ (R * ‖y - ζ.1‖) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (R / 16) ^ 2 = R ^ 2 / 256 by ring]
      have hEq : 1 / (256 * c_g) * (R / t) ^ 2 = (R ^ 2 / 256) / (c_g * t ^ 2) := by
        field_simp [hc_g.ne', ht_pos.ne']
      rw [hEq, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hRt_ge1 : (1 : ℝ) ≤ R / t := (one_le_div ht_pos).mpr (by linarith only [htR, hR_pos])
    have hRt_sq : R / t ≤ (R / t) ^ 2 := by nlinarith only [hRt_ge1]
    have hRt_sq1 : (1 : ℝ) ≤ (R / t) ^ 2 := by nlinarith only [hRt_ge1]
    have hinv_r : r⁻¹ = R / t := by dsimp [r]; rw [inv_div]
    have hm2_r : r ^ (-2 : ℝ) = (R / t) ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast,
        ← inv_pow, hinv_r]
    have hKinv : ((2 : ℝ) ^ K * r)⁻¹ ≤ 16 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [hK_ge]
    have hKm2 : ((2 : ℝ) ^ K * r) ^ (-2 : ℝ) ≤ 256 := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
      exact (pow_le_pow_left₀ (by positivity) hKinv 2).trans (by norm_num)
    have hχ0_y : |χ_out y| ≤ K_cut := by
      have h01 := hχ_out.2.1 y; dsimp only [K_cut]; rw [abs_of_nonneg h01.1]; linarith only [h01.2, hCrc_pos]
    have hχ1_y : ‖fderiv ℝ χ_out y‖ ≤ 16 * K_cut := by
      refine (hχ_out.2.2.2.2.1 y).trans ?_
      have hmul := mul_le_mul_of_nonneg_left hKinv hCrc_pos.le
      dsimp only [K_cut]; linarith only [hmul, hCrc_pos]
    have hχ2_y : ‖iteratedFDeriv ℝ 2 χ_out y‖ ≤ 256 * K_cut := by
      refine (hχ_out.2.2.2.2.2 y).trans ?_
      have hmul := mul_le_mul_of_nonneg_left hKm2 hCrc_pos.le
      dsimp only [K_cut]; linarith only [hmul, hCrc_pos]
    have hF0_y : |F y| ≤ M * (R / t) ^ 2 * Eout := by
      have h1 := (hF0 y).trans (mul_le_mul_of_nonneg_left hexp_le hM)
      have h2 := mul_le_mul_of_nonneg_left hRt_sq1 (mul_nonneg hM hEout_pos.le)
      linarith only [h1, h2]
    have hF1_y : ‖fderiv ℝ F y‖ ≤ M * (R / t) ^ 2 * Eout :=
      (hF1 y).trans (by
        change M * r⁻¹ * Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) ≤ _
        rw [hinv_r]
        exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRt_sq hM) hEout_pos.le))
    have hF2_y : ‖iteratedFDeriv ℝ 2 F y‖ ≤ M * (R / t) ^ 2 * Eout :=
      (hF2 y).trans (by
        change M * r ^ (-2 : ℝ) * Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) ≤ _
        rw [hm2_r]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hpr := pt_prod_C2_bound hχo_cd hF (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      hχ0_y hχ1_y hχ2_y hF0_y hF1_y hF2_y
    have hK_nn : 0 ≤ K_cut := by positivity
    have hMRE_nn : 0 ≤ M * (R / t) ^ 2 * Eout := by positivity
    have hprod_nn : 0 ≤ K_cut * (M * (R / t) ^ 2 * Eout) := mul_nonneg hK_nn hMRE_nn
    refine ⟨hpr.1.trans ?_, hpr.2.1.trans ?_, hpr.2.2.trans ?_⟩
    · dsimp only [Bout]; linarith only [hprod_nn]
    · dsimp only [Bout]; linarith only [hprod_nn]
    · dsimp only [Bout]; linarith only [hprod_nn]
  have hprod_o : (∀ y : E d, |χ_out y * F y| ≤ Bout) ∧
      (∀ y : E d, ‖fderiv ℝ (fun u => χ_out u * F u) y‖ ≤ Bout) ∧
      (∀ y : E d, ‖iteratedFDeriv ℝ 2 (fun u => χ_out u * F u) y‖ ≤ Bout) :=
    ⟨fun y => if hy : ‖y - ζ.1‖ < (2 : ℝ) ^ K * r then by
        rw [(hzero_in y hy).eq_of_nhds, Pi.zero_apply, abs_zero]; exact hBout_nn
      else (hge_bd y (not_lt.mp hy)).1,
     fun y => if hy : ‖y - ζ.1‖ < (2 : ℝ) ^ K * r then by
        rw [(hzero_in y hy).fderiv_eq, show (0 : E d → ℝ) = fun _ => (0 : ℝ) from rfl, fderiv_const_apply, norm_zero]; exact hBout_nn
      else (hge_bd y (not_lt.mp hy)).2.1,
     fun y => if hy : ‖y - ζ.1‖ < (2 : ℝ) ^ K * r then by
        rw [(EventuallyEq.iteratedFDeriv ℝ (hzero_in y hy) 2).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ 2 (0 : E d → ℝ) y = 0 := by
          rw [show (0 : E d → ℝ) = fun _ => (0 : ℝ) from rfl, iteratedFDeriv_succ_const]; rfl
        rw [h0, norm_zero]; exact hBout_nn
      else (hge_bd y (not_lt.mp hy)).2.2⟩
  have hgl := hCglob hN hx hBout_nn (hχo_cd.mul hF) hprod_o.1 hprod_o.2.1 hprod_o.2.2
  have hgp_o : (R / t) ^ (d + 1) * Eout ≤ C_out := hCout (R / t) (by positivity)
  have hpow_eq : (R / t) ^ 2 * R ^ (d - 1) = t ^ (d - 1) * (R / t) ^ (d + 1) := by
    rw [div_pow, div_pow]
    have hpowR : R ^ 2 * R ^ (d - 1) = R ^ (d + 1) := by rw [← pow_add]; congr 1; omega
    have hpowt : t ^ (d + 1) = t ^ 2 * t ^ (d - 1) := by rw [← pow_add]; congr 1; omega
    field_simp [ht_pos.ne']
    rw [hpowR, hpowt]; ring
  calc _ ≤ C_glob * Bout * R ^ (d - 1) := hgl
    _ = C_glob * (300 * K_cut) * M * t ^ (d - 1) * ((R / t) ^ (d + 1) * Eout) := by
        dsimp [Bout]
        calc C_glob * (300 * K_cut * M * (R / t) ^ 2 * Eout) * R ^ (d - 1)
            = C_glob * (300 * K_cut) * M * ((R / t) ^ 2 * R ^ (d - 1)) * Eout := by ring
          _ = _ := by rw [hpow_eq]; ring
    _ ≤ C_glob * (300 * K_cut) * M * t ^ (d - 1) * C_out :=
        mul_le_mul_of_nonneg_left hgp_o (by positivity)
    _ = C_glob * (300 * K_cut) * C_out * M * t ^ (d - 1) := by ring

/-- Gaussian-decaying sphere smooth count bound (`C^2` test `F` with scale `t`, `1 ≤ t ≤ R / 16`):
`|∑ F(x_j) - N ∫ F dσ| ≤ C_sgc * M * t^(d - 1)`. -/
theorem sphere_gauss_count_bound (d : ℕ) (hd : 2 ≤ d) {c_g : ℝ} (hc_g : 0 < c_g) :
    ∃ C_sgc > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (ζ : Sphere d) {t M : ℝ}, 1 ≤ t → t ≤ R_scale d N / 16 → 0 ≤ M →
        ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
          (∀ y : E d, |F y| ≤ M * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2))) →
          (∀ y : E d, ‖fderiv ℝ F y‖ ≤ M * (t / R_scale d N)⁻¹ * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2))) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ M * (t / R_scale d N) ^ (-2 : ℝ) * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2))) →
          |(∑ j : Fin N, F (x j).1) - (N : ℝ) * ∫ η : Sphere d, F η.1 ∂(σ d)| ≤
            C_sgc * M * t ^ (d - 1) := by
  obtain ⟨C12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨C_glob, hCglob_pos, hCglob⟩ := sphere_global_count_bound d hd
  obtain ⟨θ, C_rc, hθ_cd, hθ_01, hθ_0, hθ_1, hCrc_pos, hrad⟩ := radial_step_deriv_bounds d
  -- Universal Gaussian-polynomial absorption `u^k * exp(-u^2 / (256 * c_g)) ≤ C_gp` for `k = d + 1` and `k = d + 3`
  have hgp_ex : ∀ (p : ℕ) (a : ℝ), 0 < a → ∃ C > 0, ∀ u : ℝ, 0 ≤ u → u ^ p * Real.exp (-(a * u ^ 2)) ≤ C := by
    intro p a ha
    let Cp : ℝ := ((p.factorial : ℝ) / a ^ p) + 1
    refine ⟨Cp, by positivity, fun u hu => ?_⟩
    by_cases hu1 : u ≤ 1
    · have h1 : u ^ p ≤ 1 := pow_le_one₀ hu hu1
      have h2 : Real.exp (-(a * u ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      calc u ^ p * Real.exp (-(a * u ^ 2)) ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ ≤ Cp := by dsimp [Cp]; linarith [div_nonneg (Nat.cast_nonneg p.factorial) (pow_nonneg ha.le p)]
    · push Not at hu1
      have hup_le : u ^ p ≤ (u ^ 2) ^ p := pow_le_pow_left₀ hu (by nlinarith) p
      have hexp_ge : (a * u ^ 2) ^ p / (p.factorial : ℝ) ≤ Real.exp (a * u ^ 2) :=
        Real.pow_div_factorial_le_exp (a * u ^ 2) (by positivity) p
      have hinv : Real.exp (-(a * u ^ 2)) ≤ (p.factorial : ℝ) / (a * u ^ 2) ^ p := by
        rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
        have hmul := mul_le_mul_of_nonneg_right hexp_ge (Nat.cast_nonneg p.factorial)
        have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
        rw [div_mul_cancel₀ _ hfac.ne'] at hmul; linarith
      calc u ^ p * Real.exp (-(a * u ^ 2))
          ≤ (u ^ 2) ^ p * ((p.factorial : ℝ) / (a * u ^ 2) ^ p) :=
            mul_le_mul hup_le hinv (Real.exp_pos _).le (by positivity)
        _ = (p.factorial : ℝ) / a ^ p := by
            rw [mul_pow]; field_simp [(pow_pos ha p).ne', (pow_pos (sq_pos_of_pos (by linarith : 0 < u)) p).ne']
        _ ≤ Cp := by dsimp [Cp]; linarith
  obtain ⟨C_ann, hCann_pos, hCann⟩ := hgp_ex (d + 2) (1 / (4 * c_g)) (by positivity)
  obtain ⟨C_out, hCout_pos, hCout⟩ := hgp_ex (d + 1) (1 / (256 * c_g)) (by positivity)
  let K_cut : ℝ := 1 + 2 * C_rc
  let C_shell : ℝ := C12 * (64 * K_cut) * (4 : ℝ) ^ (d - 1)
  let C_ann_c : ℝ := C12 * (64 * K_cut) * 16 * (8 : ℝ) ^ (d - 1)
  let C_sgc : ℝ := C_shell + 2 * C_ann_c * C_ann + C_glob * (300 * K_cut) * C_out
  refine ⟨C_sgc, by positivity, fun {N} hN {x} hx ζ {t M} ht1 htR hM {F} hF hF0 hF1 hF2 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  let r : ℝ := t / R
  have hr_pos : 0 < r := div_pos ht_pos hR_pos
  have hr_16 : r ≤ 1 / 16 := (div_le_iff₀ hR_pos).mpr (by linarith)
  -- Dyadic chain `r_n = 2^n * r` stopping at `K : ℕ` where `2^K * r ∈ (1/16, 1/8]`
  let K : ℕ := Nat.clog 2 (Nat.ceil ((1 / 16 : ℝ) / r))
  have hK_ge : (1 / 16 : ℝ) ≤ (2 : ℝ) ^ K * r := by
    have h1 : Nat.ceil ((1 / 16 : ℝ) / r) ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) _
    have h2 : (1 / 16 : ℝ) / r ≤ (2 : ℝ) ^ K := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rwa [div_le_iff₀ hr_pos] at h2
  have hK_le : (2 : ℝ) ^ K * r ≤ 1 / 8 := by
    by_cases hK0 : K = 0
    · rw [hK0, pow_zero, one_mul]; linarith
    · have hgt1 : 1 < Nat.ceil ((1 / 16 : ℝ) / r) := by
        by_contra hle; push Not at hle
        have h0 : K = 0 := by
          dsimp only [K]
          have hle1 : Nat.ceil ((1 / 16 : ℝ) / r) ≤ 1 := hle
          interval_cases (Nat.ceil ((1 / 16 : ℝ) / r)) <;> simp
        exact hK0 h0
      have hlt : 2 ^ (K - 1) < Nat.ceil ((1 / 16 : ℝ) / r) := Nat.pow_pred_clog_lt_self 2 hgt1
      have hle_ceil : (2 : ℝ) ^ (K - 1) ≤ (1 / 16 : ℝ) / r := by
        by_contra hgt; push Not at hgt
        have hceil_le : Nat.ceil ((1 / 16 : ℝ) / r) ≤ 2 ^ (K - 1) :=
          Nat.ceil_le.mpr (by exact_mod_cast hgt.le)
        omega
      have hmul := (le_div_iff₀ hr_pos).mp hle_ceil
      have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]; linarith
  -- Radial step functions `ρ n y := θ((‖y - ζ‖^2 - (2^n * r)^2) / (3 * (2^n * r)^2))`
  let ρ : ℕ → E d → ℝ := fun n y => θ ((inner ℝ (y - ζ.1) (y - ζ.1) - ((2 : ℝ) ^ n * r) ^ 2) / (3 * ((2 : ℝ) ^ n * r) ^ 2))
  let χ0 : E d → ℝ := fun y => 1 - ρ 0 y
  let χ : ℕ → E d → ℝ := fun n y => ρ n y - ρ (n + 1) y
  let χ_out : E d → ℝ := fun y => ρ K y
  have hpart : ∀ y : E d, χ0 y + (∑ n ∈ Finset.range K, χ n y) + χ_out y = 1 := fun y => by
    have htel : ∑ n ∈ Finset.range K, (ρ n y - ρ (n + 1) y) = ρ 0 y - ρ K y := by
      induction K with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    change (1 - ρ 0 y) + (∑ n ∈ Finset.range K, (ρ n y - ρ (n + 1) y)) + ρ K y = 1
    rw [htel]; ring
  have hρ_all : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ρ n) ∧ (∀ y, 0 ≤ ρ n y ∧ ρ n y ≤ 1) ∧
      (∀ y, ‖y - ζ.1‖ ≤ (2 : ℝ) ^ n * r → ρ n y = 0) ∧
      (∀ y, 2 * ((2 : ℝ) ^ n * r) ≤ ‖y - ζ.1‖ → ρ n y = 1) ∧
      (∀ y, ‖fderiv ℝ (ρ n) y‖ ≤ C_rc * ((2 : ℝ) ^ n * r)⁻¹) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 (ρ n) y‖ ≤ C_rc * ((2 : ℝ) ^ n * r) ^ (-2 : ℝ)) :=
    fun n => hrad ζ.1 (r := (2 : ℝ) ^ n * r) (by positivity)
  have hsplit : (∑ j : Fin N, F (x j).1) - (N : ℝ) * ∫ η : Sphere d, F η.1 ∂(σ d) =
      ((∑ j : Fin N, χ0 (x j).1 * F (x j).1) - (N : ℝ) * ∫ η : Sphere d, χ0 η.1 * F η.1 ∂(σ d)) +
      (∑ n ∈ Finset.range K, ((∑ j : Fin N, χ n (x j).1 * F (x j).1) -
        (N : ℝ) * ∫ η : Sphere d, χ n η.1 * F η.1 ∂(σ d))) +
      ((∑ j : Fin N, χ_out (x j).1 * F (x j).1) - (N : ℝ) * ∫ η : Sphere d, χ_out η.1 * F η.1 ∂(σ d)) := by
    have h1 : ∀ y : E d, F y = χ0 y * F y + (∑ n ∈ Finset.range K, χ n y * F y) + χ_out y * F y := fun y => by
      rw [← Finset.sum_mul, ← add_mul, ← add_mul, hpart y, one_mul]
    have hint : ∀ (g : E d → ℝ), Continuous g → Integrable (fun η : Sphere d => g η.1 * F η.1) (σ d) := fun g hg =>
      ((hg.mul hF.continuous).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hs1 : ∑ j : Fin N, F (x j).1 = (∑ j : Fin N, χ0 (x j).1 * F (x j).1) +
        (∑ n ∈ Finset.range K, ∑ j : Fin N, χ n (x j).1 * F (x j).1) +
        (∑ j : Fin N, χ_out (x j).1 * F (x j).1) := by
      conv_lhs => arg 2; ext j; rw [h1 (x j).1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have hs2 : ∫ η : Sphere d, F η.1 ∂(σ d) = (∫ η : Sphere d, χ0 η.1 * F η.1 ∂(σ d)) +
        (∑ n ∈ Finset.range K, ∫ η : Sphere d, χ n η.1 * F η.1 ∂(σ d)) +
        (∫ η : Sphere d, χ_out η.1 * F η.1 ∂(σ d)) := by
      have hcd0 : Continuous χ0 := (contDiff_const.sub (hρ_all 0).1).continuous
      have hcdn : ∀ n, Continuous (χ n) := fun n => ((hρ_all n).1.sub (hρ_all (n + 1)).1).continuous
      have hcdo : Continuous χ_out := (hρ_all K).1.continuous
      have hsum_i : Integrable (fun η : Sphere d => ∑ n ∈ Finset.range K, χ n η.1 * F η.1) (σ d) :=
        integrable_finsetSum _ fun n _ => hint (χ n) (hcdn n)
      calc ∫ η : Sphere d, F η.1 ∂(σ d)
          = ∫ η : Sphere d, (χ0 η.1 * F η.1 + (∑ n ∈ Finset.range K, χ n η.1 * F η.1) + χ_out η.1 * F η.1) ∂(σ d) :=
              integral_congr_ae (Eventually.of_forall fun η => h1 η.1)
        _ = (∫ η : Sphere d, (χ0 η.1 * F η.1 + ∑ n ∈ Finset.range K, χ n η.1 * F η.1) ∂(σ d)) +
              ∫ η : Sphere d, χ_out η.1 * F η.1 ∂(σ d) :=
              integral_add ((hint χ0 hcd0).add hsum_i) (hint χ_out hcdo)
        _ = (∫ η : Sphere d, χ0 η.1 * F η.1 ∂(σ d)) +
              (∫ η : Sphere d, (∑ n ∈ Finset.range K, χ n η.1 * F η.1) ∂(σ d)) +
              ∫ η : Sphere d, χ_out η.1 * F η.1 ∂(σ d) := by
              rw [integral_add (hint χ0 hcd0) hsum_i]
        _ = _ := by rw [integral_finsetSum _ fun n _ => hint (χ n) (hcdn n)]
    have hB_grp : (∑ n ∈ Finset.range K, ∑ j : Fin N, χ n (x j).1 * F (x j).1) -
        (N : ℝ) * ∑ n ∈ Finset.range K, ∫ η : Sphere d, χ n η.1 * F η.1 ∂(σ d) =
        ∑ n ∈ Finset.range K, ((∑ j : Fin N, χ n (x j).1 * F (x j).1) -
          (N : ℝ) * ∫ η : Sphere d, χ n η.1 * F η.1 ∂(σ d)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hs1, hs2]; linarith
  -- Bound 1: inner core `χ0 * F` on `B(ζ, 2 r)`
  have hcore_bd : |(∑ j : Fin N, χ0 (x j).1 * F (x j).1) - (N : ℝ) * ∫ η : Sphere d, χ0 η.1 * F η.1 ∂(σ d)| ≤
      C_shell * M * t ^ (d - 1) := by
    have h2r_pos : 0 < 2 * r := by positivity
    have h2r_14 : 2 * r ≤ 1 / 4 := by linarith
    have hχ0_cd : ContDiff ℝ 2 χ0 := (contDiff_const.sub (hρ_all 0).1).of_le (by simp)
    have h2r_inv : r⁻¹ = 2 * (2 * r)⁻¹ := by field_simp [hr_pos.ne']
    have h2r_m2 : r ^ (-2 : ℝ) = 4 * (2 * r) ^ (-2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hr_pos.le]; norm_num; ring
    have hmul := norm_iteratedFDeriv_mul_le_two hχ0_cd hF (Bf := 4 * K_cut) (Bg := 4 * M) (r := 2 * r)
      (by positivity) (by positivity) h2r_pos
      (fun y => by
        rw [abs_of_nonneg (by linarith [((hρ_all 0).2.1 y).2])]; dsimp [K_cut]; linarith [((hρ_all 0).2.1 y).1])
      (fun y => by
        have hfd : fderiv ℝ χ0 y = -fderiv ℝ (ρ 0) y :=
          fderiv_const_sub ((hρ_all 0).1.differentiable (by simp) y)
        rw [hfd, norm_neg]
        refine ((hρ_all 0).2.2.2.2.1 y).trans ?_
        rw [pow_zero, one_mul, h2r_inv]; dsimp [K_cut]; nlinarith [inv_pos.mpr h2r_pos])
      (fun y => by
        have hd2 : iteratedFDeriv ℝ 2 χ0 y = -iteratedFDeriv ℝ 2 (ρ 0) y :=
          iteratedFDeriv_const_sub_two ((hρ_all 0).1.contDiffAt.of_le (by simp))
        rw [hd2, norm_neg]
        refine ((hρ_all 0).2.2.2.2.2 y).trans ?_
        rw [pow_zero, one_mul, h2r_m2]; dsimp [K_cut]; nlinarith [Real.rpow_pos_of_pos h2r_pos (-2 : ℝ)])
      (fun y => (hF0 y).trans (by
        have hexp : Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        nlinarith))
      (fun y => (hF1 y).trans (by
        have hexp : Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        calc M * r⁻¹ * Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2))
            ≤ M * r⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 2 * M * (2 * r)⁻¹ := by rw [mul_one, h2r_inv]; ring
          _ ≤ (4 * M) * (2 * r)⁻¹ := by nlinarith [inv_pos.mpr h2r_pos]))
      (fun y => (hF2 y).trans (by
        have hexp : Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        calc M * r ^ (-2 : ℝ) * Real.exp (-(R * ‖y - ζ.1‖) ^ 2 / (c_g * t ^ 2))
            ≤ M * r ^ (-2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (4 * M) * (2 * r) ^ (-2 : ℝ) := by rw [mul_one, h2r_m2]; ring))
    have hcc := hC12 hN hx ζ (r := 2 * r) (B := 4 * ((4 * K_cut) * (4 * M))) h2r_pos h2r_14 (by positivity)
      (hχ0_cd.mul hF)
      (fun η hη => by dsimp [χ0]; rw [(hρ_all 0).2.2.2.1 η.1 (by rw [pow_zero, one_mul]; exact hη.le), sub_self, zero_mul])
      hmul.1 hmul.2.1 hmul.2.2
    have h1r : 1 + (2 * r) / hScale d N ≤ 4 * t := by
      have hEq : (2 * r) / hScale d N = 2 * t := by dsimp [r, R, R_scale]; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
      rw [hEq]; linarith
    have hpow : (1 + (2 * r) / hScale d N) ^ (d - 1) ≤ (4 * t) ^ (d - 1) :=
      pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) h1r (d - 1)
    calc _ ≤ C12 * (4 * ((4 * K_cut) * (4 * M))) * (4 * t) ^ (d - 1) :=
          hcc.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = C_shell * M * t ^ (d - 1) := by dsimp [C_shell]; rw [mul_pow]; ring
  -- Bound 2: each dyadic annulus `χ n * F` for `n ∈ Finset.range K`
  have hann_bd : ∀ n ∈ Finset.range K,
      |(∑ j : Fin N, χ n (x j).1 * F (x j).1) - (N : ℝ) * ∫ η : Sphere d, χ n η.1 * F η.1 ∂(σ d)| ≤
        C_ann_c * C_ann * M * t ^ (d - 1) * (1 / 2 : ℝ) ^ n := fun n hn =>
    sphere_gauss_annulus_bound hd hc_g hC12_pos hCrc_pos hC12 hCann hN hx ζ ht1 hM hF hF0 hF1 hF2 hK_le hρ_all
      (Finset.mem_range.mp hn)
  -- Bound 3: outer region `χ_out * F` via `sphere_global_count_bound`
  have hout_bd : |(∑ j : Fin N, χ_out (x j).1 * F (x j).1) - (N : ℝ) * ∫ η : Sphere d, χ_out η.1 * F η.1 ∂(σ d)| ≤
      C_glob * (300 * K_cut) * C_out * M * t ^ (d - 1) :=
    sphere_gauss_outer_bound hd hc_g hCglob_pos hCrc_pos hCglob hCout hN hx ζ ht1 htR hM hF hF0 hF1 hF2 hK_ge (hρ_all K)
  -- Combine core + dyadic annuli (geometric sum `≤ 2`) + outer region
  have hgeom : ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    have heq : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) := by ring
    rw [heq]; linarith only [hnn]
  have hann_sum : |∑ n ∈ Finset.range K, ((∑ j : Fin N, χ n (x j).1 * F (x j).1) -
      (N : ℝ) * ∫ η : Sphere d, χ n η.1 * F η.1 ∂(σ d))| ≤ 2 * C_ann_c * C_ann * M * t ^ (d - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.range K, _
        ≤ ∑ n ∈ Finset.range K, (C_ann_c * C_ann * M * t ^ (d - 1) * (1 / 2 : ℝ) ^ n) :=
          Finset.sum_le_sum hann_bd
      _ = C_ann_c * C_ann * M * t ^ (d - 1) * ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n := by
          rw [← Finset.mul_sum]
      _ ≤ C_ann_c * C_ann * M * t ^ (d - 1) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * C_ann_c * C_ann * M * t ^ (d - 1) := by ring
  rw [hsplit]
  have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
    (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  refine (htri _ _ _).trans ?_
  calc _ ≤ C_shell * M * t ^ (d - 1) + 2 * C_ann_c * C_ann * M * t ^ (d - 1) +
        C_glob * (300 * K_cut) * C_out * M * t ^ (d - 1) := by
          linarith [hcore_bd, hann_sum, hout_bd]
    _ = C_sgc * M * t ^ (d - 1) := by dsimp [C_sgc]; ring

/-! ### Section 2: Ambient `C^2` Extension of `eaMicroPush` -/

private lemma eaChart0Inv_norm_lt_half_of_close (d : ℕ) (hd : 2 ≤ d)
    {x : E d} (hx : ‖x - (e0 d).1‖ ≤ 1 / 4) :
    0 < x.ofLp 0 ∧ ‖eaChart0Inv d hd x‖ < 1 / 2 := by
  have he0_0 : ((e0 d).1).ofLp 0 = 1 := by simp [e0, EuclideanSpace.single]
  have he0_nz : ∀ j : Fin (d + 1), j ≠ 0 → ((e0 d).1).ofLp j = 0 := fun j hj => by
    simp [e0, EuclideanSpace.single, hj]
  have h0_sub : |x.ofLp 0 - 1| ≤ 1 / 4 := by
    have h := PiLp.norm_apply_le (x - (e0 d).1) (0 : Fin (d + 1))
    rw [PiLp.sub_apply, he0_0, Real.norm_eq_abs] at h; exact h.trans hx
  have hx0_ge : (3 / 4 : ℝ) ≤ x.ofLp 0 := by linarith [(abs_le.mp h0_sub).1]
  have hxd_le : |x.ofLp ⟨d, by omega⟩| ≤ 1 / 4 := by
    have h := PiLp.norm_apply_le (x - (e0 d).1) ⟨d, by omega⟩
    have hne : (⟨d, by omega⟩ : Fin (d + 1)) ≠ 0 := by
      intro heq; have := congrArg Fin.val heq; simp only [Fin.val_zero] at this; omega
    rw [PiLp.sub_apply, he0_nz _ hne, sub_zero, Real.norm_eq_abs] at h; exact h.trans hx
  have hmid_sq : rSq d hd (eaChart0Inv d hd x) ≤ (1 / 4 : ℝ) ^ 2 := by
    have h1 : rSq d hd (eaChart0Inv d hd x) =
        ∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 := by
      unfold rSq; refine Finset.sum_congr rfl fun i _ => ?_
      rw [eaChart0Inv_coord_mid d hd x i]
    have h2 : ∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 ≤ ‖x - (e0 d).1‖ ^ 2 := by
      rw [norm_sq_amb_eq d hd (x - (e0 d).1)]
      have hmid_eq : ∑ i : Fin (d - 1), ((x - (e0 d).1).ofLp ⟨i.1 + 1, by omega⟩) ^ 2 =
          ∑ i : Fin (d - 1), (x.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) ≠ 0 := by
          intro heq; have := congrArg Fin.val heq; simp only [Fin.val_zero] at this; omega
        rw [PiLp.sub_apply, he0_nz _ hne, sub_zero]
      rw [hmid_eq]
      nlinarith [sq_nonneg ((x - (e0 d).1).ofLp 0), sq_nonneg ((x - (e0 d).1).ofLp ⟨d, by omega⟩)]
    rw [h1]; exact h2.trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hatan_le : |Real.arctan (x.ofLp ⟨d, by omega⟩ / x.ofLp 0)| ≤ 1 / 3 := by
    have hdiv : |x.ofLp ⟨d, by omega⟩ / x.ofLp 0| ≤ 1 / 3 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < x.ofLp 0), div_le_iff₀ (by linarith)]
      linarith
    -- `|arctan y| ≤ |y|` by MVT on `arctan` (`deriv arctan t = (1 + t^2)⁻¹ ≤ 1`)
    have hlip : |Real.arctan (x.ofLp ⟨d, by omega⟩ / x.ofLp 0) - Real.arctan 0| ≤
        1 * |x.ofLp ⟨d, by omega⟩ / x.ofLp 0 - 0| := by
      have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan)
        (fun t _ => (Real.hasDerivAt_arctan t).differentiableAt)
        (fun t _ => by
          have hpos : 0 < 1 + t ^ 2 := by positivity
          have hle : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t))
          rw [(Real.hasDerivAt_arctan t).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
          simpa [one_div] using hle)
        convex_univ (mem_univ (0 : ℝ)) (mem_univ (x.ofLp ⟨d, by omega⟩ / x.ofLp 0))
      simpa only [Real.norm_eq_abs] using h
    rw [Real.arctan_zero, sub_zero, sub_zero, one_mul] at hlip
    exact hlip.trans hdiv
  have hnorm_sq : ‖eaChart0Inv d hd x‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_ed_eq_rSq_add_sq d hd, eaChart0Inv_coord_last d hd x]
    have hsq : (Real.arctan (x.ofLp ⟨d, by omega⟩ / x.ofLp 0)) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hatan_le 2
    have hnum : (1 / 4 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2 < (1 / 2 : ℝ) ^ 2 := by norm_num
    linarith
  refine ⟨by linarith, ?_⟩
  nlinarith [norm_nonneg (eaChart0Inv d hd x)]

private lemma eaChart0_sub_e0_le_tenth (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 16) :
    ‖eaChart0 d hd u - (e0 d).1‖ < 1 / 10 := by
  have hu_le : ‖u‖ ≤ 1 / 2 := by linarith
  have hnorm1 : ‖eaChart0 d hd u‖ = 1 := eaChart0_norm d hd hu_le
  have he0_1 : ‖(e0 d).1‖ = 1 := norm_sphere_val (e0 d)
  have hsq : ‖eaChart0 d hd u - (e0 d).1‖ ^ 2 = 2 - 2 * (eaChart0 d hd u).ofLp 0 := by
    have h1 := norm_sub_sq_real (eaChart0 d hd u) (e0 d).1
    have hin : inner ℝ (eaChart0 d hd u) (e0 d).1 = (eaChart0 d hd u).ofLp 0 := by
      rw [e0, EuclideanSpace.inner_single_right]; simp
    rw [hnorm1, he0_1, hin] at h1; linarith
  rw [eaChart0_coord_zero d hd u] at hsq
  have hrSq_nn : 0 ≤ rSq d hd u := rSq_nonneg d hd u
  have hsum : rSq d hd u + (u.ofLp ⟨d - 1, by omega⟩) ^ 2 < (1 / 16 : ℝ) ^ 2 := by
    rw [← norm_sq_ed_eq_rSq_add_sq d hd u]
    have h := pow_lt_pow_left₀ hu (norm_nonneg u) (by norm_num : 2 ≠ 0)
    exact h
  have hsqrt : 1 - rSq d hd u ≤ Real.sqrt (1 - rSq d hd u) := by
    have h1r_nn : 0 ≤ 1 - rSq d hd u := by nlinarith [sq_nonneg (u.ofLp ⟨d - 1, by omega⟩)]
    have hsq_le : (1 - rSq d hd u) ^ 2 ≤ 1 - rSq d hd u := by nlinarith
    calc 1 - rSq d hd u = Real.sqrt ((1 - rSq d hd u) ^ 2) := (Real.sqrt_sq h1r_nn).symm
      _ ≤ Real.sqrt (1 - rSq d hd u) := Real.sqrt_le_sqrt hsq_le
  have hcos : 1 - (u.ofLp ⟨d - 1, by omega⟩) ^ 2 / 2 ≤ Real.cos (u.ofLp ⟨d - 1, by omega⟩) := by
    let θ := u.ofLp ⟨d - 1, by omega⟩
    have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have hsq1 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this; linarith
    have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    rw [h2]; linarith
  have hprod : 1 - (rSq d hd u + (u.ofLp ⟨d - 1, by omega⟩) ^ 2) ≤
      Real.sqrt (1 - rSq d hd u) * Real.cos (u.ofLp ⟨d - 1, by omega⟩) := by
    have h1 : 0 ≤ 1 - rSq d hd u := by nlinarith [sq_nonneg (u.ofLp ⟨d - 1, by omega⟩)]
    have h2 : 0 ≤ 1 - (u.ofLp ⟨d - 1, by omega⟩) ^ 2 / 2 := by nlinarith
    calc 1 - (rSq d hd u + (u.ofLp ⟨d - 1, by omega⟩) ^ 2)
        ≤ (1 - rSq d hd u) * (1 - (u.ofLp ⟨d - 1, by omega⟩) ^ 2 / 2) := by
          nlinarith [sq_nonneg (u.ofLp ⟨d - 1, by omega⟩)]
      _ ≤ Real.sqrt (1 - rSq d hd u) * Real.cos (u.ofLp ⟨d - 1, by omega⟩) :=
          mul_le_mul hsqrt hcos h2 (Real.sqrt_nonneg _)
  have hnum : (1 / 16 : ℝ) ^ 2 < (1 / 10 : ℝ) ^ 2 / 2 := by norm_num
  have hlt : ‖eaChart0 d hd u - (e0 d).1‖ ^ 2 < (1 / 10 : ℝ) ^ 2 := by linarith
  nlinarith [norm_nonneg (eaChart0 d hd u - (e0 d).1)]

/-- Second-order chain-rule norm bound at a single point `y`. -/
private lemma norm_iteratedFDeriv_comp_two_le {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {g : E₂ → E₃} {f : E₁ → E₂} {y : E₁}
    (hg : ContDiffAt ℝ 2 g (f y)) (hf : ContDiffAt ℝ 2 f y) :
    ‖iteratedFDeriv ℝ 2 (g ∘ f) y‖ ≤
      ‖iteratedFDeriv ℝ 2 g (f y)‖ * ‖fderiv ℝ f y‖ ^ 2 +
        ‖fderiv ℝ g (f y)‖ * ‖iteratedFDeriv ℝ 2 f y‖ := by
  have h1 : fderiv ℝ (g ∘ f) =ᶠ[𝓝 y] fun z => (fderiv ℝ g (f z)).comp (fderiv ℝ f z) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (hg.eventually (by decide)),
      hf.eventually (by decide)] with z hgz hfz
    have hgz' : ContDiffAt ℝ 2 g (f z) := hgz
    exact ((hgz'.differentiableAt (by norm_num)).hasFDerivAt.comp z
      (hfz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hd_g : HasFDerivAt (fun z => fderiv ℝ g (f z))
      ((fderiv ℝ (fderiv ℝ g) (f y)).comp (fderiv ℝ f y)) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hd_f : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hd_g.clm_comp hd_f
  rw [← norm_fderiv_fderiv_eq, h1.fderiv_eq, hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(fderiv ℝ g (f y)).comp (fderiv ℝ (fderiv ℝ f) y v) +
      ((fderiv ℝ (fderiv ℝ g) (f y)).comp (fderiv ℝ f y) v).comp (fderiv ℝ f y)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have hA : ‖(fderiv ℝ g (f y)).comp (fderiv ℝ (fderiv ℝ f) y v)‖ ≤
      ‖fderiv ℝ g (f y)‖ * ‖iteratedFDeriv ℝ 2 f y‖ * ‖v‖ := by
    calc ‖(fderiv ℝ g (f y)).comp (fderiv ℝ (fderiv ℝ f) y v)‖
        ≤ ‖fderiv ℝ g (f y)‖ * ‖fderiv ℝ (fderiv ℝ f) y v‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ g (f y)‖ * (‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ f) y).le_opNorm v) (norm_nonneg _)
      _ = ‖fderiv ℝ g (f y)‖ * ‖iteratedFDeriv ℝ 2 f y‖ * ‖v‖ := by
          rw [norm_fderiv_fderiv_eq]; ring
  have hB : ‖((fderiv ℝ (fderiv ℝ g) (f y)).comp (fderiv ℝ f y) v).comp (fderiv ℝ f y)‖ ≤
      ‖iteratedFDeriv ℝ 2 g (f y)‖ * ‖fderiv ℝ f y‖ ^ 2 * ‖v‖ := by
    calc ‖((fderiv ℝ (fderiv ℝ g) (f y)).comp (fderiv ℝ f y) v).comp (fderiv ℝ f y)‖
        ≤ ‖fderiv ℝ (fderiv ℝ g) (f y) (fderiv ℝ f y v)‖ * ‖fderiv ℝ f y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) (f y)‖ * ‖fderiv ℝ f y v‖) * ‖fderiv ℝ f y‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) (f y)).le_opNorm _) (norm_nonneg _)
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) (f y)‖ * (‖fderiv ℝ f y‖ * ‖v‖)) * ‖fderiv ℝ f y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((fderiv ℝ f y).le_opNorm v) (norm_nonneg (fderiv ℝ (fderiv ℝ g) (f y)))) (norm_nonneg (fderiv ℝ f y))
      _ = ‖iteratedFDeriv ℝ 2 g (f y)‖ * ‖fderiv ℝ f y‖ ^ 2 * ‖v‖ := by
          rw [norm_fderiv_fderiv_eq]; ring
  linarith

private lemma vExt_g_deriv_bounds {d : ℕ} (hd : 2 ≤ d)
    {Ci1 Ci2 M_ch : ℝ}
    (hCi1_pos : 0 < Ci1) (hMch_ge1 : 1 ≤ M_ch)
    (hCi1_le : Ci1 ≤ M_ch) (hCi2_le : Ci2 ≤ M_ch)
    (hCi1 : ∀ y ∈ Metric.closedBall (EuclideanSpace.single 0 1 : E d) (1 / 4), ‖iteratedFDeriv ℝ 1 (eaChart0Inv d hd) y‖ ≤ Ci1)
    (hCi2 : ∀ y ∈ Metric.closedBall (EuclideanSpace.single 0 1 : E d) (1 / 4), ‖iteratedFDeriv ℝ 2 (eaChart0Inv d hd) y‖ ≤ Ci2)
    (U : E d ≃ₗᵢ[ℝ] E d)
    {y : E d} (hy : ‖U.symm y - (e0 d).1‖ < 1 / 4) :
    let g : E d → Ed d := fun z => eaChart0Inv d hd (U.symm z)
    ‖fderiv ℝ g y‖ ≤ M_ch ∧ ‖iteratedFDeriv ℝ 2 g y‖ ≤ M_ch := by
  dsimp only
  let g : E d → Ed d := fun z => eaChart0Inv d hd (U.symm z)
  have hUy_mem : U.symm y ∈ Metric.closedBall (EuclideanSpace.single 0 1) (1 / 4) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, e0] using hy.le
  have hg1 : ‖fderiv ℝ g y‖ ≤ M_ch := by
    have hcd : ContDiffAt ℝ 1 (eaChart0Inv d hd) (U.symm y) :=
      ((eaChart0Inv_contDiffOn d hd).contDiffAt
        ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
          (eaChart0Inv_norm_lt_half_of_close d hd hy.le).1)).of_le (by simp)
    have hfd : fderiv ℝ g y = (fderiv ℝ (eaChart0Inv d hd) (U.symm y)).comp U.symm.toContinuousLinearMap :=
      ((hcd.differentiableAt one_ne_zero).hasFDerivAt.comp y U.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hfd]
    calc ‖(fderiv ℝ (eaChart0Inv d hd) (U.symm y)).comp U.symm.toContinuousLinearMap‖
        ≤ ‖fderiv ℝ (eaChart0Inv d hd) (U.symm y)‖ * ‖U.symm.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Ci1 * 1 := by
          have h1 : ‖fderiv ℝ (eaChart0Inv d hd) (U.symm y)‖ ≤ Ci1 := by
            rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hCi1 (U.symm y) hUy_mem
          have h2 : ‖U.symm.toContinuousLinearMap‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact (U.symm.norm_map v).le
          exact mul_le_mul h1 h2 (norm_nonneg _) hCi1_pos.le
      _ ≤ M_ch := by linarith only [hCi1_le]
  have hg2 : ‖iteratedFDeriv ℝ 2 g y‖ ≤ M_ch := by
    have hcd : ContDiffAt ℝ 2 (eaChart0Inv d hd) (U.symm y) :=
      ((eaChart0Inv_contDiffOn d hd).contDiffAt
        ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
          (eaChart0Inv_norm_lt_half_of_close d hd hy.le).1)).of_le (by simp)
    have h2 := norm_iteratedFDeriv_comp_two_le (g := eaChart0Inv d hd)
      (f := (U.symm.toContinuousLinearMap : E d → E d)) hcd U.symm.toContinuousLinearMap.contDiff.contDiffAt
    have hfd1 : ‖fderiv ℝ (U.symm.toContinuousLinearMap : E d → E d) y‖ ≤ 1 := by
      rw [ContinuousLinearMap.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact (U.symm.norm_map v).le
    have hfd2 : ‖iteratedFDeriv ℝ 2 (U.symm.toContinuousLinearMap : E d → E d) y‖ = 0 := by
      rw [← norm_fderiv_fderiv_eq]
      have hf1 : fderiv ℝ (U.symm.toContinuousLinearMap : E d → E d) = fun _ => U.symm.toContinuousLinearMap :=
        funext fun _ => ContinuousLinearMap.fderiv _
      rw [hf1, fderiv_const_apply, norm_zero]
    change ‖iteratedFDeriv ℝ 2 (eaChart0Inv d hd ∘ (U.symm.toContinuousLinearMap : E d → E d)) y‖ ≤ M_ch
    refine h2.trans ?_
    rw [hfd2, mul_zero, add_zero]
    calc ‖iteratedFDeriv ℝ 2 (eaChart0Inv d hd) (U.symm y)‖ * ‖fderiv ℝ (U.symm.toContinuousLinearMap : E d → E d) y‖ ^ 2
        ≤ M_ch * 1 ^ 2 := mul_le_mul ((hCi2 (U.symm y) hUy_mem).trans hCi2_le)
            (pow_le_pow_left₀ (norm_nonneg _) hfd1 2) (sq_nonneg _) (by positivity)
      _ = M_ch := by ring
  exact ⟨hg1, hg2⟩

private lemma vExt_PQ_deriv_bounds {d : ℕ} (hd : 2 ≤ d)
    {Cu1 Cu2 Cu3 Ci1 Ci2 M_ch : ℝ}
    (hCi1_pos : 0 < Ci1) (hMch_ge1 : 1 ≤ M_ch)
    (hCu1_le : Cu1 ≤ M_ch) (hCu2_le : Cu2 ≤ M_ch) (hCu3_le : Cu3 ≤ M_ch)
    (hCi1_le : Ci1 ≤ M_ch) (hCi2_le : Ci2 ≤ M_ch)
    (hCu1 : ∀ u ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖iteratedFDeriv ℝ 1 (eaChart0 d hd) u‖ ≤ Cu1)
    (hCu2 : ∀ u ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖iteratedFDeriv ℝ 2 (eaChart0 d hd) u‖ ≤ Cu2)
    (hCu3 : ∀ u ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖iteratedFDeriv ℝ 3 (eaChart0 d hd) u‖ ≤ Cu3)
    (hCi1 : ∀ y ∈ Metric.closedBall (EuclideanSpace.single 0 1 : E d) (1 / 4), ‖iteratedFDeriv ℝ 1 (eaChart0Inv d hd) y‖ ≤ Ci1)
    (hCi2 : ∀ y ∈ Metric.closedBall (EuclideanSpace.single 0 1 : E d) (1 / 4), ‖iteratedFDeriv ℝ 2 (eaChart0Inv d hd) y‖ ≤ Ci2)
    (U : E d ≃ₗᵢ[ℝ] E d) {R T B : ℝ} {w : Ed d → Ed d}
    (hR : 0 < R) (hT : 0 < T) (hRT_ge1 : 1 ≤ R / T) (hB : 0 ≤ B)
    (hw : ContDiff ℝ 2 w)
    (hw0 : ∀ u : Ed d, ‖w u‖ ≤ B * T)
    (hw1 : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B)
    (hw2 : ∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T)
    (hg_cdAt : ∀ y : E d, ‖U.symm y - (e0 d).1‖ < 1 / 4 → ContDiffAt ℝ (⊤ : ℕ∞) (fun z => eaChart0Inv d hd (U.symm z)) y)
    {y : E d} (hy : ‖U.symm y - (e0 d).1‖ < 1 / 4) :
    let g : E d → Ed d := fun z => eaChart0Inv d hd (U.symm z)
    let P : E d → (Ed d →L[ℝ] E d) := fun z => fderiv ℝ (eaChart0 d hd) (g z)
    let Q : E d → Ed d := fun z => w (R • g z)
    ContDiffAt ℝ 2 P y ∧ ContDiffAt ℝ 2 Q y ∧
    ‖P y‖ ≤ M_ch ∧ ‖fderiv ℝ P y‖ ≤ M_ch ^ 2 ∧ ‖iteratedFDeriv ℝ 2 P y‖ ≤ 2 * M_ch ^ 3 ∧
    ‖Q y‖ ≤ B * T ∧ ‖fderiv ℝ Q y‖ ≤ M_ch * (B * T) * (R / T) ∧
    ‖iteratedFDeriv ℝ 2 Q y‖ ≤ 2 * M_ch ^ 2 * (B * T) * (R / T) ^ 2 := by
  dsimp only
  let g : E d → Ed d := fun z => eaChart0Inv d hd (U.symm z)
  have hg_lt : ‖g y‖ < 1 / 2 := (eaChart0Inv_norm_lt_half_of_close d hd hy.le).2
  have hgy_mem : g y ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hg_lt.le
  obtain ⟨hg1, hg2⟩ := vExt_g_deriv_bounds hd hCi1_pos hMch_ge1 hCi1_le hCi2_le hCi1 hCi2 U hy
  let P : E d → (Ed d →L[ℝ] E d) := fun z => fderiv ℝ (eaChart0 d hd) (g z)
  let Q : E d → Ed d := fun z => w (R • g z)
  have hP_cd : ContDiffAt ℝ 2 P y :=
    (((eaChart0_contDiffOn d hd).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using show ‖g y‖ < 3 / 4 by linarith only [hg_lt]))).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).comp y (hg_cdAt y hy) |>.of_le (by simp)
  have hQ_cd : ContDiffAt ℝ 2 Q y :=
    hw.contDiffAt.comp y (((hg_cdAt y hy).const_smul R).of_le (by simp))
  have hP0 : ‖P y‖ ≤ M_ch := by
    dsimp [P]; rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact (hCu1 (g y) hgy_mem).trans hCu1_le
  have hP_f1 : ‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) (g y)‖ ≤ M_ch := by
    rw [norm_fderiv_fderiv_eq]; exact (hCu2 (g y) hgy_mem).trans hCu2_le
  have hP_f2 : ‖iteratedFDeriv ℝ 2 (fderiv ℝ (eaChart0 d hd)) (g y)‖ ≤ M_ch := by
    have hEq : ‖iteratedFDeriv ℝ 2 (fderiv ℝ (eaChart0 d hd)) (g y)‖ =
        ‖iteratedFDeriv ℝ 3 (eaChart0 d hd) (g y)‖ := by
      conv_rhs => rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [hEq]; exact (hCu3 (g y) hgy_mem).trans hCu3_le
  have hP1 : ‖fderiv ℝ P y‖ ≤ M_ch ^ 2 := by
    have hda_df : DifferentiableAt ℝ (fderiv ℝ (eaChart0 d hd)) (g y) :=
      (((eaChart0_contDiffOn d hd).contDiffAt
        (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using show ‖g y‖ < 3 / 4 by linarith only [hg_lt]))).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
    have hfd : fderiv ℝ P y = (fderiv ℝ (fderiv ℝ (eaChart0 d hd)) (g y)).comp (fderiv ℝ g y) :=
      (hda_df.hasFDerivAt.comp y ((hg_cdAt y hy).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]
    calc ‖(fderiv ℝ (fderiv ℝ (eaChart0 d hd)) (g y)).comp (fderiv ℝ g y)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) (g y)‖ * ‖fderiv ℝ g y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_ch * M_ch := mul_le_mul hP_f1 hg1 (norm_nonneg _) (by positivity)
      _ = M_ch ^ 2 := by ring
  have hP2 : ‖iteratedFDeriv ℝ 2 P y‖ ≤ 2 * M_ch ^ 3 := by
    have hcd_df : ContDiffAt ℝ 2 (fderiv ℝ (eaChart0 d hd)) (g y) :=
      (((eaChart0_contDiffOn d hd).contDiffAt
        (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using show ‖g y‖ < 3 / 4 by linarith only [hg_lt]))).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).of_le (by simp)
    have h2 := norm_iteratedFDeriv_comp_two_le hcd_df ((hg_cdAt y hy).of_le (by simp))
    refine h2.trans ?_
    have h1 : ‖iteratedFDeriv ℝ 2 (fderiv ℝ (eaChart0 d hd)) (g y)‖ * ‖fderiv ℝ g y‖ ^ 2 ≤ M_ch * M_ch ^ 2 :=
      mul_le_mul hP_f2 (pow_le_pow_left₀ (norm_nonneg _) hg1 2) (sq_nonneg _) (by positivity)
    have h2' : ‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) (g y)‖ * ‖iteratedFDeriv ℝ 2 g y‖ ≤ M_ch * M_ch :=
      mul_le_mul hP_f1 hg2 (norm_nonneg _) (by positivity)
    nlinarith only [h1, h2', hMch_ge1]
  have hRg_cd : ContDiffAt ℝ 2 (fun z => R • g z) y := ((hg_cdAt y hy).const_smul R).of_le (by simp)
  have hRg1 : ‖fderiv ℝ (fun z => R • g z) y‖ ≤ R * M_ch := by
    have hfd : fderiv ℝ (fun z => R • g z) y = R • fderiv ℝ g y :=
      (((hg_cdAt y hy).differentiableAt (by simp)).hasFDerivAt.const_smul R).fderiv
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hg1 hR.le
  have hRg2 : ‖iteratedFDeriv ℝ 2 (fun z => R • g z) y‖ ≤ R * M_ch := by
    have hfd : iteratedFDeriv ℝ 2 (fun z => R • g z) y = R • iteratedFDeriv ℝ 2 g y :=
      iteratedFDeriv_const_smul_apply (f := g) (a := R) (x := y) (i := 2) ((hg_cdAt y hy).of_le (by simp))
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hg2 hR.le
  have hQ0 : ‖Q y‖ ≤ B * T := hw0 _
  have hQ1 : ‖fderiv ℝ Q y‖ ≤ M_ch * (B * T) * (R / T) := by
    have hfd : fderiv ℝ Q y = (fderiv ℝ w (R • g y)).comp (fderiv ℝ (fun z => R • g z) y) :=
      ((hw.differentiable (by norm_num) _).hasFDerivAt.comp y (hRg_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [hfd]
    calc ‖(fderiv ℝ w (R • g y)).comp (fderiv ℝ (fun z => R • g z) y)‖
        ≤ ‖fderiv ℝ w (R • g y)‖ * ‖fderiv ℝ (fun z => R • g z) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * (R * M_ch) := mul_le_mul (hw1 _) hRg1 (norm_nonneg _) hB
      _ = M_ch * (B * T) * (R / T) := by field_simp [hT.ne']
  have hQ2 : ‖iteratedFDeriv ℝ 2 Q y‖ ≤ 2 * M_ch ^ 2 * (B * T) * (R / T) ^ 2 := by
    have h2 := norm_iteratedFDeriv_comp_two_le (g := w) (f := fun z => R • g z) (hw.contDiffAt (x := R • g y)) hRg_cd
    change ‖iteratedFDeriv ℝ 2 (w ∘ fun z => R • g z) y‖ ≤ _
    refine h2.trans ?_
    have ht1 : ‖iteratedFDeriv ℝ 2 w (R • g y)‖ * ‖fderiv ℝ (fun z => R • g z) y‖ ^ 2 ≤ (B / T) * (R * M_ch) ^ 2 :=
      mul_le_mul (hw2 _) (pow_le_pow_left₀ (norm_nonneg _) hRg1 2) (sq_nonneg _) (by positivity)
    have ht2 : ‖fderiv ℝ w (R • g y)‖ * ‖iteratedFDeriv ℝ 2 (fun z => R • g z) y‖ ≤ B * (R * M_ch) :=
      mul_le_mul (hw1 _) hRg2 (norm_nonneg _) hB
    have hEq1 : (B / T) * (R * M_ch) ^ 2 = M_ch ^ 2 * (B * T) * (R / T) ^ 2 := by field_simp [hT.ne']
    have hEq2 : B * (R * M_ch) = M_ch * (B * T) * (R / T) := by field_simp [hT.ne']
    have hle2 : M_ch * (B * T) * (R / T) ≤ M_ch ^ 2 * (B * T) * (R / T) ^ 2 := by
      have hM : M_ch ≤ M_ch ^ 2 := by nlinarith only [hMch_ge1]
      have hR' : R / T ≤ (R / T) ^ 2 := by nlinarith only [hRT_ge1]
      calc M_ch * (B * T) * (R / T) = (B * T) * (M_ch * (R / T)) := by ring
        _ ≤ (B * T) * (M_ch ^ 2 * (R / T) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hM hR' (by positivity) (by positivity)) (by positivity)
        _ = M_ch ^ 2 * (B * T) * (R / T) ^ 2 := by ring
    linarith only [ht1, ht2, hEq1, hEq2, hle2]
  exact ⟨hP_cd, hQ_cd, hP0, hP1, hP2, hQ0, hQ1, hQ2⟩

private lemma vExt_Fraw_bounds {d : ℕ} (hd : 2 ≤ d)
    {Cu1 Cu2 Cu3 Ci1 Ci2 M_ch : ℝ}
    (hCi1_pos : 0 < Ci1) (hMch_ge1 : 1 ≤ M_ch)
    (hCu1_le : Cu1 ≤ M_ch) (hCu2_le : Cu2 ≤ M_ch) (hCu3_le : Cu3 ≤ M_ch)
    (hCi1_le : Ci1 ≤ M_ch) (hCi2_le : Ci2 ≤ M_ch)
    (hCu1 : ∀ u ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖iteratedFDeriv ℝ 1 (eaChart0 d hd) u‖ ≤ Cu1)
    (hCu2 : ∀ u ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖iteratedFDeriv ℝ 2 (eaChart0 d hd) u‖ ≤ Cu2)
    (hCu3 : ∀ u ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖iteratedFDeriv ℝ 3 (eaChart0 d hd) u‖ ≤ Cu3)
    (hCi1 : ∀ y ∈ Metric.closedBall (EuclideanSpace.single 0 1 : E d) (1 / 4), ‖iteratedFDeriv ℝ 1 (eaChart0Inv d hd) y‖ ≤ Ci1)
    (hCi2 : ∀ y ∈ Metric.closedBall (EuclideanSpace.single 0 1 : E d) (1 / 4), ‖iteratedFDeriv ℝ 2 (eaChart0Inv d hd) y‖ ≤ Ci2)
    (U : E d ≃ₗᵢ[ℝ] E d) {R T B : ℝ} {w : Ed d → Ed d}
    (hR : 0 < R) (hT : 0 < T) (hRT_ge1 : 1 ≤ R / T) (hB : 0 ≤ B)
    (hw : ContDiff ℝ 2 w)
    (hw0 : ∀ u : Ed d, ‖w u‖ ≤ B * T)
    (hw1 : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B)
    (hw2 : ∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T)
    (hg_cdAt : ∀ y : E d, ‖U.symm y - (e0 d).1‖ < 1 / 4 → ContDiffAt ℝ (⊤ : ℕ∞) (fun z => eaChart0Inv d hd (U.symm z)) y)
    {y : E d} (hy : ‖U.symm y - (e0 d).1‖ < 1 / 4) :
    let g : E d → Ed d := fun z => eaChart0Inv d hd (U.symm z)
    let F_raw : E d → E d := fun z => U (fderiv ℝ (eaChart0 d hd) (g z) (w (R • g z)))
    ‖F_raw y‖ ≤ 4 * M_ch ^ 3 * (B * T) ∧
    ‖fderiv ℝ F_raw y‖ ≤ 4 * M_ch ^ 3 * (B * T) * (R / T) ∧
    ‖iteratedFDeriv ℝ 2 F_raw y‖ ≤ 16 * M_ch ^ 3 * (B * T) * (R / T) ^ 2 := by
  dsimp only
  let g : E d → Ed d := fun z => eaChart0Inv d hd (U.symm z)
  let P : E d → (Ed d →L[ℝ] E d) := fun z => fderiv ℝ (eaChart0 d hd) (g z)
  let Q : E d → Ed d := fun z => w (R • g z)
  let F_raw : E d → E d := fun z => U (fderiv ℝ (eaChart0 d hd) (g z) (w (R • g z)))
  obtain ⟨hP_cd, hQ_cd, hP0, hP1, hP2, hQ0, hQ1, hQ2⟩ :=
    vExt_PQ_deriv_bounds hd hCi1_pos hMch_ge1 hCu1_le hCu2_le hCu3_le hCi1_le hCi2_le
      hCu1 hCu2 hCu3 hCi1 hCi2 U hR hT hRT_ge1 hB hw hw0 hw1 hw2 hg_cdAt hy
  let V_in : Set (E d) := {z : E d | ‖U.symm z - (e0 d).1‖ < 1 / 4}
  have hVin_open : IsOpen V_in := isOpen_lt ((U.symm.continuous.sub continuous_const).norm) continuous_const
  have hP_cdOn : ContDiffOn ℝ 2 P V_in := fun z hz => by
    have hgz : ‖g z‖ < 1 / 2 := (eaChart0Inv_norm_lt_half_of_close d hd hz.le).2
    exact ((((eaChart0_contDiffOn d hd).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using show ‖g z‖ < 3 / 4 by linarith only [hgz]))).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).comp z (hg_cdAt z hz) |>.of_le (by simp)).contDiffWithinAt
  have hQ_cdOn : ContDiffOn ℝ 2 Q V_in := fun z hz =>
    (hw.contDiffAt.comp z (((hg_cdAt z hz).const_smul R).of_le (by simp))).contDiffWithinAt
  let PQ : E d → E d := fun z => P z (Q z)
  have hF_eq_U : F_raw = (U.toContinuousLinearMap : E d → E d) ∘ PQ := rfl
  have hPQ_cd : ContDiffAt ℝ 2 PQ y := hP_cd.clm_apply hQ_cd
  have hPQ_bd : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k PQ y‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i P y‖ * ‖iteratedFDeriv ℝ (k - i) Q y‖ := fun k hk => by
    have h := norm_iteratedFDerivWithin_clm_apply hP_cdOn hQ_cdOn hVin_open.uniqueDiffOn hy (n := k) (by exact_mod_cast hk)
    simpa only [iteratedFDerivWithin_of_isOpen _ hVin_open hy] using h
  have hU_norm : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k F_raw y‖ = ‖iteratedFDeriv ℝ k PQ y‖ := fun k hk => by
    rw [hF_eq_U, ContinuousLinearMap.iteratedFDeriv_comp_left U.toContinuousLinearMap (hPQ_cd.of_le (by exact_mod_cast hk)) le_rfl]
    apply le_antisymm
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (iteratedFDeriv ℝ k PQ y)) fun m => ?_
      change ‖U (iteratedFDeriv ℝ k PQ y m)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousMultilinearMap.le_opNorm _ _
    · refine ContinuousMultilinearMap.opNorm_le_bound
          (norm_nonneg (U.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ k PQ y))) fun m => ?_
      have h1 : ‖iteratedFDeriv ℝ k PQ y m‖ =
          ‖U.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ k PQ y) m‖ := by
        change ‖iteratedFDeriv ℝ k PQ y m‖ = ‖U (iteratedFDeriv ℝ k PQ y m)‖
        exact (U.norm_map _).symm
      rw [h1]; exact ContinuousMultilinearMap.le_opNorm _ _
  have hBT_nn : 0 ≤ B * T := by positivity
  have hM2_ge : M_ch ≤ M_ch ^ 2 := by nlinarith only [hMch_ge1]
  have hM23 : M_ch ^ 2 ≤ M_ch ^ 3 := by nlinarith only [hMch_ge1, hM2_ge]
  have hM3_ge : M_ch ≤ M_ch ^ 3 := hM2_ge.trans hM23
  have hRt_le : R / T ≤ (R / T) ^ 2 := by nlinarith only [hRT_ge1]
  have h1_le : (1 : ℝ) ≤ (R / T) ^ 2 := by nlinarith only [hRT_ge1]
  have hM3BT_nn : 0 ≤ M_ch ^ 3 * (B * T) := mul_nonneg (by positivity) hBT_nn
  refine ⟨?_, ?_, ?_⟩
  · change ‖U (P y (Q y))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    calc ‖P y (Q y)‖ ≤ ‖P y‖ * ‖Q y‖ := (P y).le_opNorm _
      _ ≤ M_ch * (B * T) := mul_le_mul hP0 hQ0 (norm_nonneg _) (by positivity)
      _ ≤ M_ch ^ 3 * (B * T) := mul_le_mul_of_nonneg_right hM3_ge hBT_nn
      _ ≤ 4 * M_ch ^ 3 * (B * T) := by linarith only [hM3BT_nn]
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), hU_norm 1 (by omega)]
    refine (hPQ_bd 1 (by omega)).trans ?_
    have hsum1 : (∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i P y‖ *
        ‖iteratedFDeriv ℝ (1 - i) Q y‖) =
        ‖P y‖ * ‖fderiv ℝ Q y‖ + ‖fderiv ℝ P y‖ * ‖Q y‖ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
        Nat.sub_zero, Nat.sub_self, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
        norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
      simp only [Nat.cast_one, one_mul]
    rw [hsum1]
    have h1 : ‖P y‖ * ‖fderiv ℝ Q y‖ ≤ M_ch ^ 3 * (B * T) * (R / T) := by
      have ha := mul_le_mul hP0 hQ1 (norm_nonneg _) (by positivity)
      have hb := mul_le_mul_of_nonneg_right hM23 (mul_nonneg hBT_nn (by positivity : 0 ≤ R / T))
      linarith only [ha, hb]
    have h2 : ‖fderiv ℝ P y‖ * ‖Q y‖ ≤ M_ch ^ 3 * (B * T) * (R / T) := by
      have ha := mul_le_mul hP1 hQ0 (norm_nonneg _) (by positivity)
      have hb := mul_le_mul_of_nonneg_right hM23 hBT_nn
      have hc := mul_le_mul_of_nonneg_left hRT_ge1 hM3BT_nn
      linarith only [ha, hb, hc]
    have hnn := mul_nonneg hM3BT_nn (by positivity : 0 ≤ R / T)
    linarith only [h1, h2, hnn]
  · rw [hU_norm 2 le_rfl]
    refine (hPQ_bd 2 le_rfl).trans ?_
    have hsum2 : (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i P y‖ *
        ‖iteratedFDeriv ℝ (2 - i) Q y‖) =
        ‖P y‖ * ‖iteratedFDeriv ℝ 2 Q y‖ + 2 * ‖fderiv ℝ P y‖ * ‖fderiv ℝ Q y‖ +
          ‖iteratedFDeriv ℝ 2 P y‖ * ‖Q y‖ := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.choose_zero_right, Nat.choose_self, show (2 : ℕ).choose 1 = 2 by rfl,
        Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
        norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
      simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    rw [hsum2]
    have h1 : ‖P y‖ * ‖iteratedFDeriv ℝ 2 Q y‖ ≤ 2 * (M_ch ^ 3 * (B * T) * (R / T) ^ 2) := by
      have ha := mul_le_mul hP0 hQ2 (norm_nonneg _) (by positivity)
      linarith only [ha]
    have h2 : ‖fderiv ℝ P y‖ * ‖fderiv ℝ Q y‖ ≤ M_ch ^ 3 * (B * T) * (R / T) ^ 2 := by
      have ha := mul_le_mul hP1 hQ1 (norm_nonneg _) (by positivity)
      have hb := mul_le_mul_of_nonneg_left hRt_le hM3BT_nn
      linarith only [ha, hb]
    have h3 : ‖iteratedFDeriv ℝ 2 P y‖ * ‖Q y‖ ≤ 2 * (M_ch ^ 3 * (B * T) * (R / T) ^ 2) := by
      have ha := mul_le_mul hP2 hQ0 (norm_nonneg _) (by positivity)
      have hb := mul_le_mul_of_nonneg_left h1_le hM3BT_nn
      linarith only [ha, hb]
    have hnn := mul_nonneg hM3BT_nn (sq_nonneg (R / T))
    linarith only [h1, h2, h3, hnn]

/-- Ambient `C^2` extension of `eaMicroPush d hd U R w` from `Sphere d` to `E d` with
uniform `C^2` derivative bounds scaled by `T / R`. -/
theorem exists_vExt (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_v > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R T B : ℝ} {w : Ed d → Ed d},
      0 < R → 0 < T → T ≤ R / 16 → 0 ≤ B →
      ContDiff ℝ 2 w →
      (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
      (∀ u : Ed d, ‖w u‖ ≤ B * T) →
      (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
      (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
      ∃ vExt : E d → E d,
        ContDiff ℝ 2 vExt ∧
        (∀ ζ : Sphere d, vExt ζ.1 = eaMicroPush d hd U R w ζ) ∧
        (∀ y : E d, ‖vExt y‖ ≤ C_v * B * T) ∧
        (∀ y : E d, ‖fderiv ℝ vExt y‖ ≤ C_v * B * T * (T / R)⁻¹) ∧
        (∀ y : E d, ‖iteratedFDeriv ℝ 2 vExt y‖ ≤ C_v * B * T * (T / R) ^ (-2 : ℝ)) := by
  obtain ⟨θ, C_rc, hθ_cd, hθ_01, hθ_0, hθ_1, hCrc_pos, hrad⟩ := radial_step_deriv_bounds d
  obtain ⟨Cu1, hCu1_pos, hCu1⟩ := eaChart0_iteratedFDeriv_bound d hd 1
  obtain ⟨Cu2, hCu2_pos, hCu2⟩ := eaChart0_iteratedFDeriv_bound d hd 2
  obtain ⟨Cu3, hCu3_pos, hCu3⟩ := eaChart0_iteratedFDeriv_bound d hd 3
  obtain ⟨Ci1, hCi1_pos, hCi1⟩ := eaChart0Inv_iteratedFDeriv_bound d hd 1
  obtain ⟨Ci2, hCi2_pos, hCi2⟩ := eaChart0Inv_iteratedFDeriv_bound d hd 2
  let M_ch : ℝ := max 1 (max (max Cu1 (max Cu2 Cu3)) (max Ci1 Ci2))
  have hMch_ge1 : 1 ≤ M_ch := le_max_left _ _
  have hCu1_le : Cu1 ≤ M_ch := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCu2_le : Cu2 ≤ M_ch := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCu3_le : Cu3 ≤ M_ch := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCi1_le : Ci1 ≤ M_ch := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCi2_le : Ci2 ≤ M_ch := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let K_x : ℝ := 1 + 100 * C_rc
  let C_v : ℝ := 16 * K_x * M_ch ^ 3 * 16
  refine ⟨C_v, by positivity, fun U {R T B} {w} hR hT hTR hB hw hw_supp hw0 hw1 hw2 => ?_⟩
  have hRT_ge : (16 : ℝ) ≤ R / T := (le_div_iff₀ hT).mpr (by linarith)
  have hRT_ge1 : (1 : ℝ) ≤ R / T := by linarith
  have hTR_pos : 0 < T / R := div_pos hT hR
  have hTR_inv : (T / R)⁻¹ = R / T := inv_div T R
  have hTR_m2 : (T / R) ^ (-2 : ℝ) = (R / T) ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hTR_pos.le, Real.rpow_natCast, ← inv_pow, hTR_inv]
  -- Smooth cutoff `χ_ext` equal to `1` on `‖U.symm y - e0‖ ≤ 1/10`, `0` on `≥ 1/5`
  let ρ_ext : E d → ℝ := fun x => θ ((inner ℝ (x - (e0 d).1) (x - (e0 d).1) - (1 / 10 : ℝ) ^ 2) / (3 * (1 / 10 : ℝ) ^ 2))
  let χ0_ext : E d → ℝ := fun x => 1 - ρ_ext x
  obtain ⟨hρ_cd, hρ_01, hρ_0, hρ_1, hρ_d1, hρ_d2⟩ := hrad (e0 d).1 (r := 1 / 10) (by norm_num)
  dsimp only at hρ_cd hρ_01 hρ_0 hρ_1 hρ_d1 hρ_d2
  let χ_ext : E d → ℝ := fun y => χ0_ext (U.symm y)
  let g : E d → Ed d := fun y => eaChart0Inv d hd (U.symm y)
  let F_raw : E d → E d := fun y => U (fderiv ℝ (eaChart0 d hd) (g y) (w (R • g y)))
  let vExt : E d → E d := fun y => if ‖U.symm y - (e0 d).1‖ < 1 / 4 then χ_ext y • F_raw y else 0
  -- Note `fderiv (eaUnit U) u v = U (fderiv (eaChart0) u v)` for `‖u‖ < 3/4`
  have hU_fderiv : ∀ {u : Ed d}, ‖u‖ < 3 / 4 → ∀ v : Ed d,
      fderiv ℝ (eaUnit d hd U) u v = U (fderiv ℝ (eaChart0 d hd) u v) := fun {u} hu v => by
    have hda : DifferentiableAt ℝ (eaChart0 d hd) u :=
      ((eaChart0_contDiffOn d hd).differentiableOn (by simp) u
        (by simpa [Metric.mem_ball, dist_zero_right] using hu)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hu))
    have hfd : HasFDerivAt (eaUnit d hd U) (U.toContinuousLinearMap.comp (fderiv ℝ (eaChart0 d hd) u)) u :=
      U.toContinuousLinearMap.hasFDerivAt.comp u hda.hasFDerivAt
    rw [hfd.fderiv]; rfl
  -- Verify `vExt ζ.1 = eaMicroPush d hd U R w ζ` for all `ζ : Sphere d`
  have hagree : ∀ ζ : Sphere d, vExt ζ.1 = eaMicroPush d hd U R w ζ := fun ζ => by
    by_cases hmem : 0 < (U.symm ζ.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 2
    · by_cases hsmall : ‖R • eaChart0Inv d hd (U.symm ζ.1)‖ < T
      · have hg_16 : ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 16 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hsmall; nlinarith
        have hback : eaChart0 d hd (eaChart0Inv d hd (U.symm ζ.1)) = U.symm ζ.1 :=
          eaChart0_eaChart0Inv_of_pos d hd (by rw [U.symm.norm_map, norm_sphere_val]) hmem.1
        have hclose10 : ‖U.symm ζ.1 - (e0 d).1‖ < 1 / 10 := by
          rw [← hback]; exact eaChart0_sub_e0_le_tenth d hd hg_16
        have hclose14 : ‖U.symm ζ.1 - (e0 d).1‖ < 1 / 4 := by linarith
        have hχ1 : χ_ext ζ.1 = 1 := by
          dsimp only [χ_ext, χ0_ext, ρ_ext]; rw [hρ_0 (U.symm ζ.1) hclose10.le, sub_zero]
        dsimp only [vExt, F_raw, g]; simp only [hclose14, ↓reduceIte, hχ1, one_smul]
        unfold eaMicroPush; simp only [hmem, and_self, ↓reduceIte]
        have hlt34 : ‖R • eaChart0Inv d hd (U.symm ζ.1)‖ < 3 / 4 * R := by linarith
        rw [fderiv_eaMicro_eq_eaUnit d hd U hR hlt34, inv_smul_smul₀ hR.ne', hU_fderiv (by linarith)]
      · push Not at hsmall
        have hwz : w (R • eaChart0Inv d hd (U.symm ζ.1)) = 0 := hw_supp _ hsmall
        have hRHS : eaMicroPush d hd U R w ζ = 0 := by
          unfold eaMicroPush; simp only [hmem, and_self, hwz, map_zero, ite_self]
        rw [hRHS]; dsimp only [vExt, F_raw, g]; split_ifs
        · rw [hwz, map_zero, map_zero, smul_zero]
        · rfl
    · have hRHS : eaMicroPush d hd U R w ζ = 0 := by unfold eaMicroPush; simp only [hmem, ↓reduceIte]
      rw [hRHS]; dsimp only [vExt]; split_ifs with h14
      · exfalso; exact hmem (eaChart0Inv_norm_lt_half_of_close d hd h14.le)
      · rfl
  -- Smoothness on `V_in = {y | ‖U.symm y - e0‖ < 1/4}` and `V_out = {y | 1/5 < ‖U.symm y - e0‖}`
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_ext := (contDiff_const.sub hρ_cd).comp U.symm.toContinuousLinearMap.contDiff
  have hχ_bd : (∀ y, |χ_ext y| ≤ K_x) ∧ (∀ y, ‖fderiv ℝ χ_ext y‖ ≤ K_x) ∧ (∀ y, ‖iteratedFDeriv ℝ 2 χ_ext y‖ ≤ K_x) := by
    have hcomp_d : ∀ (k : ℕ) (y : E d), ‖iteratedFDeriv ℝ k χ_ext y‖ = ‖iteratedFDeriv ℝ k χ0_ext (U.symm y)‖ := fun k y => by
      have hcd0 : ContDiff ℝ k χ0_ext := (contDiff_const.sub hρ_cd).of_le (by simp)
      have hfd := ContinuousLinearMap.iteratedFDeriv_comp_right U.symm.toContinuousLinearMap hcd0 y le_rfl
      change ‖iteratedFDeriv ℝ k (χ0_ext ∘ U.symm.toContinuousLinearMap) y‖ = _
      rw [hfd]
      apply le_antisymm
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (iteratedFDeriv ℝ k χ0_ext (U.symm y))) fun m => ?_
        rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
        calc ‖iteratedFDeriv ℝ k χ0_ext (U.symm y) (fun i => U.symm (m i))‖
            ≤ ‖iteratedFDeriv ℝ k χ0_ext (U.symm y)‖ * ∏ i, ‖U.symm (m i)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ k χ0_ext (U.symm y)‖ * ∏ i, ‖m i‖ := by simp only [LinearIsometryEquiv.norm_map]
      · refine ContinuousMultilinearMap.opNorm_le_bound
            (norm_nonneg ((iteratedFDeriv ℝ k χ0_ext (U.symm y)).compContinuousLinearMap (fun _ => U.symm.toContinuousLinearMap))) fun m => ?_
        have h1 : iteratedFDeriv ℝ k χ0_ext (U.symm y) m =
            (iteratedFDeriv ℝ k χ0_ext (U.symm y)).compContinuousLinearMap (fun _ => U.symm.toContinuousLinearMap)
              (fun i => U (m i)) := by
          rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
          congr 1; funext i; exact (U.symm_apply_apply (m i)).symm
        rw [h1]
        calc _ ≤ ‖(iteratedFDeriv ℝ k χ0_ext (U.symm y)).compContinuousLinearMap (fun _ => U.symm.toContinuousLinearMap)‖ *
                ∏ i, ‖U (m i)‖ := ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖(iteratedFDeriv ℝ k χ0_ext (U.symm y)).compContinuousLinearMap (fun _ => U.symm.toContinuousLinearMap)‖ *
                ∏ i, ‖m i‖ := by rw [Finset.prod_congr rfl fun i _ => U.norm_map (m i)]
    refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
    · have h01y := hρ_01 (U.symm y)
      dsimp only [χ_ext, χ0_ext, ρ_ext, K_x]
      rw [abs_of_nonneg (by linarith [h01y.2])]
      linarith [h01y.1, hCrc_pos]
    · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), hcomp_d 1 y, norm_iteratedFDeriv_one (𝕜 := ℝ)]
      have hfd : fderiv ℝ χ0_ext (U.symm y) = -fderiv ℝ ρ_ext (U.symm y) :=
        fderiv_const_sub (hρ_cd.differentiable (by simp) (U.symm y))
      rw [hfd, norm_neg]
      refine (hρ_d1 (U.symm y)).trans ?_
      rw [show (1 / 10 : ℝ)⁻¹ = 10 by norm_num]; dsimp [K_x]; linarith
    · rw [hcomp_d 2 y]
      have hd2 : iteratedFDeriv ℝ 2 χ0_ext (U.symm y) = -iteratedFDeriv ℝ 2 ρ_ext (U.symm y) :=
        iteratedFDeriv_const_sub_two (hρ_cd.contDiffAt.of_le (by simp))
      rw [hd2, norm_neg]
      refine (hρ_d2 (U.symm y)).trans ?_
      rw [show (1 / 10 : ℝ) ^ (-2 : ℝ) = 100 by norm_num]; dsimp [K_x]; linarith
  -- Local `C^2` and derivative bounds for `g`, `F_raw`, and `vExt` on `V_in = {y | ‖U.symm y - e0‖ < 1/4}`
  have hg_cdAt : ∀ y : E d, ‖U.symm y - (e0 d).1‖ < 1 / 4 → ContDiffAt ℝ (⊤ : ℕ∞) g y := fun y hy => by
    have h0 : 0 < (U.symm y).ofLp 0 := (eaChart0Inv_norm_lt_half_of_close d hd hy.le).1
    have hopen : IsOpen {x : E d | 0 < x.ofLp 0} := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    exact ((eaChart0Inv_contDiffOn d hd).contDiffAt (hopen.mem_nhds h0)).comp y
      U.symm.toContinuousLinearMap.contDiff.contDiffAt
  have hFraw_cdAt : ∀ y : E d, ‖U.symm y - (e0 d).1‖ < 1 / 4 → ContDiffAt ℝ 2 F_raw y := fun y hy => by
    have hg_lt : ‖g y‖ < 1 / 2 := (eaChart0Inv_norm_lt_half_of_close d hd hy.le).2
    have hcd_df : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (eaChart0 d hd)) (g y) :=
      ((eaChart0_contDiffOn d hd).contDiffAt
        (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using show ‖g y‖ < 3 / 4 by linarith))).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)
    have h1 : ContDiffAt ℝ 2 (fun z => fderiv ℝ (eaChart0 d hd) (g z)) y :=
      (hcd_df.comp y (hg_cdAt y hy)).of_le (by simp)
    have h2 : ContDiffAt ℝ 2 (fun z => w (R • g z)) y :=
      hw.contDiffAt.comp y (((hg_cdAt y hy).const_smul R).of_le (by simp))
    exact U.toContinuousLinearMap.contDiff.contDiffAt.comp y (h1.clm_apply h2)
  have hvExt_ev_in : ∀ y : E d, ‖U.symm y - (e0 d).1‖ < 1 / 4 → vExt =ᶠ[𝓝 y] fun z => χ_ext z • F_raw z := fun y hy => by
    have hopen : IsOpen {z : E d | ‖U.symm z - (e0 d).1‖ < 1 / 4} :=
      isOpen_lt ((U.symm.continuous.sub continuous_const).norm) continuous_const
    exact Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => by
      have hz' : ‖U.symm z - (e0 d).1‖ < 1 / 4 := hz
      dsimp only [vExt]; simp only [hz', ↓reduceIte]
  have hvExt_ev_out : ∀ y : E d, 1 / 5 < ‖U.symm y - (e0 d).1‖ → vExt =ᶠ[𝓝 y] 0 := fun y hy => by
    have hopen : IsOpen {z : E d | 1 / 5 < ‖U.symm z - (e0 d).1‖} :=
      isOpen_lt continuous_const ((U.symm.continuous.sub continuous_const).norm)
    refine Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => ?_
    have hz' : 1 / 5 < ‖U.symm z - (e0 d).1‖ := hz
    dsimp only [vExt]; split_ifs with h14
    · have h0 : χ_ext z = 0 := by
        dsimp only [χ_ext, χ0_ext, ρ_ext]; rw [hρ_1 (U.symm z) (by linarith [hz']), sub_self]
      rw [h0, zero_smul]; rfl
    · rfl
  have hvExt_cd : ContDiff ℝ 2 vExt := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : ‖U.symm y - (e0 d).1‖ < 1 / 4
    · exact ((hχ_cd.contDiffAt.of_le (by simp)).smul (hFraw_cdAt y hy)).congr_of_eventuallyEq (hvExt_ev_in y hy)
    · push Not at hy
      exact contDiffAt_const.congr_of_eventuallyEq (hvExt_ev_out y (by linarith))
  -- Pointwise derivative bounds on `vExt` for `y` with `‖U.symm y - e0‖ < 1/4`
  have hFraw_bd : ∀ y : E d, ‖U.symm y - (e0 d).1‖ < 1 / 4 →
      ‖F_raw y‖ ≤ 4 * M_ch ^ 3 * (B * T) ∧
      ‖fderiv ℝ F_raw y‖ ≤ 4 * M_ch ^ 3 * (B * T) * (R / T) ∧
      ‖iteratedFDeriv ℝ 2 F_raw y‖ ≤ 16 * M_ch ^ 3 * (B * T) * (R / T) ^ 2 := fun y hy =>
    vExt_Fraw_bounds hd hCi1_pos hMch_ge1 hCu1_le hCu2_le hCu3_le hCi1_le hCi2_le
      hCu1 hCu2 hCu3 hCi1 hCi2 U hR hT hRT_ge1 hB hw hw0 hw1 hw2 hg_cdAt hy
  -- Combine `χ_ext` and `F_raw` for global `C^2` bounds on `vExt`
  have hv_all : ∀ y : E d,
      ‖vExt y‖ ≤ C_v * B * T ∧
      ‖fderiv ℝ vExt y‖ ≤ C_v * B * T * (T / R)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 vExt y‖ ≤ C_v * B * T * (T / R) ^ (-2 : ℝ) := fun y => by
    by_cases hy : ‖U.symm y - (e0 d).1‖ < 1 / 4
    · have hFr := hFraw_bd y hy
      have hev := hvExt_ev_in y hy
      have hsmul_le : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k vExt y‖ ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ_ext y‖ * ‖iteratedFDeriv ℝ (k - i) F_raw y‖ := by
        intro k hk
        let V_in : Set (E d) := {z : E d | ‖U.symm z - (e0 d).1‖ < 1 / 4}
        have hVin_open : IsOpen V_in := isOpen_lt ((U.symm.continuous.sub continuous_const).norm) continuous_const
        have hFraw_on : ContDiffOn ℝ 2 F_raw V_in := fun z hz => (hFraw_cdAt z hz).contDiffWithinAt
        rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
        have h := norm_iteratedFDerivWithin_smul_le (hχ_cd.contDiffOn.of_le (by simp)) hFraw_on
          hVin_open.uniqueDiffOn hy (n := k) (by exact_mod_cast hk)
        simpa only [iteratedFDerivWithin_of_isOpen _ hVin_open hy] using h
      have hBT_nn : 0 ≤ B * T := by positivity
      have hM3_nn : 0 ≤ M_ch ^ 3 := by positivity
      have hKx_nn : 0 ≤ K_x := by positivity
      have hRt_le : R / T ≤ (R / T) ^ 2 := by nlinarith only [hRT_ge1]
      have h1_le : (1 : ℝ) ≤ (R / T) ^ 2 := by nlinarith only [hRT_ge1]
      have hbase_nn : 0 ≤ K_x * M_ch ^ 3 * (B * T) := mul_nonneg (mul_nonneg hKx_nn hM3_nn) hBT_nn
      rw [hTR_inv, hTR_m2]
      refine ⟨?_, ?_, ?_⟩
      · rw [hev.eq_of_nhds, norm_smul, Real.norm_eq_abs]
        calc |χ_ext y| * ‖F_raw y‖ ≤ K_x * (4 * M_ch ^ 3 * (B * T)) :=
              mul_le_mul (hχ_bd.1 y) hFr.1 (norm_nonneg _) hKx_nn
          _ ≤ C_v * B * T := by dsimp only [C_v]; linarith only [hbase_nn]
      · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        refine (hsmul_le 1 (by omega)).trans ?_
        have hsum1 : (∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i χ_ext y‖ *
            ‖iteratedFDeriv ℝ (1 - i) F_raw y‖) =
            |χ_ext y| * ‖fderiv ℝ F_raw y‖ + ‖fderiv ℝ χ_ext y‖ * ‖F_raw y‖ := by
          rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
            Nat.sub_zero, Nat.sub_self, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
            norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
          simp only [Nat.cast_one, one_mul, Real.norm_eq_abs]
        rw [hsum1]
        have h1 : |χ_ext y| * ‖fderiv ℝ F_raw y‖ ≤ K_x * (4 * M_ch ^ 3 * (B * T) * (R / T)) :=
          mul_le_mul (hχ_bd.1 y) hFr.2.1 (norm_nonneg _) hKx_nn
        have h2 : ‖fderiv ℝ χ_ext y‖ * ‖F_raw y‖ ≤ K_x * (4 * M_ch ^ 3 * (B * T)) :=
          mul_le_mul (hχ_bd.2.1 y) hFr.1 (norm_nonneg _) hKx_nn
        have h2' : K_x * (4 * M_ch ^ 3 * (B * T)) ≤ 4 * (K_x * M_ch ^ 3 * (B * T)) * (R / T) := by
          have := mul_le_mul_of_nonneg_left hRT_ge1 hbase_nn; linarith only [this]
        have hnn := mul_nonneg hbase_nn (by positivity : 0 ≤ R / T)
        dsimp only [C_v]; linarith only [h1, h2, h2', hnn]
      · refine (hsmul_le 2 le_rfl).trans ?_
        have hsum2 : (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i χ_ext y‖ *
            ‖iteratedFDeriv ℝ (2 - i) F_raw y‖) =
            |χ_ext y| * ‖iteratedFDeriv ℝ 2 F_raw y‖ + 2 * ‖fderiv ℝ χ_ext y‖ * ‖fderiv ℝ F_raw y‖ +
              ‖iteratedFDeriv ℝ 2 χ_ext y‖ * ‖F_raw y‖ := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
            Nat.choose_zero_right, Nat.choose_self, show (2 : ℕ).choose 1 = 2 by rfl,
            Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
            norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
          simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, Real.norm_eq_abs]
        rw [hsum2]
        have h1 : |χ_ext y| * ‖iteratedFDeriv ℝ 2 F_raw y‖ ≤ K_x * (16 * M_ch ^ 3 * (B * T) * (R / T) ^ 2) :=
          mul_le_mul (hχ_bd.1 y) hFr.2.2 (norm_nonneg _) hKx_nn
        have h2 : ‖fderiv ℝ χ_ext y‖ * ‖fderiv ℝ F_raw y‖ ≤ K_x * (4 * M_ch ^ 3 * (B * T) * (R / T)) :=
          mul_le_mul (hχ_bd.2.1 y) hFr.2.1 (norm_nonneg _) hKx_nn
        have h3 : ‖iteratedFDeriv ℝ 2 χ_ext y‖ * ‖F_raw y‖ ≤ K_x * (4 * M_ch ^ 3 * (B * T)) :=
          mul_le_mul (hχ_bd.2.2 y) hFr.1 (norm_nonneg _) hKx_nn
        have h2' : K_x * (4 * M_ch ^ 3 * (B * T) * (R / T)) ≤ 4 * (K_x * M_ch ^ 3 * (B * T)) * (R / T) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hRt_le hbase_nn; linarith only [this]
        have h3' : K_x * (4 * M_ch ^ 3 * (B * T)) ≤ 4 * (K_x * M_ch ^ 3 * (B * T)) * (R / T) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1_le hbase_nn; linarith only [this]
        have hnn := mul_nonneg hbase_nn (sq_nonneg (R / T))
        dsimp only [C_v]; linarith only [h1, h2, h3, h2', h3', hnn]
    · push Not at hy
      have hev := hvExt_ev_out y (by linarith)
      refine ⟨by rw [hev.eq_of_nhds, Pi.zero_apply, norm_zero]; positivity,
        by rw [hev.fderiv_eq, show (0 : E d → E d) = fun _ => (0 : E d) from rfl, fderiv_const_apply, norm_zero]; positivity,
        by rw [(EventuallyEq.iteratedFDeriv ℝ hev 2).eq_of_nhds]
           have h0 : iteratedFDeriv ℝ 2 (0 : E d → E d) y = 0 := by
             rw [show (0 : E d → E d) = fun _ => (0 : E d) from rfl, iteratedFDeriv_succ_const]; rfl
           rw [h0, norm_zero]; positivity⟩
  exact ⟨vExt, hvExt_cd, hagree, fun y => (hv_all y).1, fun y => (hv_all y).2.1, fun y => (hv_all y).2.2⟩

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
