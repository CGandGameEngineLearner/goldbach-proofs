import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailFarMed
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailPart

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailFarMed
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailPart

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailNear

/-! ### Section 1: Modular Tile Half-1, Tile Half-2, and Outer Remainder Bounds -/

/-- Polymorphic second-order `iteratedFDeriv` invariance under subtracting a constant. -/
private lemma iteratedFDeriv_sub_const_two {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (y : E') :
    iteratedFDeriv ℝ 2 (fun z => f z - c) y = iteratedFDeriv ℝ 2 f y := by
  have h1 := iteratedFDeriv_sub_apply (f := f) (g := fun _ => c) (x := y) (i := 2) hf.contDiffAt contDiffAt_const
  have h0 : iteratedFDeriv ℝ 2 (fun _ : E' => c) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
  have hfeq : (fun z => f z - c) = f - fun _ => c := rfl
  rw [hfeq, h1, h0, sub_zero]

/-- Polymorphic first derivative of a constant multiple `w ↦ c * g w`. -/
private lemma fderiv_const_mul_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {g : E' → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (z v : E') :
    fderiv ℝ (fun w => c * g w) z v = c * fderiv ℝ g z v := by
  have hdg : DifferentiableAt ℝ g z :=
    (hg.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero z
  rw [(hdg.hasFDerivAt.const_mul c).fderiv]; rfl

/-- Polymorphic second derivative of a constant multiple `u ↦ c * g u`. -/
private lemma iteratedFDeriv_two_const_mul_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {g : E' → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (z v w : E') :
    iteratedFDeriv ℝ 2 (fun u => c * g u) z ![v, w] = c * iteratedFDeriv ℝ 2 g z ![v, w] := by
  have h := iteratedFDeriv_const_smul_apply (f := g) (a := c) (x := z) (i := 2)
    (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hfeq : (fun u => c * g u) = c • g := rfl
  rw [hfeq, h]; rfl

/-- Norm of the second `iteratedFDeriv` equals norm of `fderiv (fderiv f)`. -/
private lemma norm_iteratedFDeriv_two_eq {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E' → F') (x : E') :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

/-- Pointwise `C^2` Leibniz product bound at a single point `y` with scale `r > 0`. -/
private lemma mul_C2_at_point {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f g : E' → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {Bf Bg r : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hr : 0 < r) {y : E'}
    (hf0 : |f y| ≤ Bf) (hf1 : ‖fderiv ℝ f y‖ ≤ Bf * r⁻¹) (hf2 : ‖iteratedFDeriv ℝ 2 f y‖ ≤ Bf * r ^ (-2 : ℝ))
    (hg0 : |g y| ≤ Bg) (hg1 : ‖fderiv ℝ g y‖ ≤ Bg * r⁻¹) (hg2 : ‖iteratedFDeriv ℝ 2 g y‖ ≤ Bg * r ^ (-2 : ℝ)) :
    |f y * g y| ≤ 4 * Bf * Bg ∧
    ‖fderiv ℝ (fun u => f u * g u) y‖ ≤ 4 * Bf * Bg * r⁻¹ ∧
    ‖iteratedFDeriv ℝ 2 (fun u => f u * g u) y‖ ≤ 4 * Bf * Bg * r ^ (-2 : ℝ) := by
  have hmul : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun u => f u * g u) y‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
        ‖iteratedFDeriv ℝ (k - i) g y‖ := fun k hk => by
    have hk' : ((k : ℕ∞) : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by
      change ((k : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞); exact_mod_cast hk
    simpa [smul_eq_mul] using norm_iteratedFDeriv_smul_le hf hg y hk'
  have hr2 : r⁻¹ * r⁻¹ = r ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast, ← inv_pow, sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    have h0 := mul_le_mul hf0 hg0 (abs_nonneg _) hBf
    linarith only [h0, mul_nonneg hBf hBg]
  · have hhm1 := hmul 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hhm1
    change ‖iteratedFDeriv ℝ 1 (fun u => f u * g u) y‖ ≤
      ‖iteratedFDeriv ℝ 0 f y‖ * ‖iteratedFDeriv ℝ 1 g y‖ +
      ‖iteratedFDeriv ℝ 1 f y‖ * ‖iteratedFDeriv ℝ 0 g y‖ at hhm1
    simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs] at hhm1
    have h1 := mul_le_mul hf0 hg1 (norm_nonneg _) hBf
    have h2 := mul_le_mul hf1 hg0 (abs_nonneg _) (mul_nonneg hBf (inv_nonneg.mpr hr.le))
    have hnn : 0 ≤ Bf * Bg * r⁻¹ := mul_nonneg (mul_nonneg hBf hBg) (inv_nonneg.mpr hr.le)
    linarith only [hhm1, h1, h2, hnn]
  · have hhm2 := hmul 2 le_rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      show Nat.choose 2 1 = 2 by rfl, Nat.cast_ofNat] at hhm2
    change ‖iteratedFDeriv ℝ 2 (fun u => f u * g u) y‖ ≤
      ‖iteratedFDeriv ℝ 0 f y‖ * ‖iteratedFDeriv ℝ 2 g y‖ +
      2 * ‖iteratedFDeriv ℝ 1 f y‖ * ‖iteratedFDeriv ℝ 1 g y‖ +
      ‖iteratedFDeriv ℝ 2 f y‖ * ‖iteratedFDeriv ℝ 0 g y‖ at hhm2
    simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs] at hhm2
    have h1 := mul_le_mul hf0 hg2 (norm_nonneg _) hBf
    have h2 := mul_le_mul hf1 hg1 (norm_nonneg _) (mul_nonneg hBf (inv_nonneg.mpr hr.le))
    have h3 := mul_le_mul hf2 hg0 (abs_nonneg _) (mul_nonneg hBf (Real.rpow_nonneg hr.le _))
    have h2' : (Bf * r⁻¹) * (Bg * r⁻¹) = Bf * Bg * r ^ (-2 : ℝ) := by rw [← hr2]; ring
    linarith only [hhm2, h1, h2, h3, h2']

/-- Half-1 bound on a single tile `χ_m` supported in `B(z_m, r_tile)` (`r_tile = r_mul * (t / R) ≤ 1/4`). -/
lemma near_tile_half1_bound {d N : ℕ} (_hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    {C12 M_sh M_chi C_v T t B r_mul : ℝ}
    (hC12_pos : 0 < C12) (hMsh_pos : 0 < M_sh) (hMchi_pos : 0 < M_chi) (hCv_pos : 0 < C_v)
    (ht1 : 1 ≤ t) (htT : t < T) (hB : 0 ≤ B) (hrmul1 : 1 ≤ r_mul)
    (hC12 : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (z0 : Sphere d) {r B' : ℝ}, 0 < r → r ≤ 1 / 4 → 0 ≤ B' →
        ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
          (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → F ζ.1 = 0) →
          (∀ y : E d, |F y| ≤ B') → (∀ y : E d, ‖fderiv ℝ F y‖ ≤ B' * r⁻¹) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ B' * r ^ (-2 : ℝ)) →
          |sphDisc d N x F| ≤ C12 * B' * (1 + r / hScale d N) ^ (d - 1))
    {z_m : Sphere d} {H_all χ_m va : E d → ℝ}
    (hH_cd : ContDiff ℝ 2 H_all) (hχ_cd : ContDiff ℝ 2 χ_m) (hva_cd : ContDiff ℝ 2 va)
    (hχ_zero : ∀ y : E d, ‖y‖ ≤ 3 / 4 → χ_m y = 0)
    (hrtile_14 : r_mul * (t / R_scale d N) ≤ 1 / 4)
    (hχ_supp : ∀ y : E d, r_mul * (t / R_scale d N) < ‖y - z_m.1‖ → χ_m y = 0)
    (hH0 : ∀ ζ : Sphere d, |H_all ζ.1| ≤ M_sh * t⁻¹)
    (hH1 : ∀ ζ : Sphere d, ‖fderiv ℝ H_all ζ.1‖ ≤ M_sh * t⁻¹ * (t / R_scale d N)⁻¹)
    (hH2 : ∀ ζ : Sphere d, ‖iteratedFDeriv ℝ 2 H_all ζ.1‖ ≤ M_sh * t⁻¹ * (t / R_scale d N) ^ (-2 : ℝ))
    (hχ0 : ∀ y, |χ_m y| ≤ M_chi)
    (hχ1 : ∀ y, ‖fderiv ℝ χ_m y‖ ≤ M_chi * (t / R_scale d N)⁻¹)
    (hχ2 : ∀ y, ‖iteratedFDeriv ℝ 2 χ_m y‖ ≤ M_chi * (t / R_scale d N) ^ (-2 : ℝ))
    (hva1 : ∀ y, ‖fderiv ℝ va y‖ ≤ C_v * B * T * (T / R_scale d N)⁻¹)
    (hva2 : ∀ y, ‖iteratedFDeriv ℝ 2 va y‖ ≤ C_v * B * T * (T / R_scale d N) ^ (-2 : ℝ)) :
    |sphDisc d N x (fun y => χ_m y * H_all y * (va y - va z_m.1))| ≤
      (C12 * (256 * ((r_mul ^ 2 * M_sh) * (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * (r_mul * C_v))))) *
        (2 * r_mul) ^ (d - 1)) * B * t ^ (d - 1) := by
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  have hT_pos : 0 < T := by linarith
  let r_t : ℝ := t / R
  have hrt_pos : 0 < r_t := div_pos ht_pos hR_pos
  have hTR_pos : 0 < T / R := div_pos hT_pos hR_pos
  let r_tile : ℝ := r_mul * r_t
  have hrtile_pos : 0 < r_tile := by positivity
  let ψ_m : E d → ℝ := fun y => χ_m y * (va y - va z_m.1)
  have hψm_cd : ContDiff ℝ 2 ψ_m := hχ_cd.mul (hva_cd.sub contDiff_const)
  have hψm_zero : ∀ y : E d, ‖y‖ ≤ 3 / 4 → ψ_m y = 0 := fun y hy => by dsimp [ψ_m]; rw [hχ_zero y hy, zero_mul]
  have hlip_va : ∀ y : E d, |va y - va z_m.1| ≤ (C_v * B * R) * ‖y - z_m.1‖ := fun y => by
    have hva1' : ∀ z : E d, ‖fderiv ℝ va z‖ ≤ C_v * B * R := fun z =>
      (hva1 z).trans_eq (by dsimp [R]; rw [inv_div]; field_simp [hT_pos.ne'])
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hva_cd.differentiable (by norm_num) z)
      (fun z _ => hva1' z) convex_univ (mem_univ z_m.1) (mem_univ y)
    simpa only [Real.norm_eq_abs] using h
  have hrm2_ge1 : 1 ≤ r_mul ^ 2 := one_le_pow₀ hrmul1
  have hrm_le2 : r_mul ≤ r_mul ^ 2 := by nlinarith
  have hrt_rtile_1 : r_t⁻¹ = r_mul * r_tile⁻¹ := by dsimp [r_tile]; field_simp [hrt_pos.ne', (by linarith : r_mul ≠ 0)]
  have hrt_rtile_2 : r_t ^ (-2 : ℝ) = r_mul ^ 2 * r_tile ^ (-2 : ℝ) := by
    dsimp [r_tile]; rw [Real.mul_rpow (by linarith) hrt_pos.le]
    have h1 : r_mul ^ 2 * r_mul ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast r_mul 2, ← Real.rpow_add (by linarith)]; norm_num
    calc r_t ^ (-2 : ℝ) = 1 * r_t ^ (-2 : ℝ) := (one_mul _).symm
      _ = (r_mul ^ 2 * r_mul ^ (-2 : ℝ)) * r_t ^ (-2 : ℝ) := by rw [h1]
      _ = _ := by ring
  let Bv : ℝ := r_mul ^ 2 * (r_mul * C_v * B * t)
  let M_ψm : ℝ := 4 * (r_mul ^ 2 * M_chi) * Bv
  have hψm_bd : (∀ y, |ψ_m y| ≤ M_ψm) ∧ (∀ y, ‖fderiv ℝ ψ_m y‖ ≤ M_ψm * r_tile⁻¹) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 ψ_m y‖ ≤ M_ψm * r_tile ^ (-2 : ℝ)) := by
    have hzero_out : ∀ y : E d, r_tile < ‖y - z_m.1‖ → ψ_m =ᶠ[𝓝 y] 0 := fun y hy =>
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hy) fun z hz => by
        dsimp [ψ_m]; rw [hχ_supp z hz, zero_mul]
    have hpt : ∀ y : E d, ‖y - z_m.1‖ ≤ r_tile →
        |ψ_m y| ≤ M_ψm ∧ ‖fderiv ℝ ψ_m y‖ ≤ M_ψm * r_tile⁻¹ ∧ ‖iteratedFDeriv ℝ 2 ψ_m y‖ ≤ M_ψm * r_tile ^ (-2 : ℝ) := fun y hy => by
      have hc0 : |χ_m y| ≤ r_mul ^ 2 * M_chi :=
        (hχ0 y).trans (le_mul_of_one_le_left hMchi_pos.le hrm2_ge1)
      have hc1 : ‖fderiv ℝ χ_m y‖ ≤ (r_mul ^ 2 * M_chi) * r_tile⁻¹ :=
        (hχ1 y).trans (by
          rw [hrt_rtile_1]
          calc M_chi * (r_mul * r_tile⁻¹) = r_mul * (M_chi * r_tile⁻¹) := by ring
            _ ≤ r_mul ^ 2 * (M_chi * r_tile⁻¹) := mul_le_mul_of_nonneg_right hrm_le2 (by positivity)
            _ = (r_mul ^ 2 * M_chi) * r_tile⁻¹ := by ring)
      have hc2 : ‖iteratedFDeriv ℝ 2 χ_m y‖ ≤ (r_mul ^ 2 * M_chi) * r_tile ^ (-2 : ℝ) :=
        (hχ2 y).trans_eq (by rw [hrt_rtile_2]; ring)
      have hv0' : |va y - va z_m.1| ≤ Bv := by
        calc |va y - va z_m.1| ≤ (C_v * B * R) * r_tile := (hlip_va y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
          _ = r_mul * C_v * B * t := by dsimp [r_tile, r_t]; field_simp [hR_pos.ne']
          _ ≤ Bv := le_mul_of_one_le_left (by positivity) hrm2_ge1
      have hv1' : ‖fderiv ℝ (fun z => va z - va z_m.1) y‖ ≤ Bv * r_tile⁻¹ := by
        rw [fderiv_sub_const]
        calc ‖fderiv ℝ va y‖ ≤ C_v * B * T * (T / R)⁻¹ := hva1 y
          _ = C_v * B * t * r_t⁻¹ := by dsimp only [r_t]; rw [inv_div, inv_div]; field_simp [hT_pos.ne', ht_pos.ne', hR_pos.ne']
          _ = (r_mul * C_v * B * t) * r_tile⁻¹ := by rw [hrt_rtile_1]; ring
          _ ≤ Bv * r_tile⁻¹ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hrm2_ge1) (by positivity)
      have hv2' : ‖iteratedFDeriv ℝ 2 (fun z => va z - va z_m.1) y‖ ≤ Bv * r_tile ^ (-2 : ℝ) := by
        rw [iteratedFDeriv_sub_const_two hva_cd (va z_m.1) y]
        have hTR2 : (T / R) ^ (-2 : ℝ) = R ^ 2 / T ^ 2 := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hTR_pos.le, Real.rpow_natCast, div_pow, inv_div]
        have hrt2' : r_t ^ (-2 : ℝ) = R ^ 2 / t ^ 2 := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hrt_pos.le, Real.rpow_natCast]
          dsimp only [r_t]; rw [div_pow, inv_div]
        have hle : C_v * B * T * (T / R) ^ (-2 : ℝ) ≤ C_v * B * t * r_t ^ (-2 : ℝ) := by
          calc C_v * B * T * (T / R) ^ (-2 : ℝ) = C_v * B * R ^ 2 / T := by rw [hTR2]; field_simp [hT_pos.ne']
            _ ≤ C_v * B * R ^ 2 / t := div_le_div_of_nonneg_left (by positivity) ht_pos htT.le
            _ = C_v * B * t * r_t ^ (-2 : ℝ) := by rw [hrt2']; field_simp [ht_pos.ne']
        refine (hva2 y).trans (hle.trans ?_)
        rw [hrt_rtile_2]
        have hrm3 : r_mul ^ 2 ≤ r_mul ^ 2 * r_mul := le_mul_of_one_le_right (sq_nonneg _) hrmul1
        calc C_v * B * t * (r_mul ^ 2 * r_tile ^ (-2 : ℝ))
            = r_mul ^ 2 * (C_v * B * t * r_tile ^ (-2 : ℝ)) := by ring
          _ ≤ (r_mul ^ 2 * r_mul) * (C_v * B * t * r_tile ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hrm3 (by positivity)
          _ = Bv * r_tile ^ (-2 : ℝ) := by dsimp [Bv]; ring
      exact mul_C2_at_point hχ_cd (hva_cd.sub contDiff_const) (by positivity) (by positivity) hrtile_pos
        hc0 hc1 hc2 hv0' hv1' hv2'
    refine ⟨fun y => if hy : ‖y - z_m.1‖ ≤ r_tile then (hpt y hy).1 else by
        rw [(hzero_out y (not_le.mp hy)).eq_of_nhds, Pi.zero_apply, abs_zero]; positivity,
      fun y => if hy : ‖y - z_m.1‖ ≤ r_tile then (hpt y hy).2.1 else by
        rw [(hzero_out y (not_le.mp hy)).fderiv_eq]
        change ‖fderiv ℝ (fun _ : E d => (0 : ℝ)) y‖ ≤ _
        rw [fderiv_const_apply, norm_zero]; positivity,
      fun y => if hy : ‖y - z_m.1‖ ≤ r_tile then (hpt y hy).2.2 else by
        rw [(EventuallyEq.iteratedFDeriv ℝ (hzero_out y (not_le.mp hy)) 2).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
        change ‖iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y‖ ≤ _; rw [h0, norm_zero]; positivity⟩
  have hH_rt := radProj_mul_contDiff_bounds hH_cd hψm_cd hψm_zero
    (M_H := r_mul ^ 2 * M_sh * t⁻¹) (M_ψ := M_ψm) (r := r_tile)
    (by positivity) (by positivity) hrtile_pos (by linarith)
    (fun ζ => (hH0 ζ).trans ((le_mul_of_one_le_left (by positivity : 0 ≤ M_sh * t⁻¹) hrm2_ge1).trans_eq (by ring)))
    (fun ζ => (hH1 ζ).trans (by
      rw [hrt_rtile_1]
      calc M_sh * t⁻¹ * (r_mul * r_tile⁻¹) = r_mul * (M_sh * t⁻¹ * r_tile⁻¹) := by ring
        _ ≤ r_mul ^ 2 * (M_sh * t⁻¹ * r_tile⁻¹) := mul_le_mul_of_nonneg_right hrm_le2 (by positivity)
        _ = r_mul ^ 2 * M_sh * t⁻¹ * r_tile⁻¹ := by ring))
    (fun ζ => (hH2 ζ).trans_eq (by rw [hrt_rtile_2]; ring))
    hψm_bd.1 hψm_bd.2.1 hψm_bd.2.2
  let F1 : E d → ℝ := fun y => if 1 / 2 < ‖y‖ then H_all (radProj y) * ψ_m y else 0
  have hF1_eq : ∀ ζ : Sphere d, F1 ζ.1 = χ_m ζ.1 * H_all ζ.1 * (va ζ.1 - va z_m.1) := fun ζ =>
    (hH_rt.2.1 ζ).trans (by dsimp only [ψ_m]; ring)
  have hdisc_eq : sphDisc d N x (fun y => χ_m y * H_all y * (va y - va z_m.1)) = sphDisc d N x F1 := by
    unfold sphDisc
    rw [Finset.sum_congr rfl fun j _ => (hF1_eq (x j)).symm,
      integral_congr_ae (Eventually.of_forall fun η => (hF1_eq η).symm)]
  have hcc := hC12 hN hx z_m (r := r_tile) (B' := 256 * (r_mul ^ 2 * M_sh * t⁻¹ * M_ψm))
    hrtile_pos hrtile_14 (by positivity) hH_rt.1
    (fun ζ hζ => by change F1 ζ.1 = 0; rw [hF1_eq ζ, hχ_supp ζ.1 hζ, zero_mul, zero_mul])
    hH_rt.2.2.1 hH_rt.2.2.2.1 hH_rt.2.2.2.2
  have h1r : 1 + r_tile / hScale d N ≤ (2 * r_mul) * t := by
    have hEq : r_tile / hScale d N = r_mul * t := by
      dsimp [r_tile, r_t, R, R_scale]; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
    rw [hEq]; nlinarith
  have hpow : (1 + r_tile / hScale d N) ^ (d - 1) ≤ ((2 * r_mul) * t) ^ (d - 1) :=
    pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) h1r (d - 1)
  rw [hdisc_eq]
  calc |sphDisc d N x F1| ≤ C12 * (256 * (r_mul ^ 2 * M_sh * t⁻¹ * M_ψm)) * ((2 * r_mul) * t) ^ (d - 1) :=
        hcc.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = (C12 * (256 * ((r_mul ^ 2 * M_sh) * (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * (r_mul * C_v))))) *
          (2 * r_mul) ^ (d - 1)) * B * t ^ (d - 1) := by
        dsimp [M_ψm, Bv]; rw [mul_pow]; field_simp [ht_pos.ne']

/-- Helper (`C^2` bounds for `H_m` on a single tile `χ_m`), split out of `near_tile_half2_bound`
to keep every lemma well within default heartbeats. -/
private lemma near_tile_half2_Hm_bounds {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    {C12 Cs M_chi t r_mul : ℝ}
    (hC12_pos : 0 < C12) (hCs_pos : 0 < Cs) (hMchi_pos : 0 < M_chi)
    (ht1 : 1 ≤ t) (hrmul1 : 1 ≤ r_mul) (hrtile_14 : r_mul * (t / R_scale d N) ≤ 1 / 4)
    (hC12 : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (z0 : Sphere d) {r B' : ℝ}, 0 < r → r ≤ 1 / 4 → 0 ≤ B' →
        ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
          (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → F ζ.1 = 0) →
          (∀ y : E d, |F y| ≤ B') → (∀ y : E d, ‖fderiv ℝ F y‖ ≤ B' * r⁻¹) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ B' * r ^ (-2 : ℝ)) →
          |sphDisc d N x F| ≤ C12 * B' * (1 + r / hScale d N) ^ (d - 1))
    {f : E d → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_bd : ∀ k ≤ 5, 1 ≤ k → ∀ z : E d,
      ‖iteratedFDeriv ℝ k f z‖ ≤ Cs * t ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (8 * t ^ 2)))
    (a : Fin (d + 1)) {z_m : Sphere d} {χ_m : E d → ℝ}
    (hχ_cd : ContDiff ℝ 2 χ_m)
    (hχ_supp : ∀ y : E d, r_mul * (t / R_scale d N) < ‖y - z_m.1‖ → χ_m y = 0)
    (hχ0 : ∀ y, |χ_m y| ≤ M_chi)
    (hχ1 : ∀ y, ‖fderiv ℝ χ_m y‖ ≤ M_chi * (t / R_scale d N)⁻¹)
    (hχ2 : ∀ y, ‖iteratedFDeriv ℝ 2 χ_m y‖ ≤ M_chi * (t / R_scale d N) ^ (-2 : ℝ)) :
    let R := R_scale d N
    let r_t := t / R
    let g_a : E d → E d → ℝ := fun y z => fderiv ℝ f (R • (y - z)) (EuclideanSpace.single a 1)
    let H_m : E d → ℝ := fun z => sphDisc d N x (fun y => χ_m y * g_a y z)
    let K_h2 : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * C12 *
      (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * Cs * Real.exp (r_mul ^ 2 / 8))) * (2 * r_mul) ^ (d - 1)
    ContDiff ℝ 2 H_m ∧ ∀ z : E d,
      let E16 : ℝ := Real.exp (-((R * ‖z - z_m.1‖) ^ 2) / (16 * t ^ 2))
      |H_m z| ≤ K_h2 * t⁻¹ * E16 ∧
      ‖fderiv ℝ H_m z‖ ≤ K_h2 * t⁻¹ * r_t⁻¹ * E16 ∧
      ‖iteratedFDeriv ℝ 2 H_m z‖ ≤ K_h2 * t⁻¹ * r_t ^ (-2 : ℝ) * E16 := by
  intro R r_t g_a H_m K_h2
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  have hrt_pos : 0 < r_t := div_pos ht_pos hR_pos
  let r_tile : ℝ := r_mul * r_t
  have hrtile_pos : 0 < r_tile := by positivity
  have hsg := shift_grad_deriv_bounds hf_cd hR_pos a
  obtain ⟨hKm_cd, hKm0, hKm1, hKm2⟩ := weighted_shift_grad_contDiff_two hf_cd hR_pos a hχ_cd.continuous
  let Km : E d → E d → ℝ := fun z y => χ_m y * g_a y z
  obtain ⟨hHm_cd, hHm_d1, hHm_d2⟩ := sphDisc_contDiff_two x hKm_cd hKm0 hKm1 hKm2
  have hexp_shift : ∀ (y z : E d), ‖y - z_m.1‖ ≤ r_tile →
      Real.exp (-((R * ‖y - z‖) ^ 2) / (8 * t ^ 2)) ≤
        Real.exp (r_mul ^ 2 / 8) * Real.exp (-((R * ‖z - z_m.1‖) ^ 2) / (16 * t ^ 2)) := fun y z hy => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have htri : ‖z - z_m.1‖ ≤ ‖y - z‖ + r_tile := by
      calc ‖z - z_m.1‖ ≤ ‖z - y‖ + ‖y - z_m.1‖ := norm_sub_le_norm_sub_add_norm_sub z y z_m.1
        _ = ‖y - z‖ + ‖y - z_m.1‖ := by rw [norm_sub_rev]
        _ ≤ ‖y - z‖ + r_tile := by linarith
    have hsq : ‖z - z_m.1‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * r_tile ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2; nlinarith [sq_nonneg (‖y - z‖ - r_tile)]
    have hR_rt : R * r_tile = r_mul * t := by dsimp [r_tile, r_t]; field_simp [hR_pos.ne']
    have hsqR : (R * ‖z - z_m.1‖) ^ 2 ≤ 2 * (R * ‖y - z‖) ^ 2 + 2 * (r_mul * t) ^ 2 := by
      rw [mul_pow, mul_pow, ← hR_rt, mul_pow]; nlinarith [sq_nonneg R]
    have hdiv_le : (R * ‖z - z_m.1‖) ^ 2 / (16 * t ^ 2) - r_mul ^ 2 / 8 ≤ (R * ‖y - z‖) ^ 2 / (8 * t ^ 2) := by
      rw [div_sub_div _ _ (by positivity) (by norm_num : (8 : ℝ) ≠ 0), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos ht_pos]
    rw [neg_div, neg_div]
    linarith only [hdiv_le]
  have hrt_rtile_1 : r_t⁻¹ = r_mul * r_tile⁻¹ := by dsimp [r_tile]; field_simp [hrt_pos.ne', (by linarith : r_mul ≠ 0)]
  have hrt_rtile_2 : r_t ^ (-2 : ℝ) = r_mul ^ 2 * r_tile ^ (-2 : ℝ) := by
    dsimp [r_tile]; rw [Real.mul_rpow (by linarith) hrt_pos.le]
    have h1 : r_mul ^ 2 * r_mul ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast r_mul 2, ← Real.rpow_add (by linarith)]; norm_num
    calc r_t ^ (-2 : ℝ) = 1 * r_t ^ (-2 : ℝ) := (one_mul _).symm
      _ = (r_mul ^ 2 * r_mul ^ (-2 : ℝ)) * r_t ^ (-2 : ℝ) := by rw [h1]
      _ = _ := by ring
  have h1r : 1 + r_tile / hScale d N ≤ (2 * r_mul) * t := by
    have hEq : r_tile / hScale d N = r_mul * t := by dsimp [r_tile, r_t, R, R_scale]; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
    rw [hEq]; nlinarith
  have hpow_tile : (1 + r_tile / hScale d N) ^ (d - 1) ≤ ((2 * r_mul) * t) ^ (d - 1) :=
    pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) h1r (d - 1)
  have ht_mul : t ^ (-(d : ℝ)) * t ^ (d - 1) = t⁻¹ := by
    rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht_pos, ← Real.rpow_neg_one t]
    congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hrt_inv : r_t⁻¹ = R / t := inv_div t R
  have hrt_m2 : r_t ^ (-2 : ℝ) = (R / t) ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hrt_pos.le, Real.rpow_natCast, ← inv_pow, hrt_inv]
  have hnormR : ∀ (y z : E d), ‖R • (y - z)‖ = R * ‖y - z‖ := fun y z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hpow_shift : ∀ (k : ℕ), R ^ k * t ^ (-((d : ℝ) - 1) - ((k + 1 : ℕ) : ℝ)) = t ^ (-(d : ℝ)) * (R / t) ^ k := fun k => by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast t k, ← Real.rpow_neg ht_pos.le]
    calc R ^ k * t ^ (-((d : ℝ) - 1) - ((k + 1 : ℕ) : ℝ))
        = R ^ k * (t ^ (-(d : ℝ)) * t ^ (-(k : ℝ))) := by rw [← Real.rpow_add ht_pos]; congr 2; push_cast; ring
      _ = _ := by ring
  have hp1 : R * t ^ (-((d : ℝ) - 1) - 2) = t ^ (-(d : ℝ)) * (R / t) := by
    have h := hpow_shift 1; rw [pow_one, pow_one, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num] at h; exact h
  have hp2 : R ^ 2 * t ^ (-((d : ℝ) - 1) - 3) = t ^ (-(d : ℝ)) * (R / t) ^ 2 := by
    have h := hpow_shift 2; rw [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] at h; exact h
  have hp3 : R ^ 3 * t ^ (-((d : ℝ) - 1) - 4) = t ^ (-(d : ℝ)) * (R / t) ^ 3 := by
    have h := hpow_shift 3; rw [show ((3 + 1 : ℕ) : ℝ) = 4 by norm_num] at h; exact h
  have hp4 : R ^ 4 * t ^ (-((d : ℝ) - 1) - 5) = t ^ (-(d : ℝ)) * (R / t) ^ 4 := by
    have h := hpow_shift 4; rw [show ((4 + 1 : ℕ) : ℝ) = 5 by norm_num] at h; exact h
  have hchi_disc : ∀ {z : E d} {M_q : ℝ} (hMq : 0 ≤ M_q) {q : E d → ℝ}, ContDiff ℝ 2 q →
      (∀ y, |q y| ≤ M_q * Real.exp (-((R * ‖y - z‖) ^ 2) / (8 * t ^ 2))) →
      (∀ y, ‖fderiv ℝ q y‖ ≤ M_q * r_t⁻¹ * Real.exp (-((R * ‖y - z‖) ^ 2) / (8 * t ^ 2))) →
      (∀ y, ‖iteratedFDeriv ℝ 2 q y‖ ≤ M_q * r_t ^ (-2 : ℝ) * Real.exp (-((R * ‖y - z‖) ^ 2) / (8 * t ^ 2))) →
      |sphDisc d N x (fun y => χ_m y * q y)| ≤
        C12 * (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * M_q * Real.exp (r_mul ^ 2 / 8))) *
          (2 * r_mul) ^ (d - 1) * t ^ (d - 1) * Real.exp (-((R * ‖z - z_m.1‖) ^ 2) / (16 * t ^ 2)) := by
    intro z M_q hMq q hq_cd hq0 hq1 hq2
    let Ez : ℝ := Real.exp (-((R * ‖z - z_m.1‖) ^ 2) / (16 * t ^ 2))
    let Mq' : ℝ := r_mul ^ 2 * M_q * Real.exp (r_mul ^ 2 / 8) * Ez
    let Bq : ℝ := 4 * (r_mul ^ 2 * M_chi) * Mq'
    have hrm2_ge1 : 1 ≤ r_mul ^ 2 := one_le_pow₀ hrmul1
    have hrm_le2 : r_mul ≤ r_mul ^ 2 := by nlinarith
    have hzero_out : ∀ y : E d, r_tile < ‖y - z_m.1‖ → (fun u => χ_m u * q u) =ᶠ[𝓝 y] 0 := fun y hy =>
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hy) fun u hu => by
        dsimp only; rw [hχ_supp u hu, zero_mul]; rfl
    have hpt : ∀ y : E d, ‖y - z_m.1‖ ≤ r_tile →
        |χ_m y * q y| ≤ Bq ∧ ‖fderiv ℝ (fun u => χ_m u * q u) y‖ ≤ Bq * r_tile⁻¹ ∧
        ‖iteratedFDeriv ℝ 2 (fun u => χ_m u * q u) y‖ ≤ Bq * r_tile ^ (-2 : ℝ) := fun y hy => by
      have he := hexp_shift y z hy
      have hc0 : |χ_m y| ≤ r_mul ^ 2 * M_chi :=
        (hχ0 y).trans (le_mul_of_one_le_left hMchi_pos.le hrm2_ge1)
      have hc1 : ‖fderiv ℝ χ_m y‖ ≤ (r_mul ^ 2 * M_chi) * r_tile⁻¹ :=
        (hχ1 y).trans (by
          rw [hrt_rtile_1]
          calc M_chi * (r_mul * r_tile⁻¹) = r_mul * (M_chi * r_tile⁻¹) := by ring
            _ ≤ r_mul ^ 2 * (M_chi * r_tile⁻¹) := mul_le_mul_of_nonneg_right hrm_le2 (by positivity)
            _ = (r_mul ^ 2 * M_chi) * r_tile⁻¹ := by ring)
      have hc2 : ‖iteratedFDeriv ℝ 2 χ_m y‖ ≤ (r_mul ^ 2 * M_chi) * r_tile ^ (-2 : ℝ) :=
        (hχ2 y).trans_eq (by rw [hrt_rtile_2]; ring)
      have hq0' : |q y| ≤ Mq' :=
        (hq0 y).trans ((mul_le_mul_of_nonneg_left he hMq).trans
          ((le_mul_of_one_le_left (by positivity : 0 ≤ M_q * (Real.exp (r_mul ^ 2 / 8) * Ez)) hrm2_ge1).trans_eq
            (by dsimp [Mq', Ez]; ring)))
      have hq1' : ‖fderiv ℝ q y‖ ≤ Mq' * r_tile⁻¹ :=
        (hq1 y).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans (by
          rw [hrt_rtile_1]
          calc M_q * (r_mul * r_tile⁻¹) * (Real.exp (r_mul ^ 2 / 8) * Ez)
              = r_mul * (M_q * Real.exp (r_mul ^ 2 / 8) * Ez * r_tile⁻¹) := by ring
            _ ≤ r_mul ^ 2 * (M_q * Real.exp (r_mul ^ 2 / 8) * Ez * r_tile⁻¹) :=
                mul_le_mul_of_nonneg_right hrm_le2 (by positivity)
            _ = Mq' * r_tile⁻¹ := by dsimp [Mq', Ez]; ring))
      have hq2' : ‖iteratedFDeriv ℝ 2 q y‖ ≤ Mq' * r_tile ^ (-2 : ℝ) :=
        (hq2 y).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by rw [hrt_rtile_2]; dsimp [Mq', Ez]; ring))
      exact mul_C2_at_point hχ_cd hq_cd (by positivity) (by positivity) hrtile_pos
        hc0 hc1 hc2 hq0' hq1' hq2'
    have hcc := hC12 hN hx z_m (r := r_tile) (B' := Bq) hrtile_pos hrtile_14 (by positivity)
      (hχ_cd.mul hq_cd) (fun ζ hζ => by rw [hχ_supp ζ.1 hζ, zero_mul])
      (fun y => if hy : ‖y - z_m.1‖ ≤ r_tile then (hpt y hy).1 else by rw [(hzero_out y (not_le.mp hy)).eq_of_nhds, Pi.zero_apply, abs_zero]; positivity)
      (fun y => if hy : ‖y - z_m.1‖ ≤ r_tile then (hpt y hy).2.1 else by
        rw [(hzero_out y (not_le.mp hy)).fderiv_eq]
        change ‖fderiv ℝ (fun _ : E d => (0 : ℝ)) y‖ ≤ _
        rw [fderiv_const_apply, norm_zero]; positivity)
      (fun y => if hy : ‖y - z_m.1‖ ≤ r_tile then (hpt y hy).2.2 else by
        rw [(EventuallyEq.iteratedFDeriv ℝ (hzero_out y (not_le.mp hy)) 2).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
        change ‖iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y‖ ≤ _; rw [h0, norm_zero]; positivity)
    refine (hcc.trans (mul_le_mul_of_nonneg_left hpow_tile (by positivity))).trans_eq ?_
    dsimp [Bq, Mq', Ez]; rw [mul_pow]; ring
  refine ⟨hHm_cd, fun z => ?_⟩
  dsimp only
  let E16 : ℝ := Real.exp (-((R * ‖z - z_m.1‖) ^ 2) / (16 * t ^ 2))
  let K_base : ℝ := C12 * (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * Cs * Real.exp (r_mul ^ 2 / 8))) * (2 * r_mul) ^ (d - 1)
  have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hchi_disc (z := z) (M_q := Cs * t ^ (-(d : ℝ))) (by positivity)
      ((hsg.1 z).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
      (fun y => (hsg.2.2.2.2.2.1 y z).trans ((hf_bd 1 (by omega) le_rfl _).trans_eq (by rw [hnormR]; congr 2; push_cast; ring)))
      (fun y => (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by rw [Real.norm_eq_abs]; exact hsg.2.2.2.2.2.2.1 y z v).trans
        ((mul_le_mul_of_nonneg_left (hf_bd 2 (by omega) (by omega) _) hR_pos.le).trans_eq (by
          rw [hnormR, hrt_inv]
          calc R * (Cs * t ^ (-((d : ℝ) - 1) - 2) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R * t ^ (-((d : ℝ) - 1) - 2)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp1]; ring)))
      (fun y => (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun mv => by
          have h2 := hsg.2.2.2.2.2.2.2.1 y z (mv 0) (mv 1)
          have heq : mv = ![mv 0, mv 1] := by ext i; fin_cases i <;> rfl
          rw [heq, Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact h2.trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq (by
          rw [hnormR, hrt_m2]
          calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp2]; ring)))
    refine h0.trans ?_
    have hEq : C12 * (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * (Cs * t ^ (-(d : ℝ))) * Real.exp (r_mul ^ 2 / 8))) *
        (2 * r_mul) ^ (d - 1) * t ^ (d - 1) * E16 = K_base * t⁻¹ * E16 := by
      calc _ = K_base * (t ^ (-(d : ℝ)) * t ^ (d - 1)) * E16 := by dsimp only [K_base]; ring
        _ = _ := by rw [ht_mul]
    rw [hEq]
    have hle_d : 1 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hd1
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ K_base * t⁻¹ * E16) hle_d).trans_eq (by dsimp [K_h2, K_base]; ring)
  · refine (opNorm_clm_real_le_basis (fderiv ℝ H_m z) (by positivity) (M := K_base * t⁻¹ * r_t⁻¹ * E16) fun b => ?_).trans ?_
    · rw [hHm_d1 z (EuclideanSpace.single b 1)]
      have hfd_eq : (fun y => fderiv ℝ (fun w => Km w y) z (EuclideanSpace.single b 1)) =
          fun y => χ_m y * fderiv ℝ (fun w => g_a y w) z (EuclideanSpace.single b 1) := by
        funext y
        exact fderiv_const_mul_apply (hsg.2.1 y) (χ_m y) z (EuclideanSpace.single b 1)
      rw [hfd_eq]
      have hqy := shift_grad_z_deriv_in_y_bounds hf_cd hR_pos a b b z
      have h1 := hchi_disc (z := z) (M_q := Cs * t ^ (-(d : ℝ)) * (R / t)) (by positivity) hqy.1
        (fun y => (hqy.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 2 (by omega) (by omega) _) hR_pos.le).trans_eq (by
          rw [hnormR]
          calc R * (Cs * t ^ (-((d : ℝ) - 1) - 2) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R * t ^ (-((d : ℝ) - 1) - 2)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp1]; ring)))
        (fun y => (hqy.2.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq (by
          rw [hnormR, hrt_inv]
          calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp2]; ring)))
        (fun y => (hqy.2.2.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 4 (by omega) (by omega) _) (by positivity)).trans_eq (by
          rw [hnormR, hrt_m2]
          calc R ^ 3 * (Cs * t ^ (-((d : ℝ) - 1) - 4) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R ^ 3 * t ^ (-((d : ℝ) - 1) - 4)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp3]; ring)))
      refine h1.trans_eq ?_
      rw [hrt_inv]
      calc _ = K_base * (t ^ (-(d : ℝ)) * t ^ (d - 1)) * (R / t) * E16 := by dsimp only [K_base]; ring
        _ = _ := by rw [ht_mul]
    · have hle_d : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))
      exact (mul_le_mul_of_nonneg_right hle_d (by positivity : 0 ≤ K_base * t⁻¹ * r_t⁻¹ * E16)).trans_eq
        (by dsimp [K_h2, K_base]; ring)
  · refine (opNorm_cmm2_real_le_basis (iteratedFDeriv ℝ 2 H_m z) (by positivity)
      (M := K_base * t⁻¹ * r_t ^ (-2 : ℝ) * E16) fun b c => ?_).trans_eq (by dsimp [K_h2, K_base]; ring)
    rw [hHm_d2 z (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)]
    have hd2_eq : (fun y => iteratedFDeriv ℝ 2 (fun w => Km w y) z ![EuclideanSpace.single b 1, EuclideanSpace.single c 1]) =
        fun y => χ_m y * iteratedFDeriv ℝ 2 (fun w => g_a y w) z ![EuclideanSpace.single b 1, EuclideanSpace.single c 1] := by
      funext y
      exact iteratedFDeriv_two_const_mul_apply (hsg.2.1 y) (χ_m y) z _ _
    rw [hd2_eq]
    have hqy := shift_grad_z_deriv_in_y_bounds hf_cd hR_pos a b c z
    have h2 := hchi_disc (z := z) (M_q := Cs * t ^ (-(d : ℝ)) * (R / t) ^ 2) (by positivity) hqy.2.2.2.2.1
      (fun y => (hqy.2.2.2.2.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq (by
        rw [hnormR]
        calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp2]; ring)))
      (fun y => (hqy.2.2.2.2.2.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 4 (by omega) (by omega) _) (by positivity)).trans_eq (by
        rw [hnormR, hrt_inv]
        calc R ^ 3 * (Cs * t ^ (-((d : ℝ) - 1) - 4) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 3 * t ^ (-((d : ℝ) - 1) - 4)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp3]; ring)))
      (fun y => (hqy.2.2.2.2.2.2.2 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 5 (by omega) (by omega) _) (by positivity)).trans_eq (by
        rw [hnormR, hrt_m2]
        calc R ^ 4 * (Cs * t ^ (-((d : ℝ) - 1) - 5) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 4 * t ^ (-((d : ℝ) - 1) - 5)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp4]; ring)))
    refine h2.trans_eq ?_
    rw [hrt_m2]
    calc _ = K_base * (t ^ (-(d : ℝ)) * t ^ (d - 1)) * (R / t) ^ 2 * E16 := by dsimp only [K_base]; ring
      _ = _ := by rw [ht_mul]

/-- Half-2 bound on a single tile `χ_m` supported in `B(z_m, r_tile)` using `coarse_smooth_count_bound`
in `y` and `sphere_gauss_count_bound (c_g = 32)` in `z`. -/
lemma near_tile_half2_bound {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    {C12 C_sgc Cs M_chi C_v T t B r_mul : ℝ}
    (hC12_pos : 0 < C12) (_hCsgc_pos : 0 < C_sgc) (hCs_pos : 0 < Cs) (hMchi_pos : 0 < M_chi) (hCv_pos : 0 < C_v)
    (ht1 : 1 ≤ t) (htT : t < T) (htR : t ≤ R_scale d N / 16) (hB : 0 ≤ B) (hrmul1 : 1 ≤ r_mul)
    (hrtile_14 : r_mul * (t / R_scale d N) ≤ 1 / 4)
    (hC12 : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (z0 : Sphere d) {r B' : ℝ}, 0 < r → r ≤ 1 / 4 → 0 ≤ B' →
        ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
          (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → F ζ.1 = 0) →
          (∀ y : E d, |F y| ≤ B') → (∀ y : E d, ‖fderiv ℝ F y‖ ≤ B' * r⁻¹) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ B' * r ^ (-2 : ℝ)) →
          |sphDisc d N x F| ≤ C12 * B' * (1 + r / hScale d N) ^ (d - 1))
    (hCsgc : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (ζ : Sphere d) {t M : ℝ}, 1 ≤ t → t ≤ R_scale d N / 16 → 0 ≤ M →
        ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
          (∀ y : E d, |F y| ≤ M * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (32 * t ^ 2))) →
          (∀ y : E d, ‖fderiv ℝ F y‖ ≤ M * (t / R_scale d N)⁻¹ * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (32 * t ^ 2))) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ M * (t / R_scale d N) ^ (-2 : ℝ) * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (32 * t ^ 2))) →
          |sphDisc d N x F| ≤ C_sgc * M * t ^ (d - 1))
    {f : E d → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_bd : ∀ k ≤ 5, 1 ≤ k → ∀ z : E d,
      ‖iteratedFDeriv ℝ k f z‖ ≤ Cs * t ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (8 * t ^ 2)))
    (a : Fin (d + 1)) {z_m : Sphere d} {χ_m va : E d → ℝ}
    (hχ_cd : ContDiff ℝ 2 χ_m) (hva_cd : ContDiff ℝ 2 va)
    (hχ_supp : ∀ y : E d, r_mul * (t / R_scale d N) < ‖y - z_m.1‖ → χ_m y = 0)
    (hχ0 : ∀ y, |χ_m y| ≤ M_chi)
    (hχ1 : ∀ y, ‖fderiv ℝ χ_m y‖ ≤ M_chi * (t / R_scale d N)⁻¹)
    (hχ2 : ∀ y, ‖iteratedFDeriv ℝ 2 χ_m y‖ ≤ M_chi * (t / R_scale d N) ^ (-2 : ℝ))
    (hva1 : ∀ y, ‖fderiv ℝ va y‖ ≤ C_v * B * T * (T / R_scale d N)⁻¹)
    (hva2 : ∀ y, ‖iteratedFDeriv ℝ 2 va y‖ ≤ C_v * B * T * (T / R_scale d N) ^ (-2 : ℝ)) :
    let R := R_scale d N
    let g_a : E d → E d → ℝ := fun y z => fderiv ℝ f (R • (y - z)) (EuclideanSpace.single a 1)
    let K_h2 : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * C12 *
      (4 * (r_mul ^ 2 * M_chi) * (r_mul ^ 2 * Cs * Real.exp (r_mul ^ 2 / 8))) * (2 * r_mul) ^ (d - 1)
    |sphDisc d N x (fun z => sphDisc d N x (fun y => χ_m y * g_a y z) * (va z - va z_m.1))| ≤
      (C_sgc * (4 * K_h2 * (8 * C_v))) * B * t ^ (d - 1) := by
  intro R g_a K_h2
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  have hT_pos : 0 < T := by linarith
  let r_t : ℝ := t / R
  have hrt_pos : 0 < r_t := div_pos ht_pos hR_pos
  have hTR_pos : 0 < T / R := div_pos hT_pos hR_pos
  have hrt_inv : r_t⁻¹ = R / t := inv_div t R
  let H_m : E d → ℝ := fun z => sphDisc d N x (fun y => χ_m y * g_a y z)
  obtain ⟨hHm_cd, hHm_bd⟩ := near_tile_half2_Hm_bounds hd hN hx hC12_pos hCs_pos hMchi_pos ht1 hrmul1 hrtile_14
    hC12 hf_cd hf_bd a hχ_cd hχ_supp hχ0 hχ1 hχ2
  -- Apply `hCsgc` (`c_g = 32`) centered at `z_m` to `z ↦ H_m z * (va z - va z_m.1)`!
  have hgp_lin : ∀ u : ℝ, 0 ≤ u → u * Real.exp (-(u ^ 2) / 32) ≤ 8 := fun u hu => by
    have h1 : 1 + u ^ 2 / 32 ≤ Real.exp (u ^ 2 / 32) := by linarith [Real.add_one_le_exp (u ^ 2 / 32)]
    have h2 : Real.exp (-(u ^ 2) / 32) ≤ (1 + u ^ 2 / 32)⁻¹ := by rw [neg_div, Real.exp_neg]; exact inv_anti₀ (by positivity) h1
    have h3 : u ≤ 8 * (1 + u ^ 2 / 32) := by nlinarith [sq_nonneg (u - 2)]
    calc u * Real.exp (-(u ^ 2) / 32) ≤ u * (1 + u ^ 2 / 32)⁻¹ := mul_le_mul_of_nonneg_left h2 hu
      _ = u / (1 + u ^ 2 / 32) := (div_eq_mul_inv _ _).symm
      _ ≤ 8 := (div_le_iff₀ (by positivity)).mpr h3
  have hlip_va : ∀ z : E d, |va z - va z_m.1| ≤ (C_v * B * R) * ‖z - z_m.1‖ := fun z => by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hva_cd.differentiable (by norm_num) w)
      (fun w _ => (hva1 w).trans_eq (show C_v * B * T * (T / R)⁻¹ = C_v * B * R by rw [inv_div]; field_simp [hT_pos.ne']))
      convex_univ (mem_univ z_m.1) (mem_univ z)
    simpa only [Real.norm_eq_abs] using h
  have hprod2 : ∀ z : E d,
      let E32 : ℝ := Real.exp (-((R * ‖z - z_m.1‖) ^ 2) / (32 * t ^ 2))
      |H_m z * (va z - va z_m.1)| ≤ 4 * K_h2 * (8 * C_v) * B * E32 ∧
      ‖fderiv ℝ (fun w => H_m w * (va w - va z_m.1)) z‖ ≤ 4 * K_h2 * (8 * C_v) * B * r_t⁻¹ * E32 ∧
      ‖iteratedFDeriv ℝ 2 (fun w => H_m w * (va w - va z_m.1)) z‖ ≤ 4 * K_h2 * (8 * C_v) * B * r_t ^ (-2 : ℝ) * E32 := fun z => by
    dsimp only
    let E16 : ℝ := Real.exp (-((R * ‖z - z_m.1‖) ^ 2) / (16 * t ^ 2))
    let E32 : ℝ := Real.exp (-((R * ‖z - z_m.1‖) ^ 2) / (32 * t ^ 2))
    have hE_split : E16 = E32 * E32 := by dsimp [E16, E32]; rw [← Real.exp_add]; congr 1; ring
    have hE32_le1 : E32 ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hu_abs : (R * ‖z - z_m.1‖ / t) * E32 ≤ 8 := by
      have h1 := hgp_lin (R * ‖z - z_m.1‖ / t) (by positivity)
      rwa [show -((R * ‖z - z_m.1‖ / t) ^ 2) / 32 = -((R * ‖z - z_m.1‖) ^ 2) / (32 * t ^ 2) by rw [div_pow]; field_simp [ht_pos.ne']] at h1
    have hv0_z : |va z - va z_m.1| * E32 ≤ 8 * C_v * B * t := by
      have h1 : |va z - va z_m.1| ≤ (C_v * B * t) * (R * ‖z - z_m.1‖ / t) := (hlip_va z).trans_eq (by field_simp [ht_pos.ne'])
      calc _ ≤ ((C_v * B * t) * (R * ‖z - z_m.1‖ / t)) * E32 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (C_v * B * t) * ((R * ‖z - z_m.1‖ / t) * E32) := by ring
        _ ≤ (C_v * B * t) * 8 := mul_le_mul_of_nonneg_left hu_abs (by positivity)
        _ = 8 * C_v * B * t := by ring
    have hv1_z : ‖fderiv ℝ (fun w => va w - va z_m.1) z‖ ≤ 8 * C_v * B * t * r_t⁻¹ := by
      rw [fderiv_sub_const]
      calc ‖fderiv ℝ va z‖ ≤ C_v * B * T * (T / R)⁻¹ := hva1 z
        _ = C_v * B * t * r_t⁻¹ := by rw [inv_div, hrt_inv]; field_simp [hT_pos.ne', ht_pos.ne', hR_pos.ne']
        _ ≤ 8 * C_v * B * t * r_t⁻¹ := by nlinarith [show 0 ≤ C_v * B * t * r_t⁻¹ by positivity]
    have hv2_z : ‖iteratedFDeriv ℝ 2 (fun w => va w - va z_m.1) z‖ ≤ 8 * C_v * B * t * r_t ^ (-2 : ℝ) := by
      rw [iteratedFDeriv_sub_const_two hva_cd (va z_m.1) z]
      have hle : C_v * B * T * (T / R) ^ (-2 : ℝ) ≤ C_v * B * t * r_t ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hTR_pos.le, Real.rpow_neg hrt_pos.le,
          Real.rpow_natCast, Real.rpow_natCast, ← inv_pow, ← inv_pow, inv_div, inv_div, div_pow, div_pow]
        have h1 : C_v * B * T * (R ^ 2 / T ^ 2) = C_v * B * R ^ 2 / T := by field_simp [hT_pos.ne']
        have h2 : C_v * B * t * (R ^ 2 / t ^ 2) = C_v * B * R ^ 2 / t := by field_simp [ht_pos.ne']
        rw [h1, h2]; exact div_le_div_of_nonneg_left (by positivity) ht_pos htT.le
      exact (hva2 z).trans (hle.trans (by nlinarith [show 0 ≤ C_v * B * t * r_t ^ (-2 : ℝ) by positivity]))
    have hmul : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun w => H_m w * (va w - va z_m.1)) z‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i H_m z‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun w => va w - va z_m.1) z‖ := fun k hk => by
      simpa [smul_eq_mul] using norm_iteratedFDeriv_smul_le hHm_cd (hva_cd.sub contDiff_const) z (by exact_mod_cast hk)
    have hrt2 : r_t⁻¹ * r_t⁻¹ = r_t ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hrt_pos.le, Real.rpow_natCast, ← inv_pow, sq]
    have hHmz := hHm_bd z
    have hE16_le : E16 ≤ E32 := by rw [hE_split]; exact mul_le_of_le_one_right (Real.exp_pos _).le hE32_le1
    have h00 : |H_m z| * |va z - va z_m.1| ≤ K_h2 * (8 * C_v) * B * E32 := by
      calc _ ≤ (K_h2 * t⁻¹ * (E32 * E32)) * |va z - va z_m.1| := by rw [← hE_split]; exact mul_le_mul_of_nonneg_right hHmz.1 (abs_nonneg _)
        _ = K_h2 * t⁻¹ * (|va z - va z_m.1| * E32) * E32 := by ring
        _ ≤ K_h2 * t⁻¹ * (8 * C_v * B * t) * E32 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv0_z (by positivity)) (Real.exp_pos _).le
        _ = K_h2 * (8 * C_v) * B * E32 := by field_simp [ht_pos.ne']
    have h10 : ‖fderiv ℝ H_m z‖ * |va z - va z_m.1| ≤ K_h2 * (8 * C_v) * B * r_t⁻¹ * E32 := by
      calc _ ≤ (K_h2 * t⁻¹ * r_t⁻¹ * (E32 * E32)) * |va z - va z_m.1| := by rw [← hE_split]; exact mul_le_mul_of_nonneg_right hHmz.2.1 (abs_nonneg _)
        _ = K_h2 * t⁻¹ * r_t⁻¹ * (|va z - va z_m.1| * E32) * E32 := by ring
        _ ≤ K_h2 * t⁻¹ * r_t⁻¹ * (8 * C_v * B * t) * E32 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv0_z (by positivity)) (Real.exp_pos _).le
        _ = K_h2 * (8 * C_v) * B * r_t⁻¹ * E32 := by field_simp [ht_pos.ne']
    have h20 : ‖iteratedFDeriv ℝ 2 H_m z‖ * |va z - va z_m.1| ≤ K_h2 * (8 * C_v) * B * r_t ^ (-2 : ℝ) * E32 := by
      calc _ ≤ (K_h2 * t⁻¹ * r_t ^ (-2 : ℝ) * (E32 * E32)) * |va z - va z_m.1| := by rw [← hE_split]; exact mul_le_mul_of_nonneg_right hHmz.2.2 (abs_nonneg _)
        _ = K_h2 * t⁻¹ * r_t ^ (-2 : ℝ) * (|va z - va z_m.1| * E32) * E32 := by ring
        _ ≤ K_h2 * t⁻¹ * r_t ^ (-2 : ℝ) * (8 * C_v * B * t) * E32 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv0_z (by positivity)) (Real.exp_pos _).le
        _ = K_h2 * (8 * C_v) * B * r_t ^ (-2 : ℝ) * E32 := by field_simp [ht_pos.ne']
    have h01 : |H_m z| * ‖fderiv ℝ (fun w => va w - va z_m.1) z‖ ≤ K_h2 * (8 * C_v) * B * r_t⁻¹ * E32 := by
      calc _ ≤ (K_h2 * t⁻¹ * E32) * (8 * C_v * B * t * r_t⁻¹) := mul_le_mul (hHmz.1.trans (mul_le_mul_of_nonneg_left hE16_le (by positivity))) hv1_z (norm_nonneg _) (by positivity)
        _ = K_h2 * (8 * C_v) * B * r_t⁻¹ * E32 := by field_simp [ht_pos.ne']
    have h02 : |H_m z| * ‖iteratedFDeriv ℝ 2 (fun w => va w - va z_m.1) z‖ ≤ K_h2 * (8 * C_v) * B * r_t ^ (-2 : ℝ) * E32 := by
      calc _ ≤ (K_h2 * t⁻¹ * E32) * (8 * C_v * B * t * r_t ^ (-2 : ℝ)) := mul_le_mul (hHmz.1.trans (mul_le_mul_of_nonneg_left hE16_le (by positivity))) hv2_z (norm_nonneg _) (by positivity)
        _ = K_h2 * (8 * C_v) * B * r_t ^ (-2 : ℝ) * E32 := by field_simp [ht_pos.ne']
    have h11 : ‖fderiv ℝ H_m z‖ * ‖fderiv ℝ (fun w => va w - va z_m.1) z‖ ≤ K_h2 * (8 * C_v) * B * r_t ^ (-2 : ℝ) * E32 := by
      calc _ ≤ (K_h2 * t⁻¹ * r_t⁻¹ * E32) * (8 * C_v * B * t * r_t⁻¹) := mul_le_mul (hHmz.2.1.trans (mul_le_mul_of_nonneg_left hE16_le (by positivity))) hv1_z (norm_nonneg _) (by positivity)
        _ = K_h2 * (8 * C_v) * B * (r_t⁻¹ * r_t⁻¹) * E32 := by field_simp [ht_pos.ne']
        _ = K_h2 * (8 * C_v) * B * r_t ^ (-2 : ℝ) * E32 := by rw [hrt2]
    refine ⟨by rw [abs_mul]; exact h00.trans (by nlinarith [show 0 ≤ K_h2 * (8 * C_v) * B * E32 by positivity]), ?_, ?_⟩
    · have hhm1 := hmul 1 (by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hhm1
      change ‖iteratedFDeriv ℝ 1 (fun w => H_m w * (va w - va z_m.1)) z‖ ≤
        ‖iteratedFDeriv ℝ 0 H_m z‖ * ‖iteratedFDeriv ℝ 1 (fun w => va w - va z_m.1) z‖ +
        ‖iteratedFDeriv ℝ 1 H_m z‖ * ‖iteratedFDeriv ℝ 0 (fun w => va w - va z_m.1) z‖ at hhm1
      simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs] at hhm1
      linarith only [hhm1, h01, h10, show 0 ≤ K_h2 * (8 * C_v) * B * r_t⁻¹ * E32 by positivity]
    · have hhm2 := hmul 2 le_rfl
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        show Nat.choose 2 1 = 2 by rfl, Nat.cast_ofNat] at hhm2
      change ‖iteratedFDeriv ℝ 2 (fun w => H_m w * (va w - va z_m.1)) z‖ ≤
        ‖iteratedFDeriv ℝ 0 H_m z‖ * ‖iteratedFDeriv ℝ 2 (fun w => va w - va z_m.1) z‖ +
        2 * ‖iteratedFDeriv ℝ 1 H_m z‖ * ‖iteratedFDeriv ℝ 1 (fun w => va w - va z_m.1) z‖ +
        ‖iteratedFDeriv ℝ 2 H_m z‖ * ‖iteratedFDeriv ℝ 0 (fun w => va w - va z_m.1) z‖ at hhm2
      simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs] at hhm2
      linarith only [hhm2, h02, h11, h20]
  have hsgc := hCsgc hN hx z_m ht1 htR (M := 4 * K_h2 * (8 * C_v) * B) (by positivity)
    (hHm_cd.mul (hva_cd.sub contDiff_const))
    (fun z => (hprod2 z).1) (fun z => (hprod2 z).2.1) (fun z => (hprod2 z).2.2)
  exact hsgc.trans_eq (by ring)

/-- Helper (`C^2` bounds for `H_out` on `‖z - z0‖ ≤ (7/4) T / R`), split out of `near_outer_bound`
to keep every lemma well within default heartbeats. -/
private lemma near_outer_Hout_bounds {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    {C_sgc1024 Cs C_gp M_out T t : ℝ}
    (hCsgc_pos : 0 < C_sgc1024) (hCs_pos : 0 < Cs) (hCgp_pos : 0 < C_gp) (hMout_pos : 0 < M_out)
    (ht1 : 1 ≤ t) (htT : t < T) (hTR16 : T ≤ R_scale d N / 16)
    (hCgp : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-(u ^ 2) / 256) ≤ C_gp)
    (hCsgc : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (ζ : Sphere d) {t M : ℝ}, 1 ≤ t → t ≤ R_scale d N / 16 → 0 ≤ M →
        ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
          (∀ y : E d, |F y| ≤ M * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (1024 * t ^ 2))) →
          (∀ y : E d, ‖fderiv ℝ F y‖ ≤ M * (t / R_scale d N)⁻¹ * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (1024 * t ^ 2))) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ M * (t / R_scale d N) ^ (-2 : ℝ) * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (1024 * t ^ 2))) →
          |sphDisc d N x F| ≤ C_sgc1024 * M * t ^ (d - 1))
    {f : E d → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_bd : ∀ k ≤ 5, 1 ≤ k → ∀ z : E d,
      ‖iteratedFDeriv ℝ k f z‖ ≤ Cs * t ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (8 * t ^ 2)))
    (a : Fin (d + 1)) {z0 : Sphere d} {χ_out : E d → ℝ}
    (hχo_cd : ContDiff ℝ 2 χ_out)
    (hχo_zero : ∀ y : E d, ‖y - z0.1‖ ≤ 2 * T / R_scale d N → χ_out y = 0)
    (hχo0 : ∀ y, |χ_out y| ≤ M_out)
    (hχo1 : ∀ y, ‖fderiv ℝ χ_out y‖ ≤ M_out * (t / R_scale d N)⁻¹)
    (hχo2 : ∀ y, ‖iteratedFDeriv ℝ 2 χ_out y‖ ≤ M_out * (t / R_scale d N) ^ (-2 : ℝ)) :
    let R := R_scale d N
    let r_c : ℝ := (7 / 4 : ℝ) * T / R
    let g_a : E d → E d → ℝ := fun y z => fderiv ℝ f (R • (y - z)) (EuclideanSpace.single a 1)
    let H_out : E d → ℝ := fun z => sphDisc d N x (fun y => χ_out y * g_a y z)
    let K_o : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * C_sgc1024 * (4 * M_out * Cs) * (4 * C_gp)
    ContDiff ℝ 2 H_out ∧ ∀ z : E d, ‖z - z0.1‖ ≤ r_c →
      |H_out z| ≤ K_o * t⁻¹ ∧ ‖fderiv ℝ H_out z‖ ≤ K_o * t⁻¹ * r_c⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 H_out z‖ ≤ K_o * t⁻¹ * r_c ^ (-2 : ℝ) := by
  intro R r_c g_a H_out K_o
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  have hT_pos : 0 < T := by linarith
  have htR : t ≤ R / 16 := by linarith
  let r_t : ℝ := t / R
  have hrt_pos : 0 < r_t := div_pos ht_pos hR_pos
  have hsg := shift_grad_deriv_bounds hf_cd hR_pos a
  let Ko : E d → E d → ℝ := fun z y => χ_out y * g_a y z
  obtain ⟨hKo_cd, hKo0, hKo1, hKo2⟩ := weighted_shift_grad_contDiff_two hf_cd hR_pos a hχo_cd.continuous
  obtain ⟨hHo_cd, hHo_d1, hHo_d2⟩ := sphDisc_contDiff_two x hKo_cd hKo0 hKo1 hKo2
  have hexp_sep : ∀ (y z : E d), 2 * T / R ≤ ‖y - z0.1‖ → ‖z - z0.1‖ ≤ r_c →
      Real.exp (-((R * ‖y - z‖) ^ 2) / (8 * t ^ 2)) ≤
        Real.exp (-((T / t) ^ 2) / 256) * Real.exp (-((R * ‖y - z0.1‖) ^ 2) / (1024 * t ^ 2)) := fun y z hy hz => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have htri : ‖y - z0.1‖ - ‖z - z0.1‖ ≤ ‖y - z‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub y z z0.1; linarith
    have hr_eq : r_c = (7 / 8 : ℝ) * (2 * T / R) := by dsimp [r_c]; ring
    have hrc_d : r_c = (7 / 4 : ℝ) * (T / R) := by dsimp [r_c]; ring
    have h2d : 2 * T / R = 2 * (T / R) := by ring
    have h1 : (1 / 8 : ℝ) * ‖y - z0.1‖ ≤ ‖y - z‖ := by linarith only [htri, hz, hy, hr_eq]
    have h2 : (1 / 4 : ℝ) * (T / R) ≤ ‖y - z‖ := by linarith only [htri, hz, hy, hrc_d, h2d]
    have hs1 : (1 / 64 : ℝ) * (R * ‖y - z0.1‖) ^ 2 ≤ (R * ‖y - z‖) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hR_pos.le) 2
      linarith [show (R * ((1 / 8) * ‖y - z0.1‖)) ^ 2 = (1 / 64) * (R * ‖y - z0.1‖) ^ 2 by ring]
    have hs2 : (1 / 16 : ℝ) * T ^ 2 ≤ (R * ‖y - z‖) ^ 2 := by
      have h2' : (1 / 4 : ℝ) * T ≤ R * ‖y - z‖ := by
        have := mul_le_mul_of_nonneg_left h2 hR_pos.le
        rwa [show R * ((1 / 4 : ℝ) * (T / R)) = (1 / 4 : ℝ) * T by field_simp [hR_pos.ne']] at this
      have := pow_le_pow_left₀ (by positivity) h2' 2
      linarith [show ((1 / 4 : ℝ) * T) ^ 2 = (1 / 16 : ℝ) * T ^ 2 by ring]
    have hT_eq : -((T / t) ^ 2) / 256 = -(T ^ 2 / (256 * t ^ 2)) := by rw [div_pow, neg_div]; field_simp [ht_pos.ne']
    have hnum_le : (R * ‖y - z0.1‖) ^ 2 / 1024 + T ^ 2 / 256 ≤ (R * ‖y - z‖) ^ 2 / 8 := by linarith only [hs1, hs2]
    have hsum : (R * ‖y - z0.1‖) ^ 2 / (1024 * t ^ 2) + T ^ 2 / (256 * t ^ 2) ≤ (R * ‖y - z‖) ^ 2 / (8 * t ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right hnum_le (sq_nonneg t)
      have h1a : ((R * ‖y - z0.1‖) ^ 2 / 1024 + T ^ 2 / 256) / t ^ 2 =
          (R * ‖y - z0.1‖) ^ 2 / (1024 * t ^ 2) + T ^ 2 / (256 * t ^ 2) := by
        rw [add_div, div_div, div_div]
      have h2a : (R * ‖y - z‖) ^ 2 / 8 / t ^ 2 = (R * ‖y - z‖) ^ 2 / (8 * t ^ 2) := div_div _ _ _
      rw [h1a, h2a] at hdiv; exact hdiv
    have h1' : -((R * ‖y - z‖) ^ 2) / (8 * t ^ 2) = -((R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := neg_div _ _
    have h2' : -((R * ‖y - z0.1‖) ^ 2) / (1024 * t ^ 2) = -((R * ‖y - z0.1‖) ^ 2 / (1024 * t ^ 2)) := neg_div _ _
    rw [h1', h2', hT_eq]
    linarith only [hsum]
  have hrt_inv : r_t⁻¹ = R / t := inv_div t R
  have hrt_m2 : r_t ^ (-2 : ℝ) = (R / t) ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hrt_pos.le, Real.rpow_natCast, ← inv_pow, hrt_inv]
  have hnormR : ∀ (y z : E d), ‖R • (y - z)‖ = R * ‖y - z‖ := fun y z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
  have ht_mul : t ^ (-(d : ℝ)) * t ^ (d - 1) = t⁻¹ := by
    rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht_pos, ← Real.rpow_neg_one t]
    congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hpow_shift : ∀ (k : ℕ), R ^ k * t ^ (-((d : ℝ) - 1) - ((k + 1 : ℕ) : ℝ)) = t ^ (-(d : ℝ)) * (R / t) ^ k := fun k => by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast t k, ← Real.rpow_neg ht_pos.le]
    calc R ^ k * t ^ (-((d : ℝ) - 1) - ((k + 1 : ℕ) : ℝ))
        = R ^ k * (t ^ (-(d : ℝ)) * t ^ (-(k : ℝ))) := by rw [← Real.rpow_add ht_pos]; congr 2; push_cast; ring
      _ = _ := by ring
  have hp1 : R * t ^ (-((d : ℝ) - 1) - 2) = t ^ (-(d : ℝ)) * (R / t) := by
    have h := hpow_shift 1; rw [pow_one, pow_one, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num] at h; exact h
  have hp2 : R ^ 2 * t ^ (-((d : ℝ) - 1) - 3) = t ^ (-(d : ℝ)) * (R / t) ^ 2 := by
    have h := hpow_shift 2; rw [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] at h; exact h
  have hp3 : R ^ 3 * t ^ (-((d : ℝ) - 1) - 4) = t ^ (-(d : ℝ)) * (R / t) ^ 3 := by
    have h := hpow_shift 3; rw [show ((3 + 1 : ℕ) : ℝ) = 4 by norm_num] at h; exact h
  have hp4 : R ^ 4 * t ^ (-((d : ℝ) - 1) - 5) = t ^ (-(d : ℝ)) * (R / t) ^ 4 := by
    have h := hpow_shift 4; rw [show ((4 + 1 : ℕ) : ℝ) = 5 by norm_num] at h; exact h
  let E_Tt : ℝ := Real.exp (-((T / t) ^ 2) / 256)
  have hETt_pos : 0 < E_Tt := Real.exp_pos _
  have hchout_disc : ∀ {z : E d}, ‖z - z0.1‖ ≤ r_c → ∀ {M_q : ℝ} (hMq : 0 ≤ M_q) {q : E d → ℝ}, ContDiff ℝ 2 q →
      (∀ y, |q y| ≤ M_q * Real.exp (-((R * ‖y - z‖) ^ 2) / (8 * t ^ 2))) →
      (∀ y, ‖fderiv ℝ q y‖ ≤ M_q * r_t⁻¹ * Real.exp (-((R * ‖y - z‖) ^ 2) / (8 * t ^ 2))) →
      (∀ y, ‖iteratedFDeriv ℝ 2 q y‖ ≤ M_q * r_t ^ (-2 : ℝ) * Real.exp (-((R * ‖y - z‖) ^ 2) / (8 * t ^ 2))) →
      |sphDisc d N x (fun y => χ_out y * q y)| ≤ C_sgc1024 * (4 * M_out * M_q * E_Tt) * t ^ (d - 1) := by
    intro z hz M_q hMq q hq_cd hq0 hq1 hq2
    have hzero_in : ∀ y : E d, ‖y - z0.1‖ < 2 * T / R → (fun u => χ_out u * q u) =ᶠ[𝓝 y] 0 := fun y hy =>
      Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hy) fun u hu => by
        dsimp only; rw [hχo_zero u hu.le, zero_mul]; rfl
    have hpt : ∀ y : E d, 2 * T / R ≤ ‖y - z0.1‖ →
        let Ey : ℝ := Real.exp (-((R * ‖y - z0.1‖) ^ 2) / (1024 * t ^ 2))
        |χ_out y * q y| ≤ 4 * M_out * M_q * E_Tt * Ey ∧
        ‖fderiv ℝ (fun u => χ_out u * q u) y‖ ≤ 4 * M_out * M_q * E_Tt * r_t⁻¹ * Ey ∧
        ‖iteratedFDeriv ℝ 2 (fun u => χ_out u * q u) y‖ ≤ 4 * M_out * M_q * E_Tt * r_t ^ (-2 : ℝ) * Ey := fun y hy => by
      dsimp only
      have he := hexp_sep y z hy hz
      let Ey : ℝ := Real.exp (-((R * ‖y - z0.1‖) ^ 2) / (1024 * t ^ 2))
      have hq0' : |q y| ≤ M_q * E_Tt * Ey := (hq0 y).trans ((mul_le_mul_of_nonneg_left he hMq).trans_eq (by ring))
      have hq1' : ‖fderiv ℝ q y‖ ≤ (M_q * E_Tt * Ey) * r_t⁻¹ := (hq1 y).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
      have hq2' : ‖iteratedFDeriv ℝ 2 q y‖ ≤ (M_q * E_Tt * Ey) * r_t ^ (-2 : ℝ) := (hq2 y).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
      obtain ⟨hb0, hb1, hb2⟩ := mul_C2_at_point hχo_cd hq_cd hMout_pos.le (by positivity) hrt_pos
        (hχo0 y) (hχo1 y) (hχo2 y) hq0' hq1' hq2'
      exact ⟨hb0.trans_eq (by ring), hb1.trans_eq (by ring), hb2.trans_eq (by ring)⟩
    exact hCsgc hN hx z0 ht1 htR (M := 4 * M_out * M_q * E_Tt) (by positivity) (hχo_cd.mul hq_cd)
      (fun y => if hy : ‖y - z0.1‖ < 2 * T / R then by rw [(hzero_in y hy).eq_of_nhds, Pi.zero_apply, abs_zero]; positivity else (hpt y (not_lt.mp hy)).1)
      (fun y => if hy : ‖y - z0.1‖ < 2 * T / R then by
        rw [(hzero_in y hy).fderiv_eq]
        change ‖fderiv ℝ (fun _ : E d => (0 : ℝ)) y‖ ≤ _
        rw [fderiv_const_apply, norm_zero]; positivity else (hpt y (not_lt.mp hy)).2.1)
      (fun y => if hy : ‖y - z0.1‖ < 2 * T / R then by
        rw [(EventuallyEq.iteratedFDeriv ℝ (hzero_in y hy) 2).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
        change ‖iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y‖ ≤ _; rw [h0, norm_zero]; positivity else (hpt y (not_lt.mp hy)).2.2)
  have hTt_ge1 : (1 : ℝ) ≤ T / t := (one_le_div ht_pos).mpr htT.le
  have hgp_abs : (T / t) ^ 2 * E_Tt ≤ C_gp := hCgp (T / t) (by positivity)
  have hE_le_gp : E_Tt ≤ C_gp := (le_mul_of_one_le_left hETt_pos.le (by nlinarith : (1 : ℝ) ≤ (T / t) ^ 2)).trans hgp_abs
  have hE1_le_gp : (T / t) * E_Tt ≤ C_gp :=
    (mul_le_mul_of_nonneg_right (by nlinarith : T / t ≤ (T / t) ^ 2) hETt_pos.le).trans hgp_abs
  have hrt_rc_1 : r_t⁻¹ = ((7 / 4 : ℝ) * (T / t)) * r_c⁻¹ := by dsimp [r_t, r_c]; field_simp [ht_pos.ne', hT_pos.ne', hR_pos.ne']
  have hrt_rc_2 : r_t ^ (-2 : ℝ) = ((7 / 4 : ℝ) ^ 2 * (T / t) ^ 2) * r_c ^ (-2 : ℝ) := by
    have h1 : r_c = ((7 / 4 : ℝ) * (T / t)) * r_t := by dsimp [r_c, r_t]; field_simp [ht_pos.ne', hR_pos.ne']
    rw [h1, Real.mul_rpow (by positivity) hrt_pos.le]
    have h2 : ((7 / 4 : ℝ) * (T / t)) ^ 2 * ((7 / 4 : ℝ) * (T / t)) ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_add (by positivity)]; norm_num
    calc r_t ^ (-2 : ℝ) = 1 * r_t ^ (-2 : ℝ) := (one_mul _).symm
      _ = (((7 / 4 : ℝ) * (T / t)) ^ 2 * ((7 / 4 : ℝ) * (T / t)) ^ (-2 : ℝ)) * r_t ^ (-2 : ℝ) := by rw [h2]
      _ = _ := by rw [mul_pow]; ring
  refine ⟨hHo_cd, fun z hz => ?_⟩
  let Kb : ℝ := C_sgc1024 * (4 * M_out * Cs)
  have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hchout_disc hz (M_q := Cs * t ^ (-(d : ℝ))) (by positivity)
      ((hsg.1 z).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
      (fun y => (hsg.2.2.2.2.2.1 y z).trans ((hf_bd 1 (by omega) le_rfl _).trans_eq (by rw [hnormR]; congr 2; push_cast; ring)))
      (fun y => (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by rw [Real.norm_eq_abs]; exact hsg.2.2.2.2.2.2.1 y z v).trans
        ((mul_le_mul_of_nonneg_left (hf_bd 2 (by omega) (by omega) _) hR_pos.le).trans_eq (by
          rw [hnormR, hrt_inv]
          calc R * (Cs * t ^ (-((d : ℝ) - 1) - 2) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R * t ^ (-((d : ℝ) - 1) - 2)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp1]; ring)))
      (fun y => (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun mv => by
          have h2 := hsg.2.2.2.2.2.2.2.1 y z (mv 0) (mv 1)
          have heq : mv = ![mv 0, mv 1] := by ext i; fin_cases i <;> rfl
          rw [heq, Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact h2.trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq (by
          rw [hnormR, hrt_m2]
          calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp2]; ring)))
    have hEq : C_sgc1024 * (4 * M_out * (Cs * t ^ (-(d : ℝ))) * E_Tt) * t ^ (d - 1) = Kb * E_Tt * t⁻¹ := by
      calc _ = Kb * E_Tt * (t ^ (-(d : ℝ)) * t ^ (d - 1)) := by dsimp only [Kb]; ring
        _ = _ := by rw [ht_mul]
    rw [hEq] at h0
    refine h0.trans ?_
    have h1 : Kb * E_Tt * t⁻¹ ≤ Kb * C_gp * t⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le_gp (by positivity)) (by positivity)
    have hfac : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * 4 := by
      have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hd1
      linarith
    exact h1.trans ((le_mul_of_one_le_left (by positivity : 0 ≤ Kb * C_gp * t⁻¹) hfac).trans_eq (by dsimp [K_o, Kb]; ring))
  · refine (opNorm_clm_real_le_basis (fderiv ℝ H_out z) (by positivity)
      (M := Kb * (4 * C_gp) * t⁻¹ * r_c⁻¹) fun b => ?_).trans ?_
    · rw [hHo_d1 z (EuclideanSpace.single b 1)]
      have hfd_eq : (fun y => fderiv ℝ (fun w => Ko w y) z (EuclideanSpace.single b 1)) =
          fun y => χ_out y * fderiv ℝ (fun w => g_a y w) z (EuclideanSpace.single b 1) := by
        funext y
        exact fderiv_const_mul_apply (hsg.2.1 y) (χ_out y) z (EuclideanSpace.single b 1)
      rw [hfd_eq]
      have hqy := shift_grad_z_deriv_in_y_bounds hf_cd hR_pos a b b z
      have h1 := hchout_disc hz (M_q := Cs * t ^ (-(d : ℝ)) * (R / t)) (by positivity) hqy.1
        (fun y => (hqy.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 2 (by omega) (by omega) _) hR_pos.le).trans_eq (by
          rw [hnormR]
          calc R * (Cs * t ^ (-((d : ℝ) - 1) - 2) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R * t ^ (-((d : ℝ) - 1) - 2)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp1]; ring)))
        (fun y => (hqy.2.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq (by
          rw [hnormR, hrt_inv]
          calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp2]; ring)))
        (fun y => (hqy.2.2.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 4 (by omega) (by omega) _) (by positivity)).trans_eq (by
          rw [hnormR, hrt_m2]
          calc R ^ 3 * (Cs * t ^ (-((d : ℝ) - 1) - 4) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R ^ 3 * t ^ (-((d : ℝ) - 1) - 4)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp3]; ring)))
      have hEq : C_sgc1024 * (4 * M_out * (Cs * t ^ (-(d : ℝ)) * (R / t)) * E_Tt) * t ^ (d - 1) =
          Kb * ((7 / 4 : ℝ) * ((T / t) * E_Tt)) * t⁻¹ * r_c⁻¹ := by
        rw [← hrt_inv, hrt_rc_1]
        calc _ = Kb * (t ^ (-(d : ℝ)) * t ^ (d - 1)) * ((7 / 4 : ℝ) * (T / t) * r_c⁻¹) * E_Tt := by dsimp only [Kb]; ring
          _ = _ := by rw [ht_mul]; ring
      rw [hEq] at h1
      refine h1.trans ?_
      have hle : (7 / 4 : ℝ) * ((T / t) * E_Tt) ≤ 4 * C_gp := by linarith only [hE1_le_gp, hCgp_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)) (by positivity)
    · have hle_d : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))
      exact (mul_le_mul_of_nonneg_right hle_d (by positivity : 0 ≤ Kb * (4 * C_gp) * t⁻¹ * r_c⁻¹)).trans_eq
        (by dsimp [K_o, Kb]; ring)
  · refine (opNorm_cmm2_real_le_basis (iteratedFDeriv ℝ 2 H_out z) (by positivity)
      (M := Kb * (4 * C_gp) * t⁻¹ * r_c ^ (-2 : ℝ)) fun b c => ?_).trans_eq (by dsimp [K_o, Kb]; ring)
    rw [hHo_d2 z (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)]
    have hd2_eq : (fun y => iteratedFDeriv ℝ 2 (fun w => Ko w y) z ![EuclideanSpace.single b 1, EuclideanSpace.single c 1]) =
        fun y => χ_out y * iteratedFDeriv ℝ 2 (fun w => g_a y w) z ![EuclideanSpace.single b 1, EuclideanSpace.single c 1] := by
      funext y
      exact iteratedFDeriv_two_const_mul_apply (hsg.2.1 y) (χ_out y) z _ _
    rw [hd2_eq]
    have hqy := shift_grad_z_deriv_in_y_bounds hf_cd hR_pos a b c z
    have h2 := hchout_disc hz (M_q := Cs * t ^ (-(d : ℝ)) * (R / t) ^ 2) (by positivity) hqy.2.2.2.2.1
      (fun y => (hqy.2.2.2.2.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq (by
        rw [hnormR]
        calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp2]; ring)))
      (fun y => (hqy.2.2.2.2.2.2.1 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 4 (by omega) (by omega) _) (by positivity)).trans_eq (by
        rw [hnormR, hrt_inv]
        calc R ^ 3 * (Cs * t ^ (-((d : ℝ) - 1) - 4) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 3 * t ^ (-((d : ℝ) - 1) - 4)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp3]; ring)))
      (fun y => (hqy.2.2.2.2.2.2.2 y).trans ((mul_le_mul_of_nonneg_left (hf_bd 5 (by omega) (by omega) _) (by positivity)).trans_eq (by
        rw [hnormR, hrt_m2]
        calc R ^ 4 * (Cs * t ^ (-((d : ℝ) - 1) - 5) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 4 * t ^ (-((d : ℝ) - 1) - 5)) * Real.exp (-(R * ‖y - z‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp4]; ring)))
    have hEq : C_sgc1024 * (4 * M_out * (Cs * t ^ (-(d : ℝ)) * (R / t) ^ 2) * E_Tt) * t ^ (d - 1) =
        Kb * ((7 / 4 : ℝ) ^ 2 * ((T / t) ^ 2 * E_Tt)) * t⁻¹ * r_c ^ (-2 : ℝ) := by
      rw [← hrt_m2, hrt_rc_2]
      calc _ = Kb * (t ^ (-(d : ℝ)) * t ^ (d - 1)) * ((7 / 4 : ℝ) ^ 2 * (T / t) ^ 2 * r_c ^ (-2 : ℝ)) * E_Tt := by dsimp only [Kb]; ring
        _ = _ := by rw [ht_mul]; ring
    rw [hEq] at h2
    refine h2.trans ?_
    have hle : (7 / 4 : ℝ) ^ 2 * ((T / t) ^ 2 * E_Tt) ≤ 4 * C_gp := by linarith only [hgp_abs, hCgp_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)) (by positivity)

/-- Outer remainder bound (`χ_out` supported outside `B(z0, 2 T / R)`, `va` supported inside `B(z0, (3/2) T / R)` on `Sphere d`):
using `sphere_gauss_count_bound (c_g = 1024)` at `z0` for `H_out(z)` on `‖z - z0‖ ≤ (7/4) T / R`,
then `coarse_smooth_count_bound` on `B(z0, (7/4) T / R)`! -/
lemma near_outer_bound {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    {C12 C_sgc1024 Cs C_v C_gp M_out K_cap T t B : ℝ}
    (hC12_pos : 0 < C12) (hCsgc_pos : 0 < C_sgc1024) (hCs_pos : 0 < Cs) (hCv_pos : 0 < C_v)
    (hCgp_pos : 0 < C_gp) (hMout_pos : 0 < M_out) (hKcap_pos : 0 < K_cap)
    (ht1 : 1 ≤ t) (htT : t < T) (hTR16 : T ≤ R_scale d N / 16) (hB : 0 ≤ B)
    (hCgp : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-(u ^ 2) / 256) ≤ C_gp)
    (hC12 : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (z0 : Sphere d) {r B' : ℝ}, 0 < r → r ≤ 1 / 4 → 0 ≤ B' →
        ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
          (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → F ζ.1 = 0) →
          (∀ y : E d, |F y| ≤ B') → (∀ y : E d, ‖fderiv ℝ F y‖ ≤ B' * r⁻¹) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ B' * r ^ (-2 : ℝ)) →
          |sphDisc d N x F| ≤ C12 * B' * (1 + r / hScale d N) ^ (d - 1))
    (hCsgc : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (ζ : Sphere d) {t M : ℝ}, 1 ≤ t → t ≤ R_scale d N / 16 → 0 ≤ M →
        ∀ {F : E d → ℝ}, ContDiff ℝ 2 F →
          (∀ y : E d, |F y| ≤ M * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (1024 * t ^ 2))) →
          (∀ y : E d, ‖fderiv ℝ F y‖ ≤ M * (t / R_scale d N)⁻¹ * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (1024 * t ^ 2))) →
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ M * (t / R_scale d N) ^ (-2 : ℝ) * Real.exp (-(R_scale d N * ‖y - ζ.1‖) ^ 2 / (1024 * t ^ 2))) →
          |sphDisc d N x F| ≤ C_sgc1024 * M * t ^ (d - 1))
    {f : E d → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_bd : ∀ k ≤ 5, 1 ≤ k → ∀ z : E d,
      ‖iteratedFDeriv ℝ k f z‖ ≤ Cs * t ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (8 * t ^ 2)))
    (a : Fin (d + 1)) {z0 : Sphere d} {χ_out χ_cap va : E d → ℝ}
    (hχo_cd : ContDiff ℝ 2 χ_out) (hχc_cd : ContDiff ℝ 2 χ_cap) (hva_cd : ContDiff ℝ 2 va)
    (hχo_zero : ∀ y : E d, ‖y - z0.1‖ ≤ 2 * T / R_scale d N → χ_out y = 0)
    (hχo0 : ∀ y, |χ_out y| ≤ M_out)
    (hχo1 : ∀ y, ‖fderiv ℝ χ_out y‖ ≤ M_out * (t / R_scale d N)⁻¹)
    (hχo2 : ∀ y, ‖iteratedFDeriv ℝ 2 χ_out y‖ ≤ M_out * (t / R_scale d N) ^ (-2 : ℝ))
    (hχc_one : ∀ ζ : Sphere d, ‖ζ.1 - z0.1‖ ≤ (3 / 2 : ℝ) * T / R_scale d N → χ_cap ζ.1 = 1)
    (hχc_supp : ∀ y : E d, (7 / 4 : ℝ) * T / R_scale d N < ‖y - z0.1‖ → χ_cap y = 0)
    (hχc0 : ∀ y, |χ_cap y| ≤ K_cap)
    (hχc1 : ∀ y, ‖fderiv ℝ χ_cap y‖ ≤ K_cap * ((7 / 4 : ℝ) * T / R_scale d N)⁻¹)
    (hχc2 : ∀ y, ‖iteratedFDeriv ℝ 2 χ_cap y‖ ≤ K_cap * ((7 / 4 : ℝ) * T / R_scale d N) ^ (-2 : ℝ))
    (hva_supp : ∀ ζ : Sphere d, (3 / 2 : ℝ) * T / R_scale d N < ‖ζ.1 - z0.1‖ → va ζ.1 = 0)
    (hva0 : ∀ y, |va y| ≤ C_v * B * T)
    (hva1 : ∀ y, ‖fderiv ℝ va y‖ ≤ C_v * B * T * (T / R_scale d N)⁻¹)
    (hva2 : ∀ y, ‖iteratedFDeriv ℝ 2 va y‖ ≤ C_v * B * T * (T / R_scale d N) ^ (-2 : ℝ)) :
    let R := R_scale d N
    let g_a : E d → E d → ℝ := fun y z => fderiv ℝ f (R • (y - z)) (EuclideanSpace.single a 1)
    let K_o : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * C_sgc1024 * (4 * M_out * Cs) * (4 * C_gp)
    |B_loc d N x χ_out va g_a| ≤
      (C12 * (4 * K_o * (4 * K_cap * (4 * C_v))) * (4 : ℝ) ^ (d - 1)) * B * T ^ d / t := by
  intro R g_a K_o
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  let r_c : ℝ := (7 / 4 : ℝ) * T / R
  have hrc_pos : 0 < r_c := by positivity
  have hrc_14 : r_c ≤ 1 / 4 := by dsimp [r_c]; rw [div_le_iff₀ hR_pos]; linarith
  have hsg := shift_grad_deriv_bounds hf_cd hR_pos a
  -- Step 1: On `Sphere d`, `χ_out ζ * va ζ = 0` everywhere, so `B_loc = -sphDisc (H_out * va)`
  have hzero_prod : ∀ ζ : Sphere d, χ_out ζ.1 * va ζ.1 = 0 := fun ζ => by
    by_cases h : ‖ζ.1 - z0.1‖ ≤ 2 * T / R
    · rw [hχo_zero ζ.1 h, zero_mul]
    · push Not at h
      have hlt : (3 / 2 : ℝ) * T / R < 2 * T / R := div_lt_div_of_pos_right (by linarith) hR_pos
      rw [hva_supp ζ (hlt.trans h), mul_zero]
  rw [B_loc_split_center x χ_out va g_a 0 hχo_cd.continuous hva_cd.continuous hsg.2.2.1]
  have hfirst0 : sphDisc d N x (fun y => χ_out y * sphDisc d N x (g_a y) * (va y - 0)) = 0 := by
    have h1 : ∀ ζ : Sphere d, χ_out ζ.1 * sphDisc d N x (g_a ζ.1) * (va ζ.1 - 0) = 0 := fun ζ => by
      have := hzero_prod ζ; rw [sub_zero, mul_comm (χ_out ζ.1), mul_assoc, this, mul_zero]
    show (∑ j : Fin N, χ_out (x j).1 * sphDisc d N x (g_a (x j).1) * (va (x j).1 - 0)) -
        (N : ℝ) * ∫ η : Sphere d, χ_out η.1 * sphDisc d N x (g_a η.1) * (va η.1 - 0) ∂(σ d) = 0
    rw [Finset.sum_eq_zero (fun j _ => h1 (x j)), integral_eq_zero_of_ae (Eventually.of_forall h1), mul_zero, sub_self]
  rw [hfirst0, zero_sub, abs_neg]; simp_rw [sub_zero]
  let H_out : E d → ℝ := fun z => sphDisc d N x (fun y => χ_out y * g_a y z)
  obtain ⟨hHo_cd, hHo_bd⟩ := near_outer_Hout_bounds hd hN hx hCsgc_pos hCs_pos hCgp_pos hMout_pos
    ht1 htT hTR16 hCgp hCsgc hf_cd hf_bd a hχo_cd hχo_zero hχo0 hχo1 hχo2
  -- Step 3: Multiply `H_out` by `ψ_c = χ_cap * va` (which vanishes for `‖z - z0‖ > r_c` and equals `va` on `Sphere d`)!
  let ψ_c : E d → ℝ := fun z => χ_cap z * va z
  have hψc_cd : ContDiff ℝ 2 ψ_c := hχc_cd.mul hva_cd
  have hTR_rc_1 : (T / R)⁻¹ = (7 / 4 : ℝ) * r_c⁻¹ := by dsimp [r_c]; field_simp [hT_pos.ne', hR_pos.ne']
  have hTR_rc_2 : (T / R) ^ (-2 : ℝ) = (7 / 4 : ℝ) ^ 2 * r_c ^ (-2 : ℝ) := by
    have hEq : r_c = (7 / 4 : ℝ) * (T / R) := by dsimp [r_c]; ring
    rw [hEq, Real.mul_rpow (by norm_num) (by positivity)]
    have h1 : (7 / 4 : ℝ) ^ 2 * (7 / 4 : ℝ) ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast (7 / 4 : ℝ) 2, ← Real.rpow_add (by norm_num)]; norm_num
    calc (T / R) ^ (-2 : ℝ) = 1 * (T / R) ^ (-2 : ℝ) := (one_mul _).symm
      _ = ((7 / 4 : ℝ) ^ 2 * (7 / 4 : ℝ) ^ (-2 : ℝ)) * (T / R) ^ (-2 : ℝ) := by rw [h1]
      _ = _ := by ring
  have hψc_bd := norm_iteratedFDeriv_mul_le_two hχc_cd hva_cd (Bf := K_cap) (Bg := 4 * C_v * B * T)
    (r := r_c) hKcap_pos.le (by positivity) hrc_pos hχc0 hχc1 hχc2
    (fun z => (hva0 z).trans (by have hnn : 0 ≤ C_v * B * T := (by positivity); linarith only [hnn]))
    (fun z => (hva1 z).trans (by rw [hTR_rc_1]; have hnn : 0 ≤ C_v * B * T * r_c⁻¹ := (by positivity); linarith only [hnn]))
    (fun z => (hva2 z).trans (by rw [hTR_rc_2]; have hnn : 0 ≤ C_v * B * T * r_c ^ (-2 : ℝ) := (by positivity); linarith only [hnn]))
  have hF_eq_sph : ∀ ζ : Sphere d, H_out ζ.1 * va ζ.1 = H_out ζ.1 * ψ_c ζ.1 := fun ζ => by
    dsimp [ψ_c]
    by_cases h : ‖ζ.1 - z0.1‖ ≤ (3 / 2 : ℝ) * T / R
    · rw [hχc_one ζ h, one_mul]
    · rw [hva_supp ζ (not_le.mp h), mul_zero, mul_zero, mul_zero]
  have hdisc_eq : sphDisc d N x (fun z => H_out z * va z) = sphDisc d N x (fun z => H_out z * ψ_c z) := by
    unfold sphDisc
    rw [Finset.sum_congr rfl fun j _ => hF_eq_sph (x j),
      integral_congr_ae (Eventually.of_forall hF_eq_sph)]
  let B_fin : ℝ := 4 * (K_o * t⁻¹) * (4 * (K_cap * (4 * C_v * B * T)))
  have hzero_out : ∀ z : E d, r_c < ‖z - z0.1‖ → (fun w => H_out w * ψ_c w) =ᶠ[𝓝 z] 0 := fun z hz =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hz) fun w hw => by
      dsimp only [ψ_c]; rw [hχc_supp w hw, zero_mul, mul_zero]; rfl
  have hpt_fin : ∀ z : E d, ‖z - z0.1‖ ≤ r_c →
      |H_out z * ψ_c z| ≤ B_fin ∧ ‖fderiv ℝ (fun w => H_out w * ψ_c w) z‖ ≤ B_fin * r_c⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (fun w => H_out w * ψ_c w) z‖ ≤ B_fin * r_c ^ (-2 : ℝ) := fun z hz => by
    have hH := hHo_bd z hz
    exact mul_C2_at_point hHo_cd hψc_cd (by positivity) (by positivity) hrc_pos
      hH.1 hH.2.1 hH.2.2 (hψc_bd.1 z) (hψc_bd.2.1 z) (hψc_bd.2.2 z)
  have hcc := hC12 hN hx z0 (r := r_c) (B' := B_fin) hrc_pos hrc_14 (by positivity)
    (hHo_cd.mul hψc_cd) (fun ζ hζ => by dsimp [ψ_c]; rw [hχc_supp ζ.1 hζ, zero_mul, mul_zero])
    (fun z => if hz : ‖z - z0.1‖ ≤ r_c then (hpt_fin z hz).1 else by rw [(hzero_out z (not_le.mp hz)).eq_of_nhds, Pi.zero_apply, abs_zero]; positivity)
    (fun z => if hz : ‖z - z0.1‖ ≤ r_c then (hpt_fin z hz).2.1 else by
      rw [(hzero_out z (not_le.mp hz)).fderiv_eq]
      change ‖fderiv ℝ (fun _ : E d => (0 : ℝ)) z‖ ≤ _
      rw [fderiv_const_apply, norm_zero]; positivity)
    (fun z => if hz : ‖z - z0.1‖ ≤ r_c then (hpt_fin z hz).2.2 else by
      rw [(EventuallyEq.iteratedFDeriv ℝ (hzero_out z (not_le.mp hz)) 2).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) z = 0 := by rw [iteratedFDeriv_succ_const]; rfl
      change ‖iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) z‖ ≤ _; rw [h0, norm_zero]; positivity)
  have h1r : 1 + r_c / hScale d N ≤ 4 * T := by
    have hEq : r_c / hScale d N = (7 / 4 : ℝ) * T := by dsimp [r_c, R, R_scale]; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
    rw [hEq]; linarith
  have hpow : (1 + r_c / hScale d N) ^ (d - 1) ≤ (4 * T) ^ (d - 1) :=
    pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) h1r (d - 1)
  have hTpow : T * T ^ (d - 1) = T ^ d := by conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hdisc_eq]
  calc |sphDisc d N x (fun z => H_out z * ψ_c z)|
      ≤ C12 * B_fin * (4 * T) ^ (d - 1) := hcc.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = (C12 * (4 * K_o * (4 * K_cap * (4 * C_v))) * (4 : ℝ) ^ (d - 1)) * B * (T * T ^ (d - 1)) / t := by
        dsimp [B_fin]; rw [mul_pow, div_eq_mul_inv]; ring
    _ = _ := by rw [hTpow]

/-! ### Section 2: Near-Scale Single-Shell Bound and Full Tail Bound `B_sph_tail_bound` -/

/-- Smooth cap cutoff `χ_cap` equal to `1` on `‖y - z0‖ ≤ (3/2) T / R` and `0` on `≥ (7/4) T / R`,
with scale-invariant `C^2` bounds at scale `r_c = (7/4) T / R`. -/
lemma exists_cap_cutoff_32_74 (d : ℕ) :
    ∃ K_cap > 0, ∀ (z0 : Sphere d) {r : ℝ}, 0 < r →
      ∃ χ_cap : E d → ℝ, ContDiff ℝ 2 χ_cap ∧
        (∀ y : E d, ‖y - z0.1‖ ≤ (6 / 7 : ℝ) * r → χ_cap y = 1) ∧
        (∀ y : E d, r ≤ ‖y - z0.1‖ → χ_cap y = 0) ∧
        (∀ y : E d, |χ_cap y| ≤ K_cap) ∧
        (∀ y : E d, ‖fderiv ℝ χ_cap y‖ ≤ K_cap * r⁻¹) ∧
        (∀ y : E d, ‖iteratedFDeriv ℝ 2 χ_cap y‖ ≤ K_cap * r ^ (-2 : ℝ)) := by
  obtain ⟨θ, hθ_cd, hθ_01, hθ_0, hθ_1⟩ := EqualAreaDiv.exists_smooth_step
  have hθ_d_bd : ∃ K_θ ≥ 1, (∀ s, |deriv θ s| ≤ K_θ) ∧ (∀ s, |deriv (deriv θ) s| ≤ K_θ) := by
    have hcd_d1 : Continuous (deriv θ) := by
      simpa only [iteratedDeriv_one] using
        hθ_cd.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hcd_d2 : Continuous (deriv (deriv θ)) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        hθ_cd.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    obtain ⟨b1, hb1⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 2) |>.exists_bound_of_continuousOn hcd_d1.continuousOn
    obtain ⟨b2, hb2⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 2) |>.exists_bound_of_continuousOn hcd_d2.continuousOn
    let K_θ : ℝ := max 1 (max b1 b2)
    have h0_ev : ∀ s < 0, θ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := fun s hs => Filter.eventually_of_mem (Iio_mem_nhds hs) fun u hu => hθ_0 u hu.le
    have h1_ev : ∀ s > 1, θ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := fun s hs => Filter.eventually_of_mem (Ioi_mem_nhds hs) fun u hu => hθ_1 u hu.le
    refine ⟨K_θ, le_max_left _ _, fun s => ?_, fun s => ?_⟩
    · by_cases hs : s ∈ Icc (-1 : ℝ) 2
      · simpa only [Real.norm_eq_abs] using (hb1 s hs).trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · by_cases hlt : s < 0
        · rw [(h0_ev s hlt).deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
        · push Not at hlt
          have hgt : 1 < s := by simp only [mem_Icc, not_and_or, not_le] at hs; rcases hs with h | h <;> linarith
          rw [(h1_ev s hgt).deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · by_cases hs : s ∈ Icc (-1 : ℝ) 2
      · simpa only [Real.norm_eq_abs] using (hb2 s hs).trans (le_trans (le_max_right _ _) (le_max_right _ _))
      · by_cases hlt : s < 0
        · have hev : deriv θ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu => by rw [(h0_ev u hu).deriv_eq, deriv_const]
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
        · push Not at hlt
          have hgt : 1 < s := by simp only [mem_Icc, not_and_or, not_le] at hs; rcases hs with h | h <;> linarith
          have hev : deriv θ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu => by rw [(h1_ev u hu).deriv_eq, deriv_const]
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  obtain ⟨K_θ, hKθ1, hθ1_bd, hθ2_bd⟩ := hθ_d_bd
  let K_cap : ℝ := 1 + 1000 * K_θ
  refine ⟨K_cap, by positivity, fun z0 {r} hr => ?_⟩
  let a : ℝ := (13 / 49 : ℝ) -- `1 - (6/7)^2 = 13/49`
  have ha_pos : 0 < a := by norm_num
  let q : E d → ℝ := fun y => (inner ℝ (y - z0.1) (y - z0.1) - ((6 / 7 : ℝ) * r) ^ 2) / (a * r ^ 2)
  let χ_cap : E d → ℝ := fun y => 1 - θ (q y)
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    ((((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
  have hχ_cd : ContDiff ℝ 2 χ_cap :=
    (contDiff_const.sub (hθ_cd.comp hq_cd)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hq_fd : ∀ y : E d, HasFDerivAt q ((2 / (a * r ^ 2)) • innerSL ℝ (y - z0.1)) y := fun y => by
    have hsq0 : HasFDerivAt (fun w : E d => inner ℝ w w) ((2 : ℝ) • innerSL ℝ (y - z0.1)) (y - z0.1) := by
      refine ((hasFDerivAt_id (y - z0.1)).inner ℝ (hasFDerivAt_id (y - z0.1))).congr_fderiv ?_
      ext w
      have hcomm : inner ℝ w (y - z0.1) = inner ℝ (y - z0.1) w := real_inner_comm (y - z0.1) w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        fderivInnerCLM_apply, smul_apply, smul_eq_mul]
      change inner ℝ (y - z0.1) w + inner ℝ w (y - z0.1) = 2 * inner ℝ (y - z0.1) w
      linarith
    have hs : HasFDerivAt (fun w : E d => inner ℝ (w - z0.1) (w - z0.1)) ((2 : ℝ) • innerSL ℝ (y - z0.1)) y := by
      have hcomp := hsq0.comp y ((hasFDerivAt_id y).sub (hasFDerivAt_const z0.1 y))
      rw [sub_zero, ContinuousLinearMap.comp_id] at hcomp; exact hcomp
    have h2 := (hs.sub_const (((6 / 7 : ℝ) * r) ^ 2)).mul_const (a * r ^ 2)⁻¹
    have hfn : q = fun w => (inner ℝ (w - z0.1) (w - z0.1) - ((6 / 7 : ℝ) * r) ^ 2) * (a * r ^ 2)⁻¹ :=
      funext fun w => div_eq_mul_inv _ _
    have hL : (2 / (a * r ^ 2)) • innerSL ℝ (y - z0.1) = (a * r ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (y - z0.1)) := by
      ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]; ring
    rw [hfn, hL]; exact h2
  have hq_ev0 : ∀ y : E d, r < ‖y - z0.1‖ → χ_cap =ᶠ[𝓝 y] 0 := fun y hy =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hy) fun w hw => by
      dsimp [χ_cap, q]; rw [real_inner_self_eq_norm_sq]
      have hsq : r ^ 2 < ‖w - z0.1‖ ^ 2 := pow_lt_pow_left₀ hw hr.le two_ne_zero
      have hge1 : 1 ≤ (‖w - z0.1‖ ^ 2 - ((6 / 7 : ℝ) * r) ^ 2) / (a * r ^ 2) := by
        rw [one_le_div (by positivity)]; dsimp [a]; nlinarith
      rw [hθ_1 _ hge1, sub_self]
  have hq_d_le : ∀ y : E d, ‖y - z0.1‖ ≤ r → ‖fderiv ℝ q y‖ ≤ 10 * r⁻¹ ∧ ‖iteratedFDeriv ℝ 2 q y‖ ≤ 10 * r ^ (-2 : ℝ) := fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [(hq_fd y).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < a * r ^ 2)]
      have hin : |inner ℝ (y - z0.1) v| ≤ r * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg v))
      have hcoeff : 2 / (a * r ^ 2) * r ≤ 10 * r⁻¹ := by
        dsimp [a]; field_simp [hr.ne']; norm_num
      calc 2 / (a * r ^ 2) * |inner ℝ (y - z0.1) v| ≤ 2 / (a * r ^ 2) * (r * ‖v‖) := mul_le_mul_of_nonneg_left hin (by positivity)
        _ = (2 / (a * r ^ 2) * r) * ‖v‖ := by ring
        _ ≤ (10 * r⁻¹) * ‖v‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)
    · rw [norm_iteratedFDeriv_two_eq]
      have hfeq : fderiv ℝ q = fun w => (2 / (a * r ^ 2)) • innerSL ℝ (w - z0.1) := funext fun w => (hq_fd w).fderiv
      have hfd2 : HasFDerivAt (fun w : E d => (2 / (a * r ^ 2)) • innerSL ℝ (w - z0.1))
          ((2 / (a * r ^ 2)) • (innerSL ℝ : E d →L[ℝ] (E d →L[ℝ] ℝ))) y := by
        have hcomp := ((innerSL ℝ : E d →L[ℝ] (E d →L[ℝ] ℝ)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub (hasFDerivAt_const z0.1 y))).const_smul (2 / (a * r ^ 2))
        have hL : (2 / (a * r ^ 2)) • ((innerSL ℝ : E d →L[ℝ] (E d →L[ℝ] ℝ)).comp
            (ContinuousLinearMap.id ℝ (E d) - 0)) =
            (2 / (a * r ^ 2)) • (innerSL ℝ : E d →L[ℝ] (E d →L[ℝ] ℝ)) := by
          ext v w; simp only [smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, sub_zero]
        rwa [hL] at hcomp
      rw [hfeq, hfd2.fderiv]
      have hrm2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
      rw [hrm2]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      change |2 / (a * r ^ 2) * inner ℝ v w| ≤ _
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (a * r ^ 2))]
      have hc : 2 / (a * r ^ 2) ≤ 10 * (r ^ 2)⁻¹ := by dsimp [a]; rw [div_eq_mul_inv, mul_inv]; nlinarith [inv_pos.mpr (sq_pos_of_pos hr)]
      calc 2 / (a * r ^ 2) * |inner ℝ v w| ≤ (10 * (r ^ 2)⁻¹) * (‖v‖ * ‖w‖) := mul_le_mul hc (abs_real_inner_le_norm v w) (abs_nonneg _) (by positivity)
        _ = 10 * (r ^ 2)⁻¹ * ‖v‖ * ‖w‖ := by ring
  refine ⟨χ_cap, hχ_cd, fun y hy => ?_, fun y hy => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · dsimp [χ_cap, q]; rw [real_inner_self_eq_norm_sq]
    have hsq : ‖y - z0.1‖ ^ 2 ≤ ((6 / 7 : ℝ) * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [hθ_0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]
  · dsimp [χ_cap, q]; rw [real_inner_self_eq_norm_sq]
    have hsq : r ^ 2 ≤ ‖y - z0.1‖ ^ 2 := pow_le_pow_left₀ hr.le hy 2
    have hge1 : 1 ≤ (‖y - z0.1‖ ^ 2 - ((6 / 7 : ℝ) * r) ^ 2) / (a * r ^ 2) := by rw [one_le_div (by positivity)]; dsimp [a]; nlinarith
    rw [hθ_1 _ hge1, sub_self]
  · have := hθ_01 (q y); dsimp [χ_cap, K_cap]; rw [abs_of_nonneg (by linarith)]; linarith
  · by_cases hy : ‖y - z0.1‖ ≤ r
    · have hfd : fderiv ℝ χ_cap y = -(deriv θ (q y) • fderiv ℝ q y) := by
        have h1 := ((hθ_cd.differentiable (by simp) (q y)).hasDerivAt.comp_hasFDerivAt y (hq_cd.differentiable (by simp) y).hasFDerivAt)
        have h2 := h1.neg.const_add (1 : ℝ)
        have hfn : χ_cap = fun x => 1 + (-θ ∘ q) x := funext fun z => by dsimp [χ_cap, Function.comp]; ring
        rw [hfn, h2.fderiv]
      rw [hfd, norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hθ1_bd _) (hq_d_le y hy).1 (norm_nonneg _) (by linarith)).trans (by dsimp [K_cap]; nlinarith [inv_pos.mpr hr])
    · rw [(hq_ev0 y (not_le.mp hy)).fderiv_eq]
      change ‖fderiv ℝ (fun _ : E d => (0 : ℝ)) y‖ ≤ _
      rw [fderiv_const_apply, norm_zero]; positivity
  · by_cases hy : ‖y - z0.1‖ ≤ r
    · have hd2 : iteratedFDeriv ℝ 2 χ_cap y = -iteratedFDeriv ℝ 2 (θ ∘ q) y := by
        have h1 := iteratedFDeriv_sub_apply (f := fun _ : E d => (1 : ℝ)) (g := θ ∘ q) (x := y) (i := 2) contDiffAt_const ((hθ_cd.comp hq_cd).contDiffAt.of_le (by simp))
        have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (1 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
        have hfn : χ_cap = (fun _ : E d => (1 : ℝ)) - (θ ∘ q) := funext fun _ => rfl
        rw [hfn, h1, h0, zero_sub]
      rw [hd2, norm_neg]
      refine (comp_two_norm_le (hθ_cd.contDiffAt.of_le (by simp)) (hq_cd.contDiffAt.of_le (by simp))).trans ?_
      have hθ1' : ‖fderiv ℝ θ (q y)‖ ≤ K_θ := by rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]; exact hθ1_bd _
      have hθ2' : ‖iteratedFDeriv ℝ 2 θ (q y)‖ ≤ K_θ := by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs]; exact hθ2_bd _
      have h1 := mul_le_mul hθ2' (pow_le_pow_left₀ (norm_nonneg _) (hq_d_le y hy).1 2) (sq_nonneg _) (by linarith)
      have h2 := mul_le_mul hθ1' (hq_d_le y hy).2 (norm_nonneg _) (by linarith)
      have hr2 : (10 * r⁻¹) ^ 2 = 100 * r ^ (-2 : ℝ) := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le]; norm_num
      rw [hr2] at h1; dsimp [K_cap]; nlinarith [Real.rpow_pos_of_pos hr (-2 : ℝ)]
    · rw [(EventuallyEq.iteratedFDeriv ℝ (hq_ev0 y (not_le.mp hy)) 2).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
      change ‖iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y‖ ≤ _; rw [h0, norm_zero]; positivity

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailNear
