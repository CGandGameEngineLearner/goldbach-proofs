import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorBase

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorBase

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorPotential

/-! ### Uniform `O(log^2(2W))` Centered Tail & Chord Potential Bounds -/

private lemma tailK_le_zero {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (r : ℝ) :
    tailK s L r ≤ tailK s L 0 := by
  unfold tailK
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le)
  have hc : 0 < L ^ (-2 : ℝ) := Real.rpow_pos_of_pos hL _
  have hint0 : IntegrableOn (fun a : ℝ => a ^ (s / 2 - 1)) (Set.Ioo (0 : ℝ) (L ^ (-2 : ℝ))) volume := by
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := L ^ (-2 : ℝ)) (r := s / 2 - 1) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).mp hi
  have hintr : IntegrableOn (fun a : ℝ => Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1))
      (Set.Ioo (0 : ℝ) (L ^ (-2 : ℝ))) volume := by
    refine hint0.mono' ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun a ha => ?_))
    · exact ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).aestronglyMeasurable.mul
        (measurable_id.pow_const _).aestronglyMeasurable)
    · have ha0 : 0 < a := ha.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ha0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ha0.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))
  have h0_eq : (fun a : ℝ => Real.exp (-a * (0 : ℝ) ^ 2) * a ^ (s / 2 - 1)) = fun a => a ^ (s / 2 - 1) := by
    funext a; simp
  rw [h0_eq]
  exact setIntegral_mono_on hintr hint0 measurableSet_Ioo fun a ha =>
    mul_le_of_le_one_left (Real.rpow_nonneg ha.1.le _) (Real.exp_le_one_iff.mpr (by nlinarith [ha.1, sq_nonneg r]))

/-- Helper: shifted radial cutoff `v ↦ radCutEd r (v - c)` has `C^4` derivative bound `C_cut * r^(-k)`. -/
private lemma radCutEd_shift_deriv_bound {d : ℕ} {C_cut r : ℝ} (hr : 0 < r) (c : Ed d)
    (hcut_bd : ∀ {r' : ℝ}, 0 < r' → ∀ k ≤ 4, ∀ v : Ed d, ‖iteratedFDeriv ℝ k (radCutEd (d := d) r') v‖ ≤ C_cut * r' ^ (-(k : ℤ))) :
    ContDiff ℝ 4 (fun v : Ed d => radCutEd r (v - c)) ∧
    ∀ k ≤ 4, ∀ v : Ed d, ‖iteratedFDeriv ℝ k (fun v' => radCutEd r (v' - c)) v‖ ≤ C_cut * r ^ (-(k : ℤ)) := by
  have hcd : ContDiff ℝ 4 (fun v : Ed d => radCutEd r (v - c)) :=
    ((radCutEd_contDiff (d := d) r).comp (contDiff_id.sub contDiff_const)).of_le (by simp)
  refine ⟨hcd, fun k hk v => ?_⟩
  rw [iteratedFDeriv_comp_sub]
  exact hcut_bd hr k hk (v - c)

/-- Helper for the outer remainder piece `g_rem` in `centered_shell_single_bound`. -/
private lemma centered_shell_grem_bound {d M : ℕ} (hd : 2 ≤ d)
    {pts : Fin M → Ed d} {ρ C_cnt C_amp C_cut C_ep : ℝ}
    (hC_amp : 0 < C_amp) (hC_cut : 0 < C_cut) (hC_ep_pos : 0 < C_ep)
    (hcut_bd : ∀ {r : ℝ}, 0 < r → ∀ k ≤ 4, ∀ v : Ed d, ‖iteratedFDeriv ℝ k (radCutEd (d := d) r) v‖ ≤ C_cut * r ^ (-(k : ℤ)))
    (z_D : Ed d) {W Tj : ℝ} (hW1 : 1 ≤ W) (hTj1 : 1 ≤ Tj) (hTj_dW : Tj ≤ (d : ℝ) * W)
    (hcount : ∀ (z0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ (d : ℝ) * W → 0 ≤ B →
      ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
        (∀ x, t < ‖x - z0‖ → ψ x = 0) →
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
        |eucSigned d M pts ρ (boxSet d z_D W) ψ| ≤ C_cnt * B * t ^ (d - 1) * Real.log (2 * t))
    {f : Ed d → ℝ} (hf_cd : ContDiff ℝ 4 f) (u : Ed d)
    (hf_bd : ∀ k ≤ 4, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ k f v‖ ≤ (C_amp * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖u - v‖ ^ 2) / (32 * Tj ^ 2)))
    (hCep_all : ∀ p ≤ d + 2, ∀ s : ℝ, 0 ≤ s → s ^ p * Real.exp (-(s ^ 2) / 512) ≤ C_ep)
    (M_j : ℕ) (hMj_gt : (d : ℝ) * W < (2 : ℝ) ^ (M_j + 1) * Tj) :
    let zc := boxCenter d z_D W
    let g_rem : Ed d → ℝ := fun v =>
      f v * ((1 - radCutEd ((2 : ℝ) ^ M_j * Tj / 2) (v - u)) * radCutEd ((d : ℝ) * W / 2) (v - zc))
    ContDiff ℝ 4 g_rem ∧
    |eucSigned d M pts ρ (boxSet d z_D W) g_rem| ≤
      C_cnt * (64 * C_amp * C_cut * (1 + 256 * C_cut) * C_ep) * Real.log (2 * ((d : ℝ) * W)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hW_pos : 0 < W := by linarith
  have hTj_pos : 0 < Tj := by linarith
  have hdW_pos : 0 < (d : ℝ) * W := by positivity
  have hdW_ge1 : 1 ≤ (d : ℝ) * W := by nlinarith
  set D := boxSet d z_D W
  set zc := boxCenter d z_D W
  let φ_r : ℝ → Ed d → ℝ := fun r v => radCutEd r (v - u)
  let ψ_D : Ed d → ℝ := fun v => radCutEd ((d : ℝ) * W / 2) (v - zc)
  let χ_rem : Ed d → ℝ := fun v => (1 - φ_r ((2 : ℝ) ^ M_j * Tj / 2) v) * ψ_D v
  let g_rem : Ed d → ℝ := fun v => f v * χ_rem v
  have hχrem_cd : ContDiff ℝ 4 χ_rem :=
    (contDiff_const.sub (radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1).mul
      (radCutEd_shift_deriv_bound (by positivity) zc hcut_bd).1
  have hgrem_cd : ContDiff ℝ 4 g_rem := hf_cd.mul hχrem_cd
  refine ⟨hgrem_cd, ?_⟩
  have hsupp : ∀ v : Ed d, (d : ℝ) * W < ‖v - zc‖ → g_rem v = 0 := fun v hv => by
    dsimp only [g_rem, χ_rem, ψ_D]; rw [radCutEd_eq_zero (by positivity) (by linarith), mul_zero, mul_zero]
  have hrad_ge : (d : ℝ) * W / 4 ≤ (2 : ℝ) ^ M_j * Tj / 2 := by
    have h2s : (2 : ℝ) ^ (M_j + 1) = 2 * (2 : ℝ) ^ M_j := by rw [pow_succ']
    rw [h2s] at hMj_gt; linarith
  have hd_bd : ∀ k ≤ 2, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ k g_rem v‖ ≤
        (64 * C_amp * C_cut * (1 + 256 * C_cut) * C_ep * ((d : ℝ) * W) ^ (-((d : ℝ) - 1))) *
          ((d : ℝ) * W) ^ (-(k : ℤ)) := fun k hk v => by
    by_cases hv_in : ‖v - u‖ < (2 : ℝ) ^ M_j * Tj / 2
    · have hev : g_rem =ᶠ[𝓝 v] 0 := by
        have hopen : IsOpen {w : Ed d | ‖w - u‖ < (2 : ℝ) ^ M_j * Tj / 2} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        filter_upwards [hopen.mem_nhds hv_in] with w hw
        dsimp only [g_rem, χ_rem, φ_r]
        rw [radCutEd_eq_one (by positivity) (show ‖w - u‖ ≤ _ from le_of_lt hw), sub_self, zero_mul, mul_zero]; rfl
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]; positivity
    · push Not at hv_in
      let lam : ℝ := (d : ℝ) * W / Tj
      have hlam_ge1 : 1 ≤ lam := (one_le_div hTj_pos).mpr hTj_dW
      have hexp_le : Real.exp (-(‖u - v‖ ^ 2) / (32 * Tj ^ 2)) ≤ Real.exp (-(lam ^ 2) / 512) := by
        refine Real.exp_le_exp.mpr ?_
        have hge : (d : ℝ) * W / 4 ≤ ‖u - v‖ := by rw [norm_sub_rev]; linarith
        have hsq : ((d : ℝ) * W / 4) ^ 2 ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
        have hlam_eq : lam ^ 2 / 512 = ((d : ℝ) * W / 4) ^ 2 / (32 * Tj ^ 2) := by dsimp [lam]; field_simp [hTj_pos.ne']; ring
        rw [neg_div, neg_div, neg_le_neg_iff, hlam_eq]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      have h1sub_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun w => 1 - φ_r ((2 : ℝ) ^ M_j * Tj / 2) w) v‖ ≤
          (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ)) := fun j hj => by
        cases j with
        | zero =>
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
          simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
          have hb := radCutEd_bounds ((2 : ℝ) ^ M_j * Tj / 2) (v - u)
          rw [abs_of_nonneg (by linarith : 0 ≤ 1 - φ_r _ v)]; linarith
        | succ j' =>
          have hj4 : (((j' + 1 : ℕ) : WithTop ℕ∞)) ≤ (4 : WithTop ℕ∞) := by exact_mod_cast (show j' + 1 ≤ 4 by omega)
          have hsub := iteratedFDeriv_sub_apply (f := fun _ : Ed d => (1 : ℝ))
            (g := φ_r ((2 : ℝ) ^ M_j * Tj / 2)) (x := v) (i := j' + 1) contDiffAt_const
            ((radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1.contDiffAt.of_le hj4)
          have h0 : iteratedFDeriv ℝ (j' + 1) (fun _ : Ed d => (1 : ℝ)) v = 0 := by rw [iteratedFDeriv_succ_const]; rfl
          change ‖iteratedFDeriv ℝ (j' + 1) ((fun _ : Ed d => (1 : ℝ)) - φ_r ((2 : ℝ) ^ M_j * Tj / 2)) v‖ ≤ _
          rw [hsub, h0, zero_sub, norm_neg]
          refine ((radCutEd_shift_deriv_bound (by positivity) u hcut_bd).2 (j' + 1) (by omega) v).trans ?_
          have hinv : ((2 : ℝ) ^ M_j * Tj / 2) ^ (-((j' + 1 : ℕ) : ℤ)) ≤ 16 * ((d : ℝ) * W) ^ (-((j' + 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            have h1 : ((d : ℝ) * W / 4) ^ (j' + 1) ≤ ((2 : ℝ) ^ M_j * Tj / 2) ^ (j' + 1) :=
              pow_le_pow_left₀ (by positivity) hrad_ge _
            have h2 := inv_anti₀ (by positivity) h1
            have h2' : (((d : ℝ) * W / 4) ^ (j' + 1))⁻¹ = (4 : ℝ) ^ (j' + 1) * (((d : ℝ) * W) ^ (j' + 1))⁻¹ := by
              rw [div_pow, inv_div, div_eq_mul_inv]
            rw [h2'] at h2
            have h4j : (4 : ℝ) ^ (j' + 1) ≤ 16 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
            exact h2.trans (mul_le_mul_of_nonneg_right h4j (by positivity : (0 : ℝ) ≤ (((d : ℝ) * W) ^ (j' + 1))⁻¹))
          have hleC : C_cut * 16 ≤ 1 + 16 * C_cut := by linarith
          calc C_cut * ((2 : ℝ) ^ M_j * Tj / 2) ^ (-((j' + 1 : ℕ) : ℤ))
              ≤ C_cut * (16 * ((d : ℝ) * W) ^ (-((j' + 1 : ℕ) : ℤ))) := mul_le_mul_of_nonneg_left hinv hC_cut.le
            _ = (C_cut * 16) * ((d : ℝ) * W) ^ (-((j' + 1 : ℕ) : ℤ)) := by ring
            _ ≤ (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-((j' + 1 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_right hleC (zpow_nonneg hdW_pos.le _)
      have hψD_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j ψ_D v‖ ≤ (4 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ)) := fun j hj => by
        refine ((radCutEd_shift_deriv_bound (by positivity) zc hcut_bd).2 j (by omega) v).trans ?_
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow, inv_div, div_eq_mul_inv]
        have h2j : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
        calc C_cut * ((2 : ℝ) ^ j * (((d : ℝ) * W) ^ j)⁻¹) = (2 : ℝ) ^ j * C_cut * (((d : ℝ) * W) ^ j)⁻¹ := by ring
          _ ≤ 4 * C_cut * (((d : ℝ) * W) ^ j)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j hC_cut.le) (by positivity)
      have hχrem_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j χ_rem v‖ ≤
          (16 * C_cut * (1 + 16 * C_cut)) * ((d : ℝ) * W) ^ (-(j : ℤ)) := fun j hj => by
        have hj4 : ((j : ℕ∞) : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by
          change ((j : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (show j ≤ 4 by omega)
        refine (norm_iteratedFDeriv_mul_le (contDiff_const.sub (radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1)
          (radCutEd_shift_deriv_bound (by positivity) zc hcut_bd).1 v (n := j) hj4).trans ?_
        have ht : ∀ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w => 1 - φ_r ((2 : ℝ) ^ M_j * Tj / 2) w) v‖ *
              ‖iteratedFDeriv ℝ (j - i) ψ_D v‖ ≤
              (j.choose i : ℝ) * (4 * C_cut * (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ))) := fun i hi => by
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : ((d : ℝ) * W) ^ (-(i : ℤ)) * ((d : ℝ) * W) ^ (-((j - i : ℕ) : ℤ)) = ((d : ℝ) * W) ^ (-(j : ℤ)) := by
            rw [← zpow_add₀ hdW_pos.ne']; congr 1; omega
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ ((1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-(i : ℤ))) * ((4 * C_cut) * ((d : ℝ) * W) ^ (-((j - i : ℕ) : ℤ))) :=
                mul_le_mul (h1sub_bd i (by omega)) (hψD_bd (j - i) (by omega)) (norm_nonneg _) (by positivity)
            _ = 4 * C_cut * (1 + 16 * C_cut) * (((d : ℝ) * W) ^ (-(i : ℤ)) * ((d : ℝ) * W) ^ (-((j - i : ℕ) : ℤ))) := by ring
            _ = 4 * C_cut * (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ)) := by rw [hpow]
        refine (Finset.sum_le_sum ht).trans ?_
        rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 ^ j : ℝ) from by
          exact_mod_cast Nat.sum_range_choose j]
        have h2j : (2 ^ j : ℝ) ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
        have hnn : 0 ≤ 4 * C_cut * (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ)) := by positivity
        calc (2 ^ j : ℝ) * (4 * C_cut * (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ)))
            ≤ 4 * (4 * C_cut * (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ))) := mul_le_mul_of_nonneg_right h2j hnn
          _ = 16 * C_cut * (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ)) := by ring
      have hk4 : ((k : ℕ∞) : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by
        change ((k : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (show k ≤ 4 by omega)
      refine (norm_iteratedFDeriv_mul_le hf_cd hχrem_cd v (n := k) hk4).trans ?_
      have ht : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (k - i) χ_rem v‖ ≤
            (k.choose i : ℝ) * (16 * C_amp * C_cut * (1 + 16 * C_cut) * C_ep *
              ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(k : ℤ))) := fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hfi := (hf_bd i (by omega) v).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        have hdW_eq : (d : ℝ) * W = lam * Tj := by dsimp [lam]; field_simp [hTj_pos.ne']
        have hscale : Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(i : ℤ)) =
            lam ^ (d - 1 + i) * (((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(i : ℤ))) := by
          have hlam_pos : 0 < lam := by positivity
          rw [hdW_eq, Real.mul_rpow hlam_pos.le hTj_pos.le, mul_zpow lam Tj (-(i : ℤ)),
            Real.rpow_neg hlam_pos.le,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
            Real.rpow_natCast, pow_add]
          simp only [zpow_neg, zpow_natCast]
          field_simp [(pow_pos hlam_pos (d - 1)).ne', (pow_pos hlam_pos i).ne']
        have hfi' : ‖iteratedFDeriv ℝ i f v‖ ≤
            C_amp * (lam ^ (d - 1 + i) * (((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(i : ℤ)))) *
              Real.exp (-(lam ^ 2) / 512) := by
          rw [← hscale]; simpa only [mul_assoc] using hfi
        have hpow : ((d : ℝ) * W) ^ (-(i : ℤ)) * ((d : ℝ) * W) ^ (-((k - i : ℕ) : ℤ)) = ((d : ℝ) * W) ^ (-(k : ℤ)) := by
          rw [← zpow_add₀ hdW_pos.ne']; congr 1; omega
        have habs := hCep_all (d - 1 + i) (by omega) lam (by positivity)
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (k - i) χ_rem v‖
            ≤ (C_amp * (lam ^ (d - 1 + i) * (((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(i : ℤ)))) *
                  Real.exp (-(lam ^ 2) / 512)) *
                (16 * C_cut * (1 + 16 * C_cut) * ((d : ℝ) * W) ^ (-((k - i : ℕ) : ℤ))) :=
              mul_le_mul hfi' (hχrem_bd (k - i) (by omega)) (norm_nonneg _) (by positivity)
          _ = 16 * C_amp * C_cut * (1 + 16 * C_cut) * (lam ^ (d - 1 + i) * Real.exp (-(lam ^ 2) / 512)) *
                ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * (((d : ℝ) * W) ^ (-(i : ℤ)) * ((d : ℝ) * W) ^ (-((k - i : ℕ) : ℤ))) := by ring
          _ ≤ 16 * C_amp * C_cut * (1 + 16 * C_cut) * C_ep *
                ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(k : ℤ)) := by
              rw [hpow]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left habs (by positivity)) (by positivity)) (by positivity)
      refine (Finset.sum_le_sum ht).trans ?_
      rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) from by
        exact_mod_cast Nat.sum_range_choose k]
      have h2k : (2 ^ k : ℝ) ≤ 4 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
      have h16 : 1 + 16 * C_cut ≤ 1 + 256 * C_cut := by linarith
      calc (2 ^ k : ℝ) * (16 * C_amp * C_cut * (1 + 16 * C_cut) * C_ep *
              ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(k : ℤ)))
          ≤ 4 * (16 * C_amp * C_cut * (1 + 256 * C_cut) * C_ep *
              ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(k : ℤ))) :=
            mul_le_mul h2k (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16 (by positivity)) hC_ep_pos.le)
              (by positivity)) (by positivity)) (by positivity) (by norm_num)
        _ = _ := by ring
  have hb := hcount zc ((d : ℝ) * W)
    (64 * C_amp * C_cut * (1 + 256 * C_cut) * C_ep * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)))
    hdW_ge1 le_rfl (by positivity) g_rem (hgrem_cd.of_le (by norm_num)) hsupp hd_bd
  have hcancel : ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (d - 1) = 1 := by
    rw [Real.rpow_neg hdW_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hdW_pos _).ne']
  calc |eucSigned d M pts ρ D g_rem|
      ≤ C_cnt * (64 * C_amp * C_cut * (1 + 256 * C_cut) * C_ep * ((d : ℝ) * W) ^ (-((d : ℝ) - 1))) *
          ((d : ℝ) * W) ^ (d - 1) * Real.log (2 * ((d : ℝ) * W)) := hb
    _ = C_cnt * (64 * C_amp * C_cut * (1 + 256 * C_cut) * C_ep) *
          (((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (d - 1)) * Real.log (2 * ((d : ℝ) * W)) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- Single dyadic shell `j` bound: `|eucSigned(Z, D, f)| ≤ C * log(2 * d * W)` uniformly for `u ∈ D`. -/
private lemma centered_shell_single_bound {d M : ℕ} (hd : 2 ≤ d)
    {pts : Fin M → Ed d} {ρ C_cnt C_amp C_cut : ℝ}
    (hC_cnt : 0 < C_cnt) (hC_amp : 0 < C_amp) (hC_cut : 0 < C_cut)
    (hcut_bd : ∀ {r : ℝ}, 0 < r → ∀ k ≤ 4, ∀ v : Ed d, ‖iteratedFDeriv ℝ k (radCutEd (d := d) r) v‖ ≤ C_cut * r ^ (-(k : ℤ)))
    (z_D : Ed d) {W Tj : ℝ} (hW1 : 1 ≤ W) (hTj1 : 1 ≤ Tj) (hTj_dW : Tj ≤ (d : ℝ) * W)
    (hcount : ∀ (z0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ (d : ℝ) * W → 0 ≤ B →
      ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
        (∀ x, t < ‖x - z0‖ → ψ x = 0) →
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
        |eucSigned d M pts ρ (boxSet d z_D W) ψ| ≤ C_cnt * B * t ^ (d - 1) * Real.log (2 * t))
    {f : Ed d → ℝ} (hf_cd : ContDiff ℝ 4 f) (u : Ed d)
    (hf_bd : ∀ k ≤ 4, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ k f v‖ ≤ (C_amp * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖u - v‖ ^ 2) / (32 * Tj ^ 2)))
    {C_ep : ℝ} (hC_ep_pos : 0 < C_ep)
    (hCep_all : ∀ p ≤ d + 2, ∀ s : ℝ, 0 ≤ s → s ^ p * Real.exp (-(s ^ 2) / 512) ≤ C_ep) :
    |eucSigned d M pts ρ (boxSet d z_D W) f| ≤
      (C_cnt * (256 * C_amp * C_cut * (1 + 256 * C_cut) * C_ep)) * Real.log (2 * ((d : ℝ) * W)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hW_pos : 0 < W := by linarith
  have hTj_pos : 0 < Tj := by linarith
  have hdW_pos : 0 < (d : ℝ) * W := mul_pos hd_pos hW_pos
  have hdW_ge1 : 1 ≤ (d : ℝ) * W := by nlinarith
  set D := boxSet d z_D W
  set zc := boxCenter d z_D W
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hD_half : D ⊆ Metric.closedBall zc ((d : ℝ) * W / 2) := boxSet_subset_closedBall_half d (by omega) z_D hW_pos.le
  let M_j : ℕ := Nat.log 2 (Nat.floor ((d : ℝ) * W / Tj))
  have hfl_ge1 : 1 ≤ Nat.floor ((d : ℝ) * W / Tj) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ((one_le_div hTj_pos).mpr hTj_dW)).ne'
  have hMj_le : (2 : ℝ) ^ M_j * Tj ≤ (d : ℝ) * W := by
    have h1 : (2 : ℝ) ^ M_j ≤ (Nat.floor ((d : ℝ) * W / Tj) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (Nat.floor ((d : ℝ) * W / Tj) : ℝ) ≤ (d : ℝ) * W / Tj := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hTj_pos).mp (h1.trans h2)
  have hMj_gt : (d : ℝ) * W < (2 : ℝ) ^ (M_j + 1) * Tj := by
    have hnat : Nat.floor ((d : ℝ) * W / Tj) + 1 ≤ 2 ^ (M_j + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.floor ((d : ℝ) * W / Tj)))
    have hreal : ((Nat.floor ((d : ℝ) * W / Tj) : ℝ) + 1) ≤ (2 : ℝ) ^ (M_j + 1) := by exact_mod_cast hnat
    have h2 : (d : ℝ) * W / Tj < (Nat.floor ((d : ℝ) * W / Tj) : ℝ) + 1 := Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hTj_pos).mp (h2.trans_le hreal)
  let φ_r : ℝ → Ed d → ℝ := fun r v => radCutEd r (v - u)
  let ψ_D : Ed d → ℝ := fun v => radCutEd ((d : ℝ) * W / 2) (v - zc)
  let g0 : Ed d → ℝ := fun v => f v * φ_r (Tj / 2) v
  let gm : ℕ → Ed d → ℝ := fun m v => f v * (φ_r ((2 : ℝ) ^ m * Tj / 2) v - φ_r ((2 : ℝ) ^ (m - 1) * Tj / 2) v)
  let g_rem : Ed d → ℝ := fun v => f v * ((1 - φ_r ((2 : ℝ) ^ M_j * Tj / 2) v) * ψ_D v)
  have hdecomp : ∀ v ∈ D, f v = g0 v + (∑ m ∈ Finset.Icc 1 M_j, gm m v) + g_rem v := fun v hv => by
    have hψ1 : ψ_D v = 1 := radCutEd_eq_one (by positivity) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_half hv)
    have htel : φ_r (Tj / 2) v + (∑ m ∈ Finset.Icc 1 M_j, (φ_r ((2 : ℝ) ^ m * Tj / 2) v - φ_r ((2 : ℝ) ^ (m - 1) * Tj / 2) v)) =
        φ_r ((2 : ℝ) ^ M_j * Tj / 2) v := by
      clear hMj_le hMj_gt hfl_ge1
      induction M_j with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub]; linarith
    dsimp only [g0, gm, g_rem]
    rw [hψ1, mul_one, ← Finset.mul_sum]
    have hsum_one : φ_r (Tj / 2) v + (∑ m ∈ Finset.Icc 1 M_j, (φ_r ((2 : ℝ) ^ m * Tj / 2) v - φ_r ((2 : ℝ) ^ (m - 1) * Tj / 2) v)) +
        (1 - φ_r ((2 : ℝ) ^ M_j * Tj / 2) v) = 1 := by linarith
    linear_combination -f v * hsum_one
  have hcont_int : ∀ {h : Ed d → ℝ}, Continuous h → IntegrableOn h D volume := fun {h} hc =>
    ((hc.continuousOn.integrableOn_compact (isCompact_closedBall zc ((d : ℝ) * W / 2))).mono_set hD_half)
  have hg0_cd : ContDiff ℝ 4 g0 := hf_cd.mul (radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1
  have hg0_bd : |eucSigned d M pts ρ D g0| ≤ C_cnt * (64 * C_amp * C_cut) * Real.log (2 * ((d : ℝ) * W)) := by
    have hsupp : ∀ v : Ed d, Tj < ‖v - u‖ → g0 v = 0 := fun v hv => by
      dsimp only [g0, φ_r]; rw [radCutEd_eq_zero (by positivity) (by linarith), mul_zero]
    have hd_bd : ∀ k ≤ 2, ∀ v : Ed d, ‖iteratedFDeriv ℝ k g0 v‖ ≤ (64 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(k : ℤ)) := fun k hk v => by
      have hf1 : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j f v‖ ≤ (C_amp * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(j : ℤ)) := fun j hj =>
        (hf_bd j hj v).trans (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
      have hk4 : ((k : ℕ∞) : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by
        change ((k : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (show k ≤ 4 by omega)
      refine (norm_iteratedFDeriv_mul_le hf_cd (radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1 v (n := k) hk4).trans ?_
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (k - i) (φ_r (Tj / 2)) v‖ ≤
            (k.choose i : ℝ) * (4 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ))) := fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : Tj ^ (-(i : ℤ)) * Tj ^ (-((k - i : ℕ) : ℤ)) = Tj ^ (-(k : ℤ)) := by
          rw [← zpow_add₀ hTj_pos.ne']; congr 1; omega
        have h2ki : (Tj / 2) ^ (-((k - i : ℕ) : ℤ)) ≤ 4 * Tj ^ (-((k - i : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow, inv_div, div_eq_mul_inv]
          have h2le : (2 : ℝ) ^ (k - i) ≤ 4 := (pow_le_pow_right₀ (by norm_num) (by omega : k - i ≤ 2)).trans (by norm_num)
          exact mul_le_mul_of_nonneg_right h2le (by positivity : (0 : ℝ) ≤ (Tj ^ (k - i))⁻¹)
        have hφki : ‖iteratedFDeriv ℝ (k - i) (φ_r (Tj / 2)) v‖ ≤ (4 * C_cut) * Tj ^ (-((k - i : ℕ) : ℤ)) :=
          ((radCutEd_shift_deriv_bound (by positivity) u hcut_bd).2 (k - i) (by omega) v).trans
            ((mul_le_mul_of_nonneg_left h2ki hC_cut.le).trans_eq (by ring))
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (k - i) (φ_r (Tj / 2)) v‖
            ≤ (C_amp * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(i : ℤ))) * ((4 * C_cut) * Tj ^ (-((k - i : ℕ) : ℤ))) :=
              mul_le_mul (hf1 i (by omega)) hφki (norm_nonneg _) (by positivity)
          _ = 4 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * (Tj ^ (-(i : ℤ)) * Tj ^ (-((k - i : ℕ) : ℤ))) := by ring
          _ = 4 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) := by rw [hpow]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) from by
        exact_mod_cast Nat.sum_range_choose k]
      have h2k : (2 ^ k : ℝ) ≤ 4 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
      have hnn : 0 ≤ 4 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) := by positivity
      calc (2 ^ k : ℝ) * (4 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)))
          ≤ 4 * (4 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ))) :=
            mul_le_mul_of_nonneg_right h2k hnn
        _ ≤ 64 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) := by linarith
    have hb := hcount u Tj (64 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1))) hTj1 hTj_dW (by positivity)
      g0 (hg0_cd.of_le (by norm_num)) hsupp hd_bd
    have hTcancel : Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 1) = 1 := by
      rw [Real.rpow_neg hTj_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hTj_pos _).ne']
    have hlog_le : Real.log (2 * Tj) ≤ Real.log (2 * ((d : ℝ) * W)) := Real.log_le_log (by positivity) (by linarith)
    calc |eucSigned d M pts ρ D g0|
        ≤ C_cnt * (64 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (d - 1) * Real.log (2 * Tj) := hb
      _ = C_cnt * (64 * C_amp * C_cut) * (Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 1)) * Real.log (2 * Tj) := by ring
      _ = C_cnt * (64 * C_amp * C_cut) * Real.log (2 * Tj) := by rw [hTcancel, mul_one]
      _ ≤ C_cnt * (64 * C_amp * C_cut) * Real.log (2 * ((d : ℝ) * W)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hgm_cd : ∀ m ∈ Finset.Icc 1 M_j, ContDiff ℝ 4 (gm m) := fun m _ =>
    hf_cd.mul ((radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1.sub
      (radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1)
  have hgm_bd : ∀ m ∈ Finset.Icc 1 M_j,
      |eucSigned d M pts ρ D (gm m)| ≤
        C_cnt * (32 * C_amp * C_cut * C_ep) * ((1 / 2 : ℝ) ^ m) * Real.log (2 * ((d : ℝ) * W)) := fun m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M_j := (Finset.mem_Icc.mp hm).2
    let tm : ℝ := (2 : ℝ) ^ m * Tj
    have htm_pos : 0 < tm := by positivity
    have htm1 : 1 ≤ tm := by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith
    have htm_dW : tm ≤ (d : ℝ) * W := by
      have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ M_j := pow_le_pow_right₀ (by norm_num) hmM
      nlinarith
    have hsupp : ∀ v : Ed d, tm < ‖v - u‖ → gm m v = 0 := fun v hv => by
      dsimp only [gm, φ_r]
      have h1 : radCutEd (tm / 2) (v - u) = 0 := radCutEd_eq_zero (by positivity) (by linarith)
      have h2 : radCutEd ((2 : ℝ) ^ (m - 1) * Tj / 2) (v - u) = 0 := by
        refine radCutEd_eq_zero (by positivity) ?_
        have : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp [tm] at hv; nlinarith
      rw [h1, h2, sub_self, mul_zero]
    let φm : Ed d → ℝ := fun v => φ_r (tm / 2) v - φ_r ((2 : ℝ) ^ (m - 1) * Tj / 2) v
    have hφm_cd : ContDiff ℝ 4 φm :=
      (radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1.sub
        (radCutEd_shift_deriv_bound (by positivity) u hcut_bd).1
    have hd_bd : ∀ k ≤ 2, ∀ v : Ed d,
        ‖iteratedFDeriv ℝ k (gm m) v‖ ≤
          (32 * C_amp * C_cut * C_ep * ((1 / 2 : ℝ) ^ m) * tm ^ (-((d : ℝ) - 1))) * tm ^ (-(k : ℤ)) := fun k hk v => by
      by_cases hv_in : ‖v - u‖ < (2 : ℝ) ^ (m - 1) * Tj / 2
      · have hev : gm m =ᶠ[𝓝 v] 0 := by
          have hopen : IsOpen {w : Ed d | ‖w - u‖ < (2 : ℝ) ^ (m - 1) * Tj / 2} :=
            isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
          filter_upwards [hopen.mem_nhds hv_in] with w hw
          have hw' : ‖w - u‖ < (2 : ℝ) ^ (m - 1) * Tj / 2 := hw
          have h2le : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          dsimp only [gm, φ_r]
          rw [radCutEd_eq_one (by positivity) (by nlinarith : ‖w - u‖ ≤ (2 : ℝ) ^ m * Tj / 2),
            radCutEd_eq_one (by positivity) hw'.le, sub_self, mul_zero]; rfl
        rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]; positivity
      · push Not at hv_in
        have hexp_le : Real.exp (-(‖u - v‖ ^ 2) / (32 * Tj ^ 2)) ≤ Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512) := by
          refine Real.exp_le_exp.mpr ?_
          have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm1]
          have hge : (2 : ℝ) ^ m * Tj / 4 ≤ ‖u - v‖ := by rw [norm_sub_rev, h2m]; linarith
          have hsq : ((2 : ℝ) ^ m * Tj / 4) ^ 2 ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hφm_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j φm v‖ ≤ (8 * C_cut) * Tj ^ (-(j : ℤ)) := fun j hj => by
          have hj4 : ((j : ℕ) : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by exact_mod_cast (show j ≤ 4 by omega)
          have hrc1 := radCutEd_shift_deriv_bound (r := tm / 2) (by positivity) u hcut_bd
          have hrc2 := radCutEd_shift_deriv_bound (r := (2 : ℝ) ^ (m - 1) * Tj / 2) (by positivity) u hcut_bd
          have hsub := iteratedFDeriv_sub_apply (x := v) (i := j)
            (hrc1.1.contDiffAt.of_le hj4) (hrc2.1.contDiffAt.of_le hj4)
          change ‖iteratedFDeriv ℝ j (φ_r (tm / 2) - φ_r ((2 : ℝ) ^ (m - 1) * Tj / 2)) v‖ ≤ _
          rw [hsub]
          have hr1 : Tj / 2 ≤ tm / 2 := by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); dsimp [tm]; nlinarith
          have hr2 : Tj / 2 ≤ (2 : ℝ) ^ (m - 1) * Tj / 2 := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num); nlinarith
          have hinv_le : ∀ r : ℝ, Tj / 2 ≤ r → r ^ (-(j : ℤ)) ≤ 4 * Tj ^ (-(j : ℤ)) := fun r hr => by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            have h1 : (Tj / 2) ^ j ≤ r ^ j := pow_le_pow_left₀ (by positivity) hr j
            have h2 : (r ^ j)⁻¹ ≤ ((Tj / 2) ^ j)⁻¹ := inv_anti₀ (by positivity) h1
            have h2' : ((Tj / 2) ^ j)⁻¹ = (2 : ℝ) ^ j * (Tj ^ j)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]
            rw [h2'] at h2
            have h2j : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
            exact h2.trans (mul_le_mul_of_nonneg_right h2j (by positivity : (0 : ℝ) ≤ (Tj ^ j)⁻¹))
          refine (norm_sub_le _ _).trans ?_
          have hb1 : ‖iteratedFDeriv ℝ j (fun v' => radCutEd (tm / 2) (v' - u)) v‖ ≤
              4 * C_cut * Tj ^ (-(j : ℤ)) :=
            (hrc1.2 j (by omega) v).trans
              ((mul_le_mul_of_nonneg_left (hinv_le _ hr1) hC_cut.le).trans_eq (by ring))
          have hb2 : ‖iteratedFDeriv ℝ j (fun v' => radCutEd ((2 : ℝ) ^ (m - 1) * Tj / 2) (v' - u)) v‖ ≤
              4 * C_cut * Tj ^ (-(j : ℤ)) :=
            (hrc2.2 j (by omega) v).trans
              ((mul_le_mul_of_nonneg_left (hinv_le _ hr2) hC_cut.le).trans_eq (by ring))
          linarith only [hb1, hb2]
        have hk4 : ((k : ℕ∞) : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by
          change ((k : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (show k ≤ 4 by omega)
        refine (norm_iteratedFDeriv_mul_le hf_cd hφm_cd v (n := k) hk4).trans ?_
        have hterm : ∀ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (k - i) φm v‖ ≤
              (k.choose i : ℝ) * (8 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) *
                Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512)) := fun i hi => by
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : Tj ^ (-(i : ℤ)) * Tj ^ (-((k - i : ℕ) : ℤ)) = Tj ^ (-(k : ℤ)) := by
            rw [← zpow_add₀ hTj_pos.ne']; congr 1; omega
          have hfi := (hf_bd i (by omega) v).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (k - i) φm v‖
              ≤ (C_amp * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(i : ℤ)) * Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512)) *
                  (8 * C_cut * Tj ^ (-((k - i : ℕ) : ℤ))) :=
                mul_le_mul hfi (hφm_bd (k - i) (by omega)) (norm_nonneg _) (by positivity)
            _ = 8 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * (Tj ^ (-(i : ℤ)) * Tj ^ (-((k - i : ℕ) : ℤ))) *
                  Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512) := by ring
            _ = 8 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) *
                  Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512) := by rw [hpow]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) from by
          exact_mod_cast Nat.sum_range_choose k]
        have h2k : (2 ^ k : ℝ) ≤ 4 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
        have hscale : Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) =
            ((2 : ℝ) ^ m) ^ (d - 1 + k) * (tm ^ (-((d : ℝ) - 1)) * tm ^ (-(k : ℤ))) := by
          have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hpow1 : tm ^ (-((d : ℝ) - 1)) = ((2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Tj ^ (-((d : ℝ) - 1)) :=
            Real.mul_rpow h2m_pos.le hTj_pos.le
          have hpow2 : tm ^ (-(k : ℤ)) = ((2 : ℝ) ^ m) ^ (-(k : ℤ)) * Tj ^ (-(k : ℤ)) :=
            mul_zpow ((2 : ℝ) ^ m) Tj (-(k : ℤ))
          rw [hpow1, hpow2, Real.rpow_neg h2m_pos.le,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
            Real.rpow_natCast, pow_add]
          simp only [zpow_neg, zpow_natCast]
          field_simp [(pow_pos h2m_pos (d - 1)).ne', (pow_pos h2m_pos k).ne']
        have habs_exp : ((2 : ℝ) ^ m) ^ (d - 1 + k) * Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512) ≤
            C_ep * (1 / 2 : ℝ) ^ m := by
          have h1 := hCep_all (d + k) (by omega) ((2 : ℝ) ^ m) (by positivity)
          have hmul : ((2 : ℝ) ^ m) ^ (d + k) = ((2 : ℝ) ^ m) ^ (d - 1 + k) * (2 : ℝ) ^ m := by
            rw [← pow_succ]; congr 1; omega
          rw [hmul] at h1
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
          linarith
        have hnn_rhs : 0 ≤ 8 * C_amp * C_cut * (((2 : ℝ) ^ m) ^ (d - 1 + k) * (tm ^ (-((d : ℝ) - 1)) * tm ^ (-(k : ℤ)))) *
            Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512) := by positivity
        calc (2 ^ k : ℝ) * (8 * C_amp * C_cut * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) *
                Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512))
            = (2 ^ k : ℝ) * (8 * C_amp * C_cut * (((2 : ℝ) ^ m) ^ (d - 1 + k) * (tm ^ (-((d : ℝ) - 1)) * tm ^ (-(k : ℤ)))) *
                Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512)) := by rw [← hscale]; ring
          _ ≤ 4 * (8 * C_amp * C_cut * (((2 : ℝ) ^ m) ^ (d - 1 + k) * (tm ^ (-((d : ℝ) - 1)) * tm ^ (-(k : ℤ)))) *
                Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512)) := mul_le_mul_of_nonneg_right h2k hnn_rhs
          _ = 32 * C_amp * C_cut * (((2 : ℝ) ^ m) ^ (d - 1 + k) * Real.exp (-(((2 : ℝ) ^ m) ^ 2) / 512)) *
                tm ^ (-((d : ℝ) - 1)) * tm ^ (-(k : ℤ)) := by ring
          _ ≤ 32 * C_amp * C_cut * (C_ep * (1 / 2 : ℝ) ^ m) * tm ^ (-((d : ℝ) - 1)) * tm ^ (-(k : ℤ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left habs_exp (by positivity)) (by positivity)) (by positivity)
          _ = (32 * C_amp * C_cut * C_ep * ((1 / 2 : ℝ) ^ m) * tm ^ (-((d : ℝ) - 1))) * tm ^ (-(k : ℤ)) := by ring
    have hb := hcount u tm (32 * C_amp * C_cut * C_ep * ((1 / 2 : ℝ) ^ m) * tm ^ (-((d : ℝ) - 1)))
      htm1 htm_dW (by positivity) (gm m) ((hgm_cd m hm).of_le (by norm_num)) hsupp hd_bd
    have htm_cancel : tm ^ (-((d : ℝ) - 1)) * tm ^ (d - 1) = 1 := by
      rw [Real.rpow_neg htm_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast, inv_mul_cancel₀ (pow_pos htm_pos _).ne']
    have hlog_le : Real.log (2 * tm) ≤ Real.log (2 * ((d : ℝ) * W)) := Real.log_le_log (by positivity) (by linarith)
    calc |eucSigned d M pts ρ D (gm m)|
        ≤ C_cnt * (32 * C_amp * C_cut * C_ep * ((1 / 2 : ℝ) ^ m) * tm ^ (-((d : ℝ) - 1))) * tm ^ (d - 1) * Real.log (2 * tm) := hb
      _ = C_cnt * (32 * C_amp * C_cut * C_ep) * ((1 / 2 : ℝ) ^ m) * (tm ^ (-((d : ℝ) - 1)) * tm ^ (d - 1)) * Real.log (2 * tm) := by ring
      _ = C_cnt * (32 * C_amp * C_cut * C_ep) * ((1 / 2 : ℝ) ^ m) * Real.log (2 * tm) := by rw [htm_cancel, mul_one]
      _ ≤ C_cnt * (32 * C_amp * C_cut * C_ep) * ((1 / 2 : ℝ) ^ m) * Real.log (2 * ((d : ℝ) * W)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  obtain ⟨hgrem_cd, hgrem_bd⟩ := centered_shell_grem_bound hd hC_amp hC_cut hC_ep_pos hcut_bd
    z_D hW1 hTj1 hTj_dW hcount hf_cd u hf_bd hCep_all M_j hMj_gt
  have heq : eucSigned d M pts ρ D f =
      eucSigned d M pts ρ D g0 + (∑ m ∈ Finset.Icc 1 M_j, eucSigned d M pts ρ D (gm m)) +
        eucSigned d M pts ρ D g_rem := by
    have h1 : IntegrableOn g0 D volume := hcont_int hg0_cd.continuous
    have h2 : ∀ m ∈ Finset.Icc 1 M_j, IntegrableOn (gm m) D volume := fun m hm => hcont_int (hgm_cd m hm).continuous
    have h2s : IntegrableOn (fun v => ∑ m ∈ Finset.Icc 1 M_j, gm m v) D volume := integrable_finsetSum _ h2
    have h12 : IntegrableOn (fun v => g0 v + ∑ m ∈ Finset.Icc 1 M_j, gm m v) D volume := h1.add h2s
    have h3 : IntegrableOn g_rem D volume := hcont_int hgrem_cd.continuous
    rw [eucSigned_congr hDm hdecomp, eucSigned_add h12 h3, eucSigned_add h1 h2s,
      eucSigned_finset_sum (Finset.Icc 1 M_j) gm h2]
  have hgeom : ∑ m ∈ Finset.Icc 1 M_j, (1 / 2 : ℝ) ^ m ≤ 1 := by
    have hsub : Finset.Icc 1 M_j ⊆ Finset.range (M_j + 1) := fun m hm =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 M_j := by simp
    have hsum_all : ∑ m ∈ Finset.range (M_j + 1), (1 / 2 : ℝ) ^ m = 2 - (1 / 2 : ℝ) ^ M_j := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
    have h1 : (1 : ℝ) + ∑ m ∈ Finset.Icc 1 M_j, (1 / 2 : ℝ) ^ m ≤
        ∑ m ∈ Finset.range (M_j + 1), (1 / 2 : ℝ) ^ m := by
      have h0mem : (0 : ℕ) ∈ Finset.range (M_j + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1 / 2 : ℝ) ^ m)
        (Finset.insert_subset h0mem hsub)
        (fun m _ _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m)
      rwa [Finset.sum_insert h0, pow_zero] at hle
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M_j]
  have hlog_nn : 0 ≤ Real.log (2 * ((d : ℝ) * W)) := Real.log_nonneg (by linarith)
  have hsum_gm : |∑ m ∈ Finset.Icc 1 M_j, eucSigned d M pts ρ D (gm m)| ≤
      C_cnt * (32 * C_amp * C_cut * C_ep) * Real.log (2 * ((d : ℝ) * W)) := by
    calc |∑ m ∈ Finset.Icc 1 M_j, eucSigned d M pts ρ D (gm m)|
        ≤ ∑ m ∈ Finset.Icc 1 M_j, |eucSigned d M pts ρ D (gm m)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 M_j, (C_cnt * (32 * C_amp * C_cut * C_ep) * Real.log (2 * ((d : ℝ) * W))) *
            ((1 / 2 : ℝ) ^ m) := Finset.sum_le_sum fun m hm => (hgm_bd m hm).trans_eq (by ring)
      _ = (C_cnt * (32 * C_amp * C_cut * C_ep) * Real.log (2 * ((d : ℝ) * W))) *
            ∑ m ∈ Finset.Icc 1 M_j, (1 / 2 : ℝ) ^ m := by rw [← Finset.mul_sum]
      _ ≤ (C_cnt * (32 * C_amp * C_cut * C_ep) * Real.log (2 * ((d : ℝ) * W))) * 1 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := mul_one _
  have hCep1 : 1 ≤ C_ep := by
    have h0 := hCep_all 0 (by omega) 0 le_rfl
    rw [pow_zero, sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h0
    exact h0
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hM_nn : 0 ≤ C_cnt * C_amp * C_cut * Real.log (2 * ((d : ℝ) * W)) := by positivity
  have h1 : 64 * (C_cnt * C_amp * C_cut * Real.log (2 * ((d : ℝ) * W))) ≤
      64 * (C_cnt * C_amp * C_cut * (1 + 256 * C_cut) * C_ep * Real.log (2 * ((d : ℝ) * W))) := by
    have hfac : 1 ≤ (1 + 256 * C_cut) * C_ep := by nlinarith [hCep1, hC_cut]
    have := mul_le_mul_of_nonneg_left hfac hM_nn; linarith
  have h2 : 32 * (C_cnt * C_amp * C_cut * C_ep * Real.log (2 * ((d : ℝ) * W))) ≤
      32 * (C_cnt * C_amp * C_cut * (1 + 256 * C_cut) * C_ep * Real.log (2 * ((d : ℝ) * W))) := by
    have hfac : 1 ≤ 1 + 256 * C_cut := by linarith
    have := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ C_cnt * C_amp * C_cut * C_ep * Real.log (2 * ((d : ℝ) * W)))
    linarith
  have h3 : 0 ≤ C_cnt * C_amp * C_cut * (1 + 256 * C_cut) * C_ep * Real.log (2 * ((d : ℝ) * W)) := by positivity
  linarith only [hg0_bd, hsum_gm, hgrem_bd, h1, h2, h3]

/-- Helper: far-tail kernel `tlK u` localized by `radCutEd (d * W / 2) (v - zc)` satisfies `|eucSigned| ≤ C * log(2 * d * W)`. -/
private lemma centered_tail_rem_bound {d M : ℕ} (hd : 2 ≤ d)
    {pts : Fin M → Ed d} {ρ C_cnt C_amp_tl C_cut : ℝ}
    (_hC_cnt : 0 < C_cnt) (hC_amp_tl : 0 < C_amp_tl) (hC_cut : 0 < C_cut)
    (hcut_bd : ∀ {r : ℝ}, 0 < r → ∀ k ≤ 4, ∀ v : Ed d, ‖iteratedFDeriv ℝ k (radCutEd (d := d) r) v‖ ≤ C_cut * r ^ (-(k : ℤ)))
    (z_D : Ed d) {W : ℝ} (hW1 : 1 ≤ W)
    (hcount : ∀ (z0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ (d : ℝ) * W → 0 ≤ B →
      ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
        (∀ x, t < ‖x - z0‖ → ψ x = 0) →
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
        |eucSigned d M pts ρ (boxSet d z_D W) ψ| ≤ C_cnt * B * t ^ (d - 1) * Real.log (2 * t))
    {f : Ed d → ℝ} (hf_cd : ContDiff ℝ 4 f)
    (hf_bd : ∀ j ≤ 2, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ j f v‖ ≤ (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ (-(j : ℤ))) :
    |eucSigned d M pts ρ (boxSet d z_D W) f| ≤
      (C_cnt * (16 * C_amp_tl * C_cut)) * Real.log (2 * ((d : ℝ) * W)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hW_pos : 0 < W := by linarith
  have hdW_pos : 0 < (d : ℝ) * W := mul_pos hd_pos hW_pos
  have hdW_ge1 : 1 ≤ (d : ℝ) * W := by nlinarith
  set D := boxSet d z_D W
  set zc := boxCenter d z_D W
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hD_half : D ⊆ Metric.closedBall zc ((d : ℝ) * W / 2) := boxSet_subset_closedBall_half d (by omega) z_D hW_pos.le
  let ψ_D : Ed d → ℝ := fun v => radCutEd ((d : ℝ) * W / 2) (v - zc)
  have hψD_cd : ContDiff ℝ 4 ψ_D := (radCutEd_shift_deriv_bound (by positivity) zc hcut_bd).1
  let tl_loc : Ed d → ℝ := fun v => f v * ψ_D v
  have htl_loc_cd : ContDiff ℝ 4 tl_loc := hf_cd.mul hψD_cd
  have htl_eq_D : ∀ v ∈ D, f v = tl_loc v := fun v hv => by
    dsimp [tl_loc, ψ_D]
    rw [radCutEd_eq_one (by positivity) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_half hv), mul_one]
  rw [eucSigned_congr hDm htl_eq_D]
  have hsupp : ∀ v : Ed d, (d : ℝ) * W < ‖v - zc‖ → tl_loc v = 0 := fun v hv => by
    dsimp [tl_loc, ψ_D]; rw [radCutEd_eq_zero (by positivity) (by linarith), mul_zero]
  have hd_bd : ∀ k ≤ 2, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ k tl_loc v‖ ≤ (16 * C_amp_tl * C_cut * ((d : ℝ) * W) ^ (-((d : ℝ) - 1))) *
        ((d : ℝ) * W) ^ (-(k : ℤ)) := fun k hk v => by
    have hψD_j : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j ψ_D v‖ ≤ (4 * C_cut) * ((d : ℝ) * W) ^ (-(j : ℤ)) := fun j hj => by
      refine ((radCutEd_shift_deriv_bound (by positivity) zc hcut_bd).2 j (by omega) v).trans ?_
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow, inv_div, div_eq_mul_inv]
      have h2j : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
      calc C_cut * ((2 : ℝ) ^ j * (((d : ℝ) * W) ^ j)⁻¹) = (2 : ℝ) ^ j * C_cut * (((d : ℝ) * W) ^ j)⁻¹ := by ring
        _ ≤ 4 * C_cut * (((d : ℝ) * W) ^ j)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j hC_cut.le) (by positivity)
    have hk4 : ((k : ℕ∞) : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by
      change ((k : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (show k ≤ 4 by omega)
    refine (norm_iteratedFDeriv_mul_le hf_cd hψD_cd v (n := k) hk4).trans ?_
    have ht : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (k - i) ψ_D v‖ ≤
          (k.choose i : ℝ) * (4 * C_amp_tl * C_cut * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(k : ℤ))) := fun i hi => by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : ((d : ℝ) * W) ^ (-(i : ℤ)) * ((d : ℝ) * W) ^ (-((k - i : ℕ) : ℤ)) = ((d : ℝ) * W) ^ (-(k : ℤ)) := by
        rw [← zpow_add₀ hdW_pos.ne']; congr 1; omega
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc _ ≤ (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(i : ℤ))) *
              ((4 * C_cut) * ((d : ℝ) * W) ^ (-((k - i : ℕ) : ℤ))) :=
            mul_le_mul (hf_bd i (by omega) v) (hψD_j (k - i) (by omega)) (norm_nonneg _) (by positivity)
        _ = 4 * C_amp_tl * C_cut * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) *
              (((d : ℝ) * W) ^ (-(i : ℤ)) * ((d : ℝ) * W) ^ (-((k - i : ℕ) : ℤ))) := by ring
        _ = _ := by rw [hpow]
    refine (Finset.sum_le_sum ht).trans ?_
    rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) from by
      exact_mod_cast Nat.sum_range_choose k]
    have h2k : (2 ^ k : ℝ) ≤ 4 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
    have hnn : 0 ≤ 4 * C_amp_tl * C_cut * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(k : ℤ)) := by positivity
    calc (2 ^ k : ℝ) * (4 * C_amp_tl * C_cut * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(k : ℤ)))
        ≤ 4 * (4 * C_amp_tl * C_cut * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_right h2k hnn
      _ = _ := by ring
  have hb := hcount zc ((d : ℝ) * W) (16 * C_amp_tl * C_cut * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)))
    hdW_ge1 le_rfl (by positivity) tl_loc (htl_loc_cd.of_le (by norm_num)) hsupp hd_bd
  have hcancel : ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (d - 1) = 1 := by
    rw [Real.rpow_neg hdW_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hdW_pos _).ne']
  calc |eucSigned d M pts ρ D tl_loc|
      ≤ C_cnt * (16 * C_amp_tl * C_cut * ((d : ℝ) * W) ^ (-((d : ℝ) - 1))) *
          ((d : ℝ) * W) ^ (d - 1) * Real.log (2 * ((d : ℝ) * W)) := hb
    _ = (C_cnt * (16 * C_amp_tl * C_cut)) * (((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (d - 1)) *
          Real.log (2 * ((d : ℝ) * W)) := by ring
    _ = (C_cnt * (16 * C_amp_tl * C_cut)) * Real.log (2 * ((d : ℝ) * W)) := by rw [hcancel, mul_one]

/-- Helper: fixing the first variable of a `C^4` bivariate kernel preserves `C^4` and derivative bounds. -/
private lemma contDiff_fix_fst {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {K : E' → E' → ℝ} (hK : ContDiff ℝ 4 (Function.uncurry K)) (u : E') :
    ContDiff ℝ 4 (K u) :=
  hK.comp (contDiff_const.prodMk contDiff_id)

private lemma norm_iteratedFDeriv_fix_fst_le {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {K : E' → E' → ℝ} (hK : ContDiff ℝ 4 (Function.uncurry K)) (u : E') {k : ℕ} (hk : k ≤ 4) (v : E') :
    ‖iteratedFDeriv ℝ k (K u) v‖ ≤ ‖iteratedFDeriv ℝ k (Function.uncurry K) (u, v)‖ := by
  let inrL : E' →L[ℝ] E' × E' := ContinuousLinearMap.inr ℝ E' E'
  have hinr_n : ‖inrL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [inrL, Prod.norm_def]
  have hfn : K u = (fun p : E' × E' => Function.uncurry K (p + (u, 0))) ∘ inrL := by
    funext v'; simp [Function.uncurry, inrL]
  have hK_sh : ContDiff ℝ 4 (fun p : E' × E' => Function.uncurry K (p + (u, 0))) :=
    hK.comp (contDiff_id.add contDiff_const)
  rw [hfn, inrL.iteratedFDeriv_comp_right hK_sh v (by exact_mod_cast hk)]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun mv => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right]
  have harg : inrL v + (u, (0 : E')) = (u, v) := by simp [inrL]
  rw [harg]
  have hprod : ∀ s : Finset (Fin k), ∏ i ∈ s, ‖inrL (mv i)‖ ≤ ∏ i ∈ s, ‖mv i‖ := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul ((inrL.le_opNorm (mv i)).trans (mul_le_of_le_one_left (norm_nonneg _) hinr_n))
        ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hprod Finset.univ) (norm_nonneg _))

/-- Uniform `O(log^2(2W))` centered bound for the smooth tail kernel `tailK (d - 1) 1` on `boxSet d z_D W`. -/
theorem centered_tailK1_bound (d : ℕ) (hd : 2 ≤ d) {ρ C_cnt : ℝ} (_hρ : 0 < ρ) (hC_cnt : 0 < C_cnt) :
    ∃ C_tl > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 1 ≤ R →
      ∀ (M : ℕ) (pts : Fin M → Ed d) (z_D : Ed d) {W : ℝ},
        1 ≤ W → ‖boxCenter d z_D W‖ + 4 * ((d : ℝ) * W) ≤ R / 4 →
        (∀ (z0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ (d : ℝ) * W → 0 ≤ B →
          ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
            (∀ x, t < ‖x - z0‖ → ψ x = 0) →
            (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
            |eucSigned d M pts ρ (boxSet d z_D W) ψ| ≤ C_cnt * B * t ^ (d - 1) * Real.log (2 * t)) →
        ∀ u ∈ boxSet d z_D W,
          |eucSigned d M pts ρ (boxSet d z_D W)
              (fun v => tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖)| ≤
            C_tl * (Real.log (2 * W)) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := radCutEd_iteratedFDeriv_bound d
  obtain ⟨C_amp_sh, hC_amp_sh_pos, hC_amp_sh⟩ := short_kernel_shell_deriv_bound d hd
  obtain ⟨C_amp_tl, hC_amp_tl_pos, hC_amp_tl⟩ := short_kernel_tail_mix_bound d hd
  choose C_ep_p hCep_p_pos hCep_p using fun p : ℕ => rpow_mul_exp_neg_sq_le (by norm_num : (0 : ℝ) < 512) p
  let C_ep : ℝ := max 1 (∑ p ∈ Finset.range (d + 3), C_ep_p p)
  have hCep_pos : 0 < C_ep := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCep_all : ∀ p ≤ d + 2, ∀ s : ℝ, 0 ≤ s → s ^ p * Real.exp (-(s ^ 2) / 512) ≤ C_ep := fun p hp s hs =>
    (hCep_p p s hs).trans ((Finset.single_le_sum (fun q _ => (hCep_p_pos q).le)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))
  let K_log : ℝ := 1 + Real.log (d : ℝ) / Real.log 2
  have hKlog_pos : 0 < K_log := by
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
    dsimp [K_log]; positivity
  let C_sh1 : ℝ := C_cnt * (256 * C_amp_sh * C_cut * (1 + 256 * C_cut) * C_ep)
  let C_tl1 : ℝ := C_cnt * (16 * C_amp_tl * C_cut)
  let C_tl : ℝ := (C_sh1 * K_log / Real.log 2 + C_tl1 / Real.log 2) * K_log
  refine ⟨C_tl, by positivity, fun U {R} hR1 M pts z_D {W} hW1 hbox_R hcount u hu => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hW_pos : 0 < W := by linarith
  have hdW_pos : 0 < (d : ℝ) * W := mul_pos hd_pos hW_pos
  have hdW_ge1 : 1 ≤ (d : ℝ) * W := by nlinarith
  set D := boxSet d z_D W
  set zc := boxCenter d z_D W
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z_D hW_pos.le
  have hD_ball4 : D ⊆ Metric.ball 0 (R / 4) := boxSet_subset_ball_quarter hd z_D hW_pos hbox_R
  have hlog2W_ge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_dW : Real.log (2 * ((d : ℝ) * W)) ≤ K_log * Real.log (2 * W) := by
    rw [show 2 * ((d : ℝ) * W) = (d : ℝ) * (2 * W) by ring, Real.log_mul hd_pos.ne' (by linarith)]
    have hterm : Real.log (d : ℝ) ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2W_ge (Real.log_nonneg (by linarith))
    dsimp [K_log]; linarith
  let J_W : ℕ := Nat.clog 2 (Nat.ceil ((d : ℝ) * W))
  have hgt1 : 1 < Nat.ceil ((d : ℝ) * W) := Nat.lt_ceil.mpr (by push_cast; nlinarith)
  have hJW_ge : (d : ℝ) * W ≤ (2 : ℝ) ^ J_W :=
    (Nat.le_ceil ((d : ℝ) * W)).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) (Nat.ceil ((d : ℝ) * W)))
  have hJW_lt : ∀ j < J_W, (2 : ℝ) ^ j ≤ (d : ℝ) * W := fun j hj => by
    have hlt_nat : 2 ^ j < Nat.ceil ((d : ℝ) * W) :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ J_W - 1))
        (Nat.pow_pred_clog_lt_self 2 hgt1)
    have hle_sub : ((2 ^ j : ℕ) : ℝ) ≤ ((Nat.ceil ((d : ℝ) * W) - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt hlt_nat
    have hceil_lt := Nat.ceil_lt_add_one hdW_pos.le
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil ((d : ℝ) * W)), Nat.cast_one] at hle_sub
    push_cast at hle_sub; linarith
  have hJW_card : (J_W : ℝ) ≤ Real.log (2 * ((d : ℝ) * W)) / Real.log 2 := by
    have hJpos : 1 ≤ J_W := Nat.one_le_iff_ne_zero.mpr (by intro h0; rw [h0] at hJW_ge; norm_num at hJW_ge; nlinarith)
    have hle_sub : ((2 ^ (J_W - 1) : ℕ) : ℝ) ≤ ((Nat.ceil ((d : ℝ) * W) - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (Nat.pow_pred_clog_lt_self 2 hgt1)
    have hceil_lt := Nat.ceil_lt_add_one hdW_pos.le
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil ((d : ℝ) * W)), Nat.cast_one] at hle_sub
    push_cast at hle_sub
    have h2J : (2 : ℝ) ^ J_W ≤ 2 * ((d : ℝ) * W) := by
      have hmul : (2 : ℝ) ^ J_W = 2 * (2 : ℝ) ^ (J_W - 1) := by rw [← pow_succ', Nat.sub_add_cancel hJpos]
      linarith
    rw [le_div_iff₀ hlog2_pos]
    have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ J_W) h2J
    rwa [Real.log_pow] at this
  let ψ : Ed d → Ed d → ℝ := fun x y => radCutEd ((d : ℝ) * W) (x - zc) * radCutEd ((d : ℝ) * W) (y - zc)
  have hψ_one : ∀ v ∈ D, ψ u v = 1 := fun v hv => by
    dsimp [ψ]
    rw [radCutEd_eq_one hdW_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hu),
      radCutEd_eq_one hdW_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hv), mul_one]
  let shK : ℕ → Ed d → Ed d → ℝ := fun j x y =>
    shellKVec (d + 1) ((d : ℝ) - 1) ((2 * (2 : ℝ) ^ j) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))
      (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) * ψ x y
  let tlK : Ed d → Ed d → ℝ := fun x y =>
    tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J_W)
      (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) * ψ x y
  have hpt_eq : ∀ v ∈ D,
      tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ =
        (∑ j ∈ Finset.range J_W, shK j u v) + tlK u v := fun v hv => by
    have hdec := tailK_dyadic_decomp hs_pos zero_lt_one J_W ‖eaMicro d hd U R u - eaMicro d hd U R v‖
    simp only [mul_one] at hdec
    have hu4 : ‖u‖ ≤ R / 4 := (show ‖u‖ < R / 4 by simpa [Metric.mem_ball, dist_zero_right] using hD_ball4 hu).le
    have hv4 : ‖v‖ ≤ R / 4 := (show ‖v‖ < R / 4 by simpa [Metric.mem_ball, dist_zero_right] using hD_ball4 hv).le
    have hu_sm : eaMicroSmooth d hd U R u = eaMicro d hd U R u := eaMicroSmooth_eq_eaMicro d hd U hR_pos hu4
    have hv_sm : eaMicroSmooth d hd U R v = eaMicro d hd U R v := eaMicroSmooth_eq_eaMicro d hd U hR_pos hv4
    rw [hdec]; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [shK, shellKVec]; rw [hu_sm, hv_sm, hψ_one v hv, mul_one]
    · dsimp only [tlK, tailKVec]; rw [hu_sm, hv_sm, hψ_one v hv, mul_one]
  have hsh_each : ∀ j ∈ Finset.range J_W,
      IntegrableOn (shK j u) D volume ∧
      |eucSigned d M pts ρ D (shK j u)| ≤ C_sh1 * Real.log (2 * ((d : ℝ) * W)) := fun j hj => by
    let Tj : ℝ := (2 : ℝ) ^ j
    have hTj1 : 1 ≤ Tj := one_le_pow₀ (by norm_num)
    have hTj_dW : Tj ≤ (d : ℝ) * W := hJW_lt j (Finset.mem_range.mp hj)
    obtain ⟨hcd_j, hbd_j⟩ := hC_amp_sh U hR1 zc hTj1 hTj_dW hbox_R
    have hcd_v : ContDiff ℝ 4 (shK j u) := contDiff_fix_fst hcd_j u
    have hint_j : IntegrableOn (shK j u) D volume :=
      (hcd_v.continuous.continuousOn.integrableOn_compact (isCompact_closedBall zc ((d : ℝ) * W))).mono_set hD_sub
    have hderiv_v : ∀ k ≤ 4, ∀ v : Ed d,
        ‖iteratedFDeriv ℝ k (shK j u) v‖ ≤
          (C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖u - v‖ ^ 2) / (32 * Tj ^ 2)) :=
      fun k hk v => (norm_iteratedFDeriv_fix_fst_le hcd_j u hk v).trans (hbd_j k hk u v)
    exact ⟨hint_j, centered_shell_single_bound hd hC_cnt hC_amp_sh_pos hC_cut_pos hC_cut z_D hW1 hTj1 hTj_dW
      hcount hcd_v u hderiv_v hCep_pos hCep_all⟩
  obtain ⟨htl_cd, htl_mix⟩ := hC_amp_tl U hR1 zc hdW_ge1 hJW_ge hbox_R
  have htl_u_cd : ContDiff ℝ 4 (tlK u) := contDiff_fix_fst htl_cd u
  have htl_int : IntegrableOn (tlK u) D volume :=
    (htl_u_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall zc ((d : ℝ) * W))).mono_set hD_sub
  have htl_bd : |eucSigned d M pts ρ D (tlK u)| ≤ C_tl1 * Real.log (2 * ((d : ℝ) * W)) :=
    centered_tail_rem_bound hd hC_cnt hC_amp_tl_pos hC_cut_pos hC_cut z_D hW1 hcount htl_u_cd fun j hj v => by
      have h0 := htl_mix 0 (by omega) j hj u v
      simpa [norm_iteratedFDeriv_zero] using h0
  have hsum_int : IntegrableOn (fun v => ∑ j ∈ Finset.range J_W, shK j u v) D volume :=
    integrable_finsetSum _ fun j hj => (hsh_each j hj).1
  rw [eucSigned_congr hDm hpt_eq, eucSigned_add hsum_int htl_int,
    eucSigned_finset_sum (Finset.range J_W) (fun j => shK j u) fun j hj => (hsh_each j hj).1]
  have h1_le_log : (1 : ℝ) ≤ Real.log (2 * W) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2W_ge
  have hlog2W_nn : 0 ≤ Real.log (2 * W) := Real.log_nonneg (by linarith)
  have hlog_dW_nn : 0 ≤ Real.log (2 * ((d : ℝ) * W)) := Real.log_nonneg (by nlinarith)
  have hCsh1_nn : 0 ≤ C_sh1 := by dsimp [C_sh1]; positivity
  have hCtl1_nn : 0 ≤ C_tl1 := by dsimp [C_tl1]; positivity
  have hsum_sh_le : |∑ j ∈ Finset.range J_W, eucSigned d M pts ρ D (shK j u)| ≤
      (C_sh1 * K_log / Real.log 2) * Real.log (2 * W) * Real.log (2 * ((d : ℝ) * W)) := by
    calc |∑ j ∈ Finset.range J_W, eucSigned d M pts ρ D (shK j u)|
        ≤ ∑ j ∈ Finset.range J_W, |eucSigned d M pts ρ D (shK j u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range J_W, C_sh1 * Real.log (2 * ((d : ℝ) * W)) :=
          Finset.sum_le_sum fun j hj => (hsh_each j hj).2
      _ = (J_W : ℝ) * (C_sh1 * Real.log (2 * ((d : ℝ) * W))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Real.log (2 * ((d : ℝ) * W)) / Real.log 2) * (C_sh1 * Real.log (2 * ((d : ℝ) * W))) :=
          mul_le_mul_of_nonneg_right hJW_card (mul_nonneg hCsh1_nn hlog_dW_nn)
      _ ≤ ((K_log * Real.log (2 * W)) / Real.log 2) * (C_sh1 * Real.log (2 * ((d : ℝ) * W))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlog_dW hlog2_pos.le) (mul_nonneg hCsh1_nn hlog_dW_nn)
      _ = (C_sh1 * K_log / Real.log 2) * Real.log (2 * W) * Real.log (2 * ((d : ℝ) * W)) := by ring
  have htl_le2 : |eucSigned d M pts ρ D (tlK u)| ≤
      (C_tl1 / Real.log 2) * Real.log (2 * W) * Real.log (2 * ((d : ℝ) * W)) := by
    calc |eucSigned d M pts ρ D (tlK u)|
        ≤ C_tl1 * Real.log (2 * ((d : ℝ) * W)) := htl_bd
      _ ≤ (C_tl1 * Real.log (2 * ((d : ℝ) * W))) * (Real.log (2 * W) / Real.log 2) :=
          le_mul_of_one_le_right (mul_nonneg hCtl1_nn hlog_dW_nn) h1_le_log
      _ = (C_tl1 / Real.log 2) * Real.log (2 * W) * Real.log (2 * ((d : ℝ) * W)) := by ring
  refine (abs_add_le _ _).trans ?_
  calc |∑ j ∈ Finset.range J_W, eucSigned d M pts ρ D (shK j u)| + |eucSigned d M pts ρ D (tlK u)|
      ≤ ((C_sh1 * K_log / Real.log 2) + (C_tl1 / Real.log 2)) * Real.log (2 * W) * Real.log (2 * ((d : ℝ) * W)) := by
        linarith
    _ ≤ ((C_sh1 * K_log / Real.log 2) + (C_tl1 / Real.log 2)) * Real.log (2 * W) * (K_log * Real.log (2 * W)) :=
        mul_le_mul_of_nonneg_left hlog_dW
          (mul_nonneg (add_nonneg (div_nonneg (mul_nonneg hCsh1_nn hKlog_pos.le) hlog2_pos.le)
            (div_nonneg hCtl1_nn hlog2_pos.le)) hlog2W_nn)
    _ = C_tl * (Real.log (2 * W)) ^ 2 := by dsimp [C_tl]; ring

/-- Helper: integrability of the centered `tailK 1` potential on `D`. -/
private lemma centered_Φ_tl_integrable {d M : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R ρ B_tl : ℝ} (hR_pos : 0 < R) (pts : Fin M → Ed d)
    {D : Set (Ed d)} (hDm : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
    (hD_sub4 : D ⊆ Metric.ball 0 (R / 4))
    (hbd : ∀ u ∈ D, |eucSigned d M pts ρ D (fun v => tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖)| ≤ B_tl) :
    IntegrableOn (fun u => eucSigned d M pts ρ D (fun v => tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖))
      D volume := by
  classical
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let F := Finset.univ.filter (fun q : Fin M => pts q ∈ D)
  have hsm_cont : Continuous (eaMicroSmooth d hd U R) := (eaMicroSmooth_contDiff d hd U hR_pos).continuous
  have htl_cont_vec : Continuous (tailKVec (d + 1) ((d : ℝ) - 1) 1) := (tailKVec_contDiff_infty hs_pos zero_lt_one).continuous
  have hjoint_tl : Continuous (Function.uncurry fun u v : Ed d =>
      tailKVec (d + 1) ((d : ℝ) - 1) 1 (eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R v)) :=
    htl_cont_vec.comp ((hsm_cont.comp continuous_fst).sub (hsm_cont.comp continuous_snd))
  have hsm_int : StronglyMeasurable (fun u : Ed d =>
      ∫ v in D, tailKVec (d + 1) ((d : ℝ) - 1) 1 (eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R v) ∂volume) :=
    hjoint_tl.stronglyMeasurable.integral_prod_right
  have hsm_sum : StronglyMeasurable (fun u : Ed d =>
      ∑ q ∈ F, tailKVec (d + 1) ((d : ℝ) - 1) 1 (eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R (pts q))) :=
    Finset.stronglyMeasurable_fun_sum F fun q _ =>
      (htl_cont_vec.comp (hsm_cont.sub continuous_const)).stronglyMeasurable
  have hae_tl : (fun u => eucSigned d M pts ρ D (fun v => tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖))
      =ᵐ[volume.restrict D] fun u =>
      (∑ q ∈ F, tailKVec (d + 1) ((d : ℝ) - 1) 1 (eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R (pts q))) -
      ρ * ∫ v in D, tailKVec (d + 1) ((d : ℝ) - 1) 1 (eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R v) ∂volume := by
    filter_upwards [ae_restrict_mem hDm] with u hu
    have hu4 : ‖u‖ ≤ R / 4 := (show ‖u‖ < R / 4 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub4 hu).le
    unfold eucSigned
    have hF_eq : Finset.univ.filter (fun q : Fin M => pts q ∈ D) = F := by ext q; simp [F]
    rw [hF_eq]
    have h1 : (∑ q ∈ F, tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖) =
        ∑ q ∈ F, tailKVec (d + 1) ((d : ℝ) - 1) 1 (eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R (pts q)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq4 : ‖pts q‖ ≤ R / 4 := (show ‖pts q‖ < R / 4 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub4 (Finset.mem_filter.mp hq).2).le
      dsimp only [tailKVec]; rw [eaMicroSmooth_eq_eaMicro d hd U hR_pos hu4, eaMicroSmooth_eq_eaMicro d hd U hR_pos hq4]
    have h2 : (∫ v in D, tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume) =
        ∫ v in D, tailKVec (d + 1) ((d : ℝ) - 1) 1 (eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R v) ∂volume := by
      refine setIntegral_congr_fun hDm fun v hv => ?_
      have hv4 : ‖v‖ ≤ R / 4 := (show ‖v‖ < R / 4 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub4 hv).le
      dsimp only [tailKVec]; rw [eaMicroSmooth_eq_eaMicro d hd U hR_pos hu4, eaMicroSmooth_eq_eaMicro d hd U hR_pos hv4]
    rw [h1, h2]
  exact (integrableOn_const hD_fin (C := B_tl)).mono'
    ((hsm_sum.sub (hsm_int.const_mul ρ)).aestronglyMeasurable.congr hae_tl.symm)
    ((ae_restrict_iff' hDm).mpr (Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hbd u hu))

/-- Helper: integrability of the `shortK 1` integral term `ρ * ∫_D shortK 1 ‖eaMicro u - eaMicro v‖`. -/
private lemma centered_I_sh_integrable {d : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R ρ C_s1 : ℝ} (hR_pos : 0 < R) (hρ : 0 < ρ)
    {D : Set (Ed d)} (hDm : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
    (hD_sub4 : D ⊆ Metric.ball 0 (R / 4))
    (hbd : ∀ u ∈ D,
      0 ≤ (∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume) ∧
      (∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume) ≤ C_s1) :
    IntegrableOn (fun u => ρ * ∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume)
      D volume := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsm_cont : Continuous (eaMicroSmooth d hd U R) := (eaMicroSmooth_contDiff d hd U hR_pos).continuous
  have hjoint : Measurable (Function.uncurry fun u v : Ed d =>
      shortK ((d : ℝ) - 1) 1 ‖eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R v‖) :=
    (measurable_shortK hs_pos zero_lt_one).comp
      (((hsm_cont.comp continuous_fst).sub (hsm_cont.comp continuous_snd)).norm.measurable)
  have hsm_int : StronglyMeasurable (fun u : Ed d =>
      ∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R v‖ ∂volume) :=
    hjoint.stronglyMeasurable.integral_prod_right
  have hae_Ish : (fun u => ρ * ∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume)
      =ᵐ[volume.restrict D] fun u =>
      ρ * ∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicroSmooth d hd U R u - eaMicroSmooth d hd U R v‖ ∂volume := by
    filter_upwards [ae_restrict_mem hDm] with u hu
    refine congrArg (ρ * ·) (setIntegral_congr_fun hDm fun v hv => ?_)
    have hu4 : ‖u‖ ≤ R / 4 := (show ‖u‖ < R / 4 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub4 hu).le
    have hv4 : ‖v‖ ≤ R / 4 := (show ‖v‖ < R / 4 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub4 hv).le
    rw [eaMicroSmooth_eq_eaMicro d hd U hR_pos hu4, eaMicroSmooth_eq_eaMicro d hd U hR_pos hv4]
  refine (integrableOn_const hD_fin (C := ρ * C_s1)).mono'
    ((hsm_int.const_mul ρ).aestronglyMeasurable.congr hae_Ish.symm)
    ((ae_restrict_iff' hDm).mpr (Eventually.of_forall fun u hu => ?_))
  obtain ⟨hnn, hle⟩ := hbd u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ.le hnn)]
  exact mul_le_mul_of_nonneg_left hle hρ.le

/-- Unified `O(log^2(2W))` centered chord potential bounds:
(1) pointwise at every `pts a ∈ D` (excluding self-interaction `b = a`), and
(2) `L^1` average on `D` (used for cardinality repair in both `n > m` and `n < m`). -/
theorem centered_chord_pot_bounds (d : ℕ) (hd : 2 ≤ d) {c_sep ρ C_cnt : ℝ}
    (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC_cnt : 0 < C_cnt) :
    ∃ C_Φ > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 1 ≤ R →
      ∀ (M : ℕ) (pts : Fin M → Ed d),
        (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
        ∀ (z_D : Ed d) {W : ℝ}, 1 ≤ W → ‖boxCenter d z_D W‖ + 4 * ((d : ℝ) * W) ≤ R / 4 →
        (∀ (z0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ (d : ℝ) * W → 0 ≤ B →
          ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
            (∀ x, t < ‖x - z0‖ → ψ x = 0) →
            (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
            |eucSigned d M pts ρ (boxSet d z_D W) ψ| ≤ C_cnt * B * t ^ (d - 1) * Real.log (2 * t)) →
        letI := Classical.decPred (fun q : Fin M => pts q ∈ boxSet d z_D W)
        let F := Finset.univ.filter (fun q : Fin M => pts q ∈ boxSet d z_D W)
        let Φ_cont : Ed d → ℝ := fun u =>
          (∑ q ∈ F, chordK d hd U R u (pts q)) - ρ * ∫ v in boxSet d z_D W, chordK d hd U R u v ∂volume
        (∀ p ∈ F,
          |(∑ q ∈ F, if p = q then 0 else chordK d hd U R (pts p) (pts q)) -
              ρ * ∫ v in boxSet d z_D W, chordK d hd U R (pts p) v ∂volume| ≤
            C_Φ * (Real.log (2 * W)) ^ 2) ∧
        IntegrableOn Φ_cont (boxSet d z_D W) volume ∧
        (∫ u in boxSet d z_D W, |Φ_cont u| ∂volume ≤ C_Φ * W ^ d * (Real.log (2 * W)) ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C_tl, hC_tl_pos, hC_tl⟩ := centered_tailK1_bound d hd hρ hC_cnt
  obtain ⟨C_s1, hC_s1_pos, hC_s1⟩ := chordK_short1_integral_bound d hd
  obtain ⟨C_s2, hC_s2_pos, hC_s2⟩ := sum_sep_shortK1_bound d hd hc_sep
  obtain ⟨C_dens, hC_dens_pos, hC_dens⟩ := boxSet_card_le_of_sep d hd hc_sep
  let C_diag : ℝ := ShortKernel.tailK ((d : ℝ) - 1) 1 0
  have hCdiag_nn : 0 ≤ C_diag := tailK_nonneg hs_pos zero_lt_one 0
  let C_pt : ℝ := C_tl + (C_s2 + C_diag + ρ * C_s1) / (Real.log 2) ^ 2
  let C_l1 : ℝ := C_tl + (C_dens * C_s1 + ρ * C_s1) / (Real.log 2) ^ 2
  let C_Φ : ℝ := max C_pt C_l1
  refine ⟨C_Φ, lt_of_lt_of_le (by positivity : 0 < C_pt) (le_max_left _ _),
    fun U {R} hR1 M pts hsep z_D {W} hW1 hbox_R hcount => ?_⟩
  classical
  have hR_pos : 0 < R := by linarith
  have hW_pos : 0 < W := by linarith
  set D := boxSet d z_D W
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hD_sub4 : D ⊆ Metric.ball 0 (R / 4) := boxSet_subset_ball_quarter hd z_D hW_pos hbox_R
  have hD_sub2 : D ⊆ Metric.ball 0 (R / 2) := hD_sub4.trans (Metric.ball_subset_ball (by linarith))
  have hD_sub34 : D ⊆ Metric.ball 0 (3 / 4 * R) := hD_sub4.trans (Metric.ball_subset_ball (by linarith))
  have hnorm_le : ∀ w ∈ D, ‖w‖ ≤ R / 2 := fun w hw =>
    (show ‖w‖ < R / 2 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub2 hw).le
  have hD_fin : volume D ≠ ⊤ := by rw [volume_boxSet_ennreal d z_D hW_pos.le]; exact ENNReal.ofReal_ne_top
  let F := Finset.univ.filter (fun q : Fin M => pts q ∈ D)
  have h1_le_log2 : (1 : ℝ) ≤ (Real.log (2 * W)) ^ 2 / (Real.log 2) ^ 2 := by
    rw [← div_pow]; exact one_le_pow₀ ((one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by linarith)))
  have hae_split : ∀ u ∈ D,
      (∫ v in D, chordK d hd U R u v ∂volume) =
        (∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume) +
        (∫ v in D, tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume) := fun u hu => by
    have hs1_int := (hC_s1 U hR_pos z_D hW1 hbox_R u hu).1
    have htl_cont : ContinuousOn (fun v => tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖) D := by
      have hc1 : Continuous (fun w : E d => tailKVec (d + 1) ((d : ℝ) - 1) 1 (eaMicro d hd U R u - w)) :=
        (tailKVec_contDiff_infty hs_pos zero_lt_one).continuous.comp (continuous_const.sub continuous_id)
      exact hc1.continuousOn.comp ((eaMicro_contDiffOn d hd U hR_pos).continuousOn.mono hD_sub34) (Set.mapsTo_univ _ _)
    have htl_int : IntegrableOn (fun v => tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖) D volume :=
      (integrableOn_const hD_fin (C := C_diag)).mono' (htl_cont.aestronglyMeasurable hDm)
        ((ae_restrict_iff' hDm).mpr (Eventually.of_forall fun v _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (tailK_nonneg hs_pos zero_lt_one _)]
          exact tailK_le_zero hs_pos zero_lt_one _))
    have hae_ne : ∀ᵐ v ∂(volume.restrict D), v ≠ u := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]
      rw [Measure.restrict_apply (measurableSet_singleton u)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton u)
    have hae_eq : (fun v => chordK d hd U R u v) =ᵐ[volume.restrict D]
        fun v => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ +
          tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ := by
      filter_upwards [hae_ne, ae_restrict_mem hDm] with v hne hvD
      have hbil := (eaMicro_bilipschitz d hd U hR_pos (hnorm_le u hu) (hnorm_le v hvD)).1
      have hpos : 0 < ‖eaMicro d hd U R u - eaMicro d hd U R v‖ :=
        lt_of_lt_of_le (by have := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm); positivity) hbil
      exact (shortK_add_tailK hs_pos zero_lt_one hpos).symm
    rw [integral_congr_ae hae_eq, integral_add hs1_int htl_int]
  have hpart1 : ∀ p ∈ F,
      |(∑ q ∈ F, if p = q then 0 else chordK d hd U R (pts p) (pts q)) -
          ρ * ∫ v in D, chordK d hd U R (pts p) v ∂volume| ≤
        C_Φ * (Real.log (2 * W)) ^ 2 := fun p hp => by
    have hpD : pts p ∈ D := (Finset.mem_filter.mp hp).2
    have hsplit_sum :
        (∑ q ∈ F, if p = q then 0 else chordK d hd U R (pts p) (pts q)) =
        (∑ q ∈ F, if p = q then 0 else shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) +
        (∑ q ∈ F, tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) - C_diag := by
      have hdiag : (∑ q ∈ F, if p = q then 0 else tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) +
          C_diag = ∑ q ∈ F, tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ := by
        rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
        simp only [↓reduceIte, sub_self, norm_zero, zero_add]
        have heq_er : ∑ q ∈ F.erase p, (if p = q then 0 else tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) =
            ∑ q ∈ F.erase p, tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ :=
          Finset.sum_congr rfl fun q hq => by simp only [(Finset.mem_erase.mp hq).1.symm, ↓reduceIte]
        rw [heq_er]; dsimp [C_diag]; ring
      have hpw : ∀ q ∈ F,
          (if p = q then 0 else chordK d hd U R (pts p) (pts q)) =
          (if p = q then 0 else shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) +
          (if p = q then 0 else tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) := fun q hq => by
        split_ifs with hpq
        · ring
        · have hqD : pts q ∈ D := (Finset.mem_filter.mp hq).2
          have hbil := (eaMicro_bilipschitz d hd U hR_pos (hnorm_le (pts p) hpD) (hnorm_le (pts q) hqD)).1
          have hpos : 0 < ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ :=
            lt_of_lt_of_le (by have := hsep p q hpq; linarith) hbil
          exact (shortK_add_tailK hs_pos zero_lt_one hpos).symm
      rw [Finset.sum_congr rfl hpw, Finset.sum_add_distrib]; linarith
    have heq_diff :
        (∑ q ∈ F, if p = q then 0 else chordK d hd U R (pts p) (pts q)) -
          ρ * ∫ v in D, chordK d hd U R (pts p) v ∂volume =
        eucSigned d M pts ρ D (fun v => tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R v‖) +
        ((∑ q ∈ F, if p = q then 0 else shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) -
          C_diag - ρ * ∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R v‖ ∂volume) := by
      rw [hsplit_sum, hae_split (pts p) hpD]
      unfold eucSigned
      have hF_eq : Finset.univ.filter (fun q : Fin M => pts q ∈ D) = F := by ext q; simp [F]
      rw [hF_eq]; ring
    rw [heq_diff]
    have htl := hC_tl U hR1 M pts z_D hW1 hbox_R hcount (pts p) hpD
    have hs2 := hC_s2 U hR_pos M pts hsep z_D hW1 hbox_R p hpD
    have hF_eq : Finset.univ.filter (fun q : Fin M => pts q ∈ D) = F := by ext q; simp [F]
    rw [hF_eq] at hs2
    obtain ⟨_, hs1_nn, hs1_le⟩ := hC_s1 U hR_pos z_D hW1 hbox_R (pts p) hpD
    have hs2_nn : 0 ≤ ∑ q ∈ F, if p = q then 0 else
        shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ :=
      Finset.sum_nonneg fun q _ => by split_ifs <;> [exact le_rfl; exact shortK_nonneg hs_pos zero_lt_one _]
    have hrem_abs :
        |(∑ q ∈ F, if p = q then 0 else shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) -
          C_diag - ρ * ∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R v‖ ∂volume| ≤
        C_s2 + C_diag + ρ * C_s1 := by
      rw [abs_le]; constructor <;> nlinarith
    have hrem_log : C_s2 + C_diag + ρ * C_s1 ≤ ((C_s2 + C_diag + ρ * C_s1) / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2 := by
      calc C_s2 + C_diag + ρ * C_s1
          ≤ (C_s2 + C_diag + ρ * C_s1) * ((Real.log (2 * W)) ^ 2 / (Real.log 2) ^ 2) :=
            le_mul_of_one_le_right (by positivity) h1_le_log2
        _ = _ := by ring
    refine (abs_add_le _ _).trans ?_
    have hCpt_le : C_pt ≤ C_Φ := le_max_left _ _
    calc _ ≤ C_tl * (Real.log (2 * W)) ^ 2 +
            ((C_s2 + C_diag + ρ * C_s1) / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2 := add_le_add htl (hrem_abs.trans hrem_log)
      _ = C_pt * (Real.log (2 * W)) ^ 2 := by dsimp [C_pt]; ring
      _ ≤ C_Φ * (Real.log (2 * W)) ^ 2 := mul_le_mul_of_nonneg_right hCpt_le (sq_nonneg _)
  let Φ_cont : Ed d → ℝ := fun u =>
    (∑ q ∈ F, chordK d hd U R u (pts q)) - ρ * ∫ v in D, chordK d hd U R u v ∂volume
  let Φ_tl : Ed d → ℝ := fun u =>
    eucSigned d M pts ρ D (fun v => tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖)
  let S_sh : Ed d → ℝ := fun u =>
    ∑ q ∈ F, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖
  let I_sh : Ed d → ℝ := fun u =>
    ρ * ∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume
  have hae_Φ : Φ_cont =ᵐ[volume.restrict D] fun u => Φ_tl u + S_sh u - I_sh u := by
    have hfin_zero : volume ((fun q : Fin M => pts q) '' (F : Set (Fin M))) = 0 :=
      (Set.toFinite _).measure_zero volume
    have hae_avoid : ∀ᵐ u ∂(volume.restrict D), ∀ q ∈ F, u ≠ pts q := by
      rw [ae_iff]
      have hsub : {u : Ed d | ¬∀ q ∈ F, u ≠ pts q} ⊆ (fun q : Fin M => pts q) '' (F : Set (Fin M)) := by
        intro u hu
        simp only [Set.mem_ofPred_eq, not_forall, not_not] at hu
        obtain ⟨q, hq, rfl⟩ := hu; exact ⟨q, hq, rfl⟩
      rw [Measure.restrict_apply' hDm]
      exact measure_mono_null (Set.inter_subset_left.trans hsub) hfin_zero
    filter_upwards [hae_avoid, ae_restrict_mem hDm] with u hu_av huD
    have hsum_eq : (∑ q ∈ F, chordK d hd U R u (pts q)) =
        S_sh u + ∑ q ∈ F, tailK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqD : pts q ∈ D := (Finset.mem_filter.mp hq).2
      have hbil := (eaMicro_bilipschitz d hd U hR_pos (hnorm_le u huD) (hnorm_le (pts q) hqD)).1
      have hpos : 0 < ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖ :=
        lt_of_lt_of_le (by have := norm_pos_iff.mpr (sub_ne_zero.mpr (hu_av q hq)); positivity) hbil
      exact (shortK_add_tailK hs_pos zero_lt_one hpos).symm
    dsimp only [Φ_cont, Φ_tl, S_sh, I_sh]
    rw [hsum_eq, hae_split u huD]
    unfold eucSigned
    have hF_eq : Finset.univ.filter (fun q : Fin M => pts q ∈ D) = F := by ext q; simp [F]
    rw [hF_eq]; ring
  have hS_sh_int : IntegrableOn S_sh D volume := by
    refine integrable_finsetSum F fun q hq => ?_
    have hqD : pts q ∈ D := (Finset.mem_filter.mp hq).2
    have hsym : (fun u => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖) =
        fun u => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts q) - eaMicro d hd U R u‖ := by
      funext u; rw [norm_sub_rev]
    rw [hsym]; exact (hC_s1 U hR_pos z_D hW1 hbox_R (pts q) hqD).1
  have hΦ_tl_int : IntegrableOn Φ_tl D volume :=
    centered_Φ_tl_integrable hd U hR_pos pts hDm hD_fin hD_sub4 fun u hu =>
      hC_tl U hR1 M pts z_D hW1 hbox_R hcount u hu
  have hI_sh_int : IntegrableOn I_sh D volume :=
    centered_I_sh_integrable hd U hR_pos hρ hDm hD_fin hD_sub4 fun u hu =>
      ⟨(hC_s1 U hR_pos z_D hW1 hbox_R u hu).2.1, (hC_s1 U hR_pos z_D hW1 hbox_R u hu).2.2⟩
  have hΦ_cont_int : IntegrableOn Φ_cont D volume :=
    ((hΦ_tl_int.add hS_sh_int).sub hI_sh_int).congr hae_Φ.symm
  have hL1_bd : ∫ u in D, |Φ_cont u| ∂volume ≤ C_Φ * W ^ d * (Real.log (2 * W)) ^ 2 := by
    have habs_ae : (fun u => |Φ_cont u|) =ᵐ[volume.restrict D] fun u => |Φ_tl u + S_sh u - I_sh u| :=
      hae_Φ.mono fun u hu => congr_arg abs hu
    have htri_int : IntegrableOn (fun u => |Φ_tl u| + S_sh u + I_sh u) D volume :=
      (hΦ_tl_int.abs.add hS_sh_int).add hI_sh_int
    have hmono : ∫ u in D, |Φ_cont u| ∂volume ≤
        (∫ u in D, |Φ_tl u| ∂volume) + (∫ u in D, S_sh u ∂volume) + ∫ u in D, I_sh u ∂volume := by
      rw [integral_congr_ae habs_ae]
      have h1 := setIntegral_mono_on (((hΦ_tl_int.add hS_sh_int).sub hI_sh_int).abs) htri_int hDm fun u hu => by
        have hS_nn : 0 ≤ S_sh u := Finset.sum_nonneg fun _ _ => shortK_nonneg hs_pos zero_lt_one _
        have hI_nn : 0 ≤ I_sh u := mul_nonneg hρ.le (hC_s1 U hR_pos z_D hW1 hbox_R u hu).2.1
        have htr1 := abs_sub (Φ_tl u + S_sh u) (I_sh u)
        have htr2 := abs_add_le (Φ_tl u) (S_sh u)
        rw [abs_of_nonneg hI_nn] at htr1
        rw [abs_of_nonneg hS_nn] at htr2
        exact htr1.trans (by linarith)
      have hadd1 := integral_add (hΦ_tl_int.abs.add hS_sh_int) hI_sh_int
      have hadd2 := integral_add hΦ_tl_int.abs hS_sh_int
      exact h1.trans_eq (by
        calc (∫ x in D, |Φ_tl x| + S_sh x + I_sh x ∂volume)
            = (∫ x in D, ((fun u => |Φ_tl u|) + S_sh) x ∂volume) + ∫ x in D, I_sh x ∂volume := hadd1
          _ = ((∫ x in D, |Φ_tl x| ∂volume) + ∫ x in D, S_sh x ∂volume) + ∫ x in D, I_sh x ∂volume := by
              exact congrArg (· + ∫ x in D, I_sh x ∂volume) hadd2)
    have hvol_D : volume.real D = W ^ d := volume_boxSet d z_D hW_pos.le
    have hI1 : ∫ u in D, |Φ_tl u| ∂volume ≤ C_tl * W ^ d * (Real.log (2 * W)) ^ 2 := by
      have hle := setIntegral_mono_on hΦ_tl_int.abs (integrableOn_const hD_fin (C := C_tl * (Real.log (2 * W)) ^ 2)) hDm
        fun u hu => hC_tl U hR1 M pts z_D hW1 hbox_R hcount u hu
      rw [setIntegral_const, smul_eq_mul, hvol_D] at hle; linarith
    have hI2 : ∫ u in D, S_sh u ∂volume ≤ (C_dens * C_s1) * W ^ d := by
      have hterm_int : ∀ q ∈ F, IntegrableOn (fun u => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖) D volume :=
        fun q hq => by
          have hqD : pts q ∈ D := (Finset.mem_filter.mp hq).2
          have hsym : (fun u => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖) =
              fun u => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts q) - eaMicro d hd U R u‖ := by
            funext u; rw [norm_sub_rev]
          rw [hsym]; exact (hC_s1 U hR_pos z_D hW1 hbox_R (pts q) hqD).1
      rw [show (∫ u in D, S_sh u ∂volume) = ∑ q ∈ F, ∫ u in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖ ∂volume from
        integral_finsetSum F hterm_int]
      have hcard := hC_dens M pts hsep z_D hW1
      have hF_eq : Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_D W) = F := by ext p; simp [F, D]
      rw [hF_eq] at hcard
      calc ∑ q ∈ F, ∫ u in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖ ∂volume
          ≤ ∑ _q ∈ F, C_s1 := Finset.sum_le_sum fun q hq => by
            have hqD : pts q ∈ D := (Finset.mem_filter.mp hq).2
            have hsym : (fun u => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R (pts q)‖) =
                fun u => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts q) - eaMicro d hd U R u‖ := by
              funext u; rw [norm_sub_rev]
            rw [hsym]; exact (hC_s1 U hR_pos z_D hW1 hbox_R (pts q) hqD).2.2
        _ = (F.card : ℝ) * C_s1 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_dens * W ^ d) * C_s1 := mul_le_mul_of_nonneg_right hcard hC_s1_pos.le
        _ = (C_dens * C_s1) * W ^ d := by ring
    have hI3 : ∫ u in D, I_sh u ∂volume ≤ (ρ * C_s1) * W ^ d := by
      have hle := setIntegral_mono_on hI_sh_int (integrableOn_const hD_fin (C := ρ * C_s1)) hDm fun u hu =>
        mul_le_mul_of_nonneg_left (hC_s1 U hR_pos z_D hW1 hbox_R u hu).2.2 hρ.le
      rw [setIntegral_const, smul_eq_mul, hvol_D] at hle; linarith
    have hrem : (C_dens * C_s1 + ρ * C_s1) * W ^ d ≤
        ((C_dens * C_s1 + ρ * C_s1) / (Real.log 2) ^ 2) * W ^ d * (Real.log (2 * W)) ^ 2 := by
      calc (C_dens * C_s1 + ρ * C_s1) * W ^ d
          ≤ ((C_dens * C_s1 + ρ * C_s1) * W ^ d) * ((Real.log (2 * W)) ^ 2 / (Real.log 2) ^ 2) :=
            le_mul_of_one_le_right (by positivity) h1_le_log2
        _ = _ := by ring
    have hCl1_le : C_l1 ≤ C_Φ := le_max_right _ _
    calc ∫ u in D, |Φ_cont u| ∂volume
        ≤ C_tl * W ^ d * (Real.log (2 * W)) ^ 2 + (C_dens * C_s1) * W ^ d + (ρ * C_s1) * W ^ d := by linarith
      _ ≤ C_tl * W ^ d * (Real.log (2 * W)) ^ 2 +
            ((C_dens * C_s1 + ρ * C_s1) / (Real.log 2) ^ 2) * W ^ d * (Real.log (2 * W)) ^ 2 := by linarith
      _ = C_l1 * W ^ d * (Real.log (2 * W)) ^ 2 := by dsimp [C_l1]; ring
      _ ≤ C_Φ * W ^ d * (Real.log (2 * W)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCl1_le (pow_nonneg hW_pos.le d)) (sq_nonneg _)
  have hF_eq : Finset.univ.filter (fun q : Fin M => pts q ∈ boxSet d z_D W) = F := by ext q; simp [F, D]
  simpa only [hF_eq] using And.intro hpart1 (And.intro hΦ_cont_int hL1_bd)

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorPotential
