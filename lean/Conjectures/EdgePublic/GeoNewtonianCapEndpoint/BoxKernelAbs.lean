import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs

/-! ### Section 1: Full-Space Gaussian-Decay Bivariate Bound (No Boundary Log) -/

theorem biv_decay_kernel_bound_full (d : ℕ) (hd : 2 ≤ d)
    {c_sep C12 c_g : ℝ} (hc_sep : 0 < c_sep) (hC12 : 0 < C12) (hc_g : 0 < c_g) :
    ∃ C_dec > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (ρ R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (zc : Ed d) (T W M_g : ℝ),
        1 ≤ T → 1 ≤ W → W ≤ R_max → ‖zc‖ + 6 * W ≤ R_dom → 0 ≤ M_g →
      ∀ (g : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry g) →
        (∀ x y, (W < ‖x - zc‖ ∨ W < ‖y - zc‖) → g x y = 0) →
        (∀ k ≤ 4, ∀ x y,
          ‖iteratedFDeriv ℝ k (Function.uncurry g) (x, y)‖ ≤
            M_g * T ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2))) →
        |bivSignedOffDiag d M pts ρ Set.univ g| ≤
          C_dec * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) := by
  obtain ⟨C14s, hC14s_pos, hC14s⟩ := bivariate_kernel_bound_full d hd hc_sep hC12
  obtain ⟨C14l, hC14l_pos, hC14l⟩ := bivariate_kernel_bound_full_large d hd hc_sep hC12
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := radCutEd_iteratedFDeriv_bound d
  obtain ⟨C_ep, hC_ep_pos, hC_ep⟩ := rpow_mul_exp_neg_sq_le hc_g (d + 8)
  let C14 : ℝ := max C14s C14l
  have hC14_pos : 0 < C14 := lt_of_lt_of_le hC14s_pos (le_max_left _ _)
  let C_dec : ℝ := C14 * (1 + 512 * C_cut * (1 + 16 * C_ep))
  refine ⟨C_dec, by positivity, fun M pts hsep ρ R_dom R_max hR_max hC zc T W M_g
      hT1 hW1 hWR hdom hMg g hg_cd hg_supp hg_bd => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hW_pos : 0 < W := by linarith
  rcases le_or_gt W T with hWT | hTW
  · have hmix : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
        ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
          M_g * T ^ (-(i : ℤ) - (j : ℤ)) := fun i hi j hj x y => by
      refine (norm_mixed_le_norm_uncurry hg_cd hi hj x y).trans ?_
      have h1 := hg_bd (i + j) (by omega) x y
      have hexp : Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hpow : T ^ (-((i + j : ℕ) : ℤ)) = T ^ (-(i : ℤ) - (j : ℤ)) := by congr 1; push_cast; ring
      rw [hpow] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hexp (mul_nonneg hMg (zpow_nonneg hT_pos.le _))).trans (mul_one _).le)
    have hbd := hC14l M pts hsep ρ R_dom R_max hR_max hC zc T W M_g
      hW1 hWT hWR hdom hMg g hg_cd hg_supp hmix
    have hW_pow : W ^ (2 * d - 2) ≤ W ^ d * T ^ (d - 2) := by
      rw [show 2 * d - 2 = d + (d - 2) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_pos.le hWT (d - 2)) (pow_nonneg hW_pos.le d)
    have hC14_le : C14l ≤ C_dec := by
      have h1 : C14l ≤ C14 := le_max_right _ _
      have h2 : (1 : ℝ) ≤ 1 + 512 * C_cut * (1 + 16 * C_ep) := by
        have : 0 ≤ 512 * C_cut * (1 + 16 * C_ep) := by positivity
        linarith
      exact h1.trans (by dsimp [C_dec]; exact le_mul_of_one_le_right hC14_pos.le h2)
    have hmain : M_g * W ^ (2 * d - 2) + M_g * W ^ d ≤ M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d := by
      have h1 : M_g * W ^ (2 * d - 2) ≤ M_g * (W ^ d * T ^ (d - 2)) := mul_le_mul_of_nonneg_left hW_pow hMg
      linarith
    calc |bivSignedOffDiag d M pts ρ Set.univ g|
        ≤ C14l * (M_g * W ^ (2 * d - 2) + M_g * W ^ d) := hbd
      _ ≤ C_dec * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) :=
          mul_le_mul hC14_le hmain (by positivity) (by positivity)
  · let K_max : ℕ := Nat.clog 2 (Nat.ceil (2 * W / T) + 1) + 1
    have hK_cov : 2 * W ≤ (2 : ℝ) ^ K_max * T := by
      have h1 : ((Nat.ceil (2 * W / T) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 * W / T) + 1) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) _
      have hceil : 2 * W / T ≤ (Nat.ceil (2 * W / T) : ℝ) := Nat.le_ceil _
      have hpow : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 * W / T) + 1) ≤ (2 : ℝ) ^ K_max :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      push_cast at h1; exact (div_le_iff₀ hT_pos).mp (by linarith)
    let g0 : Ed d → Ed d → ℝ := fun x y => g x y * radCutEd (2 * T) (x - y)
    let gm : ℕ → Ed d → Ed d → ℝ := fun m x y =>
      g x y * (radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y) - radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y))
    have hcore := radCut_core_mixed_bound hC_cut_pos hc_g hT_pos hMg hC_cut hg_cd hg_bd
    have hann := fun m => radCut_annulus_mixed_bound hC_cut_pos hc_g hT_pos hMg hC_cut hg_cd hg_bd m
    have hsum_eq : ∀ x y : Ed d, g x y = g0 x y + ∑ m ∈ Finset.range K_max, gm m x y := fun x y => by
      by_cases hxy_supp : W < ‖x - zc‖ ∨ W < ‖y - zc‖
      · have h0 : g x y = 0 := hg_supp x y hxy_supp
        simp [g0, gm, h0]
      · push Not at hxy_supp
        have htele : (radCutEd (2 * T) (x - y) +
            ∑ m ∈ Finset.range K_max,
              (radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y) - radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y))) =
            radCutEd ((2 : ℝ) ^ (K_max + 1) * T) (x - y) := by
          have h := Finset.sum_range_sub (fun m => radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y)) K_max
          have h0 : (2 : ℝ) ^ (0 + 1) * T = 2 * T := by ring
          rw [h, h0]; ring
        have hxy : ‖x - y‖ ≤ (2 : ℝ) ^ (K_max + 1) * T := by
          have htri : ‖x - y‖ ≤ ‖x - zc‖ + ‖y - zc‖ := by
            rw [show x - y = (x - zc) - (y - zc) by abel]; exact norm_sub_le _ _
          have hpow : (2 : ℝ) ^ K_max * T ≤ (2 : ℝ) ^ (K_max + 1) * T :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K_max)) hT_pos.le
          linarith
        dsimp only [g0, gm]
        rw [← Finset.mul_sum, ← mul_add, htele, radCutEd_eq_one (by positivity) hxy, mul_one]
    have hcont_int : ∀ (f : Ed d → Ed d → ℝ), Continuous (Function.uncurry f) →
        (∀ x y, (W < ‖x - zc‖ ∨ W < ‖y - zc‖) → f x y = 0) →
        (∀ x ∈ (Set.univ : Set (Ed d)), IntegrableOn (f x) Set.univ volume) ∧
        (∀ y ∈ (Set.univ : Set (Ed d)), IntegrableOn (fun x => f x y) Set.univ volume) ∧
        IntegrableOn (fun x => ∫ y in Set.univ, f x y) Set.univ volume := fun f hf hfs => by
      have hhy : ∀ x : Ed d, Integrable (f x) volume := fun x =>
        continuous_integrable_of_ball_supp (hf.comp (continuous_const.prodMk continuous_id)) zc W
          fun y hy => hfs x y (Or.inr hy)
      have hhx : ∀ y : Ed d, Integrable (fun x => f x y) volume := fun y =>
        continuous_integrable_of_ball_supp (hf.comp (continuous_id.prodMk continuous_const)) zc W
          fun x hx => hfs x y (Or.inl hx)
      obtain ⟨B0, hB0⟩ := ((isCompact_closedBall zc W).prod (isCompact_closedBall zc W)).exists_bound_of_continuousOn
        hf.continuousOn
      have hfin_B : volume (Metric.closedBall zc W) < ⊤ :=
        lt_of_le_of_lt (volume_closedBall_ed_le d zc hW_pos.le) ENNReal.ofReal_lt_top
      have hprod_i : Integrable (Function.uncurry f) (volume.prod volume) := by
        have hsub_i : IntegrableOn (Function.uncurry f) (Metric.closedBall zc W ×ˢ Metric.closedBall zc W)
            (volume.prod volume) :=
          IntegrableOn.of_bound
            (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hfin_B hfin_B)
            hf.aestronglyMeasurable (max B0 0)
            (by filter_upwards [ae_restrict_mem (measurableSet_closedBall.prod measurableSet_closedBall)] with p hp
                exact (hB0 p hp).trans (le_max_left _ _))
        have hind : Integrable ((Metric.closedBall zc W ×ˢ Metric.closedBall zc W).indicator (Function.uncurry f))
            (volume.prod volume) :=
          (integrable_indicator_iff (measurableSet_closedBall.prod measurableSet_closedBall)).mpr hsub_i
        have heq : (Metric.closedBall zc W ×ˢ Metric.closedBall zc W).indicator (Function.uncurry f) =
            Function.uncurry f := by
          funext p
          by_cases hp : p ∈ Metric.closedBall zc W ×ˢ Metric.closedBall zc W
          · exact Set.indicator_of_mem hp _
          · rw [Set.indicator_of_notMem hp]
            simp only [Set.mem_prod, Metric.mem_closedBall, dist_eq_norm, not_and_or, not_le] at hp
            exact (hfs p.1 p.2 hp).symm
        rwa [heq] at hind
      refine ⟨fun x _ => (hhy x).integrableOn, fun y _ => (hhx y).integrableOn, ?_⟩
      simpa [IntegrableOn, Measure.restrict_univ] using hprod_i.integral_prod_left
    have hinj : ∀ p q : Fin M, pts p ∈ (Set.univ : Set (Ed d)) → pts q ∈ Set.univ → p ≠ q → pts p ≠ pts q :=
      fun p q _ _ hpq h => by have h1 := hsep p q hpq; rw [h, sub_self, norm_zero] at h1; linarith
    have hbiv_split : bivSignedOffDiag d M pts ρ Set.univ g =
        bivSignedOffDiag d M pts ρ Set.univ g0 +
          ∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ Set.univ (gm m) := by
      have hc0 := hcont_int g0 hcore.1.continuous (fun x y h => by dsimp [g0]; rw [hg_supp x y h, zero_mul])
      have hcm := fun m => hcont_int (gm m) (hann m).1.continuous
        (fun x y h => by dsimp [gm]; rw [hg_supp x y h, zero_mul])
      have hsum_c := hcont_int (fun x y => ∑ m ∈ Finset.range K_max, gm m x y)
        (continuous_finset_sum_aux (fun m => (hann m).1.continuous) (Finset.range K_max))
        (fun x y h => Finset.sum_eq_zero fun m _ => by dsimp [gm]; rw [hg_supp x y h, zero_mul])
      rw [bivSignedOffDiag_congr (by omega) MeasurableSet.univ (fun x _ y _ _ => hsum_eq x y) hinj,
        bivSignedOffDiag_add hc0.1 hsum_c.1 hc0.2.1 hsum_c.2.1 hc0.2.2 hsum_c.2.2 MeasurableSet.univ,
        bivSignedOffDiag_finset_sum (Finset.range K_max) gm MeasurableSet.univ
          (fun m _ => (hcm m).1) (fun m _ => (hcm m).2.1) (fun m _ => (hcm m).2.2)]
    have hg0_bd : |bivSignedOffDiag d M pts ρ Set.univ g0| ≤
        C14 * (256 * C_cut) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) := by
      have hsupp0 : ∀ x y, (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * T < ‖x - y‖) → g0 x y = 0 := fun x y h => by
        rcases h with h1 | h2 | h3
        · dsimp [g0]; rw [hg_supp x y (Or.inl h1), zero_mul]
        · dsimp [g0]; rw [hg_supp x y (Or.inr h2), zero_mul]
        · exact hcore.2.1 x y h3
      have hb0 := hC14s M pts hsep ρ R_dom R_max hR_max hC zc T W (256 * C_cut * M_g)
        hT1 hTW.le hWR hdom (by positivity) g0 hcore.1 hsupp0 hcore.2.2
      have halg : (W / T) ^ d * (256 * C_cut * M_g) * T ^ (2 * d - 2) + (256 * C_cut * M_g) * W ^ d =
          (256 * C_cut) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) := by
        rw [div_pow, show 2 * d - 2 = d + (d - 2) by omega, pow_add]; field_simp [hT_pos.ne']
      rw [halg, ← mul_assoc] at hb0
      exact hb0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C14s C14l) (by positivity : 0 ≤ 256 * C_cut))
        (by positivity : 0 ≤ M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d))
    have hgm_bd : ∀ m : ℕ, |bivSignedOffDiag d M pts ρ Set.univ (gm m)| ≤
        C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
          (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) := fun m => by
      let tm : ℝ := (2 : ℝ) ^ (m + 1) * T
      let αm : ℝ := Real.exp (-((2 : ℝ) ^ (m + 1)) ^ 2 / c_g)
      let Mg_m : ℝ := 512 * C_cut * M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * αm
      have htm_pos : 0 < tm := by positivity
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have htm1 : 1 ≤ tm := by nlinarith
      have hraw : |bivSignedOffDiag d M pts ρ Set.univ (gm m)| ≤
          C14 * (Mg_m * W ^ d * tm ^ (d - 2) + Mg_m * W ^ d) := by
        rcases le_or_gt tm W with htmW | hWtm
        · have hb := hC14s M pts hsep ρ R_dom R_max hR_max hC zc tm W Mg_m
            htm1 htmW hWR hdom (by positivity) (gm m) (hann m).1
            (fun x y h => by
              rcases h with h1 | h2 | h3
              · dsimp [gm]; rw [hg_supp x y (Or.inl h1), zero_mul]
              · dsimp [gm]; rw [hg_supp x y (Or.inr h2), zero_mul]
              · exact (hann m).2.1 x y (Or.inr h3)) (hann m).2.2
          have halg : (W / tm) ^ d * Mg_m * tm ^ (2 * d - 2) + Mg_m * W ^ d =
              Mg_m * W ^ d * tm ^ (d - 2) + Mg_m * W ^ d := by
            rw [div_pow, show 2 * d - 2 = d + (d - 2) by omega, pow_add]; field_simp [htm_pos.ne']
          rw [halg] at hb
          exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · have hb := hC14l M pts hsep ρ R_dom R_max hR_max hC zc tm W Mg_m
            hW1 hWtm.le hWR hdom (by positivity) (gm m) (hann m).1
            (fun x y h => by dsimp [gm]; rw [hg_supp x y h, zero_mul]) (hann m).2.2
          have hW_pow : W ^ (2 * d - 2) ≤ W ^ d * tm ^ (d - 2) := by
            rw [show 2 * d - 2 = d + (d - 2) by omega, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_pos.le hWtm.le (d - 2)) (pow_nonneg hW_pos.le d)
          have hmain : Mg_m * W ^ (2 * d - 2) + Mg_m * W ^ d ≤ Mg_m * W ^ d * tm ^ (d - 2) + Mg_m * W ^ d := by
            have h1 := mul_le_mul_of_nonneg_left hW_pow (by positivity : 0 ≤ Mg_m)
            linarith
          exact hb.trans (mul_le_mul (le_max_right _ _) hmain (by positivity) (by positivity))
      have habsorb : ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm ≤ C_ep * (2 : ℝ) ^ (-(m : ℤ)) := by
        have h1 := hC_ep ((2 : ℝ) ^ (m + 1)) h2m_pos.le
        rw [show ((2 : ℝ) ^ (m + 1)) ^ (d + 8) = ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * (2 : ℝ) ^ (m + 1) by rw [pow_succ]] at h1
        have h2m_inv : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          exact inv_anti₀ (pow_pos (by norm_num) m) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
        calc ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm
            = (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * (2 : ℝ) ^ (m + 1) * αm) * ((2 : ℝ) ^ (m + 1))⁻¹ := by
                field_simp [h2m_pos.ne']
          _ ≤ C_ep * (2 : ℝ) ^ (-(m : ℤ)) := mul_le_mul h1 h2m_inv (by positivity) hC_ep_pos.le
      have hterm1 : Mg_m * W ^ d * tm ^ (d - 2) ≤
          (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d * T ^ (d - 2)) := by
        have hpow_le : ((2 : ℝ) ^ (m + 1)) ^ 4 * ((2 : ℝ) ^ (m + 1)) ^ (d - 2) ≤ ((2 : ℝ) ^ (m + 1)) ^ (d + 7) := by
          rw [← pow_add]; exact pow_le_pow_right₀ h2m_ge1 (by omega)
        calc Mg_m * W ^ d * tm ^ (d - 2)
            = 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ 4 * ((2 : ℝ) ^ (m + 1)) ^ (d - 2) * αm) *
                (M_g * W ^ d * T ^ (d - 2)) := by dsimp [Mg_m, tm]; rw [mul_pow]; ring
          _ ≤ 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm) * (M_g * W ^ d * T ^ (d - 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)) (by positivity)
          _ ≤ 512 * C_cut * (C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d * T ^ (d - 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb (by positivity)) (by positivity)
          _ = (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d * T ^ (d - 2)) := by ring
      have hterm2 : Mg_m * W ^ d ≤ (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) := by
        have hpow_le : ((2 : ℝ) ^ (m + 1)) ^ 4 ≤ ((2 : ℝ) ^ (m + 1)) ^ (d + 7) :=
          pow_le_pow_right₀ h2m_ge1 (by omega)
        calc Mg_m * W ^ d
            = 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ 4 * αm) * (M_g * W ^ d) := by dsimp [Mg_m]; ring
          _ ≤ 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm) * (M_g * W ^ d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)) (by positivity)
          _ ≤ 512 * C_cut * (C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb (by positivity)) (by positivity)
          _ = (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) := by ring
      refine hraw.trans ?_
      have hadd_le := add_le_add hterm1 hterm2
      calc C14 * (Mg_m * W ^ d * tm ^ (d - 2) + Mg_m * W ^ d)
          ≤ C14 * ((512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d * T ^ (d - 2)) +
              (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d)) :=
            mul_le_mul_of_nonneg_left hadd_le hC14_pos.le
        _ = C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) := by ring
    have hgeom : ∑ m ∈ Finset.range K_max, (2 : ℝ) ^ (-(m : ℤ)) ≤ 2 := by
      have hrew : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) = ((1 / 2 : ℝ)) ^ m := fun m => by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      simp_rw [hrew]; rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hdiv : ((1 / 2 : ℝ) ^ K_max - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K_max) := by ring
      rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K_max]
    have hsum_gm : |∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ Set.univ (gm m)| ≤
        C14 * (1024 * C_cut * C_ep) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) := by
      calc |∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ Set.univ (gm m)|
          ≤ ∑ m ∈ Finset.range K_max, |bivSignedOffDiag d M pts ρ Set.univ (gm m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range K_max,
              C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) :=
            Finset.sum_le_sum fun m _ => hgm_bd m
        _ = (∑ m ∈ Finset.range K_max, (2 : ℝ) ^ (-(m : ℤ))) *
              (C14 * (512 * C_cut * C_ep) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 2 * (C14 * (512 * C_cut * C_ep) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d)) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = C14 * (1024 * C_cut * C_ep) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) := by ring
    rw [hbiv_split]
    have htri := abs_add_le (bivSignedOffDiag d M pts ρ Set.univ g0)
      (∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ Set.univ (gm m))
    have hC_le : C14 * (256 * C_cut + 1024 * C_cut * C_ep) ≤ C_dec := by
      dsimp [C_dec]
      refine mul_le_mul_of_nonneg_left ?_ hC14_pos.le
      nlinarith [hC_cut_pos, hC_ep_pos]
    calc |bivSignedOffDiag d M pts ρ Set.univ g0 +
            ∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ Set.univ (gm m)|
        ≤ C14 * (256 * C_cut + 1024 * C_cut * C_ep) * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) := by linarith
      _ ≤ C_dec * (M_g * W ^ d * T ^ (d - 2) + M_g * W ^ d) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)

/-! ### Section 2: Absolute-Value Singular Kernel Bounds (`O(W^d L)`) -/

/-- Dyadic-shell `L^1` integrability and `O(L)` bound for `‖v‖^(-(d-1)) * exp(-‖v‖^2 / (c_g * L^2))`. -/
lemma integrable_and_integral_rpow_neg_gauss (d : ℕ) (hd : 2 ≤ d) {c_g : ℝ} (hc_g : 0 < c_g) :
    ∃ C_int > 0, ∀ {L : ℝ}, 0 < L →
      Integrable (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2))) volume ∧
      ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2)) ∂volume ≤ C_int * L := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C_ep, hC_ep_pos, hC_ep⟩ := rpow_mul_exp_neg_sq_le hc_g 3
  let C_int : ℝ := (2 : ℝ) ^ (2 * d) + (4 : ℝ) ^ d * 2 * C_ep
  refine ⟨C_int, by positivity, fun {L} hL => ?_⟩
  let f : Ed d → ℝ := fun v => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2))
  have hf_nn : ∀ v, 0 ≤ f v := fun v =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg v) _) (Real.exp_pos _).le
  have hf_meas : Measurable f :=
    (continuous_norm.measurable.pow_const _).mul
      (continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _)).measurable
  let A_in : ℕ → Set (Ed d) := fun n =>
    {v : Ed d | L * ((2 : ℝ) ^ (n + 1))⁻¹ < ‖v‖ ∧ ‖v‖ ≤ L * ((2 : ℝ) ^ n)⁻¹}
  let A_out : ℕ → Set (Ed d) := fun m =>
    {v : Ed d | L * (2 : ℝ) ^ m < ‖v‖ ∧ ‖v‖ ≤ L * (2 : ℝ) ^ (m + 1)}
  have hcov : ({(0 : Ed d)} : Set (Ed d))ᶜ ⊆ (⋃ n : ℕ, A_in n) ∪ (⋃ m : ℕ, A_out m) := by
    intro v hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hv)
    rcases le_or_gt ‖v‖ L with hle | hgt
    · left
      have hex : ∃ n : ℕ, L * ((2 : ℝ) ^ (n + 1))⁻¹ < ‖v‖ := by
        obtain ⟨n, hn⟩ := exists_nat_gt (L / ‖v‖)
        refine ⟨n, ?_⟩
        have h2n : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
          have : n < 2 ^ (n + 1) := lt_trans Nat.lt_two_pow_self
            (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
          exact_mod_cast this
        rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
        have : L < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hv_pos).mp hn
        nlinarith
      classical
      have hn_lt : L * ((2 : ℝ) ^ (Nat.find hex + 1))⁻¹ < ‖v‖ := Nat.find_spec hex
      have hn_le : ‖v‖ ≤ L * ((2 : ℝ) ^ (Nat.find hex))⁻¹ := by
        generalize hfind : Nat.find hex = n
        cases n with
        | zero => simpa using hle
        | succ k =>
          have hmin := Nat.find_min hex (show k < Nat.find hex by rw [hfind]; exact Nat.lt_succ_self k)
          push Not at hmin; exact hmin
      exact Set.mem_iUnion.mpr ⟨Nat.find hex, hn_lt, hn_le⟩
    · right
      have hex : ∃ m : ℕ, ‖v‖ ≤ L * (2 : ℝ) ^ (m + 1) := by
        obtain ⟨m, hm⟩ := exists_nat_gt (‖v‖ / L)
        refine ⟨m, ?_⟩
        have h2m : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          have : m ≤ 2 ^ (m + 1) := le_of_lt (lt_trans Nat.lt_two_pow_self
            (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)))
          exact_mod_cast this
        have : ‖v‖ < (m : ℝ) * L := (div_lt_iff₀ hL).mp hm
        nlinarith
      classical
      have hm_le : ‖v‖ ≤ L * (2 : ℝ) ^ (Nat.find hex + 1) := Nat.find_spec hex
      have hm_gt : L * (2 : ℝ) ^ (Nat.find hex) < ‖v‖ := by
        generalize hfind : Nat.find hex = m
        cases m with
        | zero => simpa using hgt
        | succ k =>
          have hmin := Nat.find_min hex (show k < Nat.find hex by rw [hfind]; exact Nat.lt_succ_self k)
          push Not at hmin; exact hmin
      exact Set.mem_iUnion.mpr ⟨Nat.find hex, hm_gt, hm_le⟩
  have hin_bd : ∀ n : ℕ, ∫⁻ v in A_in n, ENNReal.ofReal (f v) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * d - 1) * L * ((1 / 2 : ℝ) ^ n)) := fun n => by
    have hpt : ∀ v ∈ A_in n, ENNReal.ofReal (f v) ≤
        ENNReal.ofReal ((L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((d : ℝ) - 1))) := fun v hv => by
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hrp : ‖v‖ ^ (-((d : ℝ) - 1)) ≤ (L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((d : ℝ) - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hv.1.le (by
          have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          linarith)
      calc f v ≤ ‖v‖ ^ (-((d : ℝ) - 1)) * 1 := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (norm_nonneg v) _)
        _ = ‖v‖ ^ (-((d : ℝ) - 1)) := mul_one _
        _ ≤ (L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((d : ℝ) - 1)) := hrp
    have hsub : A_in n ⊆ Metric.closedBall 0 (L * ((2 : ℝ) ^ n)⁻¹) := fun v hv => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
    have hvol : volume (A_in n) ≤ ENNReal.ofReal ((2 * (L * ((2 : ℝ) ^ n)⁻¹)) ^ d) :=
      (measure_mono hsub).trans (volume_closedBall_ed_le d 0 (by positivity))
    have hAm : MeasurableSet (A_in n) :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    calc ∫⁻ v in A_in n, ENNReal.ofReal (f v)
        ≤ ∫⁻ _v in A_in n, ENNReal.ofReal ((L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((d : ℝ) - 1))) :=
          setLIntegral_mono' hAm hpt
      _ = ENNReal.ofReal ((L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((d : ℝ) - 1))) * volume (A_in n) := by simp
      _ ≤ ENNReal.ofReal ((L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((d : ℝ) - 1))) *
            ENNReal.ofReal ((2 * (L * ((2 : ℝ) ^ n)⁻¹)) ^ d) :=
          mul_le_mul_of_nonneg_left hvol zero_le
      _ = ENNReal.ofReal (((L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((d : ℝ) - 1))) *
            ((2 * (L * ((2 : ℝ) ^ n)⁻¹)) ^ d)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d - 1) * L * ((1 / 2 : ℝ) ^ n)) := by
          congr 1
          have hrp_eq : (L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (-((d : ℝ) - 1)) =
              ((L * ((2 : ℝ) ^ (n + 1))⁻¹) ^ (d - 1))⁻¹ := by
            rw [Real.rpow_neg (by positivity), show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
          rw [hrp_eq, mul_pow, inv_pow, mul_inv, inv_inv, mul_pow, mul_pow, inv_pow]
          have hd_split : d = (d - 1) + 1 := by omega
          have h2_split : 2 * d - 1 = d + (d - 1) := by omega
          have hL_pow : L ^ d = L ^ (d - 1) * L := by conv_lhs => rw [hd_split, pow_succ]
          have h2n1 : ((2 : ℝ) ^ (n + 1)) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ n) ^ (d - 1) := by
            rw [pow_succ, mul_pow]; ring
          have h2nd : ((2 : ℝ) ^ n) ^ d = ((2 : ℝ) ^ n) ^ (d - 1) * (2 : ℝ) ^ n := by
            conv_lhs => rw [hd_split, pow_succ]
          rw [hL_pow, h2n1, h2nd, h2_split, pow_add, one_div, inv_pow]
          field_simp [hL.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
  have hout_bd : ∀ m : ℕ, ∫⁻ v in A_out m, ENNReal.ofReal (f v) ≤
      ENNReal.ofReal ((4 : ℝ) ^ d * C_ep * L * ((1 / 2 : ℝ) ^ m)) := fun m => by
    have hpt : ∀ v ∈ A_out m, ENNReal.ofReal (f v) ≤
        ENNReal.ofReal ((L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) :=
      fun v hv => by
        refine ENNReal.ofReal_le_ofReal ?_
        have hrp : ‖v‖ ^ (-((d : ℝ) - 1)) ≤ (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hv.1.le (by
            have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
            linarith)
        have hexp : Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2)) ≤ Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq : (L * (2 : ℝ) ^ m) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by positivity) hv.1.le 2
          rw [mul_pow] at hsq
          rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hc_g (by positivity)]
          nlinarith [hc_g]
        exact mul_le_mul hrp hexp (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    have hsub : A_out m ⊆ Metric.closedBall 0 (L * (2 : ℝ) ^ (m + 1)) := fun v hv => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
    have hvol : volume (A_out m) ≤ ENNReal.ofReal ((2 * (L * (2 : ℝ) ^ (m + 1))) ^ d) :=
      (measure_mono hsub).trans (volume_closedBall_ed_le d 0 (by positivity))
    have hAm : MeasurableSet (A_out m) :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    calc ∫⁻ v in A_out m, ENNReal.ofReal (f v)
        ≤ ∫⁻ _v in A_out m,
            ENNReal.ofReal ((L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) :=
          setLIntegral_mono' hAm hpt
      _ = ENNReal.ofReal ((L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) *
            volume (A_out m) := by simp
      _ ≤ ENNReal.ofReal ((L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) *
            ENNReal.ofReal ((2 * (L * (2 : ℝ) ^ (m + 1))) ^ d) :=
          mul_le_mul_of_nonneg_left hvol zero_le
      _ = ENNReal.ofReal (((L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) *
            ((2 * (L * (2 : ℝ) ^ (m + 1))) ^ d)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d * C_ep * L * ((1 / 2 : ℝ) ^ m)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrp_eq : (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) = ((L * (2 : ℝ) ^ m) ^ (d - 1))⁻¹ := by
            rw [Real.rpow_neg (by positivity), show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
          have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have h1 : ((L * (2 : ℝ) ^ m) ^ (d - 1))⁻¹ * (2 * (L * (2 : ℝ) ^ (m + 1))) ^ d =
              (4 : ℝ) ^ d * L * (2 : ℝ) ^ m := by
            have h4 : 2 * (L * (2 : ℝ) ^ (m + 1)) = 4 * (L * (2 : ℝ) ^ m) := by rw [pow_succ]; ring
            have hd_pow : (L * (2 : ℝ) ^ m) ^ d = (L * (2 : ℝ) ^ m) ^ (d - 1) * (L * (2 : ℝ) ^ m) := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            rw [h4, mul_pow (4 : ℝ), hd_pow]
            field_simp [(mul_pos hL h2m_pos).ne']
          have h2 : (2 : ℝ) ^ m * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) ≤ C_ep * ((1 / 2 : ℝ) ^ m) := by
            have h3 := hC_ep ((2 : ℝ) ^ m) h2m_pos.le
            have h4 : ((2 : ℝ) ^ m) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 3 :=
              pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by norm_num)
            have h5 : ((2 : ℝ) ^ m) ^ 2 * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) ≤ C_ep :=
              (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans h3
            rw [one_div, inv_pow]
            calc (2 : ℝ) ^ m * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)
                = (((2 : ℝ) ^ m) ^ 2 * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) * ((2 : ℝ) ^ m)⁻¹ := by
                    field_simp [h2m_pos.ne']
              _ ≤ C_ep * ((2 : ℝ) ^ m)⁻¹ := mul_le_mul_of_nonneg_right h5 (by positivity)
          rw [hrp_eq]
          calc ((L * (2 : ℝ) ^ m) ^ (d - 1))⁻¹ * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) *
                (2 * (L * (2 : ℝ) ^ (m + 1))) ^ d
              = ((L * (2 : ℝ) ^ m) ^ (d - 1))⁻¹ * (2 * (L * (2 : ℝ) ^ (m + 1))) ^ d *
                  Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) := by ring
            _ = (4 : ℝ) ^ d * L * ((2 : ℝ) ^ m * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) := by rw [h1]; ring
            _ ≤ (4 : ℝ) ^ d * L * (C_ep * ((1 / 2 : ℝ) ^ m)) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (4 : ℝ) ^ d * C_ep * L * ((1 / 2 : ℝ) ^ m) := by ring
  have htsum_half : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) = ENNReal.ofReal 2 := by
    have hsum : HasSum (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at h; exact h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]
  have hlint_le : ∫⁻ v : Ed d, ENNReal.ofReal (f v) ≤ ENNReal.ofReal (C_int * L) := by
    have hzero : (volume : Measure (Ed d)) ({0} : Set (Ed d)) = 0 := measure_singleton 0
    have hcompl : ∫⁻ v : Ed d, ENNReal.ofReal (f v) = ∫⁻ v in ({0} : Set (Ed d))ᶜ, ENNReal.ofReal (f v) := by
      rw [← setLIntegral_univ, ← Measure.restrict_univ (μ := (volume : Measure (Ed d)))]
      symm; refine setLIntegral_congr ?_
      exact ae_eq_univ.mpr (by simp [hzero])
    rw [hcompl]
    have hstep_union := add_le_add
      (lintegral_iUnion_le (μ := (volume : Measure (Ed d))) A_in (fun v => ENNReal.ofReal (f v)))
      (lintegral_iUnion_le (μ := (volume : Measure (Ed d))) A_out (fun v => ENNReal.ofReal (f v)))
    have hstep_tsum := add_le_add (tsum_le_tsum hin_bd) (tsum_le_tsum hout_bd)
    calc ∫⁻ v in ({0} : Set (Ed d))ᶜ, ENNReal.ofReal (f v)
        ≤ ∫⁻ v in (⋃ n : ℕ, A_in n) ∪ (⋃ m : ℕ, A_out m), ENNReal.ofReal (f v) :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ v in ⋃ n : ℕ, A_in n, ENNReal.ofReal (f v)) +
            (∫⁻ v in ⋃ m : ℕ, A_out m, ENNReal.ofReal (f v)) := lintegral_union_le _ _ _
      _ ≤ (∑' n : ℕ, ∫⁻ v in A_in n, ENNReal.ofReal (f v)) +
            (∑' m : ℕ, ∫⁻ v in A_out m, ENNReal.ofReal (f v)) := hstep_union
      _ ≤ (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * d - 1) * L * ((1 / 2 : ℝ) ^ n))) +
            (∑' m : ℕ, ENNReal.ofReal ((4 : ℝ) ^ d * C_ep * L * ((1 / 2 : ℝ) ^ m))) := hstep_tsum
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d - 1) * L) * (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) +
            ENNReal.ofReal ((4 : ℝ) ^ d * C_ep * L) * (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (2 * d - 1) * L),
            ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ) ^ d * C_ep * L), ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d - 1) * L * 2 + (4 : ℝ) ^ d * C_ep * L * 2) := by
          rw [htsum_half, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (C_int * L) := by
          congr 1; dsimp [C_int]
          have h2 : (2 : ℝ) ^ (2 * d - 1) * 2 = (2 : ℝ) ^ (2 * d) := by
            rw [← pow_succ, show 2 * d - 1 + 1 = 2 * d by omega]
          linarith [show (2 : ℝ) ^ (2 * d - 1) * L * 2 = ((2 : ℝ) ^ (2 * d - 1) * 2) * L by ring,
            show ((2 : ℝ) ^ (2 * d - 1) * 2) * L = (2 : ℝ) ^ (2 * d) * L by rw [h2]]
  have hfin : HasFiniteIntegral f volume := by
    rw [HasFiniteIntegral]
    have heq : (∫⁻ v : Ed d, ‖f v‖ₑ) = ∫⁻ v : Ed d, ENNReal.ofReal (f v) :=
      lintegral_congr fun v => Real.eNorm_eq_ofReal (hf_nn v)
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨⟨hf_meas.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le

/-- Absolute-value bound `|bivSignedOffDiag ... S g| ≤ C * M_0 * W^d * L` for any singular kernel
bounded pointwise by `M_0 * ‖x - y‖^(-(d-1)) * exp(-‖x - y‖^2 / (c_g * L^2))` on separated points! -/
theorem abs_bivSignedOffDiag_gauss_rpow_le (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ c_g : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hc_g : 0 < c_g) :
    ∃ C_abs > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (z0 : Ed d) (W L M_0 : ℝ), 1 ≤ W → 1 ≤ L → 0 ≤ M_0 →
      ∀ (S : Set (Ed d)), MeasurableSet S → S ⊆ boxSet d z0 W →
      ∀ (g : Ed d → Ed d → ℝ),
        (∀ x ∈ S, AEStronglyMeasurable (g x) (volume.restrict S)) →
        (∀ y ∈ S, AEStronglyMeasurable (fun x => g x y) (volume.restrict S)) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
          |g x y| ≤ M_0 * ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (c_g * L ^ 2))) →
        |bivSignedOffDiag d M pts ρ S g| ≤ C_abs * M_0 * W ^ d * L := by
  obtain ⟨C_int, hC_int_pos, hC_int⟩ := integrable_and_integral_rpow_neg_gauss d hd hc_g
  obtain ⟨C_ep, hC_ep_pos, hC_ep⟩ := rpow_mul_exp_neg_sq_le hc_g 3
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let C_pack : ℝ := ((2 * (d : ℝ) + c_sep) / c_sep) ^ d
  let C_disc : ℝ := (3 / c_sep) ^ d * (2 : ℝ) ^ d + ((4 + c_sep) / c_sep) ^ d * (2 * C_ep)
  let C_abs : ℝ := C_pack * C_disc + 2 * ρ * C_pack * C_int + ρ ^ 2 * C_int
  refine ⟨C_abs, by positivity, fun M pts hsep z0 W L M_0 hW1 hL1 hM0 S hSm hS_sub g hmy hmx hg_bd => ?_⟩
  let _ := Classical.decPred (fun p : Fin M => pts p ∈ S)
  have hW_pos : 0 < W := by linarith
  have hL_pos : 0 < L := by linarith
  let h_ker : Ed d → ℝ := fun v => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2))
  obtain ⟨hh_int, hh_le⟩ := hC_int hL_pos
  have hh_nn : ∀ v, 0 ≤ h_ker v := fun v =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg v) _) (Real.exp_pos _).le
  let F := Finset.univ.filter (fun p : Fin M => pts p ∈ S)
  have hF_card : (F.card : ℝ) ≤ C_pack * W ^ d := by
    have hsubF : F ⊆ Finset.univ.filter (fun p : Fin M => ‖pts p - boxCenter d z0 W‖ ≤ (d : ℝ) * W) := by
      intro p hp
      have hpB := boxSet_subset_closedBall d z0 hW_pos.le (hS_sub (Finset.mem_filter.mp hp).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simpa [Metric.mem_closedBall, dist_eq_norm] using hpB⟩
    have hc := separated_ball_card_le hc_sep hsep (boxCenter d z0 W) (r := (d : ℝ) * W) (by positivity)
    have hle1 : (F.card : ℝ) ≤ ((Finset.univ.filter (fun p : Fin M => ‖pts p - boxCenter d z0 W‖ ≤ (d : ℝ) * W)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubF
    have hscale : (2 * ((d : ℝ) * W) + c_sep) / c_sep ≤ ((2 * (d : ℝ) + c_sep) / c_sep) * W := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc_sep]; nlinarith
    calc (F.card : ℝ)
        ≤ ((2 * ((d : ℝ) * W) + c_sep) / c_sep) ^ d := hle1.trans hc
      _ ≤ (((2 * (d : ℝ) + c_sep) / c_sep) * W) ^ d := pow_le_pow_left₀ (by positivity) hscale d
      _ = C_pack * W ^ d := mul_pow _ _ _
  have hint_y : ∀ x ∈ S, |∫ y in S, g x y| ≤ M_0 * C_int * L := fun x hx => by
    have hdom_i : IntegrableOn (fun y => M_0 * h_ker (x - y)) S volume :=
      ((hh_int.comp_sub_left x).const_mul M_0).integrableOn
    have hae : ∀ᵐ y ∂(volume.restrict S), ‖g x y‖ ≤ M_0 * h_ker (x - y) := by
      filter_upwards [ae_restrict_mem hSm, compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) S x)]
        with y hy hne
      rw [Real.norm_eq_abs]; simpa [h_ker, mul_assoc] using hg_bd x hx y hy (Ne.symm hne)
    calc |∫ y in S, g x y|
        ≤ ∫ y in S, ‖g x y‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := g x)
      _ ≤ ∫ y in S, M_0 * h_ker (x - y) :=
          integral_mono_ae ((hdom_i.mono' (hmy x hx) hae).norm) hdom_i hae
      _ = M_0 * ∫ y in S, h_ker (x - y) := integral_const_mul _ _
      _ ≤ M_0 * ∫ y : Ed d, h_ker (x - y) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (hh_int.comp_sub_left x) (Eventually.of_forall fun _ => hh_nn _)) hM0
      _ = M_0 * ∫ v : Ed d, h_ker v := by rw [integral_sub_left_eq_self h_ker volume x]
      _ ≤ M_0 * (C_int * L) := mul_le_mul_of_nonneg_left hh_le hM0
      _ = M_0 * C_int * L := by ring
  have hint_x : ∀ y ∈ S, |∫ x in S, g x y| ≤ M_0 * C_int * L := fun y hy => by
    have hdom_i : IntegrableOn (fun x => M_0 * h_ker (x - y)) S volume :=
      ((hh_int.comp_sub_right y).const_mul M_0).integrableOn
    have hae : ∀ᵐ x ∂(volume.restrict S), ‖g x y‖ ≤ M_0 * h_ker (x - y) := by
      filter_upwards [ae_restrict_mem hSm, compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) S y)]
        with x hx hne
      rw [Real.norm_eq_abs]; simpa [h_ker, mul_assoc] using hg_bd x hx y hy hne
    calc |∫ x in S, g x y|
        ≤ ∫ x in S, ‖g x y‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x => g x y)
      _ ≤ ∫ x in S, M_0 * h_ker (x - y) :=
          integral_mono_ae ((hdom_i.mono' (hmx y hy) hae).norm) hdom_i hae
      _ = M_0 * ∫ x in S, h_ker (x - y) := integral_const_mul _ _
      _ ≤ M_0 * ∫ x : Ed d, h_ker (x - y) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (hh_int.comp_sub_right y) (Eventually.of_forall fun _ => hh_nn _)) hM0
      _ = M_0 * ∫ v : Ed d, h_ker v := by rw [integral_sub_right_eq_self h_ker y]
      _ ≤ M_0 * (C_int * L) := mul_le_mul_of_nonneg_left hh_le hM0
      _ = M_0 * C_int * L := by ring
  have hvol_S : (volume S).toReal ≤ W ^ d := by
    rw [← volume_boxSet d z0 hW_pos.le]
    exact ENNReal.toReal_mono (by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_ne_top)
      (measure_mono hS_sub)
  have hdbl_bd : |∫ x in S, ∫ y in S, g x y| ≤ M_0 * C_int * W ^ d * L := by
    have hfin_S : volume S < ⊤ :=
      lt_of_le_of_lt (measure_mono hS_sub) (by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_lt_top)
    have hnorm := norm_setIntegral_le_of_norm_le_const (C := M_0 * C_int * L) hfin_S
      (fun x hx => by rw [Real.norm_eq_abs]; exact hint_y x hx)
    rw [Real.norm_eq_abs] at hnorm
    calc |∫ x in S, ∫ y in S, g x y|
        ≤ (M_0 * C_int * L) * (volume S).toReal := hnorm
      _ ≤ (M_0 * C_int * L) * W ^ d := mul_le_mul_of_nonneg_left hvol_S (by positivity)
      _ = M_0 * C_int * W ^ d * L := by ring
  have hdisc_p : ∀ p ∈ F, ∑ q ∈ F, (if p = q then (0 : ℝ) else |g (pts p) (pts q)|) ≤
      M_0 * C_disc * L := fun p hp => by
    have hpS : pts p ∈ S := (Finset.mem_filter.mp hp).2
    let F1 := F.filter (fun q => q ≠ p ∧ ‖pts q - pts p‖ ≤ L)
    let F2 := F.filter (fun q => q ≠ p ∧ L < ‖pts q - pts p‖)
    have hsum_split : ∑ q ∈ F, (if p = q then (0 : ℝ) else |g (pts p) (pts q)|) =
        (∑ q ∈ F1, |g (pts p) (pts q)|) + (∑ q ∈ F2, |g (pts p) (pts q)|) := by
      have hdisj : Disjoint F1 F2 := Finset.disjoint_left.mpr fun q hq1 hq2 => by
        linarith [(Finset.mem_filter.mp hq1).2.2, (Finset.mem_filter.mp hq2).2.2]
      rw [← Finset.sum_union hdisj]
      have hunion : F1 ∪ F2 = F.erase p := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, F1, F2]
        constructor
        · rintro (⟨hqF, hqp, _⟩ | ⟨hqF, hqp, _⟩) <;> exact ⟨hqp, hqF⟩
        · rintro ⟨hqp, hqF⟩
          rcases le_or_gt ‖pts q - pts p‖ L with hle | hgt
          · exact Or.inl ⟨hqF, hqp, hle⟩
          · exact Or.inr ⟨hqF, hqp, hgt⟩
      rw [hunion, ← Finset.add_sum_erase F (fun q => if p = q then (0 : ℝ) else |g (pts p) (pts q)|) hp]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun q hq => by simp [Ne.symm (Finset.mem_erase.mp hq).1]
    have hF1_bd : ∑ q ∈ F1, |g (pts p) (pts q)| ≤
        M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ d) * L := by
      let K1 : ℕ := Nat.clog 2 (Nat.ceil (L / c_sep) + 1) + 1
      have hK1_lt : L * ((2 : ℝ) ^ K1)⁻¹ < c_sep := by
        have h1 : ((Nat.ceil (L / c_sep) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (L / c_sep) + 1) := by
          exact_mod_cast Nat.le_pow_clog (by norm_num) _
        have h2 : L / c_sep ≤ (Nat.ceil (L / c_sep) : ℝ) := Nat.le_ceil _
        have h3 : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (L / c_sep) + 1) < (2 : ℝ) ^ K1 := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.clog 2 (Nat.ceil (L / c_sep) + 1))]
        push_cast at h1
        have hlt : L / c_sep < (2 : ℝ) ^ K1 := by linarith
        rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
        have : L < (2 : ℝ) ^ K1 * c_sep := (div_lt_iff₀ hc_sep).mp hlt
        linarith
      let S1 : ℕ → Finset (Fin M) := fun k =>
        F1.filter (fun q => L * ((2 : ℝ) ^ (k + 1))⁻¹ < ‖pts q - pts p‖ ∧ ‖pts q - pts p‖ ≤ L * ((2 : ℝ) ^ k)⁻¹)
      have hcov1 : F1 ⊆ (Finset.range K1).biUnion S1 := by
        intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hdist_lo : c_sep ≤ ‖pts q - pts p‖ := hsep q p hq'.2.1
        have hdist_hi : ‖pts q - pts p‖ ≤ L := hq'.2.2
        have hex : ∃ k : ℕ, L * ((2 : ℝ) ^ (k + 1))⁻¹ < ‖pts q - pts p‖ := ⟨K1, by
          have hpow : ((2 : ℝ) ^ (K1 + 1))⁻¹ ≤ ((2 : ℝ) ^ K1)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K1))
          have : L * ((2 : ℝ) ^ (K1 + 1))⁻¹ ≤ L * ((2 : ℝ) ^ K1)⁻¹ := mul_le_mul_of_nonneg_left hpow hL_pos.le
          linarith⟩
        classical
        have hk_lo : L * ((2 : ℝ) ^ (Nat.find hex + 1))⁻¹ < ‖pts q - pts p‖ := Nat.find_spec hex
        have hk_hi : ‖pts q - pts p‖ ≤ L * ((2 : ℝ) ^ (Nat.find hex))⁻¹ := by
          generalize hfind : Nat.find hex = k
          cases k with
          | zero => simpa using hdist_hi
          | succ j =>
            have hmin := Nat.find_min hex (show j < Nat.find hex by rw [hfind]; exact Nat.lt_succ_self j)
            push Not at hmin; exact hmin
        have hk_lt : Nat.find hex < K1 := by
          by_contra hge; push Not at hge
          have hpow : ((2 : ℝ) ^ (Nat.find hex))⁻¹ ≤ ((2 : ℝ) ^ K1)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hge)
          have : L * ((2 : ℝ) ^ (Nat.find hex))⁻¹ ≤ L * ((2 : ℝ) ^ K1)⁻¹ := mul_le_mul_of_nonneg_left hpow hL_pos.le
          linarith
        exact Finset.mem_biUnion.mpr ⟨Nat.find hex, Finset.mem_range.mpr hk_lt,
          Finset.mem_filter.mpr ⟨hq, hk_lo, hk_hi⟩⟩
      have hshell1 : ∀ k ∈ Finset.range K1, ∑ q ∈ S1 k, |g (pts p) (pts q)| ≤
          M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ (d - 1)) * L * ((1 / 2 : ℝ) ^ k) := fun k _ => by
        by_cases hemp : S1 k = ∅
        · rw [hemp, Finset.sum_empty]; positivity
        · obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hq0_mem := Finset.mem_filter.mp hq0
          have hq0_F1 := Finset.mem_filter.mp hq0_mem.1
          have hc_le_r : c_sep ≤ L * ((2 : ℝ) ^ k)⁻¹ := (hsep q0 p hq0_F1.2.1).trans hq0_mem.2.2
          have hcard_k : ((S1 k).card : ℝ) ≤ (3 / c_sep) ^ d * (L * ((2 : ℝ) ^ k)⁻¹) ^ d := by
            have hsub : S1 k ⊆ Finset.univ.filter (fun q => ‖pts q - pts p‖ ≤ L * ((2 : ℝ) ^ k)⁻¹) :=
              fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2.2⟩
            have hc := separated_ball_card_le hc_sep hsep (pts p) (r := L * ((2 : ℝ) ^ k)⁻¹) (by positivity)
            have hle1 : ((S1 k).card : ℝ) ≤
                ((Finset.univ.filter (fun q => ‖pts q - pts p‖ ≤ L * ((2 : ℝ) ^ k)⁻¹)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            have hsc : (2 * (L * ((2 : ℝ) ^ k)⁻¹) + c_sep) / c_sep ≤ (3 / c_sep) * (L * ((2 : ℝ) ^ k)⁻¹) := by
              rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc_sep]; linarith
            calc ((S1 k).card : ℝ)
                ≤ ((2 * (L * ((2 : ℝ) ^ k)⁻¹) + c_sep) / c_sep) ^ d := hle1.trans hc
              _ ≤ ((3 / c_sep) * (L * ((2 : ℝ) ^ k)⁻¹)) ^ d := pow_le_pow_left₀ (by positivity) hsc d
              _ = (3 / c_sep) ^ d * (L * ((2 : ℝ) ^ k)⁻¹) ^ d := mul_pow _ _ _
          have hterm : ∀ q ∈ S1 k, |g (pts p) (pts q)| ≤
              M_0 * (L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-((d : ℝ) - 1)) := fun q hq => by
            have hq1 := Finset.mem_filter.mp hq
            have hqF1 := Finset.mem_filter.mp hq1.1
            have hqS : pts q ∈ S := (Finset.mem_filter.mp hqF1.1).2
            have hne : pts p ≠ pts q := fun h => by
              have := hsep q p hqF1.2.1; rw [h, sub_self, norm_zero] at this; linarith
            refine (hg_bd (pts p) hpS (pts q) hqS hne).trans ?_
            have hexp : Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
            have hrp : ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) ≤ (L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-((d : ℝ) - 1)) := by
              rw [norm_sub_rev]
              exact Real.rpow_le_rpow_of_nonpos (by positivity) hq1.2.1.le (by
                have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
                linarith)
            calc M_0 * ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2))
                ≤ M_0 * (L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-((d : ℝ) - 1)) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hrp hM0) hexp (Real.exp_pos _).le (by positivity)
              _ = M_0 * (L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-((d : ℝ) - 1)) := mul_one _
          calc ∑ q ∈ S1 k, |g (pts p) (pts q)|
              ≤ ∑ _q ∈ S1 k, (M_0 * (L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-((d : ℝ) - 1))) := Finset.sum_le_sum hterm
            _ = ((S1 k).card : ℝ) * (M_0 * (L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-((d : ℝ) - 1))) := by simp
            _ ≤ ((3 / c_sep) ^ d * (L * ((2 : ℝ) ^ k)⁻¹) ^ d) *
                  (M_0 * (L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-((d : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_right hcard_k (by positivity)
            _ = M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ (d - 1)) * L * ((1 / 2 : ℝ) ^ k) := by
                have hrp_eq : (L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-((d : ℝ) - 1)) =
                    ((L * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (d - 1))⁻¹ := by
                  rw [Real.rpow_neg (by positivity), show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
                    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
                rw [hrp_eq, mul_pow, inv_pow, mul_pow, inv_pow, mul_inv, inv_inv]
                have hd_split : d = (d - 1) + 1 := by omega
                have hL_pow : L ^ d = L ^ (d - 1) * L := by conv_lhs => rw [hd_split, pow_succ]
                have h2k1 : ((2 : ℝ) ^ (k + 1)) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ k) ^ (d - 1) := by
                  rw [pow_succ, mul_pow]; ring
                have h2kd : ((2 : ℝ) ^ k) ^ d = ((2 : ℝ) ^ k) ^ (d - 1) * (2 : ℝ) ^ k := by
                  conv_lhs => rw [hd_split, pow_succ]
                rw [hL_pow, h2k1, h2kd, one_div, inv_pow]
                field_simp [hL_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
      have hgeom1 : ∑ k ∈ Finset.range K1, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hdiv : ((1 / 2 : ℝ) ^ K1 - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K1) := by ring
        rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K1]
      have hdisj1 : (Finset.range K1 : Set ℕ).PairwiseDisjoint S1 := fun i _ j _ hij =>
        Finset.disjoint_left.mpr fun q hqi hqj => by
          have hi := (Finset.mem_filter.mp hqi).2
          have hj := (Finset.mem_filter.mp hqj).2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : L * ((2 : ℝ) ^ j)⁻¹ ≤ L * ((2 : ℝ) ^ (i + 1))⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlt)) hL_pos.le
            exact not_lt_of_ge (hj.2.trans hle) hi.1
          · have hle : L * ((2 : ℝ) ^ i)⁻¹ ≤ L * ((2 : ℝ) ^ (j + 1))⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hgt)) hL_pos.le
            exact not_lt_of_ge (hi.2.trans hle) hj.1
      calc ∑ q ∈ F1, |g (pts p) (pts q)|
          ≤ ∑ q ∈ (Finset.range K1).biUnion S1, |g (pts p) (pts q)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov1 fun _ _ _ => abs_nonneg _
        _ = ∑ k ∈ Finset.range K1, ∑ q ∈ S1 k, |g (pts p) (pts q)| :=
            Finset.sum_biUnion hdisj1
        _ ≤ ∑ k ∈ Finset.range K1, (M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ (d - 1)) * L * ((1 / 2 : ℝ) ^ k)) :=
            Finset.sum_le_sum hshell1
        _ = (M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ (d - 1)) * L) * ∑ k ∈ Finset.range K1, ((1 / 2 : ℝ) ^ k) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ (d - 1)) * L) * 2 := mul_le_mul_of_nonneg_left hgeom1 (by positivity)
        _ = M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ d) * L := by
            have h2d : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by
              rw [← pow_succ, show d - 1 + 1 = d by omega]
            calc M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ (d - 1)) * L * 2
                = M_0 * ((3 / c_sep) ^ d * ((2 : ℝ) ^ (d - 1) * 2)) * L := by ring
              _ = M_0 * ((3 / c_sep) ^ d * (2 : ℝ) ^ d) * L := by rw [h2d]
    have hF2_bd : ∑ q ∈ F2, |g (pts p) (pts q)| ≤
        M_0 * (((4 + c_sep) / c_sep) ^ d * (2 * C_ep)) * L := by
      let K2 : ℕ := Nat.clog 2 (Nat.ceil (2 * (d : ℝ) * W / L) + 1) + 1
      have hK2 : 2 * (d : ℝ) * W ≤ L * (2 : ℝ) ^ K2 := by
        have h1 : ((Nat.ceil (2 * (d : ℝ) * W / L) + 1 : ℕ) : ℝ) ≤
            (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 * (d : ℝ) * W / L) + 1) := by
          exact_mod_cast Nat.le_pow_clog (by norm_num) _
        have h2 : 2 * (d : ℝ) * W / L ≤ (Nat.ceil (2 * (d : ℝ) * W / L) : ℝ) := Nat.le_ceil _
        have h3 : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 * (d : ℝ) * W / L) + 1) ≤ (2 : ℝ) ^ K2 :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
        push_cast at h1
        have h4 : 2 * (d : ℝ) * W ≤ (2 : ℝ) ^ K2 * L := (div_le_iff₀ hL_pos).mp (by linarith)
        linarith
      let S2 : ℕ → Finset (Fin M) := fun m =>
        F2.filter (fun q => L * (2 : ℝ) ^ m < ‖pts q - pts p‖ ∧ ‖pts q - pts p‖ ≤ L * (2 : ℝ) ^ (m + 1))
      have hcov2 : F2 ⊆ (Finset.range K2).biUnion S2 := by
        intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hqS : pts q ∈ S := (Finset.mem_filter.mp hq'.1).2
        have hdist_hi : ‖pts q - pts p‖ ≤ 2 * (d : ℝ) * W := by
          have hpB : ‖pts p - boxCenter d z0 W‖ ≤ (d : ℝ) * W := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d z0 hW_pos.le (hS_sub hpS)
          have hqB : ‖pts q - boxCenter d z0 W‖ ≤ (d : ℝ) * W := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d z0 hW_pos.le (hS_sub hqS)
          have htri : ‖pts q - pts p‖ ≤ ‖pts q - boxCenter d z0 W‖ + ‖pts p - boxCenter d z0 W‖ := by
            rw [show pts q - pts p = (pts q - boxCenter d z0 W) - (pts p - boxCenter d z0 W) by abel]
            exact norm_sub_le _ _
          linarith
        have hex : ∃ m : ℕ, ‖pts q - pts p‖ ≤ L * (2 : ℝ) ^ (m + 1) := ⟨K2, by
          have : L * (2 : ℝ) ^ K2 ≤ L * (2 : ℝ) ^ (K2 + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K2)) hL_pos.le
          linarith⟩
        classical
        have hm_hi : ‖pts q - pts p‖ ≤ L * (2 : ℝ) ^ (Nat.find hex + 1) := Nat.find_spec hex
        have hm_lo : L * (2 : ℝ) ^ (Nat.find hex) < ‖pts q - pts p‖ := by
          generalize hfind : Nat.find hex = m
          cases m with
          | zero => simpa using hq'.2.2
          | succ j =>
            have hmin := Nat.find_min hex (show j < Nat.find hex by rw [hfind]; exact Nat.lt_succ_self j)
            push Not at hmin; exact hmin
        have hm_lt : Nat.find hex < K2 := by
          by_contra hge; push Not at hge
          have hpow : L * (2 : ℝ) ^ K2 ≤ L * (2 : ℝ) ^ (Nat.find hex) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hge) hL_pos.le
          linarith
        exact Finset.mem_biUnion.mpr ⟨Nat.find hex, Finset.mem_range.mpr hm_lt,
          Finset.mem_filter.mpr ⟨hq, hm_lo, hm_hi⟩⟩
      have hshell2 : ∀ m ∈ Finset.range K2, ∑ q ∈ S2 m, |g (pts p) (pts q)| ≤
          M_0 * (((4 + c_sep) / c_sep) ^ d * C_ep) * L * ((1 / 2 : ℝ) ^ m) := fun m _ => by
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hcard_m : ((S2 m).card : ℝ) ≤ ((4 + c_sep) / c_sep) ^ d * (L * (2 : ℝ) ^ m) ^ d := by
          have hsub : S2 m ⊆ Finset.univ.filter (fun q => ‖pts q - pts p‖ ≤ L * (2 : ℝ) ^ (m + 1)) :=
            fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2.2⟩
          have hc := separated_ball_card_le hc_sep hsep (pts p) (r := L * (2 : ℝ) ^ (m + 1)) (by positivity)
          have hle1 : ((S2 m).card : ℝ) ≤
              ((Finset.univ.filter (fun q => ‖pts q - pts p‖ ≤ L * (2 : ℝ) ^ (m + 1))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have h1le : 1 ≤ L * (2 : ℝ) ^ m := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith
          have hsc : (2 * (L * (2 : ℝ) ^ (m + 1)) + c_sep) / c_sep ≤
              ((4 + c_sep) / c_sep) * (L * (2 : ℝ) ^ m) := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc_sep, pow_succ]; nlinarith
          calc ((S2 m).card : ℝ)
              ≤ ((2 * (L * (2 : ℝ) ^ (m + 1)) + c_sep) / c_sep) ^ d := hle1.trans hc
            _ ≤ (((4 + c_sep) / c_sep) * (L * (2 : ℝ) ^ m)) ^ d := pow_le_pow_left₀ (by positivity) hsc d
            _ = ((4 + c_sep) / c_sep) ^ d * (L * (2 : ℝ) ^ m) ^ d := mul_pow _ _ _
        have hterm : ∀ q ∈ S2 m, |g (pts p) (pts q)| ≤
            M_0 * (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) := fun q hq => by
          have hq1 := Finset.mem_filter.mp hq
          have hqF2 := Finset.mem_filter.mp hq1.1
          have hqS : pts q ∈ S := (Finset.mem_filter.mp hqF2.1).2
          have hne : pts p ≠ pts q := fun h => by
            have := hsep q p hqF2.2.1; rw [h, sub_self, norm_zero] at this; linarith
          refine (hg_bd (pts p) hpS (pts q) hqS hne).trans ?_
          have hrp : ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) ≤ (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) := by
            rw [norm_sub_rev]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hq1.2.1.le (by
              have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
              linarith)
          have hexp : Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤ Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) := by
            refine Real.exp_le_exp.mpr ?_
            have hsq : (L * (2 : ℝ) ^ m) ^ 2 ≤ ‖pts p - pts q‖ ^ 2 := by
              rw [norm_sub_rev]; exact pow_le_pow_left₀ (by positivity) hq1.2.1.le 2
            rw [mul_pow] at hsq
            rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hc_g (by positivity)]
            nlinarith [hc_g]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrp hM0) hexp (Real.exp_pos _).le (by positivity)
        have h2m_ep : (2 : ℝ) ^ m * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) ≤ C_ep * ((1 / 2 : ℝ) ^ m) := by
          have h3 := hC_ep ((2 : ℝ) ^ m) h2m_pos.le
          have h4 : ((2 : ℝ) ^ m) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 3 :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by norm_num)
          have h5 : ((2 : ℝ) ^ m) ^ 2 * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) ≤ C_ep :=
            (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans h3
          rw [one_div, inv_pow]
          calc (2 : ℝ) ^ m * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)
              = (((2 : ℝ) ^ m) ^ 2 * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) * ((2 : ℝ) ^ m)⁻¹ := by
                  field_simp [h2m_pos.ne']
            _ ≤ C_ep * ((2 : ℝ) ^ m)⁻¹ := mul_le_mul_of_nonneg_right h5 (by positivity)
        have hpow_c : (L * (2 : ℝ) ^ m) ^ d * (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) = L * (2 : ℝ) ^ m := by
          rw [Real.rpow_neg (by positivity), show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
          have hd_pow : (L * (2 : ℝ) ^ m) ^ d = (L * (2 : ℝ) ^ m) ^ (d - 1) * (L * (2 : ℝ) ^ m) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
          rw [hd_pow]
          field_simp [(mul_pos hL_pos h2m_pos).ne']
        calc ∑ q ∈ S2 m, |g (pts p) (pts q)|
            ≤ ∑ _q ∈ S2 m, (M_0 * (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) :=
              Finset.sum_le_sum hterm
          _ = ((S2 m).card : ℝ) * (M_0 * (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) *
                Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) := by simp
          _ ≤ (((4 + c_sep) / c_sep) ^ d * (L * (2 : ℝ) ^ m) ^ d) *
                (M_0 * (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) :=
              mul_le_mul_of_nonneg_right hcard_m (by positivity)
          _ = M_0 * ((4 + c_sep) / c_sep) ^ d *
                ((L * (2 : ℝ) ^ m) ^ d * (L * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1))) *
                Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g) := by ring
          _ = M_0 * ((4 + c_sep) / c_sep) ^ d * L * ((2 : ℝ) ^ m * Real.exp (-((2 : ℝ) ^ m) ^ 2 / c_g)) := by
              rw [hpow_c]; ring
          _ ≤ M_0 * ((4 + c_sep) / c_sep) ^ d * L * (C_ep * ((1 / 2 : ℝ) ^ m)) :=
              mul_le_mul_of_nonneg_left h2m_ep (by positivity)
          _ = M_0 * (((4 + c_sep) / c_sep) ^ d * C_ep) * L * ((1 / 2 : ℝ) ^ m) := by ring
      have hgeom2 : ∑ m ∈ Finset.range K2, ((1 / 2 : ℝ) ^ m) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hdiv : ((1 / 2 : ℝ) ^ K2 - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K2) := by ring
        rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K2]
      have hdisj2 : (Finset.range K2 : Set ℕ).PairwiseDisjoint S2 := fun i _ j _ hij =>
        Finset.disjoint_left.mpr fun q hqi hqj => by
          have hi := (Finset.mem_filter.mp hqi).2
          have hj := (Finset.mem_filter.mp hqj).2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : L * (2 : ℝ) ^ (i + 1) ≤ L * (2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlt) hL_pos.le
            exact not_lt_of_ge (hi.2.trans hle) hj.1
          · have hle : L * (2 : ℝ) ^ (j + 1) ≤ L * (2 : ℝ) ^ i :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hgt) hL_pos.le
            exact not_lt_of_ge (hj.2.trans hle) hi.1
      calc ∑ q ∈ F2, |g (pts p) (pts q)|
          ≤ ∑ q ∈ (Finset.range K2).biUnion S2, |g (pts p) (pts q)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov2 fun _ _ _ => abs_nonneg _
        _ = ∑ m ∈ Finset.range K2, ∑ q ∈ S2 m, |g (pts p) (pts q)| :=
            Finset.sum_biUnion hdisj2
        _ ≤ ∑ m ∈ Finset.range K2, (M_0 * (((4 + c_sep) / c_sep) ^ d * C_ep) * L * ((1 / 2 : ℝ) ^ m)) :=
            Finset.sum_le_sum hshell2
        _ = (M_0 * (((4 + c_sep) / c_sep) ^ d * C_ep) * L) * ∑ m ∈ Finset.range K2, ((1 / 2 : ℝ) ^ m) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (M_0 * (((4 + c_sep) / c_sep) ^ d * C_ep) * L) * 2 := mul_le_mul_of_nonneg_left hgeom2 (by positivity)
        _ = M_0 * (((4 + c_sep) / c_sep) ^ d * (2 * C_ep)) * L := by ring
    rw [hsum_split]; exact (add_le_add hF1_bd hF2_bd).trans_eq (by dsimp [C_disc]; ring)
  have h1 : |∑ p ∈ F, ∑ q ∈ F, if p = q then (0 : ℝ) else g (pts p) (pts q)| ≤
      C_pack * C_disc * M_0 * W ^ d * L := by
    calc |∑ p ∈ F, ∑ q ∈ F, if p = q then (0 : ℝ) else g (pts p) (pts q)|
        ≤ ∑ p ∈ F, |∑ q ∈ F, if p = q then (0 : ℝ) else g (pts p) (pts q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ F, ∑ q ∈ F, (if p = q then (0 : ℝ) else |g (pts p) (pts q)|) := by
          refine Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun q _ => by split_ifs <;> simp
      _ ≤ ∑ _p ∈ F, (M_0 * C_disc * L) := Finset.sum_le_sum hdisc_p
      _ = (F.card : ℝ) * (M_0 * C_disc * L) := by simp
      _ ≤ (C_pack * W ^ d) * (M_0 * C_disc * L) := mul_le_mul_of_nonneg_right hF_card (by positivity)
      _ = C_pack * C_disc * M_0 * W ^ d * L := by ring
  have h2 : |ρ * ∑ p ∈ F, ∫ y in S, g (pts p) y| ≤ ρ * C_pack * C_int * M_0 * W ^ d * L := by
    rw [abs_mul, abs_of_pos hρ]
    calc ρ * |∑ p ∈ F, ∫ y in S, g (pts p) y|
        ≤ ρ * ∑ p ∈ F, |∫ y in S, g (pts p) y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hρ.le
      _ ≤ ρ * ∑ _p ∈ F, (M_0 * C_int * L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => hint_y _ (Finset.mem_filter.mp hp).2) hρ.le
      _ = ρ * ((F.card : ℝ) * (M_0 * C_int * L)) := by simp
      _ ≤ ρ * ((C_pack * W ^ d) * (M_0 * C_int * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF_card (by positivity)) hρ.le
      _ = ρ * C_pack * C_int * M_0 * W ^ d * L := by ring
  have h3 : |ρ * ∑ q ∈ F, ∫ x in S, g x (pts q)| ≤ ρ * C_pack * C_int * M_0 * W ^ d * L := by
    rw [abs_mul, abs_of_pos hρ]
    calc ρ * |∑ q ∈ F, ∫ x in S, g x (pts q)|
        ≤ ρ * ∑ q ∈ F, |∫ x in S, g x (pts q)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hρ.le
      _ ≤ ρ * ∑ _q ∈ F, (M_0 * C_int * L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => hint_x _ (Finset.mem_filter.mp hq).2) hρ.le
      _ = ρ * ((F.card : ℝ) * (M_0 * C_int * L)) := by simp
      _ ≤ ρ * ((C_pack * W ^ d) * (M_0 * C_int * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF_card (by positivity)) hρ.le
      _ = ρ * C_pack * C_int * M_0 * W ^ d * L := by ring
  have h4 : |ρ ^ 2 * ∫ x in S, ∫ y in S, g x y| ≤ ρ ^ 2 * C_int * M_0 * W ^ d * L := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    calc ρ ^ 2 * |∫ x in S, ∫ y in S, g x y|
        ≤ ρ ^ 2 * (M_0 * C_int * W ^ d * L) := mul_le_mul_of_nonneg_left hdbl_bd (sq_nonneg ρ)
      _ = ρ ^ 2 * C_int * M_0 * W ^ d * L := by ring
  unfold bivSignedOffDiag
  change |(∑ p ∈ F, ∑ q ∈ F, if p = q then 0 else g (pts p) (pts q)) -
      ρ * (∑ p ∈ F, ∫ y in S, g (pts p) y) -
      ρ * (∑ q ∈ F, ∫ x in S, g x (pts q)) +
      ρ ^ 2 * ∫ x in S, ∫ y in S, g x y| ≤ C_abs * M_0 * W ^ d * L
  have htri1 := abs_add_le
    ((∑ p ∈ F, ∑ q ∈ F, if p = q then 0 else g (pts p) (pts q)) -
      ρ * (∑ p ∈ F, ∫ y in S, g (pts p) y) -
      ρ * (∑ q ∈ F, ∫ x in S, g x (pts q)))
    (ρ ^ 2 * ∫ x in S, ∫ y in S, g x y)
  have htri2 := abs_sub
    ((∑ p ∈ F, ∑ q ∈ F, if p = q then 0 else g (pts p) (pts q)) -
      ρ * (∑ p ∈ F, ∫ y in S, g (pts p) y))
    (ρ * (∑ q ∈ F, ∫ x in S, g x (pts q)))
  have htri3 := abs_sub
    (∑ p ∈ F, ∑ q ∈ F, if p = q then 0 else g (pts p) (pts q))
    (ρ * (∑ p ∈ F, ∫ y in S, g (pts p) y))
  dsimp [C_abs]; linarith

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
