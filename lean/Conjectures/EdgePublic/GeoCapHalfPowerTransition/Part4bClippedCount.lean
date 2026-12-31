import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedAux

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

/-- Clipped smooth count on an ellipsoid cut `E = eaChart '' {u | ‖u‖ ≤ W ∧ ∀ k, ‖A k u‖ ≤ W}` (§S3). -/
private lemma ellipsoidCut_mid_bound {d N m_ord K : ℕ} (hd : 2 ≤ d)
    {s p c_sep C_cov C_sc : ℝ} (hp_hi : p < 1)
    {x : Fin N → S d} (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (A : Fin K → (Ed d ≃L[ℝ] Ed d))
    (hAext_det : ∀ q : Fin (K + 1), |LinearMap.det (extEllipsoids A q).toLinearMap| = 1)
    (hAext_bil : ∀ q : Fin (K + 1), ∀ u : Ed d,
      (1 / 2) * ‖u‖ ≤ ‖extEllipsoids A q u‖ ∧ ‖extEllipsoids A q u‖ ≤ 2 * ‖u‖)
    {C_pou C_ell C_H C_dy : ℝ} (hC_pou : 1 ≤ C_pou) (hC_ell : 0 < C_ell)
    (hC_H_ge : 1 ≤ C_H) (hC_dy : 0 < C_dy)
    (hpou : ∀ (E : Set (S d)) (R r : ℝ), 0 < R → 0 < r → r ≤ 2 →
      ∃ A_n : Finset (S d), ∃ ζ : S d → Amb d → ℝ,
        (∀ a ∈ A_n, a ∈ E) ∧
        (∀ a ∈ A_n, ∀ b ∈ A_n, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖) ∧
        (∀ a : S d, ContDiff ℝ ∞ (ζ a)) ∧
        (∀ a : S d, ∀ y : Amb d, 2 * (r * R) < ‖y - R • (a : Amb d)‖ → ζ a y = 0) ∧
        (∀ a : S d, ∀ y : Amb d, 0 ≤ ζ a y ∧ ζ a y ≤ 1) ∧
        (∀ y ∈ E, ∑ a ∈ A_n, ζ a (R • (y : Amb d)) = 1) ∧
        (∀ a ∈ A_n, ∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (ζ a) y‖ ≤ C_pou * (r * R) ^ (-(j : ℝ))))
    (hell : ∀ (B_e : Ed d ≃L[ℝ] Ed d), |LinearMap.det B_e.toLinearMap| = 1 →
      (∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖B_e u‖ ∧ ‖B_e u‖ ≤ 2 * ‖u‖) →
      ∀ (u0 : Ed d) (W' t' r' K_w : ℝ) (F : Finset (Ed d)),
        0 < W' → 0 < t' → 0 < r' → r' ≤ t' → 0 ≤ K_w →
        (∀ u ∈ F, ‖u - u0‖ ≤ t' ∧ |‖B_e u‖ ^ 2 - W' ^ 2| ≤ K_w * W' * r') →
        (∀ a ∈ F, ∀ b ∈ F, a ≠ b → r' ≤ ‖a - b‖) →
        (F.card : ℝ) ≤ C_ell * (1 + K_w) * (t' / r') ^ (d - 1))
    (hdy : ∀ L' : ℕ, ∑ k ∈ Finset.range L', ((2 : ℝ) ^ k) ^ (1 - p) ≤ C_dy * ((2 : ℝ) ^ L') ^ (1 - p))
    (hC_sc : 0 < C_sc)
    {x₀ : Amb d} {t B : ℝ} {ψ : Amb d → ℝ}
    (ht1 : 1 ≤ t) (ht4W : t ≤ 4 * W) (hB : 0 ≤ B)
    (hψ_cd : ContDiff ℝ (m_ord : ℕ) ψ)
    (hψ_supp : ∀ y : Amb d, t < ‖y - x₀‖ → ψ y = 0)
    (hψ_bd : ∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j ψ y‖ ≤ B * t ^ (-(j : ℝ)))
    (hfar : ‖x₀ - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ t + 2 * W)
    (L : ℕ) (hrL_le_2t : (2 : ℝ) ^ L ≤ 2 * t)
    (H : ℝ → Amb d → ℝ)
    (hH_props : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W →
      ContDiff ℝ (m_ord : ℕ) (H r) ∧
      (∀ y : Amb d, 0 ≤ H r y ∧ H r y ≤ 1) ∧
      (∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (H r) y‖ ≤ C_H * r ^ (-(j : ℝ))))
    (hmem_E_iff : ∀ y : S d, ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ < Part4aEqualAreaAndDiv.c_ea' d * ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) →
      (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) ∈ ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A ↔
        ∀ q : Fin (K + 1), ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)))‖ ≤ W))
    (hH_zero_outside_E : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W → ∀ y : S d,
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 10 * W →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) ∉ ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A →
      H r (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)) = 0)
    (hH_one_deep : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W → ∀ y : S d,
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 10 * W →
      (∀ q : Fin (K + 1),
        ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)))‖ ^ 2 ≤ W ^ 2 - W * r) →
      H r (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)) = 1) :
    let gMid : ℕ → Amb d → ℝ := fun k y => (H ((2 : ℝ) ^ k) y - H ((2 : ℝ) ^ (k + 1)) y) * ψ y
    let C_mid_card : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + 4 : ℝ) * (8 : ℝ) ^ (d - 1)
    let C_mid_term : ℝ := C_sc * ((2 ^ m_ord : ℝ) * C_pou * ((2 ^ m_ord : ℝ) * (2 * C_H)) * (2 ^ m_ord : ℝ)) *
      (2 : ℝ) ^ ((d : ℝ) - p)
    let C_mid : ℝ := C_mid_card * C_mid_term * C_dy * (2 : ℝ) ^ (1 - p)
    |∑ k ∈ Finset.range L, nuEval d N x (gMid k)| ≤ C_mid * B * t ^ ((d : ℝ) - p) := by
  intro gMid C_mid_card C_mid_term C_mid
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  set E : Set (Amb d) := ellipsoidCut d z U R W K A
  set rL : ℝ := (2 : ℝ) ^ L
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have ht_pos : 0 < t := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith
  have hrL8W : rL ≤ 8 * W := by linarith
  have hCpou_pos : 0 < C_pou := by linarith
  have hterm : ∀ k ∈ Finset.range L,
      |nuEval d N x (gMid k)| ≤
        C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - p) := by
    intro k hk
    have hkL : k < L := Finset.mem_range.mp hk
    set rk : ℝ := (2 : ℝ) ^ k
    have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
    have hrk_pos : 0 < rk := by linarith
    have h2rk_le_rL : 2 * rk ≤ rL := by
      have : (2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
      rw [this]; exact pow_le_pow_right₀ (by norm_num) hkL
    have hrk_le_t : rk ≤ t := by linarith
    have h2rk_le_8W : 2 * rk ≤ 8 * W := by linarith
    have hHr := hH_props rk hrk1 (by linarith)
    have hH2r := hH_props (2 * rk) (by linarith) h2rk_le_8W
    have hdiff_cd : ContDiff ℝ (m_ord : ℕ) (fun y => H rk y - H (2 * rk) y) := hHr.1.sub hH2r.1
    have hdiff_bd : ∀ j ≤ m_ord, ∀ y : Amb d,
        ‖iteratedFDeriv ℝ j (fun y' => H rk y' - H (2 * rk) y') y‖ ≤ (2 * C_H) * rk ^ (-(j : ℝ)) := by
      intro j hj y
      have hsub := congr_fun (iteratedFDeriv_sub (hHr.1.of_le (by exact_mod_cast hj))
        (hH2r.1.of_le (by exact_mod_cast hj))) y
      change ‖iteratedFDeriv ℝ j (H rk - H (2 * rk)) y‖ ≤ _
      rw [hsub, Pi.sub_apply]
      have h1 := hHr.2.2 j hj y
      have h2 := (hH2r.2.2 j hj y).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hrk_pos (by linarith) (by simp)) (by positivity))
      calc ‖iteratedFDeriv ℝ j (H rk) y - iteratedFDeriv ℝ j (H (2 * rk)) y‖
          ≤ ‖iteratedFDeriv ℝ j (H rk) y‖ + ‖iteratedFDeriv ℝ j (H (2 * rk)) y‖ := norm_sub_le _ _
        _ ≤ C_H * rk ^ (-(j : ℝ)) + C_H * rk ^ (-(j : ℝ)) := add_le_add h1 h2
        _ = (2 * C_H) * rk ^ (-(j : ℝ)) := by ring
    have hgMid_eq : gMid k = fun y => (H rk y - H (2 * rk) y) * ψ y := by
      ext y; dsimp only [gMid, rk]; rw [pow_succ']
    have hgMid_cd : ContDiff ℝ (m_ord : ℕ) (gMid k) := by rw [hgMid_eq]; exact hdiff_cd.mul hψ_cd
    have hgMid_bd : ∀ j ≤ m_ord, ∀ y : Amb d,
        ‖iteratedFDeriv ℝ j (gMid k) y‖ ≤ ((2 ^ m_ord : ℝ) * (2 * C_H) * B) * rk ^ (-(j : ℝ)) := by
      intro j hj y
      rw [hgMid_eq]
      exact norm_iteratedFDeriv_mul_rescaled hrk_pos (by positivity) hB hdiff_cd hψ_cd hdiff_bd
        (fun i hi y' => (hψ_bd i hi y').trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hrk_pos hrk_le_t (by simp)) hB))
        hj y
    set Ek : Set (S d) := {y : S d | gMid k (R • (y : Amb d)) ≠ 0}
    by_cases hEk_empty : Ek = ∅
    · have h0 : nuEval d N x (gMid k) = 0 := by
        have hall0 : ∀ y : S d, gMid k (R • (y : Amb d)) = 0 := fun y => by
          by_contra hne
          have : y ∈ Ek := hne
          rw [hEk_empty] at this; exact this
        change (∑ i : Fin N, gMid k (R • (x i : Amb d))) -
            (N : ℝ) * ∫ y : S d, gMid k (R • (y : Amb d)) ∂(sigma d) = 0
        simp [hall0]
      rw [h0, abs_zero]; positivity
    · obtain ⟨yc, hyc⟩ := Set.nonempty_iff_ne_empty.mpr hEk_empty
      -- Every `y ∈ Ek` satisfies `R • y ∈ E`, `‖R • y - x₀‖ ≤ t`, and lies in a `2 * W * rk` shell of some `extEllipsoids A q`
      have hEk_char : ∀ y ∈ Ek,
          ‖R • (y : Amb d) - x₀‖ ≤ t ∧
          ‖R • (y : Amb d) - R • z‖ ≤ 10 * W ∧
          R • (y : Amb d) ∈ E ∧
          ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d))‖ ≤ W ∧
          ∃ q : Fin (K + 1),
            |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 - W ^ 2| ≤
              2 * W * rk := by
        intro y hy
        have hy_supp : ‖R • (y : Amb d) - x₀‖ ≤ t := by
          by_contra hgt; push Not at hgt
          exact hy (by simp [gMid, hψ_supp _ hgt])
        have hy10 : ‖R • (y : Amb d) - R • z‖ ≤ 10 * W := by
          have htri := norm_sub_le (R • (y : Amb d) - x₀) (R • z - x₀)
          have hsub : R • (y : Amb d) - x₀ - (R • z - x₀) = R • (y : Amb d) - R • z := by abel
          rw [hsub, norm_sub_rev (R • z) x₀] at htri; linarith
        have hyE : R • (y : Amb d) ∈ E := by
          by_contra hnotE
          have h1 : H rk (R • (y : Amb d)) = 0 := hH_zero_outside_E rk hrk1 (by linarith) y hy10 hnotE
          have h2 : H (2 * rk) (R • (y : Amb d)) = 0 := hH_zero_outside_E (2 * rk) (by linarith) h2rk_le_8W y hy10 hnotE
          exact hy (by rw [hgMid_eq]; dsimp only; rw [h1, h2, sub_self, zero_mul])
        have hy_c : ‖R • (y : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by nlinarith
        have hall : ∀ q : Fin (K + 1),
            ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ≤ W :=
          (hmem_E_iff y hy_c).mp hyE
        have huW : ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d))‖ ≤ W := by
          simpa [extEllipsoids] using hall 0
        refine ⟨hy_supp, hy10, hyE, huW, ?_⟩
        by_contra hno
        push Not at hno
        have hdeep2 : ∀ q : Fin (K + 1),
            ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 ≤
              W ^ 2 - W * (2 * rk) := fun q => by
          have hleW : ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 ≤ W ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hall q) 2
          have hgt := hno q
          rw [abs_of_nonpos (by linarith)] at hgt
          linarith
        have hdeep1 : ∀ q : Fin (K + 1),
            ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 ≤
              W ^ 2 - W * rk := fun q => by nlinarith [hdeep2 q]
        have h1 : H rk (R • (y : Amb d)) = 1 := hH_one_deep rk hrk1 (by linarith) y hy10 hdeep1
        have h2 : H (2 * rk) (R • (y : Amb d)) = 1 := hH_one_deep (2 * rk) (by linarith) h2rk_le_8W y hy10 hdeep2
        exact hy (by rw [hgMid_eq]; dsimp only; rw [h1, h2, sub_self, zero_mul])
      have hrR_le2 : rk / R ≤ 2 := by
        rw [div_le_iff₀ hR_pos]; nlinarith
      obtain ⟨A_net, ζ, hA_mem, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
        hpou Ek R (rk / R) hR_pos (div_pos hrk_pos hR_pos) hrR_le2
      have hrR_mul : (rk / R) * R = rk := div_mul_cancel₀ rk hR_pos.ne'
      -- Decompose `nuEval (gMid k) = ∑ a ∈ A_net, nuEval (ζ a * gMid k)`
      have hdecomp : nuEval d N x (gMid k) =
          ∑ a ∈ A_net, nuEval d N x (fun y => ζ a y * gMid k y) := by
        have hpt : ∀ y : S d, gMid k (R • (y : Amb d)) =
            ∑ a ∈ A_net, ζ a (R • (y : Amb d)) * gMid k (R • (y : Amb d)) := fun y => by
          by_cases hy : y ∈ Ek
          · rw [← Finset.sum_mul, hζ_sum y hy, one_mul]
          · have h0 : gMid k (R • (y : Amb d)) = 0 := by simpa [Ek] using hy
            simp [h0]
        have hcd_term : ∀ a ∈ A_net, Integrable (fun y : S d => ζ a (R • (y : Amb d)) * gMid k (R • (y : Amb d))) (sigma d) :=
          fun a _ => (((hζ_cd a).of_le (by simp) |>.mul hgMid_cd).continuous.comp
            (continuous_subtype_val.const_smul R)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        unfold nuEval
        have hs1 : (∑ i : Fin N, gMid k (R • (x i : Amb d))) =
            ∑ a ∈ A_net, ∑ i : Fin N, ζ a (R • (x i : Amb d)) * gMid k (R • (x i : Amb d)) := by
          rw [Finset.sum_congr rfl fun i _ => hpt (x i), Finset.sum_comm]
        have hi1 : ∫ y : S d, gMid k (R • (y : Amb d)) ∂(sigma d) =
            ∑ a ∈ A_net, ∫ y : S d, ζ a (R • (y : Amb d)) * gMid k (R • (y : Amb d)) ∂(sigma d) := by
          rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ hcd_term]
        change (∑ i : Fin N, gMid k (R • (x i : Amb d))) - (N : ℝ) * ∫ y : S d, gMid k (R • (y : Amb d)) ∂(sigma d) =
          ∑ a ∈ A_net, ((∑ i : Fin N, ζ a (R • (x i : Amb d)) * gMid k (R • (x i : Amb d))) -
            (N : ℝ) * ∫ y : S d, ζ a (R • (y : Amb d)) * gMid k (R • (y : Amb d)) ∂(sigma d))
        rw [hs1, hi1, Finset.sum_sub_distrib, Finset.mul_sum]
      -- Bound each term `|nuEval (ζ a * gMid k)|`
      have heach : ∀ a ∈ A_net,
          |nuEval d N x (fun y => ζ a y * gMid k y)| ≤ C_mid_term * B * rk ^ ((d : ℝ) - p) := by
        intro a ha
        have hRa_norm : ‖R • (a : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
            show ‖(a : Amb d)‖ = 1 by simp, mul_one]
        have hprod_bd : ∀ j ≤ m_ord, ∀ y : Amb d,
            ‖iteratedFDeriv ℝ j (fun y' => ζ a y' * gMid k y') y‖ ≤
              ((2 ^ m_ord : ℝ) * C_pou * ((2 ^ m_ord : ℝ) * (2 * C_H) * B) * (2 ^ m_ord : ℝ)) *
                (2 * rk) ^ (-(j : ℝ)) := by
          intro j hj y
          have hCpou_nn : 0 ≤ C_pou := by linarith
          have hm := norm_iteratedFDeriv_mul_rescaled hrk_pos hCpou_nn (by positivity)
            ((hζ_cd a).of_le (by simp)) hgMid_cd
            (fun i hi y' => by simpa [hrR_mul] using hζ_bd a ha i hi y')
            hgMid_bd hj y
          refine hm.trans ?_
          have h2r : rk ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (2 * rk) ^ (-(j : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) hrk_pos.le, ← mul_assoc,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
          have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ m_ord : ℝ) := by
            rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
          rw [h2r]
          calc (2 ^ m_ord : ℝ) * C_pou * ((2 ^ m_ord : ℝ) * (2 * C_H) * B) *
                ((2 : ℝ) ^ (j : ℝ) * (2 * rk) ^ (-(j : ℝ)))
              = ((2 ^ m_ord : ℝ) * C_pou * ((2 ^ m_ord : ℝ) * (2 * C_H) * B) * (2 : ℝ) ^ (j : ℝ)) *
                (2 * rk) ^ (-(j : ℝ)) := by ring
            _ ≤ ((2 ^ m_ord : ℝ) * C_pou * ((2 ^ m_ord : ℝ) * (2 * C_H) * B) * (2 ^ m_ord : ℝ)) *
                (2 * rk) ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2j (by positivity)) (by positivity)
        have hc := hcfg.hcount (R • (a : Amb d)) (2 * rk)
          ((2 ^ m_ord : ℝ) * C_pou * ((2 ^ m_ord : ℝ) * (2 * C_H) * B) * (2 ^ m_ord : ℝ))
          (fun y => ζ a y * gMid k y) hRa_norm (by linarith) (by nlinarith) (by positivity)
          (((hζ_cd a).of_le (by simp)).mul hgMid_cd)
          (fun y hy => by
            have hy' : 2 * ((rk / R) * R) < ‖y - R • (a : Amb d)‖ := by rwa [hrR_mul]
            simp [hζ_supp a y hy'])
          hprod_bd
        refine hc.trans_eq ?_
        rw [Real.mul_rpow (by norm_num) hrk_pos.le]; ring
      -- Bound `A_net.card` via `ellipsoid_shell_packing_le`
      set uc : Ed d := Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (yc : Amb d))
      have huc_cb : uc ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (hEk_char yc hyc).2.2.2.1 hW_le_cea
      have huc_eq : Part4aEqualAreaAndDiv.eaChart d z U R uc = R • (yc : Amb d) := by
        have hy_norm : ‖R • (yc : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
            show ‖(yc : Amb d)‖ = 1 by simp, mul_one]
        exact (Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy_norm
          (by nlinarith [(hEk_char yc hyc).2.1])).1
      have hcard_net : (A_net.card : ℝ) ≤ C_mid_card * (t / rk) ^ (d - 1) := by
        let uOf : S d → Ed d := fun a => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (a : Amb d))
        have hA_sub_u : ∀ a ∈ A_net,
            uOf a ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
            Part4aEqualAreaAndDiv.eaChart d z U R (uOf a) = R • (a : Amb d) ∧
            ‖uOf a - uc‖ ≤ 4 * t := by
          intro a ha
          have haE := hEk_char a (hA_mem a ha)
          have ha_cb : uOf a ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
            simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans haE.2.2.2.1 hW_le_cea
          have ha_norm : ‖R • (a : Amb d)‖ = R := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
              show ‖(a : Amb d)‖ = 1 by simp, mul_one]
          have ha_eq := (Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos ha_norm
            (by nlinarith [haE.2.1])).1
          have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos ha_cb huc_cb).1
          rw [ha_eq, huc_eq] at hbil
          have hdist : ‖R • (a : Amb d) - R • (yc : Amb d)‖ ≤ 2 * t := by
            have htri := norm_sub_le (R • (a : Amb d) - x₀) (R • (yc : Amb d) - x₀)
            have hsub : R • (a : Amb d) - x₀ - (R • (yc : Amb d) - x₀) =
                R • (a : Amb d) - R • (yc : Amb d) := by abel
            rw [hsub] at htri
            linarith [haE.1, (hEk_char yc hyc).1]
          exact ⟨ha_cb, ha_eq, by linarith⟩
        have hA_inj : Set.InjOn uOf (A_net : Set (S d)) := by
          intro a ha b hb hab
          have ha_eq := (hA_sub_u a ha).2.1
          have hb_eq := (hA_sub_u b hb).2.1
          have hsm : R • (a : Amb d) = R • (b : Amb d) := by rw [← ha_eq, ← hb_eq, hab]
          exact Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' hsm)
        have hA_usep : ∀ a ∈ A_net, ∀ b ∈ A_net, a ≠ b → rk / 2 ≤ ‖uOf a - uOf b‖ := by
          intro a ha b hb hab
          have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos
            (hA_sub_u a ha).1 (hA_sub_u b hb).1).2
          rw [(hA_sub_u a ha).2.1, (hA_sub_u b hb).2.1, ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_pos hR_pos] at hbil
          have hs := mul_le_mul_of_nonneg_left (hA_sep a ha b hb hab) hR_pos.le
          rw [mul_div_cancel₀ _ hR_pos.ne'] at hs
          linarith
        have hcov_q : A_net ⊆ Finset.univ.biUnion (fun q : Fin (K + 1) =>
            A_net.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 2 * W * rk)) := by
          intro a ha
          obtain ⟨q, hq⟩ := (hEk_char a (hA_mem a ha)).2.2.2.2
          exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨ha, hq⟩⟩
        have hcard_le : (A_net.card : ℝ) ≤ ∑ q : Fin (K + 1),
            ((A_net.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 2 * W * rk)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov_q).trans Finset.card_biUnion_le
        refine hcard_le.trans ?_
        have hq_bd : ∀ q : Fin (K + 1),
            ((A_net.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 2 * W * rk)).card : ℝ) ≤
              C_ell * (1 + 4 : ℝ) * ((4 * t) / (rk / 2)) ^ (d - 1) := by
          intro q
          set Aq := A_net.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 2 * W * rk)
          set Fq : Finset (Ed d) := Aq.image uOf
          have hcard_eq : Aq.card = Fq.card :=
            (Finset.card_image_of_injOn (hA_inj.mono (by intro a ha; exact (Finset.mem_filter.mp ha).1))).symm
          rw [hcard_eq]
          refine hell (extEllipsoids A q) (hAext_det q) (hAext_bil q) uc W (4 * t) (rk / 2) 4 Fq
            hW_pos (by positivity) (by positivity) (by linarith) (by norm_num) ?_ ?_
          · intro u hu
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            have ha' := Finset.mem_filter.mp ha
            exact ⟨(hA_sub_u a ha'.1).2.2, by linarith [ha'.2]⟩
          · intro u hu v hv huv
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
            exact hA_usep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
              (fun hab => huv (congr_arg uOf hab))
        calc ∑ q : Fin (K + 1),
              ((A_net.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 2 * W * rk)).card : ℝ)
            ≤ ∑ _q : Fin (K + 1), (C_ell * (1 + 4 : ℝ) * ((4 * t) / (rk / 2)) ^ (d - 1)) :=
              Finset.sum_le_sum fun q _ => hq_bd q
          _ = ((K + 1 : ℕ) : ℝ) * (C_ell * (1 + 4 : ℝ) * ((4 * t) / (rk / 2)) ^ (d - 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = C_mid_card * (t / rk) ^ (d - 1) := by
              have hdiv : (4 * t) / (rk / 2) = 8 * (t / rk) := by field_simp [hrk_pos.ne']; ring
              rw [hdiv, mul_pow]; ring
      -- Combine `hdecomp`, `heach`, `hcard_net`
      rw [hdecomp]
      calc |∑ a ∈ A_net, nuEval d N x (fun y => ζ a y * gMid k y)|
          ≤ ∑ a ∈ A_net, |nuEval d N x (fun y => ζ a y * gMid k y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ A_net, (C_mid_term * B * rk ^ ((d : ℝ) - p)) := Finset.sum_le_sum heach
        _ = (A_net.card : ℝ) * (C_mid_term * B * rk ^ ((d : ℝ) - p)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_mid_card * (t / rk) ^ (d - 1)) * (C_mid_term * B * rk ^ ((d : ℝ) - p)) :=
            mul_le_mul_of_nonneg_right hcard_net (by positivity)
        _ = C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1) * rk ^ (1 - p) := by
            have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [← Real.rpow_natCast (t / rk) (d - 1), hd1, Real.div_rpow ht_pos.le hrk_pos.le,
              div_eq_mul_inv]
            have hrk_comb : (rk ^ ((d : ℝ) - 1))⁻¹ * rk ^ ((d : ℝ) - p) = rk ^ (1 - p) := by
              rw [← Real.rpow_neg hrk_pos.le, ← Real.rpow_add hrk_pos]
              congr 1; ring
            calc C_mid_card * (t ^ ((d : ℝ) - 1) * (rk ^ ((d : ℝ) - 1))⁻¹) *
                  (C_mid_term * B * rk ^ ((d : ℝ) - p))
                = C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1) *
                  ((rk ^ ((d : ℝ) - 1))⁻¹ * rk ^ ((d : ℝ) - p)) := by ring
              _ = C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1) * rk ^ (1 - p) := by rw [hrk_comb]
  calc |∑ k ∈ Finset.range L, nuEval d N x (gMid k)|
      ≤ ∑ k ∈ Finset.range L, |nuEval d N x (gMid k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range L, (C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - p)) :=
        Finset.sum_le_sum hterm
    _ = (C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1)) *
          ∑ k ∈ Finset.range L, ((2 : ℝ) ^ k) ^ (1 - p) := by rw [← Finset.mul_sum]
    _ ≤ (C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1)) * (C_dy * ((2 : ℝ) ^ L) ^ (1 - p)) :=
        mul_le_mul_of_nonneg_left (hdy L) (by positivity)
    _ ≤ (C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1)) * (C_dy * (2 * t) ^ (1 - p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hrL_le_2t (by linarith)) hC_dy.le) (by positivity)
    _ = C_mid * B * t ^ ((d : ℝ) - p) := by
        rw [Real.mul_rpow (by norm_num) ht_pos.le]
        have ht_comb : t ^ ((d : ℝ) - 1) * t ^ (1 - p) = t ^ ((d : ℝ) - p) := by
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        calc C_mid_card * C_mid_term * B * t ^ ((d : ℝ) - 1) * (C_dy * ((2 : ℝ) ^ (1 - p) * t ^ (1 - p)))
            = C_mid_card * C_mid_term * C_dy * (2 : ℝ) ^ (1 - p) * B * (t ^ ((d : ℝ) - 1) * t ^ (1 - p)) := by ring
          _ = C_mid * B * t ^ ((d : ℝ) - p) := by rw [ht_comb]

private lemma ellipsoidCut_fine_bound {d N m_ord K : ℕ} (hd : 2 ≤ d)
    {s p c_sep C_cov C_sc : ℝ} (hp_hi : p < 1) (hc_sep : 0 < c_sep)
    {x : Fin N → S d} (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (A : Fin K → (Ed d ≃L[ℝ] Ed d))
    (hAext_det : ∀ q : Fin (K + 1), |LinearMap.det (extEllipsoids A q).toLinearMap| = 1)
    (hAext_bil : ∀ q : Fin (K + 1), ∀ u : Ed d,
      (1 / 2) * ‖u‖ ≤ ‖extEllipsoids A q u‖ ∧ ‖extEllipsoids A q u‖ ≤ 2 * ‖u‖)
    {C_ell C_ann C_H : ℝ} (hC_ell : 0 < C_ell) (hC_ann : 0 < C_ann) (_hC_H_ge : 1 ≤ C_H)
    (hell : ∀ (B_e : Ed d ≃L[ℝ] Ed d), |LinearMap.det B_e.toLinearMap| = 1 →
      (∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖B_e u‖ ∧ ‖B_e u‖ ≤ 2 * ‖u‖) →
      ∀ (u0 : Ed d) (W' t' r' K_w : ℝ) (F : Finset (Ed d)),
        0 < W' → 0 < t' → 0 < r' → r' ≤ t' → 0 ≤ K_w →
        (∀ u ∈ F, ‖u - u0‖ ≤ t' ∧ |‖B_e u‖ ^ 2 - W' ^ 2| ≤ K_w * W' * r') →
        (∀ a ∈ F, ∀ b ∈ F, a ≠ b → r' ≤ ‖a - b‖) →
        (F.card : ℝ) ≤ C_ell * (1 + K_w) * (t' / r') ^ (d - 1))
    (hann : ∀ (v0 : Ed d) (W' t' r' : ℝ),
      0 < W' → 0 < t' → 0 < r' → r' ≤ t' →
      volume.real {v : Ed d | ‖v - v0‖ ≤ t' ∧ W' - r' ≤ ‖v‖ ∧ ‖v‖ ≤ W' + r'} ≤ C_ann * t' ^ (d - 1) * r')
    {x₀ : Amb d} {t B : ℝ} {ψ : Amb d → ℝ}
    (ht1 : 1 ≤ t) (ht4W : t ≤ 4 * W) (hB : 0 ≤ B)
    (hψ_supp : ∀ y : Amb d, t < ‖y - x₀‖ → ψ y = 0)
    (hψ_bd : ∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j ψ y‖ ≤ B * t ^ (-(j : ℝ)))
    (hfar : ‖x₀ - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ t + 2 * W)
    (H : ℝ → Amb d → ℝ)
    (hH_props : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W →
      ContDiff ℝ (m_ord : ℕ) (H r) ∧
      (∀ y : Amb d, 0 ≤ H r y ∧ H r y ≤ 1) ∧
      (∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (H r) y‖ ≤ C_H * r ^ (-(j : ℝ))))
    (hmem_E_iff : ∀ y : S d, ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ < Part4aEqualAreaAndDiv.c_ea' d * ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) →
      (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) ∈ ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A ↔
        ∀ q : Fin (K + 1), ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)))‖ ≤ W))
    (hH_zero_outside_E : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W → ∀ y : S d,
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 10 * W →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) ∉ ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A →
      H r (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)) = 0)
    (hH_one_deep : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W → ∀ y : S d,
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 10 * W →
      (∀ q : Fin (K + 1),
        ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)))‖ ^ 2 ≤ W ^ 2 - W * r) →
      H r (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)) = 1) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let E : Set (Amb d) := ellipsoidCut d z U R W K A
    let gFine : Amb d → ℝ := fun y => ((if y ∈ E then (1 : ℝ) else 0) - H 1 y) * ψ y
    let r0 : ℝ := min (c_sep / 2) 1
    let C_disc : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + 1 / r0) * (4 / r0) ^ (d - 1)
    let C_cont : ℝ := (sphereArea d)⁻¹ * ((K + 1 : ℕ) : ℝ) * C_ann * (8 : ℝ) ^ (d - 1)
    |nuEval d N x gFine| ≤ (C_disc + C_cont) * B * t ^ ((d : ℝ) - p) := by
  intro R E gFine r0 C_disc C_cont
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have ht_pos : 0 < t := by linarith
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith
  set Sbad : Set (S d) := {y : S d | gFine (R • (y : Amb d)) ≠ 0}
  by_cases hSbad_empty : Sbad = ∅
  · have h0 : nuEval d N x gFine = 0 := by
      have hall0 : ∀ y : S d, gFine (R • (y : Amb d)) = 0 := fun y => by
        by_contra hne
        have : y ∈ Sbad := hne
        rw [hSbad_empty] at this; exact this
      change (∑ i : Fin N, gFine (R • (x i : Amb d))) - (N : ℝ) * ∫ y : S d, gFine (R • (y : Amb d)) ∂(sigma d) = 0; simp [hall0]
    rw [h0, abs_zero]; have := sphereArea_pos d; positivity
  · obtain ⟨yc, hyc⟩ := Set.nonempty_iff_ne_empty.mpr hSbad_empty
    have hSbad_char : ∀ y ∈ Sbad,
        ‖R • (y : Amb d) - x₀‖ ≤ t ∧
        ‖R • (y : Amb d) - R • z‖ ≤ 10 * W ∧
        R • (y : Amb d) ∈ E ∧
        ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d))‖ ≤ W ∧
        ∃ q : Fin (K + 1),
          |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 - W ^ 2| ≤ W := by
      intro y hy
      have hy_supp : ‖R • (y : Amb d) - x₀‖ ≤ t := by
        by_contra hgt; push Not at hgt
        exact hy (by simp [gFine, hψ_supp _ hgt])
      have hy10 : ‖R • (y : Amb d) - R • z‖ ≤ 10 * W := by
        have htri := norm_sub_le (R • (y : Amb d) - x₀) (R • z - x₀)
        have hsub : R • (y : Amb d) - x₀ - (R • z - x₀) = R • (y : Amb d) - R • z := by abel
        rw [hsub, norm_sub_rev (R • z) x₀] at htri; linarith
      have hyE : R • (y : Amb d) ∈ E := by
        by_contra hnotE
        have h1 : H 1 (R • (y : Amb d)) = 0 := hH_zero_outside_E 1 le_rfl (by linarith) y hy10 hnotE
        exact hy (by simp only [gFine, hnotE, ite_false, h1, sub_self, zero_mul])
      have hy_c : ‖R • (y : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by nlinarith
      have hall : ∀ q : Fin (K + 1),
          ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ≤ W :=
        (hmem_E_iff y hy_c).mp hyE
      have huW : ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d))‖ ≤ W := by
        simpa [extEllipsoids] using hall 0
      refine ⟨hy_supp, hy10, hyE, huW, ?_⟩
      by_contra hno
      push Not at hno
      have hdeep : ∀ q : Fin (K + 1),
          ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 ≤
            W ^ 2 - W * 1 := fun q => by
        have hleW : ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 ≤ W ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hall q) 2
        have hgt := hno q
        rw [abs_of_nonpos (by linarith)] at hgt; linarith
      have h1 : H 1 (R • (y : Amb d)) = 1 := hH_one_deep 1 le_rfl (by linarith) y hy10 hdeep
      exact hy (by simp only [gFine, hyE, ite_true, h1, sub_self, zero_mul])
    have hgFine_le_B : ∀ y : S d, |gFine (R • (y : Amb d))| ≤ B := fun y => by
      dsimp only [gFine]
      rw [abs_mul]
      have hH01 := (hH_props 1 le_rfl (by linarith)).2.1 (R • (y : Amb d))
      have h1 : |(if R • (y : Amb d) ∈ E then (1 : ℝ) else 0) - H 1 (R • (y : Amb d))| ≤ 1 := by
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      have h2 : |ψ (R • (y : Amb d))| ≤ B := by
        have := hψ_bd 0 (Nat.zero_le _) (R • (y : Amb d))
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
      calc |(if R • (y : Amb d) ∈ E then (1 : ℝ) else 0) - H 1 (R • (y : Amb d))| * |ψ (R • (y : Amb d))|
          ≤ 1 * B := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    set uc : Ed d := Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (yc : Amb d))
    have huc_cb : uc ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hSbad_char yc hyc).2.2.2.1 hW_le_cea
    have huc_eq : Part4aEqualAreaAndDiv.eaChart d z U R uc = R • (yc : Amb d) := by
      have hy_norm : ‖R • (yc : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
          show ‖(yc : Amb d)‖ = 1 by simp, mul_one]
      exact (Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy_norm
        (by nlinarith [(hSbad_char yc hyc).2.1])).1
    have hSbad_u : ∀ y ∈ Sbad,
        Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)) ∈
          Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
        Part4aEqualAreaAndDiv.eaChart d z U R (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d))) =
          R • (y : Amb d) ∧
        ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)) - uc‖ ≤ 4 * t := by
      intro y hy
      have hyC := hSbad_char y hy
      have hy_cb : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)) ∈
          Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans hyC.2.2.2.1 hW_le_cea
      have hy_norm : ‖R • (y : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
          show ‖(y : Amb d)‖ = 1 by simp, mul_one]
      have hy_eq := (Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy_norm
        (by nlinarith [hyC.2.1])).1
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hy_cb huc_cb).1
      rw [hy_eq, huc_eq] at hbil
      have hdist : ‖R • (y : Amb d) - R • (yc : Amb d)‖ ≤ 2 * t := by
        have htri := norm_sub_le (R • (y : Amb d) - x₀) (R • (yc : Amb d) - x₀)
        have hsub : R • (y : Amb d) - x₀ - (R • (yc : Amb d) - x₀) =
            R • (y : Amb d) - R • (yc : Amb d) := by abel
        rw [hsub] at htri; linarith [hyC.1, (hSbad_char yc hyc).1]
      exact ⟨hy_cb, hy_eq, by linarith⟩
    -- (a) Discrete sum bound
    have hdisc_bd : |∑ i : Fin N, gFine (R • (x i : Amb d))| ≤ C_disc * B * t ^ ((d : ℝ) - 1) := by
      classical
      set Ibad : Finset (Fin N) := Finset.univ.filter (fun i => x i ∈ Sbad)
      have hsum_filt : ∑ i : Fin N, gFine (R • (x i : Amb d)) = ∑ i ∈ Ibad, gFine (R • (x i : Amb d)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : x i ∈ Sbad
        · simp [hi]
        · have h0 : gFine (R • (x i : Amb d)) = 0 := by simpa [Sbad] using hi
          simp [hi, h0]
      rw [hsum_filt]
      let uOf : Fin N → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (x i : Amb d))
      have hI_inj : Set.InjOn uOf (Ibad : Set (Fin N)) := by
        intro i hi j hj hij
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have hsm : R • (x i : Amb d) = R • (x j : Amb d) := by
          dsimp only [uOf] at hij
          rw [← (hSbad_u (x i) hi').2.1, ← (hSbad_u (x j) hj').2.1, hij]
        exact hcfg.hmin.1 (Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' hsm))
      have hI_sep : ∀ i ∈ Ibad, ∀ j ∈ Ibad, i ≠ j → r0 ≤ ‖uOf i - uOf j‖ := by
        intro i hi j hj hij
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos
          (hSbad_u (x i) hi').1 (hSbad_u (x j) hj').1).2
        rw [(hSbad_u (x i) hi').2.1, (hSbad_u (x j) hj').2.1] at hbil
        have hsep := sep_rescaled hcfg hij
        have : r0 ≤ c_sep / 2 := min_le_left _ _
        linarith
      have hcard_I : (Ibad.card : ℝ) ≤ C_disc * t ^ ((d : ℝ) - 1) := by
        have hcov_q : Ibad ⊆ Finset.univ.biUnion (fun q : Fin (K + 1) =>
            Ibad.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ W)) := by
          intro i hi
          obtain ⟨q, hq⟩ := (hSbad_char (x i) (Finset.mem_filter.mp hi).2).2.2.2.2
          exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hi, hq⟩⟩
        have hle : (Ibad.card : ℝ) ≤ ∑ q : Fin (K + 1),
            ((Ibad.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ W)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov_q).trans Finset.card_biUnion_le
        refine hle.trans ?_
        have hq_bd : ∀ q : Fin (K + 1),
            ((Ibad.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ W)).card : ℝ) ≤
              C_ell * (1 + 1 / r0) * ((4 * t) / r0) ^ (d - 1) := by
          intro q
          set Iq := Ibad.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ W)
          set Fq : Finset (Ed d) := Iq.image uOf
          have hceq : Iq.card = Fq.card :=
            (Finset.card_image_of_injOn (hI_inj.mono (by intro i hi; exact (Finset.mem_filter.mp hi).1))).symm
          rw [hceq]
          refine hell (extEllipsoids A q) (hAext_det q) (hAext_bil q) uc W (4 * t) r0 (1 / r0) Fq
            hW_pos (by positivity) hr0_pos (by linarith) (by positivity) ?_ ?_
          · intro u hu
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
            have hi' := Finset.mem_filter.mp hi
            have hr_cancel : (1 / r0) * W * r0 = W := by field_simp [hr0_pos.ne']
            exact ⟨(hSbad_u (x i) (Finset.mem_filter.mp hi'.1).2).2.2, by rw [hr_cancel]; exact hi'.2⟩
          · intro u hu v hv huv
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
            exact hI_sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
              (fun hij => huv (congr_arg uOf hij))
        calc ∑ q : Fin (K + 1),
              ((Ibad.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ W)).card : ℝ)
            ≤ ∑ _q : Fin (K + 1), (C_ell * (1 + 1 / r0) * ((4 * t) / r0) ^ (d - 1)) :=
              Finset.sum_le_sum fun q _ => hq_bd q
          _ = ((K + 1 : ℕ) : ℝ) * (C_ell * (1 + 1 / r0) * ((4 * t) / r0) ^ (d - 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = C_disc * t ^ ((d : ℝ) - 1) := by
              have hdiv : (4 * t) / r0 = (4 / r0) * t := by ring
              have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hdiv, mul_pow, ← Real.rpow_natCast t (d - 1), hd1]; ring
      calc |∑ i ∈ Ibad, gFine (R • (x i : Amb d))|
          ≤ ∑ i ∈ Ibad, |gFine (R • (x i : Amb d))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Ibad, B := Finset.sum_le_sum fun i _ => hgFine_le_B (x i)
        _ = (Ibad.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_disc * t ^ ((d : ℝ) - 1)) * B := mul_le_mul_of_nonneg_right hcard_I hB
        _ = C_disc * B * t ^ ((d : ℝ) - 1) := by ring
    -- (b) Continuous integral bound via `eaChart_N_sigma_integral` + `volume_sphere_annulus_inter_ball_le`
    have hcont_bd : |(N : ℝ) * ∫ y : S d, gFine (R • (y : Amb d)) ∂(sigma d)| ≤
        C_cont * B * t ^ ((d : ℝ) - 1) := by
      set Ubad : Set (Ed d) := ⋃ q : Fin (K + 1),
        {u : Ed d | ‖u - uc‖ ≤ 4 * t ∧ |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ W}
      have hUbad_meas : MeasurableSet Ubad := MeasurableSet.iUnion fun q =>
        (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet.inter
          (isClosed_le (((((extEllipsoids A q).continuous.norm).pow 2).sub continuous_const).abs)
            continuous_const).measurableSet
      let fdom : Amb d → ℝ := fun y =>
        if y ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' (Ubad ∩ Metric.closedBall (0 : Ed d) W)
        then B else 0
      have hfdom_supp : ∀ y : Amb d,
          y ∉ Part4aEqualAreaAndDiv.eaChart d z U R ''
            Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) → fdom y = 0 := by
        intro y hy
        dsimp only [fdom]
        split_ifs with hmem
        · exfalso; apply hy
          obtain ⟨u, hu, rfl⟩ := hmem
          refine ⟨u, ?_, rfl⟩
          have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
          simp only [Metric.mem_ball, dist_zero_right]; nlinarith
        · rfl
      have hfdom_ge : ∀ y : S d, |gFine (R • (y : Amb d))| ≤ fdom (R • (y : Amb d)) := by
        intro y
        by_cases hy : y ∈ Sbad
        · have hyC := hSbad_char y hy
          have hyU := hSbad_u y hy
          obtain ⟨q, hq⟩ := hyC.2.2.2.2
          have hmem : R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R ''
              (Ubad ∩ Metric.closedBall (0 : Ed d) W) :=
            ⟨Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)),
              ⟨Set.mem_iUnion.mpr ⟨q, hyU.2.2, hq⟩,
                by simpa [Metric.mem_closedBall, dist_zero_right] using hyC.2.2.2.1⟩,
              hyU.2.1⟩
          simp only [fdom, hmem, ite_true]
          exact hgFine_le_B y
        · have h0 : gFine (R • (y : Amb d)) = 0 := by simpa [Sbad] using hy
          rw [h0, abs_zero]
          dsimp only [fdom]; split_ifs <;> linarith
      have hfdom_int : Integrable (fun y : S d => fdom (R • (y : Amb d))) (sigma d) := by
        -- `fdom (R • y)` is measurable and bounded by `B` on probability space `sigma d`
        have hmeas_set : MeasurableSet {y : S d | R • (y : Amb d) ∈
            Part4aEqualAreaAndDiv.eaChart d z U R '' (Ubad ∩ Metric.closedBall (0 : Ed d) W)} := by
          have hUbad_closed : IsClosed Ubad := isClosed_iUnion_of_finite fun q =>
            (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
              (isClosed_le (((((extEllipsoids A q).continuous.norm).pow 2).sub continuous_const).abs)
                continuous_const)
          have hK_cpt : IsCompact (Ubad ∩ Metric.closedBall (0 : Ed d) W) :=
            (isCompact_closedBall (0 : Ed d) W).of_isClosed_subset
              (hUbad_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
          obtain ⟨_, _, hchart_cd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0
          have hchart_cont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R)
              (Ubad ∩ Metric.closedBall (0 : Ed d) W) := fun u hu =>
            (hchart_cd hz hUz hR_pos (by
              have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
              simp only [Metric.mem_closedBall, dist_zero_right]
              exact le_trans huW hW_le_cea)).1.continuousAt.continuousWithinAt
          exact (continuous_subtype_val.const_smul R).measurable
            (hK_cpt.image_of_continuousOn hchart_cont).isClosed.measurableSet
        have hind : (fun y : S d => fdom (R • (y : Amb d))) =
            {y : S d | R • (y : Amb d) ∈
              Part4aEqualAreaAndDiv.eaChart d z U R '' (Ubad ∩ Metric.closedBall (0 : Ed d) W)}.indicator
              (fun _ => B) := by
          ext y; simp [fdom, Set.indicator]
        rw [hind]
        exact (integrable_const B).indicator hmeas_set
      have habs_int : |(N : ℝ) * ∫ y : S d, gFine (R • (y : Amb d)) ∂(sigma d)| ≤
          (N : ℝ) * ∫ y : S d, fdom (R • (y : Amb d)) ∂(sigma d) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        exact (abs_integral_le_integral_abs).trans
          (integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
            hfdom_int (Eventually.of_forall hfdom_ge))
      refine habs_int.trans ?_
      rw [eaChart_N_sigma_integral hd hcfg.hN hz hUz hfdom_supp]
      -- On `Metric.ball 0 (c_ea R)`, `fdom (eaChart u) ≤ if u ∈ Ubad then B else 0`
      have hfdom_u : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
          fdom (Part4aEqualAreaAndDiv.eaChart d z U R u) ≤ (Ubad.indicator (fun _ => B)) u := by
        intro u hu
        have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
          Metric.ball_subset_closedBall hu
        dsimp only [fdom]
        split_ifs with hmem
        · obtain ⟨u', hu', hu_eq⟩ := hmem
          have hu'_cb : u' ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
            simp only [Metric.mem_closedBall, dist_zero_right]
            exact le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hu'.2) hW_le_cea
          have huu' : u = u' := by
            have h1 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb
            have h2 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu'_cb
            rw [← h1, ← h2, hu_eq]
          rw [huu', Set.indicator_of_mem hu'.1]
        · exact Set.indicator_nonneg (fun _ _ => hB) u
      have hUbad_fin : volume Ubad ≠ ⊤ := by
        have hsub : Ubad ⊆ Metric.closedBall uc (4 * t) := Set.iUnion_subset fun q u hu => by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1
        exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
      have hUbad_int : Integrable (Ubad.indicator (fun _ => B)) (volume : Measure (Ed d)) :=
        integrable_indicator_iff hUbad_meas |>.mpr (integrableOn_const hUbad_fin)
      have hint_u_le : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
          fdom (Part4aEqualAreaAndDiv.eaChart d z U R u) ≤ B * volume.real Ubad := by
        have hmono := setIntegral_mono_on ?_ hUbad_int.integrableOn Metric.isOpen_ball.measurableSet hfdom_u
        · refine hmono.trans ?_
          have hle_univ := setIntegral_le_integral (s := Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R))
            hUbad_int (Eventually.of_forall fun u =>
              Set.indicator_nonneg (fun _ _ => hB) u)
          refine hle_univ.trans_eq ?_
          rw [integral_indicator_const B hUbad_meas, smul_eq_mul, mul_comm]
        · -- Integrability of `fdom ∘ eaChart` on `Metric.ball 0 (c_ea d * R)`
          have hmeas_ball : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
              fdom (Part4aEqualAreaAndDiv.eaChart d z U R u) =
                ((Ubad ∩ Metric.closedBall (0 : Ed d) W).indicator (fun _ => B)) u := by
            intro u hu
            have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
              Metric.ball_subset_closedBall hu
            have hiff : Part4aEqualAreaAndDiv.eaChart d z U R u ∈
                Part4aEqualAreaAndDiv.eaChart d z U R '' (Ubad ∩ Metric.closedBall (0 : Ed d) W) ↔
                u ∈ Ubad ∩ Metric.closedBall (0 : Ed d) W := by
              constructor
              · rintro ⟨u', hu', hu_eq⟩
                have hu'_cb : u' ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
                  simp only [Metric.mem_closedBall, dist_zero_right]
                  exact le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hu'.2) hW_le_cea
                have huu' : u = u' := by
                  rw [← Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb,
                    ← Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu'_cb, hu_eq]
                exact huu' ▸ hu'
              · exact fun h => ⟨u, h, rfl⟩
            dsimp only [fdom]
            by_cases hmem : u ∈ Ubad ∩ Metric.closedBall (0 : Ed d) W
            · have hm' := hiff.mpr hmem
              rw [Set.indicator_of_mem hmem]; simp only [hm', ite_true]
            · have hm' : Part4aEqualAreaAndDiv.eaChart d z U R u ∉
                  Part4aEqualAreaAndDiv.eaChart d z U R '' (Ubad ∩ Metric.closedBall (0 : Ed d) W) :=
                fun h => hmem (hiff.mp h)
              rw [Set.indicator_of_notMem hmem]; simp only [hm', ite_false]
          have hfin : volume (Ubad ∩ Metric.closedBall (0 : Ed d) W) ≠ ⊤ :=
            ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
          have hint_ind : IntegrableOn ((Ubad ∩ Metric.closedBall (0 : Ed d) W).indicator (fun _ => B))
              (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) volume :=
            ((integrable_indicator_iff (hUbad_meas.inter Metric.isClosed_closedBall.measurableSet)).mpr
              (integrableOn_const hfin)).integrableOn
          exact hint_ind.congr_fun (fun u hu => (hmeas_ball u hu).symm) Metric.isOpen_ball.measurableSet
      -- Bound `volume.real Ubad` by summing over `q : Fin (K + 1)` via `volume_sphere_annulus_inter_ball_le`
      have hvol_Ubad : volume.real Ubad ≤
          ((K + 1 : ℕ) : ℝ) * C_ann * (8 : ℝ) ^ (d - 1) * t ^ ((d : ℝ) - 1) := by
        have hvol_q : ∀ q : Fin (K + 1),
            volume.real {u : Ed d | ‖u - uc‖ ≤ 4 * t ∧ |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ W} ≤
              C_ann * (8 * t) ^ (d - 1) * 1 := by
          intro q
          set Aq := extEllipsoids A q
          set Sq : Set (Ed d) := {u : Ed d | ‖u - uc‖ ≤ 4 * t ∧ |‖Aq u‖ ^ 2 - W ^ 2| ≤ W}
          set Tq : Set (Ed d) := {v : Ed d | ‖v - Aq uc‖ ≤ 8 * t ∧ W - 1 ≤ ‖v‖ ∧ ‖v‖ ≤ W + 1}
          have hsub : Sq ⊆ Aq ⁻¹' Tq := by
            intro u hu
            refine ⟨?_, ?_, ?_⟩
            · rw [← map_sub]
              have := (hAext_bil q (u - uc)).2; linarith [hu.1]
            · have h2 : |‖Aq u‖ - W| * (‖Aq u‖ + W) ≤ W := by
                have heq : (‖Aq u‖ - W) * (‖Aq u‖ + W) = ‖Aq u‖ ^ 2 - W ^ 2 := by ring
                rw [← abs_of_nonneg (show 0 ≤ ‖Aq u‖ + W by positivity), ← abs_mul, heq]
                exact hu.2
              have habs : |‖Aq u‖ - W| ≤ 1 := by
                by_contra hgt; push Not at hgt
                have : W < |‖Aq u‖ - W| * (‖Aq u‖ + W) := by nlinarith [norm_nonneg (Aq u)]
                linarith
              linarith [(abs_le.mp habs).1]
            · have h2 : |‖Aq u‖ - W| * (‖Aq u‖ + W) ≤ W := by
                have heq : (‖Aq u‖ - W) * (‖Aq u‖ + W) = ‖Aq u‖ ^ 2 - W ^ 2 := by ring
                rw [← abs_of_nonneg (show 0 ≤ ‖Aq u‖ + W by positivity), ← abs_mul, heq]
                exact hu.2
              have habs : |‖Aq u‖ - W| ≤ 1 := by
                by_contra hgt; push Not at hgt
                have : W < |‖Aq u‖ - W| * (‖Aq u‖ + W) := by nlinarith [norm_nonneg (Aq u)]
                linarith
              linarith [(abs_le.mp habs).2]
          have hTq_fin : volume Tq ≠ ⊤ :=
            ((measure_mono (fun v hv => by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hv.1 : Tq ⊆ Metric.closedBall (Aq uc) (8 * t))).trans_lt
              measure_closedBall_lt_top).ne
          have hpre_eq : volume (Aq ⁻¹' Tq) = volume Tq := by
            rw [Measure.addHaar_preimage_continuousLinearEquiv]
            have hdet_mul : LinearMap.det Aq.toLinearMap * LinearMap.det Aq.symm.toLinearMap = 1 := by
              rw [← LinearMap.det_comp]
              have hcomp : Aq.toLinearMap.comp Aq.symm.toLinearMap = LinearMap.id := by ext v; simp
              rw [hcomp, LinearMap.det_id]
            have hdet_symm : |LinearMap.det Aq.symm.toLinearMap| = 1 := by
              have h1 : |LinearMap.det Aq.toLinearMap| * |LinearMap.det Aq.symm.toLinearMap| = 1 := by
                rw [← abs_mul, hdet_mul, abs_one]
              rw [hAext_det q, one_mul] at h1; exact h1
            rw [hdet_symm, ENNReal.ofReal_one, one_mul]
          have hle1 : volume.real Sq ≤ volume.real Tq := by
            unfold Measure.real
            rw [← hpre_eq]
            exact ENNReal.toReal_mono (hpre_eq.symm ▸ hTq_fin) (measure_mono hsub)
          exact hle1.trans (hann (Aq uc) W (8 * t) 1 hW_pos (by positivity) one_pos (by linarith))
        have hle_sum : volume.real Ubad ≤ ∑ q : Fin (K + 1),
            volume.real {u : Ed d | ‖u - uc‖ ≤ 4 * t ∧ |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ W} := by
          have hfin_q : ∀ q : Fin (K + 1),
              volume {u : Ed d | ‖u - uc‖ ≤ 4 * t ∧ |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ W} ≠ ⊤ := fun q =>
            ((measure_mono (fun u hu => by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1 : _ ⊆ Metric.closedBall uc (4 * t))).trans_lt
              measure_closedBall_lt_top).ne
          have h1 := measureReal_biUnion_finset_le (μ := (volume : Measure (Ed d)))
            (s := (Finset.univ : Finset (Fin (K + 1))))
            (f := fun q => {u : Ed d | ‖u - uc‖ ≤ 4 * t ∧ |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ W})
          have heq_u : Ubad = ⋃ q ∈ (Finset.univ : Finset (Fin (K + 1))),
              {u : Ed d | ‖u - uc‖ ≤ 4 * t ∧ |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ W} := by
            ext u; simp [Ubad]
          rw [heq_u]
          exact h1
        refine hle_sum.trans ?_
        calc ∑ q : Fin (K + 1),
              volume.real {u : Ed d | ‖u - uc‖ ≤ 4 * t ∧ |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ W}
            ≤ ∑ _q : Fin (K + 1), (C_ann * (8 * t) ^ (d - 1) * 1) :=
              Finset.sum_le_sum fun q _ => hvol_q q
          _ = ((K + 1 : ℕ) : ℝ) * (C_ann * (8 * t) ^ (d - 1) * 1) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((K + 1 : ℕ) : ℝ) * C_ann * (8 : ℝ) ^ (d - 1) * t ^ ((d : ℝ) - 1) := by
              have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [mul_pow, ← Real.rpow_natCast t (d - 1), hd1]; ring
      calc (sphereArea d)⁻¹ * ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
            fdom (Part4aEqualAreaAndDiv.eaChart d z U R u)
          ≤ (sphereArea d)⁻¹ * (B * volume.real Ubad) :=
            mul_le_mul_of_nonneg_left hint_u_le (inv_nonneg.mpr (sphereArea_pos d).le)
        _ ≤ (sphereArea d)⁻¹ * (B * (((K + 1 : ℕ) : ℝ) * C_ann * (8 : ℝ) ^ (d - 1) * t ^ ((d : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol_Ubad hB)
              (inv_nonneg.mpr (sphereArea_pos d).le)
        _ = C_cont * B * t ^ ((d : ℝ) - 1) := by ring
    have ht_exp : t ^ ((d : ℝ) - 1) ≤ t ^ ((d : ℝ) - p) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hnu_tri : |nuEval d N x gFine| ≤
        |∑ i : Fin N, gFine (R • (x i : Amb d))| +
        |(N : ℝ) * ∫ y : S d, gFine (R • (y : Amb d)) ∂(sigma d)| := abs_sub _ _
    calc |nuEval d N x gFine|
        ≤ C_disc * B * t ^ ((d : ℝ) - 1) + C_cont * B * t ^ ((d : ℝ) - 1) := by linarith
      _ = (C_disc + C_cont) * B * t ^ ((d : ℝ) - 1) := by ring
      _ ≤ (C_disc + C_cont) * B * t ^ ((d : ℝ) - p) :=
          mul_le_mul_of_nonneg_left ht_exp (by have := sphereArea_pos d; positivity)

theorem clipped_count_ellipsoidCut {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (hp_hi : p < 1)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) (K : ℕ) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Fin K → (Ed d ≃L[ℝ] Ed d))
        (_ : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
        (_ : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖),
        HasClippedCount d N N x p m_ord C_cut
          (ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A) := by
  obtain ⟨C_st, hC_st, hstep⟩ := ellipsoidStepGlob_bounds hd m_ord
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m_ord
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m_ord
  obtain ⟨C_ell, hC_ell, hell⟩ := ellipsoid_shell_packing_le hd
  obtain ⟨C_ann, hC_ann, hann⟩ := volume_sphere_annulus_inter_ball_le hd
  set C_dy : ℝ := ((2 : ℝ) ^ (1 - p) - 1)⁻¹
  have hC_dy : 0 < C_dy := inv_pos.mpr (by
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (show (0 : ℝ) < 1 - p by linarith)])
  have hdy := dyadic_sum_rpow_pos (show (0 : ℝ) < 1 - p by linarith)
  set C_H : ℝ := ((2 ^ m_ord : ℝ) * C_st) ^ (K + 1)
  have hC_H_ge : 1 ≤ C_H := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_two_pow) hC_st)
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  -- Base constant for the core case `1 ≤ t ≤ 4 * W`
  set C_top : ℝ := C_sc * ((2 ^ m_ord : ℝ) * C_H)
  set C_mid_card : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + 4 : ℝ) * (8 : ℝ) ^ (d - 1)
  set C_mid_term : ℝ := C_sc * ((2 ^ m_ord : ℝ) * C_pou * ((2 ^ m_ord : ℝ) * (2 * C_H)) * (2 ^ m_ord : ℝ)) *
    (2 : ℝ) ^ ((d : ℝ) - p)
  set C_mid : ℝ := C_mid_card * C_mid_term * C_dy * (2 : ℝ) ^ (1 - p)
  set C_disc : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + 1 / r0) * (4 / r0) ^ (d - 1)
  set C_cont : ℝ := (sphereArea d)⁻¹ * ((K + 1 : ℕ) : ℝ) * C_ann * (8 : ℝ) ^ (d - 1)
  set C_core : ℝ := C_top + C_mid + C_disc + C_cont
  have hC_pou_pos : 0 < C_pou := by linarith
  have hC_core_pos : 0 < C_core := by
    have := sphereArea_pos d; positivity
  set C_cut : ℝ := max C_core (((2 ^ m_ord : ℝ) * (C_rad * (2 ^ m_ord : ℝ))) * C_core)
  have hC_cut_pos : 0 < C_cut := lt_of_lt_of_le hC_core_pos (le_max_left _ _)
  refine ⟨C_cut, hC_cut_pos, fun {N} {x} hcfg {z} hz {U} hUz {W} hW1 hWR A hAdet hAbil => ?_⟩
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith
  set E : Set (Amb d) := ellipsoidCut d z U R W K A
  have hE_meas : MeasurableSet E := measurableSet_ellipsoidCut hd hz hUz hR_pos hW_le_cea K A
  have hdp_pos : 0 < (d : ℝ) - p := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  -- Helper proving the core bound `|ptsEvalOn ... E ψ| ≤ C_core * B * t ^ (d - p)` when `1 ≤ t ≤ 4 * W`
  have hcore : ∀ (x₀ : Amb d) (t B : ℝ) (ψ : Amb d → ℝ),
      ‖x₀‖ = R → 1 ≤ t → t ≤ 4 * W → 0 ≤ B →
      ContDiff ℝ (m_ord : ℕ) ψ →
      (∀ y : Amb d, t < ‖y - x₀‖ → ψ y = 0) →
      (∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j ψ y‖ ≤ B * t ^ (-(j : ℝ))) →
      |ptsEvalOn d N N x E ψ| ≤ C_core * B * t ^ ((d : ℝ) - p) := by
    intro x₀ t B ψ hx₀ ht1 ht4W hB hψ_cd hψ_supp hψ_bd
    have ht_pos : 0 < t := by linarith
    have h4W_le_R : 4 * W ≤ R := by nlinarith
    have ht3R : t ≤ 3 * R := by linarith
    -- Case 0: far from `R • z`
    by_cases hfar : t + 2 * W < ‖x₀ - R • z‖
    · have hzero : ptsEvalOn d N N x E ψ = 0 := by
        rw [← ptsEvalOn_zero d N N x E]
        refine ptsEvalOn_congr fun y hy => ?_
        have hyz : ‖R • (y : Amb d) - R • z‖ ≤ 2 * W :=
          ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_le_cea K A hy
        have hyx : t < ‖R • (y : Amb d) - x₀‖ := by
          have htri := norm_sub_le (R • (y : Amb d) - R • z) (R • (y : Amb d) - x₀)
          have hsub : R • (y : Amb d) - R • z - (R • (y : Amb d) - x₀) = x₀ - R • z := by abel
          rw [hsub] at htri
          linarith
        exact hψ_supp _ hyx
      rw [hzero, abs_zero]; positivity
    push Not at hfar
    have hAext_det : ∀ q : Fin (K + 1), |LinearMap.det (extEllipsoids A q).toLinearMap| = 1 :=
      extEllipsoids_det_one hAdet
    have hAext_bil : ∀ q : Fin (K + 1), ∀ u : Ed d,
        (1 / 2) * ‖u‖ ≤ ‖extEllipsoids A q u‖ ∧ ‖extEllipsoids A q u‖ ≤ 2 * ‖u‖ :=
      extEllipsoids_bilip hAbil
    let H : ℝ → Amb d → ℝ := fun r y =>
      ∏ q : Fin (K + 1), ellipsoidStepGlob d z U R W r (extEllipsoids A q) y
    have hH_props : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W →
        ContDiff ℝ (m_ord : ℕ) (H r) ∧
        (∀ y : Amb d, 0 ≤ H r y ∧ H r y ≤ 1) ∧
        (∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (H r) y‖ ≤ C_H * r ^ (-(j : ℝ))) := by
      intro r hr1 hr8W
      have hfac := fun q : Fin (K + 1) =>
        hstep hz hUz hR_pos hW1 hWR hr1 hr8W (extEllipsoids A q) (hAext_bil q)
      have hfp := finset_prod_iteratedFDeriv_rescaled (Finset.univ : Finset (Fin (K + 1)))
        (f := fun q => ellipsoidStepGlob d z U R W r (extEllipsoids A q)) (m := m_ord)
        (by linarith : 0 < r) hC_st
        (fun q _ => (hfac q).1.of_le (by simp))
        (fun q _ => (hfac q).2.2.2)
      simp only [Finset.card_univ, Fintype.card_fin] at hfp
      refine ⟨hfp.1, fun y => Finset.prod_induction _ (fun v => 0 ≤ v ∧ v ≤ 1)
          (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1,
            (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (mul_one 1)⟩)
          ⟨zero_le_one, le_rfl⟩ (fun q _ => (hfac q).2.1 y),
        hfp.2⟩
    -- Characterization of `R • y ∈ E` for `y : S d` near `R • z`
    have hmem_E_iff : ∀ y : S d, ‖R • (y : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R →
        (R • (y : Amb d) ∈ E ↔
          ∀ q : Fin (K + 1), ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ≤ W) := by
      intro y hy
      have hy_norm : ‖R • (y : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
          show ‖(y : Amb d)‖ = 1 by simp, mul_one]
      have hinv := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy_norm hy
      constructor
      · rintro ⟨u, hu, hu_eq⟩
        have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
          simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans hu.1 hW_le_cea
        have hu_eq2 : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)) = u := by
          rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb
        rw [hu_eq2]
        exact Fin.forall_fin_succ.mpr ⟨by simpa [extEllipsoids] using hu.1, hu.2⟩
      · intro hall
        refine ⟨Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)), ?_, hinv.1⟩
        have h1 := Fin.forall_fin_succ.mp hall
        exact ⟨by simpa [extEllipsoids] using h1.1, h1.2⟩
    have hH_zero_outside_E : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W → ∀ y : S d,
        ‖R • (y : Amb d) - R • z‖ ≤ 10 * W → R • (y : Amb d) ∉ E → H r (R • (y : Amb d)) = 0 := by
      intro r hr1 hr8W y hy10 hnotE
      have hy_c : ‖R • (y : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by nlinarith
      rw [hmem_E_iff y hy_c] at hnotE
      push Not at hnotE
      obtain ⟨q, hq⟩ := hnotE
      have hfac := hstep hz hUz hR_pos hW1 hWR hr1 hr8W (extEllipsoids A q) (hAext_bil q)
      have hq0 : ellipsoidStepGlob d z U R W r (extEllipsoids A q) (R • (y : Amb d)) = 0 := by
        rw [hfac.2.2.1 _ (by linarith)]
        apply smoothStepNeg_zero_of_nonneg
        have hsq : W ^ 2 < ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 :=
          pow_lt_pow_left₀ hq hW_pos.le (by norm_num)
        exact div_nonneg (by linarith) (by positivity)
      exact Finset.prod_eq_zero (Finset.mem_univ q) hq0
    have hH_one_deep : ∀ r : ℝ, 1 ≤ r → r ≤ 8 * W → ∀ y : S d,
        ‖R • (y : Amb d) - R • z‖ ≤ 10 * W →
        (∀ q : Fin (K + 1),
          ‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 ≤ W ^ 2 - W * r) →
        H r (R • (y : Amb d)) = 1 := by
      intro r hr1 hr8W y hy10 hdeep
      refine Finset.prod_eq_one fun q _ => ?_
      have hfac := hstep hz hUz hR_pos hW1 hWR hr1 hr8W (extEllipsoids A q) (hAext_bil q)
      rw [hfac.2.2.1 _ (by linarith)]
      apply smoothStepNeg_one_of_le_neg_one
      rw [div_le_iff₀ (by positivity : 0 < W * r)]
      linarith [hdeep q]
    -- Choose dyadic top level `L` with `t ≤ 2 ^ L ≤ 2 * t ≤ 8 * W`
    set L : ℕ := Nat.clog 2 (Nat.ceil t)
    set rL : ℝ := (2 : ℝ) ^ L
    have ht_le_rL : t ≤ rL := by
      have h1 : Nat.ceil t ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) _
      calc t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
        _ ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h1
        _ = rL := by push_cast; rfl
    have hrL_le_2t : rL ≤ 2 * t := by
      by_cases hc1 : Nat.ceil t ≤ 1
      · have hL0 : L = 0 := by
          have : Nat.ceil t = 1 := le_antisymm hc1 (Nat.one_le_iff_ne_zero.mpr (by
            have : (0 : ℝ) < t := ht_pos
            exact (Nat.ceil_pos.mpr this).ne'))
          simp [L, this]
        simp only [rL, hL0, pow_zero]; linarith
      · have hgt : 1 < Nat.ceil t := by omega
        have hlt := Nat.pow_pred_clog_lt_self (b := 2) hgt
        have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have : Nat.ceil t ≤ 2 ^ 0 := h0 ▸ Nat.le_pow_clog (by norm_num) _; omega)
        have hsub : 2 ^ (L - 1) ≤ Nat.ceil t - 1 := Nat.le_sub_one_of_lt hlt
        have hceil_lt : ((Nat.ceil t - 1 : ℕ) : ℝ) < t := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ t by linarith)]
        have hpow_eq : rL = 2 * ((2 ^ (L - 1) : ℕ) : ℝ) := by
          have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hL_pos, pow_succ']
          dsimp only [rL]; exact_mod_cast h2
        have hle_real : ((2 ^ (L - 1) : ℕ) : ℝ) ≤ ((Nat.ceil t - 1 : ℕ) : ℝ) := by
          exact_mod_cast hsub
        linarith
    have hrL1 : 1 ≤ rL := by linarith
    have hrL8W : rL ≤ 8 * W := by linarith
    -- Exact pointwise telescoping identity on `S d`
    let gTop : Amb d → ℝ := fun y => H rL y * ψ y
    let gMid : ℕ → Amb d → ℝ := fun k y => (H ((2 : ℝ) ^ k) y - H ((2 : ℝ) ^ (k + 1)) y) * ψ y
    let gFine : Amb d → ℝ := fun y => ((if y ∈ E then (1 : ℝ) else 0) - H 1 y) * ψ y
    have htele_pt : ∀ y : S d,
        (if R • (y : Amb d) ∈ E then ψ (R • (y : Amb d)) else 0) =
          gTop (R • (y : Amb d)) +
          (∑ k ∈ Finset.range L, gMid k (R • (y : Amb d))) +
          gFine (R • (y : Amb d)) := by
      intro y
      by_cases hy_supp : t < ‖R • (y : Amb d) - x₀‖
      · have h0 := hψ_supp _ hy_supp
        simp [gTop, gMid, gFine, h0]
      · push Not at hy_supp
        have hy10 : ‖R • (y : Amb d) - R • z‖ ≤ 10 * W := by
          have htri := norm_sub_le (R • (y : Amb d) - x₀) (R • z - x₀)
          have hsub : R • (y : Amb d) - x₀ - (R • z - x₀) = R • (y : Amb d) - R • z := by abel
          rw [hsub, norm_sub_rev (R • z) x₀] at htri
          linarith
        have hsum_tele : H rL (R • (y : Amb d)) +
            ∑ k ∈ Finset.range L, (H ((2 : ℝ) ^ k) (R • (y : Amb d)) - H ((2 : ℝ) ^ (k + 1)) (R • (y : Amb d))) =
            H 1 (R • (y : Amb d)) := by
          have ht := Finset.sum_range_sub' (fun k => H ((2 : ℝ) ^ k) (R • (y : Amb d))) L
          simp only [pow_zero] at ht
          rw [ht]; ring
        have hsum_mul : gTop (R • (y : Amb d)) +
            (∑ k ∈ Finset.range L, gMid k (R • (y : Amb d))) + gFine (R • (y : Amb d)) =
            (if R • (y : Amb d) ∈ E then (1 : ℝ) else 0) * ψ (R • (y : Amb d)) := by
          dsimp only [gTop, gMid, gFine]
          rw [← Finset.sum_mul]
          calc H rL (R • (y : Amb d)) * ψ (R • (y : Amb d)) +
                (∑ k ∈ Finset.range L, (H ((2 : ℝ) ^ k) (R • (y : Amb d)) - H ((2 : ℝ) ^ (k + 1)) (R • (y : Amb d)))) *
                  ψ (R • (y : Amb d)) +
                ((if R • (y : Amb d) ∈ E then (1 : ℝ) else 0) - H 1 (R • (y : Amb d))) * ψ (R • (y : Amb d))
              = (H rL (R • (y : Amb d)) +
                  ∑ k ∈ Finset.range L, (H ((2 : ℝ) ^ k) (R • (y : Amb d)) - H ((2 : ℝ) ^ (k + 1)) (R • (y : Amb d))) +
                  ((if R • (y : Amb d) ∈ E then (1 : ℝ) else 0) - H 1 (R • (y : Amb d)))) *
                  ψ (R • (y : Amb d)) := by ring
            _ = (if R • (y : Amb d) ∈ E then (1 : ℝ) else 0) * ψ (R • (y : Amb d)) := by
                rw [show H rL (R • (y : Amb d)) +
                  ∑ k ∈ Finset.range L, (H ((2 : ℝ) ^ k) (R • (y : Amb d)) - H ((2 : ℝ) ^ (k + 1)) (R • (y : Amb d))) +
                  ((if R • (y : Amb d) ∈ E then (1 : ℝ) else 0) - H 1 (R • (y : Amb d))) =
                  (H rL (R • (y : Amb d)) +
                    ∑ k ∈ Finset.range L, (H ((2 : ℝ) ^ k) (R • (y : Amb d)) - H ((2 : ℝ) ^ (k + 1)) (R • (y : Amb d)))) +
                  ((if R • (y : Amb d) ∈ E then (1 : ℝ) else 0) - H 1 (R • (y : Amb d))) by ring, hsum_tele]; ring
        rw [hsum_mul]
        split_ifs <;> ring
    -- Split `ptsEvalOn ... E ψ` into `nuEval gTop + ∑ k, nuEval (gMid k) + nuEval gFine`
    have hsplit_eval : ptsEvalOn d N N x E ψ =
        nuEval d N x gTop + (∑ k ∈ Finset.range L, nuEval d N x (gMid k)) + nuEval d N x gFine := by
      have hgTop_int : Integrable (fun y : S d => gTop (R • (y : Amb d))) (sigma d) :=
        (((hH_props rL hrL1 hrL8W).1.mul hψ_cd).continuous.comp
          (continuous_subtype_val.const_smul R)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hgMid_int : ∀ k ∈ Finset.range L, Integrable (fun y : S d => gMid k (R • (y : Amb d))) (sigma d) := by
        intro k hk
        have hkL : k < L := Finset.mem_range.mp hk
        have hrk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hrk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        have hrk2 : (2 : ℝ) ^ (k + 1) ≤ rL := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hkL)
        have hcd_k := ((hH_props ((2 : ℝ) ^ k) hrk1 (by linarith)).1.sub
          (hH_props ((2 : ℝ) ^ (k + 1)) (one_le_pow₀ (by norm_num)) (by linarith)).1).mul hψ_cd
        exact (hcd_k.continuous.comp
          (continuous_subtype_val.const_smul R)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hgFine_int : Integrable (fun y : S d => gFine (R • (y : Amb d))) (sigma d) := by
        have h1 : (fun y : S d => gFine (R • (y : Amb d))) =
            fun y : S d => E.indicator ψ (R • (y : Amb d)) -
              H 1 (R • (y : Amb d)) * ψ (R • (y : Amb d)) := by
          ext y; dsimp only [gFine]
          by_cases hy : R • (y : Amb d) ∈ E
          · rw [Set.indicator_of_mem hy]; simp [hy]; ring
          · rw [Set.indicator_of_notMem hy]; simp [hy]
        rw [h1]
        exact (integrable_ite_sigma (N := N) hE_meas hψ_cd.continuous).sub
          ((((hH_props 1 le_rfl (by linarith)).1.mul hψ_cd).continuous.comp
            (continuous_subtype_val.const_smul R)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      have htele_ind : ∀ y : S d,
          E.indicator ψ (R • (y : Amb d)) =
            gTop (R • (y : Amb d)) +
            (∑ k ∈ Finset.range L, gMid k (R • (y : Amb d))) +
            gFine (R • (y : Amb d)) := fun y => by
        rw [Set.indicator_apply]; exact htele_pt y
      unfold ptsEvalOn nuEval; dsimp only
      have hsum_eq : (∑ i : Fin N, E.indicator ψ (R • (x i : Amb d))) =
          (∑ i : Fin N, gTop (R • (x i : Amb d))) +
          (∑ k ∈ Finset.range L, ∑ i : Fin N, gMid k (R • (x i : Amb d))) +
          (∑ i : Fin N, gFine (R • (x i : Amb d))) := by
        have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => htele_ind (x i)
        rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      have hint_eq : ∫ y : S d, E.indicator ψ (R • (y : Amb d)) ∂(sigma d) =
          (∫ y : S d, gTop (R • (y : Amb d)) ∂(sigma d)) +
          (∑ k ∈ Finset.range L, ∫ y : S d, gMid k (R • (y : Amb d)) ∂(sigma d)) +
          (∫ y : S d, gFine (R • (y : Amb d)) ∂(sigma d)) := by
        rw [integral_congr_ae (Eventually.of_forall htele_ind)]
        have hsum_int : Integrable (fun y : S d => ∑ k ∈ Finset.range L, gMid k (R • (y : Amb d))) (sigma d) :=
          integrable_finsetSum _ hgMid_int
        have h12_int : Integrable (fun y : S d =>
            gTop (R • (y : Amb d)) + ∑ k ∈ Finset.range L, gMid k (R • (y : Amb d))) (sigma d) :=
          hgTop_int.add hsum_int
        rw [integral_add h12_int hgFine_int, integral_add hgTop_int hsum_int,
          integral_finsetSum _ hgMid_int]
      change (∑ i : Fin N, E.indicator ψ (R • (x i : Amb d))) -
          (N : ℝ) * ∫ y : S d, E.indicator ψ (R • (y : Amb d)) ∂(sigma d) =
        ((∑ i : Fin N, gTop (R • (x i : Amb d))) - (N : ℝ) * ∫ y : S d, gTop (R • (y : Amb d)) ∂(sigma d)) +
        (∑ k ∈ Finset.range L, ((∑ i : Fin N, gMid k (R • (x i : Amb d))) - (N : ℝ) * ∫ y : S d, gMid k (R • (y : Amb d)) ∂(sigma d))) +
        ((∑ i : Fin N, gFine (R • (x i : Amb d))) - (N : ℝ) * ∫ y : S d, gFine (R • (y : Amb d)) ∂(sigma d))
      rw [hsum_eq, hint_eq, Finset.sum_sub_distrib, mul_add, mul_add, Finset.mul_sum]; ring
    -- Piece 1: Top smooth term `|nuEval gTop| ≤ C_top * B * t ^ (d - p)`
    have hbd_top : |nuEval d N x gTop| ≤ C_top * B * t ^ ((d : ℝ) - p) := by
      have hHtop := hH_props rL hrL1 hrL8W
      have htop_bd : ∀ j ≤ m_ord, ∀ y : Amb d,
          ‖iteratedFDeriv ℝ j gTop y‖ ≤ ((2 ^ m_ord : ℝ) * C_H * B) * t ^ (-(j : ℝ)) := fun j hj y =>
        norm_iteratedFDeriv_mul_rescaled ht_pos (by positivity) hB hHtop.1 hψ_cd
          (fun i hi y' => (hHtop.2.2 i hi y').trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos ht_le_rL (by simp)) (by positivity)))
          hψ_bd hj y
      have hc := hcfg.hcount x₀ t ((2 ^ m_ord : ℝ) * C_H * B) gTop hx₀ ht1 ht3R (by positivity)
        (hHtop.1.mul hψ_cd) (fun y hy => by simp [gTop, hψ_supp y hy]) htop_bd
      refine hc.trans_eq ?_; ring
    -- Piece 2: Middle shells
    have hbd_mid : |∑ k ∈ Finset.range L, nuEval d N x (gMid k)| ≤ C_mid * B * t ^ ((d : ℝ) - p) :=
      ellipsoidCut_mid_bound hd hp_hi hcfg hz hUz hW1 hWR A hAext_det hAext_bil
        hC_pou hC_ell hC_H_ge hC_dy hpou hell hdy hC_sc ht1 ht4W hB hψ_cd hψ_supp hψ_bd
        hfar L hrL_le_2t H hH_props hmem_E_iff hH_zero_outside_E hH_one_deep
    -- Piece 3: Fine boundary layer
    have hbd_fine : |nuEval d N x gFine| ≤ (C_disc + C_cont) * B * t ^ ((d : ℝ) - p) :=
      ellipsoidCut_fine_bound hd hp_hi hc_sep hcfg hz hUz hW1 hWR A hAext_det hAext_bil
        hC_ell hC_ann hC_H_ge hell hann ht1 ht4W hB hψ_supp hψ_bd
        hfar H hH_props hmem_E_iff hH_zero_outside_E hH_one_deep
    -- Sum all three pieces
    rw [hsplit_eval]
    calc |nuEval d N x gTop + (∑ k ∈ Finset.range L, nuEval d N x (gMid k)) + nuEval d N x gFine|
        ≤ |nuEval d N x gTop + (∑ k ∈ Finset.range L, nuEval d N x (gMid k))| + |nuEval d N x gFine| :=
          abs_add_le _ _
      _ ≤ |nuEval d N x gTop| + |∑ k ∈ Finset.range L, nuEval d N x (gMid k)| + |nuEval d N x gFine| := by
          linarith [abs_add_le (nuEval d N x gTop) (∑ k ∈ Finset.range L, nuEval d N x (gMid k))]
      _ ≤ C_top * B * t ^ ((d : ℝ) - p) + C_mid * B * t ^ ((d : ℝ) - p) +
            (C_disc + C_cont) * B * t ^ ((d : ℝ) - p) := by linarith
      _ = C_core * B * t ^ ((d : ℝ) - p) := by ring
  -- Now prove `HasClippedCount` for all `1 ≤ t ≤ 3 * R` by reducing `t > 4 * W` to `t' = 4 * W`
  refine ⟨hE_meas, hC_cut_pos.le, fun x₀ t B ψ hx₀ ht1 ht3 hB hψ_cd hψ_supp hψ_bd => ?_⟩
  by_cases ht4W : t ≤ 4 * W
  · exact (hcore x₀ t B ψ hx₀ ht1 ht4W hB hψ_cd hψ_supp hψ_bd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) (by positivity))
  · push Not at ht4W
    let χE : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (2 * W))
    have hχE_cd : ContDiff ℝ (m_ord : ℕ) χE := (radial_cutoff_contDiff (R • z) (2 * W)).of_le (by simp)
    have hcongr : ptsEvalOn d N N x E ψ = ptsEvalOn d N N x E (fun y => χE y * ψ y) := by
      refine ptsEvalOn_congr fun y hy => ?_
      have hyz : ‖R • (y : Amb d) - R • z‖ ≤ 2 * W :=
        ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_le_cea K A hy
      have h1 : χE (R • (y : Amb d)) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hyz)
      rw [h1, one_mul]
    rw [hcongr]
    have hχE_bd : ∀ j ≤ m_ord, ∀ y : Amb d,
        ‖iteratedFDeriv ℝ j χE y‖ ≤ (C_rad * (2 ^ m_ord : ℝ)) * (4 * W) ^ (-(j : ℝ)) := by
      intro j hj y
      have h1 := hrad (R • z) (2 * W) (by positivity) j hj y
      refine h1.trans ?_
      have h2 : (2 * W) ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)) := by
        calc (2 * W) ^ (-(j : ℝ))
            = (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (-(j : ℝ)) * (2 * W) ^ (-(j : ℝ))) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
                Real.rpow_zero, one_mul]
          _ = (2 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)) := by
              rw [← Real.mul_rpow (by norm_num) (by positivity), show (2 : ℝ) * (2 * W) = 4 * W by ring]
      have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ m_ord : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
      rw [h2]
      calc C_rad * ((2 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)))
          = (C_rad * (2 : ℝ) ^ (j : ℝ)) * (4 * W) ^ (-(j : ℝ)) := by ring
        _ ≤ (C_rad * (2 ^ m_ord : ℝ)) * (4 * W) ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2j (by positivity)) (by positivity)
    have hprod_bd : ∀ j ≤ m_ord, ∀ y : Amb d,
        ‖iteratedFDeriv ℝ j (fun y' => χE y' * ψ y') y‖ ≤
          ((2 ^ m_ord : ℝ) * (C_rad * (2 ^ m_ord : ℝ)) * B) * (4 * W) ^ (-(j : ℝ)) := fun j hj y =>
      norm_iteratedFDeriv_mul_rescaled (by positivity) (by positivity) hB hχE_cd hψ_cd hχE_bd
        (fun i hi y' => (hψ_bd i hi y').trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ht4W.le (by simp)) hB))
        hj y
    have hRz_norm : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz, mul_one]
    have hc := hcore (R • z) (4 * W) ((2 ^ m_ord : ℝ) * (C_rad * (2 ^ m_ord : ℝ)) * B)
      (fun y => χE y * ψ y) hRz_norm (by linarith) le_rfl (by positivity) (hχE_cd.mul hψ_cd)
      (fun y hy => by
        have h2 : 2 ≤ ‖y - R • z‖ / (2 * W) := by rw [le_div_iff₀ (by positivity)]; linarith
        simp [χE, stressChi_zero_of_two_le h2])
      hprod_bd
    have hpow : (4 * W) ^ ((d : ℝ) - p) ≤ t ^ ((d : ℝ) - p) :=
      Real.rpow_le_rpow (by positivity) ht4W.le hdp_pos.le
    calc |ptsEvalOn d N N x E (fun y => χE y * ψ y)|
        ≤ C_core * ((2 ^ m_ord : ℝ) * (C_rad * (2 ^ m_ord : ℝ)) * B) * (4 * W) ^ ((d : ℝ) - p) := hc
      _ = (((2 ^ m_ord : ℝ) * (C_rad * (2 ^ m_ord : ℝ))) * C_core) * B * (4 * W) ^ ((d : ℝ) - p) := by ring
      _ ≤ C_cut * B * t ^ ((d : ℝ) - p) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) hpow (by positivity) (by positivity)

theorem clipped_count_eaBall {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (hp_hi : p < 1)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_ball : ℝ, 0 < C_ball ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        HasClippedCount d N N x p m_ord C_ball
          (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W) := by
  obtain ⟨C_cut, hC_cut, hcut⟩ := clipped_count_ellipsoidCut hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc 0
  refine ⟨C_cut, hC_cut, fun {_} {_} hcfg {_} hz {_} hUz {_} hW1 hWR => ?_⟩
  rw [eaBall_eq_ellipsoidCut_zero]
  exact hcut hcfg hz hUz hW1 hWR Fin.elim0 (fun k => k.elim0) (fun k => k.elim0)

theorem clipped_count_eaBall_compl {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (hp_hi : p < 1)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_cmp : ℝ, 0 < C_cmp ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        HasClippedCount d N N x p m_ord C_cmp
          (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)ᶜ := by
  obtain ⟨C_ball, hC_ball, hball⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  exact ⟨C_sc + C_ball, by linarith, fun {_} {_} hcfg {_} hz {_} hUz {_} hW1 hWR =>
    hasClippedCount_compl (hasClippedCount_univ hcfg) (hball hcfg hz hUz hW1 hWR)⟩


end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
