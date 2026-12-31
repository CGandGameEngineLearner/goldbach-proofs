import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedAux
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellBounds
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellBiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellCross

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

private lemma riesz_thin_short_bound {d N n₁ n₂ : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {s c_sep a_exp C_short C_tsp C_bp : ℝ}
    (hc_sep : 0 < c_sep) (hC_short : 0 < C_short) (hC_tsp : 0 < C_tsp) (hC_bp : 0 < C_bp)
    {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {E₁ E₂ : Set (Amb d)}
    (hE₁m : MeasurableSet E₁) (hE₂m : MeasurableSet E₂)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W δ : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hE₁_sub : ∀ y ∈ E₁, y ∈ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W ∧
      (1 - δ) * W ≤ ‖Part4aEqualAreaAndDiv.eaChartInv d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) y‖)
    (hE₂_sub : E₂ ⊆ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)
    (hsep₁ : ∀ i j : Fin n₁, i ≠ j →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) ∈ E₁ →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ j : Amb d) ∈ E₁ →
      c_sep ≤ ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ j : Amb d)‖)
    (hsep₂ : ∀ i j : Fin n₂, i ≠ j →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ i : Amb d) ∈ E₂ →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d) ∈ E₂ →
      c_sep ≤ ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ i : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d)‖)
    (hsep₁₂ : ∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) ∈ E₁ →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d) ∈ E₂ →
      c_sep ≤ ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d)‖)
    (hshort_bd : ∀ {E₁' E₂' : Set (Amb d)}, MeasurableSet E₁' → MeasurableSet E₂' →
      ∀ {M₁ M₂ V₁ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ V₁ →
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂' → R • (pts₂ j : Amb d) ∈ E₂' →
          c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
          R • (pts₁ i : Amb d) ∈ E₁' → R • (pts₂ j : Amb d) ∈ E₂' →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁' ∧
            ∃ y : S d, R • (y : Amb d) ∈ E₂' ∧ ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2)).card : ℝ) ≤ M₁ →
        ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂' ∧
            ∃ y : S d, R • (y : Amb d) ∈ E₁' ∧ ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2)).card : ℝ) ≤ M₂ →
        (N : ℝ) * (sigma d).real {y₁ : S d | R • (y₁ : Amb d) ∈ E₁' ∧
            ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂' ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2} ≤ V₁ →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁' E₂' (fun a b => shortRieszK s (a - b))| ≤
          C_short * (M₁ + M₂ + V₁))
    (htsp : ∀ (W' r' δ' : ℝ) (F : Finset (Ed d)),
      0 < W' → 0 < r' → r' ≤ 4 * W' → 0 ≤ δ' → δ' ≤ 1 / 2 →
      (∀ u ∈ F, (1 - δ') * W' ≤ ‖u‖ ∧ ‖u‖ ≤ W') →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → r' ≤ ‖a - b‖) →
      (F.card : ℝ) ≤ C_tsp * (δ' + r' / W') * (W' / r') ^ d)
    (hbp : ∀ {R' W' r' : ℝ}, 0 < R' → 0 < W' → W' ≤ Part4aEqualAreaAndDiv.c_ea d * R' →
      0 < r' → r' ≤ 4 * W' → ∀ A_n : Finset (S d),
        (∀ a ∈ A_n, R' • (a : Amb d) ∈ eaBall d z U R' W') →
        (∀ a ∈ A_n, ∀ b ∈ A_n, a ≠ b → r' ≤ ‖R' • (a : Amb d) - R' • (b : Amb d)‖) →
        (A_n.card : ℝ) ≤ C_bp * (W' / r') ^ d) :
    let r0 : ℝ := min (c_sep / 2) 1
    let vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
    let C_vol : ℝ := (sphereArea d)⁻¹ * (d : ℝ) * vol1
    let C_pk_d : ℝ := max (C_tsp * (1 / r0) ^ d) (2 * C_bp * (1 / r0) ^ d)
    let C_pk_e : ℝ := max (5 * C_tsp * (1 / r0) ^ d) (8 * C_bp * (1 / r0) ^ d)
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤
      (C_short * (2 * C_pk_d + C_vol + 2 * C_pk_e)) * (δ * W ^ d + energyErr d a_exp W) := by
  intro r0 vol1 C_vol C_pk_d C_pk_e
  set C_s : ℝ := C_short * (2 * C_pk_d + C_vol + 2 * C_pk_e)
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R :=
    hWR.trans_lt (mul_lt_mul_of_pos_right (by linarith) hR_pos)
  -- Step 2: Short-range bound via restricting `E₂` to `E₂'` (image of compact annulus in `Ed d`)
  set U_ann2 : Set (Ed d) := {u : Ed d | (1 - δ) * W - 4 ≤ ‖u‖ ∧ ‖u‖ ≤ W}
  set E₂' : Set (Amb d) := E₂ ∩ Part4aEqualAreaAndDiv.eaChart d z U R '' U_ann2
  have hE₂'_meas : MeasurableSet E₂' := by
    have hU2_closed : IsClosed U_ann2 :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hK_cpt : IsCompact U_ann2 :=
      (isCompact_closedBall (0 : Ed d) W).of_isClosed_subset hU2_closed (fun u hu => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu.2)
    obtain ⟨_, _, hchart_cd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0
    have hchart_cont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R) U_ann2 := fun u hu =>
      (hchart_cd hz hUz hR_pos (by
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hu.2])).1.continuousAt.continuousWithinAt
    exact hE₂m.inter (hK_cpt.image_of_continuousOn hchart_cont).isClosed.measurableSet
  have hshort_eq : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂' (fun a b => shortRieszK s (a - b)) := by
    refine ptsDoubleOn_congr_sets hd subset_rfl Set.inter_subset_left fun y₁ y₂ hy₁ hy₂ _ hne => ?_
    refine ⟨hy₁, hy₂, ?_⟩
    have hlt2 : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ < 2 := by
      by_contra hge; push Not at hge; exact hne (shortRieszK_zero_of_two_le s hge)
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := (hE₁_sub _ hy₁).1
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := hE₂_sub hy₂
    have hu₁W : ‖u₁‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
    have hu₂W : ‖u₂‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₂
    have hu₁_cb : u₁ ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; linarith
    have hu₂_cb : u₂ ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; linarith
    have hu₁_inv : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₁ : Amb d)) = u₁ := by
      rw [← hu₁_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu₁_cb
    have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hu₁_cb hu₂_cb).1
    rw [hu₁_eq, hu₂_eq] at hbil
    have htri := norm_add_le (u₁ - u₂) u₂
    rw [sub_add_cancel] at htri
    exact ⟨u₂, ⟨by linarith [hu₁_inv ▸ (hE₁_sub _ hy₁).2], hu₂W⟩, hu₂_eq⟩
  have hpack_thin : ∀ {n_p : ℕ} (pts_p : Fin n_p → S d) (E_p : Set (Amb d)) (δ' : ℝ),
      0 ≤ δ' → δ' ≤ δ + 4 / W →
      (∀ y ∈ E_p, y ∈ eaBall d z U R W ∧ (1 - δ') * W ≤ ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖) →
      (∀ i j : Fin n_p, i ≠ j → R • (pts_p i : Amb d) ∈ E_p → R • (pts_p j : Amb d) ∈ E_p →
        c_sep ≤ ‖R • (pts_p i : Amb d) - R • (pts_p j : Amb d)‖) →
      ((Finset.univ.filter (fun i : Fin n_p => R • (pts_p i : Amb d) ∈ E_p)).card : ℝ) ≤
        C_pk_d * δ * W ^ d + C_pk_e * W ^ ((d : ℝ) - 1) := by
    intro n_p pts_p E_p δ' hδ'0 hδ'le hEp hsep_p
    set I_p := Finset.univ.filter (fun i : Fin n_p => R • (pts_p i : Amb d) ∈ E_p)
    let uOf : Fin n_p → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts_p i : Amb d))
    have hI_u : ∀ i ∈ I_p, uOf i ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
        Part4aEqualAreaAndDiv.eaChart d z U R (uOf i) = R • (pts_p i : Amb d) ∧
        (1 - δ') * W ≤ ‖uOf i‖ ∧ ‖uOf i‖ ≤ W := by
      intro i hi
      have hP := hEp _ (Finset.mem_filter.mp hi).2
      obtain ⟨u, hu, hu_eq⟩ := hP.1
      have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hcb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith
      have hinv : uOf i = u := by
        dsimp only [uOf]; rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hcb
      exact ⟨hinv ▸ hcb, hinv ▸ hu_eq, hP.2, hinv ▸ huW⟩
    have hinj : Set.InjOn uOf (I_p : Set (Fin n_p)) := by
      intro i hi j hj hij; by_contra hne
      have hsep := hsep_p i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have heq : R • (pts_p i : Amb d) = R • (pts_p j : Amb d) := by
        rw [← (hI_u i hi).2.1, ← (hI_u j hj).2.1, hij]
      rw [heq, sub_self, norm_zero] at hsep; linarith
    by_cases hδ'half : δ' ≤ 1 / 2
    · set F_p : Finset (Ed d) := I_p.image uOf
      have hceq : I_p.card = F_p.card := (Finset.card_image_of_injOn hinj).symm
      rw [hceq]
      have hbd := htsp W r0 δ' F_p hW_pos hr0_pos (by linarith) hδ'0 hδ'half
        (fun u hu => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu; exact (hI_u i hi).2.2)
        (fun u hu v hv huv => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          have hne : i ≠ j := fun h => huv (congr_arg uOf h)
          have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (hI_u i hi).1 (hI_u j hj).1).2
          rw [(hI_u i hi).2.1, (hI_u j hj).2.1] at hbil
          have hsep := hsep_p i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
          have : r0 ≤ c_sep / 2 := min_le_left _ _
          linarith)
      refine hbd.trans ?_
      have hWr_pow : (W / r0) ^ d = (1 / r0) ^ d * W ^ d := by rw [div_pow, one_div, inv_pow]; ring
      have hWr_W : (1 / W) * (W / r0) ^ d = (1 / r0) ^ d * W ^ ((d : ℝ) - 1) := by
        obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, div_pow, div_pow, one_pow, pow_succ, pow_succ]
        field_simp [hW_pos.ne', hr0_pos.ne']
      have hWr_r0 : (r0 / W) * (W / r0) ^ d = (1 / r0) ^ (d - 1) * W ^ ((d : ℝ) - 1) := by
        obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
        simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
          div_pow, one_div, inv_pow, pow_succ]
        field_simp [hW_pos.ne', hr0_pos.ne']
      calc C_tsp * (δ' + r0 / W) * (W / r0) ^ d
          ≤ C_tsp * (δ + 4 / W + r0 / W) * (W / r0) ^ d := by
            have : δ' + r0 / W ≤ δ + 4 / W + r0 / W := by linarith
            gcongr
        _ = (C_tsp * (1 / r0) ^ d) * δ * W ^ d +
            (C_tsp * (1 / r0) ^ d * 4 + C_tsp * (1 / r0) ^ (d - 1)) * W ^ ((d : ℝ) - 1) := by
            have h1 : (4 / W) * (W / r0) ^ d = 4 * ((1 / W) * (W / r0) ^ d) := by ring
            calc C_tsp * (δ + 4 / W + r0 / W) * (W / r0) ^ d
                = C_tsp * δ * (W / r0) ^ d + C_tsp * ((4 / W) * (W / r0) ^ d) +
                  C_tsp * ((r0 / W) * (W / r0) ^ d) := by ring
              _ = (C_tsp * (1 / r0) ^ d) * δ * W ^ d +
                  (C_tsp * (1 / r0) ^ d * 4 + C_tsp * (1 / r0) ^ (d - 1)) * W ^ ((d : ℝ) - 1) := by
                  rw [h1, hWr_W, hWr_r0, hWr_pow]; ring
        _ ≤ C_pk_d * δ * W ^ d + C_pk_e * W ^ ((d : ℝ) - 1) := by
            have hle_d : C_tsp * (1 / r0) ^ d ≤ C_pk_d := le_max_left _ _
            have hle_e : C_tsp * (1 / r0) ^ d * 4 + C_tsp * (1 / r0) ^ (d - 1) ≤ C_pk_e := by
              have hr0_inv : 1 ≤ 1 / r0 := by rw [one_le_div hr0_pos]; exact hr0_le1
              have hpow_le : (1 / r0) ^ (d - 1) ≤ (1 / r0) ^ d :=
                pow_le_pow_right₀ hr0_inv (Nat.sub_le d 1)
              have h5 : C_tsp * (1 / r0) ^ d * 4 + C_tsp * (1 / r0) ^ (d - 1) ≤ 5 * C_tsp * (1 / r0) ^ d := by
                have := mul_le_mul_of_nonneg_left hpow_le hC_tsp.le; linarith
              exact h5.trans (le_max_left _ _)
            gcongr
    · push Not at hδ'half
      -- `1 / 2 < δ' ≤ δ + 4 / W`, so `1 ≤ 2 * δ + 8 / W`, use `eaBall_packing_le`
      set F_s : Finset (S d) := I_p.image pts_p
      have hinj_s : Set.InjOn pts_p (I_p : Set (Fin n_p)) := by
        intro i hi j hj hij; by_contra hne
        have hsep := hsep_p i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        rw [hij, sub_self, norm_zero] at hsep; linarith
      have hceq : I_p.card = F_s.card := (Finset.card_image_of_injOn hinj_s).symm
      rw [hceq]
      have hbd := hbp hR_pos hW_pos hW_lt_cea.le hr0_pos (by linarith) F_s
        (fun a ha => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact (hEp _ (Finset.mem_filter.mp hi).2).1)
        (fun a ha b hb hab => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          have hne : i ≠ j := fun h => hab (by rw [h])
          have hsep := hsep_p i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
          have : r0 ≤ c_sep := (min_le_left (c_sep / 2) 1).trans (by linarith)
          exact this.trans hsep)
      have h1_le : 1 ≤ 2 * δ + 8 / W := by
        have : 8 / W = 2 * (4 / W) := by ring
        linarith
      have hWr_pow : (W / r0) ^ d = (1 / r0) ^ d * W ^ d := by rw [div_pow, one_div, inv_pow]; ring
      have hW_split : W ^ d / W = W ^ ((d : ℝ) - 1) := by
        obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, pow_succ]
        field_simp [hW_pos.ne']
      calc (F_s.card : ℝ) ≤ C_bp * (W / r0) ^ d := hbd
        _ ≤ (2 * δ + 8 / W) * (C_bp * (1 / r0) ^ d * W ^ d) := by
            rw [hWr_pow]; nlinarith [show 0 ≤ C_bp * (1 / r0) ^ d * W ^ d by positivity]
        _ = (2 * C_bp * (1 / r0) ^ d) * δ * W ^ d + (8 * C_bp * (1 / r0) ^ d) * W ^ ((d : ℝ) - 1) := by
            have : (8 / W) * (C_bp * (1 / r0) ^ d * W ^ d) = (8 * C_bp * (1 / r0) ^ d) * (W ^ d / W) := by ring
            rw [add_mul, this, hW_split]; ring
        _ ≤ C_pk_d * δ * W ^ d + C_pk_e * W ^ ((d : ℝ) - 1) := by
            have hd_le : 2 * C_bp * (1 / r0) ^ d ≤ C_pk_d := le_max_right _ _
            have he_le : 8 * C_bp * (1 / r0) ^ d ≤ C_pk_e := le_max_right _ _
            gcongr
  -- Volume of `E₁` in `S_R^d` is `≤ C_vol * δ * W ^ d`
  have hvol1 : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁} ≤ C_vol * δ * W ^ d := by
    set U_ann : Set (Ed d) := {u : Ed d | (1 - δ) * W ≤ ‖u‖ ∧ ‖u‖ ≤ W}
    have hU_meas : MeasurableSet U_ann :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    let fdom : Amb d → ℝ := fun y => if y ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_ann then 1 else 0
    have hfdom_supp : ∀ y : Amb d,
        y ∉ Part4aEqualAreaAndDiv.eaChart d z U R '' Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
        fdom y = 0 := by
      intro y hy; dsimp only [fdom]; split_ifs with hm
      · exfalso; apply hy; obtain ⟨u, hu, rfl⟩ := hm
        exact ⟨u, by simp only [Metric.mem_ball, dist_zero_right]; linarith [hu.2], rfl⟩
      · rfl
    have hsub_dom : {y : S d | R • (y : Amb d) ∈ E₁} ⊆
        {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_ann} := by
      intro y hy
      have hP := hE₁_sub _ hy
      obtain ⟨u, hu, hu_eq⟩ := hP.1
      have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hcb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith
      have hinv : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)) = u := by
        rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hcb
      exact ⟨u, ⟨hinv ▸ hP.2, huW⟩, hu_eq⟩
    have hmeas_dom : MeasurableSet {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_ann} := by
      have hU_closed : IsClosed U_ann :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      have hK_cpt : IsCompact U_ann :=
        (isCompact_closedBall (0 : Ed d) W).of_isClosed_subset hU_closed (fun u hu => by
          simpa [Metric.mem_closedBall, dist_zero_right] using hu.2)
      obtain ⟨_, _, hchart_cd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0
      have hchart_cont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R) U_ann := fun u hu =>
        (hchart_cd hz hUz hR_pos (by
          simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hu.2])).1.continuousAt.continuousWithinAt
      exact (continuous_subtype_val.const_smul R).measurable
        (hK_cpt.image_of_continuousOn hchart_cont).isClosed.measurableSet
    have hreal_le : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁} ≤
        (N : ℝ) * ∫ y : S d, fdom (R • (y : Amb d)) ∂(sigma d) := by
      have hint_eq : ∫ y : S d, fdom (R • (y : Amb d)) ∂(sigma d) =
          (sigma d).real {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_ann} := by
        have hind : (fun y : S d => fdom (R • (y : Amb d))) =
            {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_ann}.indicator (fun _ => (1 : ℝ)) := by
          ext y; simp [fdom, Set.indicator]
        rw [hind, integral_indicator_const (1 : ℝ) hmeas_dom, smul_eq_mul, mul_one]
      rw [hint_eq]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub_dom (measure_ne_top (sigma d) _)) (Nat.cast_nonneg N)
    refine hreal_le.trans ?_
    rw [eaChart_N_sigma_integral hd hN hz hUz hfdom_supp]
    have hmeas_ball : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
        fdom (Part4aEqualAreaAndDiv.eaChart d z U R u) = U_ann.indicator (fun _ => (1 : ℝ)) u := by
      intro u hu
      have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
        Metric.ball_subset_closedBall hu
      have hiff : Part4aEqualAreaAndDiv.eaChart d z U R u ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_ann ↔
          u ∈ U_ann := by
        constructor
        · rintro ⟨u', hu', hu_eq⟩
          have hu'_cb : u' ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
            simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hu'.2]
          have huu' : u = u' := by
            rw [← Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb,
              ← Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu'_cb, hu_eq]
          exact huu' ▸ hu'
        · exact fun h => ⟨u, h, rfl⟩
      dsimp only [fdom]
      by_cases hmem : u ∈ U_ann
      · have hm' := hiff.mpr hmem
        rw [Set.indicator_of_mem hmem]; simp only [hm', ite_true]
      · have hm' : Part4aEqualAreaAndDiv.eaChart d z U R u ∉ Part4aEqualAreaAndDiv.eaChart d z U R '' U_ann :=
          fun h => hmem (hiff.mp h)
        rw [Set.indicator_of_notMem hmem]; simp only [hm', ite_false]
    have hfin_u : volume U_ann ≠ ⊤ :=
      ((measure_mono (fun u hu => by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2 :
        U_ann ⊆ Metric.closedBall (0 : Ed d) W)).trans_lt measure_closedBall_lt_top).ne
    have hint_ind : Integrable (U_ann.indicator (fun _ => (1 : ℝ))) (volume : Measure (Ed d)) :=
      (integrable_indicator_iff hU_meas).mpr (integrableOn_const hfin_u)
    have hint_le : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
        fdom (Part4aEqualAreaAndDiv.eaChart d z U R u) ≤ volume.real U_ann := by
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hmeas_ball]
      refine (setIntegral_le_integral (s := Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R))
        hint_ind (Eventually.of_forall fun u =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) u)).trans_eq ?_
      rw [integral_indicator_const (1 : ℝ) hU_meas, smul_eq_mul, mul_one]
    have hann := volume_sphere_annulus_ed_le d (by omega) (R1 := (1 - δ) * W) (R2 := W)
      (mul_nonneg (by linarith [hδ1]) hW_pos.le) (mul_le_of_le_one_left hW_pos.le (by linarith [hδ0]))
    have hW_pow : W ^ (d - 1) * (W - (1 - δ) * W) = δ * W ^ d := by
      obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.succ_sub_one, pow_succ]; ring
    calc (sphereArea d)⁻¹ * ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
          fdom (Part4aEqualAreaAndDiv.eaChart d z U R u)
        ≤ (sphereArea d)⁻¹ * volume.real U_ann :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sphereArea_pos d).le)
      _ ≤ (sphereArea d)⁻¹ * ((d : ℝ) * vol1 * W ^ (d - 1) * (W - (1 - δ) * W)) :=
          mul_le_mul_of_nonneg_left hann (inv_nonneg.mpr (sphereArea_pos d).le)
      _ = C_vol * δ * W ^ d := by
          rw [mul_assoc ((d : ℝ) * vol1), hW_pow]; dsimp only [C_vol]; ring
  have hshort_val : |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤
      C_s * (δ * W ^ d + energyErr d a_exp W) := by
    rw [hshort_eq]
    have hE₂'_prop : ∀ y ∈ E₂', y ∈ eaBall d z U R W ∧
        (1 - (δ + 4 / W)) * W ≤ ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖ := by
      intro y ⟨hy2, u, hu, hu_eq⟩
      refine ⟨hE₂_sub hy2, ?_⟩
      have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hu.2]
      have hinv : Part4aEqualAreaAndDiv.eaChartInv d z U R y = u := by
        rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb
      have h1 : (1 - (δ + 4 / W)) * W = (1 - δ) * W - 4 := by field_simp [hW_pos.ne']; ring
      rw [h1, hinv]; exact hu.1
    have hsubV : {y₁ : S d | R • (y₁ : Amb d) ∈ E₁ ∧
          ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂' ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2} ⊆
        {y : S d | R • (y : Amb d) ∈ E₁} := fun _ hy => hy.1
    have hbd := hshort_bd hE₁m hE₂'_meas
      (M₁ := C_pk_d * δ * W ^ d + C_pk_e * W ^ ((d : ℝ) - 1))
      (M₂ := C_pk_d * δ * W ^ d + C_pk_e * W ^ ((d : ℝ) - 1))
      (V₁ := C_vol * δ * W ^ d)
      (by positivity) (by positivity) (by have := sphereArea_pos d; positivity)
      (fun i j hij hi hj => hsep₂ i j hij hi.1 hj.1) (fun i j hij hi hj => hsep₁₂ i j hij hi hj.1)
      (by
        have h1 : (Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁ ∧
            ∃ y : S d, R • (y : Amb d) ∈ E₂' ∧ ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2)).card ≤
          (Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁)).card :=
          Finset.card_le_card fun i hi => by simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩
        have h2 := hpack_thin pts₁ E₁ δ hδ0 (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hW_pos.le]) hE₁_sub hsep₁
        exact (Nat.cast_le.mpr (by convert h1 using 2)).trans h2)
      (by
        have h1 : (Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂' ∧
            ∃ y : S d, R • (y : Amb d) ∈ E₁ ∧ ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2)).card ≤
          (Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂')).card :=
          Finset.card_le_card fun j hj => by simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩
        have h2 := hpack_thin pts₂ E₂' (δ + 4 / W) (by positivity) le_rfl hE₂'_prop (fun i j hij hi hj => hsep₂ i j hij hi.1 hj.1)
        exact (Nat.cast_le.mpr (by convert h1 using 2; all_goals (ext; simp))).trans h2)
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsubV (measure_ne_top (sigma d) _))
          (Nat.cast_nonneg N)).trans hvol1)
    have hW_le_E : W ^ ((d : ℝ) - 1) ≤ energyErr d a_exp W := by
      unfold energyErr
      simpa using mul_le_mul_of_nonneg_left (dyadicJ_ge_one a_exp W) (Real.rpow_pos_of_pos hW_pos ((d : ℝ) - 1)).le
    calc |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂' (fun a b => shortRieszK s (a - b))|
        ≤ C_short * ((C_pk_d * δ * W ^ d + C_pk_e * W ^ ((d : ℝ) - 1)) +
            (C_pk_d * δ * W ^ d + C_pk_e * W ^ ((d : ℝ) - 1)) + C_vol * δ * W ^ d) := hbd
      _ = C_short * (2 * C_pk_d + C_vol) * (δ * W ^ d) + C_short * (2 * C_pk_e) * W ^ ((d : ℝ) - 1) := by ring
      _ ≤ C_s * (δ * W ^ d) + C_s * energyErr d a_exp W := by
          have h1 : C_short * (2 * C_pk_d + C_vol) ≤ C_s := by
            dsimp only [C_s]
            have : 0 ≤ C_short * (2 * C_pk_e) := by positivity
            linarith
          have h2 : C_short * (2 * C_pk_e) ≤ C_s := by
            dsimp only [C_s]
            have := sphereArea_pos d
            have : 0 ≤ C_short * (2 * C_pk_d + C_vol) := by positivity
            linarith
          have h1' := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ * W ^ d)
          have h2' := (mul_le_mul_of_nonneg_left hW_le_E (by positivity : 0 ≤ C_short * (2 * C_pk_e))).trans
            (mul_le_mul_of_nonneg_right h2 (by unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity))
          linarith
      _ = C_s * (δ * W ^ d + energyErr d a_exp W) := by ring
  exact hshort_val

/-- Thin-shell Riesz `(S4)` bound for `E₁ ⊆ eaBall ∩ {(1 - δ) W ≤ ‖u‖}` and `E₂ ⊆ eaBall`. -/
theorem ptsDoubleOn_riesz_thin_shell_bound {d : ℕ} (hd : 2 ≤ d) {s p c_sep : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hc_sep : 0 < c_sep) (m : ℕ) :
    ∃ C_thin : ℝ, 0 < C_thin ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W δ : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : 0 ≤ δ) (_ : δ ≤ 1 / 2),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        (∀ y ∈ E₁, y ∈ eaBall d z U R W ∧ (1 - δ) * W ≤ ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖) →
        E₂ ⊆ eaBall d z U R W →
        (∀ i j : Fin n₁, i ≠ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₁ j : Amb d) ∈ E₁ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
          R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        HasClippedCount d N n₁ pts₁ p m C₁ E₁ →
        HasClippedCount d N n₂ pts₂ p m C₂ E₂ →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ‖a - b‖ ^ (-s))| ≤
          C_thin * (C₁ * C₂ + 1) * (δ * W ^ d + energyErr d a_exp W) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_pos : 0 < (d : ℝ) - s := by linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by linarith
  obtain ⟨C_short, hC_short, hshort_bd⟩ := ptsDoubleOn_shortRiesz_bound hd hs_pos hsd hc_sep
  obtain ⟨C_tsp, hC_tsp, htsp⟩ := thin_shell_packing_le hd
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  obtain ⟨C_rsh, hC_rsh, hrsh⟩ := rieszShellK_iteratedFDeriv_bound (d := d) s (2 * m)
  obtain ⟨C_sh, hC_sh, hsh⟩ := ptsDoubleOn_conv_shell_bound hd m
  set C_dy : ℝ := (1 - (2 : ℝ) ^ (-a_exp))⁻¹
  have hC_dy : 0 < C_dy := inv_pos.mpr (by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -a_exp < 0)])
  have hdy := dyadic_sum_rpow_neg (show -a_exp < 0 by linarith)
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_vol : ℝ := (sphereArea d)⁻¹ * (d : ℝ) * vol1
  set C_pk_d : ℝ := max (C_tsp * (1 / r0) ^ d) (2 * C_bp * (1 / r0) ^ d)
  set C_pk_e : ℝ := max (5 * C_tsp * (1 / r0) ^ d) (8 * C_bp * (1 / r0) ^ d)
  set C_net_d : ℝ := C_tsp * (2 : ℝ) ^ d
  set C_net_e : ℝ := max (C_tsp * (2 : ℝ) ^ (d - 1)) ((32 : ℝ) ^ (d - 1))
  set C_s : ℝ := C_short * (2 * C_pk_d + C_vol + 2 * C_pk_e)
  set C_md : ℝ := C_sh * C_rsh * C_net_d * C_dy
  set C_me : ℝ := 2 * C_sh * C_rsh * C_net_e
  set C_thin : ℝ := max C_s (max C_md C_me) + 1
  refine ⟨C_thin, by have := sphereArea_pos d; positivity,
    fun {N n₁ n₂} hN {pts₁ pts₂ C₁ C₂ E₁ E₂} {z} hz {U} hUz {W δ} hW1 hWR hδ0 hδ1 => ?_⟩
  intro R a_exp' hE₁_sub hE₂_sub hsep₁ hsep₂ hsep₁₂ hE₁ hE₂
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
    have h1 : Part4aEqualAreaAndDiv.c_ea' d / 32 * R < Part4aEqualAreaAndDiv.c_ea d * R :=
      mul_lt_mul_of_pos_right (by linarith) hR_pos
    exact hWR.trans_lt h1
  set M : ℕ := dyadicN W
  have h4W_le : 4 * W ≤ (2 : ℝ) ^ M := dyadicN_ge hW1
  have h2M_le : (2 : ℝ) ^ M ≤ 32 * W := dyadicN_le hW1
  -- Step 1: Decompose `‖a - b‖ ^ (-s)` on `E₁ × E₂` into `shortRieszK + ∑_{k < M} rieszShellK (2^(k+1))`
  have hcongr_tele : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ‖a - b‖ ^ (-s)) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
        (fun a b => shortRieszK s (a - b) + ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) := by
    refine ptsDoubleOn_congr (fun y₁ y₂ hy₁ hy₂ _ => ?_) hd
    have hd1 : ‖R • (y₁ : Amb d) - R • z‖ ≤ 2 * W := by
      have h1 := (hE₁_sub _ hy₁).1; rw [eaBall_eq_ellipsoidCut_zero] at h1
      exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 h1
    have hd2 : ‖R • (y₂ : Amb d) - R • z‖ ≤ 2 * W := by
      have h2 := hE₂_sub hy₂; rw [eaBall_eq_ellipsoidCut_zero] at h2
      exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 h2
    have hdist : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ (2 : ℝ) ^ M := by
      have htri := norm_sub_le (R • (y₁ : Amb d) - R • z) (R • (y₂ : Amb d) - R • z)
      have hsub : R • (y₁ : Amb d) - R • z - (R • (y₂ : Amb d) - R • z) =
          R • (y₁ : Amb d) - R • (y₂ : Amb d) := by abel
      rw [hsub] at htri; linarith
    exact riesz_telescoping hdist
  have hsh_int := integrable_riesz_prod_sigma (N := N) hd hN hsd hE₁.1 hE₂.1
    (K := fun a b => shortRieszK s (a - b))
    ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
    zero_le_one (fun a b => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)
  have hsum_cont : Continuous (Function.uncurry fun a b : Amb d =>
      ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) := by
    have heq : (Function.uncurry fun a b : Amb d => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) =
        fun p : Amb d × Amb d => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (p.1 - p.2) := rfl
    rw [heq]
    exact continuous_finsetSum _ fun k _ =>
      (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_fst.sub continuous_snd)
  have hsum_int := integrable_cont_prod_sigma (N := N) hE₁.1 hE₂.1 hsum_cont
  have hsplit : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ‖a - b‖ ^ (-s)) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) +
      ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) :=
    hcongr_tele.trans <|
      (ptsDoubleOn_add (K₁ := fun a b => shortRieszK s (a - b))
        (K₂ := fun a b => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))
        (fun i => hsh_int.1 (pts₁ i)) (fun i => hsum_int.1 (pts₁ i))
        (fun j => hsh_int.2.1 (pts₂ j)) (fun j => hsum_int.2.1 (pts₂ j))
        hsh_int.2.2 hsum_int.2.2).trans <|
      congr_arg (ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) + ·) <|
        ptsDoubleOn_finset_sum_cont hE₁.1 hE₂.1 (Finset.range M) (fun k a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))
          (fun k _ => (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_fst.sub continuous_snd))
  have hshort_val : |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤
      C_s * (δ * W ^ d + energyErr d a_exp W) :=
    riesz_thin_short_bound hd hN hc_sep hC_short hC_tsp hC_bp hE₁.1 hE₂.1 hz hUz hW1 hWR hδ0 hδ1
      hE₁_sub hE₂_sub hsep₁ hsep₂ hsep₁₂
      (fun {E₁' E₂'} hE1' hE2' {M₁ M₂ V₁} hM1 hM2 hV1 => hshort_bd hN hE1' hE2' hM1 hM2 hV1)
      htsp (fun {R' W' r'} hR' hW' hWcea hr' hr4W => hbp hz hUz hR' hW' hWcea hr' hr4W)
  -- Step 3: Dyadic shell sum via `ptsDoubleOn_conv_shell_bound` + `thin_shell_packing_le`
  have hshell_each : ∀ k ∈ Finset.range M,
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| ≤
        C_sh * C_rsh * C₁ * C₂ *
          (C_net_d * δ * W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp) +
           2 * C_net_e * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp)) := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    set rk : ℝ := (2 : ℝ) ^ (k + 1)
    have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
    have hrk_pos : 0 < rk := by linarith
    have hrk_le : rk ≤ 32 * W := (pow_le_pow_right₀ (by norm_num) hkM).trans h2M_le
    have h8rk_3R : 8 * rk ≤ 3 * R := by
      have h256 : 256 * W ≤ R := by
        have := mul_le_mul_of_nonneg_right hc'_le8 hR_pos.le
        linarith [hWR]
      linarith [hrk_le, h256]
    have hnet : ∀ A_n : Finset (S d),
        (∀ a ∈ A_n, a ∈ {y : S d | R • (y : Amb d) ∈ E₁ ∧
          ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk}) →
        (∀ a ∈ A_n, ∀ b ∈ A_n, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
        (A_n.card : ℝ) ≤ C_net_d * δ * (W / rk) ^ d + C_net_e * (W / rk) ^ (d - 1) := by
      intro A_n hAm hAs
      by_cases hrk8W : rk ≤ 8 * W
      · let uOf : S d → Ed d := fun a => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (a : Amb d))
        have hA_u : ∀ a ∈ A_n, uOf a ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
            Part4aEqualAreaAndDiv.eaChart d z U R (uOf a) = R • (a : Amb d) ∧
            (1 - δ) * W ≤ ‖uOf a‖ ∧ ‖uOf a‖ ≤ W := by
          intro a ha
          have hP := hE₁_sub _ (hAm a ha).1
          obtain ⟨u, hu, hu_eq⟩ := hP.1
          have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
          have hcb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
            simp only [Metric.mem_closedBall, dist_zero_right]; linarith
          have hinv : uOf a = u := by
            dsimp only [uOf]; rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hcb
          exact ⟨hinv ▸ hcb, hinv ▸ hu_eq, hP.2, hinv ▸ huW⟩
        have hinj : Set.InjOn uOf (A_n : Set (S d)) := by
          intro a ha b hb hab
          have hsm : R • (a : Amb d) = R • (b : Amb d) := by rw [← (hA_u a ha).2.1, ← (hA_u b hb).2.1, hab]
          exact Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' hsm)
        set F_n : Finset (Ed d) := A_n.image uOf
        have hceq : A_n.card = F_n.card := (Finset.card_image_of_injOn hinj).symm
        rw [hceq]
        have hbd := htsp W (rk / 2) δ F_n hW_pos (by positivity) (by linarith) hδ0 hδ1
          (fun u hu => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; exact (hA_u a ha).2.2)
          (fun u hu v hv huv => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
            have hab : a ≠ b := fun h => huv (congr_arg uOf h)
            have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (hA_u a ha).1 (hA_u b hb).1).2
            rw [(hA_u a ha).2.1, (hA_u b hb).2.1, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at hbil
            have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
            rw [mul_div_cancel₀ _ hR_pos.ne'] at hs; linarith)
        refine hbd.trans ?_
        have hdiv : W / (rk / 2) = 2 * (W / rk) := by field_simp [hrk_pos.ne']
        have hpow_sub : (rk / 2 / W) * (2 * (W / rk)) ^ d = (2 : ℝ) ^ (d - 1) * (W / rk) ^ (d - 1) := by
          obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
          simp only [Nat.succ_sub_one, mul_pow, div_pow, pow_succ]
          field_simp [hW_pos.ne', hrk_pos.ne']
        rw [hdiv]
        calc C_tsp * (δ + rk / 2 / W) * (2 * (W / rk)) ^ d
            = (C_tsp * (2 : ℝ) ^ d) * δ * (W / rk) ^ d +
              (C_tsp * (2 : ℝ) ^ (d - 1)) * (W / rk) ^ (d - 1) := by
              have h1 : (2 * (W / rk)) ^ d = (2 : ℝ) ^ d * (W / rk) ^ d := mul_pow _ _ _
              calc C_tsp * (δ + rk / 2 / W) * (2 * (W / rk)) ^ d
                  = C_tsp * δ * (2 * (W / rk)) ^ d + C_tsp * ((rk / 2 / W) * (2 * (W / rk)) ^ d) := by ring
                _ = (C_tsp * (2 : ℝ) ^ d) * δ * (W / rk) ^ d +
                    (C_tsp * (2 : ℝ) ^ (d - 1)) * (W / rk) ^ (d - 1) := by rw [hpow_sub, h1]; ring
          _ ≤ C_net_d * δ * (W / rk) ^ d + C_net_e * (W / rk) ^ (d - 1) := by
              have hle_e : C_tsp * (2 : ℝ) ^ (d - 1) ≤ C_net_e := le_max_left _ _
              gcongr
      · push Not at hrk8W
        have hcard1 : A_n.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          by_contra hab
          have ha' := (hE₁_sub _ (hAm a ha).1).1; have hb' := (hE₁_sub _ (hAm b hb).1).1
          rw [eaBall_eq_ellipsoidCut_zero] at ha' hb'
          have hda := ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 ha'
          have hdb := ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 hb'
          have htri := norm_sub_le (R • (a : Amb d) - R • z) (R • (b : Amb d) - R • z)
          have hsub : R • (a : Amb d) - R • z - (R • (b : Amb d) - R • z) = R • (a : Amb d) - R • (b : Amb d) := by abel
          rw [hsub] at htri
          have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
          rw [mul_div_cancel₀ _ hR_pos.ne'] at hs
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at htri
          linarith
        have h1 : (A_n.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ (d - 1) * (W / rk) ^ (d - 1) := by
          rw [← mul_pow]; refine one_le_pow₀ ?_; rw [mul_div_assoc', le_div_iff₀ hrk_pos]; linarith
        have hle_e : (32 : ℝ) ^ (d - 1) ≤ C_net_e := le_max_right _ _
        have hnn : 0 ≤ C_net_d * δ * (W / rk) ^ d := by positivity
        have hstep : (A_n.card : ℝ) ≤ C_net_e * (W / rk) ^ (d - 1) :=
          h1.trans (h32.trans (mul_le_mul_of_nonneg_right hle_e (by positivity)))
        linarith
    have hbd := hsh hN hp_pos.le hE₁ hE₂
      (r := rk) (M_H := C_rsh * rk ^ (-s)) (N_net := C_net_d * δ * (W / rk) ^ d + C_net_e * (W / rk) ^ (d - 1))
      hrk1 h8rk_3R (by positivity) (by positivity)
      ((rieszShellK_contDiff hrk_pos).of_le (WithTop.coe_le_coe.mpr le_top))
      (rieszShellK_zero s rk)
      (fun w hw => rieszShellK_supp hrk_pos (Or.inr hw.le))
      (fun j hj w => hrsh hrk_pos j hj w) hnet
    have hrk_le0 : rk ^ (-a_exp) ≤ ((2 : ℝ) ^ k) ^ (-a_exp) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by linarith)
    have hrk_le1 : rk ^ (1 - a_exp) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
      have h2p : rk = 2 * (2 : ℝ) ^ k := by dsimp only [rk]; rw [pow_succ']
      rw [h2p, Real.mul_rpow (by norm_num) (by positivity)]
      have h2le : (2 : ℝ) ^ (1 - a_exp) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - a_exp) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h2le (by positivity)
    have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
    refine hbd.trans ?_
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpow_d : (W / rk) ^ d = W ^ d * rk ^ (-(d : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast rk d, ← Real.rpow_neg hrk_pos.le]
    have hpow_d1 : (W / rk) ^ (d - 1) = W ^ ((d : ℝ) - 1) * rk ^ (1 - (d : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast W (d - 1), ← Real.rpow_natCast rk (d - 1),
        ← Real.rpow_neg hrk_pos.le, hd1]; congr 2; ring
    have hexp0 : rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)) = rk ^ (-a_exp) := by
      rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]; congr 1; dsimp only [a_exp]; ring
    have hexp1 : rk ^ (-s) * rk ^ (1 - (d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)) = rk ^ (1 - a_exp) := by
      rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]; congr 1; dsimp only [a_exp]; ring
    rw [hpow_d, hpow_d1]
    calc C_sh * C₁ * C₂ * (C_rsh * rk ^ (-s)) *
          (C_net_d * δ * (W ^ d * rk ^ (-(d : ℝ))) + C_net_e * (W ^ ((d : ℝ) - 1) * rk ^ (1 - (d : ℝ)))) *
          rk ^ (2 * ((d : ℝ) - p))
        = C_sh * C_rsh * C₁ * C₂ *
          (C_net_d * δ * W ^ d * (rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p))) +
           C_net_e * W ^ ((d : ℝ) - 1) * (rk ^ (-s) * rk ^ (1 - (d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)))) := by ring
      _ = C_sh * C_rsh * C₁ * C₂ *
          (C_net_d * δ * W ^ d * rk ^ (-a_exp) + C_net_e * W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp)) := by
          rw [hexp0, hexp1]
      _ ≤ C_sh * C_rsh * C₁ * C₂ *
          (C_net_d * δ * W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp) +
           2 * C_net_e * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hrk_le0 (by positivity))
            (by have := mul_le_mul_of_nonneg_left hrk_le1 (show 0 ≤ C_net_e * W ^ ((d : ℝ) - 1) by positivity); linarith))
            (by positivity)
  have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
  have hsum_bd : |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
      (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| ≤
      C_md * C₁ * C₂ * (δ * W ^ d) + C_me * C₁ * C₂ * energyErr d a_exp W := by
    have hJ : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a_exp) ≤ dyadicJ a_exp W := by
      unfold dyadicJ; linarith
    calc |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
            (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))|
        ≤ ∑ k ∈ Finset.range M, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
            (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M, (C_sh * C_rsh * C₁ * C₂ *
            (C_net_d * δ * W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp) +
             2 * C_net_e * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp))) := Finset.sum_le_sum hshell_each
      _ = (C_sh * C_rsh * C_net_d * C₁ * C₂ * (δ * W ^ d)) * ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (-a_exp) +
          (2 * C_sh * C_rsh * C_net_e * C₁ * C₂ * W ^ ((d : ℝ) - 1)) * ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (C_sh * C_rsh * C_net_d * C₁ * C₂ * (δ * W ^ d)) * C_dy +
          (2 * C_sh * C_rsh * C_net_e * C₁ * C₂ * W ^ ((d : ℝ) - 1)) * dyadicJ a_exp W := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hdy M) (by positivity))
            (mul_le_mul_of_nonneg_left hJ (by positivity))
      _ = C_md * C₁ * C₂ * (δ * W ^ d) + C_me * C₁ * C₂ * energyErr d a_exp W := by
          unfold energyErr; dsimp only [C_md, C_me]; ring
  have hE_nn : 0 ≤ energyErr d a_exp W := by
    unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
  have hCs_le : C_s ≤ C_thin := (le_max_left _ _).trans (by dsimp only [C_thin]; linarith)
  have hCmd_le : C_md ≤ C_thin := ((le_max_left _ _).trans (le_max_right _ _)).trans (by dsimp only [C_thin]; linarith)
  have hCme_le : C_me ≤ C_thin := ((le_max_right _ _).trans (le_max_right _ _)).trans (by dsimp only [C_thin]; linarith)
  have ha_eq : a_exp' = a_exp := rfl
  rw [hsplit, ha_eq]
  calc |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) +
          ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))|
      ≤ |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| +
        |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| :=
        abs_add_le _ _
    _ ≤ C_s * (δ * W ^ d + energyErr d a_exp W) +
        (C_md * C₁ * C₂ * (δ * W ^ d) + C_me * C₁ * C₂ * energyErr d a_exp W) := by linarith
    _ ≤ C_thin * (δ * W ^ d + energyErr d a_exp W) +
        C_thin * (C₁ * C₂) * (δ * W ^ d + energyErr d a_exp W) := by
        have h1 := mul_le_mul_of_nonneg_right hCs_le (by positivity : 0 ≤ δ * W ^ d + energyErr d a_exp W)
        have h2 := mul_le_mul_of_nonneg_right hCmd_le (by positivity : 0 ≤ C₁ * C₂ * (δ * W ^ d))
        have h3 := mul_le_mul_of_nonneg_right hCme_le (by positivity : 0 ≤ C₁ * C₂ * energyErr d a_exp W)
        linarith
    _ = C_thin * (C₁ * C₂ + 1) * (δ * W ^ d + energyErr d a_exp W) := by ring

/-- Single-point near-zone Riesz potential bound:
`|ptsEvalOn ... E (fun b => stressChi (‖R•a - b‖ / 2^(dyadicN W)) * ‖R•a - b‖^(-s))| ≤ C * (C_E + 1) * logFactor p α W`. -/
theorem ptsEvalOn_riesz_near_bound {d : ℕ} (hd : 2 ≤ d) {s p c_sep : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hc_sep : 0 < c_sep) (m : ℕ) :
    ∃ C_pot : ℝ, 0 < C_pot ∧
      ∀ {N n : ℕ} (_ : 2 ≤ N) {pts : Fin n → S d} {C_E : ℝ} {E : Set (Amb d)}
        (_ : HasClippedCount d N n pts p m C_E E)
        {W : ℝ} (_ : 1 ≤ W) (_ : 64 * W ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (a : S d),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ i j : Fin n, i ≠ j → R • (pts i : Amb d) ∈ E → R • (pts j : Amb d) ∈ E →
          c_sep ≤ ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) →
        (∀ i : Fin n, pts i ≠ a → R • (pts i : Amb d) ∈ E →
          c_sep ≤ ‖R • (a : Amb d) - R • (pts i : Amb d)‖) →
        |ptsEvalOn d N n pts E (fun b => stressChi (‖R • (a : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) *
          ‖R • (a : Amb d) - b‖ ^ (-s))| ≤ C_pot * (C_E + 1) * logFactor p ((d : ℝ) - s) W := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_int, hC_int, hint_bd⟩ := shortRieszK_integral_bound hd hs_pos hsd
  obtain ⟨C_sum, hC_sum, hsum_bd⟩ := shortRieszK_sum_bound hd hs_pos hc_sep
  obtain ⟨C_sh_pot, hC_sh_pot, hsh_pot⟩ := ptsEvalOn_riesz_shells_bound hd hs_gt hsd hp_lo m
  set C_pot : ℝ := max (C_sum + C_int) C_sh_pot
  refine ⟨C_pot, by positivity, fun {N n} hN {pts C_E E} hE {W} hW1 h64W a => ?_⟩
  intro R hsep hsep_a
  set M : ℕ := dyadicN W
  have hpt : (fun b : Amb d => stressChi (‖R • (a : Amb d) - b‖ / (2 : ℝ) ^ M) * ‖R • (a : Amb d) - b‖ ^ (-s)) =
      fun b => shortRieszK s (R • (a : Amb d) - b) +
        ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b) := by
    ext b; unfold shortRieszK rieszShellK
    rw [← Finset.sum_mul, ← add_mul, shellBump_telescoping ‖R • (a : Amb d) - b‖ M]
  have hsh_int : Integrable (fun y : S d => E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b))
      (R • (y : Amb d))) (sigma d) :=
    (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ hE.1
      (K := fun x y => shortRieszK s (x - y))
      ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
      zero_le_one (fun x y => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 a
  have hsum_int : Integrable (fun y : S d => E.indicator (fun b =>
      ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b)) (R • (y : Amb d))) (sigma d) :=
    integrable_ite_sigma (N := N) hE.1 (continuous_finsetSum _ fun k _ =>
      (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_const.sub continuous_id))
  rw [hpt, ptsEvalOn_add hsh_int hsum_int]
  have hshort_bd : |ptsEvalOn d N n pts E (fun b => shortRieszK s (R • (a : Amb d) - b))| ≤ C_sum + C_int := by
    unfold ptsEvalOn; dsimp only
    have hsum_le : |∑ i : Fin n, E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b)) (R • (pts i : Amb d))| ≤
        C_sum := by
      have hnn : 0 ≤ ∑ i : Fin n, E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b)) (R • (pts i : Amb d)) :=
        Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _
      rw [abs_of_nonneg hnn]
      set I_e := Finset.univ.filter (fun i : Fin n => R • (pts i : Amb d) ∈ E)
      let pts_sub : Fin I_e.card → S d := fun k => pts (I_e.equivFin.symm k).1
      have hsep_sub : ∀ k₁ k₂ : Fin I_e.card, k₁ ≠ k₂ →
          c_sep ≤ ‖R • (pts_sub k₁ : Amb d) - R • (pts_sub k₂ : Amb d)‖ := fun k₁ k₂ hne =>
        hsep _ _ (fun h => hne (I_e.equivFin.symm.injective (Subtype.ext h)))
          (Finset.mem_filter.mp (I_e.equivFin.symm k₁).2).2
          (Finset.mem_filter.mp (I_e.equivFin.symm k₂).2).2
      have hle1 : (∑ i : Fin n, E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b)) (R • (pts i : Amb d))) =
          ∑ k : Fin I_e.card, shortRieszK s (R • (a : Amb d) - R • (pts_sub k : Amb d)) := by
        have hf : (∑ i : Fin n, E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b)) (R • (pts i : Amb d))) =
            ∑ i ∈ I_e, shortRieszK s (R • (a : Amb d) - R • (pts i : Amb d)) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : R • (pts i : Amb d) ∈ E
          · simp [hi]
          · simp [hi]
        rw [hf, ← Finset.sum_coe_sort I_e]
        exact Fintype.sum_equiv I_e.equivFin
          (fun i : I_e => shortRieszK s (R • (a : Amb d) - R • (pts i.1 : Amb d)))
          (fun k : Fin I_e.card => shortRieszK s (R • (a : Amb d) - R • (pts_sub k : Amb d)))
          (fun i => by simp [pts_sub])
      rw [hle1]
      refine (Finset.sum_le_sum fun k _ => ?_).trans (hsum_bd hN hsep_sub a)
      by_cases hne : pts_sub k ≠ a
      · have hE_k : R • (pts_sub k : Amb d) ∈ E := (Finset.mem_filter.mp (I_e.equivFin.symm k).2).2
        have hsa : c_sep ≤ ‖R • (a : Amb d) - R • (pts_sub k : Amb d)‖ := hsep_a (I_e.equivFin.symm k).1 hne hE_k
        split_ifs with h
        · exact le_rfl
        · exfalso; exact h ⟨hne, hsa⟩
      · push Not at hne
        rw [hne]; simp [shortRieszK_self hs_pos]
    have hint_le : |(N : ℝ) * ∫ y : S d, E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b))
        (R • (y : Amb d)) ∂(sigma d)| ≤ C_int := by
      have hnn : 0 ≤ ∫ y : S d, E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b))
          (R • (y : Amb d)) ∂(sigma d) :=
        integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_of_nonneg hnn]
      have hall_int : Integrable (fun y : S d => shortRieszK s (R • (a : Amb d) - R • (y : Amb d))) (sigma d) := by
        have hr := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
          (K := fun x y => shortRieszK s (x - y))
          ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
            ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
          zero_le_one (fun x y => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 a
        simpa only [Set.indicator_univ] using hr
      have hle := integral_mono hsh_int hall_int fun y => by
        by_cases hy : R • (y : Amb d) ∈ E
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]; exact shortRieszK_nonneg s _
      exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans (hint_bd hN a)
    have htri := abs_sub
      (∑ i : Fin n, E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b)) (R • (pts i : Amb d)))
      ((N : ℝ) * ∫ y : S d, E.indicator (fun b => shortRieszK s (R • (a : Amb d) - b)) (R • (y : Amb d)) ∂(sigma d))
    linarith
  have hshells_bd := hsh_pot hN hE hW1 h64W a
  have hlog_ge1 : 1 ≤ logFactor p ((d : ℝ) - s) W := by
    unfold logFactor; split_ifs
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
    · exact le_rfl
  have hCE := hE.2.1
  calc |ptsEvalOn d N n pts E (fun b => shortRieszK s (R • (a : Amb d) - b)) +
          ptsEvalOn d N n pts E (fun b => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b))|
      ≤ |ptsEvalOn d N n pts E (fun b => shortRieszK s (R • (a : Amb d) - b))| +
        |ptsEvalOn d N n pts E (fun b => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b))| :=
        abs_add_le _ _
    _ ≤ (C_sum + C_int) * 1 + C_sh_pot * C_E * logFactor p ((d : ℝ) - s) W := by linarith
    _ ≤ C_pot * logFactor p ((d : ℝ) - s) W + C_pot * C_E * logFactor p ((d : ℝ) - s) W := by
        have h1 : (C_sum + C_int) * 1 ≤ C_pot * logFactor p ((d : ℝ) - s) W :=
          mul_le_mul (le_max_left _ _) hlog_ge1 zero_le_one (by positivity)
        have h2 : C_sh_pot * C_E * logFactor p ((d : ℝ) - s) W ≤ C_pot * C_E * logFactor p ((d : ℝ) - s) W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hCE) (by linarith)
        linarith
    _ = C_pot * (C_E + 1) * logFactor p ((d : ℝ) - s) W := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

