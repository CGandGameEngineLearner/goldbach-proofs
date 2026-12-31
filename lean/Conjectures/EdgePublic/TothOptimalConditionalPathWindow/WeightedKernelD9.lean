import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.WeightedDifference

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


/-! ## Section 4: Boxed Midpoint Splitting `(D10)` for `1 ≤ j ≤ 2 * ⌊D⌋` -/

set_option maxHeartbeats 1200000 in
/-- Boxed midpoint splitting bound (`(D10)` main term!) on `boxT x₀ A`:
for `1 ≤ j` with `j * β ≤ 2 * β^s`, `β ≥ 16`, and any `u, v ∈ T₀ ∩ boxT x₀ A`,
`wtZ (2*√(j*β)) P x₀ v u * cfgExp (1_{GoodExposureD7} * |K_box^j(v,u) - W_box^j(v,u)|) ≤ C * (j*β)^(-s) * (j * β^(1-s))`. -/
theorem weighted_midpoint_D10_box {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β q C₁ A_big C_d7 C_D8 : ℝ}
    (hβ16 : 16 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hA_nash : bt.A₀_nash ≤ A_big) (hLA : 100 * (A_big + 1) ≤ (L : ℝ))
    (hCd7_nn : 0 ≤ C_d7) (hCD8 : 0 ≤ C_D8) (pMom : ℕ) (hpMom : 1 ≤ pMom)
    (hBlk1 : ∀ (s : Fin (numLayers d N)) (x : Tor d L),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => x ∈ blockedEAt hL bt.hd hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL bt.hd hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
    (hD8_all : ∀ ω : SwCfg d L N bt.hd, GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω →
      ∀ (dir' : Bool) (r₀ : Fin N) (u : Tor d L), u ∈ boxT x₀ (A_big - 2 * (d : ℝ)) →
        u ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
          (holeLayerDir dir' (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
        ∀ (R : ℕ), (R : ℝ) * β / (N : ℝ) ≤ 2 * β ^ ((d : ℝ) / 2) →
          ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
            (rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ (A_big - 2 * (d : ℝ))
              (layDir dir' (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl)) (liftT x₀ u)) ^ pMom ≤
            (C_D8 * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ)))) ^ pMom)
    {j : ℕ} (hj1 : 1 ≤ j) (hj_ub : (j : ℝ) * β ≤ 2 * β ^ ((d : ℝ) / 2))
    {u v : Tor d L} (hu : u ∈ boxT x₀ (A_big - 2 * (d : ℝ))) (hv : v ∈ boxT x₀ (A_big - 2 * (d : ℝ)))
    (huT : u ∈ T₀) (hvT : v ∈ T₀) :
    let A : ℝ := A_big - 2 * (d : ℝ)
    let P := softPins d L N ∪ testPins s₀ T₀
    let C_wt : ℝ := ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom
    let C_pt : ℝ := 2 * (2 : ℝ) ^ pMom * C_wt * bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2)
    let C_d9 : ℝ := 48 * (d : ℝ) * (2 : ℝ) ^ pMom * C_wt ^ 2 * C₁
    wtZ (2 * Real.sqrt ((j : ℝ) * β)) pMom x₀ v u *
      cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        if GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω then
          |extSegBoxSeq hL bt.hd hN β P ω x₀ A (layDir false s₀) (2 * d * (j * N)) v u -
           rwSegBoxSeq hL bt.hd hN β x₀ A (layDir false s₀) (2 * d * (j * N)) v u|
        else 0) ≤
    (2 * C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * C_d9) *
      ((j : ℝ) * β) ^ (-(d : ℝ) / 2) * ((j : ℝ) * β ^ (1 - (d : ℝ) / 2)) := by
  intro A P C_wt C_pt C_d9
  have hd := bt.hd
  have hd3 := bt.hd3
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hN_ge : 8 * (d : ℝ) * β ≤ (N : ℝ) := hN_big
  have hN_ge24 : 24 ≤ N := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have : (24 : ℝ) ≤ (N : ℝ) := by linarith only [hN_ge,hβ16,mul_le_mul_of_nonneg_right hdR hβ0.le]
    exact_mod_cast this
  let a_sc : ℝ := 2 * Real.sqrt ((j : ℝ) * β)
  have ha0 : 0 < a_sc := by dsimp only [a_sc]; positivity
  -- Split `j * N = R₁ + R₂` with `R₁ = (j * N) / 2`, `R₂ = j * N - (j * N) / 2`:
  let R₁ : ℕ := (j * N) / 2
  let R₂ : ℕ := j * N - (j * N) / 2
  have hR_split : R₁ + R₂ = j * N := Nat.add_sub_of_le (Nat.div_le_self _ 2)
  have hjN_ge : 24 ≤ j * N := le_trans hN_ge24 (Nat.le_mul_of_pos_left N (by omega))
  have hR1_ge4 : 4 ≤ R₁ := by dsimp only [R₁]; omega
  have hR2_ge4 : 4 ≤ R₂ := by dsimp only [R₂]; omega
  have hR1_le : R₁ ≤ j * N := Nat.div_le_self _ 2
  have hR2_le : R₂ ≤ j * N := Nat.sub_le _ _
  have hR1_ge_third : ((j * N : ℕ) : ℝ) / 3 ≤ (R₁ : ℝ) := by
    have : j * N ≤ 3 * R₁ := by dsimp only [R₁]; omega
    have hcast : ((j * N : ℕ) : ℝ) ≤ 3 * (R₁ : ℝ) := by exact_mod_cast this
    linarith
  have hR2_ge_third : ((j * N : ℕ) : ℝ) / 3 ≤ (R₂ : ℝ) := by
    have : j * N ≤ 3 * R₂ := by dsimp only [R₂]; omega
    have hcast : ((j * N : ℕ) : ℝ) ≤ 3 * (R₂ : ℝ) := by exact_mod_cast this
    linarith
  have ht_R1_ge3 : 3 ≤ (R₁ : ℝ) * β / (N : ℝ) := by
    have h1 : (j : ℝ) * β / 3 ≤ (R₁ : ℝ) * β / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hN0]
      have hcast : (j : ℝ) * (N : ℝ) / 3 ≤ (R₁ : ℝ) := by simpa [Nat.cast_mul] using hR1_ge_third
      linarith only [mul_le_mul_of_nonneg_right hcast hβ0.le]
    linarith only [h1,hβ16,le_mul_of_one_le_left hβ0.le hj1R]
  have ht_R2_ge3 : 3 ≤ (R₂ : ℝ) * β / (N : ℝ) := by
    have h1 : (j : ℝ) * β / 3 ≤ (R₂ : ℝ) * β / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hN0]
      have hcast : (j : ℝ) * (N : ℝ) / 3 ≤ (R₂ : ℝ) := by simpa [Nat.cast_mul] using hR2_ge_third
      linarith only [mul_le_mul_of_nonneg_right hcast hβ0.le]
    linarith only [h1,hβ16,le_mul_of_one_le_left hβ0.le hj1R]
  have ht_R1_le : (R₁ : ℝ) * β / (N : ℝ) ≤ (j : ℝ) * β := by
    rw [div_le_iff₀ hN0]
    have : (R₁ : ℝ) ≤ (j : ℝ) * (N : ℝ) := by exact_mod_cast hR1_le
    linarith only [mul_le_mul_of_nonneg_right this hβ0.le]
  have ht_R2_le : (R₂ : ℝ) * β / (N : ℝ) ≤ (j : ℝ) * β := by
    rw [div_le_iff₀ hN0]
    have : (R₂ : ℝ) ≤ (j : ℝ) * (N : ℝ) := by exact_mod_cast hR2_le
    linarith only [mul_le_mul_of_nonneg_right this hβ0.le]
  have hscale_R1 : β ^ ((1 : ℝ) / 4) + Real.sqrt ((R₁ : ℝ) * β / (N : ℝ)) ≤ a_sc := by
    have h1 : β ^ ((1 : ℝ) / 4) ≤ Real.sqrt ((j : ℝ) * β) := by
      rw [Real.sqrt_eq_rpow]
      calc β ^ ((1 : ℝ) / 4) ≤ β ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        _ ≤ ((j : ℝ) * β) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hβ0.le (le_mul_of_one_le_left hβ0.le hj1R) (by norm_num)
    have h2 : Real.sqrt ((R₁ : ℝ) * β / (N : ℝ)) ≤ Real.sqrt ((j : ℝ) * β) := Real.sqrt_le_sqrt ht_R1_le
    dsimp only [a_sc]; linarith
  have hscale_R2 : β ^ ((1 : ℝ) / 4) + Real.sqrt ((R₂ : ℝ) * β / (N : ℝ)) ≤ a_sc := by
    have h1 : β ^ ((1 : ℝ) / 4) ≤ Real.sqrt ((j : ℝ) * β) := by
      rw [Real.sqrt_eq_rpow]
      calc β ^ ((1 : ℝ) / 4) ≤ β ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        _ ≤ ((j : ℝ) * β) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hβ0.le (le_mul_of_one_le_left hβ0.le hj1R) (by norm_num)
    have h2 : Real.sqrt ((R₂ : ℝ) * β / (N : ℝ)) ≤ Real.sqrt ((j : ℝ) * β) := Real.sqrt_le_sqrt ht_R2_le
    dsimp only [a_sc]; linarith
  have hneg_exp : -(d : ℝ) / 2 < 0 := by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; linarith
  have hrpow_R1 : ((R₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
    have hlo : ((j : ℝ) * β) / 3 ≤ (R₁ : ℝ) * β / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hN0]
      have hcast : (j : ℝ) * (N : ℝ) / 3 ≤ (R₁ : ℝ) := by simpa [Nat.cast_mul] using hR1_ge_third
      linarith only [mul_le_mul_of_nonneg_right hcast hβ0.le]
    have h1 := (Real.rpow_le_rpow_iff_of_neg (by positivity) (by positivity) hneg_exp).mpr hlo
    refine h1.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
  have hrpow_R2 : ((R₂ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) := by
    have hlo : ((j : ℝ) * β) / 3 ≤ (R₂ : ℝ) * β / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hN0]
      have hcast : (j : ℝ) * (N : ℝ) / 3 ≤ (R₂ : ℝ) := by simpa [Nat.cast_mul] using hR2_ge_third
      linarith only [mul_le_mul_of_nonneg_right hcast hβ0.le]
    have h1 := (Real.rpow_le_rpow_iff_of_neg (by positivity) (by positivity) hneg_exp).mpr hlo
    refine h1.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
  let r0_zero : Fin N := ⟨0, hN⟩
  have hs0_eq : cycLayer s₀ (2 * d * r0_zero.val) = s₀ := by simp [r0_zero, cycLayer_zero]
  obtain ⟨r_mid, hr_mid⟩ := holeLayerDir_round_eq_cycLayer hd hN false s₀ r0_zero R₁
  set s_mid := cycLayer s₀ (2 * d * r_mid.val)
  have hmid_eq : holeLayerDir false s₀ (2 * d * R₁) = s_mid := by rw [← hs0_eq]; exact hr_mid
  have hend_eq : holeLayerDir false s₀ (2 * d * (j * N)) = s₀ := by
    simp only [holeLayerDir, Bool.false_eq_true, ↓reduceIte]
    rw [show 2 * d * (j * N) = j * numLayers d N by unfold numLayers; ring, cycLayer_mul_numLayers]
  have hlay_mid : (fun k => layDir false s₀ (2 * d * R₁ + k)) = layDir false s_mid := by
    funext k; rw [layDir_shift, hmid_eq]
  have hmid_rev : holeLayerDir false s_mid (2 * d * R₂) = s₀ := by
    rw [← hmid_eq, holeLayerDir_add, ← Nat.mul_add, hR_split, hend_eq]
  -- Pointwise midpoint-splitting inequality for every `ω`:
  have hCpt_nn : 0 ≤ C_pt := by have := bt.hC_pt; dsimp only [C_pt, C_wt]; positivity
  set M_half : ℝ := C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2)
  have hMhalf_nn : 0 ≤ M_half := by dsimp only [M_half]; positivity
  -- Weighted pointwise bound on `W₁` (`rwSegBoxSeq (2*d*R₁) z u`) via `rwCfg`:
  have hW1_pt : ∀ z ∈ boxT x₀ A,
      wtZ a_sc pMom x₀ z u * rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u ≤ M_half := by
    intro z hz
    rw [← extSegBoxSeq_rwCfg_eq_rwSegBoxSeq hL hd hN β s₀ T₀ x₀ A (layDir false s₀) (2 * d * R₁)]
    have h1 := extSegBoxSeq_weighted_pt_le bt hL hN hβ1 hN_big hA_nash hLA hCD8 pMom hpMom
      s₀ T₀ x₀ (rwCfg (hd := hd)) (goodExposureD7_rwCfg bt hL hN hβ1 hCd7_nn s₀ T₀ x₀)
      (hD8_all (rwCfg (hd := hd)) (goodExposureD7_rwCfg bt hL hN hβ1 hCd7_nn s₀ T₀ x₀))
      false r0_zero hR1_ge4 ht_R1_ge3 (ht_R1_le.trans hj_ub) hscale_R1 hu hz
      (by rw [blockedAtLayer_rwCfg_empty]; exact Finset.notMem_empty _)
      (by rw [blockedAtLayer_rwCfg_empty]; exact Finset.notMem_empty _)
    rw [hs0_eq] at h1
    refine h1.trans ?_
    dsimp only [M_half, C_pt, C_wt]
    have hmul := mul_le_mul_of_nonneg_left hrpow_R1 (show 0 ≤ 2 * (2 : ℝ) ^ pMom * ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom *
      bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) by have := bt.hC_pt; positivity)
    linarith only [hmul]
  have hpt_split : ∀ ω : SwCfg d L N hd,
      wtZ a_sc pMom x₀ v u *
        (if GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω then
          |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * (j * N)) v u -
           rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * (j * N)) v u|
        else 0) ≤
      M_half * (if GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω then
          ∑ z ∈ boxT x₀ A, wtZ a_sc pMom x₀ z u *
            |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
             rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u| else 0) +
      M_half * (if GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω then
          ∑ z ∈ boxT x₀ A, wtZ a_sc pMom x₀ z v *
            |extSegBoxSeq hL hd hN β P ω x₀ A (layDir true s₀) (2 * d * R₂) z v -
             rwSegBoxSeq hL hd hN β x₀ A (layDir true s₀) (2 * d * R₂) z v| else 0) := by
    intro ω
    by_cases hGood : GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω
    · rw [if_pos hGood, if_pos hGood, if_pos hGood]
      -- Factor `K_j - W_j = K₂ * (K₁ - W₁) + (K₂ - W₂) * W₁` on `boxT x₀ A`:
      have hK_fac : extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * (j * N)) v u =
          ∑ z ∈ boxT x₀ A,
            extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z *
            extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u := by
        rw [show 2 * d * (j * N) = 2 * d * R₁ + 2 * d * R₂ by rw [← Nat.mul_add, hR_split],
          extSegBoxSeq_add, hlay_mid, Matrix.mul_apply]
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ hz
        rw [extSegBoxSeq_eq_zero_of_not_mem_box hL hd hN β P ω x₀ A _ (show 1 ≤ 2 * d * R₁ from Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)) (Or.inl hz), mul_zero]
      have hW_fac : rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * (j * N)) v u =
          ∑ z ∈ boxT x₀ A,
            rwSegBoxSeq hL hd hN β x₀ A (layDir false s_mid) (2 * d * R₂) v z *
            rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u := by
        unfold rwSegBoxSeq
        rw [show 2 * d * (j * N) = 2 * d * R₁ + 2 * d * R₂ by rw [← Nat.mul_add, hR_split],
          extSegBoxSeq_add, hlay_mid, Matrix.mul_apply]
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ hz
        rw [extSegBoxSeq_eq_zero_of_not_mem_box hL hd hN β Finset.univ (rwCfg (hd := hd)) x₀ A _ (show 1 ≤ 2 * d * R₁ from Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)) (Or.inl hz), mul_zero]
      have hK2_pt : ∀ z ∈ boxT x₀ A,
          z ∉ blockedAtLayer hL hd hN P s_mid ω →
          wtZ a_sc pMom x₀ v z * extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z ≤ M_half := by
        intro z hz hz_nb
        have hz_nb' : z ∉ blockedAtLayer hL hd hN P (holeLayerDir false s_mid 0) ω := by
          simpa [holeLayerDir, cycLayer_zero] using hz_nb
        have hv_nb' : v ∉ blockedAtLayer hL hd hN P (holeLayerDir false s_mid (2 * d * R₂)) ω := by
          rw [hmid_rev]; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hvT
        have h1 := extSegBoxSeq_weighted_pt_le bt hL hN hβ1 hN_big hA_nash hLA hCD8 pMom hpMom
          s₀ T₀ x₀ ω hGood (hD8_all ω hGood) false r_mid hR2_ge4 ht_R2_ge3 (ht_R2_le.trans hj_ub)
          hscale_R2 hz hv hz_nb' hv_nb'
        refine h1.trans ?_
        dsimp only [M_half, C_pt, C_wt]
        have hmul := mul_le_mul_of_nonneg_left hrpow_R2 (show 0 ≤ 2 * (2 : ℝ) ^ pMom * ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom *
          bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) by have := bt.hC_pt; positivity)
        linarith only [hmul]
      -- Also `K₂(v, z) = 0` when `z ∈ blockedAtLayer s_mid ω` (since `v ∉ blockedAtLayer s₀ ω` and `(K₂)ᵀ` preserves holes!):
      have hK2_zero_blk : ∀ z ∈ boxT x₀ A, z ∈ blockedAtLayer hL hd hN P s_mid ω →
          extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z = 0 := by
        intro z _ hzb
        have htr := congrFun (congrFun (extSegBoxSeq_layDir_transpose hL hd hN β P ω x₀ A false s_mid (2 * d * R₂)) z) v
        simp only [Matrix.transpose_apply, hmid_rev, Bool.not_false] at htr
        rw [htr]
        have hv_nb0 : v ∉ blockedAtLayer hL hd hN P (holeLayerDir true s₀ 0) ω := by
          simpa [holeLayerDir, cycLayerBack_zero] using testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hvT
        have hzb_end : z ∈ blockedAtLayer hL hd hN P (holeLayerDir true s₀ (2 * d * R₂)) ω := by
          have heq_l : holeLayerDir true s₀ (2 * d * R₂) = s_mid := by
            have h1 : cycLayer s_mid (2 * d * R₂) = s₀ := by simpa [holeLayerDir] using hmid_rev
            simp only [holeLayerDir, ↓reduceIte]
            have hiter : ∀ t : ℕ, cycLayerBack (cycLayer s_mid t) t = s_mid := by
              intro t; apply Fin.ext
              let S := numLayers d N; have hS : 0 < S := numLayers_pos hd hN
              simp only [cycLayer, cycLayerBack]
              have hle : t % S ≤ S := (Nat.mod_lt t hS).le
              have h1' : (s_mid.val + t) % S + S - t % S ≡ (s_mid.val + t) + (S - t % S) [MOD S] := by
                rw [show (s_mid.val + t) % S + S - t % S = (s_mid.val + t) % S + (S - t % S) by omega]
                exact (Nat.mod_modEq _ S).add_right _
              have h2' : (s_mid.val + t) + (S - t % S) + t % S = s_mid.val + t + S := by omega
              have h3' : s_mid.val + (t % S) ≡ s_mid.val + t [MOD S] := (Nat.mod_modEq t S).add_left _
              have h4' : (s_mid.val + t) + (S - t % S) + t % S ≡ s_mid.val + t % S [MOD S] := by
                rw [h2']; exact (by rw [Nat.ModEq, Nat.add_mod_right] : s_mid.val + t + S ≡ s_mid.val + t [MOD S]).trans h3'.symm
              have he := h1'.trans (Nat.ModEq.add_right_cancel' (t % S) h4')
              rw [Nat.ModEq, Nat.mod_eq_of_lt (show s_mid.val < S from s_mid.isLt)] at he
              exact he
            rw [← h1]; exact hiter (2 * d * R₂)
          rwa [heq_l]
        exact extSegBoxSeq_layDir_hole_zero hL hd hN β s₀ T₀ ω x₀ A true s₀ (2 * d * R₂) hv_nb0 hzb_end
      -- Rewrite `(K₂ - W₂) v z = (K₂ᵀ - W₂ᵀ) z v`:
      have hK2_tr : ∀ z, extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z =
          extSegBoxSeq hL hd hN β P ω x₀ A (layDir true s₀) (2 * d * R₂) z v := by
        intro z
        have h1 := congrFun (congrFun (extSegBoxSeq_layDir_transpose hL hd hN β P ω x₀ A false s_mid (2 * d * R₂)) z) v
        simp only [Matrix.transpose_apply, hmid_rev, Bool.not_false] at h1; exact h1
      have hW2_tr : ∀ z, rwSegBoxSeq hL hd hN β x₀ A (layDir false s_mid) (2 * d * R₂) v z =
          rwSegBoxSeq hL hd hN β x₀ A (layDir true s₀) (2 * d * R₂) z v := by
        intro z; unfold rwSegBoxSeq
        have h1 := congrFun (congrFun (extSegBoxSeq_layDir_transpose hL hd hN β Finset.univ (rwCfg (hd := hd)) x₀ A false s_mid (2 * d * R₂)) z) v
        simp only [Matrix.transpose_apply, hmid_rev, Bool.not_false] at h1; exact h1
      rw [hK_fac, hW_fac, ← Finset.sum_sub_distrib]
      have hdiff_split : ∀ z,
          extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z *
            extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
          rwSegBoxSeq hL hd hN β x₀ A (layDir false s_mid) (2 * d * R₂) v z *
            rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u =
          extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z *
            (extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
             rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u) +
          (extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z -
           rwSegBoxSeq hL hd hN β x₀ A (layDir false s_mid) (2 * d * R₂) v z) *
            rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u := fun _ => by ring
      simp_rw [hdiff_split]
      calc wtZ a_sc pMom x₀ v u * |∑ z ∈ boxT x₀ A, _|
          ≤ wtZ a_sc pMom x₀ v u * ∑ z ∈ boxT x₀ A,
              (extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z *
                |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
                 rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u| +
               |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z -
                rwSegBoxSeq hL hd hN β x₀ A (layDir false s_mid) (2 * d * R₂) v z| *
                rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u) := by
            apply mul_le_mul_of_nonneg_left _ (wtZ_nonneg ha0 pMom x₀ v u)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
            refine (abs_add_le _ _).trans (sum_mono_pair ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ v z)]
            · unfold rwSegBoxSeq; rw [abs_mul, abs_of_nonneg (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A _ _ z u)]
        _ = ∑ z ∈ boxT x₀ A, wtZ a_sc pMom x₀ v u *
              (extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z *
                |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
                 rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u| +
               |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z -
                rwSegBoxSeq hL hd hN β x₀ A (layDir false s_mid) (2 * d * R₂) v z| *
                rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u) := Finset.mul_sum _ _ _
        _ ≤ ∑ z ∈ boxT x₀ A, (wtZ a_sc pMom x₀ v z * wtZ a_sc pMom x₀ z u) *
              (extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z *
                |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
                 rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u| +
               |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z -
                rwSegBoxSeq hL hd hN β x₀ A (layDir false s_mid) (2 * d * R₂) v z| *
                rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u) :=
            Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (wtZ_submul ha0 pMom x₀ v z u)
              (add_nonneg (mul_nonneg (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ v z) (abs_nonneg _))
                (mul_nonneg (abs_nonneg _) (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A _ _ z u))))
        _ ≤ M_half * (∑ z ∈ boxT x₀ A, wtZ a_sc pMom x₀ z u *
                |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
                 rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u|) +
            M_half * (∑ z ∈ boxT x₀ A, wtZ a_sc pMom x₀ z v *
                |extSegBoxSeq hL hd hN β P ω x₀ A (layDir true s₀) (2 * d * R₂) z v -
                 rwSegBoxSeq hL hd hN β x₀ A (layDir true s₀) (2 * d * R₂) z v|) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_le_sum; intro z hz
            have h1 : (wtZ a_sc pMom x₀ v z * extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s_mid) (2 * d * R₂) v z) *
                (wtZ a_sc pMom x₀ z u * |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
                  rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u|) ≤
                M_half * (wtZ a_sc pMom x₀ z u * |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * R₁) z u -
                  rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u|) := by
              apply mul_le_mul_of_nonneg_right _ (mul_nonneg (wtZ_nonneg ha0 pMom x₀ z u) (abs_nonneg _))
              by_cases hzb : z ∈ blockedAtLayer hL hd hN P s_mid ω
              · rw [hK2_zero_blk z hz hzb, mul_zero]; exact hMhalf_nn
              · exact hK2_pt z hz hzb
            have h2 : (wtZ a_sc pMom x₀ z u * rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * R₁) z u) *
                (wtZ a_sc pMom x₀ z v * |extSegBoxSeq hL hd hN β P ω x₀ A (layDir true s₀) (2 * d * R₂) z v -
                  rwSegBoxSeq hL hd hN β x₀ A (layDir true s₀) (2 * d * R₂) z v|) ≤
                M_half * (wtZ a_sc pMom x₀ z v * |extSegBoxSeq hL hd hN β P ω x₀ A (layDir true s₀) (2 * d * R₂) z v -
                  rwSegBoxSeq hL hd hN β x₀ A (layDir true s₀) (2 * d * R₂) z v|) :=
              mul_le_mul_of_nonneg_right (hW1_pt z hz) (mul_nonneg (wtZ_nonneg ha0 pMom x₀ z v) (abs_nonneg _))
            rw [hK2_tr z, hW2_tr z, wtZ_symm a_sc pMom x₀ v z]
            rw [hK2_tr z, wtZ_symm a_sc pMom x₀ v z] at h1
            linarith only [h1, h2]
    · rw [if_neg hGood, if_neg hGood, if_neg hGood]; simp
  -- Take `cfgExp` of `hpt_split` and apply `weighted_l1_diff_D9` to BOTH halves:
  have hexp_mul : wtZ a_sc pMom x₀ v u * cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        if GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω then
          |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * (j * N)) v u -
           rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * (j * N)) v u|
        else 0) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => wtZ a_sc pMom x₀ v u *
        if GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω then
          |extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) (2 * d * (j * N)) v u -
           rwSegBoxSeq hL hd hN β x₀ A (layDir false s₀) (2 * d * (j * N)) v u|
        else 0) := (cfgExp_const_mul β q _ _).symm
  rw [hexp_mul]
  refine (cfgExp_mono hβ0 hN hq0 hq1 hpt_split).trans ?_
  rw [cfgExp_add, cfgExp_const_mul, cfgExp_const_mul]
  have hm1_eq : ((2 * d * R₁ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) = (R₁ : ℝ) * β / (N : ℝ) := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; push_cast; field_simp
  have hm2_eq : ((2 * d * R₂ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) = (R₂ : ℝ) * β / (N : ℝ) := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; push_cast; field_simp
  have hD9_1 := weighted_l1_diff_D9 bt hL hN hβ1 hq0 hq1 hN_big hLA hCD8 pMom hpMom hBlk1 hRet2
    s₀ T₀ x₀ hD8_all hCd7_nn false s₀ (m := 2 * d * R₁) (hm1_eq ▸ ht_R1_le.trans hj_ub)
    (hm1_eq ▸ hscale_R1) hu (fun ω => by simpa [holeLayerDir, cycLayer_zero] using testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω huT)
  have hD9_2 := weighted_l1_diff_D9 bt hL hN hβ1 hq0 hq1 hN_big hLA hCD8 pMom hpMom hBlk1 hRet2
    s₀ T₀ x₀ hD8_all hCd7_nn true s₀ (m := 2 * d * R₂) (hm2_eq ▸ ht_R2_le.trans hj_ub)
    (hm2_eq ▸ hscale_R2) hv (fun ω => by simpa [holeLayerDir, cycLayerBack_zero] using testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hvT)
  rw [hm1_eq] at hD9_1; rw [hm2_eq] at hD9_2
  have hCd9_nn : 0 ≤ C_d9 := by
    have hC1_nn : 0 ≤ C₁ := by
      have h0 := hBlk1 s₀ u
      have hnn : 0 ≤ cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => u ∈ blockedEAt hL hd hN s₀ ω) :=
        cfgProb_nonneg hβ0 hN hq0 hq1 _
      have hβs : 0 < β ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hβ0 _
      exact nonneg_of_mul_nonneg_left (hnn.trans h0) hβs
    dsimp only [C_d9, C_wt]; positivity
  have hsum_R : (R₁ : ℝ) * β / (N : ℝ) + (R₂ : ℝ) * β / (N : ℝ) = (j : ℝ) * β := by
    have : (R₁ : ℝ) + (R₂ : ℝ) = (j : ℝ) * (N : ℝ) := by exact_mod_cast hR_split
    have hNne : (N : ℝ) ≠ 0 := hN0.ne'
    calc (R₁ : ℝ) * β / (N : ℝ) + (R₂ : ℝ) * β / (N : ℝ) = ((R₁ : ℝ) + (R₂ : ℝ)) * β / (N : ℝ) := by ring
      _ = ((j : ℝ) * (N : ℝ)) * β / (N : ℝ) := by rw [this]
      _ = (j : ℝ) * β := by field_simp
  have hβ_pow : β * β ^ (-(d : ℝ) / 2) = β ^ (1 - (d : ℝ) / 2) := by
    calc β * β ^ (-(d : ℝ) / 2) = β ^ (1 : ℝ) * β ^ (-(d : ℝ) / 2) := by rw [Real.rpow_one]
      _ = β ^ (1 + (-(d : ℝ) / 2)) := (Real.rpow_add hβ0 1 _).symm
      _ = β ^ (1 - (d : ℝ) / 2) := by congr 1; ring
  calc M_half * _ + M_half * _
      ≤ M_half * (C_d9 * ((R₁ : ℝ) * β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) +
        M_half * (C_d9 * ((R₂ : ℝ) * β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) :=
        sum_mono_pair (mul_le_mul_of_nonneg_left hD9_1 hMhalf_nn) (mul_le_mul_of_nonneg_left hD9_2 hMhalf_nn)
    _ = M_half * C_d9 * ((R₁ : ℝ) * β / (N : ℝ) + (R₂ : ℝ) * β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by ring
    _ = M_half * C_d9 * ((j : ℝ) * β) * β ^ (-(d : ℝ) / 2) := by rw [hsum_R]
    _ = M_half * C_d9 * ((j : ℝ) * (β * β ^ (-(d : ℝ) / 2))) := by ring
    _ = (C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * C_d9) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) * ((j : ℝ) * β ^ (1 - (d : ℝ) / 2)) := by
        rw [hβ_pow]; dsimp only [M_half]; ring
    _ ≤ (2 * C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * C_d9) * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) * ((j : ℝ) * β ^ (1 - (d : ℝ) / 2)) := by
        have hnn : 0 ≤ C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * C_d9 * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) * ((j : ℝ) * β ^ (1 - (d : ℝ) / 2)) := by
          positivity
        linarith only [hnn]

end
end TothOCW
