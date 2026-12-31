import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DisplacementWeightsD8
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.WeightedSegments

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


/-! ## Section 2: Weighted Half-Segment Pointwise Bounds (`extSegBoxSeq` & `rwSegBoxSeq`) -/

set_option maxHeartbeats 1200000 in
/-- Weighted half-segment pointwise bound on `extSegBoxSeq` (both forward and backward!) from
midpoint splitting into two quarter-segments using `extSegBoxSeq_weighted_l1_le_D8` + `extSegBoxSeq_layDir_nash_le`. -/
theorem extSegBoxSeq_weighted_pt_le {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β A_big C_d7 C_D8 : ℝ}
    (hβ1 : 1 ≤ β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hA_nash : bt.A₀_nash ≤ A_big) (hLA : 100 * (A_big + 1) ≤ (L : ℝ))
    (hCD8 : 0 ≤ C_D8) (pMom : ℕ) (hpMom : 1 ≤ pMom)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
    (ω : SwCfg d L N bt.hd)
    (hGood : GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω)
    (hD8 : ∀ (dir' : Bool) (r₀ : Fin N) (u : Tor d L), u ∈ boxT x₀ (A_big - 2 * (d : ℝ)) →
      u ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
        (holeLayerDir dir' (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
      ∀ (R : ℕ), (R : ℝ) * β / (N : ℝ) ≤ 2 * β ^ ((d : ℝ) / 2) →
        ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
          (rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ (A_big - 2 * (d : ℝ))
            (layDir dir' (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl)) (liftT x₀ u)) ^ pMom ≤
          (C_D8 * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ)))) ^ pMom)
    (dir : Bool) (r₀ : Fin N) {R : ℕ} (hR4 : 4 ≤ R)
    (ht3 : 3 ≤ (R : ℝ) * β / (N : ℝ)) (ht_ub : (R : ℝ) * β / (N : ℝ) ≤ 2 * β ^ ((d : ℝ) / 2))
    {a_scale : ℝ} (ha_ge : β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ)) ≤ a_scale)
    {u v : Tor d L} (hu : u ∈ boxT x₀ (A_big - 2 * (d : ℝ))) (hv : v ∈ boxT x₀ (A_big - 2 * (d : ℝ)))
    (hu_nb : u ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
      (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω)
    (hv_nb : v ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
      (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) (2 * d * R)) ω) :
    let A : ℝ := A_big - 2 * (d : ℝ)
    let P := softPins d L N ∪ testPins s₀ T₀
    wtZ a_scale pMom x₀ v u *
      extSegBoxSeq hL bt.hd hN β P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) (2 * d * R) v u ≤
      2 * (2 : ℝ) ^ pMom * ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom *
        bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
  intro A P
  have hd := bt.hd
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha0 : 0 < a_scale := lt_of_lt_of_le (by positivity : (0 : ℝ) < β ^ ((1 : ℝ) / 4) + Real.sqrt _) ha_ge
  have hA_le_big : A ≤ A_big := by dsimp only [A]; linarith [show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity]
  have hLA_A : A + 1 < (L : ℝ) / 4 := by dsimp only [A]; linarith [bt.hA₀_nash, show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity]
  have hbox_sub : boxT (L := L) x₀ A ⊆ boxT (L := L) x₀ A_big := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hA_le_big⟩
  -- Split `R = R₁ + R₂` with `R₁ = R / 2`, `R₂ = R - R / 2`:
  let R₁ : ℕ := R / 2
  let R₂ : ℕ := R - R / 2
  have hR_split : R₁ + R₂ = R := Nat.add_sub_of_le (Nat.div_le_self R 2)
  have hR1_ge2 : 2 ≤ R₁ := by dsimp only [R₁]; omega
  have hR2_ge2 : 2 ≤ R₂ := by dsimp only [R₂]; omega
  have hR1_le : R₁ ≤ R := Nat.div_le_self R 2
  have hR2_le : R₂ ≤ R := Nat.sub_le R _
  have hR1_ge_R3 : (R : ℝ) / 3 ≤ (R₁ : ℝ) := by
    have : R ≤ 3 * R₁ := by dsimp only [R₁]; omega
    have hcast : (R : ℝ) ≤ 3 * (R₁ : ℝ) := by exact_mod_cast this
    linarith
  have hR2_ge_R3 : (R : ℝ) / 3 ≤ (R₂ : ℝ) := by
    have : R ≤ 3 * R₂ := by dsimp only [R₂]; omega
    have hcast : (R : ℝ) ≤ 3 * (R₂ : ℝ) := by exact_mod_cast this
    linarith
  have ht1_R1 : 1 ≤ (R₁ : ℝ) * β / (N : ℝ) := by
    have h1 : (R : ℝ) * β / (3 * (N : ℝ)) ≤ (R₁ : ℝ) * β / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN0]; linarith only [mul_le_mul_of_nonneg_right hR1_ge_R3 (mul_nonneg hβ0.le hN0.le)]
    have h2 : (R : ℝ) * β / (3 * (N : ℝ)) = ((R : ℝ) * β / (N : ℝ)) / 3 := by ring
    linarith
  have ht1_R2 : 1 ≤ (R₂ : ℝ) * β / (N : ℝ) := by
    have h1 : (R : ℝ) * β / (3 * (N : ℝ)) ≤ (R₂ : ℝ) * β / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN0]; linarith only [mul_le_mul_of_nonneg_right hR2_ge_R3 (mul_nonneg hβ0.le hN0.le)]
    have h2 : (R : ℝ) * β / (3 * (N : ℝ)) = ((R : ℝ) * β / (N : ℝ)) / 3 := by ring
    linarith
  have hneg_exp : -(d : ℝ) / 2 < 0 := by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; linarith
  have hrpow_R1 : ((R₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
    have hlo : ((R : ℝ) * β / (N : ℝ)) / 3 ≤ (R₁ : ℝ) * β / (N : ℝ) := by
      rw [div_right_comm, div_le_div_iff_of_pos_right hN0]; linarith only [mul_le_mul_of_nonneg_right hR1_ge_R3 hβ0.le]
    have h1 := (Real.rpow_le_rpow_iff_of_neg (by positivity) (by positivity) hneg_exp).mpr hlo
    refine h1.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
  have hrpow_R2 : ((R₂ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
    have hlo : ((R : ℝ) * β / (N : ℝ)) / 3 ≤ (R₂ : ℝ) * β / (N : ℝ) := by
      rw [div_right_comm, div_le_div_iff_of_pos_right hN0]; linarith only [mul_le_mul_of_nonneg_right hR2_ge_R3 hβ0.le]
    have h1 := (Real.rpow_le_rpow_iff_of_neg (by positivity) (by positivity) hneg_exp).mpr hlo
    refine h1.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
  -- Factor `extSegBoxSeq (2*d*R) = extSegBoxSeq (2*d*R₂) * extSegBoxSeq (2*d*R₁)`:
  set s_start := cycLayer s₀ (2 * d * r₀.val)
  obtain ⟨r_mid, hr_mid⟩ := holeLayerDir_round_eq_cycLayer hd hN dir s₀ r₀ R₁
  obtain ⟨r_end, hr_end⟩ := holeLayerDir_round_eq_cycLayer hd hN dir s₀ r₀ R
  set s_mid := cycLayer s₀ (2 * d * r_mid.val)
  set s_end := cycLayer s₀ (2 * d * r_end.val)
  have hlay_mid : (fun k => layDir dir s_start (2 * d * R₁ + k)) = layDir dir s_mid := by
    funext k; rw [layDir_shift, hr_mid]
  have hfac : extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R) v u =
      ∑ z ∈ boxT x₀ A,
        extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z *
        extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u := by
    rw [show 2 * d * R = 2 * d * R₁ + 2 * d * R₂ by rw [← Nat.mul_add, hR_split],
      extSegBoxSeq_add, hlay_mid, Matrix.mul_apply]
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    rw [extSegBoxSeq_eq_zero_of_not_mem_box hL hd hN β P ω x₀ A _ (show 1 ≤ 2 * d * R₁ from Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)) (Or.inl hz), mul_zero]
  -- Pointwise Nash bounds for the two half-segments (restricted to holes `z ∉ blockedAtLayer s_mid`):
  have hpt1 : ∀ z ∈ boxT x₀ A, z ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_start (2 * d * R₁)) ω →
      extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u ≤
        bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
    intro z hz hz_nb
    have h1 := extSegBoxSeq_mono_A hL hd hN hβ0 P ω x₀ hA_le_big (layDir dir s_start) (2 * d * R₁) z u
    have h2 := extSegBoxSeq_layDir_nash_le bt hL hN hβ1 hN_big hA_nash hLA s₀ T₀ x₀ ω hGood
      dir r₀ hR1_ge2 ht1_R1 (hbox_sub hu) (hbox_sub hz) hu_nb hz_nb
    have h3 := mul_le_mul_of_nonneg_left hrpow_R1 bt.hC_pt.le
    linarith only [h1, h2, h3]
  have hpt2 : ∀ z ∈ boxT x₀ A, z ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_start (2 * d * R₁)) ω →
      extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z ≤
        bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
    intro z hz hz_nb
    have hz_nb' : z ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_mid 0) ω := by
      have : holeLayerDir dir s_mid 0 = holeLayerDir dir s_start (2 * d * R₁) := by
        rw [← hr_mid, holeLayerDir_add, add_zero]
      rwa [this]
    have hv_nb' : v ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_mid (2 * d * R₂)) ω := by
      have : holeLayerDir dir s_mid (2 * d * R₂) = holeLayerDir dir s_start (2 * d * R) := by
        rw [← hr_mid, holeLayerDir_add, ← Nat.mul_add, hR_split]
      rwa [this]
    have h1 := extSegBoxSeq_mono_A hL hd hN hβ0 P ω x₀ hA_le_big (layDir dir s_mid) (2 * d * R₂) v z
    have h2 := extSegBoxSeq_layDir_nash_le bt hL hN hβ1 hN_big hA_nash hLA s₀ T₀ x₀ ω hGood
      dir r_mid hR2_ge2 ht1_R2 (hbox_sub hz) (hbox_sub hv) hz_nb' hv_nb'
    have h3 := mul_le_mul_of_nonneg_left hrpow_R2 bt.hC_pt.le
    linarith only [h1, h2, h3]
  -- Weighted `L¹` bounds for the two half-segments from `(D8)`:
  have hm1_time : ((2 * d * R₁ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) ≤ 2 * β ^ ((d : ℝ) / 2) := by
    have h1 : ((2 * d * R₁ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) = (R₁ : ℝ) * β / (N : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; push_cast; field_simp
    rw [h1]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hR1_le) hβ0.le) hN0.le).trans ht_ub
  have hm1_scale : β ^ ((1 : ℝ) / 4) + Real.sqrt (((2 * d * R₁ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ))) ≤ a_scale := by
    have h1 : ((2 * d * R₁ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) = (R₁ : ℝ) * β / (N : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; push_cast; field_simp
    rw [h1]
    refine le_trans (sum_mono_pair le_rfl (Real.sqrt_le_sqrt ?_)) ha_ge
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hR1_le) hβ0.le) hN0.le
  have hm2_time : ((2 * d * R₂ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) ≤ 2 * β ^ ((d : ℝ) / 2) := by
    have h1 : ((2 * d * R₂ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) = (R₂ : ℝ) * β / (N : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; push_cast; field_simp
    rw [h1]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hR2_le) hβ0.le) hN0.le).trans ht_ub
  have hm2_scale : β ^ ((1 : ℝ) / 4) + Real.sqrt (((2 * d * R₂ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ))) ≤ a_scale := by
    have h1 : ((2 * d * R₂ : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) = (R₂ : ℝ) * β / (N : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; push_cast; field_simp
    rw [h1]
    refine le_trans (sum_mono_pair le_rfl (Real.sqrt_le_sqrt ?_)) ha_ge
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hR2_le) hβ0.le) hN0.le
  have hL1_1 : ∑ z ∈ boxT x₀ A, wtZ a_scale pMom x₀ z u *
        extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u ≤
      ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom :=
    extSegBoxSeq_weighted_l1_le_D8 hL hd hN hβ1 s₀ T₀ ω x₀ hLA_A hCD8 dir pMom hpMom
      (hD8 dir) s_start hm1_time hm1_scale hu hu_nb
  have hL1_2 : ∑ z ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
        extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z ≤
      ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom := by
    have htr : ∀ z, extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z =
        extSegBoxSeq hL hd hN β P ω x₀ A (layDir (!dir) s_end) (2 * d * R₂) z v := by
      intro z
      have h1 := congrFun (congrFun (extSegBoxSeq_layDir_transpose hL hd hN β P ω x₀ A dir s_mid (2 * d * R₂)) z) v
      have h2 : holeLayerDir dir s_mid (2 * d * R₂) = s_end := by
        rw [← hr_mid, holeLayerDir_add, ← Nat.mul_add, hR_split, hr_end]
      rw [h2] at h1; simpa [Matrix.transpose_apply] using h1
    have hv_nb_rev : v ∉ blockedAtLayer hL hd hN P (holeLayerDir (!dir) s_end 0) ω := by
      have h0 : holeLayerDir (!dir) s_end 0 = s_end := by cases dir <;> simp [holeLayerDir, cycLayer_zero, cycLayerBack_zero]
      rw [h0, ← hr_end]; exact hv_nb
    simp_rw [htr, wtZ_symm a_scale pMom x₀ v]
    exact extSegBoxSeq_weighted_l1_le_D8 hL hd hN hβ1 s₀ T₀ ω x₀ hLA_A hCD8 (!dir) pMom hpMom
      (hD8 (!dir)) s_end hm2_time hm2_scale hv hv_nb_rev
  -- Combine via `wtZ_tri_add`:
  set M_pt : ℝ := bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)
  have hMpt_nn : 0 ≤ M_pt := by have := bt.hC_pt; dsimp only [M_pt]; positivity
  rw [hfac, Finset.mul_sum]
  calc ∑ z ∈ boxT x₀ A, wtZ a_scale pMom x₀ v u *
          (extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z *
           extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u)
      ≤ ∑ z ∈ boxT x₀ A, (2 : ℝ) ^ pMom * (wtZ a_scale pMom x₀ v z + wtZ a_scale pMom x₀ z u) *
          (extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z *
           extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u) := by
        apply Finset.sum_le_sum; intro z _
        exact mul_le_mul_of_nonneg_right (wtZ_tri_add ha0 pMom x₀ v z u)
          (mul_nonneg (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ v z)
            (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ z u))
    _ = (2 : ℝ) ^ pMom *
          ((∑ z ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
              extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z *
              extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u) +
           (∑ z ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z *
              (wtZ a_scale pMom x₀ z u *
               extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _; ring
    _ ≤ (2 : ℝ) ^ pMom *
          ((∑ z ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
              extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z * M_pt) +
           (∑ z ∈ boxT x₀ A, M_pt *
              (wtZ a_scale pMom x₀ z u *
               extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_mono_pair
        · apply Finset.sum_le_sum; intro z hz
          by_cases hzb : z ∈ blockedAtLayer hL hd hN P (holeLayerDir dir s_start (2 * d * R₁)) ω
          · rw [extSegBoxSeq_layDir_hole_zero hL hd hN β s₀ T₀ ω x₀ A dir s_start (2 * d * R₁) hu_nb hzb, mul_zero]
            exact mul_nonneg (mul_nonneg (wtZ_nonneg ha0 pMom x₀ v z)
              (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ v z)) hMpt_nn
          · exact mul_le_mul_of_nonneg_left (hpt1 z hz hzb)
              (mul_nonneg (wtZ_nonneg ha0 pMom x₀ v z) (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ v z))
        · apply Finset.sum_le_sum; intro z hz
          by_cases hzb : z ∈ blockedAtLayer hL hd hN P (holeLayerDir dir s_start (2 * d * R₁)) ω
          · rw [extSegBoxSeq_layDir_hole_zero hL hd hN β s₀ T₀ ω x₀ A dir s_start (2 * d * R₁) hu_nb hzb, mul_zero, mul_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right (hpt2 z hz hzb)
              (mul_nonneg (wtZ_nonneg ha0 pMom x₀ z u) (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ z u))
    _ = (2 : ℝ) ^ pMom * M_pt *
          ((∑ z ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
              extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_mid) (2 * d * R₂) v z) +
           (∑ z ∈ boxT x₀ A, wtZ a_scale pMom x₀ z u *
              extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) (2 * d * R₁) z u)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (2 : ℝ) ^ pMom * M_pt * (((1 + 4 * (d : ℝ)) + C_D8) ^ pMom + ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom) :=
        mul_le_mul_of_nonneg_left (sum_mono_pair hL1_2 hL1_1) (mul_nonneg (by positivity) hMpt_nn)
    _ = 2 * (2 : ℝ) ^ pMom * ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom * M_pt := by ring
    _ = _ := by dsimp only [M_pt]; ring

/-! ## Section 3: Weighted `L¹` Difference `(D9)` via `C_k = min E_k W_k` Matrix Telescope -/

set_option maxHeartbeats 1200000 in
/-- Entrywise minimum of `extLayerBox` and `rwLayerBox` at layer `s`. -/
def minLayerBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) : Matrix (Tor d L) (Tor d L) ℝ :=
  fun y x => min (extLayerBox hL hd hN β P ω x₀ A s y x) (rwLayerBox hd β x₀ A s y x)

set_option maxHeartbeats 1200000 in
/-- Synchronously killed walk matrix `S_k` built from `minLayerBox` starting at `S_0 = 1`. -/
def syncSegBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) : ℕ → Matrix (Tor d L) (Tor d L) ℝ
  | 0 => 1
  | k + 1 => minLayerBox hL hd hN β P ω x₀ A (lay k) * syncSegBox hL hd hN β P ω x₀ A lay k

set_option maxHeartbeats 1200000 in
lemma syncSegBox_bounds {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (lay : ℕ → Fin (numLayers d N)) (k : ℕ) (w u : Tor d L) :
    0 ≤ syncSegBox hL hd hN β P ω x₀ A lay k w u ∧
      syncSegBox hL hd hN β P ω x₀ A lay k w u ≤ rwSegBoxSeq hL hd hN β x₀ A lay k w u ∧
      syncSegBox hL hd hN β P ω x₀ A lay k w u ≤ extSegBoxSeq hL hd hN β P ω x₀ A lay k w u := by
  induction k generalizing w with
  | zero =>
    simp [syncSegBox, rwSegBoxSeq, extSegBoxSeq, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    change 0 ≤ (minLayerBox hL hd hN β P ω x₀ A (lay k) * syncSegBox hL hd hN β P ω x₀ A lay k) w u ∧
      (minLayerBox hL hd hN β P ω x₀ A (lay k) * syncSegBox hL hd hN β P ω x₀ A lay k) w u ≤
        (extLayerBox hL hd hN β Finset.univ (rwCfg (hd := hd)) x₀ A (lay k) *
          rwSegBoxSeq hL hd hN β x₀ A lay k) w u ∧
      (minLayerBox hL hd hN β P ω x₀ A (lay k) * syncSegBox hL hd hN β P ω x₀ A lay k) w u ≤
        (extLayerBox hL hd hN β P ω x₀ A (lay k) * extSegBoxSeq hL hd hN β P ω x₀ A lay k) w u
    simp only [Matrix.mul_apply, extLayerBox_univ_eq_rwLayerBox]
    have hmin_nn : ∀ z, 0 ≤ minLayerBox hL hd hN β P ω x₀ A (lay k) w z := by
      intro z; unfold minLayerBox extLayerBox rwLayerBox
      apply le_min
      · split_ifs
        · exact extLayerMat_nonneg hL hd hN hβ P ω (lay k) w z
        · exact le_rfl
      · split_ifs
        · rw [← extLayerMat_univ_eq_rwLayerMat hL hd hN β ω]
          exact extLayerMat_nonneg hL hd hN hβ Finset.univ ω (lay k) w z
        · exact le_rfl
    refine ⟨Finset.sum_nonneg (fun z _ => mul_nonneg (hmin_nn z) (ih z).1),
      Finset.sum_le_sum (fun z _ => mul_le_mul (min_le_right _ _) (ih z).2.1 (ih z).1
        (le_trans (hmin_nn z) (min_le_right _ _))),
      Finset.sum_le_sum (fun z _ => mul_le_mul (min_le_left _ _) (ih z).2.2 (ih z).1
        (le_trans (hmin_nn z) (min_le_left _ _)))⟩

set_option maxHeartbeats 1200000 in
lemma extSegBoxSeq_sub_syncSegBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (m : ℕ) :
    extSegBoxSeq hL hd hN β P ω x₀ A lay m - syncSegBox hL hd hN β P ω x₀ A lay m =
      ∑ k ∈ Finset.range m,
        extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) *
        (extLayerBox hL hd hN β P ω x₀ A (lay k) - minLayerBox hL hd hN β P ω x₀ A (lay k)) *
        syncSegBox hL hd hN β P ω x₀ A lay k := by
  induction m with
  | zero => simp [extSegBoxSeq, syncSegBox]
  | succ m ih =>
    change extLayerBox hL hd hN β P ω x₀ A (lay m) * extSegBoxSeq hL hd hN β P ω x₀ A lay m -
        minLayerBox hL hd hN β P ω x₀ A (lay m) * syncSegBox hL hd hN β P ω x₀ A lay m = _
    have hstep : extLayerBox hL hd hN β P ω x₀ A (lay m) * extSegBoxSeq hL hd hN β P ω x₀ A lay m -
        minLayerBox hL hd hN β P ω x₀ A (lay m) * syncSegBox hL hd hN β P ω x₀ A lay m =
        extLayerBox hL hd hN β P ω x₀ A (lay m) *
          (extSegBoxSeq hL hd hN β P ω x₀ A lay m - syncSegBox hL hd hN β P ω x₀ A lay m) +
        (extLayerBox hL hd hN β P ω x₀ A (lay m) - minLayerBox hL hd hN β P ω x₀ A (lay m)) *
          syncSegBox hL hd hN β P ω x₀ A lay m := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hstep, ih, Matrix.mul_sum, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl; intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 2
      have hsucc : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
      rw [hsucc]
      change extLayerBox hL hd hN β P ω x₀ A (lay m) *
          extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) =
        extLayerBox hL hd hN β P ω x₀ A (lay (k + 1 + (m - 1 - k))) *
          extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k)
      rw [show k + 1 + (m - 1 - k) = m by omega]
    · simp [extSegBoxSeq]

set_option maxHeartbeats 1200000 in
lemma rwSegBoxSeq_sub_syncSegBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (m : ℕ) :
    rwSegBoxSeq hL hd hN β x₀ A lay m - syncSegBox hL hd hN β P ω x₀ A lay m =
      ∑ k ∈ Finset.range m,
        rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) *
        (rwLayerBox hd β x₀ A (lay k) - minLayerBox hL hd hN β P ω x₀ A (lay k)) *
        syncSegBox hL hd hN β P ω x₀ A lay k := by
  induction m with
  | zero => simp [rwSegBoxSeq, extSegBoxSeq, syncSegBox]
  | succ m ih =>
    have h1 : rwSegBoxSeq hL hd hN β x₀ A lay (m + 1) =
        rwLayerBox hd β x₀ A (lay m) * rwSegBoxSeq hL hd hN β x₀ A lay m := by
      unfold rwSegBoxSeq; change extLayerBox hL hd hN β Finset.univ (rwCfg (hd := hd)) x₀ A (lay m) * _ = _
      rw [extLayerBox_univ_eq_rwLayerBox]
    have h2 : syncSegBox hL hd hN β P ω x₀ A lay (m + 1) =
        minLayerBox hL hd hN β P ω x₀ A (lay m) * syncSegBox hL hd hN β P ω x₀ A lay m := rfl
    rw [h1, h2]
    have hstep : rwLayerBox hd β x₀ A (lay m) * rwSegBoxSeq hL hd hN β x₀ A lay m -
        minLayerBox hL hd hN β P ω x₀ A (lay m) * syncSegBox hL hd hN β P ω x₀ A lay m =
        rwLayerBox hd β x₀ A (lay m) *
          (rwSegBoxSeq hL hd hN β x₀ A lay m - syncSegBox hL hd hN β P ω x₀ A lay m) +
        (rwLayerBox hd β x₀ A (lay m) - minLayerBox hL hd hN β P ω x₀ A (lay m)) *
          syncSegBox hL hd hN β P ω x₀ A lay m := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hstep, ih, Matrix.mul_sum, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl; intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 2
      have hsucc : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
      rw [hsucc]
      unfold rwSegBoxSeq
      change rwLayerBox hd β x₀ A (lay m) * _ =
        extLayerBox hL hd hN β Finset.univ (rwCfg (hd := hd)) x₀ A (lay (k + 1 + (m - 1 - k))) * _
      rw [extLayerBox_univ_eq_rwLayerBox]; rw [show k + 1 + (m - 1 - k) = m by omega]
    · simp [rwSegBoxSeq, extSegBoxSeq]

end
end TothOCW
