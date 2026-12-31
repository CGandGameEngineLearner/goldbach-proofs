import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.WeightedPointwise

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


set_option maxHeartbeats 1200000 in
private lemma weight_entry {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ0 : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (lay : ℕ → Fin (numLayers d N)) (m : ℕ) (u : Tor d L) : ∀ v ∈ boxT x₀ A,
    |extSegBoxSeq hL hd hN β P ω x₀ A lay m v u - rwSegBoxSeq hL hd hN β x₀ A lay m v u| ≤
    ∑ k ∈ Finset.range m, ∑ w ∈ boxT x₀ A, ∑ z ∈ boxT x₀ A,
      (extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
        (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) +
       rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
        (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w)) *
      syncSegBox hL hd hN β P ω x₀ A lay k w u := by
  intro v _
  have hdiff_eq : extSegBoxSeq hL hd hN β P ω x₀ A lay m v u - rwSegBoxSeq hL hd hN β x₀ A lay m v u =
      (extSegBoxSeq hL hd hN β P ω x₀ A lay m - syncSegBox hL hd hN β P ω x₀ A lay m) v u -
      (rwSegBoxSeq hL hd hN β x₀ A lay m - syncSegBox hL hd hN β P ω x₀ A lay m) v u := by
    simp only [Matrix.sub_apply]; ring
  rw [hdiff_eq, extSegBoxSeq_sub_syncSegBox, rwSegBoxSeq_sub_syncSegBox]
  -- Both sums are nonneg entrywise, so `|A| + |B| = A + B`!
  have hA_nn : ∀ k ∈ Finset.range m,
      0 ≤ (extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) *
        (extLayerBox hL hd hN β P ω x₀ A (lay k) - minLayerBox hL hd hN β P ω x₀ A (lay k)) *
        syncSegBox hL hd hN β P ω x₀ A lay k) v u := by
    intro k _
    simp only [Matrix.mul_apply, Matrix.sub_apply]
    apply Finset.sum_nonneg; intro w _
    apply mul_nonneg _ (syncSegBox_bounds hL hd hN hβ0 P ω x₀ A lay k w u).1
    apply Finset.sum_nonneg; intro z _
    exact mul_nonneg (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ v z)
      (sub_nonneg.mpr (min_le_left _ _))
  have hB_nn : ∀ k ∈ Finset.range m,
      0 ≤ (rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) *
        (rwLayerBox (L := L) hd β x₀ A (lay k) - minLayerBox hL hd hN β P ω x₀ A (lay k)) *
        syncSegBox hL hd hN β P ω x₀ A lay k) v u := by
    intro k _
    simp only [Matrix.mul_apply, Matrix.sub_apply]
    apply Finset.sum_nonneg; intro w _
    apply mul_nonneg _ (syncSegBox_bounds hL hd hN hβ0 P ω x₀ A lay k w u).1
    apply Finset.sum_nonneg; intro z _
    exact mul_nonneg (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A _ _ v z)
      (sub_nonneg.mpr (min_le_right _ _))
  simp only [Matrix.sum_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Finset.sum_nonneg hA_nn), abs_of_nonneg (Finset.sum_nonneg hB_nn),
    ← Finset.sum_add_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl; intro k _
  simp only [Matrix.mul_apply, Matrix.sub_apply]
  rw [← Finset.sum_add_distrib]
  have hbox_w : ∀ w : Tor d L, w ∉ boxT x₀ A →
      (∑ z : Tor d L, extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
        (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w)) *
        syncSegBox hL hd hN β P ω x₀ A lay k w u +
      (∑ z : Tor d L, rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
        (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w)) *
        syncSegBox hL hd hN β P ω x₀ A lay k w u = 0 := by
    intro w hw
    have h1 : ∀ z, extLayerBox hL hd hN β P ω x₀ A (lay k) z w = 0 := fun z => by simp [extLayerBox, hw]
    have h2 : ∀ z, rwLayerBox (L := L) hd β x₀ A (lay k) z w = 0 := fun z => by simp [rwLayerBox, hw]
    have h3 : ∀ z, minLayerBox hL hd hN β P ω x₀ A (lay k) z w = 0 := fun z => by
      unfold minLayerBox; rw [h1 z, h2 z, min_self]
    simp [h1, h2, h3]
  rw [← Finset.sum_subset (Finset.subset_univ (boxT x₀ A)) (fun w _ hw => hbox_w w hw)]
  apply Finset.sum_congr rfl; intro w _
  rw [← add_mul, ← Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  have hbox_z : ∀ z : Tor d L, z ∉ boxT x₀ A →
      extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
        (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) +
      rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
        (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) = 0 := by
    intro z hz
    have h1 : extLayerBox hL hd hN β P ω x₀ A (lay k) z w = 0 := by simp [extLayerBox, hz]
    have h2 : rwLayerBox (L := L) hd β x₀ A (lay k) z w = 0 := by simp [rwLayerBox, hz]
    have h3 : minLayerBox hL hd hN β P ω x₀ A (lay k) z w = 0 := by unfold minLayerBox; rw [h1, h2, min_self]
    simp [h1, h2, h3]
  exact (Finset.sum_subset (Finset.subset_univ (boxT x₀ A)) (fun z _ hz => hbox_z z hz)).symm

set_option maxHeartbeats 1200000 in
/-- Equation `(D9)`: expected weighted `L¹` difference between `extSegBoxSeq` and `rwSegBoxSeq` on
`GoodExposureD7`, in BOTH forward and backward directions! -/
theorem weighted_l1_diff_D9 {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β q C₁ A_big C_d7 C_D8 : ℝ}
    (hβ1 : 1 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hLA : 100 * (A_big + 1) ≤ (L : ℝ)) (hCD8 : 0 ≤ C_D8) (pMom : ℕ) (hpMom : 1 ≤ pMom)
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
    (hCd7_nn : 0 ≤ C_d7)
    (dir : Bool) (s_start : Fin (numLayers d N)) {m : ℕ}
    (hm_time : (m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) ≤ 2 * β ^ ((d : ℝ) / 2))
    {a_scale : ℝ} (ha_ge : β ^ ((1 : ℝ) / 4) + Real.sqrt ((m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ))) ≤ a_scale)
    {u : Tor d L} (hu : u ∈ boxT x₀ (A_big - 2 * (d : ℝ)))
    (hu_nb_all : ∀ ω : SwCfg d L N bt.hd,
      u ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) (holeLayerDir dir s_start 0) ω) :
    let A : ℝ := A_big - 2 * (d : ℝ)
    let P := softPins d L N ∪ testPins s₀ T₀
    let C_wt : ℝ := ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom
    cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      if GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω then
        ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v u *
          |extSegBoxSeq hL bt.hd hN β P ω x₀ A (layDir dir s_start) m v u -
           rwSegBoxSeq hL bt.hd hN β x₀ A (layDir dir s_start) m v u|
      else 0) ≤
    (48 * (d : ℝ) * (2 : ℝ) ^ pMom * C_wt ^ 2 * C₁) *
      ((m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ))) * β ^ (-(d : ℝ) / 2) := by
  intro A P C_wt
  have hd := bt.hd
  have hd3 := bt.hd3
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hA_le_big : A ≤ A_big := by dsimp only [A]; linarith [show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity]
  have hLA_A : A + 1 < (L : ℝ) / 4 := by dsimp only [A]; linarith only [hLA, show (0 : ℝ) ≤ (d : ℝ) by positivity, show (0 : ℝ) < (L : ℝ) from Nat.cast_pos.mpr (NeZero.pos L)]
  have ha1 : 1 ≤ a_scale := by
    have : 1 ≤ β ^ ((1 : ℝ) / 4) := Real.one_le_rpow hβ1 (by norm_num)
    linarith [Real.sqrt_nonneg ((m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)))]
  have ha0 : 0 < a_scale := by linarith
  have hCwt_nn : 0 ≤ C_wt := by dsimp only [C_wt]; positivity
  have hD8_rw := hD8_all (rwCfg (hd := hd)) (goodExposureD7_rwCfg bt hL hN hβ1 hCd7_nn s₀ T₀ x₀)
  -- Weighted `L¹` bound for `rwSegBoxSeq` of ANY length `k ≤ m` starting at ANY `s_any` and ANY `z ∈ boxT x₀ A`:
  have hrw_L1 : ∀ (s_any : Fin (numLayers d N)) (k : ℕ), k ≤ m → ∀ z ∈ boxT x₀ A,
      ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
        rwSegBoxSeq hL hd hN β x₀ A (layDir dir s_any) k v z ≤ C_wt := by
    intro s_any k hkm z hz
    rw [← extSegBoxSeq_rwCfg_eq_rwSegBoxSeq hL hd hN β s₀ T₀ x₀ A (layDir dir s_any) k]
    have hk_time : (k : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) ≤ 2 * β ^ ((d : ℝ) / 2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hβ0.le) (by positivity)).trans hm_time
    have hk_scale : β ^ ((1 : ℝ) / 4) + Real.sqrt ((k : ℝ) * β / (2 * (d : ℝ) * (N : ℝ))) ≤ a_scale :=
      (sum_mono_pair le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hβ0.le) (by positivity)))).trans ha_ge
    have hz_nb : z ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_any 0) (rwCfg (hd := hd)) := by
      rw [blockedAtLayer_rwCfg_empty]; exact Finset.notMem_empty z
    exact extSegBoxSeq_weighted_l1_le_D8 hL hd hN hβ1 s₀ T₀ (rwCfg (hd := hd)) x₀ hLA_A hCD8 dir pMom hpMom
      (hD8_rw dir) s_any hk_time hk_scale hz hz_nb
  -- Pointwise bound for any `ω` satisfying `GoodExposureD7`:
  have hpt_ω : ∀ ω : SwCfg d L N hd,
      (if GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω then
        ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v u *
          |extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) m v u -
           rwSegBoxSeq hL hd hN β x₀ A (layDir dir s_start) m v u|
      else 0) ≤
      (2 * (2 : ℝ) ^ pMom * C_wt) * ∑ k ∈ Finset.range m, ∑ w ∈ boxT x₀ A,
        wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A (layDir dir s_start) k w u *
          (∑ z : Tor d L, |extLayerMat hL hd hN β P ω (layDir dir s_start k) z w -
            rwLayerMat hd β (layDir dir s_start k) z w|) := by
    intro ω
    by_cases hGood : GoodExposureD7 bt hL hN β s₀ T₀ x₀ A_big C_d7 ω
    · rw [if_pos hGood]
      set lay := layDir dir s_start
      have hD8_ω := hD8_all ω hGood
      -- Entrywise bound from the two `minLayerBox` telescopes:
      have hentry := weight_entry hL hd hN hβ0 P ω x₀ A lay m u
      -- Multiply by `wtZ v u ≤ wtZ v z * wtZ z w * wtZ w u` and sum over `v ∈ boxT x₀ A`:
      have hterm_kz : ∀ k ∈ Finset.range m, ∀ w ∈ boxT x₀ A, ∀ z ∈ boxT x₀ A,
          ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v u *
            ((extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
               (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) +
              rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
               (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w)) *
             syncSegBox hL hd hN β P ω x₀ A lay k w u) ≤
          (2 * (2 : ℝ) ^ pMom * C_wt) *
            (wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A lay k w u *
              |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w|) := by
        intro k hk w hw z hz
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hsync := syncSegBox_bounds hL hd hN hβ0 P ω x₀ A lay k w u
        -- If `rhoT z w > 1`, BOTH `extLayerBox` and `rwLayerBox` vanish!
        by_cases hfar : 1 < rhoT z w
        · have h0e : extLayerBox hL hd hN β P ω x₀ A (lay k) z w = 0 := by
            unfold extLayerBox extLayerMat; split_ifs
            · exfalso; subst_vars; rw [rhoT_self] at hfar; linarith
            · exfalso; subst_vars; linarith [rhoT_mate_le_one (layerM hd (lay k)) w]
            · rfl
            · exfalso; subst_vars; rw [layerPerm_apply_eq] at hfar; split_ifs at hfar
              · linarith [rhoT_mate_le_one (layerM hd (lay k)) w]
              · rw [rhoT_self] at hfar; linarith
            · rfl
            · rfl
          have h0r : rwLayerBox (L := L) hd β x₀ A (lay k) z w = 0 := by
            rw [← extLayerBox_univ_eq_rwLayerBox hL hd hN β ω x₀ A (lay k)]
            unfold extLayerBox extLayerMat; split_ifs
            · exfalso; subst_vars; rw [rhoT_self] at hfar; linarith
            · exfalso; subst_vars; linarith [rhoT_mate_le_one (layerM hd (lay k)) w]
            · rfl
            · exfalso; subst_vars; rw [layerPerm_apply_eq] at hfar; split_ifs at hfar
              · linarith [rhoT_mate_le_one (layerM hd (lay k)) w]
              · rw [rhoT_self] at hfar; linarith
            · rfl
            · rfl
          have h0m : minLayerBox hL hd hN β P ω x₀ A (lay k) z w = 0 := by unfold minLayerBox; rw [h0e, h0r, min_self]
          simp only [h0e, h0r, h0m, sub_self, mul_zero, add_zero, zero_mul, Finset.sum_const_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (wtZ_nonneg ha0 pMom x₀ w u)
            (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A lay k w u)) (abs_nonneg _))
        · push Not at hfar
          have hzw_wt : wtZ a_scale pMom x₀ z w ≤ (2 : ℝ) ^ pMom :=
            wtZ_adj_le ha1 pMom (lt_of_le_of_lt (Finset.mem_filter.mp hz).2 (by linarith))
              (lt_of_le_of_lt (Finset.mem_filter.mp hw).2 (by linarith)) hfar
          have hwt_split : ∀ v, wtZ a_scale pMom x₀ v u ≤
              (2 : ℝ) ^ pMom * wtZ a_scale pMom x₀ v z * wtZ a_scale pMom x₀ w u := fun v => by
            have h1 := wtZ_submul ha0 pMom x₀ v z u
            have h2 := wtZ_submul ha0 pMom x₀ z w u
            have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (wtZ_nonneg ha0 pMom x₀ v z))
            have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzw_wt (wtZ_nonneg ha0 pMom x₀ v z))
              (wtZ_nonneg ha0 pMom x₀ w u)
            linarith
          have he_sub_le : extLayerBox hL hd hN β P ω x₀ A (lay k) z w -
              minLayerBox hL hd hN β P ω x₀ A (lay k) z w ≤
              |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w| := by
            unfold minLayerBox extLayerBox rwLayerBox; simp only [hz, hw, and_self, ↓reduceIte]
            rcases le_total (extLayerMat hL hd hN β P ω (lay k) z w) (rwLayerMat hd β (lay k) z w) with hle | hle
            · rw [min_eq_left hle, sub_self]; exact abs_nonneg _
            · rw [min_eq_right hle]; exact le_abs_self _
          have hr_sub_le : rwLayerBox (L := L) hd β x₀ A (lay k) z w -
              minLayerBox hL hd hN β P ω x₀ A (lay k) z w ≤
              |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w| := by
            unfold minLayerBox extLayerBox rwLayerBox; simp only [hz, hw, and_self, ↓reduceIte]
            rcases le_total (extLayerMat hL hd hN β P ω (lay k) z w) (rwLayerMat hd β (lay k) z w) with hle | hle
            · rw [min_eq_left hle]; rw [abs_sub_comm]; exact le_abs_self _
            · rw [min_eq_right hle, sub_self]; exact abs_nonneg _
          have hlay_sh : (fun r => lay (k + 1 + r)) = layDir dir (holeLayerDir dir s_start (k + 1)) := by
            funext r; exact layDir_shift dir s_start (k + 1) r
          -- Bound the `extSegBoxSeq` sum over `v`: ONLY nonzero if `w` is a hole at `k` AND `z` is a hole at `k+1`!
          have hext_v_le : (∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
                extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z) *
                (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) *
                syncSegBox hL hd hN β P ω x₀ A lay k w u ≤
              C_wt * |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w| *
                rwSegBoxSeq hL hd hN β x₀ A lay k w u := by
            by_cases hwb : w ∈ blockedAtLayer hL hd hN P (holeLayerDir dir s_start k) ω
            · -- `syncSegBox k w u ≤ extSegBoxSeq k w u = 0`!
              have hzero_ext := extSegBoxSeq_layDir_hole_zero hL hd hN β s₀ T₀ ω x₀ A dir s_start k (hu_nb_all ω) hwb
              have hsync0 : syncSegBox hL hd hN β P ω x₀ A lay k w u = 0 := le_antisymm (hsync.2.2.trans_eq hzero_ext) hsync.1
              rw [hsync0, mul_zero]
              exact mul_nonneg (mul_nonneg hCwt_nn (abs_nonneg _))
                (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A lay k w u)
            · by_cases hzb : z ∈ blockedAtLayer hL hd hN P (holeLayerDir dir s_start (k + 1)) ω
              · -- `extLayerMat (lay k) z w = 0`, so `extLayerBox - minLayerBox = 0`!
                have hzero_lay := extLayerMat_preserves_hole hL hd hN β s₀ T₀ ω dir s_start k hwb hzb
                have hdiff0 : extLayerBox hL hd hN β P ω x₀ A (lay k) z w -
                    minLayerBox hL hd hN β P ω x₀ A (lay k) z w = 0 := by
                  change extLayerMat hL hd hN β P ω (lay k) z w = 0 at hzero_lay
                  unfold minLayerBox extLayerBox rwLayerBox; simp only [hz, hw, and_self, ↓reduceIte, hzero_lay]
                  have hrw_nn : 0 ≤ rwLayerMat hd β (lay k) z w := by
                    rw [← extLayerMat_univ_eq_rwLayerMat hL hd hN β ω]; exact extLayerMat_nonneg hL hd hN hβ0 Finset.univ ω _ z w
                  rw [min_eq_left hrw_nn, sub_self]
                rw [hdiff0, mul_zero, zero_mul]
                exact mul_nonneg (mul_nonneg hCwt_nn (abs_nonneg _))
                  (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A lay k w u)
              · -- Both `w` and `z` are HOLES! Apply `extSegBoxSeq_weighted_l1_le_D8` at `s_next = holeLayerDir dir s_start (k + 1)`!
                set s_next := holeLayerDir dir s_start (k + 1)
                have hz_nb' : z ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_next 0) ω := by
                  have h0 : holeLayerDir dir s_next 0 = s_next := by
                    cases dir <;> simp [holeLayerDir, cycLayer_zero, cycLayerBack_zero]
                  rwa [h0]
                have hrem_time : ((m - 1 - k : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) ≤ 2 * β ^ ((d : ℝ) / 2) :=
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (by exact_mod_cast (show m - 1 - k ≤ m by omega)) hβ0.le) (by positivity)).trans hm_time
                have hrem_scale : β ^ ((1 : ℝ) / 4) +
                    Real.sqrt (((m - 1 - k : ℕ) : ℝ) * β / (2 * (d : ℝ) * (N : ℝ))) ≤ a_scale :=
                  (sum_mono_pair le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m - 1 - k ≤ m by omega)) hβ0.le)
                    (by positivity)))).trans ha_ge
                have hL1_ext : ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
                      extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z ≤ C_wt := by
                  rw [hlay_sh]
                  exact extSegBoxSeq_weighted_l1_le_D8 hL hd hN hβ1 s₀ T₀ ω x₀ hLA_A hCD8 dir pMom hpMom
                    (hD8_ω dir) s_next hrem_time hrem_scale hz hz_nb'
                exact mul_le_mul (mul_le_mul hL1_ext he_sub_le (sub_nonneg.mpr (min_le_left _ _)) hCwt_nn)
                  hsync.2.1 hsync.1 (mul_nonneg hCwt_nn (abs_nonneg _))
          -- Bound the `rwSegBoxSeq` sum over `v`:
          have hrw_v_le : (∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
                rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z) *
                (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) *
                syncSegBox hL hd hN β P ω x₀ A lay k w u ≤
              C_wt * |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w| *
                rwSegBoxSeq hL hd hN β x₀ A lay k w u := by
            have hL1_r : ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
                  rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z ≤ C_wt := by
              rw [hlay_sh]; exact hrw_L1 _ (m - 1 - k) (by omega) z hz
            exact mul_le_mul (mul_le_mul hL1_r hr_sub_le (sub_nonneg.mpr (min_le_right _ _)) hCwt_nn)
              hsync.2.1 hsync.1 (mul_nonneg hCwt_nn (abs_nonneg _))
          -- Combine:
          calc ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v u *
                ((extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
                   (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) +
                  rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
                   (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w)) *
                 syncSegBox hL hd hN β P ω x₀ A lay k w u)
              ≤ ∑ v ∈ boxT x₀ A, ((2 : ℝ) ^ pMom * wtZ a_scale pMom x₀ v z * wtZ a_scale pMom x₀ w u) *
                ((extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
                   (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) +
                  rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
                   (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w)) *
                 syncSegBox hL hd hN β P ω x₀ A lay k w u) := by
                apply Finset.sum_le_sum; intro v _
                apply mul_le_mul_of_nonneg_right (hwt_split v)
                exact mul_nonneg (add_nonneg
                  (mul_nonneg (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ _ v z) (sub_nonneg.mpr (min_le_left _ _)))
                  (mul_nonneg (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A _ _ v z)
                    (sub_nonneg.mpr (min_le_right _ _)))) hsync.1
            _ = (2 : ℝ) ^ pMom * wtZ a_scale pMom x₀ w u *
                ((∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
                    extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z) *
                    (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) *
                    syncSegBox hL hd hN β P ω x₀ A lay k w u +
                 (∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v z *
                    rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z) *
                    (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) *
                    syncSegBox hL hd hN β P ω x₀ A lay k w u) := by
                simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro v _; ring
            _ ≤ (2 : ℝ) ^ pMom * wtZ a_scale pMom x₀ w u *
                (C_wt * |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w| *
                    rwSegBoxSeq hL hd hN β x₀ A lay k w u +
                 C_wt * |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w| *
                    rwSegBoxSeq hL hd hN β x₀ A lay k w u) :=
                mul_le_mul_of_nonneg_left (sum_mono_pair hext_v_le hrw_v_le) (mul_nonneg (by positivity) (wtZ_nonneg ha0 pMom x₀ w u))
            _ = _ := by ring
      -- Sum `hentry` over `v ∈ boxT x₀ A`, swap sums, and apply `hterm_kz`:
      calc ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v u *
              |extSegBoxSeq hL hd hN β P ω x₀ A lay m v u - rwSegBoxSeq hL hd hN β x₀ A lay m v u|
          ≤ ∑ v ∈ boxT x₀ A, wtZ a_scale pMom x₀ v u *
              ∑ k ∈ Finset.range m, ∑ w ∈ boxT x₀ A, ∑ z ∈ boxT x₀ A,
                (extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
                  (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) +
                 rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
                  (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w)) *
                syncSegBox hL hd hN β P ω x₀ A lay k w u :=
            Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hentry v hv) (wtZ_nonneg ha0 pMom x₀ v u))
        _ = ∑ k ∈ Finset.range m, ∑ w ∈ boxT x₀ A, ∑ z ∈ boxT x₀ A, ∑ v ∈ boxT x₀ A,
              wtZ a_scale pMom x₀ v u *
                ((extSegBoxSeq hL hd hN β P ω x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
                  (extLayerBox hL hd hN β P ω x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w) +
                 rwSegBoxSeq hL hd hN β x₀ A (fun r => lay (k + 1 + r)) (m - 1 - k) v z *
                  (rwLayerBox (L := L) hd β x₀ A (lay k) z w - minLayerBox hL hd hN β P ω x₀ A (lay k) z w)) *
                syncSegBox hL hd hN β P ω x₀ A lay k w u) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_comm]
        _ ≤ ∑ k ∈ Finset.range m, ∑ w ∈ boxT x₀ A, ∑ z ∈ boxT x₀ A,
              (2 * (2 : ℝ) ^ pMom * C_wt) *
                (wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A lay k w u *
                  |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w|) :=
            Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun w hw => Finset.sum_le_sum (fun z hz =>
              hterm_kz k hk w hw z hz)))
        _ ≤ (2 * (2 : ℝ) ^ pMom * C_wt) * ∑ k ∈ Finset.range m, ∑ w ∈ boxT x₀ A,
              wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A lay k w u *
                (∑ z : Tor d L, |extLayerMat hL hd hN β P ω (lay k) z w - rwLayerMat hd β (lay k) z w|) := by
            rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro k _
            rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro w _
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wtZ_nonneg ha0 pMom x₀ w u)
              (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A lay k w u))
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
    · rw [if_neg hGood]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (mul_nonneg (wtZ_nonneg ha0 pMom x₀ w u)
          (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A _ k w u))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  -- Take `cfgExp` of `hpt_ω`, commute sums, and apply `cfgExp_l1_extLayer_rwLayer_le` + `hrw_L1`:
  refine (cfgExp_mono hβ0 hN hq0 hq1 hpt_ω).trans ?_
  have hexp_comm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        (2 * (2 : ℝ) ^ pMom * C_wt) * ∑ k ∈ Finset.range m, ∑ w ∈ boxT x₀ A,
          wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A (layDir dir s_start) k w u *
            (∑ z : Tor d L, |extLayerMat hL hd hN β P ω (layDir dir s_start k) z w -
              rwLayerMat hd β (layDir dir s_start k) z w|)) =
      (2 * (2 : ℝ) ^ pMom * C_wt) * ∑ k ∈ Finset.range m, ∑ w ∈ boxT x₀ A,
        wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A (layDir dir s_start) k w u *
          cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ∑ z : Tor d L, |extLayerMat hL hd hN β P ω (layDir dir s_start k) z w -
              rwLayerMat hd β (layDir dir s_start k) z w|) := by
    unfold cfgExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [hexp_comm]
  have h1layer : ∀ k ∈ Finset.range m,
      ∑ w ∈ boxT x₀ A, wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A (layDir dir s_start) k w u *
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          ∑ z : Tor d L, |extLayerMat hL hd hN β P ω (layDir dir s_start k) z w -
            rwLayerMat hd β (layDir dir s_start k) z w|) ≤
      C_wt * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) := by
    intro k hk
    have hk_le : k ≤ m := (Finset.mem_range.mp hk).le
    calc _ ≤ ∑ w ∈ boxT x₀ A, wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A (layDir dir s_start) k w u *
            (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) :=
          Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left
            (cfgExp_l1_extLayer_rwLayer_le hL hd3 hN hβ0 hq0 hq1 hN_big hBlk1 hRet2 s₀ T₀ _ w)
            (mul_nonneg (wtZ_nonneg ha0 pMom x₀ w u)
              (extSegBoxSeq_nonneg hL hd hN hβ0 Finset.univ (rwCfg (hd := hd)) x₀ A _ k w u)))
      _ = (∑ w ∈ boxT x₀ A, wtZ a_scale pMom x₀ w u * rwSegBoxSeq hL hd hN β x₀ A (layDir dir s_start) k w u) *
            (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) := (Finset.sum_mul _ _ _).symm
      _ ≤ C_wt * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) := by
          have hC1_nn : 0 ≤ C₁ := by
            have h0 := hBlk1 s₀ u
            have hnn : 0 ≤ cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => u ∈ blockedEAt hL hd hN s₀ ω) :=
              cfgProb_nonneg hβ0 hN hq0 hq1 _
            have hβs : 0 < β ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hβ0 _
            exact nonneg_of_mul_nonneg_left (hnn.trans h0) hβs
          exact mul_le_mul_of_nonneg_right (hrw_L1 s_start k hk_le u hu) (by positivity)
  calc (2 * (2 : ℝ) ^ pMom * C_wt) * ∑ k ∈ Finset.range m, _
      ≤ (2 * (2 : ℝ) ^ pMom * C_wt) * ∑ _k ∈ Finset.range m,
          (C_wt * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1layer) (by positivity)
    _ = (2 * (2 : ℝ) ^ pMom * C_wt) * ((m : ℝ) * (C_wt * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (48 * (d : ℝ) * (2 : ℝ) ^ pMom * C_wt ^ 2 * C₁) *
          ((m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ))) * β ^ (-(d : ℝ) / 2) := by
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hNne : (N : ℝ) ≠ 0 := hN0.ne'
        field_simp; ring

end
end TothOCW
