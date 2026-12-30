import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAvg
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancySource

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyQ18

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancySource

/-!
# Section 15.8 Eq (Q18): Expected L1 Source Approximation Error

Pure Mathlib (finite sums only):
Combines `BoxVarianceQ5.box_var_blockedFrac_Q5`, `DiscreteExposureBase.var_blockedFrac_le`,
`ArcDiscrepancySource.prob_qualFail_Q17`, and `PhysTrajBwd.card_quietSlices_ge` to establish
`source_L1_error_Q18`: `E[∑_{x ∈ H0} |f_src - fStar|] ≤ C_Q18 d β * t^(-1/2)`.
-/

/-- Elementary pointwise L1 comparison on any region `D`: when `J ⊆ H` and `θ / 2 ≤ |J ∩ D| / |D|`,
`∑_{x ∈ H ∩ D} |1_{J}(x) / |J ∩ D| - 1 / (θ * |D|)| ≤ (|h_D - θ| + 2 * (h_D - j_D)) / θ`. -/
lemma region_L1_diff_le {α : Type*} [DecidableEq α] {H J D : Finset α}
    (hJH : J ⊆ H) (hDne : D.Nonempty) {θ : ℝ} (hθ : 0 < θ)
    (hnorm : θ / 2 ≤ ((J ∩ D).card : ℝ) / (D.card : ℝ)) :
    let h_D : ℝ := ((H ∩ D).card : ℝ) / (D.card : ℝ)
    let j_D : ℝ := ((J ∩ D).card : ℝ) / (D.card : ℝ)
    ∑ x ∈ H ∩ D, |(if x ∈ J ∩ D then 1 / ((J ∩ D).card : ℝ) else 0) - 1 / (θ * (D.card : ℝ))| ≤
      (|h_D - θ| + 2 * (h_D - j_D)) / θ := by
  dsimp only
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDne.card_pos
  have hJD_pos : (0 : ℝ) < ((J ∩ D).card : ℝ) := by
    have : 0 < ((J ∩ D).card : ℝ) / (D.card : ℝ) := by linarith
    exact (div_pos_iff_of_pos_right hDpos).mp this
  have hsub : J ∩ D ⊆ H ∩ D := Finset.inter_subset_inter hJH Subset.rfl
  rw [← Finset.sum_sdiff hsub]
  have hpart1 : ∑ x ∈ J ∩ D, |(if x ∈ J ∩ D then 1 / ((J ∩ D).card : ℝ) else 0) - 1 / (θ * (D.card : ℝ))| =
      |((J ∩ D).card : ℝ) / (D.card : ℝ) - θ| / θ := by
    have hcongr : ∑ x ∈ J ∩ D, |(if x ∈ J ∩ D then 1 / ((J ∩ D).card : ℝ) else 0) - 1 / (θ * (D.card : ℝ))| =
        ∑ _x ∈ J ∩ D, |1 / ((J ∩ D).card : ℝ) - 1 / (θ * (D.card : ℝ))| :=
      Finset.sum_congr rfl fun x hx => by rw [if_pos hx]
    have hrew : ((J ∩ D).card : ℝ) * (1 / ((J ∩ D).card : ℝ) - 1 / (θ * (D.card : ℝ))) =
        (θ - ((J ∩ D).card : ℝ) / (D.card : ℝ)) / θ := by
      field_simp [hJD_pos.ne', hθ.ne', hDpos.ne']
    have habs : ((J ∩ D).card : ℝ) * |1 / ((J ∩ D).card : ℝ) - 1 / (θ * (D.card : ℝ))| =
        |((J ∩ D).card : ℝ) * (1 / ((J ∩ D).card : ℝ) - 1 / (θ * (D.card : ℝ)))| := by
      rw [abs_mul, abs_of_pos hJD_pos]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, habs, hrew, abs_div, abs_of_pos hθ, abs_sub_comm]
  have hpart2 : ∑ x ∈ (H ∩ D) \ (J ∩ D),
        |(if x ∈ J ∩ D then 1 / ((J ∩ D).card : ℝ) else 0) - 1 / (θ * (D.card : ℝ))| =
      (((H ∩ D).card : ℝ) / (D.card : ℝ) - ((J ∩ D).card : ℝ) / (D.card : ℝ)) / θ := by
    have hcongr : ∑ x ∈ (H ∩ D) \ (J ∩ D),
          |(if x ∈ J ∩ D then 1 / ((J ∩ D).card : ℝ) else 0) - 1 / (θ * (D.card : ℝ))| =
        ∑ _x ∈ (H ∩ D) \ (J ∩ D), (1 / (θ * (D.card : ℝ))) := by
      apply Finset.sum_congr rfl; intro x hx
      rw [if_neg (mem_sdiff.mp hx).2, zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    field_simp [hθ.ne', hDpos.ne']
  rw [hpart1, hpart2, ← add_div]
  apply div_le_div_of_nonneg_right _ hθ.le
  have htri : |((J ∩ D).card : ℝ) / (D.card : ℝ) - θ| ≤
      |((H ∩ D).card : ℝ) / (D.card : ℝ) - θ| +
      (((H ∩ D).card : ℝ) / (D.card : ℝ) - ((J ∩ D).card : ℝ) / (D.card : ℝ)) := by
    have hle : ((J ∩ D).card : ℝ) / (D.card : ℝ) ≤ ((H ∩ D).card : ℝ) / (D.card : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) hDpos.le
    rw [abs_le]; constructor <;> linarith [le_abs_self (((H ∩ D).card : ℝ) / (D.card : ℝ) - θ),
      neg_le_abs (((H ∩ D).card : ℝ) / (D.card : ℝ) - θ)]
  linarith

open Classical in
/-- Pointwise L1 bound on `∑_{x ∈ H0} |F_src - fStar|` in terms of box/global hole fluctuations,
qualified-hole losses, and non-quiet slice indicator. -/
private lemma source_L1_ptwise_le {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN1 : 1 ≤ N)
    {β θ : ℝ} (hθ_ge : 1 / 2 ≤ θ) (hr1 : 1 ≤ r) (hr_hi : r ≤ l + 3) (z : X d l)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) :
    let ex := extractExposure d l N ∅ cfg.1 cfg.2
    let H := expHoles ex 0
    let J := qualSet b r hN1 β u cfg
    let B := box d l z r
    let hB : ℝ := ((H ∩ B).card : ℝ) / (B.card : ℝ)
    let jB : ℝ := ((J ∩ B).card : ℝ) / (B.card : ℝ)
    let hV : ℝ := (H.card : ℝ) / (V d l : ℝ)
    let jV : ℝ := (J.card : ℝ) / (V d l : ℝ)
    ∑ x ∈ H, |F_src b r hN1 β θ z u cfg x - fStar r z θ ex x| ≤
      16 * (|hB - θ| + (hB - jB) + |hV - θ| + (hV - jV)) +
        (if u ∉ quietSlices ex then (4 : ℝ) else 0) := by
  dsimp only
  let ex := extractExposure d l N ∅ cfg.1 cfg.2
  let H := expHoles ex 0
  let J := qualSet b r hN1 β u cfg
  let B := box d l z r
  have hθ_pos : 0 < θ := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hB_card : B.card = r ^ d := card_box d l z r hr_hi
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
  have hB_cardR : (B.card : ℝ) = (r : ℝ) ^ d := by rw [hB_card, Nat.cast_pow]
  have hU_card : (univ : Finset (X d l)).card = V d l := card_X d l
  have hU_ne : (univ : Finset (X d l)).Nonempty := Finset.card_pos.mp (by rw [hU_card]; exact V_pos d l)
  have hJH : J ⊆ H := qualSet_subset_H0 b r hN1 β u cfg
  have hdiff_B_nn : 0 ≤ ((H ∩ B).card : ℝ) / (B.card : ℝ) - ((J ∩ B).card : ℝ) / (B.card : ℝ) := by
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (Finset.inter_subset_inter hJH Subset.rfl)) (Nat.cast_nonneg _)
  have hdiff_V_nn : 0 ≤ (H.card : ℝ) / (V d l : ℝ) - (J.card : ℝ) / (V d l : ℝ) := by
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hJH) (Nat.cast_nonneg _)
  have hq_nn : 0 ≤ if u ∉ quietSlices ex then (4 : ℝ) else 0 := by split_ifs <;> norm_num
  by_cases hok : normOk b r hN1 β θ z u cfg
  · have hsplit : ∀ x ∈ H,
        |F_src b r hN1 β θ z u cfg x - fStar r z θ ex x| ≤
        (if x ∈ B then |(if x ∈ J ∩ B then 1 / ((J ∩ B).card : ℝ) else 0) - 1 / (θ * (B.card : ℝ))| else 0) +
        |(if x ∈ J ∩ univ then 1 / ((J ∩ univ).card : ℝ) else 0) - 1 / (θ * ((univ : Finset (X d l)).card : ℝ))| := by
      intro x hx
      unfold F_src fStar
      rw [if_pos hok, if_pos hx, hB_cardR, hU_card, Finset.inter_univ]
      by_cases hxB : x ∈ B
      · rw [if_pos hxB, if_pos hxB]
        have heq : ((if x ∈ J ∩ B then 1 / ((J ∩ B).card : ℝ) else 0) - (if x ∈ J then 1 / (J.card : ℝ) else 0)) -
            θ⁻¹ * (1 / (r : ℝ) ^ d - 1 / (V d l : ℝ)) =
            ((if x ∈ J ∩ B then 1 / ((J ∩ B).card : ℝ) else 0) - 1 / (θ * (r : ℝ) ^ d)) -
            ((if x ∈ J then 1 / (J.card : ℝ) else 0) - 1 / (θ * (V d l : ℝ))) := by
          field_simp [hθ_pos.ne', (pow_pos hr_pos d).ne', hV_pos.ne']; ring
        rw [heq]; exact abs_sub _ _
      · have hxJB : x ∉ J ∩ B := fun h => hxB (mem_inter.mp h).2
        rw [if_neg hxB, if_neg hxB, if_neg hxJB, zero_add]
        have heq : (0 - (if x ∈ J then 1 / (J.card : ℝ) else 0)) - θ⁻¹ * (0 - 1 / (V d l : ℝ)) =
            -((if x ∈ J then 1 / (J.card : ℝ) else 0) - 1 / (θ * (V d l : ℝ))) := by
          field_simp [hθ_pos.ne', hV_pos.ne']; ring
        rw [heq, abs_neg]
    have hregB := region_L1_diff_le hJH hB_ne hθ_pos hok.2.1
    have hregV : ∑ x ∈ H ∩ univ,
          |(if x ∈ J ∩ univ then 1 / ((J ∩ univ).card : ℝ) else 0) - 1 / (θ * ((univ : Finset (X d l)).card : ℝ))| ≤
        (|(H.card : ℝ) / (V d l : ℝ) - θ| + 2 * ((H.card : ℝ) / (V d l : ℝ) - (J.card : ℝ) / (V d l : ℝ))) / θ := by
      have h := region_L1_diff_le hJH hU_ne hθ_pos (by simpa [Finset.inter_univ, hU_card] using hok.2.2)
      simpa [Finset.inter_univ, hU_card] using h
    have hsum_B : (∑ x ∈ H, if x ∈ B then |(if x ∈ J ∩ B then 1 / ((J ∩ B).card : ℝ) else 0) - 1 / (θ * (B.card : ℝ))| else 0) =
        ∑ x ∈ H ∩ B, |(if x ∈ J ∩ B then 1 / ((J ∩ B).card : ℝ) else 0) - 1 / (θ * (B.card : ℝ))| := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext x; simp [mem_inter, mem_filter]) fun _ _ => rfl
    have hsum_V : (∑ x ∈ H, |(if x ∈ J ∩ univ then 1 / ((J ∩ univ).card : ℝ) else 0) - 1 / (θ * ((univ : Finset (X d l)).card : ℝ))|) =
        ∑ x ∈ H ∩ univ, |(if x ∈ J ∩ univ then 1 / ((J ∩ univ).card : ℝ) else 0) - 1 / (θ * ((univ : Finset (X d l)).card : ℝ))| := by
      rw [Finset.inter_univ H]
    have hsum_le : ∑ x ∈ H, |F_src b r hN1 β θ z u cfg x - fStar r z θ ex x| ≤
        (|((H ∩ B).card : ℝ) / (B.card : ℝ) - θ| +
          2 * (((H ∩ B).card : ℝ) / (B.card : ℝ) - ((J ∩ B).card : ℝ) / (B.card : ℝ))) / θ +
        (|(H.card : ℝ) / (V d l : ℝ) - θ| +
          2 * ((H.card : ℝ) / (V d l : ℝ) - (J.card : ℝ) / (V d l : ℝ))) / θ := by
      calc ∑ x ∈ H, |F_src b r hN1 β θ z u cfg x - fStar r z θ ex x|
          ≤ ∑ x ∈ H, ((if x ∈ B then |(if x ∈ J ∩ B then 1 / ((J ∩ B).card : ℝ) else 0) - 1 / (θ * (B.card : ℝ))| else 0) +
              |(if x ∈ J ∩ univ then 1 / ((J ∩ univ).card : ℝ) else 0) - 1 / (θ * ((univ : Finset (X d l)).card : ℝ))|) :=
            Finset.sum_le_sum hsplit
        _ = (∑ x ∈ H ∩ B, _) + (∑ x ∈ H ∩ univ, _) := by rw [Finset.sum_add_distrib, hsum_B, hsum_V]
        _ ≤ _ := add_le_add hregB hregV
    have hdiv_le : ∀ a : ℝ, 0 ≤ a → a / θ ≤ 2 * a := fun a ha => by
      rw [div_le_iff₀ hθ_pos]; nlinarith
    have h1 := hdiv_le (|((H ∩ B).card : ℝ) / (B.card : ℝ) - θ| +
      2 * (((H ∩ B).card : ℝ) / (B.card : ℝ) - ((J ∩ B).card : ℝ) / (B.card : ℝ)))
      (by linarith [abs_nonneg (((H ∩ B).card : ℝ) / (B.card : ℝ) - θ)])
    have h2 := hdiv_le (|(H.card : ℝ) / (V d l : ℝ) - θ| +
      2 * ((H.card : ℝ) / (V d l : ℝ) - (J.card : ℝ) / (V d l : ℝ)))
      (by linarith [abs_nonneg ((H.card : ℝ) / (V d l : ℝ) - θ)])
    linarith [hsum_le, h1, h2, hq_nn, abs_nonneg (((H ∩ B).card : ℝ) / (B.card : ℝ) - θ),
      abs_nonneg ((H.card : ℝ) / (V d l : ℝ) - θ)]
  · have hfstar_le : ∑ x ∈ H, |F_src b r hN1 β θ z u cfg x - fStar r z θ ex x| ≤ 4 := by
      have hrew : ∑ x ∈ H, |F_src b r hN1 β θ z u cfg x - fStar r z θ ex x| =
          ∑ x ∈ H, |fStar r z θ ex x| := by
        apply Finset.sum_congr rfl; intro x _; unfold F_src; rw [if_neg hok, zero_sub, abs_neg]
      rw [hrew]
      calc ∑ x ∈ H, |fStar r z θ ex x|
          ≤ ∑ x ∈ H, (θ⁻¹ * (if x ∈ B then 1 / (r : ℝ) ^ d else 0) + θ⁻¹ * (1 / (V d l : ℝ))) := by
            apply Finset.sum_le_sum; intro x hx
            unfold fStar; rw [if_pos hx, abs_mul, abs_of_pos (inv_pos.mpr hθ_pos)]
            have htri := abs_sub (if x ∈ B then (1 : ℝ) / (r : ℝ) ^ d else 0) (1 / (V d l : ℝ))
            have h1 : |if x ∈ B then (1 : ℝ) / (r : ℝ) ^ d else 0| = if x ∈ B then 1 / (r : ℝ) ^ d else 0 :=
              abs_of_nonneg (by split_ifs <;> positivity)
            have h2 : |1 / (V d l : ℝ)| = 1 / (V d l : ℝ) := abs_of_pos (by positivity)
            rw [h1, h2] at htri
            calc θ⁻¹ * |(if x ∈ B then (1 : ℝ) / (r : ℝ) ^ d else 0) - 1 / (V d l : ℝ)|
                ≤ θ⁻¹ * ((if x ∈ B then 1 / (r : ℝ) ^ d else 0) + 1 / (V d l : ℝ)) :=
                  mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hθ_pos.le)
              _ = _ := by ring
        _ = θ⁻¹ * ((H ∩ B).card : ℝ) / (r : ℝ) ^ d + θ⁻¹ * (H.card : ℝ) / (V d l : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            have hBsum : (∑ x ∈ H, θ⁻¹ * (if x ∈ B then (1 : ℝ) / (r : ℝ) ^ d else 0)) =
                θ⁻¹ * ((H ∩ B).card : ℝ) / (r : ℝ) ^ d := by
              rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have heq : H.filter (fun x => x ∈ B) = H ∩ B := by ext x; simp [mem_inter, mem_filter]
              rw [heq]; ring
            rw [hBsum]; ring
        _ ≤ θ⁻¹ * 1 + θ⁻¹ * 1 := by
            have h1 : ((H ∩ B).card : ℝ) / (r : ℝ) ^ d ≤ 1 := by
              rw [div_le_one (pow_pos hr_pos d), ← hB_cardR]
              exact_mod_cast card_le_card inter_subset_right
            have h2 : (H.card : ℝ) / (V d l : ℝ) ≤ 1 := by
              rw [div_le_one hV_pos, ← hU_card]; exact_mod_cast card_le_univ H
            have hm1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hθ_pos.le)
            have hm2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hθ_pos.le)
            linarith [show θ⁻¹ * ((H ∩ B).card : ℝ) / (r : ℝ) ^ d = θ⁻¹ * (((H ∩ B).card : ℝ) / (r : ℝ) ^ d) by ring,
              show θ⁻¹ * (H.card : ℝ) / (V d l : ℝ) = θ⁻¹ * ((H.card : ℝ) / (V d l : ℝ)) by ring]
        _ ≤ 4 := by
            have hinv2 : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ_pos (by norm_num)]; linarith
            linarith
    by_cases hqu : u ∈ quietSlices ex
    · have hnot_or : ((J ∩ B).card : ℝ) / (B.card : ℝ) < θ / 2 ∨ (J.card : ℝ) / (V d l : ℝ) < θ / 2 := by
        unfold normOk at hok
        by_cases h1 : θ / 2 ≤ ((J ∩ B).card : ℝ) / (B.card : ℝ)
        · right; by_contra h2; push Not at h2; exact hok ⟨hqu, h1, h2⟩
        · exact Or.inl (lt_of_not_ge h1)
      have hfail_ge : (1 : ℝ) ≤ 4 * (|((H ∩ B).card : ℝ) / (B.card : ℝ) - θ| +
          (((H ∩ B).card : ℝ) / (B.card : ℝ) - ((J ∩ B).card : ℝ) / (B.card : ℝ)) +
          |(H.card : ℝ) / (V d l : ℝ) - θ| +
          ((H.card : ℝ) / (V d l : ℝ) - (J.card : ℝ) / (V d l : ℝ))) := by
        rcases hnot_or with hlt | hlt
        · have := neg_le_abs (((H ∩ B).card : ℝ) / (B.card : ℝ) - θ)
          linarith [abs_nonneg ((H.card : ℝ) / (V d l : ℝ) - θ)]
        · have := neg_le_abs ((H.card : ℝ) / (V d l : ℝ) - θ)
          linarith [abs_nonneg (((H ∩ B).card : ℝ) / (B.card : ℝ) - θ)]
      linarith
    · have h4 : (if u ∉ quietSlices ex then (4 : ℝ) else 0) = 4 := if_pos hqu
      have hnn16 : 0 ≤ 16 * (|((H ∩ B).card : ℝ) / (B.card : ℝ) - θ| +
          (((H ∩ B).card : ℝ) / (B.card : ℝ) - ((J ∩ B).card : ℝ) / (B.card : ℝ)) +
          |(H.card : ℝ) / (V d l : ℝ) - θ| +
          ((H.card : ℝ) / (V d l : ℝ) - (J.card : ℝ) / (V d l : ℝ))) := by
        have := abs_nonneg (((H ∩ B).card : ℝ) / (B.card : ℝ) - θ)
        have := abs_nonneg ((H.card : ℝ) / (V d l : ℝ) - θ)
        linarith
      linarith

open Classical in
/-- Complement identity: hole density minus `1 - bL` equals `bL` minus blocked density on any `D`. -/
private lemma hole_frac_sub_eq {d l N : ℕ} {p q : ℝ}
    (cfg : SwitchCfg d l N × SoftCfg d l) {D : Finset (X d l)} (hDne : D.Nonempty) :
    ((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D).card : ℝ) / (D.card : ℝ) - (1 - bL d l N p q) =
      bL d l N p q - ((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ D).card : ℝ) / (D.card : ℝ) := by
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDne.card_pos
  have hdisj : Disjoint (expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D)
      (blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ D) := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨y, hyC, hyt⟩ := (mem_H0_extractExposure_empty_iff d l N cfg.1 cfg.2 x).mp (mem_inter.mp hx1).1
    have hyf := (mem_blockedSeam_iff d l (permOf d l N cfg.1) cfg.2 x).mp (mem_inter.mp hx2).1 y hyC
    rw [hyt] at hyf; exact Bool.noConfusion hyf
  have hunion : (expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D) ∪
      (blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ D) = D := by
    ext x; simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨_, hxD⟩ | ⟨_, hxD⟩) <;> exact hxD
    · intro hxD
      by_cases hxH : x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0
      · exact Or.inl ⟨hxH, hxD⟩
      · right; refine ⟨(mem_blockedSeam_iff d l (permOf d l N cfg.1) cfg.2 x).mpr fun y hyC => ?_, hxD⟩
        cases hxy : cfg.2 y with
        | false => rfl
        | true => exfalso; exact hxH ((mem_H0_extractExposure_empty_iff d l N cfg.1 cfg.2 x).mpr ⟨y, hyC, hxy⟩)
  have hsum_c : ((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D).card : ℝ) +
      ((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ D).card : ℝ) = (D.card : ℝ) := by
    exact_mod_cast (by rw [← card_union_of_disjoint hdisj, hunion])
  have hdiv : ((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D).card : ℝ) / (D.card : ℝ) +
      ((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ D).card : ℝ) / (D.card : ℝ) = 1 := by
    rw [← add_div, hsum_c, div_self hDpos.ne']
  linarith

open Classical in
/-- Expected fraction of non-quiet slices bounded by `d * V * β / N`. -/
private lemma expect_nonQuiet_le {d l N : ℕ} (hN1 : 1 ≤ N) {β p q : ℝ}
    (hp_eq : p = β / (N : ℝ)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg * (if u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) then (4 : ℝ) else 0) ≤
    4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp0 hp1 hq0 hq1
  have hswap : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg * (if u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) then (4 : ℝ) else 0) =
      (4 / (N : ℝ)) * ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
        ((univ.filter (fun u : Fin N => u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2))).card : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro cfg _
    have hcard_u : (∑ u : Fin N, if u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) then (4 : ℝ) else 0) =
        4 * ((univ.filter (fun u : Fin N => u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2))).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← Finset.mul_sum, hcard_u]; ring
  rw [hswap]
  have hcard_le : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
      ((univ.filter (fun u : Fin N => u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2))).card : ℝ) ≤
      ((univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true)).card : ℝ) := by
    intro cfg
    let ex := extractExposure d l N ∅ cfg.1 cfg.2
    have h1 : (univ.filter (fun u : Fin N => u ∉ quietSlices ex)).card = N - (quietSlices ex).card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun u => u ∈ quietSlices ex)
      have hqeq : univ.filter (fun u : Fin N => u ∈ quietSlices ex) = quietSlices ex := by ext u; simp
      rw [hqeq, card_univ, Fintype.card_fin] at hpart; omega
    have h2 := card_quietSlices_ge ex
    have hsub : univ.filter (fun m : Fin (M_steps d l N) => ex.revealed m = some true) ⊆
        univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true) := by
      intro m hm; exact mem_filter.mpr ⟨mem_univ _, extractExposure_revealed_eq_flatCfg_T ∅ cfg.1 cfg.2 m (mem_filter.mp hm).2⟩
    have h3 : numActiveForced ex ≤ (univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true)).card :=
      card_le_card hsub
    exact_mod_cast (show (univ.filter (fun u : Fin N => u ∉ quietSlices ex)).card ≤ _ by omega)
  have hexp_flat : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
      ((univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true)).card : ℝ) =
      (d : ℝ) * (V d l : ℝ) * β := by
    have hcard_m : ∀ ω : SwitchCfg d l N,
        ((univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N ω m = true)).card : ℝ) =
        ∑ m : Fin (M_steps d l N), if flatCfg d l N ω m = true then (1 : ℝ) else 0 := fun ω => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard_m, Finset.mul_sum]; rw [Finset.sum_comm]
    have hper_m : ∀ m : Fin (M_steps d l N),
        (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          if flatCfg d l N cfg.1 m = true then (1 : ℝ) else 0) = p := by
      intro m; rw [Fintype.sum_prod_type]
      have h1 : ∀ ω : SwitchCfg d l N,
          (∑ ξ : SoftCfg d l, jointWeight d l N p q (ω, ξ) * if flatCfg d l N ω m = true then (1 : ℝ) else 0) =
          if flatCfg d l N ω m = true then bernWeight d l N p ω else 0 := fun ω => by
        unfold jointWeight
        by_cases hm : flatCfg d l N ω m = true
        · rw [if_pos hm, if_pos hm]; simp only [mul_one, ← Finset.mul_sum, sum_softWeight_eq_one]
        · rw [if_neg hm, if_neg hm]; simp only [mul_zero, Finset.sum_const_zero]
      simp_rw [h1]; exact BoxVarianceAvg.prob_flatCfg_single_bern d l N p m
    simp_rw [hper_m, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold M_steps; push_cast; rw [hp_eq]; field_simp [hNpos.ne']
  calc (4 / (N : ℝ)) * ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          ((univ.filter (fun u : Fin N => u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2))).card : ℝ)
      ≤ (4 / (N : ℝ)) * ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          ((univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true)).card : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun cfg _ =>
          mul_le_mul_of_nonneg_left (hcard_le cfg) (hw_nn cfg)) (by positivity)
    _ = 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) := by rw [hexp_flat]; ring

open Classical in
/-- Helper 1 for Q18: box hole-density L1 fluctuation bound. -/
private lemma expect_abs_hB_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3)
    (hN : N_Q16 d l β r ≤ N) (z : X d l) :
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    let θ : ℝ := 1 - bL d l N p q
    let B := box d l z r
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ B).card : ℝ) / (B.card : ℝ) - θ| ≤
      Real.sqrt (2 * (2 + 3 * C_Q5 d β)) * t ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  let B := box d l z r
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  obtain ⟨hr2b, _, hr16, ht1, hq0, hq14, hq_lo, hr2d_le, _⟩ := r_Q16_basic_bounds hd hβ hr_lo hr_hi
  have ht_pos : 0 < t := by linarith
  have hβ_le_N : β ≤ (N : ℝ) := by
    have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβ_le_N
  have hw_nn := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  have hw_sum := sum_jointWeight_eq_one d l N p q
  have hB_card : B.card = r ^ d := card_box d l z r hr_hi
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
  have hvarB := box_var_blockedFrac_Q5 hd hβ hL hr2b hr_hi hq_lo hq14 hN_Q5 z
  have hqV : q * (V d l : ℝ) = t := div_mul_cancel₀ t hV_pos.ne'
  rw [hqV] at hvarB
  have hsq_eq : (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
        |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ B).card : ℝ) / (B.card : ℝ) - θ| ^ 2) =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
        ((((blockedSeam d l (permOf d l N cfg.1) cfg.2 ∩ B).card : ℝ) / (B.card : ℝ)) - bL d l N p q) ^ 2 := by
    apply Finset.sum_congr rfl; intro cfg _
    rw [sq_abs, hole_frac_sub_eq cfg hB_ne]; ring
  have hcs := weighted_sqrt_sum_le (jointWeight d l N p q)
    (fun cfg => |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ B).card : ℝ) / (B.card : ℝ) - θ| ^ 2)
    hw_nn hw_sum (fun _ => sq_nonneg _)
  have hC5_pos : 0 < C_Q5 d β := C_Q5_pos hd (by linarith)
  have hvar2 : (2 + 3 * C_Q5 d β) * ((r : ℝ) ^ (2 - (d : ℝ)) + t⁻¹) ≤
      2 * (2 + 3 * C_Q5 d β) * t⁻¹ := by nlinarith
  have hL_eq : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ B).card : ℝ) / (B.card : ℝ) - θ| =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          Real.sqrt (|((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ B).card : ℝ) / (B.card : ℝ) - θ| ^ 2) := by
    apply Finset.sum_congr rfl; intro cfg _; rw [Real.sqrt_sq (abs_nonneg _)]
  calc ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ B).card : ℝ) / (B.card : ℝ) - θ|
      ≤ Real.sqrt (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ B).card : ℝ) / (B.card : ℝ) - θ| ^ 2) := by
        rw [hL_eq]; exact hcs
    _ ≤ Real.sqrt (2 * (2 + 3 * C_Q5 d β) * t⁻¹) :=
        Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hvarB.trans hvar2)
    _ = Real.sqrt (2 * (2 + 3 * C_Q5 d β)) * t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (t⁻¹),
          ← Real.rpow_neg_one t, ← Real.rpow_mul ht_pos.le]; congr 2; norm_num

open Classical in
/-- Helper 2 for Q18: global hole-density L1 fluctuation bound. -/
private lemma expect_abs_hV_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3) (hN : N_Q16 d l β r ≤ N) :
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    let θ : ℝ := 1 - bL d l N p q
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) / (V d l : ℝ) - θ| ≤
      Real.sqrt 5 * t ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  obtain ⟨_, _, _, ht1, hq0, hq14, _, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo hr_hi
  have ht_pos : 0 < t := by linarith
  have hβ_le_N : β ≤ (N : ℝ) := by
    have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβ_le_N
  have hw_nn := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  have hw_sum := sum_jointWeight_eq_one d l N p q
  have hU_card : (univ : Finset (X d l)).card = V d l := card_X d l
  have hU_ne : (univ : Finset (X d l)).Nonempty := Finset.card_pos.mp (by rw [hU_card]; exact V_pos d l)
  have hvarV := var_blockedFrac_le d l N hp0 hp1 hq0 (by linarith)
  have hqV : q * (V d l : ℝ) = t := div_mul_cancel₀ t hV_pos.ne'
  rw [hqV] at hvarV
  have hsq_eq : (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
        |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) / (V d l : ℝ) - θ| ^ 2) =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
        ((((blockedSeam d l (permOf d l N cfg.1) cfg.2).card : ℝ) / (V d l : ℝ)) - bL d l N p q) ^ 2 := by
    apply Finset.sum_congr rfl; intro cfg _
    have hc := hole_frac_sub_eq (p := p) (q := q) cfg hU_ne
    rw [Finset.inter_univ, Finset.inter_univ, hU_card] at hc
    rw [sq_abs, hc]; ring
  have hN_err : 8 * (N : ℝ) * (((d : ℝ) * (V d l : ℝ)) * p) ^ 2 ≤ t⁻¹ := by
    have hrew : 8 * (N : ℝ) * (((d : ℝ) * (V d l : ℝ)) * p) ^ 2 = 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ) := by
      dsimp only [p]; field_simp [hNpos.ne']
    rw [hrew, div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ ht_pos]
    set E_big : ℝ := 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d +
      (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t +
      8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t
    have hEN : Nat.ceil E_big + 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    have hE_le_N : E_big ≤ (N : ℝ) :=
      (Nat.le_ceil E_big).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hEN))
    have hnn1 : 0 ≤ 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d := by positivity
    have hnn2 : 0 ≤ (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))) (sq_nonneg _)) ht_pos.le
    dsimp only [E_big] at hE_le_N; linarith
  have hcs := weighted_sqrt_sum_le (jointWeight d l N p q)
    (fun cfg => |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) / (V d l : ℝ) - θ| ^ 2)
    hw_nn hw_sum (fun _ => sq_nonneg _)
  have hL_eq : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) / (V d l : ℝ) - θ| =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          Real.sqrt (|((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) / (V d l : ℝ) - θ| ^ 2) := by
    apply Finset.sum_congr rfl; intro cfg _; rw [Real.sqrt_sq (abs_nonneg _)]
  calc ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) / (V d l : ℝ) - θ|
      ≤ Real.sqrt (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          |((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) / (V d l : ℝ) - θ| ^ 2) := by
        rw [hL_eq]; exact hcs
    _ ≤ Real.sqrt (5 * t⁻¹) := by
        apply Real.sqrt_le_sqrt; rw [hsq_eq]
        have : 4 / t = 4 * t⁻¹ := div_eq_mul_inv 4 t
        linarith [hvarV, hN_err]
    _ = Real.sqrt 5 * t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (t⁻¹),
          ← Real.rpow_neg_one t, ← Real.rpow_mul ht_pos.le]; congr 2; norm_num

open Classical in
/-- Helper 3 for Q18: expected qualified-hole loss on any nonempty region `D`. -/
private lemma expect_qual_diff_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3)
    (hN : N_Q16 d l β r ≤ N) (hN1 : 1 ≤ N) [NeZero ((l + 3) / b0_coarse d β)]
    (D : Finset (X d l)) (hDne : D.Nonempty) :
    let b := b0_coarse d β
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        (((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D).card : ℝ) / (D.card : ℝ) -
         ((qualSet b r hN1 β u cfg ∩ D).card : ℝ) / (D.card : ℝ)) ≤
    C_Q17_fail d β * t ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  obtain ⟨_, _, _, ht1, _, _, _, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo hr_hi
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDne.card_pos
  have hrew_diff : ∀ (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l),
      ((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D).card : ℝ) / (D.card : ℝ) -
        ((qualSet b r hN1 β u cfg ∩ D).card : ℝ) / (D.card : ℝ) =
      (1 / (D.card : ℝ)) * ∑ x ∈ D,
        if x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x
        then (1 : ℝ) else 0 := by
    intro u cfg
    have hsub : qualSet b r hN1 β u cfg ∩ D ⊆ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D :=
      Finset.inter_subset_inter (qualSet_subset_H0 b r hN1 β u cfg) Subset.rfl
    have hsdiff : (expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D) \ (qualSet b r hN1 β u cfg ∩ D) =
        D.filter (fun x => x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x) := by
      ext x; simp only [mem_sdiff, mem_inter, mem_filter, qualSet, mem_univ, true_and]
      tauto
    rw [← sub_div, ← Nat.cast_sub (card_le_card hsub), ← Finset.card_sdiff_of_subset hsub, hsdiff,
      ← Finset.sum_boole, div_eq_mul_inv, mul_comm, one_div]
  have hrew_sum : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D).card : ℝ) / (D.card : ℝ) -
           ((qualSet b r hN1 β u cfg ∩ D).card : ℝ) / (D.card : ℝ)) =
      (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg * ((1 / (D.card : ℝ)) * ∑ x ∈ D,
          if x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x
          then (1 : ℝ) else 0) := by
    congr 1; apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro cfg _; rw [hrew_diff u cfg]
  change (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        (((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ D).card : ℝ) / (D.card : ℝ) -
         ((qualSet b r hN1 β u cfg ∩ D).card : ℝ) / (D.card : ℝ)) ≤ _
  rw [hrew_sum]
  have hswap : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg * ((1 / (D.card : ℝ)) * ∑ x ∈ D,
          if x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x then (1 : ℝ) else 0) =
      (1 / (D.card : ℝ)) * ∑ x ∈ D, (1 / (N : ℝ)) * ∑ u : Fin N,
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x),
          jointWeight d l N p q cfg := by
    have h1 : ∀ u : Fin N, (∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg * ((1 / (D.card : ℝ)) * ∑ x ∈ D,
            if x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x then (1 : ℝ) else 0)) =
        (1 / (D.card : ℝ)) * ∑ x ∈ D, ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x),
          jointWeight d l N p q cfg := by
      intro u
      calc ∑ cfg, jointWeight d l N p q cfg * ((1 / (D.card : ℝ)) * ∑ x ∈ D,
              if x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x then (1 : ℝ) else 0)
          = ∑ cfg, ∑ x ∈ D, (1 / (D.card : ℝ)) * (if x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x
              then jointWeight d l N p q cfg else 0) := by
            apply Finset.sum_congr rfl; intro cfg _; rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
        _ = ∑ x ∈ D, ∑ cfg, (1 / (D.card : ℝ)) * (if x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg x
              then jointWeight d l N p q cfg else 0) := Finset.sum_comm
        _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum, Finset.sum_filter]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_comm (s := univ) (t := D)]
    rw [← mul_assoc, mul_comm (1 / (N : ℝ)), mul_assoc, Finset.mul_sum]
  rw [hswap]
  have htinv_le : t⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  calc (1 / (D.card : ℝ)) * ∑ x ∈ D, (1 / (N : ℝ)) * ∑ u : Fin N, _
      ≤ (1 / (D.card : ℝ)) * ∑ _x ∈ D, (C_Q17_fail d β * t⁻¹) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => prob_qualFail_Q17 hd hβ hL hr_lo hr_hi hN x) (by positivity)
    _ = C_Q17_fail d β * t⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hDpos.ne']
    _ ≤ C_Q17_fail d β * t ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left htinv_le (C_Q17_fail_pos hd (by linarith)).le

/-- Constant `C_Q18 d β` for `E[∑_{x ∈ H0} |f_src - fStar|] ≤ C_Q18 d β * t^(-1/2)`. -/
noncomputable def C_Q18 (d : ℕ) (β : ℝ) : ℝ :=
  16 * (Real.sqrt (2 * (2 + 3 * C_Q5 d β)) + Real.sqrt 5 + 2 * C_Q17_fail d β) + 4

lemma C_Q18_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_Q18 d β := by
  unfold C_Q18
  have h1 := C_Q5_pos hd hβ
  have h2 := C_Q17_fail_pos hd hβ
  positivity

open Classical in
/-- Section 15.8 eq (Q18): expected L1 source error
`E[∑_{x ∈ H0} |f_src - fStar|] ≤ C_Q18 d β * t^(-1/2)`. -/
theorem source_L1_error_Q18 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3)
    (hN : N_Q16 d l β r ≤ N) (z : X d l) :
    let b := b0_coarse d β
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    let θ : ℝ := 1 - bL d l N p q
    have hN1 : 1 ≤ N := by
      have : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN
      have : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) this
      have := b0_coarse_ge_4 d β; omega
    haveI : NeZero ((l + 3) / b) := ⟨by
      have h1 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
      have := b0_coarse_ge_4 d β
      have := (Nat.le_div_iff_mul_le (by omega : 1 ≤ b)).mpr h1; omega⟩
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
          |f_src b r hN1 β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) x -
            fStar r z θ (extractExposure d l N ∅ cfg.1 cfg.2) x| ≤
      C_Q18 d β * t ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_Q5
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  haveI : NeZero ((l + 3) / b) := ⟨by
    have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  obtain ⟨hr2b, hr120, hr16, ht1, hq0, hq14, hq_lo, hr2d_le, _⟩ :=
    r_Q16_basic_bounds hd hβ hr_lo hr_hi
  have ht_pos : 0 < t := by linarith
  have hβ_le_N : β ≤ (N : ℝ) := by
    have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβ_le_N
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  have hw_sum : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg = 1 :=
    sum_jointWeight_eq_one d l N p q
  have hbL_le : bL d l N p q ≤ 1 / 2 := (bL_le_half_of_q_ge hd hβ_boot hL_boot hN_boot hq_lo (by linarith)).2
  have hθ_ge : 1 / 2 ≤ θ := by dsimp only [θ]; linarith
  have hjensen := L1_f_src_le_F_src b r hN1 hp0 hp1 hq0.le (by linarith) z (fStar r z θ) (β := β) (θ := θ)
  let B := box d l z r
  have hB_card : B.card = r ^ d := card_box d l z r hr_hi
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
  have hU_card : (univ : Finset (X d l)).card = V d l := card_X d l
  have hU_ne : (univ : Finset (X d l)).Nonempty := Finset.card_pos.mp (by rw [hU_card]; exact V_pos d l)
  let hB (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
    ((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∩ B).card : ℝ) / (B.card : ℝ)
  let jB (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
    ((qualSet b r hN1 β u cfg ∩ B).card : ℝ) / (B.card : ℝ)
  let hV (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
    ((expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0).card : ℝ) / (V d l : ℝ)
  let jV (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
    ((qualSet b r hN1 β u cfg).card : ℝ) / (V d l : ℝ)
  have hE_hB := expect_abs_hB_le hd hβ hL hr_lo hr_hi hN z
  have hE_hV := expect_abs_hV_le hd hβ hr_lo hr_hi hN
  have hdB := expect_qual_diff_le hd hβ hL hr_lo hr_hi hN hN1 B hB_ne
  have hdV := expect_qual_diff_le hd hβ hL hr_lo hr_hi hN hN1 univ hU_ne
  dsimp only at hE_hB hE_hV hdB hdV
  simp only [Finset.inter_univ, hU_card] at hdV
  -- Expectation Term 5: non-quiet slices `(1/N) ∑ u, P(u ∉ quietSlices) * 4 ≤ 4 * t^(-1/2)`
  have hE_quiet : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg * (if u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) then (4 : ℝ) else 0) ≤
      4 * t ^ (-(1 / 2 : ℝ)) := by
    have h4N : 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) ≤ 4 * t⁻¹ := by
      set E_big : ℝ := 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d +
        (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t +
        8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t
      have hEN : Nat.ceil E_big + 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
      have hE_le_N : E_big ≤ (N : ℝ) :=
        (Nat.le_ceil E_big).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hEN))
      have hdv1 : (1 : ℝ) ≤ (d : ℝ) * (V d l : ℝ) * β := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have hV1 : (1 : ℝ) ≤ (V d l : ℝ) := by exact_mod_cast V_pos d l
        have h12 := one_le_mul_of_one_le_of_one_le hd1 hV1
        exact one_le_mul_of_one_le_of_one_le h12 (by linarith)
      have hpart : (d : ℝ) * (V d l : ℝ) * β * t ≤ (N : ℝ) := by
        have hsq : (d : ℝ) * (V d l : ℝ) * β ≤ ((d : ℝ) * (V d l : ℝ) * β) ^ 2 :=
          le_self_pow₀ hdv1 (by norm_num)
        have hnn1 : 0 ≤ 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d := by positivity
        have hnn2 : 0 ≤ (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t :=
          mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))) (sq_nonneg _)) ht_pos.le
        have h8 : 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t ≤ (N : ℝ) := by
          dsimp only [E_big] at hE_le_N; linarith only [hE_le_N, hnn1, hnn2]
        have h1 : (d : ℝ) * (V d l : ℝ) * β * t ≤ 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hsq, hdv1]) ht_pos.le
        linarith only [h1, h8]
      have h1 : 4 * ((d : ℝ) * (V d l : ℝ) * β * t) ≤ 4 * (N : ℝ) := by linarith only [hpart]
      rw [div_le_iff₀ hNpos, show 4 * t⁻¹ * (N : ℝ) = (4 * (N : ℝ)) / t by ring, le_div_iff₀ ht_pos]
      linarith only [h1]
    have htinv_le : t⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    exact (expect_nonQuiet_le hN1 rfl hp0 hp1 hq0.le (by linarith)).trans
      (h4N.trans (mul_le_mul_of_nonneg_left htinv_le (by norm_num)))
  -- Combine all terms!
  refine hjensen.trans ?_
  calc (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
              |F_src b r hN1 β θ z u cfg x - fStar r z θ (extractExposure d l N ∅ cfg.1 cfg.2) x|
      ≤ (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            (16 * (|hB cfg - θ| + (hB cfg - jB u cfg) + |hV cfg - θ| + (hV cfg - jV u cfg)) +
              (if u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) then (4 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun cfg _ =>
          mul_le_mul_of_nonneg_left (source_L1_ptwise_le b r hN1 hθ_ge (by omega) hr_hi z u cfg) (hw_nn cfg)) (by positivity)
    _ = 16 * ((∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * |hB cfg - θ|) +
              ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                jointWeight d l N p q cfg * (hB cfg - jB u cfg)) +
              (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * |hV cfg - θ|) +
              ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                jointWeight d l N p q cfg * (hV cfg - jV u cfg))) +
        (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg * (if u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) then (4 : ℝ) else 0) := by
        have hconst_u : ∀ F : (SwitchCfg d l N × SoftCfg d l) → ℝ,
            (1 / (N : ℝ)) * ∑ _u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, F cfg =
            ∑ cfg : SwitchCfg d l N × SoftCfg d l, F cfg := fun F => by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne']
        have hrew_in : ∀ (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l),
            jointWeight d l N p q cfg *
              (16 * (|hB cfg - θ| + (hB cfg - jB u cfg) + |hV cfg - θ| + (hV cfg - jV u cfg)) +
                (if u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) then (4 : ℝ) else 0)) =
            16 * (jointWeight d l N p q cfg * |hB cfg - θ|) +
            16 * (jointWeight d l N p q cfg * (hB cfg - jB u cfg)) +
            16 * (jointWeight d l N p q cfg * |hV cfg - θ|) +
            16 * (jointWeight d l N p q cfg * (hV cfg - jV u cfg)) +
            jointWeight d l N p q cfg * (if u ∉ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) then (4 : ℝ) else 0) :=
          fun _ _ => by ring
        simp_rw [hrew_in, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
        have hpull : ∀ (S : ℝ), (1 / (N : ℝ)) * (16 * S) = 16 * ((1 / (N : ℝ)) * S) := fun _ => by ring
        rw [hpull, hpull, hpull, hpull, hconst_u, hconst_u]
    _ ≤ 16 * (Real.sqrt (2 * (2 + 3 * C_Q5 d β)) * t ^ (-(1 / 2 : ℝ)) +
              C_Q17_fail d β * t ^ (-(1 / 2 : ℝ)) +
              Real.sqrt 5 * t ^ (-(1 / 2 : ℝ)) +
              C_Q17_fail d β * t ^ (-(1 / 2 : ℝ))) +
        4 * t ^ (-(1 / 2 : ℝ)) := by
        apply add_le_add _ hE_quiet
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith only [hE_hB, hdB, hE_hV, hdV]
    _ = C_Q18 d β * t ^ (-(1 / 2 : ℝ)) := by unfold C_Q18; ring

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyQ18
