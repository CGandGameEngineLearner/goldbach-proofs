import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureSchur
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.NashDecay
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ConfinedExit
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SliceFlows
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TorusBootstrap
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DelayedTail

/-!
# Section 7.2 Exposed-Jump Comparison and Master Finite-Torus Truncation Bound

Proves:
- Single-layer and multi-layer expected `L¹` comparison `cfgExp_l1_extSeg_rwSeg_le` (Eq. 22).
- Midpoint-splitting pointwise comparison `cfgExp_Kext_pow_sub_rwPeriodMat_le` (Eq. 23).
- Master finite-torus truncation theorem `finite_torus_truncation_bound`.
-/

namespace TothOCW

open scoped Matrix
open Classical

noncomputable section

/-! ## Section 3: Section 7.2 Exposed-Jump `L¹` Comparison (Eq. 22) -/

/-- `L¹`-contraction of a nonnegative column-stochastic matrix on `Tor d L`. -/
private lemma l1_mulVec_le {d L : ℕ} [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (hnn : ∀ y x, 0 ≤ M y x) (hcol : ∀ x, ∑ y : Tor d L, M y x = 1) (v : Tor d L → ℝ) :
    ∑ y : Tor d L, |(M *ᵥ v) y| ≤ ∑ x : Tor d L, |v x| := by
  calc ∑ y : Tor d L, |(M *ᵥ v) y|
      ≤ ∑ y : Tor d L, ∑ x : Tor d L, |M y x * v x| :=
        Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ x : Tor d L, ∑ y : Tor d L, M y x * |v x| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
        rw [abs_mul, abs_of_nonneg (hnn y x)]
    _ = ∑ x : Tor d L, (∑ y : Tor d L, M y x) * |v x| := by
        apply Finset.sum_congr rfl; intro x _; rw [← Finset.sum_mul]
    _ = ∑ x : Tor d L, |v x| := by
        apply Finset.sum_congr rfl; intro x _; rw [hcol x, one_mul]

/-- Single-layer expected `L¹` column difference between `extLayerMat` and `rwLayerMat`. -/
lemma cfgExp_l1_extLayer_rwLayer_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd3 : 3 ≤ d)
    (hN : 0 < N) {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hBlk1 : ∀ (s : Fin (numLayers d N)) (x : Tor d L),
      cfgProb (L := L) (N := N) (hd := by omega) β q
        (fun ω => x ∈ blockedEAt hL (by omega) hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL (by omega) hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (s : Fin (numLayers d N)) (x : Tor d L) :
    let hd : 0 < d := by omega
    let P := softPins d L N ∪ testPins s₀ T₀
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s y x - rwLayerMat hd β s y x|) ≤
      12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
  intro hd P
  set m := layerM hd s
  set mx := mate m x
  set e := edgeSwOf hL hd s x
  have hne : x ≠ mx := (mate_ne hL m x).symm
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : 0 ≤ 1 - pEdge β N := sub_nonneg.mpr pEdge_lt_one.le
  -- Pointwise column `L¹` bound:
  have hpt : ∀ ω : SwCfg d L N hd,
      (∑ y : Tor d L, |extLayerMat hL hd hN β P ω s y x - rwLayerMat hd β s y x|) ≤
      2 * pEdge β N * (if x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω then 1 else 0) +
      2 * (if ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) then 1 else 0) := by
    intro ω
    have hports : (x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) ↔
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) := by
      have hAB : (portA (Sum.inl e) = Sum.inl (s, x) ∧ portB (Sum.inl e) = Sum.inl (s, mx)) ∨
          (portA (Sum.inl e) = Sum.inl (s, mx) ∧ portB (Sum.inl e) = Sum.inl (s, x)) := by
        unfold e edgeSwOf portA portB
        by_cases ha : isAnchor (layerM hd s) x = true
        · left
          simp only [ha, dite_true, true_and]
          simp [mx, mate, m, ha]
        · right
          have haf : isAnchor (layerM hd s) x = false := Bool.eq_false_iff.mpr ha
          simp only [ha]
          constructor
          · simp [mx, mate, m, haf]
          · simp [stepT_prevT]
      unfold blockedAtLayer
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, or_comm]
    by_cases hclean : x ∉ blockedAtLayer hL hd hN P s ω ∧ mx ∉ blockedAtLayer hL hd hN P s ω
    · have hzero : ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s y x - rwLayerMat hd β s y x| = 0 := by
        apply Finset.sum_eq_zero; intro y _
        unfold extLayerMat rwLayerMat; simp [hclean.1, hclean.2, m, mx]
      rw [hzero]
      have h1 : 0 ≤ 2 * pEdge β N * (if x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω then (1 : ℝ) else 0) :=
        mul_nonneg (by linarith) (by split_ifs <;> norm_num)
      have h2 : 0 ≤ 2 * (if ω (Sum.inl e) = true ∧
          (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) then (1 : ℝ) else 0) :=
        mul_nonneg (by norm_num) (by split_ifs <;> norm_num)
      linarith
    · have hblk : x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω := by
        tauto
      have hblkP := hports.mp hblk
      have hsum2 : ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s y x - rwLayerMat hd β s y x| =
          |extLayerMat hL hd hN β P ω s x x - rwLayerMat hd β s x x| +
          |extLayerMat hL hd hN β P ω s mx x - rwLayerMat hd β s mx x| := by
        rw [← Finset.sum_subset (s₁ := {x, mx}) (Finset.subset_univ _), Finset.sum_pair hne]
        intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        unfold extLayerMat rwLayerMat
        have hlp : y ≠ layerPerm hL hd ω s x := by
          unfold layerPerm; dsimp only [Equiv.coe_fn_mk]
          split_ifs <;> [exact hy.2; exact hy.1]
        simp [hclean, hy.1, hy.2, hlp, m, mx]
      rw [hsum2]
      have hlp_def : layerPerm hL hd ω s x = if ω (Sum.inl e) then mx else x := rfl
      cases hωe : ω (Sum.inl e)
      · simp only [extLayerMat, rwLayerMat, hclean, ite_false, hlp_def, hωe, Bool.false_eq_true,
          ite_true, hne, hne.symm, hblk, hblkP, false_and, mul_one, mul_zero, add_zero, m, mx]
        rw [show (1 : ℝ) - (1 - pEdge β N) = pEdge β N by ring,
            show (0 : ℝ) - pEdge β N = -pEdge β N by ring,
            abs_neg, abs_of_nonneg hp0]
        linarith
      · simp only [extLayerMat, rwLayerMat, hclean, ite_false, hlp_def, hωe,
          ite_true, hne, hne.symm, hblk, hblkP, and_self, mul_one, m, mx]
        rw [show (0 : ℝ) - (1 - pEdge β N) = -(1 - pEdge β N) by ring,
            abs_neg, abs_of_nonneg hp1]
        linarith
  -- Take `cfgExp`:
  refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
  rw [cfgExp_add, cfgExp_const_mul, cfgExp_const_mul]
  have hind1 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      if x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω then (1 : ℝ) else 0) =
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) := by
    unfold cfgExp cfgProb; apply Finset.sum_congr rfl; intro ω _
    by_cases h : x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω <;> simp [h]
  have hind2 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      if ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) then (1 : ℝ) else 0) =
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        ω (Sum.inl e) = true ∧
          (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω)) := by
    unfold cfgExp cfgProb; apply Finset.sum_congr rfl; intro ω _
    by_cases h : ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) <;> simp [h]
  rw [hind1, hind2]
  have hp_div : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
  have h1_le_half : β / (N : ℝ) ≤ 1 / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    rw [div_le_div_iff₀ hNpos (by norm_num)]; nlinarith
  have hratio : pEdge β N / (1 - pEdge β N) ≤ 2 * (β / (N : ℝ)) := by
    have hden : (1 : ℝ) / 2 ≤ 1 - pEdge β N := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hP1 : cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) ≤
      2 * C₁ * β ^ (-(d : ℝ) / 2) := by
    have hle := cfgProb_or_le hβ hN hq0 hq1
      (fun ω => x ∈ blockedAtLayer hL hd hN P s ω) (fun ω => mx ∈ blockedAtLayer hL hd hN P s ω)
    have ha : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => x ∈ blockedAtLayer hL hd hN P s ω) ≤
        C₁ * β ^ (-(d : ℝ) / 2) :=
      (cfgProb_mono hβ hN hq0 hq1 (fun ω h => blockedAtLayer_subset_blockedEAt hL hd hN s₀ s T₀ ω h)).trans (hBlk1 s x)
    have hb : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => mx ∈ blockedAtLayer hL hd hN P s ω) ≤
        C₁ * β ^ (-(d : ℝ) / 2) :=
      (cfgProb_mono hβ hN hq0 hq1 (fun ω h => blockedAtLayer_subset_blockedEAt hL hd hN s₀ s T₀ ω h)).trans (hBlk1 s mx)
    linarith
  have hC1_nn : 0 ≤ C₁ * β ^ (-(d : ℝ) / 2) :=
    (cfgProb_nonneg hβ hN hq0 hq1 _).trans (hBlk1 s x)
  have hP2 : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω)) ≤
      4 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
    have hjump := cfgProb_exposed_jump_le hL hd hN hβ hq0 hq1 s₀ T₀ e
    let Te : Finset (Tor d L) := {e.1.2, stepT e.1.2 (mdir (layerM hd e.1.1))}
    have hTne : Te.Nonempty := ⟨e.1.2, by simp [Te]⟩
    have hTcard : Te.card ≤ 2 := Finset.card_le_two
    have hret := hRet2 e.1.1 Te hTne hTcard
    have hret_nn : 0 ≤ returnRate hL hd hN β q e.1.1 Te := returnRate_nonneg hL hd hN hβ hq0 hq1 _ _
    have h1 : (pEdge β N / (1 - pEdge β N)) * (2 * returnRate hL hd hN β q e.1.1 Te) ≤
        (2 * (β / (N : ℝ))) * (2 * (C₁ * β ^ (-(d : ℝ) / 2))) :=
      mul_le_mul hratio (by linarith) (by linarith) (by positivity)
    exact hjump.trans (h1.trans (by ring_nf; exact le_rfl))
  have hterm1 : 2 * pEdge β N * cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) ≤
      4 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hp_div (by norm_num : (0 : ℝ) ≤ 2)) hP1
      (cfgProb_nonneg hβ hN hq0 hq1 _) (by positivity)
    linarith [h1]
  linarith [hterm1, hP2]

/-- Eq. `(22)` expected `L¹` distance between `extSegMat *ᵥ v` and `rwSegMat *ᵥ v`, AND
between `(extSegMat)ᵀ *ᵥ v` and `(rwSegMat)ᵀ *ᵥ v`, for any deterministic distribution `v`. -/
theorem cfgExp_l1_extSeg_rwSeg_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd3 : 3 ≤ d)
    (hN : 0 < N) {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hBlk1 : ∀ (s : Fin (numLayers d N)) (x : Tor d L),
      cfgProb (L := L) (N := N) (hd := by omega) β q
        (fun ω => x ∈ blockedEAt hL (by omega) hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL (by omega) hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (s : Fin (numLayers d N)) (k : ℕ) :
    let hd : 0 < d := by omega
    let P := softPins d L N ∪ testPins s₀ T₀
    (∀ v : Tor d L → ℝ, (∀ x, 0 ≤ v x) → (∑ x : Tor d L, v x = 1) →
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ y : Tor d L, |((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v) y|) ≤
        (k : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2))) ∧
    (∀ v : Tor d L → ℝ, (∀ x, 0 ≤ v x) → (∑ x : Tor d L, v x = 1) →
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ v) y|) ≤
        (k : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2))) := by
  intro hd P
  have h1layer : ∀ (s' : Fin (numLayers d N)) (w : Tor d L → ℝ),
      (∀ x, 0 ≤ w x) → (∑ x : Tor d L, w x = 1) →
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s' - rwLayerMat hd β s') *ᵥ w) y|) ≤
      12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
    intro s' w hw_nn hw_sum
    have hpt : ∀ ω : SwCfg d L N hd,
        (∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s' - rwLayerMat hd β s') *ᵥ w) y|) ≤
        ∑ x : Tor d L, w x * (∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|) := by
      intro ω
      calc ∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s' - rwLayerMat hd β s') *ᵥ w) y|
          ≤ ∑ y : Tor d L, ∑ x : Tor d L, |(extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x) * w x| := by
            apply Finset.sum_le_sum; intro y _
            simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
            exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Tor d L, ∑ y : Tor d L, w x * |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x| := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
            rw [abs_mul, abs_of_nonneg (hw_nn x), mul_comm]
        _ = _ := by apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
    refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
    have hsum_e : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ x : Tor d L, w x * (∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|)) =
        ∑ x : Tor d L, w x * cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|) := by
      unfold cfgExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro ω _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [hsum_e]
    calc ∑ x : Tor d L, w x * cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|)
        ≤ ∑ x : Tor d L, w x * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
            (cfgExp_l1_extLayer_rwLayer_le hL hd3 hN hβ hq0 hq1 hN_big hBlk1 hRet2 s₀ T₀ s' x) (hw_nn x))
      _ = (∑ x : Tor d L, w x) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) := (Finset.sum_mul _ _ _).symm
      _ = 12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by rw [hw_sum, one_mul]
  constructor
  · induction k with
    | zero =>
      intro v _ _
      simp [extSegMat, rwSegMat, cfgExp]
    | succ k ih =>
      intro v hv_nn hv_sum
      set s_k := cycLayer s k
      have hpt : ∀ ω : SwCfg d L N hd,
          (∑ y : Tor d L, |((extSegMat hL hd hN β P ω s (k + 1) - rwSegMat hd β s (k + 1)) *ᵥ v) y|) ≤
          (∑ y : Tor d L, |((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v) y|) +
          (∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ (rwSegMat hd β s k *ᵥ v)) y|) := by
        intro ω
        have hdecomp : (extSegMat hL hd hN β P ω s (k + 1) - rwSegMat hd β s (k + 1)) *ᵥ v =
            extLayerMat hL hd hN β P ω s_k *ᵥ ((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v) +
            (extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ (rwSegMat hd β s k *ᵥ v) := by
          change (extLayerMat hL hd hN β P ω s_k * extSegMat hL hd hN β P ω s k -
              rwLayerMat hd β s_k * rwSegMat hd β s k) *ᵥ v = _
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
          congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hdecomp]
        let v1 : Tor d L → ℝ := extLayerMat hL hd hN β P ω s_k *ᵥ ((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v)
        let v2 : Tor d L → ℝ := (extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ (rwSegMat hd β s k *ᵥ v)
        have htri : (∑ y : Tor d L, |(v1 + v2) y|) ≤ (∑ y : Tor d L, |v1 y|) + (∑ y : Tor d L, |v2 y|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun y _ => abs_add_le (v1 y) (v2 y))
        refine htri.trans (sum_mono_pair ?_ le_rfl)
        exact l1_mulVec_le _ (extLayerMat_nonneg hL hd hN hβ P ω s_k)
          (extLayerMat_col_sum hL hd hN β P ω s_k) _
      have hw_nn : ∀ x, 0 ≤ (rwSegMat hd β s k *ᵥ v) x := fun x =>
        Finset.sum_nonneg (fun z _ => mul_nonneg ((rwSegMat_doubly_stoch hL hd hN hβ s k).1 x z) (hv_nn z))
      have hw_sum : ∑ x : Tor d L, (rwSegMat hd β s k *ᵥ v) x = 1 := by
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        calc ∑ z : Tor d L, ∑ x : Tor d L, rwSegMat hd β s k x z * v z
            = ∑ z : Tor d L, (∑ x : Tor d L, rwSegMat hd β s k x z) * v z := by
              apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
          _ = ∑ z : Tor d L, v z := by
              apply Finset.sum_congr rfl; intro z _
              rw [(rwSegMat_doubly_stoch hL hd hN hβ s k).2.2 z, one_mul]
          _ = 1 := hv_sum
      refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
      rw [cfgExp_add]
      have h1 := ih v hv_nn hv_sum
      have h2 := h1layer s_k (rwSegMat hd β s k *ᵥ v) hw_nn hw_sum
      push_cast; linarith
  · induction k with
    | zero =>
      intro v _ _
      simp [extSegMat, rwSegMat, cfgExp]
    | succ k ih =>
      intro v hv_nn hv_sum
      set s_k := cycLayer s k
      have hpt : ∀ ω : SwCfg d L N hd,
          (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s (k + 1))ᵀ - (rwSegMat hd β s (k + 1))ᵀ) *ᵥ v) y|) ≤
          (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ (rwLayerMat hd β s_k *ᵥ v)) y|) +
          (∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ v) y|) := by
        intro ω
        have hdecomp : ((extSegMat hL hd hN β P ω s (k + 1))ᵀ - (rwSegMat hd β s (k + 1))ᵀ) *ᵥ v =
            ((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ (rwLayerMat hd β s_k *ᵥ v) +
            (extSegMat hL hd hN β P ω s k)ᵀ *ᵥ ((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ v) := by
          change ((extLayerMat hL hd hN β P ω s_k * extSegMat hL hd hN β P ω s k)ᵀ -
              (rwLayerMat hd β s_k * rwSegMat hd β s k)ᵀ) *ᵥ v = _
          rw [Matrix.transpose_mul, Matrix.transpose_mul, extLayerMat_transpose, rwLayerMat_transpose hL hd hN]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
          congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hdecomp]
        let v1 : Tor d L → ℝ := ((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ (rwLayerMat hd β s_k *ᵥ v)
        let v2 : Tor d L → ℝ := (extSegMat hL hd hN β P ω s k)ᵀ *ᵥ ((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ v)
        have htri : (∑ y : Tor d L, |(v1 + v2) y|) ≤ (∑ y : Tor d L, |v1 y|) + (∑ y : Tor d L, |v2 y|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun y _ => abs_add_le (v1 y) (v2 y))
        refine htri.trans (sum_mono_pair le_rfl ?_)
        exact l1_mulVec_le _ (fun y x => (extSegMat_doubly_stoch hL hd hN hβ P ω s k).1 x y)
          (fun x => (extSegMat_doubly_stoch hL hd hN hβ P ω s k).2.1 x) _
      have hw_nn : ∀ x, 0 ≤ (rwLayerMat hd β s_k *ᵥ v) x := fun x => by
        let ω₀ : SwCfg d L N hd := fun _ => false
        rw [← extLayerMat_univ_eq_rwLayerMat hL hd hN β ω₀]
        exact Finset.sum_nonneg (fun z _ => mul_nonneg (extLayerMat_nonneg hL hd hN hβ Finset.univ ω₀ s_k x z) (hv_nn z))
      have hw_sum : ∑ x : Tor d L, (rwLayerMat hd β s_k *ᵥ v) x = 1 := by
        let ω₀ : SwCfg d L N hd := fun _ => false
        rw [← extLayerMat_univ_eq_rwLayerMat hL hd hN β ω₀]
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        calc ∑ z : Tor d L, ∑ x : Tor d L, extLayerMat hL hd hN β Finset.univ ω₀ s_k x z * v z
            = ∑ z : Tor d L, (∑ x : Tor d L, extLayerMat hL hd hN β Finset.univ ω₀ s_k x z) * v z := by
              apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
          _ = ∑ z : Tor d L, v z := by
              apply Finset.sum_congr rfl; intro z _
              rw [extLayerMat_col_sum hL hd hN β Finset.univ ω₀ s_k z, one_mul]
          _ = 1 := hv_sum
      refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
      rw [cfgExp_add]
      have h1 := ih (rwLayerMat hd β s_k *ᵥ v) hw_nn hw_sum
      have h2 := h1layer s_k v hv_nn hv_sum
      push_cast; linarith


end
end TothOCW
