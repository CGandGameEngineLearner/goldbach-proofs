import Mathlib
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureSchur
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.NashDecay
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ConfinedExit
import Conjectures.EdgePublic.TothPrescribedReturnGraph.SliceFlows
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TorusBootstrap
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DelayedTail

/-!
# Exposed-Jump Comparison, RW Pointwise Bounds, and Upper-Bound Recursion

Provides the comparison and upper-bound ingredients for `(D4)`:
- `cfgExp_l1_extSeg_rwSeg_le`: expected `L¹` comparison between `extSegMat` and `rwSegMat`.
- `rwSegMat_entry_le_of_long`, `rwSegMat_third_entry_le`, `rwPeriodMat_pow_entry_le`:
  deterministic RW entrywise bounds for long segments and period powers.
- `cfgExp_Kext_pow_sub_rwPeriodMat_le_any`: midpoint-splitting comparison `|(K^j) y a - (rw^j) y a|`
  for arbitrary `T₀` and `a, y ∈ T₀`.
- `ip_Uext_f_le_sum_Kext_pow`: exact upper-bound recursion for `⟨U_ext δ_a, f⟩`.
- `sum_rpow_neg_tail_le`: elementary tail sum bound `∑_{j=n₀+1}^{n₁} j^(-s) ≤ (s - 1)⁻¹ n₀^(1 - s)`.
-/

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Exposed-Jump `L¹` Comparison -/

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
        · left; simp only [ha, dite_true, true_and]; simp [mx, mate, m, ha]
        · right
          have haf : isAnchor (layerM hd s) x = false := Bool.eq_false_iff.mpr ha
          simp only [ha]; constructor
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
    · have hblk : x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω := by tauto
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
  refine (cfgExp_mono hβ hN hq0 hq1 hpt).trans ?_
  have hI1 : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => if x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω then (1 : ℝ) else 0) =
      cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω) := by
    unfold cfgExp cfgProb; apply Finset.sum_congr rfl; intro ω _; by_cases h : x ∈ blockedAtLayer hL hd hN P s ω ∨ mx ∈ blockedAtLayer hL hd hN P s ω <;> simp [h]
  have hI2 : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => if ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) then (1 : ℝ) else 0) =
      cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω)) := by
    unfold cfgExp cfgProb; apply Finset.sum_congr rfl; intro ω _
    by_cases h : ω (Sum.inl e) = true ∧ (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω) <;> simp [h]
  rw [cfgExp_add, cfgExp_const_mul, cfgExp_const_mul, hI1, hI2]
  have hp_div : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
  have h1_le_half : β / (N : ℝ) ≤ 1 / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    rw [div_le_div_iff₀ hNpos (by norm_num)]; nlinarith
  have hratio : pEdge β N / (1 - pEdge β N) ≤ 2 * (β / (N : ℝ)) := by
    have hden : (1 : ℝ) / 2 ≤ 1 - pEdge β N := by linarith
    rw [div_le_iff₀ (by linarith)]; nlinarith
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
  have hP2 : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      ω (Sum.inl e) = true ∧
        (portA (Sum.inl e) ∈ blockedSet hL hd hN P ω ∨ portB (Sum.inl e) ∈ blockedSet hL hd hN P ω)) ≤
      4 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
    have hjump := cfgProb_exposed_jump_le hL hd hN hβ hq0 hq1 s₀ T₀ e
    let Te : Finset (Tor d L) := {e.1.2, stepT e.1.2 (mdir (layerM hd e.1.1))}
    have hret := hRet2 e.1.1 Te ⟨e.1.2, by simp [Te]⟩ Finset.card_le_two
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

/-- Multi-layer expected `L¹` distance between `extSegMat *ᵥ v` and `rwSegMat *ᵥ v` (forward & backward). -/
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
        _ = ∑ x : Tor d L, w x * (∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|) := by
            apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
    calc cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s' - rwLayerMat hd β s') *ᵥ w) y|)
        ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ∑ x : Tor d L, w x * (∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|)) :=
          cfgExp_mono hβ hN hq0 hq1 hpt
      _ = ∑ x : Tor d L, w x * cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ∑ y : Tor d L, |extLayerMat hL hd hN β P ω s' y x - rwLayerMat hd β s' y x|) := by
          unfold cfgExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro ω _
          apply Finset.sum_congr rfl; intro y _; ring
      _ ≤ ∑ x : Tor d L, w x * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
            (cfgExp_l1_extLayer_rwLayer_le hL hd3 hN hβ hq0 hq1 hN_big hBlk1 hRet2 s₀ T₀ s' x) (hw_nn x))
      _ = 12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
  constructor
  · induction k generalizing s with
    | zero =>
      intro v _ _; simp [extSegMat, rwSegMat, cfgExp]
    | succ k ih =>
      intro v hv_nn hv_sum
      let s_k := cycLayer s k
      let w : Tor d L → ℝ := rwSegMat hd β s k *ᵥ v
      have hw_nn : ∀ x, 0 ≤ w x := fun x =>
        Finset.sum_nonneg (fun z _ => mul_nonneg ((rwSegMat_doubly_stoch hL hd hN hβ s k).1 x z) (hv_nn z))
      have hw_sum : ∑ x : Tor d L, w x = 1 := by
        simp only [w, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        calc ∑ z : Tor d L, ∑ x : Tor d L, rwSegMat hd β s k x z * v z
            = ∑ z : Tor d L, (∑ x : Tor d L, rwSegMat hd β s k x z) * v z := by
              apply Finset.sum_congr rfl; intro z _; rw [← Finset.sum_mul]
          _ = ∑ z : Tor d L, v z := by
              apply Finset.sum_congr rfl; intro z _
              rw [(rwSegMat_doubly_stoch hL hd hN hβ s k).2.2 z, one_mul]
          _ = 1 := hv_sum
      have hpt : ∀ ω : SwCfg d L N hd,
          (∑ y : Tor d L, |((extSegMat hL hd hN β P ω s (k + 1) - rwSegMat hd β s (k + 1)) *ᵥ v) y|) ≤
          (∑ y : Tor d L, |((extSegMat hL hd hN β P ω s k - rwSegMat hd β s k) *ᵥ v) y|) +
          (∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ w) y|) := by
        intro ω
        set A_l := extLayerMat hL hd hN β P ω s_k
        set R_l := rwLayerMat (L := L) hd β s_k
        set A_k := extSegMat hL hd hN β P ω s k
        set R_k := rwSegMat (L := L) hd β s k
        have hdecomp : (extSegMat hL hd hN β P ω s (k + 1) - rwSegMat hd β s (k + 1)) *ᵥ v =
            A_l *ᵥ ((A_k - R_k) *ᵥ v) + (A_l - R_l) *ᵥ w := by
          have he : extSegMat hL hd hN β P ω s (k + 1) = A_l * A_k := rfl
          have hr : rwSegMat hd β s (k + 1) = R_l * R_k := rfl
          rw [he, hr]; funext y
          simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub,
            Matrix.sub_mul, Pi.sub_apply, Pi.add_apply, w, R_k]; ring
        rw [hdecomp]
        set u₁ := A_l *ᵥ ((A_k - R_k) *ᵥ v)
        set u₂ := (A_l - R_l) *ᵥ w
        calc ∑ y : Tor d L, |(u₁ + u₂) y|
            ≤ ∑ y : Tor d L, (|u₁ y| + |u₂ y|) :=
              Finset.sum_le_sum (fun y _ => abs_add_le (u₁ y) (u₂ y))
          _ = (∑ y : Tor d L, |u₁ y|) + (∑ y : Tor d L, |u₂ y|) := Finset.sum_add_distrib
          _ ≤ (∑ y : Tor d L, |((A_k - R_k) *ᵥ v) y|) + (∑ y : Tor d L, |u₂ y|) := by
              exact add_le_add
                (l1_mulVec_le A_l (extLayerMat_nonneg hL hd hN hβ P ω s_k)
                  (extLayerMat_col_sum hL hd hN β P ω s_k) _) le_rfl
      have hexp := cfgExp_mono hβ hN hq0 hq1 hpt
      rw [cfgExp_add] at hexp
      have h1 := ih s v hv_nn hv_sum
      have h2 := h1layer s_k w hw_nn hw_sum
      push_cast; linarith [hexp, h1, h2]
  · induction k generalizing s with
    | zero =>
      intro v _ _; simp [extSegMat, rwSegMat, cfgExp]
    | succ k ih =>
      intro v hv_nn hv_sum
      let s_k := cycLayer s k
      let w : Tor d L → ℝ := rwLayerMat (L := L) hd β s_k *ᵥ v
      let ω₀ : SwCfg d L N hd := fun _ => false
      have hrw_eq : rwLayerMat (L := L) hd β s_k = extLayerMat hL hd hN β Finset.univ ω₀ s_k :=
        (extLayerMat_univ_eq_rwLayerMat hL hd hN β ω₀ s_k).symm
      have hw_nn : ∀ x, 0 ≤ w x := fun x =>
        Finset.sum_nonneg (fun z _ => mul_nonneg (by rw [hrw_eq]; exact extLayerMat_nonneg hL hd hN hβ _ ω₀ s_k x z) (hv_nn z))
      have hw_sum : ∑ x : Tor d L, w x = 1 := by
        simp only [w, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        calc ∑ z : Tor d L, ∑ x : Tor d L, rwLayerMat hd β s_k x z * v z
            = ∑ z : Tor d L, (∑ x : Tor d L, rwLayerMat hd β s_k x z) * v z := by
              apply Finset.sum_congr rfl; intro z _; rw [← Finset.sum_mul]
          _ = ∑ z : Tor d L, v z := by
              apply Finset.sum_congr rfl; intro z _
              rw [hrw_eq, extLayerMat_col_sum hL hd hN β _ ω₀ s_k z, one_mul]
          _ = 1 := hv_sum
      have hpt : ∀ ω : SwCfg d L N hd,
          (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s (k + 1))ᵀ - (rwSegMat hd β s (k + 1))ᵀ) *ᵥ v) y|) ≤
          (∑ y : Tor d L, |((extLayerMat hL hd hN β P ω s_k - rwLayerMat hd β s_k) *ᵥ v) y|) +
          (∑ y : Tor d L, |(((extSegMat hL hd hN β P ω s k)ᵀ - (rwSegMat hd β s k)ᵀ) *ᵥ w) y|) := by
        intro ω
        set A_l := extLayerMat hL hd hN β P ω s_k
        set R_l := rwLayerMat (L := L) hd β s_k
        set A_k := extSegMat hL hd hN β P ω s k
        set R_k := rwSegMat (L := L) hd β s k
        have hdecomp : ((extSegMat hL hd hN β P ω s (k + 1))ᵀ - (rwSegMat hd β s (k + 1))ᵀ) *ᵥ v =
            A_kᵀ *ᵥ ((A_l - R_l) *ᵥ v) + (A_kᵀ - R_kᵀ) *ᵥ w := by
          have he1 : (extSegMat hL hd hN β P ω s (k + 1))ᵀ = A_kᵀ * A_l := by
            have he : extSegMat hL hd hN β P ω s (k + 1) = A_l * A_k := rfl
            rw [he, Matrix.transpose_mul, extLayerMat_transpose]
          have hr1 : (rwSegMat (L := L) hd β s (k + 1))ᵀ = R_kᵀ * R_l := by
            have hr : rwSegMat (L := L) hd β s (k + 1) = R_l * R_k := rfl
            rw [hr, Matrix.transpose_mul, rwLayerMat_transpose hL hd hN]
          rw [he1, hr1]; funext y
          simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub,
            Matrix.sub_mul, Pi.sub_apply, Pi.add_apply, w, R_l]; ring
        rw [hdecomp]
        set u₁ := A_kᵀ *ᵥ ((A_l - R_l) *ᵥ v)
        set u₂ := (A_kᵀ - R_kᵀ) *ᵥ w
        calc ∑ y : Tor d L, |(u₁ + u₂) y|
            ≤ ∑ y : Tor d L, (|u₁ y| + |u₂ y|) :=
              Finset.sum_le_sum (fun y _ => abs_add_le (u₁ y) (u₂ y))
          _ = (∑ y : Tor d L, |u₁ y|) + (∑ y : Tor d L, |u₂ y|) := Finset.sum_add_distrib
          _ ≤ (∑ y : Tor d L, |((A_l - R_l) *ᵥ v) y|) + (∑ y : Tor d L, |u₂ y|) := by
              have hds := extSegMat_doubly_stoch hL hd hN hβ P ω s k
              exact add_le_add (l1_mulVec_le A_kᵀ (fun y x => hds.1 x y) (fun x => hds.2.1 x) _) le_rfl
      have hexp := cfgExp_mono hβ hN hq0 hq1 hpt
      rw [cfgExp_add] at hexp
      have h1 := h1layer s_k v hv_nn hv_sum
      have h2 := ih s w hw_nn hw_sum
      push_cast; linarith [hexp, h1, h2]

/-! ## Section 2: Deterministic RW Entrywise Bounds & Midpoint-Splitting Comparison -/

private lemma mulVec_eta_singleton_any {d L : ℕ} [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (a y : Tor d L) : (M *ᵥ etaT {a}) y = M y a := by
  simp only [Matrix.mulVec, dotProduct, etaT]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma ipT_eta_singleton_right_any {d L : ℕ} [NeZero L] (v : Tor d L → ℝ) (y : Tor d L) :
    ipT v (etaT {y}) = v y := by
  unfold ipT etaT
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ y) h

private lemma ipT_mul_mulVec_any {d L : ℕ} [NeZero L] (A B : Matrix (Tor d L) (Tor d L) ℝ)
    (u v : Tor d L → ℝ) :
    ipT ((B * A) *ᵥ u) v = ipT (A *ᵥ u) (Bᵀ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]; exact ipT_mulVec B (A *ᵥ u) v

/-- Deterministic RW entrywise bound for ANY segment `rwSegMat s k` of length `k ≥ 2 * d * R`. -/
theorem rwSegMat_entry_le_of_long {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q A A₀_rw C_rw exitB : ℝ} (hβ : 0 < β) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (hA_rw : A₀_rw ≤ A) (hA1 : 1 ≤ A) (hCrw : 0 < C_rw)
    (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (hRwNash : ∀ (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) {A' : ℝ}, A₀_rw ≤ A' →
      ∀ {R_lift : ℕ}, A' + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
      ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, 2 ≤ R →
      ∀ x ∈ boxT x₀ A', ∀ y ∈ boxT x₀ A',
        extSegBox hL hd hN β Finset.univ ω x₀ A' s_start (2 * d * R) y x ≤
          C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2))
    (s : Fin (numLayers d N)) {R k : ℕ} (hR2 : 2 ≤ R) (hk : 2 * d * R ≤ k)
    (hExit : ∀ x₀ : Fin d → ℤ,
      cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => exitMass hL hd hN β Finset.univ ω x₀ A s (2 * d * R) (redT x₀)) ≤ exitB)
    (y x : Tor d L) :
    rwSegMat (L := L) hd β s k y x ≤ C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) + exitB := by
  let ω₀ : SwCfg d L N hd := fun _ => false
  have hRL_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by linarith only [hA1, hLA]
    have hdiv : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    push_cast; linarith only [hL200, hdiv]
  have hA_lt_RL : A + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L < 4 * (L / 4 + 1) := by omega
    have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢; linarith only [hA1, hLA, hcast]
  set x₀ := liftT (L := L) 0 x
  have hx_red : redT (L := L) x₀ = x := redT_liftT 0 x
  have hx_box : x ∈ boxT x₀ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_red, rhoT_self]; linarith only [hA1]⟩
  have hconst_exit : ∀ ω : SwCfg d L N hd,
      exitMass hL hd hN β Finset.univ ω x₀ A s (2 * d * R) x =
      exitMass hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) x := by
    intro ω
    have hbox_eq : ∀ m, extSegBox hL hd hN β Finset.univ ω x₀ A s m =
        extSegBox hL hd hN β Finset.univ ω₀ x₀ A s m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        change extLayerBox hL hd hN β Finset.univ ω x₀ A (cycLayer s m) *
            extSegBox hL hd hN β Finset.univ ω x₀ A s m =
          extLayerBox hL hd hN β Finset.univ ω₀ x₀ A (cycLayer s m) *
            extSegBox hL hd hN β Finset.univ ω₀ x₀ A s m
        rw [ih]; congr 1
        ext u v; unfold extLayerBox
        rw [extLayerMat_univ_eq_rwLayerMat, extLayerMat_univ_eq_rwLayerMat]
    unfold exitMass; rw [hbox_eq]
  have hexit_le : exitMass hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) x ≤ exitB := by
    have heq : exitMass hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) x =
        cfgExp (L := L) (N := N) (hd := hd) β q
          (fun ω => exitMass hL hd hN β Finset.univ ω x₀ A s (2 * d * R) (redT x₀)) := by
      rw [hx_red]; unfold cfgExp; simp_rw [hconst_exit]; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
    rw [heq]; exact hExit x₀
  -- First bound `rwSegMat s (2*d*R) z x` for ALL `z : Tor d L`:
  have hbase : ∀ z : Tor d L,
      rwSegMat (L := L) hd β s (2 * d * R) z x ≤
        C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) + exitB := by
    intro z
    have hbox_le : extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) z x ≤
        C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
      by_cases hz : z ∈ boxT x₀ A
      · exact hRwNash ω₀ x₀ hA_rw hA_lt_RL hRL_lt s hR2 x hx_box z hz
      · rw [extSegBox_zero_of_not_mem_boxT_left hL hd hN β Finset.univ ω₀ x₀ A s (by positivity) hz]
        exact mul_nonneg hCrw.le (Real.rpow_nonneg (by positivity) _)
    have hout_le : rwSegMat (L := L) hd β s (2 * d * R) z x -
        extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) z x ≤
        exitMass hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) x := by
      have hdiff_nn : ∀ w : Tor d L, 0 ≤ rwSegMat (L := L) hd β s (2 * d * R) w x -
          extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) w x := fun w => by
        rw [← extSegMat_univ_eq_rwSegMat hL hd hN β ω₀]
        exact sub_nonneg.mpr (extSegBox_le_extSegMat hL hd hN hβ Finset.univ ω₀ x₀ A s (2 * d * R) w x)
      have h1 : rwSegMat (L := L) hd β s (2 * d * R) z x -
          extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) z x ≤
          ∑ w : Tor d L, (rwSegMat (L := L) hd β s (2 * d * R) w x -
            extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) w x) :=
        Finset.single_le_sum (fun w _ => hdiff_nn w) (Finset.mem_univ z)
      have hsum_eq : ∑ w : Tor d L, (rwSegMat (L := L) hd β s (2 * d * R) w x -
            extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) w x) =
          1 - ∑ w : Tor d L, extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) w x := by
        rw [Finset.sum_sub_distrib, (rwSegMat_doubly_stoch hL hd hN hβ s (2 * d * R)).2.2 x]
      rw [hsum_eq] at h1
      unfold exitMass
      have hbox_sum : ∑ w ∈ boxT x₀ A, extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) w x ≤
          ∑ w : Tor d L, extSegBox hL hd hN β Finset.univ ω₀ x₀ A s (2 * d * R) w x :=
        Finset.sum_le_univ_sum_of_nonneg (fun w =>
          extSegBox_nonneg hL hd hN hβ Finset.univ ω₀ x₀ A s (2 * d * R) w x)
      linarith only [h1, hbox_sum]
    linarith only [hbox_le, hout_le, hexit_le]
  -- Now multiply on the left by the doubly stochastic remainder `rwSegMat (k - 2*d*R)`:
  have hsplit : k = 2 * d * R + (k - 2 * d * R) := by omega
  rw [hsplit, ← rwSegMat_add hL hd hN, Matrix.mul_apply]
  calc ∑ z : Tor d L, rwSegMat (L := L) hd β (cycLayer s (2 * d * R)) (k - 2 * d * R) y z *
        rwSegMat (L := L) hd β s (2 * d * R) z x
      ≤ ∑ z : Tor d L, rwSegMat (L := L) hd β (cycLayer s (2 * d * R)) (k - 2 * d * R) y z *
          (C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) + exitB) :=
        Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hbase z)
          ((rwSegMat_doubly_stoch hL hd hN hβ _ _).1 y z))
    _ = (∑ z : Tor d L, rwSegMat (L := L) hd β (cycLayer s (2 * d * R)) (k - 2 * d * R) y z) *
          (C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) + exitB) := by rw [← Finset.sum_mul]
    _ = C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) + exitB := by
        rw [(rwSegMat_doubly_stoch hL hd hN hβ _ _).2.1 y, one_mul]

/-- Midpoint-splitting comparison `cfgExp |(K^j) y a - (rwPeriodMat^j) y a|` for arbitrary `T₀`
and `a, y ∈ T₀`, together with the deterministic RW bound `(rwPeriodMat^j) y a ≤ C_rw * (j * β)^(-d/2) + exit_n`. -/
theorem cfgExp_Kext_pow_sub_rwPeriodMat_le_any {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) (hN6 : 6 ∣ N)
    {β q C₁ A₀_rw C_rw : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp)
    (hC₁ : 0 < C₁) (hA0rw : 1 ≤ A₀_rw) (hCrw : 0 < C_rw)
    (hRwNash : ∀ (ω : SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A : ℝ}, A₀_rw ≤ A →
      ∀ {R_lift : ℕ}, A + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
      ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, 2 ≤ R →
      ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
        extSegBox hL bt.hd hN β Finset.univ ω x₀ A s_start (2 * d * R) y x ≤
          C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2))
    (hBoot_all : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card)
    (hBlk1 : ∀ (s : Fin (numLayers d N)) (x : Tor d L),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => x ∈ blockedEAt hL bt.hd hN s ω) ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (hRet2 : ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL bt.hd hN β q s T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (T₀ : Finset (Tor d L)) {a y : Tor d L} (ha : a ∈ T₀) (hy : y ∈ T₀)
    (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hLA_n : 100 * ((n : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β) + 1) ≤ (L : ℝ)) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
    let A_n : ℝ := (n : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β)
    let exit_n : ℝ := (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
    let p := β ^ (-(9 : ℝ) / 10)
    ((rwPeriodMat (L := L) bt.hd hN β ^ j) y a ≤
      C_rw * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) + exit_n) ∧
    (cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      |((Kext hL bt.hd hN β s₀ T₀ ω) ^ j) y a - ((rwPeriodMat (L := L) bt.hd hN β) ^ j) y a|) ≤
      12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) +
        2 * exit_n +
        10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A_n ^ d * p ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp))) := by
  let hd := bt.hd
  let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  intro s₀ A_n exit_n p
  let P := softPins d L N ∪ testPins s₀ T₀
  let A₁ : ℝ := max (max bt.A₀_all A₀_rw) bt.C_prop * β
  have hn1 : 1 ≤ n := hj1.trans hjn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hCA1 : 1 ≤ max (max bt.A₀_all A₀_rw) bt.C_prop := le_trans bt.hC_prop (le_max_right _ _)
  have hA₁_prop : bt.C_prop * β ≤ A₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
  have hA_nash : bt.A₀_nash ≤ A_n := by
    have h1 : bt.A₀_nash ≤ max (max bt.A₀_all A₀_rw) bt.C_prop :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : max (max bt.A₀_all A₀_rw) bt.C_prop ≤ A₁ :=
      le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by unfold A₁; positivity) hn_ge1))
  have hA_flow : bt.fc.A₀_flow ≤ A_n := by
    have h1 : bt.fc.A₀_flow ≤ max (max bt.A₀_all A₀_rw) bt.C_prop :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : max (max bt.A₀_all A₀_rw) bt.C_prop ≤ A₁ :=
      le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by unfold A₁; positivity) hn_ge1))
  have hA_rw : A₀_rw ≤ A_n := by
    have h1 : A₀_rw ≤ max (max bt.A₀_all A₀_rw) bt.C_prop :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : max (max bt.A₀_all A₀_rw) bt.C_prop ≤ A₁ :=
      le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by unfold A₁; positivity) hn_ge1))
  have hA1 : 1 ≤ A_n := hA0rw.trans hA_rw
  have hA_nn : 0 ≤ A_n := by linarith only [hA1]
  have hp0 : 0 ≤ p := Real.rpow_nonneg hβpos.le _
  obtain ⟨k6, hk6⟩ := hN6
  have hjN_ge2 : 2 ≤ j * N := by
    have : 6 ≤ N := by omega
    have : 1 * 6 ≤ j * N := Nat.mul_le_mul hj1 this
    omega
  -- Part 1: Deterministic RW pointwise bound directly from `rwSegMat_entry_le_of_long`!
  have hpart1 : ((rwPeriodMat (L := L) hd hN β) ^ j) y a ≤
      C_rw * ((j : ℝ) * β) ^ (-(d : ℝ) / 2) + exit_n := by
    rw [rwPeriodMat_pow_eq_rwSegMat hL]
    have hbound := rwSegMat_entry_le_of_long hL hd hN hβpos hq0.le hq1.le hA_rw hA1 hCrw hLA_n
      hRwNash s₀ (R := j * N) (k := 2 * d * (j * N)) hjN_ge2 le_rfl
      (fun x₀ => by
        simpa [A_n, A₁, exit_n] using
          (bt.hExitMulti hL hN hβ1 hq0.le hq1.le Finset.univ x₀ hA₁_prop s₀ n
            (Nat.mul_le_mul_right N hjn)).1) y a
    have hratio : ((j * N : ℕ) : ℝ) * β / (N : ℝ) = (j : ℝ) * β := by
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast; field_simp
    have hex_eq : (n : ℝ) * (2 * (Nat.floor A_n : ℝ) + 1) ^ d * Real.exp (-(bt.c_prop * β)) = exit_n := by
      unfold exit_n; push_cast; rw [neg_mul]
    rw [hratio] at hbound
    rw [hex_eq] at hbound
    exact hbound
  refine ⟨hpart1, ?_⟩
  -- Part 2: Midpoint-splitting comparison at `R = j * (N / 2)`!
  set R : ℕ := j * (N / 2)
  have h2R : 2 * R = j * N := by
    have hN2 : N / 2 = 3 * k6 := by omega
    dsimp only [R]; rw [hN2, hk6]; ring
  have hR_ge2 : 2 ≤ R := by
    have : 3 ≤ N / 2 := by omega
    have : 1 * 3 ≤ j * (N / 2) := Nat.mul_le_mul hj1 this
    omega
  have hR_le : R ≤ n * N := by
    have h1 : j * (N / 2) ≤ j * N := Nat.mul_le_mul_left j (Nat.div_le_self N 2)
    exact h1.trans (Nat.mul_le_mul_right N hjn)
  have hR_lift_ge : A_n + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L < 4 * (L / 4 + 1) := by omega
    have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢; linarith only [hA1, hLA_n, hcast]
  have hR_lift_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by linarith only [hA1, hLA_n]
    have hdiv : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    push_cast; linarith only [hL200, hdiv]
  let s_mid := cycLayer s₀ (2 * d * R)
  have hcyc_mid : cycLayer s_mid (2 * d * R) = s₀ := by
    dsimp only [s_mid]; rw [cycLayer_add_val]
    have hmul : 2 * d * R + 2 * d * R = j * numLayers d N := by
      unfold numLayers; calc 2 * d * R + 2 * d * R = 2 * d * (2 * R) := by ring
        _ = 2 * d * (j * N) := by rw [h2R]
        _ = j * (2 * d * N) := by ring
    rw [hmul, cycLayer_mul_numLayers]
  have hScale_R : ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hR_cast : (R : ℝ) = (j : ℝ) * (N : ℝ) / 2 := by
      have hcast : 2 * (R : ℝ) = (j : ℝ) * (N : ℝ) := by exact_mod_cast h2R
      linarith only [hcast]
    have hratio : β / 2 ≤ (R : ℝ) * β / (N : ℝ) := by
      rw [hR_cast]
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have heq : (j : ℝ) * (N : ℝ) / 2 * β / (N : ℝ) = (j : ℝ) * (β / 2) := by field_simp
      rw [heq]; nlinarith only [hjR, hβpos]
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hneg : -(d : ℝ) / 2 < 0 := by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; linarith only [this]
    have h1 : ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ (β / 2) ^ (-(d : ℝ) / 2) :=
      (Real.rpow_le_rpow_iff_of_neg (div_pos (mul_pos hR_pos hβpos) hNpos)
        (div_pos hβpos (by norm_num)) hneg).mpr hratio
    have h2 : (β / 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
      rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 2), neg_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    linarith only [h1, h2]
  let ω₀ : SwCfg d L N hd := fun _ => false
  set xa := liftT (L := L) 0 a
  set xy := liftT (L := L) 0 y
  have hxa_red : redT (L := L) xa = a := redT_liftT 0 a
  have hxy_red : redT (L := L) xy = y := redT_liftT 0 y
  have ha_mem : a ∈ boxT xa A_n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hxa_red, rhoT_self]; exact hA_nn⟩
  have hy_mem : y ∈ boxT xy A_n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hxy_red, rhoT_self]; exact hA_nn⟩
  have h2dR_pos : 0 < 2 * d * R := by positivity
  let u_rw : Tor d L → ℝ := rwSegMat hd β s₀ (2 * d * R) *ᵥ etaT {a}
  let v_rw : Tor d L → ℝ := (rwSegMat hd β s_mid (2 * d * R))ᵀ *ᵥ etaT {y}
  let u_box : Tor d L → ℝ := fun z => extSegBox hL hd hN β Finset.univ ω₀ xa A_n s₀ (2 * d * R) z a
  let u_out : Tor d L → ℝ := fun z => u_rw z - u_box z
  have hu_box_le : ∀ z : Tor d L, u_box z ≤ C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
    intro z
    by_cases hz : z ∈ boxT xa A_n
    · have h1 := hRwNash ω₀ xa hA_rw hR_lift_ge hR_lift_lt s₀ hR_ge2 a ha_mem z hz
      have h2 := mul_le_mul_of_nonneg_left hScale_R hCrw.le
      calc u_box z ≤ C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := h1
        _ ≤ C_rw * ((2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := h2
        _ = _ := by ring
    · have h0 := extSegBox_zero_of_not_mem_boxT_left hL hd hN β Finset.univ ω₀ xa A_n s₀ h2dR_pos hz (x := a)
      change u_box z = 0 at h0; rw [h0]; positivity
  have hu_out_nn : ∀ z : Tor d L, 0 ≤ u_out z := by
    intro z; dsimp only [u_out, u_rw, u_box]
    rw [mulVec_eta_singleton_any, ← extSegMat_univ_eq_rwSegMat hL hd hN β ω₀]
    linarith only [extSegBox_le_extSegMat hL hd hN hβpos Finset.univ ω₀ xa A_n s₀ (2 * d * R) z a]
  have hu_out_sum : ∑ z : Tor d L, u_out z ≤ exit_n := by
    have hsum_eq : ∑ z : Tor d L, u_out z = exitMass hL hd hN β Finset.univ ω₀ xa A_n s₀ (2 * d * R) a := by
      dsimp only [u_out, u_rw, u_box, exitMass]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ z : Tor d L, (rwSegMat hd β s₀ (2 * d * R) *ᵥ etaT {a}) z = 1 := by
        simp_rw [mulVec_eta_singleton_any]; exact (rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).2.2 a
      have h2 : ∑ z : Tor d L, extSegBox hL hd hN β Finset.univ ω₀ xa A_n s₀ (2 * d * R) z a =
          ∑ z ∈ boxT xa A_n, extSegBox hL hd hN β Finset.univ ω₀ xa A_n s₀ (2 * d * R) z a := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro z _ hz
        exact extSegBox_zero_of_not_mem_boxT_left hL hd hN β Finset.univ ω₀ xa A_n s₀ h2dR_pos hz (x := a)
      rw [h1, h2]
    rw [hsum_eq]
    have hconst_exit : ∀ ω : SwCfg d L N hd,
        exitMass hL hd hN β Finset.univ ω xa A_n s₀ (2 * d * R) a =
        exitMass hL hd hN β Finset.univ ω₀ xa A_n s₀ (2 * d * R) a := by
      intro ω
      have hbox_eq : ∀ k, extSegBox hL hd hN β Finset.univ ω xa A_n s₀ k =
          extSegBox hL hd hN β Finset.univ ω₀ xa A_n s₀ k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          change extLayerBox hL hd hN β Finset.univ ω xa A_n (cycLayer s₀ k) *
              extSegBox hL hd hN β Finset.univ ω xa A_n s₀ k =
            extLayerBox hL hd hN β Finset.univ ω₀ xa A_n (cycLayer s₀ k) *
              extSegBox hL hd hN β Finset.univ ω₀ xa A_n s₀ k
          rw [ih]; congr 1
          ext u v; unfold extLayerBox
          rw [extLayerMat_univ_eq_rwLayerMat, extLayerMat_univ_eq_rwLayerMat]
      unfold exitMass; rw [hbox_eq]
    have hexp_eq : exitMass hL hd hN β Finset.univ ω₀ xa A_n s₀ (2 * d * R) a =
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          exitMass hL hd hN β Finset.univ ω xa A_n s₀ (2 * d * R) (redT xa)) := by
      rw [hxa_red]; unfold cfgExp; simp_rw [hconst_exit]; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
    rw [hexp_eq]
    simpa [A_n, A₁, exit_n] using
      (bt.hExitMulti hL hN hβ1 hq0.le hq1.le Finset.univ xa hA₁_prop s₀ n hR_le).1
  have hrw_split : ((rwPeriodMat (L := L) hd hN β) ^ j) y a = ipT u_rw v_rw := by
    rw [rwPeriodMat_pow_eq_rwSegMat hL]
    have hseg : rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) =
        rwSegMat (L := L) hd β s_mid (2 * d * R) * rwSegMat (L := L) hd β s₀ (2 * d * R) := by
      have hlen : 2 * d * (j * N) = 2 * d * R + 2 * d * R := by
        calc 2 * d * (j * N) = 2 * d * (2 * R) := by rw [h2R]
          _ = 2 * d * R + 2 * d * R := by ring
      rw [hlen, rwSegMat_add hL hd hN]
    calc rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) y a
        = (rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) *ᵥ etaT {a}) y := by rw [mulVec_eta_singleton_any]
      _ = ipT (rwSegMat (L := L) hd β s₀ (2 * d * (j * N)) *ᵥ etaT {a}) (etaT {y}) := by
          rw [ipT_eta_singleton_right_any]
      _ = ipT u_rw v_rw := by rw [hseg, ipT_mul_mulVec_any]
  have hvrw_bd : ∀ z : Tor d L, 0 ≤ v_rw z ∧ v_rw z ≤ 1 := fun z => by
    dsimp only [v_rw]; rw [mulVec_eta_singleton_any, Matrix.transpose_apply]
    refine ⟨(rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).1 y z, ?_⟩
    have h1 := Finset.single_le_sum (fun w _ => (rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).1 y w)
      (Finset.mem_univ z)
    rw [(rwSegMat_doubly_stoch hL hd hN hβpos s_mid (2 * d * R)).2.1 y] at h1; exact h1
  let u_ext : SwCfg d L N hd → Tor d L → ℝ := fun ω => extSegMat hL hd hN β P ω s₀ (2 * d * R) *ᵥ etaT {a}
  let v_ext : SwCfg d L N hd → Tor d L → ℝ := fun ω => (extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ *ᵥ etaT {y}
  have hpt_cmp : ∀ ω : SwCfg d L N hd,
      |((Kext hL hd hN β s₀ T₀ ω) ^ j) y a - ((rwPeriodMat (L := L) hd hN β) ^ j) y a| ≤
      bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
        (∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT {a}) z|) +
      C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
        (∑ z : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT {y}) z|) +
      exitMassBwd hL hd hN β P ω xy A_n s_mid (2 * d * R) (redT xy) +
      exit_n +
      (if ¬ nashGood hL hd hN P xy A_n bt.M_nash s_mid R ω then (1 : ℝ) else 0) := by
    intro ω
    have hK_split : ((Kext hL hd hN β s₀ T₀ ω) ^ j) y a = ipT (u_ext ω) (v_ext ω) := by
      rw [Kext_pow_eq_extSegMat]
      have hseg : extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) =
          extSegMat hL hd hN β P ω s_mid (2 * d * R) * extSegMat hL hd hN β P ω s₀ (2 * d * R) := by
        have hlen : 2 * d * (j * N) = 2 * d * R + 2 * d * R := by
          calc 2 * d * (j * N) = 2 * d * (2 * R) := by rw [h2R]
            _ = 2 * d * R + 2 * d * R := by ring
        rw [hlen, extSegMat_add]
      calc extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) y a
          = (extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) *ᵥ etaT {a}) y := by rw [mulVec_eta_singleton_any]
        _ = ipT (extSegMat hL hd hN β P ω s₀ (2 * d * (j * N)) *ᵥ etaT {a}) (etaT {y}) := by
            rw [ipT_eta_singleton_right_any]
        _ = ipT (u_ext ω) (v_ext ω) := by rw [hseg, ipT_mul_mulVec_any]
    rw [hK_split, hrw_split]
    have htri : |ipT (u_ext ω) (v_ext ω) - ipT u_rw v_rw| ≤
        |ipT (u_ext ω - u_rw) (v_ext ω)| + |ipT u_rw (v_ext ω - v_rw)| := by
      have heq : ipT (u_ext ω) (v_ext ω) - ipT u_rw v_rw =
          ipT (u_ext ω - u_rw) (v_ext ω) + ipT u_rw (v_ext ω - v_rw) := by
        unfold ipT; simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      rw [heq]; exact abs_add_le _ _
    have hu_diff_bd : ∀ z, |u_ext ω z - u_rw z| ≤ 1 := by
      intro z
      have h1 : 0 ≤ u_ext ω z ∧ u_ext ω z ≤ 1 := by
        dsimp only [u_ext]; rw [mulVec_eta_singleton_any]
        refine ⟨(extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).1 z a, ?_⟩
        have h := Finset.single_le_sum (fun w _ => (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).1 w a)
          (Finset.mem_univ z)
        rw [(extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * R)).2.2 a] at h; exact h
      have h2 : 0 ≤ u_rw z ∧ u_rw z ≤ 1 := by
        dsimp only [u_rw]; rw [mulVec_eta_singleton_any]
        refine ⟨(rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).1 z a, ?_⟩
        have h := Finset.single_le_sum (fun w _ => (rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).1 w a)
          (Finset.mem_univ z)
        rw [(rwSegMat_doubly_stoch hL hd hN hβpos s₀ (2 * d * R)).2.2 a] at h; exact h
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hv_diff_bd : ∀ z, |v_ext ω z - v_rw z| ≤ 1 := by
      intro z
      have h1 : 0 ≤ v_ext ω z ∧ v_ext ω z ≤ 1 := by
        dsimp only [v_ext]; rw [mulVec_eta_singleton_any, Matrix.transpose_apply]
        refine ⟨(extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).1 y z, ?_⟩
        have h := Finset.single_le_sum (fun w _ => (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).1 y w)
          (Finset.mem_univ z)
        rw [(extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).2.1 y] at h; exact h
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, (hvrw_bd z).1, (hvrw_bd z).2]
    let v_box : Tor d L → ℝ := fun z => (extSegBox hL hd hN β P ω xy A_n s_mid (2 * d * R))ᵀ z y
    let v_out : Tor d L → ℝ := fun z => v_ext ω z - v_box z
    have hv_box_nn : ∀ z, 0 ≤ v_box z := fun z =>
      extSegBox_nonneg hL hd hN hβpos P ω xy A_n s_mid (2 * d * R) y z
    have hv_out_nn : ∀ z, 0 ≤ v_out z := fun z => by
      dsimp only [v_out, v_ext, v_box]; rw [mulVec_eta_singleton_any, Matrix.transpose_apply, Matrix.transpose_apply]
      linarith only [extSegBox_le_extSegMat hL hd hN hβpos P ω xy A_n s_mid (2 * d * R) y z]
    have hv_out_sum : ∑ z : Tor d L, v_out z = exitMassBwd hL hd hN β P ω xy A_n s_mid (2 * d * R) (redT xy) := by
      rw [hxy_red]; dsimp only [v_out, v_ext, v_box, exitMassBwd]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ z : Tor d L, ((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ *ᵥ etaT {y}) z = 1 := by
        simp_rw [mulVec_eta_singleton_any, Matrix.transpose_apply]
        exact (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * R)).2.1 y
      have h2 : ∑ z : Tor d L, (extSegBox hL hd hN β P ω xy A_n s_mid (2 * d * R))ᵀ z y =
          ∑ z ∈ boxT xy A_n, (extSegBox hL hd hN β P ω xy A_n s_mid (2 * d * R))ᵀ z y := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro z _ hz
        exact extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω xy A_n s_mid h2dR_pos hz (y := y)
      rw [h1, h2]
    have hT1 : |ipT (u_ext ω - u_rw) (v_ext ω)| ≤
        bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
          (∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT {a}) z|) +
        exitMassBwd hL hd hN β P ω xy A_n s_mid (2 * d * R) (redT xy) +
        (if ¬ nashGood hL hd hN P xy A_n bt.M_nash s_mid R ω then (1 : ℝ) else 0) := by
      have hsplit1 : |ipT (u_ext ω - u_rw) (v_ext ω)| ≤
          ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z + ∑ z : Tor d L, v_out z := by
        calc |ipT (u_ext ω - u_rw) (v_ext ω)|
            ≤ ∑ z : Tor d L, |(u_ext ω z - u_rw z) * v_ext ω z| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z +
              ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_out z := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _
              have hvnn : 0 ≤ v_ext ω z := by linarith only [hv_box_nn z, hv_out_nn z]
              rw [abs_mul, abs_of_nonneg hvnn]; dsimp only [v_out]; ring
          _ ≤ _ := by
              exact add_le_add le_rfl
                (Finset.sum_le_sum (fun z _ => mul_le_of_le_one_left (hv_out_nn z) (hu_diff_bd z)))
      rw [hv_out_sum] at hsplit1
      refine hsplit1.trans ?_
      by_cases hng : nashGood hL hd hN P xy A_n bt.M_nash s_mid R ω
      · simp only [hng, not_true_eq_false, ite_false, add_zero]
        have hvbox_le : ∀ z, v_box z ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
          intro z
          by_cases hz : z ∈ boxT xy A_n
          · by_cases hzb : z ∈ blockedAtLayer hL hd hN P s_mid ω
            · have hy_nb : ∀ w ∈ blockedAtLayer hL hd hN P (cycLayer s_mid (2 * d * R)) ω, etaT {y} w = 0 := by
                intro w hw; rw [hcyc_mid] at hw
                unfold etaT; split_ifs with hw_eq
                · exfalso; rw [Finset.mem_singleton.mp hw_eq] at hw
                  exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hy hw
                · rfl
              have hvb0 := extSegBox_transpose_mulVec_zero_on_blocked hL hd hN β s₀ T₀ ω xy A_n s_mid
                (2 * d * R) (etaT {y}) hy_nb z hzb
              rw [mulVec_eta_singleton_any] at hvb0
              change v_box z = 0 at hvb0; rw [hvb0]
              have := bt.hC_pt; positivity
            · have hy_nb : y ∉ blockedAtLayer hL hd hN P (cycLayer s_mid (2 * d * R)) ω := by
                rw [hcyc_mid]; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hy
              have h1 := bt.hNash hL hN hβpos hN_big Finset.subset_union_left ω xy hA_nash hR_lift_ge hR_lift_lt
                s_mid hR_ge2 hng z hz y hy_mem hzb hy_nb
              have h2 := mul_le_mul_of_nonneg_left hScale_R bt.hC_pt.le
              calc v_box z ≤ bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := h1
                _ ≤ bt.C_pt * ((2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) := h2
                _ = _ := by ring
          · have hvb0 := extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω xy A_n s_mid h2dR_pos hz (y := y)
            change v_box z = 0 at hvb0; rw [hvb0]
            have := bt.hC_pt; positivity
        have hbox_sum : ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z ≤
            bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
              ∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT {a}) z| := by
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z _
          rw [Matrix.sub_mulVec, Pi.sub_apply, mul_comm]
          exact mul_le_mul_of_nonneg_right (hvbox_le z) (abs_nonneg _)
        linarith only [hbox_sum]
      · simp only [hng, not_false_eq_true, ite_true]
        have hbox_le1 : ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z ≤ 1 := by
          calc ∑ z : Tor d L, |u_ext ω z - u_rw z| * v_box z
              ≤ ∑ z : Tor d L, v_box z :=
                Finset.sum_le_sum (fun z _ => mul_le_of_le_one_left (hv_box_nn z) (hu_diff_bd z))
            _ ≤ 1 := extSegBox_row_sum_le hL hd hN hβpos P ω xy A_n s_mid (2 * d * R) y
        have hnn_term : 0 ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
            ∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT {a}) z| :=
          mul_nonneg (by have := bt.hC_pt; positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        linarith only [hbox_le1, hnn_term]
    have hT2 : |ipT u_rw (v_ext ω - v_rw)| ≤
        C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
          (∑ z : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT {y}) z|) +
        exit_n := by
      have hu_box_nn : ∀ z, 0 ≤ u_box z := fun z =>
        extSegBox_nonneg hL hd hN hβpos Finset.univ ω₀ xa A_n s₀ (2 * d * R) z a
      calc |ipT u_rw (v_ext ω - v_rw)|
          ≤ ∑ z : Tor d L, |u_rw z * (v_ext ω z - v_rw z)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z : Tor d L, u_box z * |v_ext ω z - v_rw z| +
            ∑ z : Tor d L, u_out z * |v_ext ω z - v_rw z| := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _
            have hunn : 0 ≤ u_rw z := by linarith only [hu_box_nn z, hu_out_nn z]
            rw [abs_mul, abs_of_nonneg hunn]; dsimp only [u_out]; ring
        _ ≤ ∑ z : Tor d L, (C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) *
              |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT {y}) z| +
            ∑ z : Tor d L, u_out z := by
            apply add_le_add
            · apply Finset.sum_le_sum; intro z _
              rw [Matrix.sub_mulVec, Pi.sub_apply]
              exact mul_le_mul_of_nonneg_right (hu_box_le z) (abs_nonneg _)
            · exact Finset.sum_le_sum (fun z _ => mul_le_of_le_one_right (hu_out_nn z) (hv_diff_bd z))
        _ = C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
              (∑ z : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT {y}) z|) +
            ∑ z : Tor d L, u_out z := by rw [← Finset.mul_sum]
        _ ≤ _ := by exact add_le_add le_rfl hu_out_sum
    linarith only [htri, hT1, hT2]
  refine (cfgExp_mono hβpos hN hq0.le hq1.le hpt_cmp).trans ?_
  rw [cfgExp_add, cfgExp_add, cfgExp_add, cfgExp_add, cfgExp_const_mul, cfgExp_const_mul,
    cfgExp_indicator_eq_cfgProb]
  have hconst_exit : cfgExp (L := L) (N := N) (hd := hd) β q (fun _ => exit_n) = exit_n := by
    unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
  rw [hconst_exit]
  have heta_nn : ∀ c : Tor d L, ∀ z, 0 ≤ etaT {c} z := fun c z => by unfold etaT; split_ifs <;> norm_num
  have heta_sum : ∀ c : Tor d L, ∑ z : Tor d L, etaT {c} z = 1 := fun c => by unfold etaT; simp
  have hl1_fwd := (cfgExp_l1_extSeg_rwSeg_le hL bt.hd3 hN hβpos hq0.le hq1.le hN_big hBlk1 hRet2
    s₀ T₀ s₀ (2 * d * R)).1 (etaT {a}) (heta_nn a) (heta_sum a)
  have hl1_bwd := (cfgExp_l1_extSeg_rwSeg_le hL bt.hd3 hN hβpos hq0.le hq1.le hN_big hBlk1 hRet2
    s₀ T₀ s_mid (2 * d * R)).2 (etaT {y}) (heta_nn y) (heta_sum y)
  have hl1_scale : ((2 * d * R : ℕ) : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2)) ≤
      12 * (d : ℝ) * C₁ * (n : ℝ) * β ^ (1 - (d : ℝ) / 2) := by
    have h2R_le : ((2 * R : ℕ) : ℝ) ≤ (n : ℝ) * (N : ℝ) := by
      rw [h2R]; exact_mod_cast (Nat.mul_le_mul_right N hjn)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hratio : ((2 * d * R : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (d : ℝ) * (n : ℝ) * β := by
      have hcast : ((2 * d * R : ℕ) : ℝ) = (d : ℝ) * ((2 * R : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, mul_div_assoc', div_le_iff₀ hNpos]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2R_le (Nat.cast_nonneg d)) hβpos.le
      nlinarith only [hmul]
    have hβcomb : β * β ^ (-(d : ℝ) / 2) = β ^ (1 - (d : ℝ) / 2) := by
      rw [show β * β ^ (-(d : ℝ) / 2) = β ^ (1 : ℝ) * β ^ (-(d : ℝ) / 2) by rw [Real.rpow_one],
        ← Real.rpow_add hβpos]; congr 1; ring
    calc ((2 * d * R : ℕ) : ℝ) * (12 * C₁ * (β / (N : ℝ)) * β ^ (-(d : ℝ) / 2))
        = 12 * C₁ * (((2 * d * R : ℕ) : ℝ) * (β / (N : ℝ))) * β ^ (-(d : ℝ) / 2) := by ring
      _ ≤ 12 * C₁ * ((d : ℝ) * (n : ℝ) * β) * β ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity))
            (Real.rpow_nonneg hβpos.le _)
      _ = 12 * (d : ℝ) * C₁ * (n : ℝ) * (β * β ^ (-(d : ℝ) / 2)) := by ring
      _ = 12 * (d : ℝ) * C₁ * (n : ℝ) * β ^ (1 - (d : ℝ) / 2) := by rw [hβcomb]
  have hβ_comb2 : β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2) = β ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_add hβpos]; congr 1; ring
  have hmul1 : bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ z : Tor d L, |((extSegMat hL hd hN β P ω s₀ (2 * d * R) - rwSegMat hd β s₀ (2 * d * R)) *ᵥ etaT {a}) z|) ≤
      12 * (d : ℝ) * C₁ * bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) := by
    calc _ ≤ bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
            (12 * (d : ℝ) * C₁ * (n : ℝ) * β ^ (1 - (d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hl1_fwd.trans hl1_scale) (by have := bt.hC_pt; positivity)
      _ = 12 * (d : ℝ) * C₁ * bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) *
            (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) := by ring
      _ = _ := by rw [hβ_comb2]
  have hmul2 : C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ∑ z : Tor d L, |(((extSegMat hL hd hN β P ω s_mid (2 * d * R))ᵀ - (rwSegMat hd β s_mid (2 * d * R))ᵀ) *ᵥ etaT {y}) z|) ≤
      12 * (d : ℝ) * C₁ * C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) := by
    calc _ ≤ C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
            (12 * (d : ℝ) * C₁ * (n : ℝ) * β ^ (1 - (d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hl1_bwd.trans hl1_scale) (by positivity)
      _ = 12 * (d : ℝ) * C₁ * C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) *
            (β ^ (-(d : ℝ) / 2) * β ^ (1 - (d : ℝ) / 2)) := by ring
      _ = _ := by rw [hβ_comb2]
  have hexit_bwd : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      exitMassBwd hL hd hN β P ω xy A_n s_mid (2 * d * R) (redT xy)) ≤ exit_n := by
    simpa [A_n, A₁, exit_n] using
      (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P xy hA₁_prop s_mid n hR_le).2
  have hng_prob := cfgProb_not_nashGood_le bt hL hN hβpos hq0.le hq1.le hA_flow hLA_n
    hp0 hp_le hBoot_all (P := P) Finset.subset_union_left xy s_mid (R := R) (by omega)
  have hadd_mul :
      12 * (d : ℝ) * C₁ * bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) +
      12 * (d : ℝ) * C₁ * C_rw * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) =
      12 * (d : ℝ) * C₁ * (bt.C_pt + C_rw) * (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) * β ^ (1 - (d : ℝ)) := by ring
  linarith only [hmul1, hmul2, hadd_mul, hexit_bwd, hng_prob]

/-! ## Section 3: Upper-Bound Recursion & Elementary RW Tail Sum -/

/-- Exact pointwise upper-bound recursion for `ipT (Uext *ᵥ etaT {a}) f` (zero survival or overcount loss!). -/
lemma ip_Uext_f_le_sum_Kext_pow {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (ω : SwCfg d L N hd) (a : Tor d L) (n₁ : ℕ) (hn₁ : 1 ≤ n₁) :
    let K := Kext hL hd hN β s₀ T₀ ω
    let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
    ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT {a}) kd.f ≤
      (∑ j ∈ Finset.Icc 1 n₁, ∑ y ∈ T₀, (K ^ j) y a) +
      ipT ((K ^ n₁) *ᵥ etaT {a}) (kd.f - etaT T₀) := by
  intro K kd
  set g := kd.f - etaT T₀
  have hK_nn : ∀ k y x, 0 ≤ (K ^ k) y x := by
    intro k; induction k with
    | zero => intro y x; by_cases h : y = x <;> simp [h]
    | succ k ih =>
      intro y x; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg ((Kext_doubly_stoch hL hd hN hβ s₀ T₀ ω).1 y z) (ih z x))
  have hf_split : ∀ v : Tor d L → ℝ, ipT v kd.f = ipT v (etaT T₀) + ipT v g := fun v => by
    unfold ipT g; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hg_le_Kf : ∀ z : Tor d L, g z ≤ (Kᵀ *ᵥ kd.f) z := by
    intro z
    have hKf_nn : 0 ≤ (Kᵀ *ᵥ kd.f) z := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_nonneg (fun y _ => mul_nonneg ((Kext_doubly_stoch hL hd hN hβ s₀ T₀ ω).1 y z) (kd.hf_bounds y).1)
    by_cases hz : z ∈ T₀
    · have : g z = 0 := by simp [g, etaT, hz, kd.hf_on_T z hz]
      linarith only [this, hKf_nn]
    · have hgz : g z = ((Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ kd.f) z := by
        simp only [g, Pi.sub_apply, etaT, hz, ite_false, sub_zero]; exact kd.hf_off_T z hz
      rw [hgz]
      have hUeq : ((Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ kd.f) z = (1 - q) * (Kᵀ *ᵥ kd.f) z := by
        unfold Uext UextP; simp [Matrix.transpose_smul, Matrix.smul_mulVec, K]
      rw [hUeq]; nlinarith only [hq0, hq1, hKf_nn]
  have hip_eta : ∀ k : ℕ, ipT ((K ^ k) *ᵥ etaT {a}) (etaT T₀) = ∑ y ∈ T₀, (K ^ k) y a := by
    intro k; unfold ipT etaT
    rw [← Finset.sum_subset (s₁ := T₀) (Finset.subset_univ _)]
    · apply Finset.sum_congr rfl; intro y hy
      simp only [hy, ite_true, mul_one]; exact mulVec_eta_singleton_any (K ^ k) a y
    · intro y _ hy; simp [hy]
  have hstep : ∀ k : ℕ, ipT ((K ^ k) *ᵥ etaT {a}) g ≤
      (∑ y ∈ T₀, (K ^ (k + 1)) y a) + ipT ((K ^ (k + 1)) *ᵥ etaT {a}) g := by
    intro k
    have hv_nn : ∀ z : Tor d L, 0 ≤ ((K ^ k) *ᵥ etaT {a}) z := fun z => by
      rw [mulVec_eta_singleton_any]; exact hK_nn k z a
    have h1 : ipT ((K ^ k) *ᵥ etaT {a}) g ≤ ipT ((K ^ k) *ᵥ etaT {a}) (Kᵀ *ᵥ kd.f) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hg_le_Kf z) (hv_nn z))
    have h2 : ipT ((K ^ k) *ᵥ etaT {a}) (Kᵀ *ᵥ kd.f) = ipT ((K ^ (k + 1)) *ᵥ etaT {a}) kd.f := by
      rw [← ipT_mulVec, Matrix.mulVec_mulVec, pow_succ']
    rw [h2, hf_split, hip_eta (k + 1)] at h1
    exact h1
  have hbase : ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT {a}) kd.f ≤
      (∑ y ∈ T₀, (K ^ 1) y a) + ipT ((K ^ 1) *ᵥ etaT {a}) g := by
    have hU_eq : ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT {a}) kd.f =
        (1 - q) * ipT ((K ^ 1) *ᵥ etaT {a}) kd.f := by
      rw [pow_one]; unfold Uext UextP ipT
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, K]
    have hKf_nn : 0 ≤ ipT ((K ^ 1) *ᵥ etaT {a}) kd.f := by
      unfold ipT; apply Finset.sum_nonneg; intro z _
      rw [mulVec_eta_singleton_any]; exact mul_nonneg (hK_nn 1 z a) (kd.hf_bounds z).1
    rw [hU_eq, hf_split, hip_eta 1]
    nlinarith only [hq0, hq1, hKf_nn, hf_split ((K ^ 1) *ᵥ etaT {a}), hip_eta 1]
  have hind : ∀ m : ℕ, 1 ≤ m →
      ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT {a}) kd.f ≤
        (∑ j ∈ Finset.Icc 1 m, ∑ y ∈ T₀, (K ^ j) y a) + ipT ((K ^ m) *ᵥ etaT {a}) g := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < m + 1)) with rfl | hm1
      · simpa using hbase
      · have hprev := ih (by omega)
        have hst := hstep m
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        linarith only [hprev, hst]
  exact hind n₁ hn₁

/-- Elementary tail sum bound: for `s > 1` and `1 ≤ n₀`,
`∑ j ∈ Icc (n₀ + 1) n₁, (j : ℝ) ^ (-s) ≤ (s - 1)⁻¹ * (n₀ : ℝ) ^ (1 - s)`. -/
lemma sum_rpow_neg_tail_le {s : ℝ} (hs : 1 < s) (n₀ n₁ : ℕ) (hn₀ : 1 ≤ n₀) :
    ∑ j ∈ Finset.Icc (n₀ + 1) n₁, (j : ℝ) ^ (-s) ≤ (s - 1)⁻¹ * (n₀ : ℝ) ^ (1 - s) := by
  have hs1 : 0 < s - 1 := by linarith only [hs]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-s) ≤
        ((k : ℝ) ^ (1 - s) - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let f : ℝ → ℝ := fun t => -t ^ (1 - s) / (s - 1)
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt f (t ^ (-s)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hk_pos ht.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - s)) ((1 - s) * t ^ (1 - s - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
      have h2 : HasDerivAt f ((s - 1) * t ^ (1 - s - 1) / (s - 1)) t := by
        convert (h1.neg).div_const (s - 1) using 1; ring
      convert h2 using 1
      have hexp : 1 - s - 1 = -s := by ring
      rw [hexp]; field_simp [hs1.ne']
    have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      exact (((Real.continuousAt_rpow_const t (1 - s) (Or.inl ht_pos.ne')).neg).div_const (s - 1)).continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f (by linarith : (k : ℝ) < (k : ℝ) + 1) hcont
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
    have hderiv_c : deriv f c = c ^ (-s) := (hderiv c hc_mem).deriv
    rw [hderiv_c] at hc_eq
    have hc_pos : 0 < c := lt_trans hk_pos hc_mem.1
    have hle : ((k : ℝ) + 1) ^ (-s) ≤ c ^ (-s) :=
      (Real.rpow_le_rpow_iff_of_neg (by linarith) hc_pos (by linarith : -s < 0)).mpr hc_mem.2.le
    have hslope : (f ((k : ℝ) + 1) - f (k : ℝ)) / ((k : ℝ) + 1 - (k : ℝ)) =
        ((k : ℝ) ^ (1 - s) - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
      simp only [f, add_sub_cancel_left, div_one]; push_cast; ring
    rw [hslope] at hc_eq
    have hcast : ((k + 1 : ℕ) : ℝ) ^ (-s) = ((k : ℝ) + 1) ^ (-s) := by push_cast; rfl
    linarith only [hle, hc_eq, hcast]
  by_cases hle : n₀ ≤ n₁
  · have hshift : ∑ j ∈ Finset.Icc (n₀ + 1) n₁, (j : ℝ) ^ (-s) =
        ∑ k ∈ Finset.Ico n₀ n₁, ((k + 1 : ℕ) : ℝ) ^ (-s) := by
      refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ico]; omega
      · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj
        congr 1; exact_mod_cast (show j = (j - 1) + 1 by omega)
    rw [hshift]
    have htele : ∀ m : ℕ, n₀ ≤ m →
        ∑ k ∈ Finset.Ico n₀ m, (((k : ℝ) ^ (1 - s) - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1)) =
          ((n₀ : ℝ) ^ (1 - s) - (m : ℝ) ^ (1 - s)) / (s - 1) := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with rfl | hlt
        · simp
        · have hIco : Finset.Ico n₀ (m + 1) = insert m (Finset.Ico n₀ m) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih (by omega)]; ring
    calc ∑ k ∈ Finset.Ico n₀ n₁, ((k + 1 : ℕ) : ℝ) ^ (-s)
        ≤ ∑ k ∈ Finset.Ico n₀ n₁, (((k : ℝ) ^ (1 - s) - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1)) :=
          Finset.sum_le_sum (fun k hk => hstep k (by simp only [Finset.mem_Ico] at hk; omega))
      _ = ((n₀ : ℝ) ^ (1 - s) - (n₁ : ℝ) ^ (1 - s)) / (s - 1) := htele n₁ hle
      _ ≤ (n₀ : ℝ) ^ (1 - s) / (s - 1) := by
          have hnn : 0 ≤ (n₁ : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          exact div_le_div_of_nonneg_right (by linarith only [hnn]) hs1.le
      _ = (s - 1)⁻¹ * (n₀ : ℝ) ^ (1 - s) := by ring
  · have hemp : Finset.Icc (n₀ + 1) n₁ = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]; intro h1; omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr hs1.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end
end TothPRG
