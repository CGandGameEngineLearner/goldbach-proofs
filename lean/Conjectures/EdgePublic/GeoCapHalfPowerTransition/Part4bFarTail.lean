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
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellThin

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

/-! ## Section 1: Disjoint-Domain Fubini Identity for `ptsDoubleOn` -/

/-- When `E₁` and `E₂` are disjoint and `K` is integrable on `E₁ × E₂`, `ptsDoubleOn` equals
the iterated evaluation `ptsEvalOn ... E₁ (fun a => ptsEvalOn ... E₂ (K a))`. -/
lemma ptsDoubleOn_eq_iterated_ptsEvalOn_disjoint {d N n₁ n₂ : ℕ}
    {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} (hdisj : Disjoint E₁ E₂)
    {K : Amb d → Amb d → ℝ}
    (hInt_p : Integrable (fun p : S d × S d =>
      E₁.indicator (fun a => E₂.indicator (K a) (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (p.2 : Amb d)))
        (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (p.1 : Amb d))) ((sigma d).prod (sigma d)))
    (hInt_j : ∀ j : Fin n₂, Integrable (fun y : S d =>
      E₁.indicator (fun a => K a (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d)))
        (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d))) (sigma d)) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K =
      ptsEvalOn d N n₁ pts₁ E₁ (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a)) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hdisj_ne : ∀ (a b : S d), R • (a : Amb d) ∈ E₁ → R • (b : Amb d) ∈ E₂ → a ≠ b := by
    intro a b ha hb heq
    rw [heq] at ha
    exact Set.disjoint_left.mp hdisj ha hb
  have hterm1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      ∑ i : Fin n₁, E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d)))
        (R • (pts₁ i : Amb d)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : R • (pts₁ i : Amb d) ∈ E₁
    · rw [Set.indicator_of_mem h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
      · have hne := hdisj_ne (pts₁ i) (pts₂ j) h1 h2
        rw [Set.indicator_of_mem h2]
        split_ifs with h
        · rfl
        · exfalso; exact h ⟨hne, h1, h2⟩
      · rw [Set.indicator_of_notMem h2]; simp only [h2, and_false, ite_false]
    · rw [Set.indicator_of_notMem h1]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [h1, false_and, and_false, ite_false]
  have hsum_sub : (∑ i : Fin n₁, E₁.indicator (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a))
        (R • (pts₁ i : Amb d))) =
      (∑ i : Fin n₁, E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d)))
        (R • (pts₁ i : Amb d))) -
      (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : R • (pts₁ i : Amb d) ∈ E₁
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, Set.indicator_of_mem h1]; rfl
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, mul_zero, sub_zero]
  have hint_a_sum : Integrable (fun y₁ : S d => E₁.indicator (fun a =>
      ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) (R • (y₁ : Amb d))) (sigma d) := by
    have heq : (fun y₁ : S d => E₁.indicator (fun a =>
        ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) (R • (y₁ : Amb d))) =
        fun y₁ : S d => ∑ j : Fin n₂, E₂.indicator (fun b =>
          E₁.indicator (fun a => K a b) (R • (y₁ : Amb d))) (R • (pts₂ j : Amb d)) := by
      ext y₁
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂ <;> simp [Set.indicator, h1, h2]
      · rw [Set.indicator_of_notMem h1]
        symm; refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂ <;> simp [Set.indicator, h1, h2]
    rw [heq]
    refine integrable_finsetSum _ fun j _ => ?_
    by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
    · simp only [Set.indicator_of_mem h2]; exact hInt_j j
    · simp only [Set.indicator_of_notMem h2]; exact integrable_zero _ _ _
  have hint_a_int : Integrable (fun y₁ : S d => E₁.indicator (fun a =>
      (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d))) (sigma d) := by
    have heq : (fun y₁ : S d => E₁.indicator (fun a =>
        (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d))) =
        fun y₁ : S d => (N : ℝ) * ∫ y₂ : S d,
          E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) := by
      ext y₁
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · simp only [Set.indicator_of_mem h1]
      · simp only [Set.indicator_of_notMem h1, integral_zero, mul_zero]
    rw [heq]; exact hInt_p.integral_prod_left.const_mul (N : ℝ)
  have hint_split : ∫ y₁ : S d, E₁.indicator (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a))
        (R • (y₁ : Amb d)) ∂(sigma d) =
      (∑ j : Fin n₂, E₂.indicator (fun b =>
        ∫ y₁ : S d, E₁.indicator (fun a => K a b) (R • (y₁ : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) -
      (N : ℝ) * ∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    have hpt : (fun y₁ : S d => E₁.indicator (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a)) (R • (y₁ : Amb d))) =
        fun y₁ : S d => E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d)))
          (R • (y₁ : Amb d)) -
          E₁.indicator (fun a => (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d))
            (R • (y₁ : Amb d)) := by
      ext y₁
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, Set.indicator_of_mem h1]; rfl
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, sub_zero]
    rw [hpt, integral_sub hint_a_sum hint_a_int]
    congr 1
    · have heq : (fun y₁ : S d => E₁.indicator (fun a =>
          ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) (R • (y₁ : Amb d))) =
          fun y₁ : S d => ∑ j : Fin n₂, E₂.indicator (fun b =>
            E₁.indicator (fun a => K a b) (R • (y₁ : Amb d))) (R • (pts₂ j : Amb d)) := by
        ext y₁
        by_cases h1 : R • (y₁ : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂ <;> simp [Set.indicator, h1, h2]
        · rw [Set.indicator_of_notMem h1]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂ <;> simp [Set.indicator, h1, h2]
      rw [heq, integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
        · simp only [Set.indicator_of_mem h2]
        · simp only [Set.indicator_of_notMem h2, integral_zero]
      · intro j _
        by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
        · simp only [Set.indicator_of_mem h2]; exact hInt_j j
        · simp only [Set.indicator_of_notMem h2]; exact integrable_zero _ _ _
    · have heq : (fun y₁ : S d => E₁.indicator (fun a =>
          (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d))) =
          fun y₁ : S d => (N : ℝ) * ∫ y₂ : S d,
            E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) := by
        ext y₁
        by_cases h1 : R • (y₁ : Amb d) ∈ E₁
        · simp only [Set.indicator_of_mem h1]
        · simp only [Set.indicator_of_notMem h1, integral_zero, mul_zero]
      rw [heq, integral_const_mul]
  unfold ptsDoubleOn; dsimp only
  rw [hterm1]
  have h1 : (∑ i : Fin n₁, E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d)))
        (R • (pts₁ i : Amb d))) -
      (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d)) =
      ∑ i : Fin n₁, E₁.indicator (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a)) (R • (pts₁ i : Amb d)) := hsum_sub.symm
  have h2 : ptsEvalOn d N n₁ pts₁ E₁ (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a)) =
      (∑ i : Fin n₁, E₁.indicator (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a)) (R • (pts₁ i : Amb d))) -
      (N : ℝ) * ∫ y₁ : S d, E₁.indicator (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a)) (R • (y₁ : Amb d)) ∂(sigma d) := rfl
  rw [h1, h2, hint_split]; ring

/-! ## Section 2: Far-Tail Potential Cancellation (S3 / S5) -/

/-- Far-tail Riesz kernel outside radius `2 ^ (dyadicN W)`. -/
noncomputable def farTailK {d : ℕ} (s W : ℝ) (a b : Amb d) : ℝ :=
  (1 - stressChi (‖a - b‖ / (2 : ℝ) ^ (dyadicN W))) * ‖a - b‖ ^ (-s)

/-- Far-tail potential evaluated against the full signed measure `nuEval d N x`. -/
noncomputable def farTailPot {d : ℕ} (N : ℕ) (x : Fin N → S d) (s W : ℝ) (a : Amb d) : ℝ :=
  nuEval d N x (farTailK s W a)

lemma farTailK_zero_of_le {d : ℕ} {s W : ℝ} (hW1 : 1 ≤ W) {a b : Amb d}
    (hdist : ‖a - b‖ ≤ 4 * W) : farTailK s W a b = 0 := by
  unfold farTailK
  have h4W : 4 * W ≤ (2 : ℝ) ^ (dyadicN W) := dyadicN_ge hW1
  have h1 : stressChi (‖a - b‖ / (2 : ℝ) ^ (dyadicN W)) = 1 :=
    stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (hdist.trans h4W))
  rw [h1, sub_self, zero_mul]

/-- Derivative bound for a single Riesz shell potential `a ↦ nuEval d N x (fun b => rieszShellK s r (a - b))`
for `r ≥ 4 * W` (handling both `r ≤ R` directly and `R < r ≤ 8 * R` via a finite sphere POU). -/
lemma single_shell_pot_iteratedFDeriv_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p) (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hC_sc : 0 < C_sc) :
    ∃ C_sp : ℝ, 0 < C_sp ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {W r : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : 4 * W ≤ r) (_ : r ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let f_r : Amb d → ℝ := fun a => nuEval d N x (fun b => rieszShellK s r (a - b))
        ContDiff ℝ (m_ord : ℕ) f_r ∧
        ∀ j ≤ m_ord, ∀ a : Amb d, ‖a - R • z‖ ≤ 4 * W →
          ‖iteratedFDeriv ℝ j f_r a‖ ≤ C_sp * r ^ ((d : ℝ) - s - p - (j : ℝ)) := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨C_rsh, hC_rsh, hrsh⟩ := rieszShellK_iteratedFDeriv_bound (d := d) s (2 * m_ord)
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m_ord
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  set C_small : ℝ := C_sc * C_rsh * (3 : ℝ) ^ (m_ord : ℝ) * (3 : ℝ) ^ ((d : ℝ) - p)
  set C_big : ℝ := (C_pk * (2 : ℝ) ^ d) * C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) *
    (C_rsh * (2 ^ m_ord : ℝ))) * (2 : ℝ) ^ ((d : ℝ) - p) * max 1 ((16 : ℝ) ^ (p - (d : ℝ)))
  set C_sp : ℝ := max C_small C_big
  have hC_pou_pos : 0 < C_pou := by linarith
  refine ⟨C_sp, by positivity, fun {N} {x} hcfg {z} hz {W r} hW1 hWR h4Wr hr16R => ?_⟩
  intro R f_r
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hcfg.hN
  have hr_pos : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hK_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (rieszShellK (d := d) s r) :=
    (rieszShellK_contDiff hr_pos).of_le (WithTop.coe_le_coe.mpr le_top)
  -- Express `f_r = f_sum - N * f_int` and establish `ContDiff ℝ m_ord f_r`
  let f_sum : Amb d → ℝ := fun a => ∑ i : Fin N, rieszShellK s r (a - R • (x i : Amb d))
  let f_int : Amb d → ℝ := fun a => ∫ y : S d, rieszShellK s r (a - R • (y : Amb d)) ∂(sigma d)
  have hf_eq : f_r = fun a => f_sum a - (N : ℝ) * f_int a := rfl
  have hf_sum_cd : ContDiff ℝ (m_ord : ℕ) f_sum :=
    ContDiff.sum fun i _ => (hK_cd.of_le (by exact_mod_cast (show m_ord ≤ 2 * m_ord by omega))).comp
      (contDiff_id.sub contDiff_const)
  have hshift_deriv : ∀ j ≤ m_ord, ∀ a b : Amb d,
      iteratedFDeriv ℝ j (fun a' => rieszShellK s r (a' - b)) a =
        iteratedFDeriv ℝ j (rieszShellK s r) (a - b) := fun j _ a b => by
    have h1 : (fun a' => rieszShellK s r (a' - b)) = fun a' => rieszShellK s r (a' + (-b)) := by
      ext a'; simp [sub_eq_add_neg]
    rw [h1, iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (-b) a (f := rieszShellK s r), ← sub_eq_add_neg]
  have hf_int_info := contDiffOn_integral_finiteMeasure (μ := sigma d) (s := Set.univ) isOpen_univ
    (m := m_ord) (f := fun a (y : S d) => rieszShellK s r (a - R • (y : Amb d)))
    (M := fun j => C_rsh * r ^ (-s) * r ^ (-(j : ℝ)))
    (fun y => ((hK_cd.of_le (by exact_mod_cast (show m_ord ≤ 2 * m_ord by omega))).comp
      (contDiff_id.sub contDiff_const)).contDiffOn)
    (fun a _ j hj => by
      have heq : (fun y : S d => iteratedFDeriv ℝ j (fun a' => rieszShellK s r (a' - R • (y : Amb d))) a) =
          fun y : S d => iteratedFDeriv ℝ j (rieszShellK s r) (a - R • (y : Amb d)) :=
        funext fun y => hshift_deriv j hj a (R • (y : Amb d))
      rw [heq]
      have hcont_d : Continuous (iteratedFDeriv ℝ j (rieszShellK (d := d) s r)) :=
        (hK_cd.continuous_iteratedFDeriv (by exact_mod_cast (show j ≤ 2 * m_ord by omega)))
      exact (hcont_d.comp (continuous_const.sub (continuous_subtype_val.const_smul R))).aestronglyMeasurable)
    (fun y a _ j hj => by rw [hshift_deriv j hj a (R • (y : Amb d))]; exact hrsh hr_pos j (by omega) _)
  have hf_int_cd : ContDiff ℝ (m_ord : ℕ) f_int := contDiffOn_univ.mp hf_int_info.1
  have hf_cd : ContDiff ℝ (m_ord : ℕ) f_r := by
    rw [hf_eq]; exact hf_sum_cd.sub (contDiff_const.mul hf_int_cd)
  refine ⟨hf_cd, fun j hj a ha4W => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  -- Differentiate under the sum and integral
  have hsum_d : iteratedFDeriv ℝ j f_sum a v =
      ∑ i : Fin N, iteratedFDeriv ℝ j (rieszShellK s r) (a - R • (x i : Amb d)) v := by
    have hs := iteratedFDeriv_sum (u := Finset.univ)
      (f := fun i a' => rieszShellK s r (a' - R • (x i : Amb d))) (i := j)
      (fun i _ => (hK_cd.of_le (by exact_mod_cast (show j ≤ 2 * m_ord by omega))).comp (contDiff_id.sub contDiff_const))
    change iteratedFDeriv ℝ j (fun a' => ∑ i : Fin N, rieszShellK s r (a' - R • (x i : Amb d))) a v = _
    rw [hs, Finset.sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hshift_deriv j hj a (R • (x i : Amb d))]
  have hint_d : iteratedFDeriv ℝ j f_int a v =
      ∫ y : S d, iteratedFDeriv ℝ j (rieszShellK s r) (a - R • (y : Amb d)) v ∂(sigma d) := by
    have hd_i := iteratedFDeriv_integral_finiteMeasure_apply (μ := sigma d) (s := Set.univ) isOpen_univ
      (m := m_ord) (f := fun a' (y : S d) => rieszShellK s r (a' - R • (y : Amb d)))
      (M := fun i => C_rsh * r ^ (-s) * r ^ (-(i : ℝ)))
      (fun y => ((hK_cd.of_le (by exact_mod_cast (show m_ord ≤ 2 * m_ord by omega))).comp
        (contDiff_id.sub contDiff_const)).contDiffOn)
      (fun a' _ i hi => by
        have heq : (fun y : S d => iteratedFDeriv ℝ i (fun a'' => rieszShellK s r (a'' - R • (y : Amb d))) a') =
            fun y : S d => iteratedFDeriv ℝ i (rieszShellK s r) (a' - R • (y : Amb d)) :=
          funext fun y => hshift_deriv i hi a' (R • (y : Amb d))
        rw [heq]
        exact ((hK_cd.continuous_iteratedFDeriv (by exact_mod_cast (show i ≤ 2 * m_ord by omega))).comp
          (continuous_const.sub (continuous_subtype_val.const_smul R))).aestronglyMeasurable)
      (fun y a' _ i hi => by rw [hshift_deriv i hi a' (R • (y : Amb d))]; exact hrsh hr_pos i (by omega) _)
      (Set.mem_univ a) hj v
    dsimp only [f_int] at hd_i ⊢
    rw [hd_i]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only; rw [hshift_deriv j hj a (R • (y : Amb d))])
  have hf_d : iteratedFDeriv ℝ j f_r a v =
      nuEval d N x (fun b => iteratedFDeriv ℝ j (rieszShellK s r) (a - b) v) := by
    have hsub := congr_fun (iteratedFDeriv_sub (hf_sum_cd.of_le (by exact_mod_cast hj))
      (((contDiff_const (c := (N : ℝ))).mul hf_int_cd).of_le (by exact_mod_cast hj))) a
    have hsmul := iteratedFDeriv_const_smul_apply' (i := j) (a := (N : ℝ)) (x := a)
      (hf_int_cd.contDiffAt.of_le (by exact_mod_cast hj))
    have h1 : iteratedFDeriv ℝ j f_r a = iteratedFDeriv ℝ j f_sum a - (N : ℝ) • iteratedFDeriv ℝ j f_int a := by
      rw [hf_eq]; change iteratedFDeriv ℝ j (f_sum - fun a' => (N : ℝ) * f_int a') a = _
      rw [hsub, Pi.sub_apply]; exact congr_arg (iteratedFDeriv ℝ j f_sum a - ·) hsmul
    rw [h1, sub_apply, smul_apply, smul_eq_mul, hsum_d, hint_d]; rfl
  rw [Real.norm_eq_abs, hf_d]
  set P : ℝ := ∏ k : Fin j, ‖v k‖
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun k _ => norm_nonneg _
  let evalV : (ContinuousMultilinearMap ℝ (fun _ : Fin j => Amb d) ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun T => T v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } P (fun T => by rw [mul_comm]; exact T.le_opNorm v)
  have hevalV_norm : ‖evalV‖ ≤ P :=
    ContinuousLinearMap.opNorm_le_bound _ hP_nn fun T => by
      change |T v| ≤ P * ‖T‖; rw [mul_comm, ← Real.norm_eq_abs]; exact T.le_opNorm v
  let G : Amb d → ℝ := fun b => evalV (iteratedFDeriv ℝ j (rieszShellK s r) (a - b))
  have hKj_cd : ContDiff ℝ (m_ord : ℕ) (iteratedFDeriv ℝ j (rieszShellK (d := d) s r)) :=
    hK_cd.iteratedFDeriv_right (by norm_cast; omega)
  have hG_cd : ContDiff ℝ (m_ord : ℕ) G := evalV.contDiff.comp (hKj_cd.comp (contDiff_const.sub contDiff_id))
  have hG_bd : ∀ l ≤ m_ord, ∀ b : Amb d,
      ‖iteratedFDeriv ℝ l G b‖ ≤ (P * C_rsh * r ^ (-s - (j : ℝ))) * r ^ (-(l : ℝ)) := by
    intro l hl b
    have hclm := evalV.norm_iteratedFDeriv_comp_left
      ((hKj_cd.comp ((contDiff_const (c := a)).sub contDiff_id)).contDiffAt (x := b))
      (n := l) (by exact_mod_cast hl)
    change ‖iteratedFDeriv ℝ l (evalV ∘ fun b' => iteratedFDeriv ℝ j (rieszShellK s r) (a - b')) b‖ ≤ _
    refine hclm.trans ?_
    have hsub_eq : ‖iteratedFDeriv ℝ l (fun b' => iteratedFDeriv ℝ j (rieszShellK s r) (a - b')) b‖ =
        ‖iteratedFDeriv ℝ (l + j) (rieszShellK s r) (a - b)‖ := by
      have hcomp_sub : iteratedFDeriv ℝ l (fun b' => iteratedFDeriv ℝ j (rieszShellK s r) (a - b')) b =
          (-1 : ℝ) ^ l • iteratedFDeriv ℝ l (iteratedFDeriv ℝ j (rieszShellK s r)) (a - b) := by
        have h1 : (fun b' => iteratedFDeriv ℝ j (rieszShellK s r) (a - b')) =
            fun b' => (fun w => iteratedFDeriv ℝ j (rieszShellK s r) (a + w)) ((-1 : ℝ) • b') := by
          ext b'; simp [sub_eq_add_neg]
        rw [h1]
        have hc := congr_fun (iteratedFDeriv_comp_const_smul (i := l) (-1 : ℝ)
          ((hKj_cd.comp ((contDiff_const (c := a)).add contDiff_id)).of_le (by exact_mod_cast hl))) b
        have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) l a ((-1 : ℝ) • b)
          (f := iteratedFDeriv ℝ j (rieszShellK s r))
        simpa [sub_eq_add_neg] using hc.trans (congr_arg ((-1 : ℝ) ^ l • ·) hadd)
      have hnest : ∀ (k₁ k₂ : ℕ) (g : Amb d → ℝ) (w : Amb d),
          ‖iteratedFDeriv ℝ k₁ (iteratedFDeriv ℝ k₂ g) w‖ = ‖iteratedFDeriv ℝ (k₁ + k₂) g w‖ := by
        intro k₁
        induction k₁ with
        | zero => intro k₂ g w; rw [norm_iteratedFDeriv_zero, zero_add]
        | succ k₁ ih =>
          intro k₂ g w
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
            fderiv_iteratedFDeriv, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (k₂ + 1),
            show k₁ + (k₂ + 1) = k₁ + 1 + k₂ by omega]
      rw [hcomp_sub, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, hnest]
    change ‖evalV‖ * ‖iteratedFDeriv ℝ l (fun b' => iteratedFDeriv ℝ j (rieszShellK s r) (a - b')) b‖ ≤ _
    rw [hsub_eq]
    have hpow : r ^ (-s) * r ^ (-((l + j : ℕ) : ℝ)) = r ^ (-s - (j : ℝ)) * r ^ (-(l : ℝ)) := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; push_cast; ring
    calc ‖evalV‖ * ‖iteratedFDeriv ℝ (l + j) (rieszShellK s r) (a - b)‖
        ≤ P * (C_rsh * r ^ (-s) * r ^ (-((l + j : ℕ) : ℝ))) :=
          mul_le_mul hevalV_norm (hrsh hr_pos (l + j) (by omega) _) (norm_nonneg _) hP_nn
      _ = P * C_rsh * (r ^ (-s) * r ^ (-((l + j : ℕ) : ℝ))) := by ring
      _ = (P * C_rsh * r ^ (-s - (j : ℝ))) * r ^ (-(l : ℝ)) := by rw [hpow]; ring
  have hG_supp : ∀ b : Amb d, 2 * r < ‖a - b‖ → G b = 0 := by
    intro b hb
    have hopen : IsOpen {w : Amb d | 2 * r < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hev : Filter.EventuallyEq (𝓝 (a - b)) (rieszShellK s r) (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hb) fun w hw => rieszShellK_supp hr_pos (Or.inr hw.le)
    have h0 : iteratedFDeriv ℝ j (rieszShellK s r) (a - b) = 0 := by
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => ext _; simp
      | succ j' => exact iteratedFDeriv_const_zero_of_pos (Nat.succ_pos j') (0 : ℝ) (a - b)
    simp [G, h0]
  -- Case split: `r ≤ R` vs `R < r ≤ 8 * R`
  by_cases hrR : r ≤ R
  · have hRz_norm : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz, mul_one]
    have hG_supp3 : ∀ b : Amb d, 3 * r < ‖b - R • z‖ → G b = 0 := fun b hb => by
      apply hG_supp b
      have htri := norm_add_le (b - a) (a - R • z)
      rw [sub_add_sub_cancel, norm_sub_rev b a] at htri; linarith
    have hG_bd3 : ∀ l ≤ m_ord, ∀ b : Amb d,
        ‖iteratedFDeriv ℝ l G b‖ ≤ (P * C_rsh * (3 : ℝ) ^ (m_ord : ℝ) * r ^ (-s - (j : ℝ))) * (3 * r) ^ (-(l : ℝ)) := by
      intro l hl b
      have h1 := hG_bd l hl b
      have h3 : r ^ (-(l : ℝ)) = (3 : ℝ) ^ (l : ℝ) * (3 * r) ^ (-(l : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hr_pos.le, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero, one_mul]
      have h3l : (3 : ℝ) ^ (l : ℝ) ≤ (3 : ℝ) ^ (m_ord : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hl)
      rw [h3] at h1
      refine h1.trans ?_
      calc P * C_rsh * r ^ (-s - (j : ℝ)) * ((3 : ℝ) ^ (l : ℝ) * (3 * r) ^ (-(l : ℝ)))
          = (P * C_rsh * (3 : ℝ) ^ (l : ℝ) * r ^ (-s - (j : ℝ))) * (3 * r) ^ (-(l : ℝ)) := by ring
        _ ≤ (P * C_rsh * (3 : ℝ) ^ (m_ord : ℝ) * r ^ (-s - (j : ℝ))) * (3 * r) ^ (-(l : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3l (by positivity)) (by positivity)) (by positivity)
    have hc := hcfg.hcount (R • z) (3 * r) (P * C_rsh * (3 : ℝ) ^ (m_ord : ℝ) * r ^ (-s - (j : ℝ))) G
      hRz_norm (by linarith) (by linarith) (by positivity) hG_cd hG_supp3 hG_bd3
    refine hc.trans ?_
    rw [Real.mul_rpow (by norm_num) hr_pos.le]
    have hexp : r ^ (-s - (j : ℝ)) * r ^ ((d : ℝ) - p) = r ^ ((d : ℝ) - s - p - (j : ℝ)) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have hle_sp : C_small ≤ C_sp := le_max_left _ _
    calc C_sc * (P * C_rsh * (3 : ℝ) ^ (m_ord : ℝ) * r ^ (-s - (j : ℝ))) *
          ((3 : ℝ) ^ ((d : ℝ) - p) * r ^ ((d : ℝ) - p))
        = C_small * r ^ ((d : ℝ) - s - p - (j : ℝ)) * P := by rw [← hexp]; dsimp only [C_small]; ring
      _ ≤ C_sp * r ^ ((d : ℝ) - s - p - (j : ℝ)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_sp (by positivity)) hP_nn
  · push Not at hrR
    -- `R < r ≤ 8 * R`: finite sphere POU on `Set.univ` at radius `1` (physical radius `R`)
    obtain ⟨A_net, ζ, _, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
      hpou Set.univ R 1 hR_pos one_pos (by norm_num)
    have hdecomp : nuEval d N x G = ∑ c ∈ A_net, nuEval d N x (fun b => ζ c b * G b) := by
      have hpt : ∀ y : S d, G (R • (y : Amb d)) = ∑ c ∈ A_net, ζ c (R • (y : Amb d)) * G (R • (y : Amb d)) := fun y => by
        rw [← Finset.sum_mul, hζ_sum y (Set.mem_univ y), one_mul]
      have hint_c : ∀ c ∈ A_net, Integrable (fun y : S d => ζ c (R • (y : Amb d)) * G (R • (y : Amb d))) (sigma d) :=
        fun c _ => (((hζ_cd c).of_le (by simp) |>.mul hG_cd).continuous.comp
          (continuous_subtype_val.const_smul R)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hs1 : (∑ i : Fin N, G (R • (x i : Amb d))) =
          ∑ c ∈ A_net, ∑ i : Fin N, ζ c (R • (x i : Amb d)) * G (R • (x i : Amb d)) := by
        rw [Finset.sum_congr rfl fun i _ => hpt (x i), Finset.sum_comm]
      have hi1 : ∫ y : S d, G (R • (y : Amb d)) ∂(sigma d) =
          ∑ c ∈ A_net, ∫ y : S d, ζ c (R • (y : Amb d)) * G (R • (y : Amb d)) ∂(sigma d) := by
        rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ hint_c]
      change (∑ i : Fin N, G (R • (x i : Amb d))) - (N : ℝ) * ∫ y : S d, G (R • (y : Amb d)) ∂(sigma d) =
        ∑ c ∈ A_net, ((∑ i : Fin N, ζ c (R • (x i : Amb d)) * G (R • (x i : Amb d))) -
          (N : ℝ) * ∫ y : S d, ζ c (R • (y : Amb d)) * G (R • (y : Amb d)) ∂(sigma d))
      rw [hs1, hi1, Finset.sum_sub_distrib, Finset.mul_sum]
    have hcard_net : (A_net.card : ℝ) ≤ C_pk * (2 : ℝ) ^ d := by
      have h0 := hpk (northPole d) 1 2 A_net one_pos (by norm_num) (by norm_num)
        (fun c _ => norm_sub_le_two_on_sphere c (northPole d)) hA_sep
      simpa using h0
    have heach : ∀ c ∈ A_net, |nuEval d N x (fun b => ζ c b * G b)| ≤
        C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) * (P * C_rsh * (2 ^ m_ord : ℝ) * r ^ (-s - (j : ℝ)))) *
          (2 * R) ^ ((d : ℝ) - p) := by
      intro c hc
      have hRc_norm : ‖R • (c : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, show ‖(c : Amb d)‖ = 1 by simp, mul_one]
      have hζ_bd2 : ∀ l ≤ m_ord, ∀ b : Amb d,
          ‖iteratedFDeriv ℝ l (ζ c) b‖ ≤ (C_pou * (2 ^ m_ord : ℝ)) * (2 * R) ^ (-(l : ℝ)) := by
        intro l hl b
        have h1 := hζ_bd c hc l hl b; rw [one_mul] at h1
        have h2 : R ^ (-(l : ℝ)) = (2 : ℝ) ^ (l : ℝ) * (2 * R) ^ (-(l : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hR_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
        have h2l : (2 : ℝ) ^ (l : ℝ) ≤ (2 ^ m_ord : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hl
        rw [h2] at h1
        exact h1.trans (by
          calc C_pou * ((2 : ℝ) ^ (l : ℝ) * (2 * R) ^ (-(l : ℝ)))
              = (C_pou * (2 : ℝ) ^ (l : ℝ)) * (2 * R) ^ (-(l : ℝ)) := by ring
            _ ≤ (C_pou * (2 ^ m_ord : ℝ)) * (2 * R) ^ (-(l : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2l hC_pou_pos.le) (by positivity))
      have hG_bd2 : ∀ l ≤ m_ord, ∀ b : Amb d,
          ‖iteratedFDeriv ℝ l G b‖ ≤ (P * C_rsh * (2 ^ m_ord : ℝ) * r ^ (-s - (j : ℝ))) * (2 * R) ^ (-(l : ℝ)) := by
        intro l hl b
        have h1 := hG_bd l hl b
        have hr_le : r ^ (-(l : ℝ)) ≤ R ^ (-(l : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hR_pos hrR.le (by simp)
        have h2 : R ^ (-(l : ℝ)) = (2 : ℝ) ^ (l : ℝ) * (2 * R) ^ (-(l : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hR_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
        have h2l : (2 : ℝ) ^ (l : ℝ) ≤ (2 ^ m_ord : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hl
        calc ‖iteratedFDeriv ℝ l G b‖
            ≤ (P * C_rsh * r ^ (-s - (j : ℝ))) * R ^ (-(l : ℝ)) :=
              h1.trans (mul_le_mul_of_nonneg_left hr_le (by positivity))
          _ = (P * C_rsh * (2 : ℝ) ^ (l : ℝ) * r ^ (-s - (j : ℝ))) * (2 * R) ^ (-(l : ℝ)) := by rw [h2]; ring
          _ ≤ (P * C_rsh * (2 ^ m_ord : ℝ) * r ^ (-s - (j : ℝ))) * (2 * R) ^ (-(l : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2l (by positivity)) (by positivity)) (by positivity)
      have hprod_bd : ∀ l ≤ m_ord, ∀ b : Amb d,
          ‖iteratedFDeriv ℝ l (fun b' => ζ c b' * G b') b‖ ≤
            ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) * (P * C_rsh * (2 ^ m_ord : ℝ) * r ^ (-s - (j : ℝ)))) *
              (2 * R) ^ (-(l : ℝ)) := fun l hl b =>
        norm_iteratedFDeriv_mul_rescaled (by positivity) (by positivity) (by positivity)
          ((hζ_cd c).of_le (by simp)) hG_cd hζ_bd2 hG_bd2 hl b
      exact hcfg.hcount (R • (c : Amb d)) (2 * R)
        ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) * (P * C_rsh * (2 ^ m_ord : ℝ) * r ^ (-s - (j : ℝ))))
        (fun b => ζ c b * G b) hRc_norm (by linarith) (by linarith) (by positivity)
        (((hζ_cd c).of_le (by simp)).mul hG_cd)
        (fun b hb => by simp [hζ_supp c b (by rwa [one_mul])]) hprod_bd
    change |nuEval d N x G| ≤ _
    rw [hdecomp]
    have hR_le_r : R ^ ((d : ℝ) - p) ≤ max 1 ((16 : ℝ) ^ (p - (d : ℝ))) * r ^ ((d : ℝ) - p) := by
      have hdiv : R ^ ((d : ℝ) - p) = (R / r) ^ ((d : ℝ) - p) * r ^ ((d : ℝ) - p) := by
        rw [Real.div_rpow hR_pos.le hr_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr_pos _).ne']
      rw [hdiv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hdp : 0 ≤ (d : ℝ) - p
      · exact (Real.rpow_le_one (by positivity) ((div_le_one hr_pos).mpr hrR.le) hdp).trans (le_max_left _ _)
      · push Not at hdp
        have hinv : (R / r) ^ ((d : ℝ) - p) = (r / R) ^ (p - (d : ℝ)) := by
          rw [← inv_div r R, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; congr 1; ring
        rw [hinv]
        have hrR16 : r / R ≤ 16 := (div_le_iff₀ hR_pos).mpr hr16R
        exact (Real.rpow_le_rpow (by positivity) hrR16 (by linarith)).trans (le_max_right _ _)
    have hexp : r ^ (-s - (j : ℝ)) * r ^ ((d : ℝ) - p) = r ^ ((d : ℝ) - s - p - (j : ℝ)) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have hle_sp : C_big ≤ C_sp := le_max_right _ _
    have h2R : (2 * R) ^ ((d : ℝ) - p) ≤ (2 : ℝ) ^ ((d : ℝ) - p) * max 1 ((16 : ℝ) ^ (p - (d : ℝ))) * r ^ ((d : ℝ) - p) := by
      rw [Real.mul_rpow (by norm_num) hR_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hR_le_r (by positivity)
    calc |∑ c ∈ A_net, nuEval d N x (fun b => ζ c b * G b)|
        ≤ ∑ c ∈ A_net, |nuEval d N x (fun b => ζ c b * G b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ A_net, (C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) *
            (P * C_rsh * (2 ^ m_ord : ℝ) * r ^ (-s - (j : ℝ)))) * (2 * R) ^ ((d : ℝ) - p)) :=
          Finset.sum_le_sum heach
      _ = (A_net.card : ℝ) * (C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) *
            (P * C_rsh * (2 ^ m_ord : ℝ) * r ^ (-s - (j : ℝ)))) * (2 * R) ^ ((d : ℝ) - p)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_pk * (2 : ℝ) ^ d) * (C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) *
            (P * C_rsh * (2 ^ m_ord : ℝ) * r ^ (-s - (j : ℝ)))) *
            ((2 : ℝ) ^ ((d : ℝ) - p) * max 1 ((16 : ℝ) ^ (p - (d : ℝ))) * r ^ ((d : ℝ) - p))) :=
          mul_le_mul hcard_net (mul_le_mul_of_nonneg_left h2R (by positivity)) (by positivity) (by positivity)
      _ = C_big * r ^ ((d : ℝ) - s - p - (j : ℝ)) * P := by
          dsimp only [C_big]; rw [← hexp]; ring
      _ ≤ C_sp * r ^ ((d : ℝ) - s - p - (j : ℝ)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_sp (by positivity)) hP_nn

/-- Far-tail potential oscillation and clipped-measure cancellation bounds (S3 / S5). -/
theorem far_tail_potential_bounds {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord) {c_sep C_cov C_sc : ℝ} (hC_sc : 0 < C_sc) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let α : ℝ := (d : ℝ) - s
        let a_exp : ℝ := 2 * p - α
        (∀ a : Amb d, ‖a - R • z‖ ≤ 2 * W →
          |farTailPot N x s W a - farTailPot N x s W (R • z)| ≤ C_far * W ^ (α - p)) ∧
        (∀ {n : ℕ} {pts : Fin n → S d} {C_E : ℝ} {E : Set (Amb d)},
          (∀ y ∈ E, ‖y - R • z‖ ≤ 2 * W) →
          HasClippedCount d N n pts p m_ord C_E E →
          |ptsEvalOn d N n pts E (fun a => farTailPot N x s W a - farTailPot N x s W (R • z))| ≤
            C_far * C_E * energyErr d a_exp W) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set α : ℝ := (d : ℝ) - s
  set a_exp : ℝ := 2 * p - α
  obtain ⟨C_sp, hC_sp, hsp⟩ := single_shell_pot_iteratedFDeriv_bound hd hsd hp_lo m_ord (c_sep := c_sep) (C_cov := C_cov) hC_sc
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m_ord
  obtain ⟨C_rJ, hC_rJ, hrJ⟩ := rpow_le_dyadicJ a_exp
  have hC_rad_pos : 0 < C_rad := by linarith
  set C_deriv : ℝ := 2 * C_sp
  set C_osc : ℝ := 4 * C_deriv
  set C_psi : ℝ := (2 ^ m_ord : ℝ) * (C_rad * (2 ^ m_ord : ℝ)) * (max C_osc (C_deriv * (4 ^ m_ord : ℝ)))
  set C_eval : ℝ := C_psi * (4 : ℝ) ^ ((d : ℝ) - p) * C_rJ
  set C_far : ℝ := max C_osc C_eval
  refine ⟨C_far, by positivity, fun {N} {x} hcfg {z} hz {W} hW1 hWR => ?_⟩
  intro R α' a_exp'
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have h32W_le_R : 32 * W ≤ R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  set L : ℕ := dyadicN W
  set M_R : ℕ := Nat.clog 2 (Nat.ceil (3 * R)) + 1
  have h2L_ge : 4 * W ≤ (2 : ℝ) ^ L := dyadicN_ge hW1
  have h2L_le : (2 : ℝ) ^ L ≤ 32 * W := dyadicN_le hW1
  have h3R_le : 3 * R ≤ (2 : ℝ) ^ M_R := by
    have h1 : Nat.ceil (3 * R) ≤ 2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) := Nat.le_pow_clog (by norm_num) _
    have h2 : (3 * R : ℝ) ≤ ((2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) : ℕ) : ℝ) :=
      (Nat.le_ceil (3 * R)).trans (by exact_mod_cast h1)
    have h3 : ((2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) : ℕ) : ℝ) ≤ (2 : ℝ) ^ M_R := by
      dsimp only [M_R]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    linarith
  have hLM : L ≤ M_R := by
    by_contra hgt; push Not at hgt
    have h1 : (2 : ℝ) ^ M_R < (2 : ℝ) ^ L := pow_lt_pow_right₀ (by norm_num) hgt
    linarith
  have h2MR_le : ∀ k ∈ Finset.Ico L M_R, (2 : ℝ) ^ k ≤ 8 * R := by
    intro k hk
    have hkM : k < M_R := (Finset.mem_Ico.mp hk).2
    have hk_le : k ≤ Nat.clog 2 (Nat.ceil (3 * R)) := by omega
    have hclog_le : ((2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) : ℕ) : ℝ) ≤ 8 * R := by
      by_cases hc1 : Nat.ceil (3 * R) ≤ 1
      · have h0 : Nat.clog 2 (Nat.ceil (3 * R)) = 0 := by
          have : Nat.ceil (3 * R) = 1 := le_antisymm hc1 (Nat.one_le_iff_ne_zero.mpr
            (Nat.ceil_pos.mpr (by positivity)).ne')
          simp [this]
        rw [h0]; push_cast; linarith [scaleR_ge_one (d := d) hcfg.hN]
      · have hgt : 1 < Nat.ceil (3 * R) := by omega
        have hlt := Nat.pow_pred_clog_lt_self (b := 2) hgt
        have hpos : 1 ≤ Nat.clog 2 (Nat.ceil (3 * R)) := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (3 * R)); rw [h0] at this; omega)
        have hsub : 2 ^ (Nat.clog 2 (Nat.ceil (3 * R)) - 1) ≤ Nat.ceil (3 * R) - 1 := Nat.le_sub_one_of_lt hlt
        have hceil_lt : ((Nat.ceil (3 * R) - 1 : ℕ) : ℝ) < 3 * R := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * R by positivity)]
        have hpow2 : 2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) = 2 * 2 ^ (Nat.clog 2 (Nat.ceil (3 * R)) - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        have hle_r : (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (3 * R)) - 1) ≤ ((Nat.ceil (3 * R) - 1 : ℕ) : ℝ) := by
          exact_mod_cast hsub
        rw [hpow2]; push_cast; linarith
    have hk_pow : (2 : ℝ) ^ k ≤ ((2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) hk_le
    linarith
  -- Define smooth sum `F_sum a = ∑ k ∈ Ico L M_R, nuEval d N x (fun b => rieszShellK s (2^(k+1)) (a - b))`
  let F_k : ℕ → Amb d → ℝ := fun k a => nuEval d N x (fun b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))
  let F_sum : Amb d → ℝ := fun a => ∑ k ∈ Finset.Ico L M_R, F_k k a
  have hF_eq : ∀ a : Amb d, ‖a - R • z‖ ≤ 4 * W → farTailPot N x s W a = F_sum a := by
    intro a ha4W
    have ha_norm : ‖a‖ ≤ 2 * R := by
      have hRz : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz, mul_one]
      have htri := norm_add_le (a - R • z) (R • z)
      rw [sub_add_cancel] at htri; linarith
    have hpt : ∀ y : S d, farTailK s W a (R • (y : Amb d)) =
        ∑ k ∈ Finset.Ico L M_R, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - R • (y : Amb d)) := fun y => by
      have hy_norm : ‖R • (y : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
      have hdist : ‖a - R • (y : Amb d)‖ ≤ (2 : ℝ) ^ M_R := by
        have htri := norm_sub_le a (R • (y : Amb d))
        linarith
      exact riesz_tail_telescoping hLM hdist
    have hint_k : ∀ k ∈ Finset.Ico L M_R,
        Integrable (fun y : S d => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - R • (y : Amb d))) (sigma d) := fun k _ =>
      ((rieszShellK_contDiff (by positivity)).continuous.comp
        (continuous_const.sub (continuous_subtype_val.const_smul R))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hs1 : (∑ i : Fin N, farTailK s W a (R • (x i : Amb d))) =
        ∑ k ∈ Finset.Ico L M_R, ∑ i : Fin N, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - R • (x i : Amb d)) := by
      rw [Finset.sum_congr rfl fun i _ => hpt (x i), Finset.sum_comm]
    have hi1 : ∫ y : S d, farTailK s W a (R • (y : Amb d)) ∂(sigma d) =
        ∑ k ∈ Finset.Ico L M_R, ∫ y : S d, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - R • (y : Amb d)) ∂(sigma d) := by
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ hint_k]
    change (∑ i : Fin N, farTailK s W a (R • (x i : Amb d))) -
        (N : ℝ) * ∫ y : S d, farTailK s W a (R • (y : Amb d)) ∂(sigma d) =
      ∑ k ∈ Finset.Ico L M_R, ((∑ i : Fin N, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - R • (x i : Amb d))) -
        (N : ℝ) * ∫ y : S d, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - R • (y : Amb d)) ∂(sigma d))
    rw [hs1, hi1, Finset.sum_sub_distrib, Finset.mul_sum]
  have hFk_info : ∀ k ∈ Finset.Ico L M_R, ContDiff ℝ (m_ord : ℕ) (F_k k) ∧
      ∀ j ≤ m_ord, ∀ a : Amb d, ‖a - R • z‖ ≤ 4 * W →
        ‖iteratedFDeriv ℝ j (F_k k) a‖ ≤ C_sp * ((2 : ℝ) ^ k) ^ (α - p - (j : ℝ)) := by
    intro k hk
    have hkL : L ≤ k := (Finset.mem_Ico.mp hk).1
    have h4W_rk : 4 * W ≤ (2 : ℝ) ^ (k + 1) :=
      h2L_ge.trans (pow_le_pow_right₀ (by norm_num) (hkL.trans (Nat.le_succ k)))
    have hrk16R : (2 : ℝ) ^ (k + 1) ≤ 16 * R := by
      rw [pow_succ']; linarith [h2MR_le k hk]
    have hsp_k := hsp hcfg hz hW1 hWR h4W_rk hrk16R
    refine ⟨hsp_k.1, fun j hj a ha => (hsp_k.2 j hj a ha).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) ?_) hC_sp.le
    have : (0 : ℝ) ≤ (j : ℝ) := by positivity
    linarith
  have hFsum_cd : ContDiff ℝ (m_ord : ℕ) F_sum :=
    ContDiff.sum fun k hk => (hFk_info k hk).1
  -- Derivative bound for `F_sum` for `1 ≤ j ≤ m_ord` on `‖a - R • z‖ ≤ 4 * W`
  have hFsum_deriv : ∀ j, 1 ≤ j → j ≤ m_ord → ∀ a : Amb d, ‖a - R • z‖ ≤ 4 * W →
      ‖iteratedFDeriv ℝ j F_sum a‖ ≤ C_deriv * W ^ (α - p - (j : ℝ)) := by
    intro j hj1 hjm a ha4W
    have hd_sum := iteratedFDeriv_sum (u := Finset.Ico L M_R) (f := F_k) (i := j)
      (fun k hk => (hFk_info k hk).1.of_le (by exact_mod_cast hjm))
    have hrew : iteratedFDeriv ℝ j F_sum a = ∑ k ∈ Finset.Ico L M_R, iteratedFDeriv ℝ j (F_k k) a := by
      change iteratedFDeriv ℝ j (fun a' => ∑ k ∈ Finset.Ico L M_R, F_k k a') a = _
      rw [hd_sum, Finset.sum_apply]
    rw [hrew]
    set β : ℝ := α - p - (j : ℝ)
    have hβ_le : β ≤ -1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      dsimp only [β, α]; linarith
    have hβ_neg : β < 0 := by linarith
    have hgeom : ∑ k ∈ Finset.Ico L M_R, ((2 : ℝ) ^ k) ^ β ≤ 2 * ((2 : ℝ) ^ L) ^ β := by
      have hshift : ∑ k ∈ Finset.Ico L M_R, ((2 : ℝ) ^ k) ^ β =
          ((2 : ℝ) ^ L) ^ β * ∑ m ∈ Finset.range (M_R - L), ((2 : ℝ) ^ m) ^ β := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
      rw [hshift]
      have hsum_le := dyadic_sum_rpow_neg hβ_neg (M_R - L)
      have h2β : (2 : ℝ) ^ β ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_le
        rwa [Real.rpow_neg_one, ← one_div] at h1
      have hinv_le : (1 - (2 : ℝ) ^ β)⁻¹ ≤ 2 := by
        have hpos : (0 : ℝ) < 1 - (2 : ℝ) ^ β := by linarith
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      calc ((2 : ℝ) ^ L) ^ β * ∑ m ∈ Finset.range (M_R - L), ((2 : ℝ) ^ m) ^ β
          ≤ ((2 : ℝ) ^ L) ^ β * (1 - (2 : ℝ) ^ β)⁻¹ :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ ((2 : ℝ) ^ L) ^ β * 2 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 2 * ((2 : ℝ) ^ L) ^ β := by ring
    have h2L_W : ((2 : ℝ) ^ L) ^ β ≤ W ^ β :=
      Real.rpow_le_rpow_of_nonpos hW_pos (by linarith) hβ_neg.le
    calc ‖∑ k ∈ Finset.Ico L M_R, iteratedFDeriv ℝ j (F_k k) a‖
        ≤ ∑ k ∈ Finset.Ico L M_R, ‖iteratedFDeriv ℝ j (F_k k) a‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico L M_R, (C_sp * ((2 : ℝ) ^ k) ^ β) :=
          Finset.sum_le_sum fun k hk => (hFk_info k hk).2 j hjm a ha4W
      _ = C_sp * ∑ k ∈ Finset.Ico L M_R, ((2 : ℝ) ^ k) ^ β := by rw [← Finset.mul_sum]
      _ ≤ C_sp * (2 * ((2 : ℝ) ^ L) ^ β) := mul_le_mul_of_nonneg_left hgeom hC_sp.le
      _ ≤ C_sp * (2 * W ^ β) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2L_W (by norm_num)) hC_sp.le
      _ = C_deriv * W ^ (α - p - (j : ℝ)) := by dsimp only [C_deriv, β]; ring
  -- Part 1: Oscillation bound on `‖a - R • z‖ ≤ 4 * W` via MVT on `closedBall (R • z) (4 * W)`
  have hosc4 : ∀ a : Amb d, ‖a - R • z‖ ≤ 4 * W →
      |F_sum a - F_sum (R • z)| ≤ C_osc * W ^ (α - p) := by
    intro a ha4W
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall (R • z) (4 * W))
      (f := F_sum) (C := C_deriv * W ^ (α - p - 1))
      (fun y _ => (hFsum_cd.differentiable (by exact_mod_cast (show m_ord ≠ 0 by omega))).differentiableAt)
      (fun y hy => by
        rw [← norm_iteratedFDeriv_one]
        have hy4 : ‖y - R • z‖ ≤ 4 * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        have h1 := hFsum_deriv 1 le_rfl hm_ord y hy4
        simpa using h1)
      (convex_closedBall _ _)
      (Metric.mem_closedBall_self (by positivity))
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using ha4W)
    rw [Real.norm_eq_abs] at hmv
    have hpow : W ^ (α - p - 1) * W = W ^ (α - p) := by
      rw [show W ^ (α - p - 1) * W = W ^ (α - p - 1 + 1) by rw [Real.rpow_add hW_pos, Real.rpow_one]]
      congr 1; ring
    calc |F_sum a - F_sum (R • z)|
        ≤ C_deriv * W ^ (α - p - 1) * ‖a - R • z‖ := hmv
      _ ≤ C_deriv * W ^ (α - p - 1) * (4 * W) :=
          mul_le_mul_of_nonneg_left ha4W (by positivity)
      _ = 4 * C_deriv * (W ^ (α - p - 1) * W) := by ring
      _ = C_osc * W ^ (α - p) := by rw [hpow]
  refine ⟨fun a ha2W => ?_, fun {n} {pts C_E E} hE_ball hE => ?_⟩
  · rw [hF_eq a (by linarith), hF_eq (R • z) (by rw [sub_self, norm_zero]; positivity)]
    exact (hosc4 a (by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · -- Part 2: Clipped-measure evaluation bound via multiplying `F_sum a - F_sum (R • z)` by `stressChi (‖a - R•z‖ / (2*W))`
    let χ : Amb d → ℝ := fun a => stressChi (‖a - R • z‖ / (2 * W))
    let ψ : Amb d → ℝ := fun a => χ a * (F_sum a - F_sum (R • z))
    have hcongr : ptsEvalOn d N n pts E (fun a => farTailPot N x s W a - farTailPot N x s W (R • z)) =
        ptsEvalOn d N n pts E ψ := by
      refine ptsEvalOn_congr fun y hy => ?_
      have hy2W := hE_ball _ hy
      rw [hF_eq _ (by linarith), hF_eq (R • z) (by rw [sub_self, norm_zero]; positivity)]
      have hχ1 : χ (R • (y : Amb d)) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hy2W)
      dsimp only [ψ]; rw [hχ1, one_mul]
    rw [hcongr]
    have hχ_cd : ContDiff ℝ (m_ord : ℕ) χ := (radial_cutoff_contDiff (R • z) (2 * W)).of_le (by simp)
    have hψ_cd : ContDiff ℝ (m_ord : ℕ) ψ := hχ_cd.mul (hFsum_cd.sub contDiff_const)
    have hψ_supp : ∀ a : Amb d, 4 * W < ‖a - R • z‖ → ψ a = 0 := fun a ha => by
      have h2 : 2 ≤ ‖a - R • z‖ / (2 * W) := by rw [le_div_iff₀ (by positivity)]; linarith
      simp [ψ, χ, stressChi_zero_of_two_le h2]
    have hψ_bd : ∀ j ≤ m_ord, ∀ a : Amb d,
        ‖iteratedFDeriv ℝ j ψ a‖ ≤ (C_psi * W ^ (α - p)) * (4 * W) ^ (-(j : ℝ)) := by
      intro j hj a
      by_cases ha4W : 4 * W < ‖a - R • z‖
      · have hopen : IsOpen {b : Amb d | 4 * W < ‖b - R • z‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        have hev : Filter.EventuallyEq (𝓝 a) ψ (fun _ => (0 : ℝ)) :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds ha4W) fun b hb => hψ_supp b hb
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        cases j with
        | zero => simp; positivity
        | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
      · push Not at ha4W
        have hχ_bd : ∀ i ≤ m_ord, ‖iteratedFDeriv ℝ i χ a‖ ≤ (C_rad * (2 ^ m_ord : ℝ)) * (4 * W) ^ (-(i : ℝ)) := by
          intro i hi
          have h1 := hrad (R • z) (2 * W) (by positivity) i hi a
          have h2 : (2 * W) ^ (-(i : ℝ)) = (2 : ℝ) ^ (i : ℝ) * (4 * W) ^ (-(i : ℝ)) := by
            calc (2 * W) ^ (-(i : ℝ))
                = (2 : ℝ) ^ (i : ℝ) * ((2 : ℝ) ^ (-(i : ℝ)) * (2 * W) ^ (-(i : ℝ))) := by
                  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
                    Real.rpow_zero, one_mul]
              _ = (2 : ℝ) ^ (i : ℝ) * (4 * W) ^ (-(i : ℝ)) := by
                  rw [← Real.mul_rpow (by norm_num) (by positivity), show (2 : ℝ) * (2 * W) = 4 * W by ring]
          have h2i : (2 : ℝ) ^ (i : ℝ) ≤ (2 ^ m_ord : ℝ) := by
            rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hi
          rw [h2] at h1
          exact h1.trans (by
            calc C_rad * ((2 : ℝ) ^ (i : ℝ) * (4 * W) ^ (-(i : ℝ)))
                = (C_rad * (2 : ℝ) ^ (i : ℝ)) * (4 * W) ^ (-(i : ℝ)) := by ring
              _ ≤ (C_rad * (2 ^ m_ord : ℝ)) * (4 * W) ^ (-(i : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2i hC_rad_pos.le) (by positivity))
        have hF_bd : ∀ i ≤ m_ord, ‖iteratedFDeriv ℝ i (fun b => F_sum b - F_sum (R • z)) a‖ ≤
            (max C_osc (C_deriv * (4 ^ m_ord : ℝ)) * W ^ (α - p)) * (4 * W) ^ (-(i : ℝ)) := by
          intro i hi
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
            exact (hosc4 a ha4W).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          · have hsub := congr_fun (iteratedFDeriv_sub (i := i)
              (hFsum_cd.of_le (by exact_mod_cast hi)) (contDiff_const (c := F_sum (R • z)))) a
            have heq : iteratedFDeriv ℝ i (fun b => F_sum b - F_sum (R • z)) a = iteratedFDeriv ℝ i F_sum a := by
              change iteratedFDeriv ℝ i (F_sum - fun _ => F_sum (R • z)) a = _
              rw [hsub, Pi.sub_apply, iteratedFDeriv_const_zero_of_pos hi_pos, sub_zero]
            rw [heq]
            have h1 := hFsum_deriv i hi_pos hi a ha4W
            have h4 : W ^ (α - p - (i : ℝ)) = W ^ (α - p) * ((4 : ℝ) ^ (i : ℝ) * (4 * W) ^ (-(i : ℝ))) := by
              rw [Real.mul_rpow (by norm_num) hW_pos.le, ← mul_assoc ((4 : ℝ) ^ (i : ℝ)),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero, one_mul,
                ← Real.rpow_add hW_pos, sub_eq_add_neg]
            have h4i : (4 : ℝ) ^ (i : ℝ) ≤ (4 ^ m_ord : ℝ) := by
              rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hi
            rw [h4] at h1
            refine h1.trans ?_
            calc C_deriv * (W ^ (α - p) * ((4 : ℝ) ^ (i : ℝ) * (4 * W) ^ (-(i : ℝ))))
                = ((C_deriv * (4 : ℝ) ^ (i : ℝ)) * W ^ (α - p)) * (4 * W) ^ (-(i : ℝ)) := by ring
              _ ≤ ((C_deriv * (4 ^ m_ord : ℝ)) * W ^ (α - p)) * (4 * W) ^ (-(i : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h4i (by positivity)) (by positivity)) (by positivity)
              _ ≤ (max C_osc (C_deriv * (4 ^ m_ord : ℝ)) * W ^ (α - p)) * (4 * W) ^ (-(i : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
                    (by positivity)
        have hm := norm_iteratedFDeriv_mul_rescaled_on isOpen_univ (by positivity : 0 < 4 * W)
          (by positivity) (by positivity) hχ_cd.contDiffOn (hFsum_cd.sub contDiff_const).contDiffOn
          (Set.mem_univ a) hχ_bd hF_bd hj
        exact hm.trans_eq (by dsimp only [C_psi]; ring)
    have hRz_norm : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz, mul_one]
    have hc := hE.2.2 (R • z) (4 * W) (C_psi * W ^ (α - p)) ψ hRz_norm (by linarith) (by linarith)
      (by positivity) hψ_cd hψ_supp hψ_bd
    have hCE := hE.2.1
    have hpow_comb : W ^ (α - p) * W ^ ((d : ℝ) - p) = W ^ ((d : ℝ) - 1) * W ^ (1 - a_exp) := by
      rw [← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos]; congr 1; dsimp only [a_exp, α]; ring
    have ha_eq : a_exp' = a_exp := rfl
    rw [ha_eq]
    calc |ptsEvalOn d N n pts E ψ|
        ≤ C_E * (C_psi * W ^ (α - p)) * (4 * W) ^ ((d : ℝ) - p) := hc
      _ = C_E * (C_psi * (4 : ℝ) ^ ((d : ℝ) - p)) * (W ^ (α - p) * W ^ ((d : ℝ) - p)) := by
          rw [Real.mul_rpow (by norm_num) hW_pos.le]; ring
      _ = C_E * (C_psi * (4 : ℝ) ^ ((d : ℝ) - p)) * (W ^ ((d : ℝ) - 1) * W ^ (1 - a_exp)) := by rw [hpow_comb]
      _ ≤ C_E * (C_psi * (4 : ℝ) ^ ((d : ℝ) - p)) * (W ^ ((d : ℝ) - 1) * (C_rJ * dyadicJ a_exp W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrJ W hW1) (by positivity)) (by positivity)
      _ = C_eval * C_E * energyErr d a_exp W := by unfold energyErr; dsimp only [C_eval]; ring
      _ ≤ C_far * C_E * energyErr d a_exp W := by
          have hE_nn : 0 ≤ energyErr d a_exp W := by
            unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hCE) hE_nn

/-! ## Section 3: Local Energy and Collar-Trimming Energy Change Bound (S5 / S7) -/

/-- Local renormalized Riesz energy of `pts` on `D`. -/
noncomputable def localEnergy (d N n : ℕ) (pts : Fin n → S d) (D : Set (Amb d)) (s : ℝ) : ℝ :=
  ptsDoubleOn d N n n pts pts D D (fun a b => ‖a - b‖ ^ (-s))

/-- Pairwise Riesz sum on a `c_sep`-separated subset inside a width-`K_col` collar of `ellipsoidCut`
is `O(|S_drop|)` because `s > d - 1`. -/
lemma collar_self_riesz_sum_bound {d : ℕ} (hd : 2 ≤ d) {s c_sep K_col : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hc_sep : 0 < c_sep) (hK_col : 0 ≤ K_col) (K : ℕ) :
    ∃ C_self : ℝ, 0 < C_self ∧
      ∀ {N n : ℕ} (_ : 2 ≤ N) {pts : Fin n → S d}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Fin K → (Ed d ≃L[ℝ] Ed d))
        (_ : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
        (_ : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖)
        (S_drop : Finset (Fin n)),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ i ∈ S_drop, ‖R • (pts i : Amb d) - R • z‖ ≤ 2 * W ∧
          ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts i : Amb d))‖ ≤ W ∧
          ∃ q : Fin (K + 1),
            |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts i : Amb d)))‖ ^ 2 - W ^ 2| ≤
              K_col * W) →
        (∀ i ∈ S_drop, ∀ j ∈ S_drop, i ≠ j → c_sep ≤ ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) →
        (∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) ≤
          C_self * (S_drop.card : ℝ) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_ell, hC_ell, hell⟩ := ellipsoid_shell_packing_le hd
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set C_near : ℝ := (C_pk * (2 / min c_sep 2) ^ d) * c_sep ^ (-s)
  set C_dy : ℝ := (1 - (2 : ℝ) ^ ((d : ℝ) - 1 - s))⁻¹
  have hC_dy : 0 < C_dy := inv_pos.mpr (by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : (d : ℝ) - 1 - s < 0)])
  have hdy := dyadic_sum_rpow_neg (show (d : ℝ) - 1 - s < 0 by linarith)
  set C_shell : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * (8 / r0) ^ (d - 1)
  set C_self : ℝ := C_near + C_shell * C_dy
  refine ⟨C_self, by positivity, fun {N n} hN {pts z} hz {U} hUz {W} hW1 hWR A hAdet hAbil S_drop => ?_⟩
  intro R hS_prop hS_sep
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hAext_det := extEllipsoids_det_one hAdet
  have hAext_bil := extEllipsoids_bilip hAbil
  -- Bound inner sum for each fixed `i ∈ S_drop` by `C_self`
  have hinner : ∀ i ∈ S_drop,
      (∑ j ∈ S_drop, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) ≤ C_self := by
    intro i hi
    set M : ℕ := dyadicN W
    have h4W_le : 4 * W ≤ (2 : ℝ) ^ M := dyadicN_ge hW1
    -- Split `j ∈ S_drop \ {i}` into `‖a - b‖ ≤ 2` and dyadic shells `2^k < ‖a - b‖ ≤ 2^(k+1)` (`1 ≤ k < M`)
    set J_near : Finset (Fin n) := S_drop.filter (fun j => j ≠ i ∧ ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ≤ 2)
    let J_sh : ℕ → Finset (Fin n) := fun k => S_drop.filter (fun j =>
      (2 : ℝ) ^ k < ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ∧
      ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ≤ (2 : ℝ) ^ (k + 1))
    have hle_split : (∑ j ∈ S_drop, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) ≤
        (∑ j ∈ J_near, ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) +
        ∑ k ∈ Finset.range M, ∑ j ∈ J_sh k, ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) := by
      have hterm_le : ∀ j ∈ S_drop,
          (if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) ≤
          (if j ∈ J_near then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) +
          ∑ k ∈ Finset.range M, (if j ∈ J_sh k then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) := by
        intro j hj
        by_cases hij : i = j
        · subst hij; simp only [ite_true, J_near, J_sh, Finset.mem_filter, ne_eq, not_true_eq_false, false_and,
            and_false, ite_false, zero_add]
          exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
        · simp only [hij, ite_false]
          have hdist_le : ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ≤ (2 : ℝ) ^ M := by
            have htri := norm_sub_le (R • (pts i : Amb d) - R • z) (R • (pts j : Amb d) - R • z)
            have hsub : R • (pts i : Amb d) - R • z - (R • (pts j : Amb d) - R • z) =
                R • (pts i : Amb d) - R • (pts j : Amb d) := by abel
            rw [hsub] at htri; linarith [(hS_prop i hi).1, (hS_prop j hj).1]
          by_cases hd2 : ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ≤ 2
          · have hjn : j ∈ J_near := Finset.mem_filter.mpr ⟨hj, Ne.symm hij, hd2⟩
            simp only [hjn, ite_true]
            have hnn : 0 ≤ ∑ k ∈ Finset.range M,
                if j ∈ J_sh k then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0 :=
              Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
            linarith
          · push Not at hd2
            -- There exists `k ∈ range M` with `2^k < d ≤ 2^(k+1)`
            have hex : ∃ k ∈ Finset.range M, j ∈ J_sh k := by
              have hex_k : ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ) ^ k < ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ :=
                ⟨1, le_rfl, by simpa using hd2⟩
              set k0 : ℕ := Nat.clog 2 (Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) - 1
              have hceil_gt : 2 < Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ := by
                have : (2 : ℝ) < (Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ : ℝ) :=
                  lt_of_lt_of_le hd2 (Nat.le_ceil _)
                exact_mod_cast this
              have hclog_pos : 1 ≤ Nat.clog 2 (Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) := by
                by_contra h0; push Not at h0
                have hzero : Nat.clog 2 (Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) = 0 := by omega
                have := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖)
                rw [hzero] at this; omega
              have hk0_lt_M : k0 < M := by
                have h1 : 2 ^ k0 < Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ :=
                  Nat.pow_pred_clog_lt_self (b := 2) (by omega)
                have h2 : (2 : ℝ) ^ k0 < ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ := by
                  have hsub : 2 ^ k0 ≤ Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ - 1 := by omega
                  have hlt_c : ((Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ - 1 : ℕ) : ℝ) <
                      ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ := by
                    rw [Nat.cast_sub (by omega), Nat.cast_one]
                    linarith [Nat.ceil_lt_add_one (norm_nonneg (R • (pts i : Amb d) - R • (pts j : Amb d)))]
                  exact lt_of_le_of_lt (by exact_mod_cast hsub) hlt_c
                by_contra hge; push Not at hge
                have h3 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ k0 := pow_le_pow_right₀ (by norm_num) hge
                linarith
              have hk0_lo : (2 : ℝ) ^ k0 < ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ := by
                have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖)
                have hsub : 2 ^ k0 ≤ Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ - 1 := Nat.le_sub_one_of_lt h1
                have hlt_c : ((Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ - 1 : ℕ) : ℝ) <
                    ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
                  linarith [Nat.ceil_lt_add_one (norm_nonneg (R • (pts i : Amb d) - R • (pts j : Amb d)))]
                exact lt_of_le_of_lt (by exact_mod_cast hsub) hlt_c
              have hk0_hi : ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ≤ (2 : ℝ) ^ (k0 + 1) := by
                have h1 : k0 + 1 = Nat.clog 2 (Nat.ceil ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) := by
                  dsimp only [k0]; exact Nat.sub_add_cancel hclog_pos
                rw [h1]
                exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
              exact ⟨k0, Finset.mem_range.mpr hk0_lt_M, Finset.mem_filter.mpr ⟨hj, hk0_lo, hk0_hi⟩⟩
            obtain ⟨k0, hk0_mem, hk0_in⟩ := hex
            have hle_sum : ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) ≤
                ∑ k ∈ Finset.range M, if j ∈ J_sh k then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0 := by
              have h1 := Finset.single_le_sum (f := fun k =>
                if j ∈ J_sh k then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0)
                (fun k _ => by split_ifs <;> positivity) hk0_mem
              simpa [hk0_in] using h1
            have hnn : 0 ≤ if j ∈ J_near then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0 := by
              split_ifs <;> positivity
            linarith
      calc (∑ j ∈ S_drop, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s))
          ≤ ∑ j ∈ S_drop, ((if j ∈ J_near then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) +
              ∑ k ∈ Finset.range M, if j ∈ J_sh k then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ S_drop, if j ∈ J_near then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) +
            ∑ k ∈ Finset.range M, ∑ j ∈ S_drop,
              if j ∈ J_sh k then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
        _ = (∑ j ∈ J_near, ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) +
            ∑ k ∈ Finset.range M, ∑ j ∈ J_sh k, ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) := by
            congr 1
            · rw [← Finset.sum_filter]; congr 1; ext j; simp [J_near]
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter]; congr 1; ext j; simp [J_sh]
    -- Bound near sum `≤ C_near`
    have hnear_bd : (∑ j ∈ J_near, ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) ≤ C_near := by
      set r_sep : ℝ := min c_sep 2
      have hr_sep_pos : 0 < r_sep := lt_min hc_sep (by norm_num)
      have hinj : Set.InjOn pts (J_near : Set (Fin n)) := by
        intro j₁ hj₁ j₂ hj₂ heq; by_contra hne
        have hsep := hS_sep j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hne
        rw [heq, sub_self, norm_zero] at hsep; linarith
      set F_n : Finset (S d) := J_near.image pts
      have hceq : J_near.card = F_n.card := (Finset.card_image_of_injOn hinj).symm
      have hcard : (J_near.card : ℝ) ≤ C_pk * (2 / r_sep) ^ d := by
        rw [hceq]
        have hr_le2 : r_sep / R ≤ 2 := by
          have h1 : r_sep ≤ 2 := min_le_right c_sep 2
          have hR1 : 1 ≤ R := scaleR_ge_one (d := d) hN
          rw [div_le_iff₀ hR_pos]; nlinarith
        have h1 := hpk (pts i) (r_sep / R) (2 / R) F_n (by positivity) hr_le2
          (div_le_div_of_nonneg_right (min_le_right c_sep 2) hR_pos.le)
          (fun b hb => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
            have hle := (Finset.mem_filter.mp hj).2.2
            rw [norm_sub_rev, le_div_iff₀ hR_pos,
              ← abs_of_pos hR_pos, ← Real.norm_eq_abs, mul_comm, ← norm_smul, smul_sub]
            exact hle)
          (fun a ha b hb hab => by
            obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb
            have hne : j₁ ≠ j₂ := fun h => hab (by rw [h])
            have hsep := hS_sep j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hne
            rw [div_le_iff₀ hR_pos, ← abs_of_pos hR_pos, ← Real.norm_eq_abs, mul_comm, ← norm_smul, smul_sub]
            exact (min_le_left c_sep 2).trans hsep)
        have hdiv : (2 / R) / (r_sep / R) = 2 / r_sep := div_div_div_cancel_right₀ hR_pos.ne' 2 r_sep
        rwa [hdiv] at h1
      calc ∑ j ∈ J_near, ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)
          ≤ ∑ _j ∈ J_near, c_sep ^ (-s) := Finset.sum_le_sum fun j hj => by
            have hj' := Finset.mem_filter.mp hj
            exact Real.rpow_le_rpow_of_nonpos hc_sep (hS_sep i hi j hj'.1 hj'.2.1.symm) (by linarith)
        _ = (J_near.card : ℝ) * c_sep ^ (-s) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_pk * (2 / r_sep) ^ d) * c_sep ^ (-s) := mul_le_mul_of_nonneg_right hcard (by positivity)
    -- Bound each shell `k < M` via `ellipsoid_shell_packing_le`
    let uOf : Fin n → Ed d := fun j => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts j : Amb d))
    have hS_u : ∀ j ∈ S_drop, uOf j ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
        Part4aEqualAreaAndDiv.eaChart d z U R (uOf j) = R • (pts j : Amb d) := by
      intro j hj
      have hP := hS_prop j hj
      have hcb : uOf j ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans hP.2.1 hW_le_cea
      have hnorm : ‖R • (pts j : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, show ‖(pts j : Amb d)‖ = 1 by simp, mul_one]
      have hlt : ‖R • (pts j : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
        nlinarith [hP.1, Part4aEqualAreaAndDiv.c_ea'_pos d hd]
      exact ⟨hcb, (Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hnorm hlt).1⟩
    have hS_inj : Set.InjOn uOf (S_drop : Set (Fin n)) := by
      intro j₁ hj₁ j₂ hj₂ hij; by_contra hne
      have hsep := hS_sep j₁ hj₁ j₂ hj₂ hne
      have heq : R • (pts j₁ : Amb d) = R • (pts j₂ : Amb d) := by
        rw [← (hS_u j₁ hj₁).2, ← (hS_u j₂ hj₂).2, hij]
      rw [heq, sub_self, norm_zero] at hsep; linarith
    have hS_usep : ∀ j₁ ∈ S_drop, ∀ j₂ ∈ S_drop, j₁ ≠ j₂ → r0 ≤ ‖uOf j₁ - uOf j₂‖ := by
      intro j₁ hj₁ j₂ hj₂ hne
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (hS_u j₁ hj₁).1 (hS_u j₂ hj₂).1).2
      rw [(hS_u j₁ hj₁).2, (hS_u j₂ hj₂).2] at hbil
      have : r0 ≤ c_sep / 2 := min_le_left _ _
      linarith [hS_sep j₁ hj₁ j₂ hj₂ hne]
    have hsh_bd : ∀ k ∈ Finset.range M,
        (∑ j ∈ J_sh k, ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) ≤
          C_shell * ((2 : ℝ) ^ k) ^ ((d : ℝ) - 1 - s) := by
      intro k _
      set rk : ℝ := (2 : ℝ) ^ k
      have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
      have hrk_pos : 0 < rk := by linarith
      have hcov : J_sh k ⊆ Finset.univ.biUnion (fun q : Fin (K + 1) =>
          (J_sh k).filter (fun j => |‖extEllipsoids A q (uOf j)‖ ^ 2 - W ^ 2| ≤ K_col * W)) := by
        intro j hj
        obtain ⟨q, hq⟩ := (hS_prop j (Finset.mem_filter.mp hj).1).2.2
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hj, hq⟩⟩
      have hcard_sh : ((J_sh k).card : ℝ) ≤ C_shell * rk ^ ((d : ℝ) - 1) := by
        have hle : ((J_sh k).card : ℝ) ≤ ∑ q : Fin (K + 1),
            (((J_sh k).filter (fun j => |‖extEllipsoids A q (uOf j)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        refine hle.trans ?_
        have hq_bd : ∀ q : Fin (K + 1),
            (((J_sh k).filter (fun j => |‖extEllipsoids A q (uOf j)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ) ≤
              C_ell * (1 + K_col / r0) * ((8 * rk) / r0) ^ (d - 1) := by
          intro q
          set Iq := (J_sh k).filter (fun j => |‖extEllipsoids A q (uOf j)‖ ^ 2 - W ^ 2| ≤ K_col * W)
          set Fq : Finset (Ed d) := Iq.image uOf
          have hceq : Iq.card = Fq.card :=
            (Finset.card_image_of_injOn (hS_inj.mono fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)).symm
          rw [hceq]
          refine hell (extEllipsoids A q) (hAext_det q) (hAext_bil q) (uOf i) W (8 * rk) r0 (K_col / r0) Fq
            hW_pos (by positivity) hr0_pos (by linarith) (by positivity) ?_ ?_
          · intro u hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
            have hj' := Finset.mem_filter.mp hj
            have hjsh := Finset.mem_filter.mp hj'.1
            have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos
              (hS_u j hjsh.1).1 (hS_u i hi).1).1
            rw [(hS_u j hjsh.1).2, (hS_u i hi).2, norm_sub_rev (R • (pts j : Amb d))] at hbil
            have h2k : (2 : ℝ) ^ (k + 1) = 2 * rk := by dsimp only [rk]; rw [pow_succ']
            have hcan : (K_col / r0) * W * r0 = K_col * W := by field_simp [hr0_pos.ne']
            exact ⟨by linarith [hjsh.2.2], by rw [hcan]; exact hj'.2⟩
          · intro u hu v hv huv
            obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hv
            exact hS_usep j₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).1
              j₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).1 (fun h => huv (congr_arg uOf h))
        calc ∑ q : Fin (K + 1),
              (((J_sh k).filter (fun j => |‖extEllipsoids A q (uOf j)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ)
            ≤ ∑ _q : Fin (K + 1), (C_ell * (1 + K_col / r0) * ((8 * rk) / r0) ^ (d - 1)) :=
              Finset.sum_le_sum fun q _ => hq_bd q
          _ = C_shell * rk ^ ((d : ℝ) - 1) := by
              have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
              have hdiv : (8 * rk) / r0 = (8 / r0) * rk := by ring
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiv, mul_pow,
                ← Real.rpow_natCast rk (d - 1), hd1]; dsimp only [C_shell]; ring
      have hexp : rk ^ ((d : ℝ) - 1) * rk ^ (-s) = rk ^ ((d : ℝ) - 1 - s) := by
        rw [← Real.rpow_add hrk_pos, ← sub_eq_add_neg]
      calc ∑ j ∈ J_sh k, ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)
          ≤ ∑ _j ∈ J_sh k, rk ^ (-s) := Finset.sum_le_sum fun j hj =>
            Real.rpow_le_rpow_of_nonpos hrk_pos (Finset.mem_filter.mp hj).2.1.le (by linarith)
        _ = ((J_sh k).card : ℝ) * rk ^ (-s) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_shell * rk ^ ((d : ℝ) - 1)) * rk ^ (-s) := mul_le_mul_of_nonneg_right hcard_sh (by positivity)
        _ = C_shell * rk ^ ((d : ℝ) - 1 - s) := by rw [mul_assoc, hexp]
    calc (∑ j ∈ S_drop, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s))
        ≤ C_near + ∑ k ∈ Finset.range M, (C_shell * ((2 : ℝ) ^ k) ^ ((d : ℝ) - 1 - s)) :=
          by linarith [hle_split, hnear_bd, Finset.sum_le_sum hsh_bd]
      _ = C_near + C_shell * ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ ((d : ℝ) - 1 - s) := by
          rw [← Finset.mul_sum]
      _ ≤ C_near + C_shell * C_dy := by linarith [mul_le_mul_of_nonneg_left (hdy M) (by positivity : 0 ≤ C_shell)]
  calc (∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s))
      ≤ ∑ _i ∈ S_drop, C_self := Finset.sum_le_sum hinner
    _ = C_self * (S_drop.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- One-shot collar trimming energy change bound: removing a `c_sep`-separated collar subset `S_drop`
from an injective configuration `pts₁` inside `D` changes `localEnergy` by at most
`C_trim * (C₁ + 1) * |S_drop| * logFactor p (d - s) W`. -/
theorem trim_energy_change_bound {d : ℕ} (hd : 2 ≤ d) {s p c_sep K_col : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hc_sep : 0 < c_sep) (hK_col : 0 ≤ K_col) (m K : ℕ) :
    ∃ C_trim : ℝ, 0 < C_trim ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {C₁ : ℝ} {D : Set (Amb d)}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Fin K → (Ed d ≃L[ℝ] Ed d))
        (_ : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
        (_ : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖)
        (S_drop : Finset (Fin n₁)),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W) →
        HasClippedCount d N n₁ pts₁ p m C₁ D →
        Function.Injective pts₁ → Function.Injective pts₂ →
        (∀ i : Fin n₁, R • (pts₁ i : Amb d) ∈ D) →
        (∀ j : Fin n₂, R • (pts₂ j : Amb d) ∈ D) →
        (∀ i j : Fin n₁, i ≠ j → c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∀ i ∈ S_drop, ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d))‖ ≤ W ∧
          ∃ q : Fin (K + 1),
            |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d)))‖ ^ 2 - W ^ 2| ≤
              K_col * W) →
        (∃ e : {i : Fin n₁ // i ∉ S_drop} ≃ Fin n₂, ∀ i, pts₂ (e i) = pts₁ i.1) →
        |localEnergy d N n₂ pts₂ D s - localEnergy d N n₁ pts₁ D s| ≤
          C_trim * (C₁ + 1) * (S_drop.card : ℝ) * logFactor p ((d : ℝ) - s) W := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_pot, hC_pot, hpot⟩ := ptsEvalOn_riesz_near_bound hd hs_gt hsd hp_lo hc_sep m
  obtain ⟨C_self, hC_self, hself⟩ := collar_self_riesz_sum_bound hd hs_gt hc_sep hK_col K
  set C_trim : ℝ := 2 * C_pot + C_self
  refine ⟨C_trim, by positivity,
    fun {N n₁ n₂} hN {pts₁ pts₂ C₁ D} {z} hz {U} hUz {W} hW1 hWR A hAdet hAbil S_drop => ?_⟩
  intro R hD_2W hE₁ hinj₁ hinj₂ hmem₁ hmem₂ hsep₁ hS_col ⟨e_bij, he_eq⟩
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have h64W : 64 * W ≤ 3 * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  -- Exact algebraic identity: `localEnergy pts₂ D - localEnergy pts₁ D = -2 * ∑_{i ∈ S_drop} ptsEvalOn pts₁ D (k (R•pts₁ i)) + ∑_{i ≠ j ∈ S_drop} k`
  let kR : S d → S d → ℝ := fun a b => ‖R • (a : Amb d) - R • (b : Amb d)‖ ^ (-s)
  let Q_D : S d → ℝ := fun a => (N : ℝ) * ∫ y : S d, D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s))
    (R • (y : Amb d)) ∂(sigma d)
  have hsum2_eq : (∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, if pts₂ j₁ ≠ pts₂ j₂ ∧ R • (pts₂ j₁ : Amb d) ∈ D ∧
        R • (pts₂ j₂ : Amb d) ∈ D then kR (pts₂ j₁) (pts₂ j₂) else 0) =
      ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
        if i₁ ∉ S_drop ∧ i₂ ∉ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0 := by
    have hlhs : (∑ j₁ : Fin n₂, ∑ j₂ : Fin n₂, if pts₂ j₁ ≠ pts₂ j₂ ∧ R • (pts₂ j₁ : Amb d) ∈ D ∧
          R • (pts₂ j₂ : Amb d) ∈ D then kR (pts₂ j₁) (pts₂ j₂) else 0) =
        ∑ i₁ : {i : Fin n₁ // i ∉ S_drop}, ∑ i₂ : {i : Fin n₁ // i ∉ S_drop},
          if i₁.1 ≠ i₂.1 then kR (pts₁ i₁.1) (pts₁ i₂.1) else 0 := by
      refine (Fintype.sum_equiv e_bij.symm _ _ fun j₁ => ?_)
      refine (Fintype.sum_equiv e_bij.symm _ _ fun j₂ => ?_)
      have h1 : pts₂ j₁ = pts₁ (e_bij.symm j₁).1 := by
        have := he_eq (e_bij.symm j₁); rwa [Equiv.apply_symm_apply] at this
      have h2 : pts₂ j₂ = pts₁ (e_bij.symm j₂).1 := by
        have := he_eq (e_bij.symm j₂); rwa [Equiv.apply_symm_apply] at this
      rw [h1, h2]
      have hm1 := hmem₁ (e_bij.symm j₁).1; have hm2 := hmem₁ (e_bij.symm j₂).1
      have hne_iff : pts₁ (e_bij.symm j₁).1 ≠ pts₁ (e_bij.symm j₂).1 ↔ (e_bij.symm j₁).1 ≠ (e_bij.symm j₂).1 :=
        ⟨fun h heq => h (congr_arg pts₁ heq), fun h heq => h (hinj₁ heq)⟩
      congr 1; exact propext ⟨fun h => hne_iff.mp h.1, fun h => ⟨hne_iff.mpr h, hm1, hm2⟩⟩
    rw [hlhs]
    have hsub : ∀ f : Fin n₁ → ℝ, (∑ i : {i : Fin n₁ // i ∉ S_drop}, f i.1) =
        ∑ i : Fin n₁, if i ∉ S_drop then f i else 0 := fun f => by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin n₁ => i ∉ S_drop))
        (p := fun i => i ∉ S_drop) (fun i => by simp) f).symm
    rw [hsub (fun i₁ => ∑ i₂ : {i : Fin n₁ // i ∉ S_drop}, if i₁ ≠ i₂.1 then kR (pts₁ i₁) (pts₁ i₂.1) else 0)]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    by_cases h1 : i₁ ∈ S_drop
    · simp only [h1, not_true_eq_false, ite_false, false_and, Finset.sum_const_zero]
    · simp only [h1, not_false_eq_true, ite_true, true_and]
      rw [hsub (fun i₂ => if i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0)]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      by_cases h2 : i₂ ∈ S_drop <;> simp [h2]
  have hsum1_eq : (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if pts₁ i₁ ≠ pts₁ i₂ ∧ R • (pts₁ i₁ : Amb d) ∈ D ∧
        R • (pts₁ i₂ : Amb d) ∈ D then kR (pts₁ i₁) (pts₁ i₂) else 0) =
      ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0 := by
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    have hm1 := hmem₁ i₁; have hm2 := hmem₁ i₂
    have hne_iff : pts₁ i₁ ≠ pts₁ i₂ ↔ i₁ ≠ i₂ :=
      ⟨fun h heq => h (congr_arg pts₁ heq), fun h heq => h (hinj₁ heq)⟩
    congr 1; exact propext ⟨fun h => hne_iff.mp h.1, fun h => ⟨hne_iff.mpr h, hm1, hm2⟩⟩
  have hQ2_eq : (∑ j : Fin n₂, D.indicator (fun a => ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
        (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
      ∑ i : Fin n₁, if i ∉ S_drop then ∫ y : S d, D.indicator (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))
        (R • (y : Amb d)) ∂(sigma d) else 0 := by
    have hlhs : (∑ j : Fin n₂, D.indicator (fun a => ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
          (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
        ∑ i : {i : Fin n₁ // i ∉ S_drop}, ∫ y : S d, D.indicator (fun b => ‖R • (pts₁ i.1 : Amb d) - b‖ ^ (-s))
          (R • (y : Amb d)) ∂(sigma d) := by
      refine Fintype.sum_equiv e_bij.symm _ _ fun j => ?_
      have h1 : pts₂ j = pts₁ (e_bij.symm j).1 := by
        have := he_eq (e_bij.symm j); rwa [Equiv.apply_symm_apply] at this
      rw [h1, Set.indicator_of_mem (hmem₁ _)]
    rw [hlhs, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin n₁ => i ∉ S_drop))
      (p := fun i => i ∉ S_drop) (fun i => by simp)
      (fun i => ∫ y : S d, D.indicator (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))).symm
  have hQ1_eq : (∑ i : Fin n₁, D.indicator (fun a => ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
        (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) =
      ∑ i : Fin n₁, ∫ y : S d, D.indicator (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))
        (R • (y : Amb d)) ∂(sigma d) :=
    Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem₁ i) _
  have hsymm_int : ∀ a : Amb d, (∫ y : S d, D.indicator (fun b => ‖b - a‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d)) =
      ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d) := fun a =>
    integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      by_cases hy : R • (y : Amb d) ∈ D
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_sub_rev]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy])
  have hdiff_id : localEnergy d N n₂ pts₂ D s - localEnergy d N n₁ pts₁ D s =
      -2 * (∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))) +
      ∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else kR (pts₁ i) (pts₁ j) := by
    have hE2_rew : localEnergy d N n₂ pts₂ D s =
        (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ∉ S_drop ∧ i₂ ∉ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) -
        2 * (∑ i : Fin n₁, if i ∉ S_drop then Q_D (pts₁ i) else 0) +
        (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
          D.indicator (fun a => D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))
            ∂(sigma d) ∂(sigma d) := by
      unfold localEnergy ptsDoubleOn; dsimp only
      have hsym2 : (∑ j : Fin n₂, D.indicator (fun b => ∫ y : S d, D.indicator (fun a => ‖a - b‖ ^ (-s))
            (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
          ∑ j : Fin n₂, D.indicator (fun a => ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
            (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d)) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : R • (pts₂ j : Amb d) ∈ D
          · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, hsymm_int]
          · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj]
      rw [hsum2_eq, hsym2, hQ2_eq, Finset.mul_sum]
      have hmul : (∑ i : Fin n₁, (N : ℝ) * if i ∉ S_drop then
          ∫ y : S d, D.indicator (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d) else 0) =
          ∑ i : Fin n₁, if i ∉ S_drop then Q_D (pts₁ i) else 0 :=
        Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [Q_D]
      rw [hmul]; ring
    have hE1_rew : localEnergy d N n₁ pts₁ D s =
        (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) -
        2 * (∑ i : Fin n₁, Q_D (pts₁ i)) +
        (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
          D.indicator (fun a => D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))
            ∂(sigma d) ∂(sigma d) := by
      unfold localEnergy ptsDoubleOn; dsimp only
      have hsym1 : (∑ j : Fin n₁, D.indicator (fun b => ∫ y : S d, D.indicator (fun a => ‖a - b‖ ^ (-s))
            (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ j : Amb d))) =
          ∑ j : Fin n₁, D.indicator (fun a => ∫ y : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
            (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ j : Amb d)) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : R • (pts₁ j : Amb d) ∈ D
          · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, hsymm_int]
          · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj]
      rw [hsum1_eq, hsym1, hQ1_eq, Finset.mul_sum]; dsimp only [Q_D]; ring
    have hsum_diff : (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ∉ S_drop ∧ i₂ ∉ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) -
        (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) =
        -2 * (∑ i ∈ S_drop, ∑ j : Fin n₁, if i ≠ j then kR (pts₁ i) (pts₁ j) else 0) +
        ∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else kR (pts₁ i) (pts₁ j) := by
      have hS_ind : ∀ f : Fin n₁ → ℝ, ∑ i ∈ S_drop, f i = ∑ i : Fin n₁, if i ∈ S_drop then f i else 0 := fun f => by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      have hsym_k : ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, (if i₂ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) =
          ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, (if i₁ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
        have hks : kR (pts₁ i₂) (pts₁ i₁) = kR (pts₁ i₁) (pts₁ i₂) := by simp [kR, norm_sub_rev]
        by_cases h1 : i₁ ∈ S_drop <;> by_cases hne : i₁ ≠ i₂
        · simp [h1, hne, hne.symm, hks]
        · push Not at hne; subst hne; simp
        · simp [h1]
        · simp [h1]
      have h2sum : (∑ i ∈ S_drop, ∑ j : Fin n₁, if i ≠ j then kR (pts₁ i) (pts₁ j) else 0) =
          ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0 := by
        rw [hS_ind]; refine Finset.sum_congr rfl fun i₁ _ => ?_
        by_cases h1 : i₁ ∈ S_drop <;> simp [h1]
      have hSS : (∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else kR (pts₁ i) (pts₁ j)) =
          ∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ∈ S_drop ∧ i₂ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0 := by
        rw [hS_ind]; refine Finset.sum_congr rfl fun i₁ _ => ?_
        by_cases h1 : i₁ ∈ S_drop
        · simp only [h1, ite_true, true_and, hS_ind]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          by_cases h2 : i₂ ∈ S_drop <;> by_cases hne : i₁ = i₂ <;> simp [h2, hne]
        · simp [h1]
      rw [h2sum, hSS]
      have hpt_id : ∀ i₁ i₂ : Fin n₁,
          (if i₁ ∉ S_drop ∧ i₂ ∉ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) -
          (if i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) =
          -(if i₁ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) -
          (if i₂ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) +
          (if i₁ ∈ S_drop ∧ i₂ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) := fun i₁ i₂ => by
        by_cases h1 : i₁ ∈ S_drop <;> by_cases h2 : i₂ ∈ S_drop <;> by_cases hne : i₁ ≠ i₂ <;>
          simp [h1, h2, hne]
      have hsum_pt : (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁,
            (if i₁ ∉ S_drop ∧ i₂ ∉ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0)) -
          (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) =
          -(∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) -
          (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₂ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) +
          (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₁, if i₁ ∈ S_drop ∧ i₂ ∈ S_drop ∧ i₁ ≠ i₂ then kR (pts₁ i₁) (pts₁ i₂) else 0) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
        linarith [hpt_id i₁ i₂]
      rw [hsum_pt, hsym_k]; ring
    have hQ_diff : (∑ i : Fin n₁, Q_D (pts₁ i)) - (∑ i : Fin n₁, if i ∉ S_drop then Q_D (pts₁ i) else 0) =
        ∑ i ∈ S_drop, Q_D (pts₁ i) := by
      rw [← Finset.sum_sub_distrib]
      have hS_ind : ∑ i ∈ S_drop, Q_D (pts₁ i) = ∑ i : Fin n₁, if i ∈ S_drop then Q_D (pts₁ i) else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [hS_ind]; refine Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ S_drop <;> simp [h]
    have hpe : ∀ i : Fin n₁, ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) =
        (∑ j : Fin n₁, if i ≠ j then kR (pts₁ i) (pts₁ j) else 0) - Q_D (pts₁ i) := fun i => by
      unfold ptsEvalOn; dsimp only [Q_D, kR]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hmem₁ j)]
      by_cases hne : i ≠ j
      · simp [hne]
      · push Not at hne; subst hne; rw [sub_self, riesz_self_zero hs_pos]; simp
    rw [hE2_rew, hE1_rew]
    have hpe_sum : ∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) =
        (∑ i ∈ S_drop, ∑ j : Fin n₁, if i ≠ j then kR (pts₁ i) (pts₁ j) else 0) - ∑ i ∈ S_drop, Q_D (pts₁ i) := by
      rw [Finset.sum_congr rfl fun i _ => hpe i, Finset.sum_sub_distrib]
    rw [hpe_sum]; linarith [hsum_diff, hQ_diff]
  -- Bound each `|ptsEvalOn pts₁ D (k (R•pts₁ i))|` via `ptsEvalOn_riesz_near_bound`
  have hpot_each : ∀ i ∈ S_drop,
      |ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))| ≤
        C_pot * (C₁ + 1) * logFactor p ((d : ℝ) - s) W := by
    intro i _
    have hcongr : ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) =
        ptsEvalOn d N n₁ pts₁ D (fun b => stressChi (‖R • (pts₁ i : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) *
          ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) := by
      refine ptsEvalOn_congr fun y hy => ?_
      have hdist : ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ (2 : ℝ) ^ (dyadicN W) := by
        have htri := norm_sub_le (R • (pts₁ i : Amb d) - R • z) (R • (y : Amb d) - R • z)
        have hsub : R • (pts₁ i : Amb d) - R • z - (R • (y : Amb d) - R • z) =
            R • (pts₁ i : Amb d) - R • (y : Amb d) := by abel
        rw [hsub] at htri
        linarith [hD_2W _ (hmem₁ i), hD_2W _ hy, dyadicN_ge hW1]
      have h1 : stressChi (‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ / (2 : ℝ) ^ (dyadicN W)) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hdist)
      rw [h1, one_mul]
    rw [hcongr]
    exact hpot hN hE₁ hW1 h64W (pts₁ i) (fun j₁ j₂ hne _ _ => hsep₁ j₁ j₂ hne)
      (fun j hne _ => hsep₁ i j (fun h => hne (congr_arg pts₁ h.symm)))
  -- Bound self sum via `collar_self_riesz_sum_bound`
  have hself_bd := hself hN hz hUz hW1 hWR A hAdet hAbil S_drop
    (fun i hi => ⟨hD_2W _ (hmem₁ i), (hS_col i hi).1, (hS_col i hi).2⟩)
    (fun i _ j _ hij => hsep₁ i j hij)
  have hself_nn : 0 ≤ ∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else kR (pts₁ i) (pts₁ j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hlog_ge1 : 1 ≤ logFactor p ((d : ℝ) - s) W := by
    unfold logFactor; split_ifs
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
    · exact le_rfl
  have hC1 := hE₁.2.1
  rw [hdiff_id]
  calc |-2 * (∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))) +
          ∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else kR (pts₁ i) (pts₁ j)|
      ≤ |-2 * (∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)))| +
        |∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else kR (pts₁ i) (pts₁ j)| := abs_add_le _ _
    _ = 2 * |∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))| +
        (∑ i ∈ S_drop, ∑ j ∈ S_drop, if i = j then (0 : ℝ) else kR (pts₁ i) (pts₁ j)) := by
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hself_nn]
    _ ≤ 2 * ((S_drop.card : ℝ) * (C_pot * (C₁ + 1) * logFactor p ((d : ℝ) - s) W)) +
        C_self * (S_drop.card : ℝ) := by
        have h1 : |∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ D (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))| ≤
            (S_drop.card : ℝ) * (C_pot * (C₁ + 1) * logFactor p ((d : ℝ) - s) W) :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpot_each).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul]))
        linarith [hself_bd]
    _ ≤ 2 * C_pot * (C₁ + 1) * (S_drop.card : ℝ) * logFactor p ((d : ℝ) - s) W +
        C_self * (C₁ + 1) * (S_drop.card : ℝ) * logFactor p ((d : ℝ) - s) W := by
        have h2 : C_self * (S_drop.card : ℝ) ≤
            C_self * (C₁ + 1) * (S_drop.card : ℝ) * logFactor p ((d : ℝ) - s) W := by
          have h1 : (1 : ℝ) ≤ (C₁ + 1) * logFactor p ((d : ℝ) - s) W :=
            one_le_mul_of_one_le_of_one_le (by linarith) hlog_ge1
          have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_self * (S_drop.card : ℝ) by positivity)
          linarith
        linarith
    _ = C_trim * (C₁ + 1) * (S_drop.card : ℝ) * logFactor p ((d : ℝ) - s) W := by dsimp only [C_trim]; ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
