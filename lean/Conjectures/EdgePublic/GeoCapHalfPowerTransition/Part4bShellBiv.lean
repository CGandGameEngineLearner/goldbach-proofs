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

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

/-! ## Section 1: Set Restriction and Dominated Short-Range Bound -/

/-- Restricting the indicator sets `(E₁, E₂)` to subsets `(E₁', E₂')` does not change
`ptsDoubleOn` when `K a b = 0` for all `(a, b) ∈ (E₁ × E₂) \ (E₁' × E₂')` with `a ≠ b`. -/
lemma ptsDoubleOn_congr_sets {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ E₁' E₂' : Set (Amb d)} {K : Amb d → Amb d → ℝ}
    (hd : 2 ≤ d) (hsub₁ : E₁' ⊆ E₁) (hsub₂ : E₂' ⊆ E₂)
    (hvan : ∀ y₁ y₂ : S d,
      let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      R • (y₁ : Amb d) ∈ E₁ → R • (y₂ : Amb d) ∈ E₂ → y₁ ≠ y₂ →
      K (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ≠ 0 →
      R • (y₁ : Amb d) ∈ E₁' ∧ R • (y₂ : Amb d) ∈ E₂') :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁' E₂' K := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hsing : ∀ a : S d, sigma d ({a} : Set (S d)) = 0 := by
    intro a
    have heq : ({a} : Set (S d)) = {y : S d | ‖(y : Amb d) - (a : Amb d)‖ = 0} := by
      ext y; simp [sub_eq_zero, Subtype.ext_iff]
    rw [heq]; exact sigma_sphere_shell_eq_zero hd a 0
  unfold ptsDoubleOn; dsimp only
  have h1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁' ∧ R • (pts₂ j : Amb d) ∈ E₂'
      then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hne : pts₁ i ≠ pts₂ j
    · by_cases hmem' : R • (pts₁ i : Amb d) ∈ E₁' ∧ R • (pts₂ j : Amb d) ∈ E₂'
      · have hmem : R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂ :=
          ⟨hsub₁ hmem'.1, hsub₂ hmem'.2⟩
        simp only [hmem, hmem', and_self]
      · simp only [hmem', and_false, ite_false]
        split_ifs with hmem
        · by_contra hK
          exact hmem' (hvan (pts₁ i) (pts₂ j) hmem.2.1 hmem.2.2 hne hK)
        · rfl
    · simp only [hne, false_and, ite_false]
  have h2 : (∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) =
      ∑ i : Fin n₁, E₁'.indicator (fun a =>
        ∫ y : S d, E₂'.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi' : R • (pts₁ i : Amb d) ∈ E₁'
    · rw [Set.indicator_of_mem (hsub₁ hi'), Set.indicator_of_mem hi']
      refine integral_congr_ae ?_
      have hne_ae : ∀ᵐ y : S d ∂(sigma d), y ≠ pts₁ i := by
        rw [ae_iff]; simp only [not_not]; exact hsing (pts₁ i)
      filter_upwards [hne_ae] with y hy
      by_cases hy' : R • (y : Amb d) ∈ E₂'
      · rw [Set.indicator_of_mem (hsub₂ hy'), Set.indicator_of_mem hy']
      · rw [Set.indicator_of_notMem hy']
        by_cases hy2 : R • (y : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem hy2]
          by_contra hK
          exact hy' (hvan (pts₁ i) y (hsub₁ hi') hy2 hy.symm hK).2
        · rw [Set.indicator_of_notMem hy2]
    · rw [Set.indicator_of_notMem hi']
      by_cases hi1 : R • (pts₁ i : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem hi1]
        have hzero : (fun y : S d => E₂.indicator (K (R • (pts₁ i : Amb d))) (R • (y : Amb d))) =ᵐ[sigma d] 0 := by
          have hne_ae : ∀ᵐ y : S d ∂(sigma d), y ≠ pts₁ i := by
            rw [ae_iff]; simp only [not_not]; exact hsing (pts₁ i)
          filter_upwards [hne_ae] with y hy
          by_cases hy2 : R • (y : Amb d) ∈ E₂
          · rw [Set.indicator_of_mem hy2]; dsimp only [Pi.zero_apply]
            by_contra hK
            exact hi' (hvan (pts₁ i) y hi1 hy2 hy.symm hK).1
          · rw [Set.indicator_of_notMem hy2]; rfl
        rw [integral_congr_ae hzero]; simp
      · rw [Set.indicator_of_notMem hi1]
  have h3 : (∑ j : Fin n₂, E₂.indicator (fun b =>
        ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
      ∑ j : Fin n₂, E₂'.indicator (fun b =>
        ∫ y : S d, E₁'.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj' : R • (pts₂ j : Amb d) ∈ E₂'
    · rw [Set.indicator_of_mem (hsub₂ hj'), Set.indicator_of_mem hj']
      refine integral_congr_ae ?_
      have hne_ae : ∀ᵐ y : S d ∂(sigma d), y ≠ pts₂ j := by
        rw [ae_iff]; simp only [not_not]; exact hsing (pts₂ j)
      filter_upwards [hne_ae] with y hy
      by_cases hy' : R • (y : Amb d) ∈ E₁'
      · rw [Set.indicator_of_mem (hsub₁ hy'), Set.indicator_of_mem hy']
      · rw [Set.indicator_of_notMem hy']
        by_cases hy1 : R • (y : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem hy1]
          by_contra hK
          exact hy' (hvan y (pts₂ j) hy1 (hsub₂ hj') hy hK).1
        · rw [Set.indicator_of_notMem hy1]
    · rw [Set.indicator_of_notMem hj']
      by_cases hj2 : R • (pts₂ j : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem hj2]
        have hzero : (fun y : S d => E₁.indicator (fun a => K a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) =ᵐ[sigma d] 0 := by
          have hne_ae : ∀ᵐ y : S d ∂(sigma d), y ≠ pts₂ j := by
            rw [ae_iff]; simp only [not_not]; exact hsing (pts₂ j)
          filter_upwards [hne_ae] with y hy
          by_cases hy1 : R • (y : Amb d) ∈ E₁
          · rw [Set.indicator_of_mem hy1]; dsimp only [Pi.zero_apply]
            by_contra hK
            exact hj' (hvan y (pts₂ j) hy1 hj2 hy hK).2
          · rw [Set.indicator_of_notMem hy1]; rfl
        rw [integral_congr_ae hzero]; simp
      · rw [Set.indicator_of_notMem hj2]
  have h4 : (∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ y₁ : S d, ∫ y₂ : S d,
        E₁'.indicator (fun a => E₂'.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
    refine integral_congr_ae ?_
    have hne_ae : ∀ᵐ y₂ : S d ∂(sigma d), y₂ ≠ y₁ := by
      rw [ae_iff]; simp only [not_not]; exact hsing y₁
    filter_upwards [hne_ae] with y₂ hy
    have hp : y₁ ≠ y₂ := fun h => hy h.symm
    by_cases hmem' : R • (y₁ : Amb d) ∈ E₁' ∧ R • (y₂ : Amb d) ∈ E₂'
    · rw [Set.indicator_of_mem (hsub₁ hmem'.1), Set.indicator_of_mem (hsub₂ hmem'.2),
        Set.indicator_of_mem hmem'.1, Set.indicator_of_mem hmem'.2]
    · have hrhs : E₁'.indicator (fun a => E₂'.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) = 0 := by
        by_cases h1' : R • (y₁ : Amb d) ∈ E₁'
        · have h2' : R • (y₂ : Amb d) ∉ E₂' := fun h => hmem' ⟨h1', h⟩
          rw [Set.indicator_of_mem h1', Set.indicator_of_notMem h2']
        · rw [Set.indicator_of_notMem h1']
      rw [hrhs]
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h1]
        by_cases h2 : R • (y₂ : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h2]
          by_contra hK
          exact hmem' (hvan y₁ y₂ h1 h2 hp hK)
        · rw [Set.indicator_of_notMem h2]
      · rw [Set.indicator_of_notMem h1]
  rw [h1, h2, h3, h4]

/-- Dominated short-range bound for any bivariate kernel `K_sh` satisfying
`|K_sh a b| ≤ M_sh * shortRieszK s (a - b)` on `E₁ × E₂`. -/
lemma ptsDoubleOn_short_dominated_bound {d : ℕ} (hd : 2 ≤ d) {s c_sep : ℝ}
    (hs_pos : 0 < s) (hsd : s < (d : ℝ)) (hc_sep : 0 < c_sep) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {E₁ E₂ : Set (Amb d)} (_ : MeasurableSet E₁) (_ : MeasurableSet E₂)
        {M₁ M₂ V₁ M_sh : ℝ} (_ : 0 ≤ M₁) (_ : 0 ≤ M₂) (_ : 0 ≤ V₁) (_ : 0 ≤ M_sh)
        {K_sh : Amb d → Amb d → ℝ},
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ E₁ → R • (y₂ : Amb d) ∈ E₂ → y₁ ≠ y₂ →
          |K_sh (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤
            M_sh * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d))) →
        (∀ i j : Fin n₁, i ≠ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₁ j : Amb d) ∈ E₁ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
          R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁)).card : ℝ) ≤ M₁ →
        ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂)).card : ℝ) ≤ M₂ →
        (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁} ≤ V₁ →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh| ≤ C_sh * M_sh * (M₁ + M₂ + V₁) := by
  obtain ⟨C_int, hC_int, hint_bd⟩ := shortRieszK_integral_bound hd hs_pos hsd
  obtain ⟨C_sum, hC_sum, hsum_bd⟩ := shortRieszK_sum_bound hd hs_pos hc_sep
  refine ⟨C_sum + 2 * C_int, by positivity,
    fun {N n₁ n₂} hN {pts₁ pts₂ E₁ E₂} hE₁ hE₂ {M₁ M₂ V₁ M_sh} hM₁ hM₂ hV₁ hM_sh {K_sh} => ?_⟩
  intro R hdom hsep₁ hsep₂ hsep₁₂ hcard₁ hcard₂ hvol₁
  have hR_pos : 0 < R := scaleR_pos hN
  have hsing : ∀ a : S d, sigma d ({a} : Set (S d)) = 0 := by
    intro a
    have heq : ({a} : Set (S d)) = {y : S d | ‖(y : Amb d) - (a : Amb d)‖ = 0} := by
      ext y; simp [sub_eq_zero, Subtype.ext_iff]
    rw [heq]; exact sigma_sphere_shell_eq_zero hd a 0
  have hr_int := integrable_riesz_prod_sigma (N := N) hd hN hsd hE₁ hE₂
    (K := fun a b => ‖a - b‖ ^ (-s))
    ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
    zero_le_one (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])
  -- Helper: integrability of `shortRieszK` slices and product
  have hsh_int1 : ∀ a : S d, Integrable (fun y : S d =>
      E₂.indicator (fun b => M_sh * shortRieszK s (R • (a : Amb d) - b)) (R • (y : Amb d))) (sigma d) := by
    intro a
    have hmeas : Measurable (fun w : Amb d => stressChi ‖w‖) :=
      (stressChi_contDiff.continuous.comp continuous_norm).measurable
    have hmeas_r : Measurable (fun w : Amb d => ‖w‖ ^ (-s)) :=
      (continuous_norm.measurable.pow_const (-s))
    have hsub : Measurable (fun y : S d => R • (a : Amb d) - R • (y : Amb d)) :=
      (continuous_const.sub (continuous_subtype_val.const_smul R)).measurable
    have haesm : AEStronglyMeasurable (fun y : S d =>
        E₂.indicator (fun b => M_sh * shortRieszK s (R • (a : Amb d) - b)) (R • (y : Amb d))) (sigma d) := by
      refine ((((measurable_const (a := M_sh)).mul ((hmeas.comp hsub).mul (hmeas_r.comp hsub)))).indicator
        ((continuous_subtype_val.const_smul R).measurable hE₂)).aestronglyMeasurable.congr ?_
      filter_upwards with y; by_cases hy : R • (y : Amb d) ∈ E₂ <;> simp [Set.indicator, hy, shortRieszK]
    refine ((hr_int.1 a).const_mul M_sh).mono' haesm (Eventually.of_forall fun y => ?_)
    by_cases hy : R • (y : Amb d) ∈ E₂
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hM_sh (shortRieszK_nonneg s _))]
      exact mul_le_mul_of_nonneg_left (shortRieszK_le s _) hM_sh
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero, mul_zero]
  have hsh_int2 : ∀ b : S d, Integrable (fun y : S d =>
      E₁.indicator (fun a => M_sh * shortRieszK s (a - R • (b : Amb d))) (R • (y : Amb d))) (sigma d) := by
    intro b
    have hmeas : Measurable (fun w : Amb d => stressChi ‖w‖) :=
      (stressChi_contDiff.continuous.comp continuous_norm).measurable
    have hmeas_r : Measurable (fun w : Amb d => ‖w‖ ^ (-s)) :=
      (continuous_norm.measurable.pow_const (-s))
    have hsub : Measurable (fun y : S d => R • (y : Amb d) - R • (b : Amb d)) :=
      ((continuous_subtype_val.const_smul R).sub continuous_const).measurable
    have haesm : AEStronglyMeasurable (fun y : S d =>
        E₁.indicator (fun a => M_sh * shortRieszK s (a - R • (b : Amb d))) (R • (y : Amb d))) (sigma d) := by
      refine ((((measurable_const (a := M_sh)).mul ((hmeas.comp hsub).mul (hmeas_r.comp hsub)))).indicator
        ((continuous_subtype_val.const_smul R).measurable hE₁)).aestronglyMeasurable.congr ?_
      filter_upwards with y; by_cases hy : R • (y : Amb d) ∈ E₁ <;> simp [Set.indicator, hy, shortRieszK]
    refine ((hr_int.2.1 b).const_mul M_sh).mono' haesm (Eventually.of_forall fun y => ?_)
    by_cases hy : R • (y : Amb d) ∈ E₁
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hM_sh (shortRieszK_nonneg s _))]
      exact mul_le_mul_of_nonneg_left (shortRieszK_le s _) hM_sh
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero, mul_zero]
  have hsh_intp : Integrable (fun p : S d × S d =>
      E₁.indicator (fun a => E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (p.2 : Amb d)))
        (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) := by
    have hmeas : Measurable (fun w : Amb d => stressChi ‖w‖) :=
      (stressChi_contDiff.continuous.comp continuous_norm).measurable
    have hmeas_r : Measurable (fun w : Amb d => ‖w‖ ^ (-s)) :=
      (continuous_norm.measurable.pow_const (-s))
    have hsub : Measurable (fun p : S d × S d => R • (p.1 : Amb d) - R • (p.2 : Amb d)) :=
      (((continuous_subtype_val.const_smul R).comp continuous_fst).sub
        ((continuous_subtype_val.const_smul R).comp continuous_snd)).measurable
    have hS12 : MeasurableSet {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} :=
      (((continuous_subtype_val.const_smul R).comp continuous_fst).measurable hE₁).inter
        (((continuous_subtype_val.const_smul R).comp continuous_snd).measurable hE₂)
    have haesm : AEStronglyMeasurable (fun p : S d × S d =>
        E₁.indicator (fun a => E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (p.2 : Amb d)))
          (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) := by
      refine (((measurable_const (a := M_sh)).mul ((hmeas.comp hsub).mul (hmeas_r.comp hsub))).indicator hS12).aestronglyMeasurable.congr ?_
      filter_upwards with p
      by_cases h1 : R • (p.1 : Amb d) ∈ E₁ <;> by_cases h2 : R • (p.2 : Amb d) ∈ E₂ <;>
        simp [Set.indicator, h1, h2, shortRieszK]
    refine (hr_int.2.2.const_mul M_sh).mono' haesm (Eventually.of_forall fun p => ?_)
    by_cases h1 : R • (p.1 : Amb d) ∈ E₁
    · by_cases h2 : R • (p.2 : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM_sh (shortRieszK_nonneg s _))]
        exact mul_le_mul_of_nonneg_left (shortRieszK_le s _) hM_sh
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h1,
          Set.indicator_of_notMem h2, norm_zero, mul_zero]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, norm_zero, mul_zero]
  -- Term 1: double sum
  have ht1 : |∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0| ≤
      M_sh * C_sum * M₁ := by
    set I₁ := Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁)
    set I₂ := Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂)
    calc |∑ i : Fin n₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0|
        ≤ ∑ i : Fin n₁, |∑ j : Fin n₂,
            if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
            then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n₁, ∑ j : Fin n₂,
            |if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
            then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I₁, M_sh * C_sum := by
          have hfilt : (∑ i : Fin n₁, ∑ j : Fin n₂,
              |if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
              then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0|) =
              ∑ i ∈ I₁, ∑ j : Fin n₂,
              |if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
              then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0| := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : R • (pts₁ i : Amb d) ∈ E₁
            · simp only [hi, ite_true]
            · simp only [hi, ite_false, false_and, and_false, abs_zero, Finset.sum_const_zero]
          rw [hfilt]
          refine Finset.sum_le_sum fun i hi => ?_
          have hiE : R • (pts₁ i : Amb d) ∈ E₁ := (Finset.mem_filter.mp hi).2
          let pts₂_sub : Fin I₂.card → S d := fun k => pts₂ (I₂.equivFin.symm k).1
          have hsep_sub : ∀ k₁ k₂ : Fin I₂.card, k₁ ≠ k₂ →
              c_sep ≤ ‖R • (pts₂_sub k₁ : Amb d) - R • (pts₂_sub k₂ : Amb d)‖ := fun k₁ k₂ hne =>
            hsep₂ _ _ (fun heq => hne (I₂.equivFin.symm.injective (Subtype.ext heq)))
              (Finset.mem_filter.mp (I₂.equivFin.symm k₁).2).2
              (Finset.mem_filter.mp (I₂.equivFin.symm k₂).2).2
          have hsum_i := hsum_bd hN hsep_sub (pts₁ i)
          have hle_j : (∑ j : Fin n₂,
              |if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
              then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0|) ≤
              M_sh * ∑ k : Fin I₂.card,
                if pts₂_sub k ≠ pts₁ i ∧ c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂_sub k : Amb d)‖
                then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂_sub k : Amb d)) else 0 := by
            rw [Finset.mul_sum]
            have h1 : (∑ j : Fin n₂,
                |if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
                then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0|) =
                ∑ j ∈ I₂,
                |if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
                then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0| := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
              · simp only [hj, ite_true]
              · simp only [hj, ite_false, and_false, abs_zero]
            rw [h1, ← Finset.sum_coe_sort I₂]
            have h2 := Fintype.sum_equiv I₂.equivFin
              (fun j : I₂ => |if pts₁ i ≠ pts₂ j.1 ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j.1 : Amb d) ∈ E₂
                then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j.1 : Amb d)) else 0|)
              (fun k : Fin I₂.card => |if pts₁ i ≠ pts₂_sub k ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂_sub k : Amb d) ∈ E₂
                then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂_sub k : Amb d)) else 0|)
              (fun j => by simp [pts₂_sub])
            rw [h2]
            refine Finset.sum_le_sum fun k _ => ?_
            have hkE : R • (pts₂_sub k : Amb d) ∈ E₂ :=
              (Finset.mem_filter.mp (I₂.equivFin.symm k).2).2
            by_cases hne : pts₁ i ≠ pts₂_sub k
            · have hsep_k := hsep₁₂ i (I₂.equivFin.symm k).1 hne hiE hkE
              rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hne, hiE, hkE⟩ h),
                ite_eq_left_iff.mpr (fun h => absurd ⟨hne.symm, hsep_k⟩ h)]
              exact hdom (pts₁ i) (pts₂_sub k) hiE hkE hne
            · have heq : pts₁ i = pts₂_sub k := not_not.mp hne
              rw [ite_eq_right_iff.mpr (fun h => absurd heq h.1), ite_eq_right_iff.mpr (fun h => absurd heq.symm h.1),
                abs_zero, mul_zero]
          exact hle_j.trans (mul_le_mul_of_nonneg_left hsum_i hM_sh)
      _ = (I₁.card : ℝ) * (M_sh * C_sum) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M₁ * (M_sh * C_sum) := mul_le_mul_of_nonneg_right hcard₁ (by positivity)
      _ = M_sh * C_sum * M₁ := by ring
  -- Term 2: left sum-integral
  have ht2 : |(N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
      ∫ y : S d, E₂.indicator (K_sh a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))| ≤
      M_sh * C_int * M₁ := by
    set I₁ := Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have hsum_le : |∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (K_sh a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))| ≤
        ∑ i ∈ I₁, |∫ y : S d, E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : R • (pts₁ i : Amb d) ∈ E₁
      · simp only [hi, ite_true, Set.indicator_of_mem hi]
      · simp only [hi, ite_false, Set.indicator_of_notMem hi, abs_zero]
    have heach : ∀ i ∈ I₁, (N : ℝ) * |∫ y : S d, E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d)| ≤
        M_sh * C_int := by
      intro i hi
      have hiE : R • (pts₁ i : Amb d) ∈ E₁ := (Finset.mem_filter.mp hi).2
      have hne_ae : ∀ᵐ y : S d ∂(sigma d), y ≠ pts₁ i := by
        rw [ae_iff]; simp only [not_not]; exact hsing (pts₁ i)
      have hle_int : |∫ y : S d, E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d)| ≤
          ∫ y : S d, E₂.indicator (fun b => M_sh * shortRieszK s (R • (pts₁ i : Amb d) - b)) (R • (y : Amb d)) ∂(sigma d) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hsh_int1 (pts₁ i)) ?_
        filter_upwards [hne_ae] with y hy
        by_cases hy2 : R • (y : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem hy2, Set.indicator_of_mem hy2, Real.norm_eq_abs]
          exact hdom (pts₁ i) y hiE hy2 hy.symm
        · simp [Set.indicator_of_notMem hy2]
      have hle_all : ∫ y : S d, E₂.indicator (fun b => M_sh * shortRieszK s (R • (pts₁ i : Amb d) - b)) (R • (y : Amb d)) ∂(sigma d) ≤
          M_sh * ∫ y : S d, shortRieszK s (R • (pts₁ i : Amb d) - R • (y : Amb d)) ∂(sigma d) := by
        rw [← integral_const_mul]
        have hdom_all : Integrable (fun y : S d => M_sh * shortRieszK s (R • (pts₁ i : Amb d) - R • (y : Amb d))) (sigma d) := by
          have hr_u := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
            (K := fun a b => ‖a - b‖ ^ (-s))
            ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
            zero_le_one (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])).1 (pts₁ i)
          have hmeas : Measurable (fun w : Amb d => stressChi ‖w‖) :=
            (stressChi_contDiff.continuous.comp continuous_norm).measurable
          have hmeas_r : Measurable (fun w : Amb d => ‖w‖ ^ (-s)) :=
            (continuous_norm.measurable.pow_const (-s))
          have hsub : Measurable (fun y : S d => R • (pts₁ i : Amb d) - R • (y : Amb d)) :=
            (continuous_const.sub (continuous_subtype_val.const_smul R)).measurable
          refine (hr_u.const_mul M_sh).mono'
            ((measurable_const (a := M_sh)).mul ((hmeas.comp hsub).mul (hmeas_r.comp hsub))).aestronglyMeasurable
            (Eventually.of_forall fun y => ?_)
          simp only [Set.indicator_univ, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hM_sh (shortRieszK_nonneg s _))]
          exact mul_le_mul_of_nonneg_left (shortRieszK_le s _) hM_sh
        refine integral_mono (hsh_int1 (pts₁ i)) hdom_all fun y => ?_
        by_cases hy2 : R • (y : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem hy2]
        · rw [Set.indicator_of_notMem hy2]; exact mul_nonneg hM_sh (shortRieszK_nonneg s _)
      have hNint := hint_bd hN (pts₁ i)
      calc (N : ℝ) * |∫ y : S d, E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d)|
          ≤ (N : ℝ) * (M_sh * ∫ y : S d, shortRieszK s (R • (pts₁ i : Amb d) - R • (y : Amb d)) ∂(sigma d)) :=
            mul_le_mul_of_nonneg_left (hle_int.trans hle_all) (Nat.cast_nonneg N)
        _ = M_sh * ((N : ℝ) * ∫ y : S d, shortRieszK s (R • (pts₁ i : Amb d) - R • (y : Amb d)) ∂(sigma d)) := by ring
        _ ≤ M_sh * C_int := mul_le_mul_of_nonneg_left hNint hM_sh
    calc (N : ℝ) * |∑ i : Fin n₁, E₁.indicator (fun a =>
          ∫ y : S d, E₂.indicator (K_sh a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))|
        ≤ (N : ℝ) * ∑ i ∈ I₁, |∫ y : S d, E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d)| :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg N)
      _ = ∑ i ∈ I₁, (N : ℝ) * |∫ y : S d, E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d)| :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ I₁, (M_sh * C_int) := Finset.sum_le_sum heach
      _ = (I₁.card : ℝ) * (M_sh * C_int) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M₁ * (M_sh * C_int) := mul_le_mul_of_nonneg_right hcard₁ (by positivity)
      _ = M_sh * C_int * M₁ := by ring
  -- Term 3: right sum-integral
  have ht3 : |(N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
      ∫ y : S d, E₁.indicator (fun a => K_sh a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))| ≤
      M_sh * C_int * M₂ := by
    set I₂ := Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have hsum_le : |∑ j : Fin n₂, E₂.indicator (fun b =>
        ∫ y : S d, E₁.indicator (fun a => K_sh a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))| ≤
        ∑ j ∈ I₂, |∫ y : S d, E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · simp only [hj, ite_true, Set.indicator_of_mem hj]
      · simp only [hj, ite_false, Set.indicator_of_notMem hj, abs_zero]
    have heach : ∀ j ∈ I₂, (N : ℝ) * |∫ y : S d, E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d)| ≤
        M_sh * C_int := by
      intro j hj
      have hjE : R • (pts₂ j : Amb d) ∈ E₂ := (Finset.mem_filter.mp hj).2
      have hne_ae : ∀ᵐ y : S d ∂(sigma d), y ≠ pts₂ j := by
        rw [ae_iff]; simp only [not_not]; exact hsing (pts₂ j)
      have hle_int : |∫ y : S d, E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d)| ≤
          ∫ y : S d, E₁.indicator (fun a => M_sh * shortRieszK s (a - R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hsh_int2 (pts₂ j)) ?_
        filter_upwards [hne_ae] with y hy
        by_cases hy1 : R • (y : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy1, Real.norm_eq_abs]
          exact hdom y (pts₂ j) hy1 hjE hy
        · simp [Set.indicator_of_notMem hy1]
      have hle_all : ∫ y : S d, E₁.indicator (fun a => M_sh * shortRieszK s (a - R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d) ≤
          M_sh * ∫ y : S d, shortRieszK s (R • (pts₂ j : Amb d) - R • (y : Amb d)) ∂(sigma d) := by
        rw [← integral_const_mul]
        have hdom_all : Integrable (fun y : S d => M_sh * shortRieszK s (R • (pts₂ j : Amb d) - R • (y : Amb d))) (sigma d) := by
          have hr_u := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
            (K := fun a b => ‖a - b‖ ^ (-s))
            ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
            zero_le_one (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])).1 (pts₂ j)
          have hmeas : Measurable (fun w : Amb d => stressChi ‖w‖) :=
            (stressChi_contDiff.continuous.comp continuous_norm).measurable
          have hmeas_r : Measurable (fun w : Amb d => ‖w‖ ^ (-s)) :=
            (continuous_norm.measurable.pow_const (-s))
          have hsub : Measurable (fun y : S d => R • (pts₂ j : Amb d) - R • (y : Amb d)) :=
            (continuous_const.sub (continuous_subtype_val.const_smul R)).measurable
          refine (hr_u.const_mul M_sh).mono'
            ((measurable_const (a := M_sh)).mul ((hmeas.comp hsub).mul (hmeas_r.comp hsub))).aestronglyMeasurable
            (Eventually.of_forall fun y => ?_)
          simp only [Set.indicator_univ, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hM_sh (shortRieszK_nonneg s _))]
          exact mul_le_mul_of_nonneg_left (shortRieszK_le s _) hM_sh
        refine integral_mono (hsh_int2 (pts₂ j)) hdom_all fun y => ?_
        by_cases hy1 : R • (y : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem hy1]
          have hrev : shortRieszK s (R • (y : Amb d) - R • (pts₂ j : Amb d)) =
              shortRieszK s (R • (pts₂ j : Amb d) - R • (y : Amb d)) := by
            simp only [shortRieszK, norm_sub_rev]
          rw [hrev]
        · rw [Set.indicator_of_notMem hy1]; exact mul_nonneg hM_sh (shortRieszK_nonneg s _)
      have hNint := hint_bd hN (pts₂ j)
      calc (N : ℝ) * |∫ y : S d, E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d)|
          ≤ (N : ℝ) * (M_sh * ∫ y : S d, shortRieszK s (R • (pts₂ j : Amb d) - R • (y : Amb d)) ∂(sigma d)) :=
            mul_le_mul_of_nonneg_left (hle_int.trans hle_all) (Nat.cast_nonneg N)
        _ = M_sh * ((N : ℝ) * ∫ y : S d, shortRieszK s (R • (pts₂ j : Amb d) - R • (y : Amb d)) ∂(sigma d)) := by ring
        _ ≤ M_sh * C_int := mul_le_mul_of_nonneg_left hNint hM_sh
    calc (N : ℝ) * |∑ j : Fin n₂, E₂.indicator (fun b =>
          ∫ y : S d, E₁.indicator (fun a => K_sh a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))|
        ≤ (N : ℝ) * ∑ j ∈ I₂, |∫ y : S d, E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d)| :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg N)
      _ = ∑ j ∈ I₂, (N : ℝ) * |∫ y : S d, E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d)| :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _j ∈ I₂, (M_sh * C_int) := Finset.sum_le_sum heach
      _ = (I₂.card : ℝ) * (M_sh * C_int) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M₂ * (M_sh * C_int) := mul_le_mul_of_nonneg_right hcard₂ (by positivity)
      _ = M_sh * C_int * M₂ := by ring
  -- Term 4: double integral
  have ht4 : |(N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
      E₁.indicator (fun a => E₂.indicator (K_sh a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)| ≤
      M_sh * C_int * V₁ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
    have hle_p : |∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (K_sh a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)| ≤
        ∫ p : S d × S d,
          E₁.indicator (fun a => E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (p.2 : Amb d)))
            (R • (p.1 : Amb d)) ∂((sigma d).prod (sigma d)) := by
      rw [integral_prod _ hsh_intp, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hsh_intp.integral_prod_left ?_
      filter_upwards [hsh_intp.prod_right_ae] with y₁ hint
      refine norm_integral_le_of_norm_le hint ?_
      have hne1 : ∀ᵐ y₂ : S d ∂(sigma d), y₂ ≠ y₁ := by
        rw [ae_iff]; simp only [not_not]; exact hsing y₁
      filter_upwards [hne1] with y₂ hy
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · by_cases h2 : R • (y₂ : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Real.norm_eq_abs]
          exact hdom y₁ y₂ h1 h2 (fun h => hy h.symm)
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h1,
            Set.indicator_of_notMem h2, norm_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, norm_zero]
    have hfub : ∫ p : S d × S d,
        E₁.indicator (fun a => E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (p.2 : Amb d)))
          (R • (p.1 : Amb d)) ∂((sigma d).prod (sigma d)) =
        ∫ y₁ : S d, E₁.indicator (fun a => ∫ y₂ : S d,
          E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (y₂ : Amb d)) ∂(sigma d))
          (R • (y₁ : Amb d)) ∂(sigma d) := by
      rw [integral_prod _ hsh_intp]
      refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · simp only [Set.indicator_of_mem h1]
      · simp only [Set.indicator_of_notMem h1, integral_zero]
    have hS1_meas : MeasurableSet {y : S d | R • (y : Amb d) ∈ E₁} :=
      (continuous_subtype_val.const_smul R).measurable hE₁
    have hdom_y1 : ∀ y₁ : S d,
        (N : ℝ) * E₁.indicator (fun a => ∫ y₂ : S d,
          E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (y₂ : Amb d)) ∂(sigma d))
          (R • (y₁ : Amb d)) ≤
        {y : S d | R • (y : Amb d) ∈ E₁}.indicator (fun _ => M_sh * C_int) y₁ := by
      intro y₁
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show y₁ ∈ {y : S d | R • (y : Amb d) ∈ E₁} from h1)]
        have hle_all : ∫ y₂ : S d, E₂.indicator (fun b => M_sh * shortRieszK s (R • (y₁ : Amb d) - b))
            (R • (y₂ : Amb d)) ∂(sigma d) ≤
            M_sh * ∫ y₂ : S d, shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) ∂(sigma d) := by
          rw [← integral_const_mul]
          have hr_u := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
            (K := fun a b => ‖a - b‖ ^ (-s))
            ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
            zero_le_one (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])).1 y₁
          have hmeas : Measurable (fun w : Amb d => stressChi ‖w‖) :=
            (stressChi_contDiff.continuous.comp continuous_norm).measurable
          have hmeas_r : Measurable (fun w : Amb d => ‖w‖ ^ (-s)) :=
            (continuous_norm.measurable.pow_const (-s))
          have hsub : Measurable (fun y : S d => R • (y₁ : Amb d) - R • (y : Amb d)) :=
            (continuous_const.sub (continuous_subtype_val.const_smul R)).measurable
          have hdom_all : Integrable (fun y : S d => M_sh * shortRieszK s (R • (y₁ : Amb d) - R • (y : Amb d))) (sigma d) :=
            (hr_u.const_mul M_sh).mono'
              ((measurable_const (a := M_sh)).mul ((hmeas.comp hsub).mul (hmeas_r.comp hsub))).aestronglyMeasurable
              (Eventually.of_forall fun y => by
                simp only [Set.indicator_univ, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg hM_sh (shortRieszK_nonneg s _))]
                exact mul_le_mul_of_nonneg_left (shortRieszK_le s _) hM_sh)
          refine integral_mono (hsh_int1 y₁) hdom_all fun y₂ => ?_
          by_cases h2 : R • (y₂ : Amb d) ∈ E₂
          · rw [Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem h2]; exact mul_nonneg hM_sh (shortRieszK_nonneg s _)
        calc (N : ℝ) * ∫ y₂ : S d, E₂.indicator (fun b => M_sh * shortRieszK s (R • (y₁ : Amb d) - b))
              (R • (y₂ : Amb d)) ∂(sigma d)
            ≤ (N : ℝ) * (M_sh * ∫ y₂ : S d, shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) ∂(sigma d)) :=
              mul_le_mul_of_nonneg_left hle_all (Nat.cast_nonneg N)
          _ = M_sh * ((N : ℝ) * ∫ y₂ : S d, shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) ∂(sigma d)) := by ring
          _ ≤ M_sh * C_int := mul_le_mul_of_nonneg_left (hint_bd hN y₁) hM_sh
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show y₁ ∉ {y : S d | R • (y : Amb d) ∈ E₁} from h1),
          mul_zero]
    have houter_int : Integrable (fun y₁ : S d => (N : ℝ) * E₁.indicator (fun a => ∫ y₂ : S d,
        E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (y₂ : Amb d)) ∂(sigma d))
        (R • (y₁ : Amb d))) (sigma d) := by
      have hi := hsh_intp.integral_prod_left
      refine (hi.const_mul (N : ℝ)).congr (Eventually.of_forall fun y₁ => ?_)
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · simp only [Set.indicator_of_mem h1]
      · simp only [Set.indicator_of_notMem h1, integral_zero]
    have hN2 : (N : ℝ) ^ 2 * ∫ y₁ : S d, E₁.indicator (fun a => ∫ y₂ : S d,
        E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (y₂ : Amb d)) ∂(sigma d))
        (R • (y₁ : Amb d)) ∂(sigma d) ≤ M_sh * C_int * V₁ := by
      calc (N : ℝ) ^ 2 * ∫ y₁ : S d, E₁.indicator (fun a => ∫ y₂ : S d,
            E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (y₂ : Amb d)) ∂(sigma d))
            (R • (y₁ : Amb d)) ∂(sigma d)
          = (N : ℝ) * ∫ y₁ : S d, (N : ℝ) * E₁.indicator (fun a => ∫ y₂ : S d,
            E₂.indicator (fun b => M_sh * shortRieszK s (a - b)) (R • (y₂ : Amb d)) ∂(sigma d))
            (R • (y₁ : Amb d)) ∂(sigma d) := by rw [integral_const_mul]; ring
        _ ≤ (N : ℝ) * ∫ y₁ : S d, {y : S d | R • (y : Amb d) ∈ E₁}.indicator (fun _ => M_sh * C_int) y₁ ∂(sigma d) :=
            mul_le_mul_of_nonneg_left
              (integral_mono houter_int ((integrable_const (M_sh * C_int)).indicator hS1_meas) hdom_y1)
              (Nat.cast_nonneg N)
        _ = (M_sh * C_int) * ((N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁}) := by
            rw [integral_indicator_const _ hS1_meas, smul_eq_mul]; ring
        _ ≤ (M_sh * C_int) * V₁ := mul_le_mul_of_nonneg_left hvol₁ (by positivity)
        _ = M_sh * C_int * V₁ := by ring
    exact (mul_le_mul_of_nonneg_left (hle_p.trans_eq hfub) (sq_nonneg (N : ℝ))).trans hN2
  -- Combine all 4 terms
  unfold ptsDoubleOn; dsimp only
  have htri1 := abs_add_le
    ((∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) -
      (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (K_sh a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d)) -
      (N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
        ∫ y : S d, E₁.indicator (fun a => K_sh a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d)))
    ((N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
      E₁.indicator (fun a => E₂.indicator (K_sh a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d))
  have htri2 := abs_sub
    ((∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) -
      (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (K_sh a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d)))
    ((N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
      ∫ y : S d, E₁.indicator (fun a => K_sh a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d)))
  have htri3 := abs_sub
    (∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K_sh (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0)
    ((N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
      ∫ y : S d, E₂.indicator (K_sh a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d)))
  refine (htri1.trans (add_le_add (htri2.trans (add_le_add htri3 le_rfl)) le_rfl)).trans ?_
  have hq1 := mul_nonneg (mul_nonneg hC_sum.le hM_sh) hM₂
  have hq2 := mul_nonneg (mul_nonneg hC_sum.le hM_sh) hV₁
  have hq3 := mul_nonneg (mul_nonneg hC_int.le hM_sh) hM₁
  have hq4 := mul_nonneg (mul_nonneg hC_int.le hM_sh) hM₂
  have hq5 := mul_nonneg (mul_nonneg hC_int.le hM_sh) hV₁
  linarith [ht1, ht2, ht3, ht4]

/-! ## Section 2: General Smooth Bivariate Kernels on Shells and Balls -/

/-- Joint `C^(2m)` derivative bounds on `Amb d × Amb d` imply mixed derivative bounds. -/
lemma biv_mixed_iteratedFDeriv_bound {d m : ℕ} {t M : ℝ} (_ht : 0 < t) (_hM : 0 ≤ M)
    {H : Amb d → Amb d → ℝ}
    (hH_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (Function.uncurry H))
    (hH_bd : ∀ k ≤ 2 * m, ∀ p : Amb d × Amb d,
      ‖iteratedFDeriv ℝ k (Function.uncurry H) p‖ ≤ M * t ^ (-(k : ℝ))) :
    (∀ b : Amb d, ContDiff ℝ (m : ℕ) (fun a => H a b)) ∧
    (∀ a : Amb d, ∀ i ≤ m, Continuous (fun b => iteratedFDeriv ℝ i (fun a' => H a' b) a)) ∧
    (∀ a : Amb d, ∀ i ≤ m, ContDiff ℝ (m : ℕ) (fun b => iteratedFDeriv ℝ i (fun a' => H a' b) a)) ∧
    (∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d,
      ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i (fun a' => H a' b') a) b‖ ≤
        M * t ^ (-(i : ℝ) - (j : ℝ))) := by
  let F : Amb d × Amb d → ℝ := Function.uncurry H
  let inlL : Amb d →L[ℝ] Amb d × Amb d := ContinuousLinearMap.inl ℝ (Amb d) (Amb d)
  let inrL : Amb d →L[ℝ] Amb d × Amb d := ContinuousLinearMap.inr ℝ (Amb d) (Amb d)
  have hcd_a : ∀ b : Amb d, ContDiff ℝ (m : ℕ) (fun a => H a b) := fun b =>
    (hH_cd.of_le (by exact_mod_cast (show m ≤ 2 * m by omega))).comp (contDiff_id.prodMk contDiff_const)
  have hinl_eq : ∀ (i : ℕ) (_ : i ≤ m) (a b : Amb d),
      iteratedFDeriv ℝ i (fun a' => H a' b) a =
        (iteratedFDeriv ℝ i F (a, b)).compContinuousLinearMap (fun _ => inlL) := by
    intro i hi a b
    have hf : (fun a' => H a' b) = (fun p : Amb d × Amb d => F (p + (0, b))) ∘ inlL := by
      ext a'; simp [F, inlL]
    have hfb_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (fun p : Amb d × Amb d => F (p + (0, b))) :=
      hH_cd.comp (contDiff_id.add contDiff_const)
    rw [hf, inlL.iteratedFDeriv_comp_right hfb_cd a (by exact_mod_cast (show i ≤ 2 * m by omega))]
    have hadd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (0, b) (inlL a) (f := F)
    have hpt : inlL a + (0, b) = (a, b) := by simp [inlL]
    rw [hadd, hpt]
  have hLinl_exists : ∀ i : ℕ, ∃ L :
      (ContinuousMultilinearMap ℝ (fun _ : Fin i => Amb d × Amb d) ℝ) →L[ℝ]
        (ContinuousMultilinearMap ℝ (fun _ : Fin i => Amb d) ℝ),
      ‖L‖ ≤ 1 ∧ ∀ T, L T = T.compContinuousLinearMap (fun _ => inlL) := by
    intro i
    let L := LinearMap.mkContinuous
      ({ toFun := fun T : ContinuousMultilinearMap ℝ (fun _ : Fin i => Amb d × Amb d) ℝ =>
          T.compContinuousLinearMap (fun _ => inlL)
         map_add' := fun T₁ T₂ => by ext v; simp
         map_smul' := fun c T => by
          ext v; simp } :
        ContinuousMultilinearMap ℝ (fun _ : Fin i => Amb d × Amb d) ℝ →ₗ[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin i => Amb d) ℝ)
      1 (fun T => by
        rw [one_mul]
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg T) fun v => ?_
        have h1 := T.le_opNorm (fun k => inlL (v k))
        have hprod : ∏ k : Fin i, ‖inlL (v k)‖ = ∏ k : Fin i, ‖v k‖ :=
          Finset.prod_congr rfl fun k _ => by simp [inlL, Prod.norm_def]
        rwa [hprod] at h1)
    refine ⟨L, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_, fun T => rfl⟩
    rw [one_mul]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg T) fun v => ?_
    have h1 := T.le_opNorm (fun k => inlL (v k))
    have hprod : ∏ k : Fin i, ‖inlL (v k)‖ = ∏ k : Fin i, ‖v k‖ :=
      Finset.prod_congr rfl fun k _ => by simp [inlL, Prod.norm_def]
    rwa [hprod] at h1
  have hcd_b : ∀ a : Amb d, ∀ i ≤ m, ContDiff ℝ (m : ℕ) (fun b => iteratedFDeriv ℝ i (fun a' => H a' b) a) := by
    intro a i hi
    obtain ⟨L, _, hL⟩ := hLinl_exists i
    have heq : (fun b => iteratedFDeriv ℝ i (fun a' => H a' b) a) =
        L ∘ (iteratedFDeriv ℝ i F) ∘ (fun b => (a, b)) := by
      ext b; simp [Function.comp_apply, hinl_eq i hi a b, hL]
    rw [heq]
    have hFi : ContDiff ℝ (m : ℕ) (iteratedFDeriv ℝ i F) :=
      hH_cd.iteratedFDeriv_right (by
        have : m + i ≤ 2 * m := by omega
        exact_mod_cast this)
    exact L.contDiff.comp (hFi.comp (contDiff_const.prodMk contDiff_id))
  refine ⟨hcd_a, fun a i hi => (hcd_b a i hi).continuous, hcd_b, fun i hi j hj a b => ?_⟩
  obtain ⟨L, hL_norm, hL⟩ := hLinl_exists i
  have hFi : ContDiff ℝ (m : ℕ) (iteratedFDeriv ℝ i F) :=
    hH_cd.iteratedFDeriv_right (by
      have : m + i ≤ 2 * m := by omega
      exact_mod_cast this)
  have heq : (fun b' => iteratedFDeriv ℝ i (fun a' => H a' b') a) =
      L ∘ (fun b' => iteratedFDeriv ℝ i F (a, b')) := by
    ext b'; simp [Function.comp_apply, hinl_eq i hi a b', hL]
  rw [heq]
  have h1 := L.norm_iteratedFDeriv_comp_left
    ((hFi.comp ((contDiff_const (c := a)).prodMk contDiff_id)).contDiffAt (x := b))
    (n := j) (by exact_mod_cast hj)
  refine h1.trans ?_
  have hsub_inr : (fun b' => iteratedFDeriv ℝ i F (a, b')) =
      (fun p : Amb d × Amb d => iteratedFDeriv ℝ i F ((a, 0) + p)) ∘ inrL := by
    ext b'; simp [inrL]
  have hfa_cd : ContDiff ℝ (m : ℕ) (fun p : Amb d × Amb d => iteratedFDeriv ℝ i F ((a, 0) + p)) :=
    hFi.comp (contDiff_const.add contDiff_id)
  have hcomp_inr : iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i F (a, b')) b =
      (iteratedFDeriv ℝ j (iteratedFDeriv ℝ i F) (a, b)).compContinuousLinearMap (fun _ => inrL) := by
    rw [hsub_inr, inrL.iteratedFDeriv_comp_right hfa_cd b (by exact_mod_cast hj)]
    have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) j (a, 0) (inrL b) (f := iteratedFDeriv ℝ i F)
    have hpt : (a, 0) + inrL b = (a, b) := by simp [inrL]
    rw [hadd, hpt]
  have hnorm_inr : ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i F (a, b')) b‖ ≤
      ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ i F) (a, b)‖ := by
    rw [hcomp_inr]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
    have hv := (iteratedFDeriv ℝ j (iteratedFDeriv ℝ i F) (a, b)).le_opNorm (fun k => inrL (v k))
    have hprod : ∏ k : Fin j, ‖inrL (v k)‖ = ∏ k : Fin j, ‖v k‖ :=
      Finset.prod_congr rfl fun k _ => by simp [inrL, Prod.norm_def]
    rwa [hprod] at hv
  have hnest : ∀ (k l : ℕ) (g : Amb d × Amb d → ℝ) (p : Amb d × Amb d),
      ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ l g) p‖ = ‖iteratedFDeriv ℝ (k + l) g p‖ := by
    intro k
    induction k with
    | zero => intro l g p; rw [norm_iteratedFDeriv_zero, zero_add]
    | succ k ih =>
      intro l g p
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        fderiv_iteratedFDeriv, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (l + 1),
        show k + (l + 1) = k + 1 + l by omega]
  have hji := hH_bd (j + i) (by omega) (a, b)
  have hexp : t ^ (-((j + i : ℕ) : ℝ)) = t ^ (-(i : ℝ) - (j : ℝ)) := by
    congr 1; push_cast; ring
  rw [hexp] at hji
  calc ‖L‖ * ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i F (a, b')) b‖
      ≤ 1 * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ i F) (a, b)‖ :=
        mul_le_mul hL_norm hnorm_inr (norm_nonneg _) zero_le_one
    _ = ‖iteratedFDeriv ℝ (j + i) F (a, b)‖ := by rw [one_mul, hnest]
    _ ≤ M * t ^ (-(i : ℝ) - (j : ℝ)) := hji

/-- Bivariate localized pair bound for `φ₁(a) * φ₂(b) * H(a, b)` where `H` is smooth on `Amb d × Amb d`. -/
theorem ptsDoubleOn_biv_pair_bound {d N n₁ n₂ m : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {p C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
    (hE₁ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
    (hE₂ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
    {x₁ x₂ : Amb d} {t B₁ B₂ M_H : ℝ}
    (hx₁ : ‖x₁‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hx₂ : ‖x₂‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hM_H : 0 ≤ M_H)
    {φ₁ φ₂ : Amb d → ℝ} {H : Amb d → Amb d → ℝ}
    (hφ₁_cd : ContDiff ℝ (m : ℕ) φ₁) (hφ₂_cd : ContDiff ℝ (m : ℕ) φ₂)
    (hφ₁_supp : ∀ a : Amb d, t < ‖a - x₁‖ → φ₁ a = 0)
    (hφ₂_supp : ∀ b : Amb d, t < ‖b - x₂‖ → φ₂ b = 0)
    (hφ₁_bd : ∀ i ≤ m, ∀ a : Amb d, ‖iteratedFDeriv ℝ i φ₁ a‖ ≤ B₁ * t ^ (-(i : ℝ)))
    (hφ₂_bd : ∀ j ≤ m, ∀ b : Amb d, ‖iteratedFDeriv ℝ j φ₂ b‖ ≤ B₂ * t ^ (-(j : ℝ)))
    (hH_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (Function.uncurry H))
    (hH_diag : ∀ a : Amb d, H a a = 0)
    (hH_bd : ∀ k ≤ 2 * m, ∀ q : Amb d × Amb d,
      ‖iteratedFDeriv ℝ k (Function.uncurry H) q‖ ≤ M_H * t ^ (-(k : ℝ))) :
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => φ₁ a * φ₂ b * H a b)| ≤
      (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * B₁ * B₂ * M_H * t ^ (2 * ((d : ℝ) - p)) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have ht_pos : 0 < t := by linarith
  obtain ⟨hH_cd_a, hH_meas_b, hH_cd_b, hH_mix⟩ := biv_mixed_iteratedFDeriv_bound ht_pos hM_H hH_cd hH_bd
  have hK_cont : Continuous (Function.uncurry fun a b : Amb d => φ₁ a * φ₂ b * H a b) :=
    ((hφ₁_cd.continuous.comp continuous_fst).mul (hφ₂_cd.continuous.comp continuous_snd)).mul hH_cd.continuous
  rw [ptsDoubleOn_eq_iterated_ptsEvalOn hE₁.1 hE₂.1 hK_cont (fun a => by rw [hH_diag a, mul_zero])]
  let g0 : Amb d → ℝ := fun a => ptsEvalOn d N n₂ pts₂ E₂ (fun b => φ₂ b * H a b)
  have hfactor : ptsEvalOn d N n₁ pts₁ E₁ (fun a => ptsEvalOn d N n₂ pts₂ E₂ (fun b => φ₁ a * φ₂ b * H a b)) =
      ptsEvalOn d N n₁ pts₁ E₁ (fun a => φ₁ a * g0 a) := by
    refine ptsEvalOn_congr fun y _ => ?_
    have heq : (fun b => φ₁ (R • (y : Amb d)) * φ₂ b * H (R • (y : Amb d)) b) =
        fun b => φ₁ (R • (y : Amb d)) * (φ₂ b * H (R • (y : Amb d)) b) := by ext b; ring
    rw [heq]
    have hind : ∀ b, E₂.indicator (fun b' => φ₁ (R • (y : Amb d)) * (φ₂ b' * H (R • (y : Amb d)) b')) b =
        φ₁ (R • (y : Amb d)) * E₂.indicator (fun b' => φ₂ b' * H (R • (y : Amb d)) b') b := fun b => by
      by_cases hb : b ∈ E₂
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, mul_zero]
    show (∑ j : Fin n₂, E₂.indicator (fun b' => φ₁ (R • (y : Amb d)) * (φ₂ b' * H (R • (y : Amb d)) b'))
          (R • (pts₂ j : Amb d))) -
        (N : ℝ) * ∫ y' : S d, E₂.indicator (fun b' => φ₁ (R • (y : Amb d)) * (φ₂ b' * H (R • (y : Amb d)) b'))
          (R • (y' : Amb d)) ∂(sigma d) =
      φ₁ (R • (y : Amb d)) * ((∑ j : Fin n₂, E₂.indicator (fun b' => φ₂ b' * H (R • (y : Amb d)) b')
          (R • (pts₂ j : Amb d))) -
        (N : ℝ) * ∫ y' : S d, E₂.indicator (fun b' => φ₂ b' * H (R • (y : Amb d)) b') (R • (y' : Amb d)) ∂(sigma d))
    simp only [hind]
    rw [← Finset.mul_sum, integral_const_mul]; ring
  rw [hfactor]
  set S₂ : Set (S d) := {y : S d | R • (y : Amb d) ∈ E₂}
  have hS₂_meas : MeasurableSet S₂ := (continuous_subtype_val.const_smul R).measurable hE₂.1
  let μ₂ : Measure (S d) := (sigma d).restrict S₂
  let g_int : Amb d → ℝ := fun a => ∫ y : S d, φ₂ (R • (y : Amb d)) * H a (R • (y : Amb d)) ∂μ₂
  let g_sum : Amb d → ℝ := fun a => ∑ j : Fin n₂,
    E₂.indicator (fun b => φ₂ b * H a b) (R • (pts₂ j : Amb d))
  have hg0_eq : g0 = fun a => g_sum a - (N : ℝ) * g_int a := by
    ext a; dsimp only [g0, g_sum, g_int, ptsEvalOn, μ₂]; congr 2
    rw [← integral_indicator hS₂_meas]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_); dsimp only
    by_cases hy : R • (y : Amb d) ∈ E₂
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ S₂ from hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ S₂ from hy)]
  have hφ₂_le : ∀ b : Amb d, |φ₂ b| ≤ B₂ := fun b => by
    have := hφ₂_bd 0 (Nat.zero_le m) b
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
  have hH_mul_deriv : ∀ i ≤ m, ∀ a b : Amb d,
      iteratedFDeriv ℝ i (fun a' => φ₂ b * H a' b) a =
        φ₂ b • iteratedFDeriv ℝ i (fun a' => H a' b) a := fun i hi a b =>
    iteratedFDeriv_const_smul_apply' (a := φ₂ b) ((hH_cd_a b).contDiffAt.of_le (by exact_mod_cast hi))
  have hg_sum_cd : ContDiff ℝ (m : ℕ) g_sum :=
    ContDiff.sum fun j _ => by
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · simp only [Set.indicator_of_mem hj]; exact contDiff_const.mul (hH_cd_a _)
      · simp only [Set.indicator_of_notMem hj]; exact contDiff_const
  have hg_int_info := contDiffOn_integral_finiteMeasure (μ := μ₂) (s := Set.univ) isOpen_univ
    (m := m) (f := fun a (y : S d) => φ₂ (R • (y : Amb d)) * H a (R • (y : Amb d)))
    (M := fun i => B₂ * M_H * t ^ (-(i : ℝ)))
    (fun y => (contDiff_const.mul (hH_cd_a (R • (y : Amb d)))).contDiffOn)
    (fun a _ i hi => by
      have heq : (fun y : S d => iteratedFDeriv ℝ i (fun a' => φ₂ (R • (y : Amb d)) * H a' (R • (y : Amb d))) a) =
          fun y : S d => φ₂ (R • (y : Amb d)) • iteratedFDeriv ℝ i (fun a' => H a' (R • (y : Amb d))) a :=
        funext fun y => hH_mul_deriv i hi a (R • (y : Amb d))
      rw [heq]
      exact ((hφ₂_cd.continuous.comp (continuous_subtype_val.const_smul R)).smul
        ((hH_meas_b a i hi).comp (continuous_subtype_val.const_smul R))).aestronglyMeasurable)
    (fun y a _ i hi => by
      rw [hH_mul_deriv i hi a (R • (y : Amb d)), norm_smul, Real.norm_eq_abs]
      have h0 := hH_mix i hi 0 (Nat.zero_le m) a (R • (y : Amb d))
      rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h0
      calc |φ₂ (R • (y : Amb d))| * ‖iteratedFDeriv ℝ i (fun a' => H a' (R • (y : Amb d))) a‖
          ≤ B₂ * (M_H * t ^ (-(i : ℝ))) := mul_le_mul (hφ₂_le _) h0 (norm_nonneg _) hB₂
        _ = B₂ * M_H * t ^ (-(i : ℝ)) := by ring)
  have hg_int_cd : ContDiff ℝ (m : ℕ) g_int := contDiffOn_univ.mp hg_int_info.1
  have hg0_cd : ContDiff ℝ (m : ℕ) g0 := by
    rw [hg0_eq]; exact hg_sum_cd.sub (contDiff_const.mul hg_int_cd)
  have hg0_bd : ∀ i ≤ m, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ i g0 a‖ ≤ ((2 ^ m : ℝ) * C₂ * B₂ * M_H * t ^ ((d : ℝ) - p)) * t ^ (-(i : ℝ)) := by
    intro i hi a
    refine ContinuousMultilinearMap.opNorm_le_bound (by have := hE₂.2.1; positivity) fun v => ?_
    have hsum_d : iteratedFDeriv ℝ i g_sum a v =
        ∑ j : Fin n₂, E₂.indicator (fun b => φ₂ b * iteratedFDeriv ℝ i (fun a' => H a' b) a v)
          (R • (pts₂ j : Amb d)) := by
      have hs := iteratedFDeriv_sum (u := Finset.univ)
        (f := fun j a' => E₂.indicator (fun b => φ₂ b * H a' b) (R • (pts₂ j : Amb d)))
        (i := i) (fun j _ => by
          by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
          · simp only [Set.indicator_of_mem hj]
            exact (contDiff_const.mul (hH_cd_a _)).of_le (by exact_mod_cast hi)
          · simp only [Set.indicator_of_notMem hj]; exact contDiff_const)
      change iteratedFDeriv ℝ i (fun a' => ∑ j : Fin n₂,
        E₂.indicator (fun b => φ₂ b * H a' b) (R • (pts₂ j : Amb d))) a v = _
      rw [hs, Finset.sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · simp only [Set.indicator_of_mem hj, hH_mul_deriv i hi a (R • (pts₂ j : Amb d)),
          smul_apply, smul_eq_mul]
      · simp only [Set.indicator_of_notMem hj]
        cases i with
        | zero => simp
        | succ i' => rw [iteratedFDeriv_const_zero_of_pos (by omega)]; simp
    have hint_d : iteratedFDeriv ℝ i g_int a v =
        ∫ y : S d, E₂.indicator (fun b => φ₂ b * iteratedFDeriv ℝ i (fun a' => H a' b) a v)
          (R • (y : Amb d)) ∂(sigma d) := by
      have hd := iteratedFDeriv_integral_finiteMeasure_apply (μ := μ₂) (s := Set.univ) isOpen_univ
        (m := m) (f := fun a' (y : S d) => φ₂ (R • (y : Amb d)) * H a' (R • (y : Amb d)))
        (M := fun i => B₂ * M_H * t ^ (-(i : ℝ)))
        (fun y => (contDiff_const.mul (hH_cd_a (R • (y : Amb d)))).contDiffOn)
        (fun a' _ i' hi' => by
          have heq : (fun y : S d => iteratedFDeriv ℝ i' (fun a'' => φ₂ (R • (y : Amb d)) * H a'' (R • (y : Amb d))) a') =
              fun y : S d => φ₂ (R • (y : Amb d)) • iteratedFDeriv ℝ i' (fun a'' => H a'' (R • (y : Amb d))) a' :=
            funext fun y => hH_mul_deriv i' hi' a' (R • (y : Amb d))
          rw [heq]
          exact ((hφ₂_cd.continuous.comp (continuous_subtype_val.const_smul R)).smul
            ((hH_meas_b a' i' hi').comp (continuous_subtype_val.const_smul R))).aestronglyMeasurable)
        (fun y a' _ i' hi' => by
          rw [hH_mul_deriv i' hi' a' (R • (y : Amb d)), norm_smul, Real.norm_eq_abs]
          have h0 := hH_mix i' hi' 0 (Nat.zero_le m) a' (R • (y : Amb d))
          rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h0
          calc |φ₂ (R • (y : Amb d))| * ‖iteratedFDeriv ℝ i' (fun a'' => H a'' (R • (y : Amb d))) a'‖
              ≤ B₂ * (M_H * t ^ (-(i' : ℝ))) := mul_le_mul (hφ₂_le _) h0 (norm_nonneg _) hB₂
            _ = B₂ * M_H * t ^ (-(i' : ℝ)) := by ring)
        (Set.mem_univ a) hi v
      dsimp only [g_int, μ₂] at hd ⊢
      rw [hd, ← integral_indicator hS₂_meas]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_); dsimp only
      by_cases hy : R • (y : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem (show y ∈ S₂ from hy), Set.indicator_of_mem hy,
          hH_mul_deriv i hi a (R • (y : Amb d)), smul_apply, smul_eq_mul]
      · rw [Set.indicator_of_notMem (show y ∉ S₂ from hy), Set.indicator_of_notMem hy]
    have hg0_d : iteratedFDeriv ℝ i g0 a v =
        ptsEvalOn d N n₂ pts₂ E₂ (fun b => φ₂ b * iteratedFDeriv ℝ i (fun a' => H a' b) a v) := by
      have hsub := congr_fun (iteratedFDeriv_sub (hg_sum_cd.of_le (by exact_mod_cast hi))
        (((contDiff_const (c := (N : ℝ))).mul hg_int_cd).of_le (by exact_mod_cast hi))) a
      have hsmul := iteratedFDeriv_const_smul_apply' (i := i) (a := (N : ℝ)) (x := a)
        (hg_int_cd.contDiffAt.of_le (by exact_mod_cast hi))
      have h1 : iteratedFDeriv ℝ i g0 a = iteratedFDeriv ℝ i g_sum a - (N : ℝ) • iteratedFDeriv ℝ i g_int a := by
        rw [hg0_eq]; change iteratedFDeriv ℝ i (g_sum - fun a' => (N : ℝ) * g_int a') a = _
        rw [hsub, Pi.sub_apply]; exact congr_arg (iteratedFDeriv ℝ i g_sum a - ·) hsmul
      rw [h1, sub_apply, smul_apply, smul_eq_mul, hsum_d, hint_d]; rfl
    rw [Real.norm_eq_abs, hg0_d]
    set P : ℝ := ∏ r : Fin i, ‖v r‖
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun r _ => norm_nonneg _
    let evalV : (ContinuousMultilinearMap ℝ (fun _ : Fin i => Amb d) ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun T => T v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } P (fun T => by rw [mul_comm]; exact T.le_opNorm v)
    have hevalV_norm : ‖evalV‖ ≤ P :=
      ContinuousLinearMap.opNorm_le_bound _ hP_nn fun T => by
        change |T v| ≤ P * ‖T‖; rw [mul_comm, ← Real.norm_eq_abs]; exact T.le_opNorm v
    let Hv : Amb d → ℝ := fun b => evalV (iteratedFDeriv ℝ i (fun a' => H a' b) a)
    have hHv_cd : ContDiff ℝ (m : ℕ) Hv := evalV.contDiff.comp (hH_cd_b a i hi)
    have hHv_bd : ∀ j ≤ m, ∀ b : Amb d,
        ‖iteratedFDeriv ℝ j Hv b‖ ≤ (P * M_H * t ^ (-(i : ℝ))) * t ^ (-(j : ℝ)) := by
      intro j hj b
      have hclm := evalV.norm_iteratedFDeriv_comp_left
        ((hH_cd_b a i hi).contDiffAt (x := b)) (n := j) (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ j (evalV ∘ fun b' => iteratedFDeriv ℝ i (fun a' => H a' b') a) b‖ ≤ _
      refine hclm.trans ?_
      change ‖evalV‖ * ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i (fun a' => H a' b') a) b‖ ≤ _
      have hpow : t ^ (-(i : ℝ) - (j : ℝ)) = t ^ (-(i : ℝ)) * t ^ (-(j : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add ht_pos]
      calc ‖evalV‖ * ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i (fun a' => H a' b') a) b‖
          ≤ P * (M_H * t ^ (-(i : ℝ) - (j : ℝ))) :=
            mul_le_mul hevalV_norm (hH_mix i hi j hj a b) (norm_nonneg _) hP_nn
        _ = (P * M_H * t ^ (-(i : ℝ))) * t ^ (-(j : ℝ)) := by rw [hpow]; ring
    have hprod_bd : ∀ j ≤ m, ∀ b : Amb d,
        ‖iteratedFDeriv ℝ j (fun b' => φ₂ b' * Hv b') b‖ ≤
          ((2 ^ m : ℝ) * B₂ * (P * M_H * t ^ (-(i : ℝ)))) * t ^ (-(j : ℝ)) :=
      fun j hj b => norm_iteratedFDeriv_mul_rescaled ht_pos hB₂ (by positivity) hφ₂_cd hHv_cd
        hφ₂_bd hHv_bd hj b
    have hcnt2 := hE₂.2.2 x₂ t ((2 ^ m : ℝ) * B₂ * (P * M_H * t ^ (-(i : ℝ)))) (fun b => φ₂ b * Hv b)
      hx₂ ht1 ht3 (by positivity) (hφ₂_cd.mul hHv_cd)
      (fun b hb => by simp [hφ₂_supp b hb]) hprod_bd
    refine hcnt2.trans_eq ?_; ring
  have hprod1_bd : ∀ i ≤ m, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ i (fun a' => φ₁ a' * g0 a') a‖ ≤
        ((2 ^ m : ℝ) * B₁ * ((2 ^ m : ℝ) * C₂ * B₂ * M_H * t ^ ((d : ℝ) - p))) * t ^ (-(i : ℝ)) :=
    fun i hi a => norm_iteratedFDeriv_mul_rescaled ht_pos hB₁ (by have := hE₂.2.1; positivity)
      hφ₁_cd hg0_cd hφ₁_bd hg0_bd hi a
  have hcnt1 := hE₁.2.2 x₁ t ((2 ^ m : ℝ) * B₁ * ((2 ^ m : ℝ) * C₂ * B₂ * M_H * t ^ ((d : ℝ) - p)))
    (fun a => φ₁ a * g0 a) hx₁ ht1 ht3 (by have := hE₂.2.1; positivity)
    (hφ₁_cd.mul hg0_cd) (fun a ha => by simp [hφ₁_supp a ha]) hprod1_bd
  refine hcnt1.trans_eq ?_
  have h2pow : t ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p) = t ^ (2 * ((d : ℝ) - p)) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  calc C₁ * ((2 ^ m : ℝ) * B₁ * ((2 ^ m : ℝ) * C₂ * B₂ * M_H * t ^ ((d : ℝ) - p))) * t ^ ((d : ℝ) - p)
      = (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * B₁ * B₂ * M_H * (t ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p)) := by ring
    _ = (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * B₁ * B₂ * M_H * t ^ (2 * ((d : ℝ) - p)) := by rw [h2pow]

/-- Single dyadic shell bound for a general smooth bivariate kernel `H(a, b)`. -/
theorem ptsDoubleOn_biv_shell_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_sh : ℝ, 1 ≤ C_sh ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {p C₁ C₂ : ℝ} (_ : 0 ≤ p) {E₁ E₂ : Set (Amb d)}
        (_ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
        (_ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
        {r M_H N_net : ℝ}
        (_ : 1 ≤ r) (_ : 8 * r ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : 0 ≤ M_H) (_ : 0 ≤ N_net)
        {H : Amb d → Amb d → ℝ}
        (_ : ContDiff ℝ ((2 * m : ℕ) : ℕ) (Function.uncurry H))
        (_ : ∀ a : Amb d, H a a = 0)
        (_ : ∀ a b : Amb d, 2 * r < ‖a - b‖ → H a b = 0)
        (_ : ∀ k ≤ 2 * m, ∀ q : Amb d × Amb d, ‖iteratedFDeriv ℝ k (Function.uncurry H) q‖ ≤ M_H * r ^ (-(k : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let E_act : Set (S d) := {y : S d | R • (y : Amb d) ∈ E₁ ∧
          ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * r}
        (∀ A : Finset (S d), (∀ a ∈ A, a ∈ E_act) →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
          (A.card : ℝ) ≤ N_net) →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ H| ≤
          C_sh * C₁ * C₂ * M_H * N_net * r ^ (2 * ((d : ℝ) - p)) := by
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  set C_sh : ℝ := (2 ^ m : ℝ) ^ 2 * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
    ((8 : ℝ) ^ (2 * m)) * (8 : ℝ) ^ (2 * (d : ℝ))
  have hC_sh_ge : 1 ≤ C_sh := by
    have h1 : (1 : ℝ) ≤ (2 ^ m : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (2 ^ m) (Nat.one_le_pow m 2 (by norm_num))
    have h2 : (1 : ℝ) ≤ C_pou * (8 ^ m : ℝ) :=
      one_le_mul_of_one_le_of_one_le hC_pou (by exact_mod_cast Nat.one_le_pow m 8 (by norm_num))
    have h3 : (1 : ℝ) ≤ C_rad * (2 ^ m : ℝ) :=
      one_le_mul_of_one_le_of_one_le hC_rad (by exact_mod_cast Nat.one_le_two_pow)
    have h4 : (1 : ℝ) ≤ (8 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
    have h5 : (1 : ℝ) ≤ (8 : ℝ) ^ (2 * (d : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5
  refine ⟨C_sh, hC_sh_ge, fun {N n₁ n₂} hN {pts₁ pts₂ p C₁ C₂} hp0 {E₁ E₂} hE₁ hE₂
      {r M_H N_net} hr1 h8r3R hM_H hN_net {H} hH_cd hH0 hH_supp hH_bd => ?_⟩
  intro R E_act hnet_bd
  have hR_pos : 0 < R := scaleR_pos hN
  have hr_pos : 0 < r := by linarith
  have hrR_le2 : r / R ≤ 2 := by rw [div_le_iff₀ hR_pos]; linarith
  obtain ⟨A_net, ζ, hA_mem, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
    hpou E_act R (r / R) hR_pos (div_pos hr_pos hR_pos) hrR_le2
  have hrR_mul : (r / R) * R = r := div_mul_cancel₀ r hR_pos.ne'
  let η : S d → Amb d → ℝ := fun a b => stressChi (‖b - R • (a : Amb d)‖ / (4 * r))
  have hK_cont : Continuous (Function.uncurry H) := hH_cd.continuous
  have hK_a_cont : ∀ a : S d, Continuous (Function.uncurry fun x y : Amb d => ζ a x * η a y * H x y) :=
    fun a => ((((hζ_cd a).continuous.comp continuous_fst).mul
      ((radial_cutoff_contDiff (R • (a : Amb d)) (4 * r)).continuous.comp continuous_snd))).mul hK_cont
  have hdecomp : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ H =
      ∑ a ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ζ a x * η a y * H x y) := by
    rw [ptsDoubleOn_eq_iterated_ptsEvalOn hE₁.1 hE₂.1 hK_cont hH0]
    have hpt_inner : ∀ y₁ : S d, R • (y₁ : Amb d) ∈ E₁ →
        ptsEvalOn d N n₂ pts₂ E₂ (fun y => H (R • (y₁ : Amb d)) y) =
        ∑ a ∈ A_net, ptsEvalOn d N n₂ pts₂ E₂ (fun y => ζ a (R • (y₁ : Amb d)) * η a y * H (R • (y₁ : Amb d)) y) := by
      intro y₁ hy₁
      rw [← ptsEvalOn_finset_sum A_net (f := fun a y => ζ a (R • (y₁ : Amb d)) * η a y * H (R • (y₁ : Amb d)) y) fun a _ =>
        integrable_ite_sigma (N := N) hE₂.1
          ((continuous_const.mul (radial_cutoff_contDiff _ _).continuous).mul
            (hK_cont.comp (continuous_const.prodMk continuous_id)))]
      refine ptsEvalOn_congr fun y₂ hy₂ => ?_
      change R • (y₂ : Amb d) ∈ E₂ at hy₂
      change H (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
        ∑ a ∈ A_net, ζ a (R • (y₁ : Amb d)) * η a (R • (y₂ : Amb d)) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d))
      by_cases hdist : 2 * r < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖
      · have h0 := hH_supp _ _ hdist
        rw [h0]; simp
      · push Not at hdist
        have hy₁_act : y₁ ∈ E_act := ⟨hy₁, y₂, hy₂, hdist⟩
        have hterm_eq : ∀ a ∈ A_net,
            ζ a (R • (y₁ : Amb d)) * η a (R • (y₂ : Amb d)) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
            ζ a (R • (y₁ : Amb d)) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := by
          intro a _
          by_cases hζ0 : ζ a (R • (y₁ : Amb d)) = 0
          · rw [hζ0]; simp
          · have h1 : ‖R • (y₁ : Amb d) - R • (a : Amb d)‖ ≤ 2 * r := by
              by_contra hgt; push Not at hgt
              exact hζ0 (hζ_supp a _ (by rwa [hrR_mul]))
            have h2 : ‖R • (y₂ : Amb d) - R • (a : Amb d)‖ ≤ 4 * r := by
              have htri := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (a : Amb d))
              rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at htri; linarith
            have hη1 : η a (R • (y₂ : Amb d)) = 1 :=
              stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr h2)
            rw [hη1, mul_one]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, hζ_sum y₁ hy₁_act, one_mul]
    have houter : ptsEvalOn d N n₁ pts₁ E₁ (fun x => ptsEvalOn d N n₂ pts₂ E₂ (H x)) =
        ptsEvalOn d N n₁ pts₁ E₁ (fun x => ∑ a ∈ A_net,
          ptsEvalOn d N n₂ pts₂ E₂ (fun y => ζ a x * η a y * H x y)) :=
      ptsEvalOn_congr hpt_inner
    rw [houter, ptsEvalOn_finset_sum A_net (f := fun a x => ptsEvalOn d N n₂ pts₂ E₂ (fun y => ζ a x * η a y * H x y)) (fun a _ => by
      have hcont_g : Continuous (fun x : Amb d => ptsEvalOn d N n₂ pts₂ E₂ (fun y => ζ a x * η a y * H x y)) := by
        unfold ptsEvalOn; dsimp only
        have h1 : Continuous (fun x : Amb d => ∑ j : Fin n₂,
            E₂.indicator (fun y => ζ a x * η a y * H x y) (R • (pts₂ j : Amb d))) :=
          continuous_finsetSum _ fun j _ => by
            by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
            · simp only [Set.indicator_of_mem hj]
              exact (((hζ_cd a).continuous.mul continuous_const).mul
                (hK_cont.comp (continuous_id.prodMk continuous_const)))
            · simp only [Set.indicator_of_notMem hj]; exact continuous_const
        have h2 : Continuous (fun x : Amb d => ∫ y : S d,
            E₂.indicator (fun b => ζ a x * η a b * H x b) (R • (y : Amb d)) ∂(sigma d)) := by
          have heq_f : (fun x : Amb d => ∫ y : S d,
              E₂.indicator (fun b => ζ a x * η a b * H x b) (R • (y : Amb d)) ∂(sigma d)) =
              fun x : Amb d => ζ a x * ∫ y : S d,
                E₂.indicator (fun b => η a b * H x b) (R • (y : Amb d)) ∂(sigma d) := by
            ext x; rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            by_cases hy : R • (y : Amb d) ∈ E₂
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
            · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
          rw [heq_f]
          refine (hζ_cd a).continuous.mul ?_
          have hS₂_m : MeasurableSet {y : S d | R • (y : Amb d) ∈ E₂} :=
            (continuous_subtype_val.const_smul R).measurable hE₂.1
          let μ₂ := (sigma d).restrict {y : S d | R • (y : Amb d) ∈ E₂}
          have heq2 : (fun x : Amb d => ∫ y : S d,
              E₂.indicator (fun b => η a b * H x b) (R • (y : Amb d)) ∂(sigma d)) =
              fun x : Amb d => ∫ y : S d, η a (R • (y : Amb d)) * H x (R • (y : Amb d)) ∂μ₂ := by
            ext x; rw [← integral_indicator hS₂_m]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            by_cases hy : R • (y : Amb d) ∈ E₂
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y : S d | R • (y : Amb d) ∈ E₂} from hy)]
            · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y : S d | R • (y : Amb d) ∈ E₂} from hy)]
          rw [heq2]
          have hdom : ∀ x : Amb d, ∀ y : S d, ‖η a (R • (y : Amb d)) * H x (R • (y : Amb d))‖ ≤ M_H := fun x y => by
            rw [Real.norm_eq_abs, abs_mul]
            have h0 := hH_bd 0 (Nat.zero_le _) (x, R • (y : Amb d))
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
            have hη01 : |η a (R • (y : Amb d))| ≤ 1 := by
              rw [abs_of_nonneg (stressChi_nonneg _)]; exact stressChi_le_one _
            calc |η a (R • (y : Amb d))| * |H x (R • (y : Amb d))|
                ≤ 1 * M_H := mul_le_mul hη01 h0 (abs_nonneg _) zero_le_one
              _ = M_H := one_mul M_H
          exact continuous_of_dominated
            (fun x => (((radial_cutoff_contDiff _ _).continuous.comp (continuous_subtype_val.const_smul R)).mul
              (hK_cont.comp (continuous_const.prodMk (continuous_subtype_val.const_smul R)))).aestronglyMeasurable)
            (fun x => Eventually.of_forall (hdom x))
            (integrable_const M_H)
            (Eventually.of_forall fun y => continuous_const.mul (hK_cont.comp (continuous_id.prodMk continuous_const)))
        exact h1.sub (continuous_const.mul h2)
      exact integrable_ite_sigma (N := N) hE₁.1 hcont_g)]
    refine Finset.sum_congr rfl fun a _ =>
      (ptsDoubleOn_eq_iterated_ptsEvalOn hE₁.1 hE₂.1 (hK_a_cont a) (fun x => by rw [hH0 x, mul_zero])).symm
  -- Bound each piece `a ∈ A_net`
  have heach : ∀ a ∈ A_net,
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ζ a x * η a y * H x y)| ≤
        ((2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
          (M_H * (8 : ℝ) ^ (2 * m))) * (8 * r) ^ (2 * ((d : ℝ) - p)) := by
    intro a ha
    have hRa_norm : ‖R • (a : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
        show ‖(a : Amb d)‖ = 1 by simp, mul_one]
    have hCpou_nn : 0 ≤ C_pou := by linarith
    have hCrad_nn : 0 ≤ C_rad := by linarith
    have hbd := ptsDoubleOn_biv_pair_bound hE₁ hE₂ hRa_norm hRa_norm (by linarith : 1 ≤ 8 * r) h8r3R
      (by positivity : 0 ≤ C_pou * (8 ^ m : ℝ))
      (by positivity : 0 ≤ C_rad * (2 ^ m : ℝ))
      (by positivity : 0 ≤ M_H * (8 : ℝ) ^ (2 * m))
      ((hζ_cd a).of_le (by simp)) ((radial_cutoff_contDiff _ _).of_le (by simp))
      (fun x hx => hζ_supp a x (by rw [hrR_mul]; linarith))
      (fun y hy => by
        have h2 : 2 ≤ ‖y - R • (a : Amb d)‖ / (4 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
        exact stressChi_zero_of_two_le h2)
      (fun i hi x => by
        have h1 := hζ_bd a ha i hi x; rw [hrR_mul] at h1
        have h8 : r ^ (-(i : ℝ)) = (8 : ℝ) ^ (i : ℝ) * (8 * r) ^ (-(i : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero, one_mul]
        have h8i : (8 : ℝ) ^ (i : ℝ) ≤ (8 ^ m : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hi
        rw [h8] at h1
        exact h1.trans (by
          calc C_pou * ((8 : ℝ) ^ (i : ℝ) * (8 * r) ^ (-(i : ℝ)))
              = (C_pou * (8 : ℝ) ^ (i : ℝ)) * (8 * r) ^ (-(i : ℝ)) := by ring
            _ ≤ (C_pou * (8 ^ m : ℝ)) * (8 * r) ^ (-(i : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8i hCpou_nn) (by positivity)))
      (fun j hj y => by
        have h1 := hrad (R • (a : Amb d)) (4 * r) (by positivity) j hj y
        have h2 : (4 * r) ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (8 * r) ^ (-(j : ℝ)) := by
          calc (4 * r) ^ (-(j : ℝ))
              = (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (-(j : ℝ)) * (4 * r) ^ (-(j : ℝ))) := by
                rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
                  Real.rpow_zero, one_mul]
            _ = (2 : ℝ) ^ (j : ℝ) * (8 * r) ^ (-(j : ℝ)) := by
                rw [← Real.mul_rpow (by norm_num) (by positivity), show (2 : ℝ) * (4 * r) = 8 * r by ring]
        have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ m : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
        rw [h2] at h1
        exact h1.trans (by
          calc C_rad * ((2 : ℝ) ^ (j : ℝ) * (8 * r) ^ (-(j : ℝ)))
              = (C_rad * (2 : ℝ) ^ (j : ℝ)) * (8 * r) ^ (-(j : ℝ)) := by ring
            _ ≤ (C_rad * (2 ^ m : ℝ)) * (8 * r) ^ (-(j : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2j hCrad_nn) (by positivity)))
      hH_cd hH0
      (fun k hk q => by
        have h1 := hH_bd k hk q
        have h8 : r ^ (-(k : ℝ)) = (8 : ℝ) ^ (k : ℝ) * (8 * r) ^ (-(k : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero, one_mul]
        have h8k : (8 : ℝ) ^ (k : ℝ) ≤ (8 : ℝ) ^ (2 * m) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hk
        rw [h8] at h1
        exact h1.trans (by
          calc M_H * ((8 : ℝ) ^ (k : ℝ) * (8 * r) ^ (-(k : ℝ)))
              = (M_H * (8 : ℝ) ^ (k : ℝ)) * (8 * r) ^ (-(k : ℝ)) := by ring
            _ ≤ (M_H * (8 : ℝ) ^ (2 * m)) * (8 * r) ^ (-(k : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8k hM_H) (by positivity)))
    exact hbd
  rw [hdecomp]
  have hcard : (A_net.card : ℝ) ≤ N_net := hnet_bd A_net hA_mem hA_sep
  have h8pow : (8 * r) ^ (2 * ((d : ℝ) - p)) ≤ (8 : ℝ) ^ (2 * (d : ℝ)) * r ^ (2 * ((d : ℝ) - p)) := by
    rw [Real.mul_rpow (by norm_num) hr_pos.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
  have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
  have hCpou_nn : 0 ≤ C_pou := by linarith
  have hCrad_nn : 0 ≤ C_rad := by linarith
  calc |∑ a ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ζ a x * η a y * H x y)|
      ≤ ∑ a ∈ A_net, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ζ a x * η a y * H x y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A_net, (((2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
          (M_H * (8 : ℝ) ^ (2 * m))) * (8 * r) ^ (2 * ((d : ℝ) - p))) := Finset.sum_le_sum heach
    _ = (A_net.card : ℝ) * (((2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
          (M_H * (8 : ℝ) ^ (2 * m))) * (8 * r) ^ (2 * ((d : ℝ) - p))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N_net * (((2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
          (M_H * (8 : ℝ) ^ (2 * m))) * ((8 : ℝ) ^ (2 * (d : ℝ)) * r ^ (2 * ((d : ℝ) - p)))) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left h8pow (by positivity)) (by positivity) hN_net
    _ = C_sh * C₁ * C₂ * M_H * N_net * r ^ (2 * ((d : ℝ) - p)) := by ring


end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
