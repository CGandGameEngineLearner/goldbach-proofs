import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv (exists_smooth_step)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel

/-! ### Section 1: Microscopic Half-Open Boxes as PolyRegions -/

/-- Half-open microscopic cube `∏ i, [z0_i, z0_i + W)` in `Ed d`. -/
def boxSet (d : ℕ) (z0 : Ed d) (W : ℝ) : Set (Ed d) :=
  {u : Ed d | ∀ i : Fin d, z0.ofLp i ≤ u.ofLp i ∧ u.ofLp i < z0.ofLp i + W}

/-- Center of `boxSet d z0 W`. -/
def boxCenter (d : ℕ) (z0 : Ed d) (W : ℝ) : Ed d :=
  WithLp.toLp 2 fun i : Fin d => z0.ofLp i + W / 2

/-- Outward unit face normals of a coordinate cube in `Ed d` (`2 * d` faces). -/
def boxNormals (d : ℕ) (k : Fin (2 * d)) : Ed d :=
  if h : k.1 < d then -EuclideanSpace.single ⟨k.1, h⟩ (1 : ℝ)
  else EuclideanSpace.single ⟨k.1 - d, by omega⟩ (1 : ℝ)

/-- Face offsets for `boxSet d z0 W`. -/
def boxOffsets (d : ℕ) (z0 : Ed d) (W : ℝ) (k : Fin (2 * d)) : ℝ :=
  if h : k.1 < d then -(z0.ofLp ⟨k.1, h⟩)
  else z0.ofLp ⟨k.1 - d, by omega⟩ + W

/-- Lower faces (`k < d`) are closed (`≤`), upper faces (`d ≤ k`) are open (`<`). -/
def boxClosed (d : ℕ) (k : Fin (2 * d)) : Bool :=
  decide (k.1 < d)

lemma norm_boxNormals (d : ℕ) (k : Fin (2 * d)) : ‖boxNormals d k‖ = 1 := by
  unfold boxNormals
  split_ifs with h
  · rw [norm_neg, PiLp.norm_single, norm_one]
  · rw [PiLp.norm_single, norm_one]

lemma boxSet_eq_polyRegion (d : ℕ) (z0 : Ed d) (W : ℝ) :
    boxSet d z0 W = PolyRegion d (2 * d) (boxNormals d) (boxOffsets d z0 W) (boxClosed d) := by
  ext u
  simp only [boxSet, PolyRegion, Set.mem_ofPred_eq]
  have hinner_single : ∀ (i : Fin d), inner ℝ (EuclideanSpace.single i (1 : ℝ)) u = u.ofLp i := by
    intro i
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  constructor
  · intro hu k
    unfold boxNormals boxOffsets boxClosed
    by_cases hk : k.1 < d
    · simp only [hk, ↓reduceDIte, decide_true, ↓reduceIte, inner_neg_left, hinner_single]
      linarith [(hu ⟨k.1, hk⟩).1]
    · simp only [hk, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, hinner_single]
      exact (hu ⟨k.1 - d, by omega⟩).2
  · intro hu i
    have hlo := hu ⟨i.1, by omega⟩
    have hhi := hu ⟨i.1 + d, by omega⟩
    unfold boxNormals boxOffsets boxClosed at hlo hhi
    simp only [i.2, ↓reduceDIte, decide_true, ↓reduceIte, inner_neg_left, hinner_single] at hlo
    have hnot : ¬ (i.1 + d < d) := by omega
    simp only [hnot, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, hinner_single] at hhi
    have hfin : (⟨i.1 + d - d, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
    rw [hfin] at hhi
    exact ⟨by linarith, hhi⟩

lemma measurableSet_boxSet (d : ℕ) (z0 : Ed d) (W : ℝ) : MeasurableSet (boxSet d z0 W) := by
  rw [boxSet_eq_polyRegion]; exact measurableSet_polyRegion d (2 * d) _ _ _

lemma boxSet_subset_closedBall (d : ℕ) (z0 : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    boxSet d z0 W ⊆ Metric.closedBall (boxCenter d z0 W) ((d : ℝ) * W) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖u - boxCenter d z0 W‖ ^ 2 ≤ ((d : ℝ) * W) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(u - boxCenter d z0 W).ofLp i‖ ^ 2 ≤ (W / 2) ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_abs]
      have hcoord : (u - boxCenter d z0 W).ofLp i = u.ofLp i - (z0.ofLp i + W / 2) := rfl
      rw [hcoord]
      have h1 := (hu i).1
      have h2 := (hu i).2
      have habs : |u.ofLp i - (z0.ofLp i + W / 2)| ≤ W / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (u.ofLp i - (z0.ofLp i + W / 2))]
    calc ∑ i : Fin d, ‖(u - boxCenter d z0 W).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, (W / 2) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * (W / 2) ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * W ^ 2 := by
          have hdle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos d with rfl | hdpos
            · simp
            · have : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
              nlinarith
          nlinarith [sq_nonneg W]
      _ = ((d : ℝ) * W) ^ 2 := by ring
  nlinarith [norm_nonneg (u - boxCenter d z0 W), mul_nonneg (Nat.cast_nonneg d) hW]

lemma norm_boxCenter_le (d : ℕ) (z0 : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    ‖boxCenter d z0 W‖ ≤ ‖z0‖ + (d : ℝ) * W := by
  have hdiff : ‖boxCenter d z0 W - z0‖ ≤ (d : ℝ) * W := by
    have hsq : ‖boxCenter d z0 W - z0‖ ^ 2 ≤ ((d : ℝ) * W) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin d, ‖(boxCenter d z0 W - z0).ofLp i‖ ^ 2 = (W / 2) ^ 2 := fun i => by
        rw [Real.norm_eq_abs, sq_abs]
        have hc : (boxCenter d z0 W - z0).ofLp i = W / 2 := by
          change (z0.ofLp i + W / 2) - z0.ofLp i = W / 2; ring
        rw [hc]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp
        · have : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
          nlinarith
      nlinarith [sq_nonneg W]
    nlinarith [norm_nonneg (boxCenter d z0 W - z0), mul_nonneg (Nat.cast_nonneg d) hW]
  have htri : ‖boxCenter d z0 W‖ ≤ ‖boxCenter d z0 W - z0‖ + ‖z0‖ := by
    simpa [sub_add_cancel] using norm_add_le (boxCenter d z0 W - z0) z0
  linarith

lemma volume_boxSet_ennreal (d : ℕ) (z0 : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    volume (boxSet d z0 W) = ENNReal.ofReal (W ^ d) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun i => Ico (z0.ofLp i) (z0.ofLp i + W)
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hpre : (WithLp.ofLp : Ed d → (Fin d → ℝ)) ⁻¹' Q = boxSet d z0 W := by
    ext u; simp [Q, boxSet]
  rw [← hpre, hmp.measure_preimage hQm.nullMeasurableSet]
  rw [volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hW]

lemma volume_boxSet (d : ℕ) (z0 : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    (volume (boxSet d z0 W)).toReal = W ^ d := by
  rw [volume_boxSet_ennreal d z0 hW, ENNReal.toReal_ofReal (pow_nonneg hW d)]

lemma volume_closedBall_ed_le (d : ℕ) (z0 : Ed d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall z0 r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun i => Icc (z0.ofLp i - r) (z0.ofLp i + r)
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsub : Metric.closedBall z0 r ⊆ (WithLp.ofLp : Ed d → (Fin d → ℝ)) ⁻¹' Q := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    simp only [Set.mem_preimage, Q, Set.mem_univ_pi, Set.mem_Icc]
    intro i
    have hci : |u.ofLp i - z0.ofLp i| ≤ ‖u - z0‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - z0) i
    have hle := hci.trans hu
    exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
  calc volume (Metric.closedBall z0 r)
      ≤ volume ((WithLp.ofLp : Ed d → (Fin d → ℝ)) ⁻¹' Q) := measure_mono hsub
    _ = volume Q := hmp.measure_preimage hQm.nullMeasurableSet
    _ = ∏ i : Fin d, ENNReal.ofReal ((z0.ofLp i + r) - (z0.ofLp i - r)) := by
          rw [volume_pi_pi]; simp [Real.volume_Icc]
    _ = ENNReal.ofReal ((2 * r) ^ d) := by
          simp_rw [show ∀ i : Fin d, (z0.ofLp i + r) - (z0.ofLp i - r) = 2 * r by intro _; ring]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith)]

lemma boxSet_count_bound (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C13_box > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (z0 : Ed d) (W : ℝ),
        1 ≤ W → (d : ℝ) * W ≤ R_max → ‖boxCenter d z0 W‖ + 6 * ((d : ℝ) * W) ≤ R_dom →
        |eucSigned d M pts ρ (boxSet d z0 W) (fun _ => 1)| ≤
          C13_box * W ^ (d - 1) * Real.log (2 * W) := by
  obtain ⟨C13', hC13'_pos, hC13'⟩ := polyRegion_count_bound d hd (2 * d) hc_sep hρ hC12
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨C13' * (d : ℝ) ^ (d - 1) * (1 + Real.log (d : ℝ) / Real.log 2), by positivity,
    fun M pts hsep R_dom R_max hR_max hC z0 W hW1 hdW hdom => ?_⟩
  rw [boxSet_eq_polyRegion]
  have hdW1 : 1 ≤ (d : ℝ) * W := by nlinarith
  have hsub : PolyRegion d (2 * d) (boxNormals d) (boxOffsets d z0 W) (boxClosed d) ⊆
      Metric.closedBall (boxCenter d z0 W) ((d : ℝ) * W) := by
    rw [← boxSet_eq_polyRegion]; exact boxSet_subset_closedBall d z0 (by linarith)
  have hbd := hC13' M pts hsep R_dom R_max hR_max hC (boxNormals d) (norm_boxNormals d)
    (boxOffsets d z0 W) (boxClosed d) (boxCenter d z0 W) ((d : ℝ) * W) hdW1 hdW hdom hsub
  have hlog_le : Real.log (2 * ((d : ℝ) * W)) ≤
      (1 + Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2W_ge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
    have hsplit : Real.log (2 * ((d : ℝ) * W)) = Real.log (d : ℝ) + Real.log (2 * W) := by
      rw [show 2 * ((d : ℝ) * W) = (d : ℝ) * (2 * W) by ring, Real.log_mul hd_pos.ne' (by linarith)]
    have hterm : Real.log (d : ℝ) ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2W_ge (Real.log_nonneg hd_ge1)
    linarith
  calc |eucSigned d M pts ρ _ (fun _ => 1)|
      ≤ C13' * ((d : ℝ) * W) ^ (d - 1) * Real.log (2 * ((d : ℝ) * W)) := hbd
    _ ≤ C13' * ((d : ℝ) ^ (d - 1) * W ^ (d - 1)) *
          ((1 + Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = C13' * (d : ℝ) ^ (d - 1) * (1 + Real.log (d : ℝ) / Real.log 2) *
          W ^ (d - 1) * Real.log (2 * W) := by ring

/-! ### Section 2: Mixed Derivatives, Smooth Radial Cutoffs, and Unified Gaussian-Decay Bivariate Bounds -/

lemma norm_iteratedFDeriv_iteratedFDeriv_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : E → F} (hf : ContDiff ℝ m f)
    {i j : ℕ} (hi : i ≤ 2) (hij : i + j ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ j f) x‖ ≤ ‖iteratedFDeriv ℝ (i + j) f x‖ := by
  have h1_apply : ∀ (n : ℕ) (z v : E) (w : Fin n → E),
      fderiv ℝ (iteratedFDeriv ℝ n f) z v w = iteratedFDeriv ℝ (n + 1) f z (Fin.cons v w) := fun n z v w => by
    have h := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := n) (f := f) (x := z) (m := Fin.cons v w)
    simpa [Fin.cons_zero, Fin.tail_cons] using h.symm
  interval_cases i
  · rw [norm_iteratedFDeriv_zero, zero_add]
  · rw [norm_iteratedFDeriv_one, show 1 + j = j + 1 by omega]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
    let u : Fin (j + 1) → E := Fin.cons v w
    rw [h1_apply j x v w]
    calc ‖iteratedFDeriv ℝ (j + 1) f x u‖
        ≤ ‖iteratedFDeriv ℝ (j + 1) f x‖ * ∏ a : Fin (j + 1), ‖u a‖ :=
          ContinuousMultilinearMap.le_opNorm _ u
      _ = ‖iteratedFDeriv ℝ (j + 1) f x‖ * ‖v‖ * ∏ a : Fin j, ‖w a‖ := by
          have hp : (∏ a : Fin (j + 1), ‖u a‖) = ‖v‖ * ∏ a : Fin j, ‖w a‖ := by
            rw [Fin.prod_univ_succ]; rfl
          rw [hp, mul_assoc]
  · rw [show 2 + j = j + 2 by omega]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
    rw [iteratedFDeriv_two_apply]
    let u1 : Fin (j + 1) → E := Fin.cons (v 1) w
    let u2 : Fin (j + 2) → E := Fin.cons (v 0) u1
    have hfun_eq : (fun z => fderiv ℝ (iteratedFDeriv ℝ j f) z (v 1) w) =
        fun z => iteratedFDeriv ℝ (j + 1) f z u1 := funext fun z => h1_apply j z (v 1) w
    have hcd_j : ContDiff ℝ 2 (iteratedFDeriv ℝ j f) :=
      hf.iteratedFDeriv_right (by
        change (((2 + j : ℕ) : WithTop ℕ∞) ≤ ((m : ℕ) : WithTop ℕ∞)); exact_mod_cast hij)
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x :=
      (hcd_j.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by simp) x
    have hcd_j1 : ContDiff ℝ 1 (iteratedFDeriv ℝ (j + 1) f) :=
      hf.iteratedFDeriv_right (by
        change (((1 + (j + 1) : ℕ) : WithTop ℕ∞) ≤ ((m : ℕ) : WithTop ℕ∞)); exact_mod_cast (by omega : 1 + (j + 1) ≤ m))
    have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) x :=
      hcd_j1.differentiable (by simp) x
    have hLHS := (hd1.hasFDerivAt.clm_apply (hasFDerivAt_const (v 1) x)).continuousMultilinearMap_apply
      (fun a => hasFDerivAt_const (w a) x)
    have hRHS := hd2.hasFDerivAt.continuousMultilinearMap_apply (fun a => hasFDerivAt_const (u1 a) x)
    rw [hfun_eq] at hLHS
    have hEq_val : fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ j f)) x (v 0) (v 1) w =
        iteratedFDeriv ℝ (j + 2) f x u2 := by
      have h := congrArg (fun L : E →L[ℝ] F => L (v 0)) (hLHS.unique hRHS)
      simpa [u2, h1_apply (j + 1) x (v 0) u1] using h
    rw [hEq_val]
    calc ‖iteratedFDeriv ℝ (j + 2) f x u2‖
        ≤ ‖iteratedFDeriv ℝ (j + 2) f x‖ * ∏ a : Fin (j + 2), ‖u2 a‖ :=
          ContinuousMultilinearMap.le_opNorm _ u2
      _ = ‖iteratedFDeriv ℝ (j + 2) f x‖ * (∏ a : Fin 2, ‖v a‖) * ∏ a : Fin j, ‖w a‖ := by
          have hp : (∏ a : Fin (j + 2), ‖u2 a‖) = (∏ a : Fin 2, ‖v a‖) * ∏ a : Fin j, ‖w a‖ := by
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_two, mul_assoc]; rfl
          rw [hp, mul_assoc]

/-- Mixed derivative norm is bounded by the joint `C^4` `iteratedFDeriv` norm on `E × E`. -/
lemma norm_mixed_le_norm_uncurry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E → ℝ} (hg : ContDiff ℝ 4 (Function.uncurry g))
    {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (x y : E) :
    ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
      ‖iteratedFDeriv ℝ (i + j) (Function.uncurry g) (x, y)‖ := by
  have hy_eq : ∀ x' : E, iteratedFDeriv ℝ j (g x') y =
      (iteratedFDeriv ℝ j (Function.uncurry g) (x', y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ E E) := fun x' => by
    have hfun : g x' = (fun z : E × E => Function.uncurry g (z + (x', 0))) ∘
        ContinuousLinearMap.inr ℝ E E := by funext y'; simp [Function.uncurry]
    have hshift : ContDiff ℝ 4 (fun z : E × E => Function.uncurry g (z + (x', 0))) :=
      hg.comp (contDiff_id.add contDiff_const)
    rw [hfun, (ContinuousLinearMap.inr ℝ E E).iteratedFDeriv_comp_right hshift y
      (by change ((j : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (by omega : j ≤ 4)),
      iteratedFDeriv_comp_add_right]
    simp
  let L_inr : ContinuousMultilinearMap ℝ (fun _ : Fin j => E × E) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => ContinuousLinearMap.inr ℝ E E)
  have hL_inr_norm : ‖L_inr‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
    rw [one_mul]
    refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ E E)).trans ?_
    have h1 : ‖ContinuousLinearMap.inr ℝ E E‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    have hprod1 : ∏ _a : Fin j, ‖ContinuousLinearMap.inr ℝ E E‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) h1
    calc ‖M‖ * ∏ _a : Fin j, ‖ContinuousLinearMap.inr ℝ E E‖
        ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left hprod1 (norm_nonneg M)
      _ = ‖M‖ := mul_one _
  have hcd_j : ContDiff ℝ 2 (iteratedFDeriv ℝ j (Function.uncurry g)) :=
    hg.iteratedFDeriv_right (by
      change (((2 + j : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞))
      exact_mod_cast (by omega : 2 + j ≤ 4))
  have hfun : (fun x' : E => iteratedFDeriv ℝ j (g x') y) =
      L_inr ∘ ((fun z : E × E => iteratedFDeriv ℝ j (Function.uncurry g) (z + (0, y))) ∘
        ContinuousLinearMap.inl ℝ E E) := by
    funext x'; simp [L_inr, hy_eq x']
  have hshift_j : ContDiff ℝ 2 (fun z : E × E => iteratedFDeriv ℝ j (Function.uncurry g) (z + (0, y))) :=
    hcd_j.comp (contDiff_id.add contDiff_const)
  have hinner_cd : ContDiff ℝ 2
      ((fun z : E × E => iteratedFDeriv ℝ j (Function.uncurry g) (z + (0, y))) ∘
        ContinuousLinearMap.inl ℝ E E) :=
    hshift_j.comp (ContinuousLinearMap.inl ℝ E E).contDiff
  have hi2 : ((i : ℕ∞) : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by
    change ((i : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞); exact_mod_cast hi
  rw [hfun, L_inr.iteratedFDeriv_comp_left hinner_cd.contDiffAt hi2]
  have hstep1 : ‖L_inr.compContinuousMultilinearMap
      (iteratedFDeriv ℝ i ((fun z : E × E => iteratedFDeriv ℝ j (Function.uncurry g) (z + (0, y))) ∘
        ContinuousLinearMap.inl ℝ E E) x)‖ ≤
      ‖iteratedFDeriv ℝ i ((fun z : E × E => iteratedFDeriv ℝ j (Function.uncurry g) (z + (0, y))) ∘
        ContinuousLinearMap.inl ℝ E E) x‖ := by
    calc ‖L_inr.compContinuousMultilinearMap _‖
        ≤ ‖L_inr‖ * ‖iteratedFDeriv ℝ i _ x‖ := L_inr.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ i _ x‖ := mul_le_mul_of_nonneg_right hL_inr_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ i _ x‖ := one_mul _
  refine hstep1.trans ?_
  rw [(ContinuousLinearMap.inl ℝ E E).iteratedFDeriv_comp_right hshift_j x hi2,
    iteratedFDeriv_comp_add_right]
  have hinl_norm : ‖ContinuousLinearMap.inl ℝ E E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  have hprod1 : ∏ _a : Fin i, ‖ContinuousLinearMap.inl ℝ E E‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hinl_norm
  have hxy : ContinuousLinearMap.inl ℝ E E x + (0, y) = (x, y) := by simp
  rw [hxy]
  have hstep2 := (iteratedFDeriv ℝ i (iteratedFDeriv ℝ j (Function.uncurry g)) (x, y)).norm_compContinuousLinearMap_le
    (fun _ => ContinuousLinearMap.inl ℝ E E)
  calc ‖(iteratedFDeriv ℝ i (iteratedFDeriv ℝ j (Function.uncurry g)) (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E E)‖
      ≤ ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ j (Function.uncurry g)) (x, y)‖ *
          ∏ _a : Fin i, ‖ContinuousLinearMap.inl ℝ E E‖ := hstep2
    _ ≤ ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ j (Function.uncurry g)) (x, y)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod1 (norm_nonneg _)
    _ ≤ ‖iteratedFDeriv ℝ (i + j) (Function.uncurry g) (x, y)‖ := by
        rw [mul_one]; exact norm_iteratedFDeriv_iteratedFDeriv_le (m := 4) hg hi (by omega) (x, y)

/-- Difference CLM `(x, y) ↦ x - y` on `E × E` has operator norm `≤ 2`. -/
def subCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E) →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E

lemma norm_subCLM_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖subCLM E‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
  change ‖p.1 - p.2‖ ≤ 2 * ‖p‖
  have h1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have h2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  linarith [norm_sub_le p.1 p.2]

lemma norm_iteratedFDeriv_sub_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → ℝ} (hf : ContDiff ℝ m f) {k : ℕ} (hk : k ≤ m) (x y : E) :
    ‖iteratedFDeriv ℝ k (Function.uncurry (fun x' y' : E => f (x' - y'))) (x, y)‖ ≤
      (2 : ℝ) ^ k * ‖iteratedFDeriv ℝ k f (x - y)‖ := by
  have hfun : Function.uncurry (fun x' y' : E => f (x' - y')) = f ∘ subCLM E := rfl
  rw [hfun, (subCLM E).iteratedFDeriv_comp_right hf (x, y) (by exact_mod_cast hk)]
  have h1 := (iteratedFDeriv ℝ k f (subCLM E (x, y))).norm_compContinuousLinearMap_le (fun _ => subCLM E)
  have hprod : ∏ _a : Fin k, ‖subCLM E‖ ≤ (2 : ℝ) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_subCLM_le E) k
  calc ‖(iteratedFDeriv ℝ k f (subCLM E (x, y))).compContinuousLinearMap (fun _ => subCLM E)‖
      ≤ ‖iteratedFDeriv ℝ k f (x - y)‖ * ∏ _a : Fin k, ‖subCLM E‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ k f (x - y)‖ * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = (2 : ℝ) ^ k * ‖iteratedFDeriv ℝ k f (x - y)‖ := mul_comm _ _

/-- Pointwise `C^4` product derivative bound at a single point `x`. -/
lemma norm_iteratedFDeriv_mul_scale4_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) (x : E)
    (hf_bd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k f x‖ ≤ A * s ^ (-(k : ℤ)))
    (hg_bd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k g x‖ ≤ B * s ^ (-(k : ℤ)))
    {k : ℕ} (hk : k ≤ 4) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ 16 * A * B * s ^ (-(k : ℤ)) := by
  have hk4 : ((k : ℕ∞) : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by
    change ((k : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast hk
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := k) hk4).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
        (k.choose i : ℝ) * (A * B * s ^ (-(k : ℤ))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : s ^ (-(i : ℤ)) * s ^ (-((k - i : ℕ) : ℤ)) = s ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hs.ne']; congr 1; omega
    have hmul : ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤ A * B * s ^ (-(k : ℤ)) := by
      calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
          ≤ (A * s ^ (-(i : ℤ))) * (B * s ^ (-((k - i : ℕ) : ℤ))) :=
            mul_le_mul (hf_bd i (by omega)) (hg_bd (k - i) (by omega))
              (norm_nonneg _) (mul_nonneg hA (zpow_nonneg hs.le _))
        _ = A * B * (s ^ (-(i : ℤ)) * s ^ (-((k - i : ℕ) : ℤ))) := by ring
        _ = A * B * s ^ (-(k : ℤ)) := by rw [hpow]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) from by
    exact_mod_cast Nat.sum_range_choose k]
  have h2k : (2 ^ k : ℝ) ≤ 16 := by
    have : (2 ^ k : ℝ) ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
    linarith
  calc (2 ^ k : ℝ) * (A * B * s ^ (-(k : ℤ)))
      ≤ 16 * (A * B * s ^ (-(k : ℤ))) :=
        mul_le_mul_of_nonneg_right h2k (mul_nonneg (mul_nonneg hA hB) (zpow_nonneg hs.le _))
    _ = 16 * A * B * s ^ (-(k : ℤ)) := by ring

/-- Smooth radial cutoff on `Ed d`: equal to `1` on `‖v‖ ≤ r` and `0` on `2 * r ≤ ‖v‖`. -/
def radCutEd {d : ℕ} (r : ℝ) (v : Ed d) : ℝ :=
  1 - Real.smoothTransition ((‖v‖ ^ 2 - r ^ 2) / (3 * r ^ 2))

lemma radCutEd_contDiff {d : ℕ} (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radCutEd (d := d) r) := by
  have hfun : radCutEd (d := d) r =
      fun v => 1 - Real.smoothTransition ((inner ℝ v v - r ^ 2) / (3 * r ^ 2)) := by
    funext v; simp only [radCutEd, real_inner_self_eq_norm_sq]
  rw [hfun]
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun v : Ed d => (inner ℝ v v - r ^ 2) / (3 * r ^ 2)) :=
    ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const _
  exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hq)

lemma radCutEd_eq_one {d : ℕ} {r : ℝ} (hr : 0 < r) {v : Ed d} (hv : ‖v‖ ≤ r) :
    radCutEd r v = 1 := by
  unfold radCutEd
  have hle : (‖v‖ ^ 2 - r ^ 2) / (3 * r ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg v]) (by positivity)
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma radCutEd_eq_zero {d : ℕ} {r : ℝ} (hr : 0 < r) {v : Ed d} (hv : 2 * r ≤ ‖v‖) :
    radCutEd r v = 0 := by
  unfold radCutEd
  have hge : 1 ≤ (‖v‖ ^ 2 - r ^ 2) / (3 * r ^ 2) := by
    rw [le_div_iff₀ (by positivity : 0 < 3 * r ^ 2)]
    nlinarith [norm_nonneg v]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

lemma radCutEd_bounds {d : ℕ} (r : ℝ) (v : Ed d) :
    0 ≤ radCutEd r v ∧ radCutEd r v ≤ 1 := by
  unfold radCutEd
  exact ⟨by linarith [Real.smoothTransition.le_one ((‖v‖ ^ 2 - r ^ 2) / (3 * r ^ 2))],
    by linarith [Real.smoothTransition.nonneg ((‖v‖ ^ 2 - r ^ 2) / (3 * r ^ 2))]⟩

lemma radCutEd_iteratedFDeriv_bound (d : ℕ) :
    ∃ C_cut > 0, ∀ {r : ℝ}, 0 < r → ∀ k ≤ 4, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ k (radCutEd (d := d) r) v‖ ≤ C_cut * r ^ (-(k : ℤ)) := by
  have hbase : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Ed d, ‖iteratedFDeriv ℝ k (radCutEd (d := d) 1) w‖ ≤ M := by
    intro k
    have hcont : Continuous (iteratedFDeriv ℝ k (radCutEd (d := d) 1)) :=
      ((radCutEd_contDiff (d := d) 1).of_le (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_iteratedFDeriv le_rfl
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Ed d) 3).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M0 1, by positivity, fun w => ?_⟩
    by_cases hw : ‖w‖ ≤ 3
    · exact (hM0 w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).trans (le_max_left _ _)
    · push Not at hw
      have hev : radCutEd (d := d) 1 =ᶠ[𝓝 w] 0 := by
        have hopen : IsOpen {z : Ed d | 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by show 2 < ‖w‖; linarith)] with z hz
        exact radCutEd_eq_zero zero_lt_one (by linarith [show (2 : ℝ) < ‖z‖ from hz])
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]
      positivity
  choose Mk _ hMk using hbase
  let C_cut : ℝ := max 1 (max (Mk 0) (max (Mk 1) (max (Mk 2) (max (Mk 3) (Mk 4)))))
  refine ⟨C_cut, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {r} hr k hk v => ?_⟩
  have hscale : radCutEd (d := d) r = (radCutEd (d := d) 1) ∘ (r⁻¹ • ContinuousLinearMap.id ℝ (Ed d)) := by
    funext w
    simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      radCutEd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    congr 2; field_simp [hr.ne']
  have hcd4 : ContDiff ℝ (4 : ℕ) (radCutEd (d := d) 1) :=
    (radCutEd_contDiff (d := d) 1).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [hscale, (r⁻¹ • ContinuousLinearMap.id ℝ (Ed d)).iteratedFDeriv_comp_right hcd4 v (by exact_mod_cast hk)]
  have h1 := (iteratedFDeriv ℝ k (radCutEd (d := d) 1) (r⁻¹ • v)).norm_compContinuousLinearMap_le
    (fun _ => r⁻¹ • ContinuousLinearMap.id ℝ (Ed d))
  have hnorm_smul : ‖r⁻¹ • ContinuousLinearMap.id ℝ (Ed d)‖ ≤ r⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hid : ‖ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [inv_pos.mpr hr]
  have hprod : ∏ _a : Fin k, ‖r⁻¹ • ContinuousLinearMap.id ℝ (Ed d)‖ ≤ r ^ (-(k : ℤ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_smul k
  have hMk_le : Mk k ≤ C_cut := by interval_cases k <;> simp [C_cut]
  calc ‖(iteratedFDeriv ℝ k (radCutEd (d := d) 1) ((r⁻¹ • ContinuousLinearMap.id ℝ (Ed d)) v)).compContinuousLinearMap _‖
      ≤ ‖iteratedFDeriv ℝ k (radCutEd (d := d) 1) (r⁻¹ • v)‖ *
          ∏ _a : Fin k, ‖r⁻¹ • ContinuousLinearMap.id ℝ (Ed d)‖ := h1
    _ ≤ C_cut * r ^ (-(k : ℤ)) :=
        mul_le_mul ((hMk k (r⁻¹ • v)).trans hMk_le) hprod
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

/-! ### Linearity and Congruence Helpers for `bivSignedOffDiag` -/

lemma volume_restrict_singleton_zero {d : ℕ} (hd : 1 ≤ d) (S : Set (Ed d)) (a : Ed d) :
    (volume.restrict S) ({a} : Set (Ed d)) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact le_antisymm ((Measure.restrict_apply_le S {a}).trans (measure_singleton a).le) bot_le

lemma bivSignedOffDiag_congr {d M : ℕ} (hd : 1 ≤ d) {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {g₁ g₂ : Ed d → Ed d → ℝ} (hS : MeasurableSet S)
    (h12 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g₁ x y = g₂ x y)
    (hinj : ∀ p q : Fin M, pts p ∈ S → pts q ∈ S → p ≠ q → pts p ≠ pts q) :
    bivSignedOffDiag d M pts ρ S g₁ = bivSignedOffDiag d M pts ρ S g₂ := by
  let _ := Classical.decPred (fun p : Fin M => pts p ∈ S)
  have hae_eq : ∀ x ∈ S, (fun y => g₁ x y) =ᵐ[volume.restrict S] (fun y => g₂ x y) := fun x hx => by
    have hcompl : ∀ᵐ y ∂(volume.restrict S), y ∈ ({x} : Set (Ed d))ᶜ :=
      compl_mem_ae_iff.mpr (volume_restrict_singleton_zero hd S x)
    filter_upwards [ae_restrict_mem hS, hcompl] with y hy hne
    exact h12 x hx y hy (Ne.symm hne)
  have hae_eq_left : ∀ y ∈ S, (fun x => g₁ x y) =ᵐ[volume.restrict S] (fun x => g₂ x y) := fun y hy => by
    have hcompl : ∀ᵐ x ∂(volume.restrict S), x ∈ ({y} : Set (Ed d))ᶜ :=
      compl_mem_ae_iff.mpr (volume_restrict_singleton_zero hd S y)
    filter_upwards [ae_restrict_mem hS, hcompl] with x hx hne
    exact h12 x hx y hy hne
  unfold bivSignedOffDiag
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
        split_ifs with hpq
        · rfl
        · exact h12 _ (Finset.mem_filter.mp hp).2 _ (Finset.mem_filter.mp hq).2
            (hinj p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq)
      · congr 1
        refine Finset.sum_congr rfl fun p hp =>
          integral_congr_ae (hae_eq _ (Finset.mem_filter.mp hp).2)
    · congr 1
      refine Finset.sum_congr rfl fun q hq =>
        integral_congr_ae (hae_eq_left _ (Finset.mem_filter.mp hq).2)
  · congr 1
    refine setIntegral_congr_fun hS fun x hx => integral_congr_ae (hae_eq x hx)

lemma bivSignedOffDiag_add {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {g₁ g₂ : Ed d → Ed d → ℝ}
    (h1y : ∀ x ∈ S, IntegrableOn (g₁ x) S volume)
    (h2y : ∀ x ∈ S, IntegrableOn (g₂ x) S volume)
    (h1x : ∀ y ∈ S, IntegrableOn (fun x => g₁ x y) S volume)
    (h2x : ∀ y ∈ S, IntegrableOn (fun x => g₂ x y) S volume)
    (h1d : IntegrableOn (fun x => ∫ y in S, g₁ x y) S volume)
    (h2d : IntegrableOn (fun x => ∫ y in S, g₂ x y) S volume)
    (hS : MeasurableSet S) :
    bivSignedOffDiag d M pts ρ S (fun x y => g₁ x y + g₂ x y) =
      bivSignedOffDiag d M pts ρ S g₁ + bivSignedOffDiag d M pts ρ S g₂ := by
  let _ := Classical.decPred (fun p : Fin M => pts p ∈ S)
  unfold bivSignedOffDiag
  have hsum_pts : (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
      ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S),
        if p = q then (0 : ℝ) else g₁ (pts p) (pts q) + g₂ (pts p) (pts q)) =
      (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
        ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S),
          if p = q then (0 : ℝ) else g₁ (pts p) (pts q)) +
      (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
        ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S),
          if p = q then (0 : ℝ) else g₂ (pts p) (pts q)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  have hsum_y : (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
      ∫ y in S, (g₁ (pts p) y + g₂ (pts p) y)) =
      (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S), ∫ y in S, g₁ (pts p) y) +
      (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S), ∫ y in S, g₂ (pts p) y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp =>
      integral_add (h1y _ (Finset.mem_filter.mp hp).2) (h2y _ (Finset.mem_filter.mp hp).2)
  have hsum_x : (∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S),
      ∫ x in S, (g₁ x (pts q) + g₂ x (pts q))) =
      (∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S), ∫ x in S, g₁ x (pts q)) +
      (∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S), ∫ x in S, g₂ x (pts q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq =>
      integral_add (h1x _ (Finset.mem_filter.mp hq).2) (h2x _ (Finset.mem_filter.mp hq).2)
  have hdbl : (∫ x in S, ∫ y in S, (g₁ x y + g₂ x y)) =
      (∫ x in S, ∫ y in S, g₁ x y) + (∫ x in S, ∫ y in S, g₂ x y) := by
    have hcongr : ∫ x in S, ∫ y in S, (g₁ x y + g₂ x y) =
        ∫ x in S, ((∫ y in S, g₁ x y) + (∫ y in S, g₂ x y)) :=
      setIntegral_congr_fun hS fun x hx => integral_add (h1y x hx) (h2y x hx)
    rw [hcongr, integral_add h1d h2d]
  rw [hsum_pts, hsum_y, hsum_x, hdbl]; ring

lemma bivSignedOffDiag_sub {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {g₁ g₂ : Ed d → Ed d → ℝ}
    (h1y : ∀ x ∈ S, IntegrableOn (g₁ x) S volume)
    (h2y : ∀ x ∈ S, IntegrableOn (g₂ x) S volume)
    (h1x : ∀ y ∈ S, IntegrableOn (fun x => g₁ x y) S volume)
    (h2x : ∀ y ∈ S, IntegrableOn (fun x => g₂ x y) S volume)
    (h1d : IntegrableOn (fun x => ∫ y in S, g₁ x y) S volume)
    (h2d : IntegrableOn (fun x => ∫ y in S, g₂ x y) S volume)
    (hS : MeasurableSet S) :
    bivSignedOffDiag d M pts ρ S (fun x y => g₁ x y - g₂ x y) =
      bivSignedOffDiag d M pts ρ S g₁ - bivSignedOffDiag d M pts ρ S g₂ := by
  let _ := Classical.decPred (fun p : Fin M => pts p ∈ S)
  have hneg : ∀ (g : Ed d → Ed d → ℝ),
      bivSignedOffDiag d M pts ρ S (fun x y => -g x y) = -bivSignedOffDiag d M pts ρ S g := by
    intro g; unfold bivSignedOffDiag
    have h1 : (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
        ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S), if p = q then (0 : ℝ) else -g (pts p) (pts q)) =
        -(∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
          ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S), if p = q then (0 : ℝ) else g (pts p) (pts q)) := by
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [h1]
    simp only [integral_neg, Finset.sum_neg_distrib]; ring
  have h := bivSignedOffDiag_add (pts := pts) (ρ := ρ) (g₁ := g₁) (g₂ := fun x y => -g₂ x y)
    h1y (fun x hx => (h2y x hx).neg) h1x (fun y hy => (h2x y hy).neg)
    h1d (by simpa [integral_neg] using h2d.neg) hS
  have heq : (fun x y => g₁ x y - g₂ x y) = (fun x y => g₁ x y + -g₂ x y) := by
    funext x y; ring
  rw [heq, h, hneg]; ring

lemma bivSignedOffDiag_smul {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    (c : ℝ) (g : Ed d → Ed d → ℝ) :
    bivSignedOffDiag d M pts ρ S (fun x y => c * g x y) = c * bivSignedOffDiag d M pts ρ S g := by
  let _ := Classical.decPred (fun p : Fin M => pts p ∈ S)
  unfold bivSignedOffDiag
  have h1 : (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
      ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S), if p = q then (0 : ℝ) else c * g (pts p) (pts q)) =
      c * (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
        ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S), if p = q then (0 : ℝ) else g (pts p) (pts q)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
  rw [h1]
  simp only [integral_const_mul, ← Finset.mul_sum]; ring

lemma bivSignedOffDiag_finset_sum {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {ι : Type*} (I : Finset ι) (g : ι → Ed d → Ed d → ℝ) (hS : MeasurableSet S)
    (hy : ∀ i ∈ I, ∀ x ∈ S, IntegrableOn (g i x) S volume)
    (hx : ∀ i ∈ I, ∀ y ∈ S, IntegrableOn (fun x => g i x y) S volume)
    (hd : ∀ i ∈ I, IntegrableOn (fun x => ∫ y in S, g i x y) S volume) :
    bivSignedOffDiag d M pts ρ S (fun x y => ∑ i ∈ I, g i x y) =
      ∑ i ∈ I, bivSignedOffDiag d M pts ρ S (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [bivSignedOffDiag]
  | @insert a I ha ih =>
    have hy' : ∀ x ∈ S, IntegrableOn (fun y => ∑ i ∈ I, g i x y) S volume := fun x hxS =>
      integrable_finsetSum I fun i hi => hy i (Finset.mem_insert_of_mem hi) x hxS
    have hx' : ∀ y ∈ S, IntegrableOn (fun x => ∑ i ∈ I, g i x y) S volume := fun y hyS =>
      integrable_finsetSum I fun i hi => hx i (Finset.mem_insert_of_mem hi) y hyS
    have hd' : IntegrableOn (fun x => ∫ y in S, ∑ i ∈ I, g i x y) S volume := by
      have hsum_i : IntegrableOn (fun x => ∑ i ∈ I, ∫ y in S, g i x y) S volume :=
        integrable_finsetSum I fun i hi => hd i (Finset.mem_insert_of_mem hi)
      have hcongr : EqOn (fun x => ∫ y in S, ∑ i ∈ I, g i x y)
          (fun x => ∑ i ∈ I, ∫ y in S, g i x y) S := fun x hxS =>
        integral_finsetSum I fun i hi => hy i (Finset.mem_insert_of_mem hi) x hxS
      exact hsum_i.congr_fun hcongr.symm hS
    simp_rw [Finset.sum_insert ha]
    rw [bivSignedOffDiag_add (hy a (Finset.mem_insert_self a I)) hy'
      (hx a (Finset.mem_insert_self a I)) hx' (hd a (Finset.mem_insert_self a I)) hd' hS,
      ih (fun i hi => hy i (Finset.mem_insert_of_mem hi))
        (fun i hi => hx i (Finset.mem_insert_of_mem hi))
        (fun i hi => hd i (Finset.mem_insert_of_mem hi))]

lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X] {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) (I : Finset ι) :
    Continuous (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

/-- Elementary exponential-polynomial absorption: `u ^ p * exp (-u ^ 2 / c) ≤ C`. -/
lemma rpow_mul_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ∃ C_ep > 0, ∀ u : ℝ, 0 ≤ u → u ^ p * Real.exp (-(u ^ 2) / c) ≤ C_ep := by
  refine ⟨((p : ℝ) * c + 1) ^ p + 1, by positivity, fun u hu => ?_⟩
  have h1 : (u ^ 2 / c) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp (u ^ 2 / c) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u ^ 2 / c) (p + 1)
    have hmem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans h
  have hexp_inv : Real.exp (-(u ^ 2) / c) = (Real.exp (u ^ 2 / c))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  by_cases hu1 : u ≤ 1
  · have hexp_le1 : Real.exp (-(u ^ 2) / c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) hc.le)
    calc u ^ p * Real.exp (-(u ^ 2) / c)
        ≤ 1 ^ p * 1 := mul_le_mul (pow_le_pow_left₀ hu hu1 p) hexp_le1 (Real.exp_pos _).le (by positivity)
      _ = 1 := by simp
      _ ≤ ((p : ℝ) * c + 1) ^ p + 1 := by linarith [pow_nonneg (by positivity : 0 ≤ (p : ℝ) * c + 1) p]
  · push Not at hu1
    have hup : u ^ p ≤ u ^ (2 * p) := pow_le_pow_right₀ hu1.le (by omega)
    have hfac : (Nat.factorial p : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
    have hge : u ^ (2 * p) / (c ^ p * (p : ℝ) ^ p) ≤ Real.exp (u ^ 2 / c) := by
      calc u ^ (2 * p) / (c ^ p * (p : ℝ) ^ p)
          ≤ u ^ (2 * p) / (c ^ p * (Nat.factorial p : ℝ)) := by
            rcases Nat.eq_zero_or_pos p with rfl | hp
            · simp
            · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hfac (by positivity))
        _ = (u ^ 2 / c) ^ p / (Nat.factorial p : ℝ) := by
            rw [div_pow, div_div, ← pow_mul, mul_comm 2 p]
        _ ≤ Real.exp (u ^ 2 / c) := h1
    rw [hexp_inv]
    have hmul : u ^ p * (Real.exp (u ^ 2 / c))⁻¹ ≤ c ^ p * (p : ℝ) ^ p := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hpos : 0 < c ^ p * (p : ℝ) ^ p := by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp
        · positivity
      have h2 := (div_le_iff₀ hpos).mp hge
      calc u ^ p ≤ u ^ (2 * p) := hup
        _ ≤ Real.exp (u ^ 2 / c) * (c ^ p * (p : ℝ) ^ p) := h2
        _ = c ^ p * (p : ℝ) ^ p * Real.exp (u ^ 2 / c) := by ring
    have hcp : c ^ p * (p : ℝ) ^ p ≤ ((p : ℝ) * c + 1) ^ p := by
      rw [← mul_pow, mul_comm c (p : ℝ)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) p
    linarith

/-! ### Shared Dyadic Radial Annulus Mixed-Derivative Bounds -/

lemma radCut_core_mixed_bound {d : ℕ} {C_cut c_g T M_g : ℝ}
    (hC_cut_pos : 0 < C_cut) (hc_g : 0 < c_g) (hT_pos : 0 < T) (hMg : 0 ≤ M_g)
    (hC_cut : ∀ {r : ℝ}, 0 < r → ∀ k ≤ 4, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ k (radCutEd (d := d) r) v‖ ≤ C_cut * r ^ (-(k : ℤ)))
    {g : Ed d → Ed d → ℝ} (hg_cd : ContDiff ℝ 4 (Function.uncurry g))
    (hg_bd : ∀ k ≤ 4, ∀ x y,
      ‖iteratedFDeriv ℝ k (Function.uncurry g) (x, y)‖ ≤
        M_g * T ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2))) :
    let g0 : Ed d → Ed d → ℝ := fun x y => g x y * radCutEd (2 * T) (x - y)
    ContDiff ℝ 4 (Function.uncurry g0) ∧
    (∀ x y, 4 * T < ‖x - y‖ → g0 x y = 0) ∧
    (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
      ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g0 x') y) x‖ ≤
        (256 * C_cut * M_g) * T ^ (-(i : ℤ) - (j : ℤ))) := by
  intro g0
  have hrad_cd : ContDiff ℝ 4 (Function.uncurry fun x y : Ed d => radCutEd (2 * T) (x - y)) :=
    ((radCutEd_contDiff (2 * T)).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (subCLM (Ed d)).contDiff
  have hg0_cd : ContDiff ℝ 4 (Function.uncurry g0) := hg_cd.mul hrad_cd
  refine ⟨hg0_cd, fun x y hxy => by dsimp [g0]; rw [radCutEd_eq_zero (by positivity) (by linarith), mul_zero],
    fun i hi j hj x y => ?_⟩
  refine (norm_mixed_le_norm_uncurry hg0_cd hi hj x y).trans ?_
  have h1 := norm_iteratedFDeriv_mul_scale4_at hg_cd hrad_cd
    hMg (by positivity : 0 ≤ 16 * C_cut) hT_pos (x, y)
    (fun k hk => (hg_bd k hk x y).trans (by
      have hexp : Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact (mul_le_mul_of_nonneg_left hexp (mul_nonneg hMg (zpow_nonneg hT_pos.le _))).trans (mul_one _).le))
    (fun k hk => by
      refine (norm_iteratedFDeriv_sub_comp_le
        ((radCutEd_contDiff (2 * T)).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) hk x y).trans ?_
      have h2k : (2 : ℝ) ^ k ≤ 16 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
      have hpow : (2 * T) ^ (-(k : ℤ)) ≤ T ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hT_pos k) (pow_le_pow_left₀ hT_pos.le (by linarith) k)
      calc (2 : ℝ) ^ k * ‖iteratedFDeriv ℝ k (radCutEd (2 * T)) (x - y)‖
          ≤ 16 * (C_cut * (2 * T) ^ (-(k : ℤ))) :=
            mul_le_mul h2k (hC_cut (by positivity) k hk (x - y)) (norm_nonneg _) (by norm_num)
        _ ≤ 16 * (C_cut * T ^ (-(k : ℤ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC_cut_pos.le) (by norm_num)
        _ = (16 * C_cut) * T ^ (-(k : ℤ)) := by ring)
    (by omega : i + j ≤ 4)
  have hpow : T ^ (-((i + j : ℕ) : ℤ)) = T ^ (-(i : ℤ) - (j : ℤ)) := by congr 1; push_cast; ring
  rw [hpow] at h1
  calc ‖iteratedFDeriv ℝ (i + j) (Function.uncurry g0) (x, y)‖
      ≤ 16 * M_g * (16 * C_cut) * T ^ (-(i : ℤ) - (j : ℤ)) := h1
    _ = (256 * C_cut * M_g) * T ^ (-(i : ℤ) - (j : ℤ)) := by ring

lemma radCut_annulus_mixed_bound {d : ℕ} {C_cut c_g T M_g : ℝ}
    (hC_cut_pos : 0 < C_cut) (hc_g : 0 < c_g) (hT_pos : 0 < T) (hMg : 0 ≤ M_g)
    (hC_cut : ∀ {r : ℝ}, 0 < r → ∀ k ≤ 4, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ k (radCutEd (d := d) r) v‖ ≤ C_cut * r ^ (-(k : ℤ)))
    {g : Ed d → Ed d → ℝ} (hg_cd : ContDiff ℝ 4 (Function.uncurry g))
    (hg_bd : ∀ k ≤ 4, ∀ x y,
      ‖iteratedFDeriv ℝ k (Function.uncurry g) (x, y)‖ ≤
        M_g * T ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2)))
    (m : ℕ) :
    let tm : ℝ := (2 : ℝ) ^ (m + 1) * T
    let gm : Ed d → Ed d → ℝ := fun x y =>
      g x y * (radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y) - radCutEd tm (x - y))
    let Mg_m : ℝ := 512 * C_cut * M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * Real.exp (-((2 : ℝ) ^ (m + 1)) ^ 2 / c_g)
    ContDiff ℝ 4 (Function.uncurry gm) ∧
    (∀ x y, (‖x - y‖ < tm ∨ 4 * tm < ‖x - y‖) → gm x y = 0) ∧
    (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
      ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (gm x') y) x‖ ≤
        Mg_m * tm ^ (-(i : ℤ) - (j : ℤ))) := by
  intro tm gm Mg_m
  have htm_pos : 0 < tm := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]; linarith [one_le_pow₀ (a := (2 : ℝ)) (n := m) (by norm_num)]
  have hr1_cd : ContDiff ℝ 4 (Function.uncurry fun x y : Ed d => radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y)) :=
    ((radCutEd_contDiff ((2 : ℝ) ^ (m + 2) * T)).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (subCLM (Ed d)).contDiff
  have hr2_cd : ContDiff ℝ 4 (Function.uncurry fun x y : Ed d => radCutEd tm (x - y)) :=
    ((radCutEd_contDiff tm).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (subCLM (Ed d)).contDiff
  have hdiff_cd : ContDiff ℝ 4 (Function.uncurry fun x y : Ed d =>
      radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y) - radCutEd tm (x - y)) := hr1_cd.sub hr2_cd
  have hgm_cd : ContDiff ℝ 4 (Function.uncurry gm) := hg_cd.mul hdiff_cd
  have hsupp : ∀ x y, (‖x - y‖ < tm ∨ 4 * tm < ‖x - y‖) → gm x y = 0 := fun x y hxy => by
    dsimp only [gm]
    rcases hxy with hlo | hhi
    · rw [radCutEd_eq_one (by positivity) (by dsimp [tm] at hlo; rw [pow_succ]; linarith),
        radCutEd_eq_one htm_pos hlo.le, sub_self, mul_zero]
    · rw [radCutEd_eq_zero (by positivity) (by dsimp [tm] at hhi; rw [pow_succ]; linarith),
        radCutEd_eq_zero htm_pos (by linarith), sub_self, mul_zero]
  refine ⟨hgm_cd, hsupp, fun i hi j hj x y => ?_⟩
  refine (norm_mixed_le_norm_uncurry hgm_cd hi hj x y).trans ?_
  by_cases hlt : ‖x - y‖ < tm
  · have hev : Function.uncurry gm =ᶠ[𝓝 (x, y)] 0 := by
      have hopen : IsOpen {p : Ed d × Ed d | ‖p.1 - p.2‖ < tm} :=
        isOpen_lt (subCLM (Ed d)).continuous.norm continuous_const
      filter_upwards [hopen.mem_nhds hlt] with p hp
      exact hsupp p.1 p.2 (Or.inl hp)
    rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev (i + j), norm_zero]
    exact mul_nonneg (by positivity) (zpow_nonneg htm_pos.le _)
  · push Not at hlt
    let αm : ℝ := Real.exp (-((2 : ℝ) ^ (m + 1)) ^ 2 / c_g)
    have hexp_le : Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2)) ≤ αm := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ((2 : ℝ) ^ (m + 1) * T) ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
      rw [mul_pow] at hsq
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hc_g (by positivity)]
      nlinarith [hc_g]
    have h1 := norm_iteratedFDeriv_mul_scale4_at hg_cd hdiff_cd
      (by positivity : 0 ≤ M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * αm)
      (by positivity : 0 ≤ 32 * C_cut) htm_pos (x, y)
      (fun k hk => (hg_bd k hk x y).trans (by
        have hpow_le : T ^ (-(k : ℤ)) ≤ ((2 : ℝ) ^ (m + 1)) ^ 4 * tm ^ (-(k : ℤ)) := by
          dsimp [tm]
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, mul_inv]
          have h24 : ((2 : ℝ) ^ (m + 1)) ^ k ≤ ((2 : ℝ) ^ (m + 1)) ^ 4 :=
            pow_le_pow_right₀ (by linarith) hk
          have hinv : ((2 : ℝ) ^ (m + 1)) ^ k * (((2 : ℝ) ^ (m + 1)) ^ k)⁻¹ = 1 :=
            mul_inv_cancel₀ (by positivity)
          calc (T ^ k)⁻¹ = ((2 : ℝ) ^ (m + 1)) ^ k * (((2 : ℝ) ^ (m + 1)) ^ k)⁻¹ * (T ^ k)⁻¹ := by
                  rw [hinv, one_mul]
            _ ≤ ((2 : ℝ) ^ (m + 1)) ^ 4 * (((2 : ℝ) ^ (m + 1)) ^ k)⁻¹ * (T ^ k)⁻¹ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h24 (by positivity)) (by positivity)
            _ = ((2 : ℝ) ^ (m + 1)) ^ 4 * ((((2 : ℝ) ^ (m + 1)) ^ k)⁻¹ * (T ^ k)⁻¹) := by ring
        calc M_g * T ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2))
            ≤ M_g * (((2 : ℝ) ^ (m + 1)) ^ 4 * tm ^ (-(k : ℤ))) * αm :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hMg) hexp_le
                (Real.exp_pos _).le (by positivity)
          _ = M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * αm * tm ^ (-(k : ℤ)) := by ring))
      (fun k hk => by
        have hsub_eq : iteratedFDeriv ℝ k (Function.uncurry fun x' y' : Ed d =>
            radCutEd ((2 : ℝ) ^ (m + 2) * T) (x' - y') - radCutEd tm (x' - y')) (x, y) =
            iteratedFDeriv ℝ k (Function.uncurry fun x' y' : Ed d =>
              radCutEd ((2 : ℝ) ^ (m + 2) * T) (x' - y')) (x, y) -
            iteratedFDeriv ℝ k (Function.uncurry fun x' y' : Ed d =>
              radCutEd tm (x' - y')) (x, y) :=
          iteratedFDeriv_sub_apply
            (hr1_cd.of_le (by exact_mod_cast hk)).contDiffAt
            (hr2_cd.of_le (by exact_mod_cast hk)).contDiffAt
        rw [hsub_eq]
        have htri := norm_sub_le
          (iteratedFDeriv ℝ k (Function.uncurry fun x' y' : Ed d =>
            radCutEd ((2 : ℝ) ^ (m + 2) * T) (x' - y')) (x, y))
          (iteratedFDeriv ℝ k (Function.uncurry fun x' y' : Ed d =>
            radCutEd tm (x' - y')) (x, y))
        have h2k : (2 : ℝ) ^ k ≤ 16 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
        have hbd1 : ‖iteratedFDeriv ℝ k (Function.uncurry fun x' y' : Ed d =>
            radCutEd ((2 : ℝ) ^ (m + 2) * T) (x' - y')) (x, y)‖ ≤ (16 * C_cut) * tm ^ (-(k : ℤ)) := by
          refine (norm_iteratedFDeriv_sub_comp_le
            ((radCutEd_contDiff ((2 : ℝ) ^ (m + 2) * T)).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
            hk x y).trans ?_
          have hpow_le : ((2 : ℝ) ^ (m + 2) * T) ^ (-(k : ℤ)) ≤ tm ^ (-(k : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            have h2tm : tm ≤ (2 : ℝ) ^ (m + 2) * T := by
              have : (2 : ℝ) ^ (m + 2) * T = 2 * tm := by dsimp [tm]; rw [pow_succ]; ring
              linarith
            exact inv_anti₀ (pow_pos htm_pos k) (pow_le_pow_left₀ htm_pos.le h2tm k)
          calc (2 : ℝ) ^ k * ‖iteratedFDeriv ℝ k (radCutEd ((2 : ℝ) ^ (m + 2) * T)) (x - y)‖
              ≤ 16 * (C_cut * ((2 : ℝ) ^ (m + 2) * T) ^ (-(k : ℤ))) :=
                mul_le_mul h2k (hC_cut (by positivity) k hk (x - y)) (norm_nonneg _) (by norm_num)
            _ ≤ 16 * (C_cut * tm ^ (-(k : ℤ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC_cut_pos.le) (by norm_num)
            _ = (16 * C_cut) * tm ^ (-(k : ℤ)) := by ring
        have hbd2 : ‖iteratedFDeriv ℝ k (Function.uncurry fun x' y' : Ed d =>
            radCutEd tm (x' - y')) (x, y)‖ ≤ (16 * C_cut) * tm ^ (-(k : ℤ)) := by
          refine (norm_iteratedFDeriv_sub_comp_le
            ((radCutEd_contDiff tm).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
            hk x y).trans ?_
          calc (2 : ℝ) ^ k * ‖iteratedFDeriv ℝ k (radCutEd tm) (x - y)‖
              ≤ 16 * (C_cut * tm ^ (-(k : ℤ))) :=
                mul_le_mul h2k (hC_cut htm_pos k hk (x - y)) (norm_nonneg _) (by norm_num)
            _ = (16 * C_cut) * tm ^ (-(k : ℤ)) := by ring
        linarith)
      (by omega : i + j ≤ 4)
    have hpow : tm ^ (-((i + j : ℕ) : ℤ)) = tm ^ (-(i : ℤ) - (j : ℤ)) := by congr 1; push_cast; ring
    rw [hpow] at h1
    calc ‖iteratedFDeriv ℝ (i + j) (Function.uncurry gm) (x, y)‖
        ≤ 16 * (M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * αm) * (32 * C_cut) * tm ^ (-(i : ℤ) - (j : ℤ)) := h1
      _ = Mg_m * tm ^ (-(i : ℤ) - (j : ℤ)) := by dsimp [Mg_m, αm]; ring

/-- Unified Gaussian-decay bivariate bound on a `PolyRegion` `S ⊆ closedBall zc W`
for ALL `1 ≤ T` and `1 ≤ W` (handles both `T ≤ W` and `W ≤ T` in one formula!). -/
theorem biv_decay_kernel_bound (d : ℕ) (hd : 2 ≤ d) (K : ℕ)
    {c_sep ρ C12 c_g : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) (hc_g : 0 < c_g) :
    ∃ C_dec > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (u : Fin K → Ed d), (∀ l, ‖u l‖ = 1) →
      ∀ (c : Fin K → ℝ) (closed : Fin K → Bool)
        (zc : Ed d) (T W M_g : ℝ),
        1 ≤ T → 1 ≤ W → W ≤ R_max → ‖zc‖ + 6 * W ≤ R_dom → 0 ≤ M_g →
      PolyRegion d K u c closed ⊆ Metric.closedBall zc W →
      ∀ (g : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry g) →
        (∀ k ≤ 4, ∀ x y,
          ‖iteratedFDeriv ℝ k (Function.uncurry g) (x, y)‖ ≤
            M_g * T ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2))) →
        |bivSignedOffDiag d M pts ρ (PolyRegion d K u c closed) g| ≤
          C_dec * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by
  obtain ⟨C14s, hC14s_pos, hC14s⟩ := bivariate_kernel_bound_trunc d hd K hc_sep hρ hC12
  obtain ⟨C14l, hC14l_pos, hC14l⟩ := bivariate_kernel_bound_trunc_large d hd K hc_sep hρ hC12
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := radCutEd_iteratedFDeriv_bound d
  obtain ⟨C_ep, hC_ep_pos, hC_ep⟩ := rpow_mul_exp_neg_sq_le hc_g (d + 8)
  let C14 : ℝ := max C14s C14l
  have hC14_pos : 0 < C14 := lt_of_lt_of_le hC14s_pos (le_max_left _ _)
  let C_dec : ℝ := C14 * (1 + 512 * C_cut * (1 + 16 * C_ep))
  refine ⟨C_dec, by positivity, fun M pts hsep R_dom R_max hR_max hC u hu c closed zc T W M_g
      hT1 hW1 hWR hdom hMg hS_sub g hg_cd hg_bd => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hW_pos : 0 < W := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2T_ge : Real.log 2 ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2T_pos : 0 < Real.log (2 * T) := lt_of_lt_of_le hlog2_pos hlog2T_ge
  let S := PolyRegion d K u c closed
  have hSm : MeasurableSet S := measurableSet_polyRegion d K u c closed
  -- Case 1: `W ≤ T`
  rcases le_or_gt W T with hWT | hTW
  · have hmix : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
        ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
          M_g * T ^ (-(i : ℤ) - (j : ℤ)) := fun i hi j hj x y => by
      refine (norm_mixed_le_norm_uncurry hg_cd hi hj x y).trans ?_
      have h1 := hg_bd (i + j) (by omega) x y
      have hexp : Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hpow : T ^ (-((i + j : ℕ) : ℤ)) = T ^ (-(i : ℤ) - (j : ℤ)) := by congr 1; push_cast; ring
      rw [hpow] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hexp (mul_nonneg hMg (zpow_nonneg hT_pos.le _))).trans (mul_one _).le)
    have hbd := hC14l M pts hsep R_dom R_max hR_max hC u hu c closed zc T W M_g
      hW1 hWT hWR hdom hMg hS_sub g hg_cd hmix
    have hW_pow : W ^ (2 * d - 2) ≤ W ^ d * T ^ (d - 2) := by
      rw [show 2 * d - 2 = d + (d - 2) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_pos.le hWT (d - 2)) (pow_nonneg hW_pos.le d)
    have hlog_sq : (Real.log (2 * W)) ^ 2 ≤ (Real.log (2 * T)) ^ 2 :=
      sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * W)])
        (Real.log_le_log (by linarith) (by linarith))
    have hmain : M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + M_g * W ^ d ≤
        M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d := by
      have h1 : M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 ≤
          M_g * (W ^ d * T ^ (d - 2)) * (Real.log (2 * T)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW_pow hMg) hlog_sq (sq_nonneg _) (by positivity)
      linarith
    have hC14_le : C14l ≤ C_dec := by
      have h1 : C14l ≤ C14 := le_max_right _ _
      have h2 : (1 : ℝ) ≤ 1 + 512 * C_cut * (1 + 16 * C_ep) := by
        have : 0 ≤ 512 * C_cut * (1 + 16 * C_ep) := by positivity
        linarith
      exact h1.trans (by dsimp [C_dec]; exact le_mul_of_one_le_right hC14_pos.le h2)
    calc |bivSignedOffDiag d M pts ρ S g|
        ≤ C14l * (M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + M_g * W ^ d) := hbd
      _ ≤ C_dec * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) :=
          mul_le_mul hC14_le hmain (by positivity) (by positivity)
  -- Case 2: `T < W`
  · let K_max : ℕ := Nat.clog 2 (Nat.ceil (2 * W / T) + 1) + 1
    have hK_cov : 2 * W ≤ (2 : ℝ) ^ K_max * T := by
      have h1 : ((Nat.ceil (2 * W / T) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 * W / T) + 1) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) _
      have hceil : 2 * W / T ≤ (Nat.ceil (2 * W / T) : ℝ) := Nat.le_ceil _
      have hpow : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 * W / T) + 1) ≤ (2 : ℝ) ^ K_max :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      push_cast at h1; exact (div_le_iff₀ hT_pos).mp (by linarith)
    let g0 : Ed d → Ed d → ℝ := fun x y => g x y * radCutEd (2 * T) (x - y)
    let gm : ℕ → Ed d → Ed d → ℝ := fun m x y =>
      g x y * (radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y) - radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y))
    have hcore := radCut_core_mixed_bound hC_cut_pos hc_g hT_pos hMg hC_cut hg_cd hg_bd
    have hann := fun m => radCut_annulus_mixed_bound hC_cut_pos hc_g hT_pos hMg hC_cut hg_cd hg_bd m
    have hsum_eq : ∀ x ∈ S, ∀ y ∈ S,
        g x y = g0 x y + ∑ m ∈ Finset.range K_max, gm m x y := fun x hx y hy => by
      have htele : (radCutEd (2 * T) (x - y) +
          ∑ m ∈ Finset.range K_max,
            (radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y) - radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y))) =
          radCutEd ((2 : ℝ) ^ (K_max + 1) * T) (x - y) := by
        have h := Finset.sum_range_sub (fun m => radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y)) K_max
        have h0 : (2 : ℝ) ^ (0 + 1) * T = 2 * T := by ring
        rw [h, h0]; ring
      have hxy : ‖x - y‖ ≤ (2 : ℝ) ^ (K_max + 1) * T := by
        have hx' : ‖x - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_sub hx
        have hy' : ‖y - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_sub hy
        have htri : ‖x - y‖ ≤ ‖x - zc‖ + ‖y - zc‖ := by
          rw [show x - y = (x - zc) - (y - zc) by abel]; exact norm_sub_le _ _
        have hpow : (2 : ℝ) ^ K_max * T ≤ (2 : ℝ) ^ (K_max + 1) * T :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K_max)) hT_pos.le
        linarith
      dsimp only [g0, gm]
      rw [← Finset.mul_sum, ← mul_add, htele, radCutEd_eq_one (by positivity) hxy, mul_one]
    have hcont_int : ∀ (f : Ed d → Ed d → ℝ), Continuous (Function.uncurry f) →
        (∀ x ∈ S, IntegrableOn (f x) S volume) ∧
        (∀ y ∈ S, IntegrableOn (fun x => f x y) S volume) ∧
        IntegrableOn (fun x => ∫ y in S, f x y) S volume := fun f hf => by
      have hfin : volume S < ⊤ :=
        lt_of_le_of_lt (measure_mono hS_sub)
          (lt_of_le_of_lt (volume_closedBall_ed_le d zc hW_pos.le) ENNReal.ofReal_lt_top)
      obtain ⟨B0, hB0⟩ := ((isCompact_closedBall zc W).prod (isCompact_closedBall zc W)).exists_bound_of_continuousOn
        hf.continuousOn
      have hy_i : ∀ x ∈ S, IntegrableOn (f x) S volume := fun x hx =>
        IntegrableOn.of_bound hfin (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (max B0 0) (by filter_upwards [ae_restrict_mem hSm] with y hy
                         exact (hB0 (x, y) ⟨hS_sub hx, hS_sub hy⟩).trans (le_max_left _ _))
      have hx_i : ∀ y ∈ S, IntegrableOn (fun x => f x y) S volume := fun y hy =>
        IntegrableOn.of_bound hfin (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (max B0 0) (by filter_upwards [ae_restrict_mem hSm] with x hx
                         exact (hB0 (x, y) ⟨hS_sub hx, hS_sub hy⟩).trans (le_max_left _ _))
      have hprod_i : IntegrableOn (Function.uncurry f) (S ×ˢ S) (volume.prod volume) :=
        IntegrableOn.of_bound (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hfin hfin)
          hf.aestronglyMeasurable (max B0 0)
          (by filter_upwards [ae_restrict_mem (hSm.prod hSm)] with p hp
              exact (hB0 p ⟨hS_sub hp.1, hS_sub hp.2⟩).trans (le_max_left _ _))
      have hd_i : IntegrableOn (fun x => ∫ y in S, f x y) S volume := by
        rw [IntegrableOn, ← Measure.prod_restrict] at hprod_i
        exact hprod_i.integral_prod_left
      exact ⟨hy_i, hx_i, hd_i⟩
    have hinj : ∀ p q : Fin M, pts p ∈ S → pts q ∈ S → p ≠ q → pts p ≠ pts q := fun p q _ _ hpq h => by
      have h1 := hsep p q hpq; rw [h, sub_self, norm_zero] at h1; linarith
    have hbiv_split : bivSignedOffDiag d M pts ρ S g =
        bivSignedOffDiag d M pts ρ S g0 + ∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m) := by
      have hc0 := hcont_int g0 hcore.1.continuous
      have hcm := fun m => hcont_int (gm m) (hann m).1.continuous
      have hsum_c := hcont_int (fun x y => ∑ m ∈ Finset.range K_max, gm m x y)
        (continuous_finset_sum_aux (fun m => (hann m).1.continuous) (Finset.range K_max))
      rw [bivSignedOffDiag_congr (by omega) hSm (fun x hx y hy _ => hsum_eq x hx y hy) hinj,
        bivSignedOffDiag_add hc0.1 hsum_c.1 hc0.2.1 hsum_c.2.1 hc0.2.2 hsum_c.2.2 hSm,
        bivSignedOffDiag_finset_sum (Finset.range K_max) gm hSm
          (fun m _ => (hcm m).1) (fun m _ => (hcm m).2.1) (fun m _ => (hcm m).2.2)]
    have hg0_bd : |bivSignedOffDiag d M pts ρ S g0| ≤
        C14 * (256 * C_cut) * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by
      have hb0 := hC14s M pts hsep R_dom R_max hR_max hC u hu c closed zc T W (256 * C_cut * M_g)
        hT1 hTW.le hWR hdom (by positivity) hS_sub g0 hcore.1 hcore.2.1 hcore.2.2
      have halg : (W / T) ^ d * (256 * C_cut * M_g) * T ^ (2 * d - 2) * (Real.log (2 * T)) ^ 2 +
          (256 * C_cut * M_g) * W ^ d =
          (256 * C_cut) * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by
        rw [div_pow, show 2 * d - 2 = d + (d - 2) by omega, pow_add]; field_simp [hT_pos.ne']
      rw [halg, ← mul_assoc] at hb0
      exact hb0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C14s C14l) (by positivity : 0 ≤ 256 * C_cut))
        (by positivity : 0 ≤ M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d))
    have hgm_bd : ∀ m : ℕ, |bivSignedOffDiag d M pts ρ S (gm m)| ≤
        C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
          (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := fun m => by
      let tm : ℝ := (2 : ℝ) ^ (m + 1) * T
      let αm : ℝ := Real.exp (-((2 : ℝ) ^ (m + 1)) ^ 2 / c_g)
      let Mg_m : ℝ := 512 * C_cut * M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * αm
      have htm_pos : 0 < tm := by positivity
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have htm1 : 1 ≤ tm := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have hraw : |bivSignedOffDiag d M pts ρ S (gm m)| ≤
          C14 * (Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 + Mg_m * W ^ d) := by
        rcases le_or_gt tm W with htmW | hWtm
        · have hb := hC14s M pts hsep R_dom R_max hR_max hC u hu c closed zc tm W Mg_m
            htm1 htmW hWR hdom (by positivity) hS_sub (gm m) (hann m).1
            (fun x y hxy => (hann m).2.1 x y (Or.inr hxy)) (hann m).2.2
          have halg : (W / tm) ^ d * Mg_m * tm ^ (2 * d - 2) * (Real.log (2 * tm)) ^ 2 + Mg_m * W ^ d =
              Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 + Mg_m * W ^ d := by
            rw [div_pow, show 2 * d - 2 = d + (d - 2) by omega, pow_add]; field_simp [htm_pos.ne']
          rw [halg] at hb
          exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · have hb := hC14l M pts hsep R_dom R_max hR_max hC u hu c closed zc tm W Mg_m
            hW1 hWtm.le hWR hdom (by positivity) hS_sub (gm m) (hann m).1 (hann m).2.2
          have hW_pow : W ^ (2 * d - 2) ≤ W ^ d * tm ^ (d - 2) := by
            rw [show 2 * d - 2 = d + (d - 2) by omega, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_pos.le hWtm.le (d - 2)) (pow_nonneg hW_pos.le d)
          have hlog_sq : (Real.log (2 * W)) ^ 2 ≤ (Real.log (2 * tm)) ^ 2 :=
            sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * W),
                Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * tm)])
              (Real.log_le_log (by linarith) (by linarith))
          have hmain : Mg_m * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + Mg_m * W ^ d ≤
              Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 + Mg_m * W ^ d := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hW_pow (by positivity : 0 ≤ Mg_m)) hlog_sq
              (sq_nonneg _) (by positivity)
            linarith
          exact hb.trans (mul_le_mul (le_max_right _ _) hmain (by positivity) (by positivity))
      have hlog_m : Real.log (2 * tm) ≤ (2 : ℝ) ^ (m + 1) * Real.log (2 * T) := by
        have h1 : Real.log (2 * tm) = Real.log ((2 : ℝ) ^ (m + 1)) + Real.log (2 * T) := by
          dsimp [tm]; rw [show 2 * ((2 : ℝ) ^ (m + 1) * T) = (2 : ℝ) ^ (m + 1) * (2 * T) by ring,
            Real.log_mul h2m_pos.ne' (by linarith)]
        have h2 : Real.log ((2 : ℝ) ^ (m + 1)) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m + 1)
        have hm_nat_all : ∀ n : ℕ, n + 2 ≤ 2 ^ (n + 1) := fun n => by
          induction n with
          | zero => norm_num
          | succ k ih =>
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [pow_succ]; omega
        have hm_nat : m + 2 ≤ 2 ^ (m + 1) := hm_nat_all m
        have hm_le : ((m + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
          have : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hm_nat
          push_cast at this ⊢; linarith
        have hlog_step : ((m + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (2 * T) ≤
            ((m + 1 : ℕ) : ℝ) * Real.log (2 * T) + Real.log (2 * T) := by
          have := mul_le_mul_of_nonneg_left hlog2T_ge (Nat.cast_nonneg (m + 1))
          linarith
        calc Real.log (2 * tm)
            = ((m + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (2 * T) := by rw [h1, h2]
          _ ≤ ((m + 1 : ℕ) : ℝ) * Real.log (2 * T) + Real.log (2 * T) := hlog_step
          _ = (((m + 1 : ℕ) : ℝ) + 1) * Real.log (2 * T) := by ring
          _ ≤ (2 : ℝ) ^ (m + 1) * Real.log (2 * T) := mul_le_mul_of_nonneg_right hm_le hlog2T_pos.le
      have habsorb : ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm ≤ C_ep * (2 : ℝ) ^ (-(m : ℤ)) := by
        have h1 := hC_ep ((2 : ℝ) ^ (m + 1)) h2m_pos.le
        rw [show ((2 : ℝ) ^ (m + 1)) ^ (d + 8) = ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * (2 : ℝ) ^ (m + 1) by rw [pow_succ]] at h1
        have h2m_inv : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          exact inv_anti₀ (pow_pos (by norm_num) m) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
        calc ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm
            = (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * (2 : ℝ) ^ (m + 1) * αm) * ((2 : ℝ) ^ (m + 1))⁻¹ := by
                field_simp [h2m_pos.ne']
          _ ≤ C_ep * (2 : ℝ) ^ (-(m : ℤ)) := mul_le_mul h1 h2m_inv (by positivity) hC_ep_pos.le
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hterm1 : Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 ≤
          (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) := by
        have hlog_sq : (Real.log (2 * tm)) ^ 2 ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 * (Real.log (2 * T)) ^ 2 := by
          rw [← mul_pow]; exact sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * tm)]) hlog_m
        have hpow_le : ((2 : ℝ) ^ (m + 1)) ^ 4 * ((2 : ℝ) ^ (m + 1)) ^ (d - 2) * ((2 : ℝ) ^ (m + 1)) ^ 2 ≤
            ((2 : ℝ) ^ (m + 1)) ^ (d + 7) := by
          rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ h2m_ge1 (by omega)
        calc Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2
            ≤ (512 * C_cut * M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * αm) * W ^ d *
                (((2 : ℝ) ^ (m + 1)) ^ (d - 2) * T ^ (d - 2)) *
                (((2 : ℝ) ^ (m + 1)) ^ 2 * (Real.log (2 * T)) ^ 2) := by
              rw [show tm ^ (d - 2) = ((2 : ℝ) ^ (m + 1)) ^ (d - 2) * T ^ (d - 2) from mul_pow _ _ _]
              exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
          _ = 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ 4 * ((2 : ℝ) ^ (m + 1)) ^ (d - 2) *
                ((2 : ℝ) ^ (m + 1)) ^ 2 * αm) * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) := by ring
          _ ≤ 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)) (by positivity)
          _ ≤ 512 * C_cut * (C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb (by positivity)) (by positivity)
          _ = (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) := by ring
      have hterm2 : Mg_m * W ^ d ≤ (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) := by
        have hpow_le : ((2 : ℝ) ^ (m + 1)) ^ 4 ≤ ((2 : ℝ) ^ (m + 1)) ^ (d + 7) :=
          pow_le_pow_right₀ h2m_ge1 (by omega)
        calc Mg_m * W ^ d
            = 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ 4 * αm) * (M_g * W ^ d) := by dsimp [Mg_m]; ring
          _ ≤ 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm) * (M_g * W ^ d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)) (by positivity)
          _ ≤ 512 * C_cut * (C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb (by positivity)) (by positivity)
          _ = (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) := by ring
      refine hraw.trans ?_
      have hadd_le := add_le_add hterm1 hterm2
      calc C14 * (Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 + Mg_m * W ^ d)
          ≤ C14 * ((512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
              (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) +
              (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d)) :=
            mul_le_mul_of_nonneg_left hadd_le hC14_pos.le
        _ = C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
              (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by ring
    have hgeom : ∑ m ∈ Finset.range K_max, (2 : ℝ) ^ (-(m : ℤ)) ≤ 2 := by
      have hrew : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) = ((1 / 2 : ℝ)) ^ m := fun m => by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      simp_rw [hrew]; rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hdiv : ((1 / 2 : ℝ) ^ K_max - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K_max) := by ring
      rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K_max]
    have hsum_gm : |∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m)| ≤
        C14 * (1024 * C_cut * C_ep) *
          (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by
      calc |∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m)|
          ≤ ∑ m ∈ Finset.range K_max, |bivSignedOffDiag d M pts ρ S (gm m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range K_max,
              C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) :=
            Finset.sum_le_sum fun m _ => hgm_bd m
        _ = (∑ m ∈ Finset.range K_max, (2 : ℝ) ^ (-(m : ℤ))) *
              (C14 * (512 * C_cut * C_ep) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 2 * (C14 * (512 * C_cut * C_ep) *
              (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d)) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = C14 * (1024 * C_cut * C_ep) *
              (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by ring
    rw [hbiv_split]
    have htri := abs_add_le (bivSignedOffDiag d M pts ρ S g0)
      (∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m))
    have hC_le : C14 * (256 * C_cut + 1024 * C_cut * C_ep) ≤ C_dec := by
      dsimp [C_dec]
      refine mul_le_mul_of_nonneg_left ?_ hC14_pos.le
      nlinarith [hC_cut_pos, hC_ep_pos]
    calc |bivSignedOffDiag d M pts ρ S g0 +
            ∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m)|
        ≤ C14 * (256 * C_cut + 1024 * C_cut * C_ep) *
            (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by linarith
      _ ≤ C_dec * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
