import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp

/-!
# Part 2b: Local Potential Decomposition, Equicontinuity, and Spherical `L^1` Bounds (§2 & §7 tail)

For `d ≥ 2` and `d - 1 < s < d`, `α = d - s ∈ (0, 1)`, so `d - s - 1 < 0`.
Consequently the far-field gradient sum converges absolutely on its own:
- `Ffar` is uniformly Lipschitz on `closedBall 0 L` with Lipschitz constant `O(R_cut ^ (d - s - 1))`.
- `Fnear` is nonnegative, locally integrable on `ball 0 L`, with explicit `L^1` and high-cut
  truncation error bounds `O(H ^ (-(d - s) / s))`.
- Combining coarse covering at scale `2 h` (upper bound on `Ffar 0`) with `Fpot ≥ 0` on `B_1`
  (lower bound on `Ffar 0`) gives uniform bounds on `Ffar` and on the local `dV_h` integral
  `sup_z h^(-d) ∫_{B(z, h)} Fpot d(surfMeasure d) ≤ C(d, s)`.
- Dyadic spherical annulus covering via `exists_maximal_net` and `packing_card_le_annulus` then
  gives the weighted tail bound `O(T ^ (-(d - s)))` used in §7.
-/

open scoped BigOperators RealInnerProductSpace ENNReal NNReal Topology
open MeasureTheory Filter Set Metric
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential

/-! ### 1. Rescaled Potentials and Window Decomposition -/

/-- Rescaled nonnegative potential `F_N(y) = h^s (Φ(y) - a) / K` on `S d`. -/
noncomputable def Fpot {d N : ℕ} (s : ℝ) (x : Fin N → S d) (hN : 0 < N) (y : S d) : ℝ :=
  (hAnom d N x) ^ s * (totalPot s x y - anchorPot s x hN) / KAnom d N x

/-- Rescaled deleted-self potential `h^s (U_i(y) - a) / K` on `S d`. -/
noncomputable def Uscaled {d N : ℕ} (s : ℝ) (x : Fin N → S d) (hN : 0 < N) (i : Fin N) (y : S d) :
    ℝ :=
  (hAnom d N x) ^ s * (exclPot s x i y - anchorPot s x hN) / KAnom d N x

lemma Fpot_nonneg {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hN : 0 < N) {x : Fin N → S d}
    (hmin : IsMinimizer d s N x) {y : S d} (hy : ∀ j : Fin N, y ≠ x j) :
    0 ≤ Fpot s x hN y := by
  unfold Fpot
  have h1 : 0 ≤ totalPot s x y - anchorPot s x hN :=
    sub_nonneg.mpr (anchorPot_le_totalPot hN hmin hy)
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hAnom_pos hN x).le _) h1)
    (KAnom_pos hd hN x).le

lemma Uscaled_self_nonpos {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hN : 0 < N) (x : Fin N → S d)
    (i : Fin N) :
    Uscaled s x hN i (x i) ≤ 0 := by
  unfold Uscaled
  have h1 : exclPot s x i (x i) - anchorPot s x hN ≤ 0 :=
    sub_nonpos.mpr (exclPot_self_le_anchorPot s x hN i)
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hAnom_pos hN x).le _) h1)
    (KAnom_pos hd hN x).le

lemma Fpot_eq_Uscaled_add {d N : ℕ} (s : ℝ) (hN : 0 < N) (x : Fin N → S d) (i : Fin N) (y : S d) :
    Fpot s x hN y = Uscaled s x hN i y +
      (hAnom d N x) ^ s * ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) / KAnom d N x := by
  unfold Fpot Uscaled totalPot exclPot
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  ring

/-- Near particle indices within scaled chordal distance `R_cut * h` of `z`. -/
noncomputable def nearIdx (d N : ℕ) (x : Fin N → S d) (z : S d) (R_cut : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i => ‖(x i : Amb d) - (z : Amb d)‖ ≤ R_cut * hAnom d N x

/-- Far particle indices beyond scaled chordal distance `R_cut * h` of `z`. -/
noncomputable def farIdx (d N : ℕ) (x : Fin N → S d) (z : S d) (R_cut : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i => R_cut * hAnom d N x < ‖(x i : Amb d) - (z : Amb d)‖

/-- Near-field potential pulled back to stereographic coordinates `u ∈ Ed d`. -/
noncomputable def Fnear (d N : ℕ) (s : ℝ) (x : Fin N → S d) (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (R_cut : ℝ) (u : Ed d) : ℝ :=
  (hAnom d N x) ^ s / KAnom d N x *
    ∑ i ∈ nearIdx d N x z R_cut, ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s)

/-- Far-field potential (including the subtracted anchor `-a`) pulled back to `Ed d`. -/
noncomputable def Ffar (d N : ℕ) (s : ℝ) (x : Fin N → S d) (hN : 0 < N) (z : S d)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (R_cut : ℝ) (u : Ed d) : ℝ :=
  (hAnom d N x) ^ s / KAnom d N x *
    ((∑ i ∈ farIdx d N x z R_cut, ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s)) -
      anchorPot s x hN)

lemma Fnear_nonneg {d N : ℕ} (hd : 1 ≤ d) (s : ℝ) (hN : 0 < N) (x : Fin N → S d) (z : S d)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (R_cut : ℝ) (u : Ed d) :
    0 ≤ Fnear d N s x z U R_cut u := by
  unfold Fnear
  refine mul_nonneg (div_nonneg (Real.rpow_nonneg (hAnom_pos hN x).le _) (KAnom_pos hd hN x).le) ?_
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

lemma Fpot_stereo_eq_near_add_far {d N : ℕ} (s : ℝ) (hN : 0 < N) (x : Fin N → S d) (z : S d)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) (R_cut : ℝ) (u : Ed d) :
    Fpot s x hN (stereoS z U hU (hAnom d N x) u) =
      Fnear d N s x z U R_cut u + Ffar d N s x hN z U R_cut u := by
  unfold Fpot Fnear Ffar totalPot nearIdx farIdx
  have hpart : (∑ i : Fin N, ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ R_cut * hAnom d N x),
        ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => R_cut * hAnom d N x < ‖(x i : Amb d) - (z : Amb d)‖),
        ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ R_cut * hAnom d N x)
      (fun i : Fin N => ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s))).symm
    rw [h1]
    congr 2
    ext i
    simp [not_le]
  change (hAnom d N x) ^ s * ((∑ i : Fin N, ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s)) -
      anchorPot s x hN) / KAnom d N x = _
  rw [hpart]
  ring

lemma Ffar_le_zero_of_near {d N : ℕ} (hd : 1 ≤ d) (s : ℝ) (hN : 0 < N) (x : Fin N → S d)
    (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) (R_cut : ℝ)
    {i : Fin N} (hi : i ∈ nearIdx d N x z R_cut) (hanti : (x i : Amb d) ≠ -(z : Amb d)) :
    Ffar d N s x hN z U R_cut (stereoInv z U (hAnom d N x) (x i : Amb d)) ≤ 0 := by
  unfold Ffar
  rw [stereo_stereoInv z U hU (hAnom_pos hN x) hanti]
  refine mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (Real.rpow_nonneg (hAnom_pos hN x).le _) (KAnom_pos hd hN x).le) ?_
  have hsub : farIdx d N x z R_cut ⊆ Finset.univ.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    intro hji
    subst hji
    simp only [nearIdx, farIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    linarith
  have hsum_le : (∑ j ∈ farIdx d N x z R_cut, ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s)) ≤
      exclPot s x i (x i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
  linarith [exclPot_self_le_anchorPot s x hN i]

/-! ### 2. Far-Field Gradient and Lipschitz Estimate (`d - 1 < s < d`) -/

private lemma stereo_dist_center_le {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h : ℝ} (hh : 0 < h) (u : Ed d) :
    ‖stereo z U h u - (z : Amb d)‖ ≤ h * ‖u‖ := by
  have h1 := stereo_dist_center z U hU hh u
  have hbw : 1 ≤ stereoWeight h u := by
    unfold stereoWeight
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) :=
          Real.sqrt_le_sqrt (by linarith [show 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 by positivity])
  have hdiv : ‖u‖ / stereoWeight h u ≤ ‖u‖ := div_le_self (norm_nonneg u) hbw
  rw [div_eq_iff hh.ne'] at h1
  nlinarith

/-- Single far-particle Lipschitz bound in stereographic coordinates. -/
lemma single_far_lipschitz {d : ℕ} {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
      (_hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h L : ℝ} (_hh : 0 < h) (_hL : 0 < L),
      h * L ≤ 2 →
      ∀ (y : S d), 4 * L * h < ‖(y : Amb d) - (z : Amb d)‖ →
      ∀ u ∈ Metric.closedBall (0 : Ed d) L, ∀ v ∈ Metric.closedBall (0 : Ed d) L,
        |h ^ s * ‖stereo z U h u - (y : Amb d)‖ ^ (-s) -
          h ^ s * ‖stereo z U h v - (y : Amb d)‖ ^ (-s)| ≤
        C * (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) * ‖u - v‖ := by
  obtain ⟨C1, hC1, hder⟩ := stereo_iteratedFDeriv_bounds (d := d) 1
  refine ⟨s * (4 / 3) ^ (s + 1) * C1, by positivity, ?_⟩
  intro z U hU h L hh hL hLh y hy u hu v hv
  set Ry := ‖(y : Amb d) - (z : Amb d)‖
  have hRy_pos : 0 < Ry := lt_trans (by positivity) hy
  let g : Ed d → ℝ := fun w => h ^ s * ‖stereo z U h w - (y : Amb d)‖ ^ (-s)
  have hsep : ∀ w ∈ Metric.closedBall (0 : Ed d) L, (3 / 4) * Ry ≤ ‖stereo z U h w - (y : Amb d)‖ := by
    intro w hw
    have hwL : ‖w‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hst : ‖stereo z U h w - (z : Amb d)‖ ≤ h * L :=
      (stereo_dist_center_le z U hU hh w).trans (mul_le_mul_of_nonneg_left hwL hh.le)
    have htri : Ry ≤ ‖stereo z U h w - (y : Amb d)‖ + ‖stereo z U h w - (z : Amb d)‖ := by
      calc Ry = ‖((y : Amb d) - stereo z U h w) + (stereo z U h w - (z : Amb d))‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖(y : Amb d) - stereo z U h w‖ + ‖stereo z U h w - (z : Amb d)‖ := norm_add_le _ _
        _ = ‖stereo z U h w - (y : Amb d)‖ + ‖stereo z U h w - (z : Amb d)‖ := by rw [norm_sub_rev]
    linarith
  have hdiff_bound : ∀ w ∈ Metric.closedBall (0 : Ed d) L,
      DifferentiableAt ℝ g w ∧
      ‖fderiv ℝ g w‖ ≤ s * (4 / 3) ^ (s + 1) * C1 * (Ry / h) ^ (-s - 1) := by
    intro w hw
    have hwL : ‖w‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hdist_ge : (3 / 4) * Ry ≤ ‖stereo z U h w - (y : Amb d)‖ := hsep w hw
    have hdist_pos : 0 < ‖stereo z U h w - (y : Amb d)‖ := lt_of_lt_of_le (by positivity) hdist_ge
    have hne : stereo z U h w - (y : Amb d) ≠ 0 := norm_pos_iff.mp hdist_pos
    have hst_d : HasFDerivAt (fun x => stereo z U h x - (y : Amb d))
        (fderiv ℝ (stereo z U h) w) w := by
      have h1 := ((stereo_contDiff z U h).differentiable (by simp) w).hasFDerivAt
      exact h1.sub_const (y : Amb d)
    let F_sq : Amb d → ℝ := fun x => ‖x‖ ^ 2
    let F_pow : ℝ → ℝ := fun t => t ^ (-s / 2)
    have hsq_d : HasFDerivAt F_sq
        ((2 : ℝ) • innerSL ℝ (stereo z U h w - (y : Amb d))) (stereo z U h w - (y : Amb d)) := by
      have : F_sq = fun x => ⟪x, x⟫ := by
        ext x; exact (real_inner_self_eq_norm_sq x).symm
      rw [this]
      refine ((hasFDerivAt_id _).inner ℝ (hasFDerivAt_id _)).congr_fderiv
        (ContinuousLinearMap.ext fun a => by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
            innerSL_apply_apply, smul_eq_mul]
          rw [real_inner_comm (stereo z U h w - (y : Amb d)) a]; ring)
    have hpow_d : HasDerivAt F_pow
        ((-s / 2) * (F_sq (stereo z U h w - (y : Amb d))) ^ (-s / 2 - 1))
        (F_sq (stereo z U h w - (y : Amb d))) :=
      Real.hasDerivAt_rpow_const (Or.inl (pow_pos hdist_pos 2).ne')
    have hcomp1 := hpow_d.hasFDerivAt.comp (stereo z U h w - (y : Amb d)) hsq_d
    have hcomp2 := (hcomp1.comp w hst_d).const_mul (h ^ s)
    have hcomp_g := HasFDerivAt.congr_of_eventuallyEq hcomp2
      (f₁ := g) (Filter.Eventually.of_forall fun x => by
        dsimp only [g, F_pow, F_sq, Function.comp_apply]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; ring)
    refine ⟨hcomp_g.differentiableAt, ?_⟩
    rw [hcomp_g.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, smul_eq_mul, F_sq]
    have hpow_simp : (‖stereo z U h w - (y : Amb d)‖ ^ 2) ^ (-s / 2 - 1) =
        ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdist_pos.le]
      congr 1; push_cast; ring
    rw [hpow_simp]
    have hinner_le : |⟪stereo z U h w - (y : Amb d), fderiv ℝ (stereo z U h) w a⟫| ≤
        ‖stereo z U h w - (y : Amb d)‖ * ‖fderiv ℝ (stereo z U h) w a‖ :=
      abs_real_inner_le_norm _ _
    have hfd_le : ‖fderiv ℝ (stereo z U h) w‖ ≤ C1 * h := by
      have h1 := hder z U h w 1 hh (by nlinarith) le_rfl le_rfl
      rw [norm_iteratedFDeriv_one, pow_one] at h1
      exact h1
    have hfa_le : ‖fderiv ℝ (stereo z U h) w a‖ ≤ C1 * h * ‖a‖ :=
      (ContinuousLinearMap.le_opNorm _ a).trans (mul_le_mul_of_nonneg_right hfd_le (norm_nonneg a))
    have hnorm_val : ‖h ^ s * (2 * ⟪stereo z U h w - (y : Amb d), fderiv ℝ (stereo z U h) w a⟫ *
        (-s / 2 * ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2)))‖ =
        h ^ s * s * ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2) *
          |⟪stereo z U h w - (y : Amb d), fderiv ℝ (stereo z U h) w a⟫| := by
      rw [Real.norm_eq_abs, show h ^ s * (2 * ⟪stereo z U h w - (y : Amb d), fderiv ℝ (stereo z U h) w a⟫ *
          (-s / 2 * ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2))) =
        -(h ^ s * s * ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2) *
          ⟪stereo z U h w - (y : Amb d), fderiv ℝ (stereo z U h) w a⟫) by ring,
        abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    rw [hnorm_val]
    have hcomb : ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2) * ‖stereo z U h w - (y : Amb d)‖ =
        ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 1) := by
      rw [← Real.rpow_add_one hdist_pos.ne']
      congr 1; ring
    have hrpow_le : ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 1) ≤ ((3 / 4) * Ry) ^ (-s - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdist_ge (by linarith)
    have hscale : h ^ s * ((3 / 4) * Ry) ^ (-s - 1) * h =
        (4 / 3) ^ (s + 1) * (Ry / h) ^ (-s - 1) := by
      rw [Real.mul_rpow (by positivity) hRy_pos.le, Real.div_rpow hRy_pos.le hh.le,
        show ((3 / 4 : ℝ) ^ (-s - 1)) = (4 / 3 : ℝ) ^ (s + 1) by
          rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg (by positivity),
            ← Real.inv_rpow (by positivity)]; norm_num,
        show h ^ (-s - 1) = (h ^ s * h)⁻¹ by
          rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg hh.le,
            Real.rpow_add hh, Real.rpow_one]]
      field_simp [hh.ne', (Real.rpow_pos_of_pos hh s).ne']
    calc h ^ s * s * ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2) *
            |⟪stereo z U h w - (y : Amb d), fderiv ℝ (stereo z U h) w a⟫|
        ≤ h ^ s * s * ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2) *
            (‖stereo z U h w - (y : Amb d)‖ * (C1 * h * ‖a‖)) := by
          gcongr
          exact hinner_le.trans (mul_le_mul_of_nonneg_left hfa_le hdist_pos.le)
      _ = h ^ s * s * (‖stereo z U h w - (y : Amb d)‖ ^ (-s - 2) * ‖stereo z U h w - (y : Amb d)‖) *
            (C1 * h * ‖a‖) := by ring
      _ = h ^ s * s * ‖stereo z U h w - (y : Amb d)‖ ^ (-s - 1) * (C1 * h * ‖a‖) := by rw [hcomb]
      _ ≤ h ^ s * s * ((3 / 4) * Ry) ^ (-s - 1) * (C1 * h * ‖a‖) := by gcongr
      _ = s * (h ^ s * ((3 / 4) * Ry) ^ (-s - 1) * h) * C1 * ‖a‖ := by ring
      _ = s * ((4 / 3) ^ (s + 1) * (Ry / h) ^ (-s - 1)) * C1 * ‖a‖ := by rw [hscale]
      _ = s * (4 / 3) ^ (s + 1) * C1 * (Ry / h) ^ (-s - 1) * ‖a‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hdiff_bound w hw).1)
    (fun w hw => (hdiff_bound w hw).2)
    (convex_closedBall (0 : Ed d) L) hv hu
  simpa [g, Real.norm_eq_abs] using hmvt

/-- Dyadic shell sum bound for far particles when `d - 1 < s` (`d - s - 1 < 0`). -/
lemma dyadic_far_sum_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs_gt : (d : ℝ) - 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_hN : 1 ≤ N) (x : Fin N → S d) (z : S d) {R_cut : ℝ},
      1 ≤ R_cut →
      (1 / KAnom d N x) *
        ∑ i ∈ farIdx d N x z R_cut, (‖(x i : Amb d) - (z : Amb d)‖ / hAnom d N x) ^ (-s - 1) ≤
      C * R_cut ^ ((d : ℝ) - s - 1) := by
  obtain ⟨Cp, hCp, hpack⟩ := card_closedBall_le_of_hAnom hd
  set q : ℝ := (2 : ℝ) ^ ((d : ℝ) - s - 1)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨Cp * (2 : ℝ) ^ d / (1 - q), by positivity, ?_⟩
  intro N hN x z R_cut hRc
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  have hK : 0 < KAnom d N x := KAnom_pos (by omega) (by omega) x
  -- Choose M large enough that 2 / h ≤ R_cut * 2^M
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (R_cut * h))
  have hpow_ge : 2 / h ≤ R_cut * (2 : ℝ) ^ M := by
    have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ M := by
      have := Nat.lt_two_pow_self (n := M)
      exact_mod_cast this.le
    have h1 : 2 / h < R_cut * (M : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < R_cut * h)).mp hM
      rw [div_lt_iff₀ hh]
      nlinarith
    nlinarith
  let shell : ℕ → Finset (Fin N) := fun m =>
    Finset.univ.filter fun i =>
      R_cut * (2 : ℝ) ^ m * h < ‖(x i : Amb d) - (z : Amb d)‖ ∧
      ‖(x i : Amb d) - (z : Amb d)‖ ≤ R_cut * (2 : ℝ) ^ (m + 1) * h
  have hcover : farIdx d N x z R_cut ⊆ (Finset.range M).biUnion shell := by
    intro i hi
    simp only [farIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hle2 : ‖(x i : Amb d) - (z : Amb d)‖ ≤ 2 := norm_sub_le_two_on_sphere (x i) z
    have hRatio_gt : 1 < ‖(x i : Amb d) - (z : Amb d)‖ / (R_cut * h) := by
      rw [one_lt_div (by positivity)]; exact hi
    have hRatio_le : ‖(x i : Amb d) - (z : Amb d)‖ / (R_cut * h) ≤ (2 : ℝ) ^ M := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖(x i : Amb d) - (z : Amb d)‖ ≤ 2 := hle2
        _ = (2 / h) * h := by field_simp [hh.ne']
        _ ≤ (R_cut * (2 : ℝ) ^ M) * h := mul_le_mul_of_nonneg_right hpow_ge hh.le
        _ = (2 : ℝ) ^ M * (R_cut * h) := by ring
    -- Pick smallest m < M with dist ≤ R_cut * 2^(m+1) * h
    have hex : ∃ m : ℕ, ‖(x i : Amb d) - (z : Amb d)‖ ≤ R_cut * (2 : ℝ) ^ (m + 1) * h := by
      refine ⟨M, ?_⟩
      have h2m : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (M + 1) := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
      have h1 : ‖(x i : Amb d) - (z : Amb d)‖ ≤ R_cut * (2 : ℝ) ^ M * h := by
        calc ‖(x i : Amb d) - (z : Amb d)‖ ≤ 2 := hle2
          _ = (2 / h) * h := by field_simp [hh.ne']
          _ ≤ R_cut * (2 : ℝ) ^ M * h := mul_le_mul_of_nonneg_right hpow_ge hh.le
      nlinarith [mul_pos (by positivity : 0 < R_cut) hh]
    classical
    let m₀ := Nat.find hex
    have hm₀_spec : ‖(x i : Amb d) - (z : Amb d)‖ ≤ R_cut * (2 : ℝ) ^ (m₀ + 1) * h :=
      Nat.find_spec hex
    have hm₀_gt : R_cut * (2 : ℝ) ^ m₀ * h < ‖(x i : Amb d) - (z : Amb d)‖ := by
      cases hm₀ : m₀ with
      | zero => simpa [hm₀] using hi
      | succ k =>
        have hnot := Nat.find_min hex (by change k < m₀; omega)
        push Not at hnot
        exact hnot
    have hm₀_lt : m₀ < M := by
      by_contra hge
      push Not at hge
      have hpow_le : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m₀ :=
        pow_le_pow_right₀ (by norm_num) hge
      have h1 : R_cut * (2 : ℝ) ^ M * h < ‖(x i : Amb d) - (z : Amb d)‖ := by
        calc R_cut * (2 : ℝ) ^ M * h ≤ R_cut * (2 : ℝ) ^ m₀ * h := by gcongr
          _ < ‖(x i : Amb d) - (z : Amb d)‖ := hm₀_gt
      have h2 : ‖(x i : Amb d) - (z : Amb d)‖ ≤ R_cut * (2 : ℝ) ^ M * h := by
        calc ‖(x i : Amb d) - (z : Amb d)‖ ≤ 2 := hle2
          _ = (2 / h) * h := by field_simp [hh.ne']
          _ ≤ R_cut * (2 : ℝ) ^ M * h := mul_le_mul_of_nonneg_right hpow_ge hh.le
      linarith
    exact Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_range.mpr hm₀_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm₀_gt, hm₀_spec⟩⟩
  have hshell_le : ∀ m : ℕ,
      (1 / KAnom d N x) *
        ∑ i ∈ shell m, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) ≤
      Cp * (2 : ℝ) ^ d * R_cut ^ ((d : ℝ) - s - 1) * q ^ m := by
    intro m
    have hcard : ((shell m).card : ℝ) ≤ Cp * KAnom d N x * (R_cut * (2 : ℝ) ^ (m + 1)) ^ d := by
      have hsub : shell m ⊆
          Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤
            (R_cut * (2 : ℝ) ^ (m + 1)) * h) := fun i hi => by
        simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      have ht : 1 ≤ R_cut * (2 : ℝ) ^ (m + 1) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hpack N hN x z ht)
    have hterm : ∀ i ∈ shell m,
        (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) ≤ (R_cut * (2 : ℝ) ^ m) ^ (-s - 1) := by
      intro i hi
      simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hgt : R_cut * (2 : ℝ) ^ m < ‖(x i : Amb d) - (z : Amb d)‖ / h := by
        rw [lt_div_iff₀ hh]; exact hi.1
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le (by linarith)
    have hsum : ∑ i ∈ shell m, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) ≤
        ((shell m).card : ℝ) * (R_cut * (2 : ℝ) ^ m) ^ (-s - 1) := by
      calc ∑ i ∈ shell m, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1)
          ≤ ∑ _i ∈ shell m, (R_cut * (2 : ℝ) ^ m) ^ (-s - 1) := Finset.sum_le_sum hterm
        _ = ((shell m).card : ℝ) * (R_cut * (2 : ℝ) ^ m) ^ (-s - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have halg : (R_cut * (2 : ℝ) ^ (m + 1)) ^ d * (R_cut * (2 : ℝ) ^ m) ^ (-s - 1) =
        (2 : ℝ) ^ d * R_cut ^ ((d : ℝ) - s - 1) * q ^ m := by
      rw [mul_pow, pow_succ, mul_pow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast R_cut d, ← Real.rpow_natCast ((2 : ℝ) ^ m) d,
        show q ^ m = ((2 : ℝ) ^ m) ^ ((d : ℝ) - s - 1) by
          simp only [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - s - 1)) m,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 : ℝ) m,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]]
      have hR_comb : R_cut ^ (d : ℝ) * R_cut ^ (-s - 1) = R_cut ^ ((d : ℝ) - s - 1) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have h2_comb : ((2 : ℝ) ^ m) ^ (d : ℝ) * ((2 : ℝ) ^ m) ^ (-s - 1) =
          ((2 : ℝ) ^ m) ^ ((d : ℝ) - s - 1) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      calc R_cut ^ (d : ℝ) * (((2 : ℝ) ^ m) ^ (d : ℝ) * (2 : ℝ) ^ d) *
            (R_cut ^ (-s - 1) * ((2 : ℝ) ^ m) ^ (-s - 1))
          = (2 : ℝ) ^ d * (R_cut ^ (d : ℝ) * R_cut ^ (-s - 1)) *
            (((2 : ℝ) ^ m) ^ (d : ℝ) * ((2 : ℝ) ^ m) ^ (-s - 1)) := by ring
        _ = (2 : ℝ) ^ d * R_cut ^ ((d : ℝ) - s - 1) * ((2 : ℝ) ^ m) ^ ((d : ℝ) - s - 1) := by
            rw [hR_comb, h2_comb]
    calc (1 / KAnom d N x) * ∑ i ∈ shell m, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1)
        ≤ (1 / KAnom d N x) * (((shell m).card : ℝ) * (R_cut * (2 : ℝ) ^ m) ^ (-s - 1)) := by
          gcongr
      _ ≤ (1 / KAnom d N x) *
            ((Cp * KAnom d N x * (R_cut * (2 : ℝ) ^ (m + 1)) ^ d) *
              (R_cut * (2 : ℝ) ^ m) ^ (-s - 1)) := by gcongr
      _ = Cp * ((R_cut * (2 : ℝ) ^ (m + 1)) ^ d * (R_cut * (2 : ℝ) ^ m) ^ (-s - 1)) := by
          field_simp [hK.ne']
      _ = Cp * (2 : ℝ) ^ d * R_cut ^ ((d : ℝ) - s - 1) * q ^ m := by rw [halg]; ring
  have hgeom : ∑ m ∈ Finset.range M, q ^ m ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq_lt1.ne, show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
      have h1 : q - 1 = -(1 - q) := by ring
      have h2 : q ^ M - 1 = -(1 - q ^ M) := by ring
      rw [h1, h2, neg_div_neg_eq]]
    rw [div_eq_mul_inv]
    calc (1 - q ^ M) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ := by
          gcongr; linarith [pow_nonneg hq_pos.le M]
      _ = (1 - q)⁻¹ := one_mul _
  have hsum_biU : ∀ S : Finset ℕ,
      ∑ i ∈ S.biUnion shell, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) ≤
      ∑ m ∈ S, ∑ i ∈ shell m, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a Q ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun : ∑ i ∈ shell a ∪ Q.biUnion shell, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) ≤
          (∑ i ∈ shell a, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1)) +
          ∑ i ∈ Q.biUnion shell, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) := by
        have hui := Finset.sum_union_inter (s₁ := shell a) (s₂ := Q.biUnion shell)
          (f := fun i => (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1))
        have hnn : 0 ≤ ∑ i ∈ shell a ∩ Q.biUnion shell,
            (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) :=
          Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
        linarith
      linarith
  calc (1 / KAnom d N x) *
        ∑ i ∈ farIdx d N x z R_cut, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1)
      ≤ (1 / KAnom d N x) *
          ∑ i ∈ (Finset.range M).biUnion shell, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => Real.rpow_nonneg (by positivity) _)
          (by positivity)
    _ ≤ (1 / KAnom d N x) *
          ∑ m ∈ Finset.range M, ∑ i ∈ shell m, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) :=
        mul_le_mul_of_nonneg_left (hsum_biU (Finset.range M)) (by positivity)
    _ = ∑ m ∈ Finset.range M,
          (1 / KAnom d N x) * ∑ i ∈ shell m, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ m ∈ Finset.range M, Cp * (2 : ℝ) ^ d * R_cut ^ ((d : ℝ) - s - 1) * q ^ m :=
        Finset.sum_le_sum fun m _ => hshell_le m
    _ = Cp * (2 : ℝ) ^ d * R_cut ^ ((d : ℝ) - s - 1) * ∑ m ∈ Finset.range M, q ^ m := by
        rw [Finset.mul_sum]
    _ ≤ Cp * (2 : ℝ) ^ d * R_cut ^ ((d : ℝ) - s - 1) * (1 - q)⁻¹ := by gcongr
    _ = Cp * (2 : ℝ) ^ d / (1 - q) * R_cut ^ ((d : ℝ) - s - 1) := by ring

/-- Uniform Lipschitz bound on `Ffar` on `closedBall 0 L` whenever `R_cut ≥ 4 * L` (§2). -/
theorem Ffar_lipschitz_on_ball {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs_gt : (d : ℝ) - 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (x : Fin N → S d)
      (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (_hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
      {L R_cut : ℝ}, 1 ≤ L → 4 * L ≤ R_cut → hAnom d N x * L ≤ 2 →
      ∀ u ∈ Metric.closedBall (0 : Ed d) L, ∀ v ∈ Metric.closedBall (0 : Ed d) L,
        |Ffar d N s x (by omega) z U R_cut u - Ffar d N s x (by omega) z U R_cut v| ≤
          C * R_cut ^ ((d : ℝ) - s - 1) * ‖u - v‖ := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C1, hC1, hsing⟩ := single_far_lipschitz (d := d) hs0
  obtain ⟨C2, hC2, hdyad⟩ := dyadic_far_sum_le hd hs_gt
  refine ⟨C1 * C2, by positivity, ?_⟩
  intro N hN x z U hU L R_cut hL hRc hLh u hu v hv
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  have hK : 0 < KAnom d N x := KAnom_pos (by omega) (by omega) x
  have hdiff : Ffar d N s x (by omega) z U R_cut u - Ffar d N s x (by omega) z U R_cut v =
      (1 / KAnom d N x) * ∑ i ∈ farIdx d N x z R_cut,
        (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
          h ^ s * ‖stereo z U h v - (x i : Amb d)‖ ^ (-s)) := by
    unfold Ffar
    rw [← mul_sub, show ((∑ i ∈ farIdx d N x z R_cut, ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)) -
        anchorPot s x (by omega)) -
      ((∑ i ∈ farIdx d N x z R_cut, ‖stereo z U h v - (x i : Amb d)‖ ^ (-s)) -
        anchorPot s x (by omega)) =
      ∑ i ∈ farIdx d N x z R_cut,
        (‖stereo z U h u - (x i : Amb d)‖ ^ (-s) - ‖stereo z U h v - (x i : Amb d)‖ ^ (-s)) by
        rw [sub_sub_sub_cancel_right, Finset.sum_sub_distrib]]
    rw [show hAnom d N x ^ s / KAnom d N x = (1 / KAnom d N x) * h ^ s by ring, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / KAnom d N x)]
  calc (1 / KAnom d N x) *
        |∑ i ∈ farIdx d N x z R_cut,
          (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
            h ^ s * ‖stereo z U h v - (x i : Amb d)‖ ^ (-s))|
      ≤ (1 / KAnom d N x) *
          ∑ i ∈ farIdx d N x z R_cut,
            |h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
              h ^ s * ‖stereo z U h v - (x i : Amb d)‖ ^ (-s)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / KAnom d N x) *
          ∑ i ∈ farIdx d N x z R_cut,
            (C1 * (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1) * ‖u - v‖) := by
        gcongr with i hi
        simp only [farIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hgt : 4 * L * h < ‖(x i : Amb d) - (z : Amb d)‖ := by nlinarith
        exact hsing z U hU hh (by linarith) hLh (x i) hgt u hu v hv
    _ = C1 * ((1 / KAnom d N x) *
          ∑ i ∈ farIdx d N x z R_cut, (‖(x i : Amb d) - (z : Amb d)‖ / h) ^ (-s - 1)) *
            ‖u - v‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ C1 * (C2 * R_cut ^ ((d : ℝ) - s - 1)) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdyad N hN x z (by linarith : 1 ≤ R_cut)) hC1.le) (norm_nonneg _)
    _ = C1 * C2 * R_cut ^ ((d : ℝ) - s - 1) * ‖u - v‖ := by ring

/-! ### 3. Near-Field `L^1` and High-Cut Truncation Error Bounds (§2 & §3) -/

private lemma stereoInv_norm_and_weight_of_near {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h R : ℝ} (hh : 0 < h) (hRh : R * h ≤ 1)
    {y : S d} (hy : ‖(y : Amb d) - (z : Amb d)‖ ≤ R * h) :
    (y : Amb d) ≠ -(z : Amb d) ∧
    stereoWeight h (stereoInv z U h (y : Amb d)) ≤ 2 ∧
    ‖stereoInv z U h (y : Amb d)‖ ≤ 2 * R := by
  have h1 : ‖(y : Amb d) - (z : Amb d)‖ ≤ 1 := hy.trans hRh
  have hanti : (y : Amb d) ≠ -(z : Amb d) := by
    intro hneg
    have hnorm : ‖(y : Amb d) - (z : Amb d)‖ = 2 := by
      rw [hneg, show -(z : Amb d) - (z : Amb d) = (-2 : ℝ) • (z : Amb d) by module,
        norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num,
        show ‖(z : Amb d)‖ = 1 by simp, mul_one]
    linarith
  have hc_ge : 1 / 2 ≤ ⟪(y : Amb d), (z : Amb d)⟫ := by
    have hsq := norm_sub_sq_on_sphere y z
    have : ‖(y : Amb d) - (z : Amb d)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((y : Amb d) - (z : Amb d))]
    linarith
  have hbw : stereoWeight h (stereoInv z U h (y : Amb d)) ≤ 2 := by
    rw [stereoWeight_stereoInv z U hU hh hanti]
    calc Real.sqrt (2 / (1 + ⟪(y : Amb d), (z : Amb d)⟫))
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by
          rw [div_le_iff₀ (by linarith)]; linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_inv : ‖stereoInv z U h (y : Amb d)‖ ≤ 2 * R := by
    have hdist := stereo_dist_center z U hU hh (stereoInv z U h (y : Amb d))
    rw [stereo_stereoInv z U hU hh hanti] at hdist
    have hbw_pos : 0 < stereoWeight h (stereoInv z U h (y : Amb d)) := stereoWeight_pos _ _
    rw [eq_div_iff hbw_pos.ne'] at hdist
    have hdiv : ‖(y : Amb d) - (z : Amb d)‖ / h ≤ R := by rw [div_le_iff₀ hh]; exact hy
    have hdiv_nn : 0 ≤ ‖(y : Amb d) - (z : Amb d)‖ / h := div_nonneg (norm_nonneg _) hh.le
    nlinarith
  exact ⟨hanti, hbw, hnorm_inv⟩

/-- `L^1` integrability and integral bound for `Fnear` on `ball 0 L` (§2). -/
lemma Fnear_integrable_and_integral_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_hN : 1 ≤ N) (x : Fin N → S d)
      (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (_hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
      {L R_cut : ℝ}, 1 ≤ L → 1 ≤ R_cut → R_cut * hAnom d N x ≤ 1 → hAnom d N x * L ≤ 2 →
      IntegrableOn (Fnear d N s x z U R_cut) (Metric.ball (0 : Ed d) L) volume ∧
      ∫ u in Metric.ball (0 : Ed d) L, Fnear d N s x z U R_cut u ≤
        C * R_cut ^ d * (L + 2 * R_cut) ^ ((d : ℝ) - s) := by
  obtain ⟨Cp, hCp, hpack⟩ := card_closedBall_le_of_hAnom hd
  let I1 : ℝ := ∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-s)
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨Cp * (4 : ℝ) ^ s * (I1 + 1), by positivity, ?_⟩
  intro N hN x z U hU L R_cut hL hRc hRch hLh
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  have hK : 0 < KAnom d N x := KAnom_pos (by omega) (by omega) x
  have hsingle : ∀ i ∈ nearIdx d N x z R_cut,
      IntegrableOn (fun u : Ed d => h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s))
        (Metric.ball (0 : Ed d) L) volume ∧
      ∫ u in Metric.ball (0 : Ed d) L, h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) ≤
        (4 : ℝ) ^ s * (L + 2 * R_cut) ^ ((d : ℝ) - s) * I1 := by
    intro i hi
    simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hanti, hbw_zi, hnorm_zi⟩ :=
      stereoInv_norm_and_weight_of_near z U hU hh hRch hi
    set zi : Ed d := stereoInv z U h (x i : Amb d)
    have hpt_le : ∀ u ∈ Metric.ball (0 : Ed d) L,
        h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) ≤ (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s) := by
      intro u hu
      have huL : ‖u‖ < L := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hbw_u : stereoWeight h u ≤ 2 := by
        unfold stereoWeight
        calc Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4)
            ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by
              have h1 : h * ‖u‖ ≤ 2 := by nlinarith
              have h2 : h ^ 2 * ‖u‖ ^ 2 ≤ 4 := by
                have := mul_nonneg hh.le (norm_nonneg u)
                nlinarith
              linarith)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hch := stereo_chord_dist z U hU hh u zi
      rw [stereo_stereoInv z U hU hh hanti] at hch
      have hst_eq : h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) =
          (‖stereo z U h u - (x i : Amb d)‖ / h) ^ (-s) := by
        rw [Real.div_rpow (norm_nonneg _) hh.le, Real.rpow_neg hh.le, div_inv_eq_mul, mul_comm]
      rw [hst_eq, hch, Real.div_rpow (norm_nonneg _) (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _)).le,
        Real.rpow_neg (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _)).le, div_inv_eq_mul, mul_comm]
      have hprod_le : stereoWeight h u * stereoWeight h zi ≤ 4 := by
        nlinarith [stereoWeight_pos h u, stereoWeight_pos h zi]
      have hpow_le : (stereoWeight h u * stereoWeight h zi) ^ s ≤ (4 : ℝ) ^ s :=
        Real.rpow_le_rpow (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _)).le hprod_le hs0.le
      exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (norm_nonneg _) _)
    have hdom : IntegrableOn (fun u : Ed d => (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s))
        (Metric.ball (0 : Ed d) L) volume := by
      have hsub : Metric.ball (0 : Ed d) L ⊆ Metric.ball zi (L + 2 * R_cut) := by
        intro u hu
        rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
        rw [sub_zero] at hu
        calc ‖u - zi‖ ≤ ‖u‖ + ‖zi‖ := norm_sub_le u zi
          _ < L + 2 * R_cut := by linarith
      have htr : IntegrableOn (fun u : Ed d => ‖u - zi‖ ^ (-s))
          (Metric.ball zi (L + 2 * R_cut)) volume := by
        have h1 := Part3aFracOp.integrableOn_norm_rpow_ball (d := d) (p := s) hsd (by positivity : 0 < L + 2 * R_cut)
        have hmp := measurePreserving_sub_right (volume : Measure (Ed d)) zi
        have hind : Integrable (Set.indicator (Metric.ball 0 (L + 2 * R_cut)) (fun v : Ed d => ‖v‖ ^ (-s))) volume :=
          IntegrableOn.integrable_indicator h1 measurableSet_ball
        have hind' := (hmp.integrable_comp_emb (measurableEmbedding_subRight zi)).mpr hind
        have heq : (Set.indicator (Metric.ball 0 (L + 2 * R_cut)) (fun v : Ed d => ‖v‖ ^ (-s))) ∘ (fun u => u - zi) =
            Set.indicator (Metric.ball zi (L + 2 * R_cut)) (fun u : Ed d => ‖u - zi‖ ^ (-s)) := by
          ext u
          by_cases hu : u ∈ Metric.ball zi (L + 2 * R_cut)
          · have h' : u - zi ∈ Metric.ball (0 : Ed d) (L + 2 * R_cut) := by simpa [Metric.mem_ball, dist_eq_norm] using hu
            simp [Set.indicator_of_mem hu, Set.indicator_of_mem h']
          · have h' : u - zi ∉ Metric.ball (0 : Ed d) (L + 2 * R_cut) := by simpa [Metric.mem_ball, dist_eq_norm] using hu
            simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem h']
        rw [heq, integrable_indicator_iff measurableSet_ball] at hind'
        exact hind'
      exact (htr.mono_set hsub).const_mul ((4 : ℝ) ^ s)
    have hmeas_i : Measurable (fun u : Ed d => h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)) :=
      measurable_const.mul ((((stereo_contDiff z U h).continuous.sub continuous_const).norm).measurable.pow_const (-s))
    have hint_i : IntegrableOn (fun u : Ed d => h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s))
        (Metric.ball (0 : Ed d) L) volume := by
      refine hdom.mono' hmeas_i.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (norm_nonneg _) _))]
      exact hpt_le u hu
    refine ⟨hint_i, ?_⟩
    have hsub : Metric.ball (0 : Ed d) L ⊆ Metric.ball zi (L + 2 * R_cut) := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      rw [sub_zero] at hu
      calc ‖u - zi‖ ≤ ‖u‖ + ‖zi‖ := norm_sub_le u zi
        _ < L + 2 * R_cut := by linarith
    have htr_int : IntegrableOn (fun u : Ed d => ‖u - zi‖ ^ (-s))
        (Metric.ball zi (L + 2 * R_cut)) volume := by
      have h1 := Part3aFracOp.integrableOn_norm_rpow_ball (d := d) (p := s) hsd (by positivity : 0 < L + 2 * R_cut)
      have hmp := measurePreserving_sub_right (volume : Measure (Ed d)) zi
      have hind : Integrable (Set.indicator (Metric.ball 0 (L + 2 * R_cut)) (fun v : Ed d => ‖v‖ ^ (-s))) volume :=
        IntegrableOn.integrable_indicator h1 measurableSet_ball
      have hind' := (hmp.integrable_comp_emb (measurableEmbedding_subRight zi)).mpr hind
      have heq : (Set.indicator (Metric.ball 0 (L + 2 * R_cut)) (fun v : Ed d => ‖v‖ ^ (-s))) ∘ (fun u => u - zi) =
          Set.indicator (Metric.ball zi (L + 2 * R_cut)) (fun u : Ed d => ‖u - zi‖ ^ (-s)) := by
        ext u
        by_cases hu : u ∈ Metric.ball zi (L + 2 * R_cut)
        · have h' : u - zi ∈ Metric.ball (0 : Ed d) (L + 2 * R_cut) := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          simp [Set.indicator_of_mem hu, Set.indicator_of_mem h']
        · have h' : u - zi ∉ Metric.ball (0 : Ed d) (L + 2 * R_cut) := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem h']
      rw [heq, integrable_indicator_iff measurableSet_ball] at hind'
      exact hind'
    have htr_eval : ∫ u in Metric.ball zi (L + 2 * R_cut), ‖u - zi‖ ^ (-s) =
        (L + 2 * R_cut) ^ ((d : ℝ) - s) * I1 := by
      have hpre : (fun u : Ed d => u - zi) ⁻¹' Metric.ball 0 (L + 2 * R_cut) =
          Metric.ball zi (L + 2 * R_cut) := by
        ext u; simp [Metric.mem_ball, dist_eq_norm]
      rw [← hpre, (measurePreserving_sub_right volume zi).setIntegral_preimage_emb
        (measurableEmbedding_subRight zi) (fun v : Ed d => ‖v‖ ^ (-s))]
      exact Part3aFracOp.setIntegral_norm_rpow_ball (d := d) (p := s) (by positivity)
    calc ∫ u in Metric.ball (0 : Ed d) L, h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)
        ≤ ∫ u in Metric.ball (0 : Ed d) L, (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s) :=
          setIntegral_mono_on hint_i hdom measurableSet_ball hpt_le
      _ = (4 : ℝ) ^ s * ∫ u in Metric.ball (0 : Ed d) L, ‖u - zi‖ ^ (-s) :=
          integral_const_mul _ _
      _ ≤ (4 : ℝ) ^ s * ∫ u in Metric.ball zi (L + 2 * R_cut), ‖u - zi‖ ^ (-s) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set htr_int
              (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall hsub))
            (by positivity)
      _ = (4 : ℝ) ^ s * ((L + 2 * R_cut) ^ ((d : ℝ) - s) * I1) := by rw [htr_eval]
      _ = (4 : ℝ) ^ s * (L + 2 * R_cut) ^ ((d : ℝ) - s) * I1 := by ring
  have hFnear_eq : Fnear d N s x z U R_cut =
      fun u => (1 / KAnom d N x) * ∑ i ∈ nearIdx d N x z R_cut,
        h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) := by
    ext u; unfold Fnear; rw [← Finset.mul_sum]; ring
  rw [hFnear_eq]
  have hint_sum : IntegrableOn (fun u : Ed d => ∑ i ∈ nearIdx d N x z R_cut,
      h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)) (Metric.ball (0 : Ed d) L) volume :=
    integrable_finsetSum _ fun i hi => (hsingle i hi).1
  refine ⟨hint_sum.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i hi => (hsingle i hi).1]
  have hcard : ((nearIdx d N x z R_cut).card : ℝ) ≤ Cp * KAnom d N x * R_cut ^ d :=
    hpack N hN x z hRc
  calc (1 / KAnom d N x) * ∑ i ∈ nearIdx d N x z R_cut,
        ∫ u in Metric.ball (0 : Ed d) L, h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)
      ≤ (1 / KAnom d N x) * ∑ _i ∈ nearIdx d N x z R_cut,
          ((4 : ℝ) ^ s * (L + 2 * R_cut) ^ ((d : ℝ) - s) * I1) := by
        gcongr with i hi
        exact (hsingle i hi).2
    _ = (1 / KAnom d N x) * (((nearIdx d N x z R_cut).card : ℝ) *
          ((4 : ℝ) ^ s * (L + 2 * R_cut) ^ ((d : ℝ) - s) * I1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / KAnom d N x) * ((Cp * KAnom d N x * R_cut ^ d) *
          ((4 : ℝ) ^ s * (L + 2 * R_cut) ^ ((d : ℝ) - s) * I1)) := by gcongr
    _ = Cp * (4 : ℝ) ^ s * I1 * R_cut ^ d * (L + 2 * R_cut) ^ ((d : ℝ) - s) := by
        field_simp [hK.ne']
    _ ≤ Cp * (4 : ℝ) ^ s * (I1 + 1) * R_cut ^ d * (L + 2 * R_cut) ^ ((d : ℝ) - s) := by
        gcongr; linarith

/-- High-cut truncation error for `Fnear`: cutting each rescaled near kernel at height `H > 0`
incurs `L^1(ball 0 L)` error at most `C * R_cut^d * H ^ (-(d - s) / s)` (§3). -/
lemma Fnear_trunc_error_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_hN : 1 ≤ N) (x : Fin N → S d)
      (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (_hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
      {L R_cut H : ℝ}, 1 ≤ L → 1 ≤ R_cut → R_cut * hAnom d N x ≤ 1 → hAnom d N x * L ≤ 2 →
      0 < H →
      ∫ u in Metric.ball (0 : Ed d) L,
        ((1 / KAnom d N x) * ∑ i ∈ nearIdx d N x z R_cut,
          (hAnom d N x ^ s * ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s) -
            min H (hAnom d N x ^ s * ‖stereo z U (hAnom d N x) u - (x i : Amb d)‖ ^ (-s)))) ≤
        C * R_cut ^ d * H ^ (-((d : ℝ) - s) / s) := by
  obtain ⟨Cp, hCp, hpack⟩ := card_closedBall_le_of_hAnom hd
  let I1 : ℝ := ∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-s)
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨Cp * (4 : ℝ) ^ d * (I1 + 1), by positivity, ?_⟩
  intro N hN x z U hU L R_cut H hL hRc hRch hLh hH
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  have hK : 0 < KAnom d N x := KAnom_pos (by omega) (by omega) x
  let rH : ℝ := 4 * H ^ (-1 / s)
  have hrH_pos : 0 < rH := by positivity
  have hsingle : ∀ i ∈ nearIdx d N x z R_cut,
      IntegrableOn (fun u : Ed d =>
        h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
          min H (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)))
        (Metric.ball (0 : Ed d) L) volume ∧
      ∫ u in Metric.ball (0 : Ed d) L,
        (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
          min H (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s))) ≤
        (4 : ℝ) ^ d * H ^ (-((d : ℝ) - s) / s) * I1 := by
    intro i hi
    simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hanti, hbw_zi, _⟩ := stereoInv_norm_and_weight_of_near z U hU hh hRch hi
    set zi : Ed d := stereoInv z U h (x i : Amb d)
    have hpt_le : ∀ u ∈ Metric.ball (0 : Ed d) L,
        h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
          min H (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)) ≤
        (Metric.ball zi rH).indicator (fun u : Ed d => (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s)) u := by
      intro u hu
      have huL : ‖u‖ < L := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hbw_u : stereoWeight h u ≤ 2 := by
        unfold stereoWeight
        calc Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4)
            ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by
              have h1 : h * ‖u‖ ≤ 2 := by nlinarith
              have h2 : h ^ 2 * ‖u‖ ^ 2 ≤ 4 := by
                have := mul_nonneg hh.le (norm_nonneg u)
                nlinarith
              linarith)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hch := stereo_chord_dist z U hU hh u zi
      rw [stereo_stereoInv z U hU hh hanti] at hch
      have hst_eq : h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) =
          (stereoWeight h u * stereoWeight h zi) ^ s * ‖u - zi‖ ^ (-s) := by
        have h1 : h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) =
            (‖stereo z U h u - (x i : Amb d)‖ / h) ^ (-s) := by
          rw [Real.div_rpow (norm_nonneg _) hh.le, Real.rpow_neg hh.le, div_inv_eq_mul, mul_comm]
        rw [h1, hch, Real.div_rpow (norm_nonneg _) (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _)).le,
          Real.rpow_neg (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _)).le, div_inv_eq_mul, mul_comm]
      have hprod_le : (stereoWeight h u * stereoWeight h zi) ^ s ≤ (4 : ℝ) ^ s :=
        Real.rpow_le_rpow (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _)).le
          (by nlinarith [stereoWeight_pos h u, stereoWeight_pos h zi]) hs0.le
      have hval_le : h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) ≤ (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s) := by
        rw [hst_eq]; exact mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg (norm_nonneg _) _)
      by_cases hub : u ∈ Metric.ball zi rH
      · rw [Set.indicator_of_mem hub]
        have hmin_nn : 0 ≤ min H (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)) :=
          le_min hH.le (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (norm_nonneg _) _))
        linarith
      · rw [Set.indicator_of_notMem hub]
        have hge : rH ≤ ‖u - zi‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hub
        have hle_H : h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) ≤ H := by
          calc h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)
              ≤ (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s) := hval_le
            _ ≤ (4 : ℝ) ^ s * rH ^ (-s) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hrH_pos hge (by linarith)) (by positivity)
            _ = H := by
                simp only [rH]
                rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hH _).le,
                  ← Real.rpow_mul hH.le, show (-1 / s) * (-s) = 1 by field_simp [hs0.ne'],
                  Real.rpow_one, Real.rpow_neg (by norm_num)]
                field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) s).ne']
        rw [min_eq_right hle_H, sub_self]
    have htr_int : IntegrableOn (fun u : Ed d => ‖u - zi‖ ^ (-s)) (Metric.ball zi rH) volume := by
      have h1 := Part3aFracOp.integrableOn_norm_rpow_ball (d := d) (p := s) hsd hrH_pos
      have hmp := measurePreserving_sub_right (volume : Measure (Ed d)) zi
      have hind : Integrable (Set.indicator (Metric.ball 0 rH) (fun v : Ed d => ‖v‖ ^ (-s))) volume :=
        IntegrableOn.integrable_indicator h1 measurableSet_ball
      have hind' := (hmp.integrable_comp_emb (measurableEmbedding_subRight zi)).mpr hind
      have heq : (Set.indicator (Metric.ball 0 rH) (fun v : Ed d => ‖v‖ ^ (-s))) ∘ (fun u => u - zi) =
          Set.indicator (Metric.ball zi rH) (fun u : Ed d => ‖u - zi‖ ^ (-s)) := by
        ext u
        by_cases hu : u ∈ Metric.ball zi rH
        · have h' : u - zi ∈ Metric.ball (0 : Ed d) rH := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          simp [Set.indicator_of_mem hu, Set.indicator_of_mem h']
        · have h' : u - zi ∉ Metric.ball (0 : Ed d) rH := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem h']
      rw [heq, integrable_indicator_iff measurableSet_ball] at hind'
      exact hind'
    have hdom_all : Integrable (Set.indicator (Metric.ball zi rH) (fun u : Ed d => (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s)))
        volume :=
      IntegrableOn.integrable_indicator (htr_int.const_mul ((4 : ℝ) ^ s)) measurableSet_ball
    have hmeas_i : Measurable (fun u : Ed d =>
        h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
          min H (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s))) := by
      have hm : Measurable (fun u : Ed d => h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)) :=
        measurable_const.mul ((((stereo_contDiff z U h).continuous.sub continuous_const).norm).measurable.pow_const (-s))
      exact hm.sub (measurable_const.min hm)
    have hint_i : IntegrableOn (fun u : Ed d =>
        h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
          min H (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)))
        (Metric.ball (0 : Ed d) L) volume := by
      refine hdom_all.integrableOn.mono' hmeas_i.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
      exact hpt_le u hu
    refine ⟨hint_i, ?_⟩
    have htr_eval : ∫ u in Metric.ball zi rH, ‖u - zi‖ ^ (-s) = rH ^ ((d : ℝ) - s) * I1 := by
      have hpre : (fun u : Ed d => u - zi) ⁻¹' Metric.ball 0 rH = Metric.ball zi rH := by
        ext u; simp [Metric.mem_ball, dist_eq_norm]
      rw [← hpre, (measurePreserving_sub_right volume zi).setIntegral_preimage_emb
        (measurableEmbedding_subRight zi) (fun v : Ed d => ‖v‖ ^ (-s))]
      exact Part3aFracOp.setIntegral_norm_rpow_ball (d := d) (p := s) hrH_pos
    have hpow_eval : (4 : ℝ) ^ s * rH ^ ((d : ℝ) - s) = (4 : ℝ) ^ d * H ^ (-((d : ℝ) - s) / s) := by
      simp only [rH]
      rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hH _).le,
        ← Real.rpow_mul hH.le, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        show s + ((d : ℝ) - s) = (d : ℝ) by ring, Real.rpow_natCast]
      congr 2; ring
    calc ∫ u in Metric.ball (0 : Ed d) L,
          (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)))
        ≤ ∫ u in Metric.ball (0 : Ed d) L,
            (Metric.ball zi rH).indicator (fun u : Ed d => (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s)) u :=
          setIntegral_mono_on hint_i hdom_all.integrableOn measurableSet_ball hpt_le
      _ ≤ ∫ u : Ed d,
            (Metric.ball zi rH).indicator (fun u : Ed d => (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s)) u :=
          setIntegral_le_integral hdom_all (ae_of_all _ fun u =>
            Set.indicator_nonneg (fun _ _ => by positivity) u)
      _ = ∫ u in Metric.ball zi rH, (4 : ℝ) ^ s * ‖u - zi‖ ^ (-s) :=
          integral_indicator measurableSet_ball
      _ = (4 : ℝ) ^ s * (rH ^ ((d : ℝ) - s) * I1) := by rw [integral_const_mul, htr_eval]
      _ = (4 : ℝ) ^ d * H ^ (-((d : ℝ) - s) / s) * I1 := by rw [← mul_assoc, hpow_eval]
  rw [integral_const_mul, integral_finsetSum _ fun i hi => (hsingle i hi).1]
  have hcard : ((nearIdx d N x z R_cut).card : ℝ) ≤ Cp * KAnom d N x * R_cut ^ d :=
    hpack N hN x z hRc
  calc (1 / KAnom d N x) * ∑ i ∈ nearIdx d N x z R_cut,
        ∫ u in Metric.ball (0 : Ed d) L,
          (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)))
      ≤ (1 / KAnom d N x) * ∑ _i ∈ nearIdx d N x z R_cut,
          ((4 : ℝ) ^ d * H ^ (-((d : ℝ) - s) / s) * I1) := by
        gcongr with i hi; exact (hsingle i hi).2
    _ = (1 / KAnom d N x) * (((nearIdx d N x z R_cut).card : ℝ) *
          ((4 : ℝ) ^ d * H ^ (-((d : ℝ) - s) / s) * I1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / KAnom d N x) * ((Cp * KAnom d N x * R_cut ^ d) *
          ((4 : ℝ) ^ d * H ^ (-((d : ℝ) - s) / s) * I1)) := by gcongr
    _ = Cp * (4 : ℝ) ^ d * I1 * R_cut ^ d * H ^ (-((d : ℝ) - s) / s) := by
        field_simp [hK.ne']
    _ ≤ Cp * (4 : ℝ) ^ d * (I1 + 1) * R_cut ^ d * H ^ (-((d : ℝ) - s) / s) := by
        gcongr; linarith

/-! ### 4. Uniform Pointwise Bound on `Ffar` and Local `L^1` Bound on `Fpot` (§2) -/

/-- Uniform pointwise bound on `Ffar` on `closedBall 0 L` (§2). -/
theorem Ffar_abs_le_on_ball {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 2 ≤ N) (x : Fin N → S d),
      IsMinimizer d s N x →
      ∀ (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (_hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
        {L R_cut : ℝ}, 4 ≤ L → 4 * L ≤ R_cut → R_cut * hAnom d N x ≤ 1 →
        ∀ u ∈ Metric.closedBall (0 : Ed d) L,
          |Ffar d N s x (by omega) z U R_cut u| ≤
            C * (R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
              R_cut ^ ((d : ℝ) - s - 1) * L) := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨Cfl, hCfl, hlip⟩ := Ffar_lipschitz_on_ball hd hs_gt
  obtain ⟨Cnr, hCnr, hnear⟩ := Fnear_integrable_and_integral_le hd hs0 hsd
  have hvol_pos : 0 < (volume (Metric.ball (0 : Ed d) 1)).toReal := by
    have hpos : 0 < volume (Metric.ball (0 : Ed d) 1) := Metric.measure_ball_pos volume 0 zero_lt_one
    have hne : volume (Metric.ball (0 : Ed d) 1) ≠ ∞ := measure_ball_lt_top.ne
    exact ENNReal.toReal_pos hpos.ne' hne
  let V1 : ℝ := (volume (Metric.ball (0 : Ed d) 1)).toReal
  refine ⟨max (Cnr / V1) (3 * Cfl), by positivity, ?_⟩
  intro N hN x hmin z U hU L R_cut hL hRc hRch u hu
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  have hLh : h * L ≤ 2 := by nlinarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hRc1 : (1 : ℝ) ≤ R_cut := by linarith
  -- Upper bound on Ffar(0): pick particle x_i within 2 * h of z (coarse covering)
  have hF0_up : Ffar d N s x (by omega) z U R_cut 0 ≤ 4 * Cfl * R_cut ^ ((d : ℝ) - s - 1) := by
    have hcov := card_closedBall_ge_one_of_gt_hAnom hd (by omega) x z (r := 2 * h) (by linarith)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcov)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi_near : i ∈ nearIdx d N x z R_cut := by
      simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      have : 2 * h ≤ R_cut * h := by nlinarith
      linarith
    obtain ⟨hanti, _, hzi_norm⟩ :=
      stereoInv_norm_and_weight_of_near z U hU hh (by nlinarith : 2 * h ≤ 1) hi
    set zi : Ed d := stereoInv z U h (x i : Amb d)
    have hzi_mem : zi ∈ Metric.closedBall (0 : Ed d) L := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have h0_mem : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) L :=
      Metric.mem_closedBall_self (by linarith)
    have hzi_le0 := Ffar_le_zero_of_near (by omega) s (by omega) x z U hU R_cut hi_near hanti
    have hdiff := hlip N (by omega) x z U hU hL1 hRc hLh 0 h0_mem zi hzi_mem
    have hdist_le : ‖(0 : Ed d) - zi‖ ≤ 4 := by rw [zero_sub, norm_neg]; linarith
    have h1 := (abs_le.mp hdiff).2
    have h2 : Cfl * R_cut ^ ((d : ℝ) - s - 1) * ‖(0 : Ed d) - zi‖ ≤
        4 * Cfl * R_cut ^ ((d : ℝ) - s - 1) := by
      have : 0 ≤ Cfl * R_cut ^ ((d : ℝ) - s - 1) := by positivity
      nlinarith
    linarith
  -- Lower bound on Ffar(0): integrate Fnear + Ffar ≥ 0 over ball 0 1
  have hF0_lo : -(Cnr / V1 * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
      Cfl * R_cut ^ ((d : ℝ) - s - 1)) ≤ Ffar d N s x (by omega) z U R_cut 0 := by
    have hnr := hnear N (by omega) x z U hU le_rfl hRc1 hRch (by nlinarith)
    have hae_nonneg : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Ed d) 1)),
        -(Ffar d N s x (by omega) z U R_cut 0) ≤
          Fnear d N s x z U R_cut w + Cfl * R_cut ^ ((d : ℝ) - s - 1) := by
      -- Only finitely many points w map to {x_j}
      have hbad_null : volume {w : Ed d | ∃ j : Fin N, stereoS z U hU h w = x j} = 0 := by
        have hsub : {w : Ed d | ∃ j : Fin N, stereoS z U hU h w = x j} ⊆
            ⋃ j : Fin N, {stereoInv z U h (x j : Amb d)} := by
          intro w ⟨j, hj⟩
          refine Set.mem_iUnion.mpr ⟨j, Set.mem_singleton_iff.mpr ?_⟩
          have h1 : stereo z U h w = (x j : Amb d) := congrArg Subtype.val hj
          rw [← h1, stereoInv_stereo z U hU hh w]
        refine le_antisymm ?_ bot_le
        have hvs : ∀ a : Ed d, volume ({a} : Set (Ed d)) = 0 :=
          fun a => Part3aFracOp.volume_singleton_ed (by omega) a
        calc volume {w : Ed d | ∃ j : Fin N, stereoS z U hU h w = x j}
            ≤ volume (⋃ j : Fin N, {stereoInv z U h (x j : Amb d)}) := measure_mono hsub
          _ ≤ ∑ j : Fin N, volume {stereoInv z U h (x j : Amb d)} := measure_iUnion_fintype_le _ _
          _ = 0 := by simp [hvs]
      have hgood : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Ed d) 1)),
          w ∈ Metric.ball (0 : Ed d) 1 ∧ ∀ j : Fin N, stereoS z U hU h w ≠ x j := by
        refine (ae_restrict_mem measurableSet_ball).and ?_
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        have hset : {w : Ed d | ¬ ∀ j : Fin N, stereoS z U hU h w ≠ x j} =
            {w : Ed d | ∃ j : Fin N, stereoS z U hU h w = x j} := by
          ext w; simp
        rw [hset]; exact hbad_null
      exact hgood.mono fun w ⟨hw1, hw_ne⟩ => by
        have hwL : w ∈ Metric.closedBall (0 : Ed d) L := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw1
          linarith
        have h0L : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) L := Metric.mem_closedBall_self (by linarith)
        have hFnn : 0 ≤ Fnear d N s x z U R_cut w + Ffar d N s x (by omega) z U R_cut w := by
          rw [← Fpot_stereo_eq_near_add_far s (by omega) x z U hU R_cut w]
          exact Fpot_nonneg (by omega) (by omega) hmin hw_ne
        have hlip_w := hlip N (by omega) x z U hU hL1 hRc hLh w hwL 0 h0L
        have hw_le1 : ‖w - 0‖ ≤ 1 := by
          rw [sub_zero]; exact (by simpa [Metric.mem_ball, dist_zero_right] using hw1 : ‖w‖ < 1).le
        have hlip_le : Cfl * R_cut ^ ((d : ℝ) - s - 1) * ‖w - 0‖ ≤ Cfl * R_cut ^ ((d : ℝ) - s - 1) := by
          have : 0 ≤ Cfl * R_cut ^ ((d : ℝ) - s - 1) := by positivity
          nlinarith
        linarith [(abs_le.mp hlip_w).2]
    have hint_rhs : IntegrableOn (fun w : Ed d =>
        Fnear d N s x z U R_cut w + Cfl * R_cut ^ ((d : ℝ) - s - 1))
        (Metric.ball (0 : Ed d) 1) volume :=
      hnr.1.add (integrableOn_const (by exact measure_ball_lt_top.ne))
    have hmono := integral_mono_ae (integrableOn_const (by exact measure_ball_lt_top.ne)) hint_rhs hae_nonneg
    rw [setIntegral_const, smul_eq_mul,
      integral_add hnr.1 (integrableOn_const (by exact measure_ball_lt_top.ne)),
      setIntegral_const, smul_eq_mul] at hmono
    change V1 * (-Ffar d N s x (by omega) z U R_cut 0) ≤
      (∫ w in Metric.ball (0 : Ed d) 1, Fnear d N s x z U R_cut w) +
        V1 * (Cfl * R_cut ^ ((d : ℝ) - s - 1)) at hmono
    have h1 : V1 * (-Ffar d N s x (by omega) z U R_cut 0) ≤
        Cnr * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
          V1 * (Cfl * R_cut ^ ((d : ℝ) - s - 1)) := by linarith [hnr.2]
    have h2 : -Ffar d N s x (by omega) z U R_cut 0 ≤
        Cnr / V1 * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
          Cfl * R_cut ^ ((d : ℝ) - s - 1) := by
      have hdiv := (le_div_iff₀ hvol_pos).mpr (by linarith :
        (-Ffar d N s x (by omega) z U R_cut 0) * V1 ≤
          Cnr * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
            V1 * (Cfl * R_cut ^ ((d : ℝ) - s - 1)))
      have hV1_ne : V1 ≠ 0 := hvol_pos.ne'
      have heq : (Cnr * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
            V1 * (Cfl * R_cut ^ ((d : ℝ) - s - 1))) / V1 =
          Cnr / V1 * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
            Cfl * R_cut ^ ((d : ℝ) - s - 1) := by field_simp [hV1_ne]
      linarith
    linarith
  -- Transfer from 0 to u ∈ closedBall 0 L using Ffar_lipschitz_on_ball
  have hlip_u := hlip N (by omega) x z U hU hL1 hRc hLh u hu 0 (Metric.mem_closedBall_self (by linarith))
  have huL : ‖u - 0‖ ≤ L := by rw [sub_zero]; simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hlip_u_le : |Ffar d N s x (by omega) z U R_cut u - Ffar d N s x (by omega) z U R_cut 0| ≤
      Cfl * R_cut ^ ((d : ℝ) - s - 1) * L :=
    hlip_u.trans (mul_le_mul_of_nonneg_left huL (by positivity))
  have hF0_abs : |Ffar d N s x (by omega) z U R_cut 0| ≤
      Cnr / V1 * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
        4 * Cfl * R_cut ^ ((d : ℝ) - s - 1) := by
    rw [abs_le]
    have hnn1 : 0 ≤ Cnr / V1 * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) := by positivity
    have hnn2 : 0 ≤ Cfl * R_cut ^ ((d : ℝ) - s - 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  have htri : |Ffar d N s x (by omega) z U R_cut u| ≤
      |Ffar d N s x (by omega) z U R_cut u - Ffar d N s x (by omega) z U R_cut 0| +
        |Ffar d N s x (by omega) z U R_cut 0| := by
    calc |Ffar d N s x (by omega) z U R_cut u|
        = |(Ffar d N s x (by omega) z U R_cut u - Ffar d N s x (by omega) z U R_cut 0) +
            Ffar d N s x (by omega) z U R_cut 0| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h4_le_L : 4 * Cfl * R_cut ^ ((d : ℝ) - s - 1) ≤ Cfl * R_cut ^ ((d : ℝ) - s - 1) * L := by
    have : 0 ≤ Cfl * R_cut ^ ((d : ℝ) - s - 1) := by positivity
    nlinarith
  have hcomb : |Ffar d N s x (by omega) z U R_cut u| ≤
      Cnr / V1 * R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) +
        2 * Cfl * R_cut ^ ((d : ℝ) - s - 1) * L := by linarith
  have hM1 : Cnr / V1 ≤ max (Cnr / V1) (3 * Cfl) := le_max_left _ _
  have hM2 : 2 * Cfl ≤ max (Cnr / V1) (3 * Cfl) := le_trans (by linarith) (le_max_right _ _)
  have hT1 : 0 ≤ R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) := by positivity
  have hT2 : 0 ≤ R_cut ^ ((d : ℝ) - s - 1) * L := by positivity
  calc |Ffar d N s x (by omega) z U R_cut u|
      ≤ Cnr / V1 * (R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s)) +
          (2 * Cfl) * (R_cut ^ ((d : ℝ) - s - 1) * L) := by linarith
    _ ≤ max (Cnr / V1) (3 * Cfl) * (R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s)) +
          max (Cnr / V1) (3 * Cfl) * (R_cut ^ ((d : ℝ) - s - 1) * L) := by gcongr
    _ = max (Cnr / V1) (3 * Cfl) *
          (R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) + R_cut ^ ((d : ℝ) - s - 1) * L) := by ring

/-- Main local `L^1` potential bound of §2: `sup_z h^(-d) ∫_{B(z, h)} Fpot d(surfMeasure d) ≤ C`. -/
theorem Fpot_unit_ball_integral_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 2 ≤ N) (x : Fin N → S d),
      IsMinimizer d s N x → hAnom d N x ≤ 1 / 16 →
      ∀ z : S d,
        IntegrableOn (Fpot s x (by omega))
          {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ hAnom d N x} (surfMeasure d) ∧
        (hAnom d N x) ^ (-(d : ℝ)) *
          ∫ y in {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ hAnom d N x},
            Fpot s x (by omega) y ∂(surfMeasure d) ≤ C := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨Cnr, hCnr, hnear⟩ := Fnear_integrable_and_integral_le hd hs0 hsd
  obtain ⟨Cfb, hCfb, hfar⟩ := Ffar_abs_le_on_ball hd hs_gt hsd
  let V4 : ℝ := (volume (Metric.ball (0 : Ed d) 4)).toReal
  have hV4_nn : 0 ≤ V4 := ENNReal.toReal_nonneg
  let C_out : ℝ := Cnr * (16 : ℝ) ^ d * (4 + 2 * 16 : ℝ) ^ ((d : ℝ) - s) +
    Cfb * ((16 : ℝ) ^ d * (1 + 2 * 16 : ℝ) ^ ((d : ℝ) - s) + (16 : ℝ) ^ ((d : ℝ) - s - 1) * 4) * V4
  refine ⟨C_out + 1, by positivity, ?_⟩
  intro N hN x hmin hsmall z
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  let U := tangentFrame z
  have hU := tangentFrame_ortho z
  -- Choose window L = 4, R_cut = 16 (since 16 * h ≤ 1)
  let cap : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ h}
  have hcap_meas : MeasurableSet cap :=
    measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
  let fcap : S d → ℝ := cap.indicator (Fpot s x (by omega))
  have hF_meas : Measurable (Fpot s x (by omega)) := by
    unfold Fpot totalPot
    refine (measurable_const.mul ((Finset.measurable_sum _ fun j _ =>
      ((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const (-s))).sub
      measurable_const)).div_const _
  have hfcap_meas : Measurable fcap := hF_meas.indicator hcap_meas
  -- Every u with stereoS u ∈ cap satisfies ‖u‖ < 4
  have hpre_sub : (fun u : Ed d => stereoS z U hU h u) ⁻¹' cap ⊆ Metric.ball (0 : Ed d) 4 := by
    intro u hu
    simp only [Set.mem_preimage, cap, Set.mem_ofPred_eq] at hu
    have h1 := stereo_dist_center z U hU hh u
    have hle : ‖stereo z U h u - (z : Amb d)‖ ≤ h := hu
    have hbw_le : stereoWeight h u ≤ 2 := by
      have hsq : 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≤ 4 := by
        have h2 : ‖u‖ ^ 2 / (1 + h ^ 2 * ‖u‖ ^ 2 / 4) ≤ 1 := by
          have : (‖u‖ / stereoWeight h u) ^ 2 ≤ 1 := by
            rw [← h1, div_pow]
            have : ‖stereo z U h u - (z : Amb d)‖ ^ 2 ≤ h ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
            exact (div_le_one (pow_pos hh 2)).mpr this
          rwa [div_pow, stereoWeight_sq] at this
        have hden : 0 < 1 + h ^ 2 * ‖u‖ ^ 2 / 4 := by positivity
        rw [div_le_iff₀ hden] at h2
        have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith [sq_nonneg ‖u‖]
      unfold stereoWeight
      calc Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsq
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hu_le : ‖u‖ ≤ 2 := by
      have hbw_pos : 0 < stereoWeight h u := stereoWeight_pos h u
      have hdiv : ‖u‖ / stereoWeight h u ≤ 1 := by
        rw [← h1, div_le_one hh]; exact hle
      rw [div_le_iff₀ hbw_pos] at hdiv
      linarith
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  -- Dominating function on Ed d supported on ball 0 4
  let Bfar : ℝ := Cfb * ((16 : ℝ) ^ d * (1 + 2 * 16 : ℝ) ^ ((d : ℝ) - s) +
    (16 : ℝ) ^ ((d : ℝ) - s - 1) * 4)
  have hBfar_nn : 0 ≤ Bfar := by positivity
  have hnr4 := hnear N (by omega) x z U hU (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 16)
    (by linarith) (by linarith)
  have hdom_int : Integrable (Set.indicator (Metric.ball (0 : Ed d) 4)
      (fun u : Ed d => Fnear d N s x z U 16 u + Bfar)) volume :=
    (hnr4.1.add (integrableOn_const measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hpt_bound : ∀ u : Ed d,
      ‖fcap (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))‖ ≤
        (Metric.ball (0 : Ed d) 4).indicator (fun u : Ed d => Fnear d N s x z U 16 u + Bfar) u := by
    intro u
    by_cases hu : stereoS z U hU h u ∈ cap
    · have hu4 : u ∈ Metric.ball (0 : Ed d) 4 := hpre_sub hu
      rw [Set.indicator_of_mem hu4]
      have hwt_le1 : (stereoWeight h u) ^ (-2 * (d : ℝ)) ≤ 1 := by
        have hbw1 : 1 ≤ stereoWeight h u := by
          unfold stereoWeight
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) :=
                Real.sqrt_le_sqrt (by linarith [show 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 by positivity])
        exact Real.rpow_le_one_of_one_le_of_nonpos hbw1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have hwt_nn : 0 ≤ (stereoWeight h u) ^ (-2 * (d : ℝ)) :=
        Real.rpow_nonneg (stereoWeight_pos h u).le _
      have hfar_u : |Ffar d N s x (by omega) z U 16 u| ≤ Bfar :=
        hfar N hN x hmin z U hU le_rfl (by norm_num) (by linarith) u (Metric.ball_subset_closedBall hu4)
      have hfcap_val : fcap (stereoS z U hU h u) =
          Fnear d N s x z U 16 u + Ffar d N s x (by omega) z U 16 u := by
        simp only [fcap, Set.indicator_of_mem hu]
        exact Fpot_stereo_eq_near_add_far s (by omega) x z U hU 16 u
      rw [hfcap_val, Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt_nn]
      calc |Fnear d N s x z U 16 u + Ffar d N s x (by omega) z U 16 u| *
              (stereoWeight h u) ^ (-2 * (d : ℝ))
          ≤ |Fnear d N s x z U 16 u + Ffar d N s x (by omega) z U 16 u| * 1 :=
            mul_le_mul_of_nonneg_left hwt_le1 (abs_nonneg _)
        _ = |Fnear d N s x z U 16 u + Ffar d N s x (by omega) z U 16 u| := mul_one _
        _ ≤ |Fnear d N s x z U 16 u| + |Ffar d N s x (by omega) z U 16 u| := abs_add_le _ _
        _ = Fnear d N s x z U 16 u + |Ffar d N s x (by omega) z U 16 u| := by
            rw [abs_of_nonneg (Fnear_nonneg (by omega) s (by omega) x z U 16 u)]
        _ ≤ Fnear d N s x z U 16 u + Bfar := by linarith
    · simp only [fcap, Set.indicator_of_notMem hu, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun w _ => add_nonneg (Fnear_nonneg (by omega) s (by omega) x z U 16 w) hBfar_nn) u
  -- Pull back integrability from Ed d to S d using stereo_change_of_var_lintegral
  have hfcap_int : Integrable fcap (surfMeasure d) := by
    refine ⟨hfcap_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hlint := stereo_change_of_var_lintegral hd z U hU hh (f := fun y => (‖fcap y‖ₑ))
      hfcap_meas.eNorm
    have hpull_lt : ∫⁻ u : Ed d, (‖fcap (stereoS z U hU h u)‖ₑ) *
        ENNReal.ofReal ((stereoWeight h u) ^ (-2 * (d : ℝ))) ∂volume < ∞ := by
      have heq_e : ∀ u : Ed d,
          (‖fcap (stereoS z U hU h u)‖ₑ) * ENNReal.ofReal ((stereoWeight h u) ^ (-2 * (d : ℝ))) =
          ‖fcap (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))‖ₑ := by
        intro u
        rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (stereoWeight_pos h u).le _)]
      simp_rw [heq_e]
      calc ∫⁻ u : Ed d, ‖fcap (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))‖ₑ ∂volume
          ≤ ∫⁻ u : Ed d, ‖(Metric.ball (0 : Ed d) 4).indicator
              (fun w : Ed d => Fnear d N s x z U 16 w + Bfar) u‖ₑ ∂volume := by
            refine lintegral_mono fun u => ?_
            have h1 := hpt_bound u
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _ ▸ h1).trans (le_abs_self _))
        _ < ∞ := hdom_int.2
    have hhd_pos : 0 < ENNReal.ofReal (h ^ (-(d : ℝ))) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hh _)
    have hhd_ne_top : ENNReal.ofReal (h ^ (-(d : ℝ))) ≠ ∞ := ENNReal.ofReal_ne_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hhd_pos.ne'] at hlint
    exact hpull_lt.ne hlint.symm
  have hcov_int := stereo_change_of_var_integral hd z U hU hh hfcap_meas hfcap_int
  refine ⟨(integrable_indicator_iff hcap_meas).mp hfcap_int, ?_⟩
  rw [← integral_indicator hcap_meas]
  change h ^ (-(d : ℝ)) * ∫ y : S d, fcap y ∂(surfMeasure d) ≤ C_out + 1
  rw [hcov_int.2]
  calc ∫ u : Ed d, fcap (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) ∂volume
      ≤ ∫ u : Ed d, (Metric.ball (0 : Ed d) 4).indicator
          (fun w : Ed d => Fnear d N s x z U 16 w + Bfar) u ∂volume := by
        refine integral_mono hcov_int.1 hdom_int fun u => ?_
        exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hpt_bound u)
    _ = ∫ u in Metric.ball (0 : Ed d) 4, (Fnear d N s x z U 16 u + Bfar) ∂volume :=
        integral_indicator measurableSet_ball
    _ = (∫ u in Metric.ball (0 : Ed d) 4, Fnear d N s x z U 16 u ∂volume) + Bfar * V4 := by
        rw [integral_add hnr4.1 (integrableOn_const measure_ball_lt_top.ne),
          setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    _ ≤ C_out := by linarith [hnr4.2]
    _ ≤ C_out + 1 := by linarith

/-! ### 5. Weighted Spherical Tail Integral Bound (§7) -/

/-- Dyadic weighted spherical tail bound for `Fpot` outside radius `T * h` (§7):
`h^(-d) ∫_{‖y - z‖ ≥ T h} (‖y - z‖ / h)^(-d - α) Fpot(y) d(surfMeasure y) ≤ C * T^(-α)`. -/
theorem Fpot_weighted_tail_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 2 ≤ N) (x : Fin N → S d),
      IsMinimizer d s N x → hAnom d N x ≤ 1 / 16 →
      ∀ (z : S d) {T : ℝ}, 2 ≤ T →
        IntegrableOn (fun y : S d =>
          (‖(y : Amb d) - (z : Amb d)‖ / hAnom d N x) ^ (-(d : ℝ) - ((d : ℝ) - s)) *
            Fpot s x (by omega) y)
          {y : S d | T * hAnom d N x ≤ ‖(y : Amb d) - (z : Amb d)‖} (surfMeasure d) ∧
        (hAnom d N x) ^ (-(d : ℝ)) *
          ∫ y in {y : S d | T * hAnom d N x ≤ ‖(y : Amb d) - (z : Amb d)‖},
            (‖(y : Amb d) - (z : Amb d)‖ / hAnom d N x) ^ (-(d : ℝ) - ((d : ℝ) - s)) *
              Fpot s x (by omega) y ∂(surfMeasure d) ≤
          C * T ^ (-((d : ℝ) - s)) := by
  let α : ℝ := (d : ℝ) - s
  have hα0 : 0 < α := by simp only [α]; linarith
  obtain ⟨Cloc, hCloc, hloc⟩ := Fpot_unit_ball_integral_le hd hs_gt hsd
  obtain ⟨Cpb, hCpb, hpack⟩ := packing_card_le_ball hd
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨Cpb * (2 : ℝ) ^ d * Cloc / (1 - q), by positivity, ?_⟩
  intro N hN x hmin hsmall z T hT
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  have hF_ae_nn : ∀ᵐ y ∂(surfMeasure d), 0 ≤ Fpot s x (by omega) y := by
    have hfin : ∀ j : Fin N, ∀ᵐ y ∂(surfMeasure d), y ≠ x j := by
      intro j
      rw [ae_iff, show {y : S d | ¬ y ≠ x j} = {x j} by ext y; simp]
      have h1 := sigma_singleton_eq_zero hd (x j)
      rw [sigma_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sphereArea_pos d))).ne'
    exact ((ae_all_iff.mpr hfin).mono fun y hy => Fpot_nonneg (by omega) (by omega) hmin hy)
  -- Cover the exterior {‖y - z‖ ≥ T h} by finitely many dyadic annuli A_m: T 2^m h ≤ ‖y - z‖ ≤ T 2^(m+1) h
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (T * h))
  have hpow_ge : 2 / h ≤ T * (2 : ℝ) ^ M := by
    have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h1 : 2 / h < T * (M : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < T * h)).mp hM
      rw [div_lt_iff₀ hh]; nlinarith
    nlinarith
  let Aset : ℕ → Set (S d) := fun m =>
    {y : S d | T * (2 : ℝ) ^ m * h ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧
      ‖(y : Amb d) - (z : Amb d)‖ ≤ T * (2 : ℝ) ^ (m + 1) * h}
  have hA_meas : ∀ m : ℕ, MeasurableSet (Aset m) := fun m =>
    (measurableSet_le measurable_const (continuous_subtype_val.sub continuous_const).norm.measurable).inter
      (measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const)
  have hF_meas : Measurable (Fpot s x (by omega)) := by
    unfold Fpot totalPot
    refine (measurable_const.mul ((Finset.measurable_sum _ fun j _ =>
      ((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const (-s))).sub
      measurable_const)).div_const _
  -- On each annulus A_m, cover by a maximal h-net of cardinality ≤ Cpb * (T 2^(m+1))^d
  have hann_bound : ∀ m : ℕ,
      IntegrableOn (fun y : S d =>
        (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y)
        (Aset m) (surfMeasure d) ∧
      h ^ (-(d : ℝ)) * ∫ y in Aset m,
        (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) ≤
        Cpb * (2 : ℝ) ^ d * Cloc * T ^ (-α) * q ^ m := by
    intro m
    by_cases hne : (Aset m).Nonempty
    · obtain ⟨P, hP_sub, hP_sep, hP_cov⟩ := exists_maximal_net hd (Aset m) hh (by linarith)
      have hP_card : (P.card : ℝ) ≤ Cpb * (T * (2 : ℝ) ^ (m + 1)) ^ d := by
        have hle_R : h ≤ T * (2 : ℝ) ^ (m + 1) * h := by
          have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
          have hT2 : (1 : ℝ) ≤ T * (2 : ℝ) ^ (m + 1) := by nlinarith
          nlinarith
        have h1 := hpack z h (T * (2 : ℝ) ^ (m + 1) * h) P hh (by linarith) hle_R
          (fun p hp => (hP_sub p hp).2) hP_sep
        rwa [mul_div_cancel_right₀ _ hh.ne'] at h1
      -- Cover Aset m by ⋃ p ∈ P, {y | ‖y - p‖ ≤ h}
      have hcov_ball : Aset m ⊆ ⋃ p ∈ P, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h} := by
        intro y hy
        obtain ⟨p, hp, hdist⟩ := hP_cov y hy
        exact Set.mem_biUnion hp (by simpa [Subtype.dist_eq, dist_eq_norm] using hdist.le)
      have hF_int_U : IntegrableOn (Fpot s x (by omega))
          (⋃ p ∈ P, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h}) (surfMeasure d) := by
        rw [integrableOn_finset_iUnion]
        intro p _
        exact (hloc N hN x hmin hsmall p).1
      have hF_int_Am : IntegrableOn (Fpot s x (by omega)) (Aset m) (surfMeasure d) :=
        hF_int_U.mono_set hcov_ball
      have hwt_le : ∀ y ∈ Aset m,
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) ≤ (T * (2 : ℝ) ^ m) ^ (-(d : ℝ) - α) := by
        intro y hy
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        rw [le_div_iff₀ hh]; exact hy.1
      have hprod_int : IntegrableOn (fun y : S d =>
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y)
          (Aset m) (surfMeasure d) := by
        have hmeas_w : Measurable (fun y : S d =>
            (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y) :=
          ((((continuous_subtype_val.sub continuous_const).norm.measurable.div_const h).pow_const _)).mul hF_meas
        refine (hF_int_Am.norm.const_mul ((T * (2 : ℝ) ^ m) ^ (-(d : ℝ) - α))).mono'
          hmeas_w.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (hA_meas m)] with y hy
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact mul_le_mul_of_nonneg_right (hwt_le y hy) (norm_nonneg _)
      refine ⟨hprod_int, ?_⟩
      have hF_sum : h ^ (-(d : ℝ)) * ∫ y in Aset m, Fpot s x (by omega) y ∂(surfMeasure d) ≤
          (P.card : ℝ) * Cloc := by
        have h1 : ∫ y in Aset m, Fpot s x (by omega) y ∂(surfMeasure d) ≤
            ∑ p ∈ P, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
              Fpot s x (by omega) y ∂(surfMeasure d) := by
          have hsub_le : ∫ y in Aset m, Fpot s x (by omega) y ∂(surfMeasure d) ≤
              ∫ y in ⋃ p ∈ P, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
                Fpot s x (by omega) y ∂(surfMeasure d) :=
            setIntegral_mono_set hF_int_U (ae_restrict_of_ae hF_ae_nn) (Filter.Eventually.of_forall hcov_ball)
          refine hsub_le.trans ?_
          clear hsub_le hF_int_Am hcov_ball hP_sub hP_sep hP_cov hP_card hF_int_U
          induction P using Finset.induction_on with
          | empty => simp
          | insert a Q ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            let Sa : Set (S d) := {y : S d | ‖(y : Amb d) - (a : Amb d)‖ ≤ h}
            let SQ : Set (S d) := ⋃ p ∈ Q, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h}
            have hIa : IntegrableOn (Fpot s x (by omega)) Sa (surfMeasure d) :=
              (hloc N hN x hmin hsmall a).1
            have hIQ : IntegrableOn (Fpot s x (by omega)) SQ (surfMeasure d) := by
              rw [integrableOn_finset_iUnion]; intro p _; exact (hloc N hN x hmin hsmall p).1
            have hSQ_m : MeasurableSet SQ :=
              Finset.measurableSet_biUnion Q fun p _ =>
                measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
            have hSa_m : MeasurableSet Sa :=
              measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
            have hunion : ∫ y in Sa ∪ SQ, Fpot s x (by omega) y ∂(surfMeasure d) ≤
                (∫ y in Sa, Fpot s x (by omega) y ∂(surfMeasure d)) +
                (∫ y in SQ, Fpot s x (by omega) y ∂(surfMeasure d)) := by
              have huni : Sa ∪ SQ = Sa ∪ (SQ \ Sa) := by ext y; simp
              rw [huni, setIntegral_union disjoint_sdiff_self_right (hSQ_m.diff hSa_m) hIa
                  (hIQ.mono_set Set.sdiff_subset)]
              have hle_diff : ∫ y in SQ \ Sa, Fpot s x (by omega) y ∂(surfMeasure d) ≤
                  ∫ y in SQ, Fpot s x (by omega) y ∂(surfMeasure d) :=
                setIntegral_mono_set hIQ (ae_restrict_of_ae hF_ae_nn) (Filter.Eventually.of_forall Set.sdiff_subset)
              linarith
            linarith
        calc h ^ (-(d : ℝ)) * ∫ y in Aset m, Fpot s x (by omega) y ∂(surfMeasure d)
            ≤ h ^ (-(d : ℝ)) * ∑ p ∈ P, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
                Fpot s x (by omega) y ∂(surfMeasure d) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hh.le _)
          _ = ∑ p ∈ P, h ^ (-(d : ℝ)) * ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
                Fpot s x (by omega) y ∂(surfMeasure d) := Finset.mul_sum _ _ _
          _ ≤ ∑ _p ∈ P, Cloc := Finset.sum_le_sum fun p _ => (hloc N hN x hmin hsmall p).2
          _ = (P.card : ℝ) * Cloc := by rw [Finset.sum_const, nsmul_eq_mul]
      have halg : (T * (2 : ℝ) ^ m) ^ (-(d : ℝ) - α) * (T * (2 : ℝ) ^ (m + 1)) ^ d =
          (2 : ℝ) ^ d * T ^ (-α) * q ^ m := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_pow,
          show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by rw [pow_succ]; ring,
          mul_pow, ← Real.rpow_natCast T d, ← Real.rpow_natCast ((2 : ℝ) ^ m) d,
          show q ^ m = ((2 : ℝ) ^ m) ^ (-α) by
            simp only [q]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]]
        have hT_comb : T ^ (-(d : ℝ) - α) * T ^ (d : ℝ) = T ^ (-α) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have h2_comb : ((2 : ℝ) ^ m) ^ (-(d : ℝ) - α) * ((2 : ℝ) ^ m) ^ (d : ℝ) =
            ((2 : ℝ) ^ m) ^ (-α) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        calc T ^ (-(d : ℝ) - α) * ((2 : ℝ) ^ m) ^ (-(d : ℝ) - α) *
              (T ^ (d : ℝ) * ((2 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ (d : ℝ)))
            = (2 : ℝ) ^ d * (T ^ (-(d : ℝ) - α) * T ^ (d : ℝ)) *
              (((2 : ℝ) ^ m) ^ (-(d : ℝ) - α) * ((2 : ℝ) ^ m) ^ (d : ℝ)) := by ring
          _ = (2 : ℝ) ^ d * T ^ (-α) * ((2 : ℝ) ^ m) ^ (-α) := by rw [hT_comb, h2_comb]
      calc h ^ (-(d : ℝ)) * ∫ y in Aset m,
            (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d)
          ≤ h ^ (-(d : ℝ)) * ∫ y in Aset m,
              (T * (2 : ℝ) ^ m) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_ae_restrict hprod_int (hF_int_Am.const_mul _) (by
                filter_upwards [ae_restrict_mem (hA_meas m), ae_restrict_of_ae hF_ae_nn] with y hy hyF
                exact mul_le_mul_of_nonneg_right (hwt_le y hy) hyF))
              (Real.rpow_nonneg hh.le _)
        _ = (T * (2 : ℝ) ^ m) ^ (-(d : ℝ) - α) *
              (h ^ (-(d : ℝ)) * ∫ y in Aset m, Fpot s x (by omega) y ∂(surfMeasure d)) := by
            rw [integral_const_mul]; ring
        _ ≤ (T * (2 : ℝ) ^ m) ^ (-(d : ℝ) - α) * ((P.card : ℝ) * Cloc) := by gcongr
        _ ≤ (T * (2 : ℝ) ^ m) ^ (-(d : ℝ) - α) * (Cpb * (T * (2 : ℝ) ^ (m + 1)) ^ d * Cloc) := by
            gcongr
        _ = Cpb * ((T * (2 : ℝ) ^ m) ^ (-(d : ℝ) - α) * (T * (2 : ℝ) ^ (m + 1)) ^ d) * Cloc := by
            ring
        _ = Cpb * (2 : ℝ) ^ d * Cloc * T ^ (-α) * q ^ m := by rw [halg]; ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨integrableOn_empty, by simp; positivity⟩
  -- Cover {‖y - z‖ ≥ T h} by ⋃ m ∈ range M, Aset m
  let tailSet : Set (S d) := {y : S d | T * h ≤ ‖(y : Amb d) - (z : Amb d)‖}
  have hcov_tail : tailSet ⊆ ⋃ m ∈ Finset.range M, Aset m := by
    intro y hy
    simp only [tailSet, Set.mem_ofPred_eq] at hy
    have hle2 : ‖(y : Amb d) - (z : Amb d)‖ ≤ 2 := norm_sub_le_two_on_sphere y z
    have hex : ∃ m : ℕ, ‖(y : Amb d) - (z : Amb d)‖ ≤ T * (2 : ℝ) ^ (m + 1) * h := by
      refine ⟨M, ?_⟩
      have h2m : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (M + 1) := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
      have h1 : ‖(y : Amb d) - (z : Amb d)‖ ≤ T * (2 : ℝ) ^ M * h := by
        calc ‖(y : Amb d) - (z : Amb d)‖ ≤ 2 := hle2
          _ = (2 / h) * h := by field_simp [hh.ne']
          _ ≤ T * (2 : ℝ) ^ M * h := mul_le_mul_of_nonneg_right hpow_ge hh.le
      nlinarith [mul_pos (by positivity : 0 < T) hh]
    classical
    let m₀ := Nat.find hex
    have hm₀_spec : ‖(y : Amb d) - (z : Amb d)‖ ≤ T * (2 : ℝ) ^ (m₀ + 1) * h := Nat.find_spec hex
    have hm₀_ge : T * (2 : ℝ) ^ m₀ * h ≤ ‖(y : Amb d) - (z : Amb d)‖ := by
      cases hm₀ : m₀ with
      | zero => simpa [hm₀] using hy
      | succ k =>
        have hnot := Nat.find_min hex (by change k < m₀; omega)
        push Not at hnot
        exact hnot.le
    have hm₀_lt : m₀ < M := by
      by_contra hge
      push Not at hge
      by_cases hzero : m₀ = 0
      · have hM0 : M = 0 := by omega
        subst hM0
        have h2 : 2 / (T * h) < 0 := by simpa using hM
        have : 0 < 2 / (T * h) := by positivity
        linarith
      · have hpred : ∃ k, m₀ = k + 1 := Nat.exists_eq_succ_of_ne_zero hzero
        obtain ⟨k, hk⟩ := hpred
        have hnot := Nat.find_min hex (by omega : k < m₀)
        push Not at hnot
        have h1 : ‖(y : Amb d) - (z : Amb d)‖ ≤ T * (2 : ℝ) ^ (k + 1) * h := by
          have hkM : M ≤ k + 1 := by omega
          have hpow_le : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hkM
          calc ‖(y : Amb d) - (z : Amb d)‖ ≤ 2 := hle2
            _ = (2 / h) * h := by field_simp [hh.ne']
            _ ≤ T * (2 : ℝ) ^ M * h := mul_le_mul_of_nonneg_right hpow_ge hh.le
            _ ≤ T * (2 : ℝ) ^ (k + 1) * h := by gcongr
        linarith
    exact Set.mem_biUnion (Finset.mem_range.mpr hm₀_lt) ⟨hm₀_ge, hm₀_spec⟩
  have hint_union : IntegrableOn (fun y : S d =>
      (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y)
      (⋃ m ∈ Finset.range M, Aset m) (surfMeasure d) := by
    rw [integrableOn_finset_iUnion]
    intro m _
    exact (hann_bound m).1
  refine ⟨hint_union.mono_set hcov_tail, ?_⟩
  have hae_prod_nn : ∀ᵐ (y : S d) ∂(surfMeasure d),
      0 ≤ (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y :=
    hF_ae_nn.mono fun y hy => mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh.le) _) hy
  have hgeom : ∑ m ∈ Finset.range M, q ^ m ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq_lt1.ne, show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
      have h1 : q - 1 = -(1 - q) := by ring
      have h2 : q ^ M - 1 = -(1 - q ^ M) := by ring
      rw [h1, h2, neg_div_neg_eq], div_eq_mul_inv]
    calc (1 - q ^ M) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ := by gcongr; linarith [pow_nonneg hq_pos.le M]
      _ = (1 - q)⁻¹ := one_mul _
  have hsum_union : ∫ y in ⋃ m ∈ Finset.range M, Aset m,
      (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) ≤
      ∑ m ∈ Finset.range M, ∫ y in Aset m,
        (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) := by
    have hgen : ∀ S : Finset ℕ,
        ∫ y in ⋃ m ∈ S, Aset m,
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) ≤
        ∑ m ∈ S, ∫ y in Aset m,
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a Q ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        let SQ : Set (S d) := ⋃ m ∈ Q, Aset m
        have hIa := (hann_bound a).1
        have hIQ : IntegrableOn (fun y : S d =>
            (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y)
            SQ (surfMeasure d) := by
          rw [integrableOn_finset_iUnion]; intro m _; exact (hann_bound m).1
        have hSQ_m : MeasurableSet SQ := Finset.measurableSet_biUnion Q fun m _ => hA_meas m
        have hun : ∫ y in Aset a ∪ SQ,
              (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) ≤
            (∫ y in Aset a, (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d)) +
            (∫ y in SQ, (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d)) := by
          have huni : Aset a ∪ SQ = Aset a ∪ (SQ \ Aset a) := by ext y; simp
          rw [huni, setIntegral_union disjoint_sdiff_self_right (hSQ_m.diff (hA_meas a)) hIa
              (hIQ.mono_set Set.sdiff_subset)]
          have hle_diff : ∫ y in SQ \ Aset a,
              (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) ≤
              ∫ y in SQ, (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) :=
            setIntegral_mono_set hIQ (ae_restrict_of_ae hae_prod_nn) (Filter.Eventually.of_forall Set.sdiff_subset)
          linarith
        linarith
    exact hgen (Finset.range M)
  calc h ^ (-(d : ℝ)) * ∫ y in tailSet,
        (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d)
      ≤ h ^ (-(d : ℝ)) * ∫ y in ⋃ m ∈ Finset.range M, Aset m,
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hint_union (ae_restrict_of_ae hae_prod_nn) (Filter.Eventually.of_forall hcov_tail))
          (Real.rpow_nonneg hh.le _)
    _ ≤ h ^ (-(d : ℝ)) * ∑ m ∈ Finset.range M, ∫ y in Aset m,
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) :=
        mul_le_mul_of_nonneg_left hsum_union (Real.rpow_nonneg hh.le _)
    _ = ∑ m ∈ Finset.range M, h ^ (-(d : ℝ)) * ∫ y in Aset m,
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y ∂(surfMeasure d) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ m ∈ Finset.range M, Cpb * (2 : ℝ) ^ d * Cloc * T ^ (-α) * q ^ m :=
        Finset.sum_le_sum fun m _ => (hann_bound m).2
    _ = Cpb * (2 : ℝ) ^ d * Cloc * T ^ (-α) * ∑ m ∈ Finset.range M, q ^ m := by
        rw [Finset.mul_sum]
    _ ≤ Cpb * (2 : ℝ) ^ d * Cloc * T ^ (-α) * (1 - q)⁻¹ := by gcongr
    _ = Cpb * (2 : ℝ) ^ d * Cloc / (1 - q) * T ^ (-α) := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
