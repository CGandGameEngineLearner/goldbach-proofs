import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal
open MeasureTheory Set Filter

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

abbrev Amb (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.Amb d
abbrev Ed (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.Ed d
noncomputable abbrev S (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.S d

/-! ## Section 4: Differentiation Under the Integral Sign for Finite Measures -/

theorem contDiffOn_integral_finiteMeasure {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) {m : ℕ} {f : E → α → F} {M : ℕ → ℝ}
    (hf_cd : ∀ a : α, ContDiffOn ℝ (m : ℕ) (fun x => f x a) s)
    (hf_meas : ∀ x ∈ s, ∀ i ≤ m, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ i (fun z => f z a) x) μ)
    (hf_bd : ∀ a : α, ∀ x ∈ s, ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun z => f z a) x‖ ≤ M i) :
    ContDiffOn ℝ (m : ℕ) (fun x => ∫ a, f x a ∂μ) s ∧
      ∀ x ∈ s, ∀ i ≤ m,
        iteratedFDeriv ℝ i (fun z => ∫ a, f z a ∂μ) x =
          ∫ a, iteratedFDeriv ℝ i (fun z => f z a) x ∂μ := by
  let p : E → α → FormalMultilinearSeries ℝ E F := fun x a =>
    ftaylorSeriesWithin ℝ (fun z => f z a) s x
  have hp_eq : ∀ a x, x ∈ s → ∀ i : ℕ, p x a i = iteratedFDeriv ℝ i (fun z => f z a) x :=
    fun a x hx i => iteratedFDerivWithin_of_isOpen i hs hx
  have htaylor : HasFTaylorSeriesUpToOn (m : ℕ)
      (fun x => ∫ a, f x a ∂μ) (fun x i => ∫ a, p x a i ∂μ) s := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := fun i _ => M i) hs
      (fun x hx i hi => by
        have hi' : i ≤ m := by exact_mod_cast hi
        exact (hf_meas x hx i hi').congr (Eventually.of_forall fun a => (hp_eq a x hx i).symm))
      (Eventually.of_forall fun a x hx i hi => by
        have hi' : i ≤ m := by exact_mod_cast hi
        rw [hp_eq a x hx i]; exact hf_bd a x hx i hi')
      (fun i _ => integrable_const (M i))
      (Eventually.of_forall fun a => (hf_cd a).ftaylorSeriesWithin hs.uniqueDiffOn)
  refine ⟨htaylor.contDiffOn, fun x hx i hi => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hs hx]
  have h1 := (htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hs.uniqueDiffOn hx).symm
  rw [h1]
  exact integral_congr_ae (Eventually.of_forall fun a => hp_eq a x hx i)

lemma iteratedFDeriv_integral_finiteMeasure_apply {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) {m : ℕ} {f : E → α → F} {M : ℕ → ℝ}
    (hf_cd : ∀ a : α, ContDiffOn ℝ (m : ℕ) (fun x => f x a) s)
    (hf_meas : ∀ x ∈ s, ∀ i ≤ m, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ i (fun z => f z a) x) μ)
    (hf_bd : ∀ a : α, ∀ x ∈ s, ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun z => f z a) x‖ ≤ M i)
    {x : E} (hx : x ∈ s) {i : ℕ} (hi : i ≤ m) (v : Fin i → E) :
    iteratedFDeriv ℝ i (fun z => ∫ a, f z a ∂μ) x v =
      ∫ a, iteratedFDeriv ℝ i (fun z => f z a) x v ∂μ := by
  have h := (contDiffOn_integral_finiteMeasure hs hf_cd hf_meas hf_bd).2 x hx i hi
  rw [h]
  have hint : Integrable (fun a => iteratedFDeriv ℝ i (fun z => f z a) x) μ :=
    Integrable.mono' (integrable_const (M i)) (hf_meas x hx i hi)
      (Eventually.of_forall fun a => hf_bd a x hx i hi)
  exact ContinuousMultilinearMap.integral_apply hint v

/-! ## Section 5: Ellipsoid-Shell and Annulus Volume & Packing Bounds in Ed d -/

private noncomputable def splitEd (d1 : ℕ) : Ed (d1 + 1) ≃ᵐ ℝ × Ed d1 :=
  ((MeasurableEquiv.toLp 2 (Fin (d1 + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d1 + 1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d1 → ℝ)))

private lemma volume_preserving_splitEd (d1 : ℕ) :
    MeasurePreserving (splitEd d1) (volume : Measure (Ed (d1 + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (Ed d1))) :=
  (((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin d1))).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d1 + 1) => ℝ) 0)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d1 + 1)))

private lemma splitEd_first_coord (d1 : ℕ) (v : Ed (d1 + 1)) :
    (splitEd d1 v).1 = v 0 := rfl

private lemma splitEd_snd_coord (d1 : ℕ) (v : Ed (d1 + 1)) (i : Fin d1) :
    (splitEd d1 v).2 i = v i.succ := rfl

private lemma splitEd_norm_sq (d1 : ℕ) (v : Ed (d1 + 1)) :
    ‖v‖ ^ 2 = ((splitEd d1 v).1) ^ 2 + ‖(splitEd d1 v).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, splitEd_first_coord,
    Real.norm_eq_abs, sq_abs]
  rfl

private lemma exists_ed_isometry_to_first (d1 : ℕ) {e : Ed (d1 + 1)} (he : ‖e‖ = 1) :
    ∃ O : Ed (d1 + 1) ≃ₗᵢ[ℝ] Ed (d1 + 1), O e = EuclideanSpace.single (0 : Fin (d1 + 1)) (1 : ℝ) := by
  set e0 : Ed (d1 + 1) := EuclideanSpace.single (0 : Fin (d1 + 1)) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases h : e = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ _, h⟩
  · set w : Ed (d1 + 1) := e - e0
    have hw : w ≠ 0 := sub_ne_zero.mpr h
    have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    let Q : Ed (d1 + 1) →ₗ[ℝ] Ed (d1 + 1) :=
      { toFun := fun x => x - ((2 / ‖w‖ ^ 2) * ⟪x, w⟫_ℝ) • w
        map_add' := fun x y => by simp only [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun c x => by
          simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub, smul_smul]; ring_nf }
    have hQ_invol : ∀ x, Q (Q x) = x := fun x => by
      have hinn : ⟪Q x, w⟫_ℝ = -⟪x, w⟫_ℝ := by
        change ⟪x - ((2 / ‖w‖ ^ 2) * ⟪x, w⟫_ℝ) • w, w⟫_ℝ = -⟪x, w⟫_ℝ
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
        field_simp [hw2.ne']; ring
      change Q x - ((2 / ‖w‖ ^ 2) * ⟪Q x, w⟫_ℝ) • w = x
      rw [hinn]; dsimp only [Q, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hQ_norm : ∀ x, ‖Q x‖ = ‖x‖ := fun x => by
      have hsq : ‖Q x‖ ^ 2 = ‖x‖ ^ 2 := by
        set c : ℝ := 2 / ‖w‖ ^ 2 * ⟪x, w⟫_ℝ
        change ‖x - c • w‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
        have hc2 : c ^ 2 * ‖w‖ ^ 2 = 2 * (c * ⟪x, w⟫_ℝ) := by
          dsimp only [c]; field_simp [hw2.ne']
        linarith
      nlinarith [norm_nonneg (Q x), norm_nonneg x]
    have hQ_e : Q e = e0 := by
      have hw_sq : ‖w‖ ^ 2 = 2 * ⟪e, w⟫_ℝ := by
        have h1 : ‖w‖ ^ 2 = 2 - 2 * ⟪e, e0⟫_ℝ := by
          dsimp only [w]; rw [norm_sub_sq_real, he, he0]; ring
        have h2 : ⟪e, w⟫_ℝ = 1 - ⟪e, e0⟫_ℝ := by
          dsimp only [w]; rw [inner_sub_right, real_inner_self_eq_norm_sq, he]; ring
        linarith
      have hew : ⟪e, w⟫_ℝ ≠ 0 := by linarith
      change e - ((2 / ‖w‖ ^ 2) * ⟪e, w⟫_ℝ) • (e - e0) = e0
      rw [show (2 / ‖w‖ ^ 2) * ⟪e, w⟫_ℝ = 1 by rw [hw_sq]; field_simp [hw2.ne', hew]]
      simp
    exact ⟨{ toFun := Q
             invFun := Q
             map_add' := Q.map_add
             map_smul' := Q.map_smul
             left_inv := hQ_invol
             right_inv := hQ_invol
             norm_map' := hQ_norm }, hQ_e⟩

lemma volume_real_closedBall_ed (d : ℕ) (x : Ed d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ d * volume.real (Metric.closedBall (0 : Ed d) 1) := by
  rw [Measure.real, Measure.real, Measure.addHaar_closedBall volume x hr,
    Measure.addHaar_closedBall volume (0 : Ed d) zero_le_one]
  simp only [finrank_euclideanSpace, Fintype.card_fin, one_pow, ENNReal.ofReal_one, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d)]

lemma volume_real_ball_ed (d : ℕ) (x : Ed d) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = r ^ d * volume.real (Metric.ball (0 : Ed d) 1) := by
  rw [Measure.real, Measure.real, Measure.addHaar_ball_of_pos volume x hr]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

lemma volume_real_unit_ball_ed_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : Ed d) 1) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Ed d) one_pos).ne'
    measure_ball_lt_top.ne

lemma volume_real_unit_closedBall_ed_pos (d : ℕ) :
    0 < volume.real (Metric.closedBall (0 : Ed d) 1) := by
  have hle : volume.real (Metric.ball (0 : Ed d) 1) ≤ volume.real (Metric.closedBall (0 : Ed d) 1) :=
    measureReal_mono Metric.ball_subset_closedBall measure_closedBall_lt_top.ne
  linarith [volume_real_unit_ball_ed_pos d]

lemma volume_real_ball_eq_closedBall_ed {d : ℕ} (hd : 1 ≤ d) (x : Ed d) {r : ℝ} (_hr : 0 < r) :
    volume.real (Metric.ball x r) = volume.real (Metric.closedBall x r) := by
  have : Nontrivial (Ed d) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h => ?_⟩
    have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, by omega⟩
    simp at h0
  rw [Measure.real, Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball volume x r]

lemma volume_sphere_annulus_ed_le (d : ℕ) (hd : 1 ≤ d) {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (h12 : R1 ≤ R2) :
    volume.real {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2} ≤
      (d : ℝ) * volume.real (Metric.closedBall (0 : Ed d) 1) * R2 ^ (d - 1) * (R2 - R1) := by
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
  by_cases hR1_pos : 0 < R1
  · have hsub : {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2} ⊆
        Metric.closedBall (0 : Ed d) R2 \ Metric.ball (0 : Ed d) R1 := by
      intro v ⟨h1, h2⟩
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h2,
        by simpa [Metric.mem_ball, dist_zero_right] using not_lt.mpr h1⟩
    have hdiff : volume.real (Metric.closedBall (0 : Ed d) R2 \ Metric.ball (0 : Ed d) R1) =
        volume.real (Metric.closedBall (0 : Ed d) R2) - volume.real (Metric.ball (0 : Ed d) R1) :=
      measureReal_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall h12))
        measurableSet_ball measure_closedBall_lt_top.ne
    have hball_eq : volume.real (Metric.ball (0 : Ed d) R1) = R1 ^ d * vol1 := by
      rw [volume_real_ball_eq_closedBall_ed hd 0 hR1_pos, volume_real_closedBall_ed d 0 hR1]
    have hle1 : volume.real {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2} ≤ (R2 ^ d - R1 ^ d) * vol1 := by
      calc volume.real {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2}
          ≤ volume.real (Metric.closedBall (0 : Ed d) R2 \ Metric.ball (0 : Ed d) R1) :=
            measureReal_mono hsub ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
        _ = R2 ^ d * vol1 - R1 ^ d * vol1 := by rw [hdiff, volume_real_closedBall_ed d 0 (by linarith), hball_eq]
        _ = (R2 ^ d - R1 ^ d) * vol1 := by ring
    have hpow_diff : ∀ n : ℕ, 1 ≤ n → R2 ^ n - R1 ^ n ≤ (n : ℝ) * R2 ^ (n - 1) * (R2 - R1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m' =>
          have ihm := ih (Nat.succ_pos m')
          simp only [Nat.succ_sub_one] at ihm ⊢
          have hstep : R2 ^ (m' + 2) - R1 ^ (m' + 2) =
              R2 ^ (m' + 1) * (R2 - R1) + R1 * (R2 ^ (m' + 1) - R1 ^ (m' + 1)) := by
            rw [pow_succ R2 (m' + 1), pow_succ R1 (m' + 1)]; ring
          rw [hstep]
          have h2 : R1 * (R2 ^ (m' + 1) - R1 ^ (m' + 1)) ≤
              R2 * (((m' + 1 : ℕ) : ℝ) * R2 ^ m' * (R2 - R1)) := by
            have hdiff_nn : 0 ≤ R2 ^ (m' + 1) - R1 ^ (m' + 1) :=
              sub_nonneg.mpr (pow_le_pow_left₀ hR1 h12 _)
            exact mul_le_mul h12 ihm hdiff_nn (by linarith)
          have h3 : R2 * (((m' + 1 : ℕ) : ℝ) * R2 ^ m' * (R2 - R1)) =
              ((m' + 1 : ℕ) : ℝ) * R2 ^ (m' + 1) * (R2 - R1) := by
            rw [pow_succ R2 m']; ring
          have hcast : (((m' + 1 + 1 : ℕ) : ℝ)) = 1 + ((m' + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast]
          linarith
    calc volume.real {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2}
        ≤ (R2 ^ d - R1 ^ d) * vol1 := hle1
      _ ≤ ((d : ℝ) * R2 ^ (d - 1) * (R2 - R1)) * vol1 :=
          mul_le_mul_of_nonneg_right (hpow_diff d hd) hvol1_nn
      _ = (d : ℝ) * vol1 * R2 ^ (d - 1) * (R2 - R1) := by ring
  · have hR1_eq : R1 = 0 := by linarith
    subst hR1_eq
    have hsub : {v : Ed d | (0 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ R2} ⊆ Metric.closedBall (0 : Ed d) R2 :=
      fun v hv => by simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
    have hle1 : volume.real {v : Ed d | (0 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ R2} ≤ R2 ^ d * vol1 := by
      calc volume.real {v : Ed d | (0 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ R2}
          ≤ volume.real (Metric.closedBall (0 : Ed d) R2) :=
            measureReal_mono hsub measure_closedBall_lt_top.ne
        _ = R2 ^ d * vol1 := volume_real_closedBall_ed d 0 h12
    cases d with
    | zero => omega
    | succ d' =>
      have h1 : R2 ^ (d' + 1) = R2 ^ d' * R2 := pow_succ R2 d'
      have h2 : (1 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d'
      simp only [Nat.succ_sub_one, sub_zero]
      calc volume.real {v : Ed (d' + 1) | (0 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ R2}
          ≤ R2 ^ (d' + 1) * vol1 := hle1
        _ = 1 * vol1 * R2 ^ d' * R2 := by rw [h1]; ring
        _ ≤ ((d' + 1 : ℕ) : ℝ) * vol1 * R2 ^ d' * R2 := by gcongr

theorem volume_sphere_annulus_inter_ball_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_ann : ℝ, 0 < C_ann ∧
      ∀ (v0 : Ed d) (W t r : ℝ), 0 < W → 0 < t → 0 < r → r ≤ t →
        volume.real {v : Ed d | ‖v - v0‖ ≤ t ∧ W - r ≤ ‖v‖ ∧ ‖v‖ ≤ W + r} ≤
          C_ann * t ^ (d - 1) * r := by
  obtain ⟨d1, rfl⟩ : ∃ d1 : ℕ, d = d1 + 1 := ⟨d - 1, by omega⟩
  set vol_d : ℝ := volume.real (Metric.closedBall (0 : Ed (d1 + 1)) 1)
  set vol_sub : ℝ := volume.real (Metric.closedBall (0 : Ed d1) 1)
  have hvol_d : 0 < vol_d := volume_real_unit_closedBall_ed_pos (d1 + 1)
  have hvol_sub : 0 < vol_sub := volume_real_unit_closedBall_ed_pos d1
  set C_ann : ℝ := max (2 * ((d1 + 1 : ℕ) : ℝ) * vol_d * (9 : ℝ) ^ d1) (6 * vol_sub)
  refine ⟨C_ann, by positivity, fun v0 W t r hW ht hr hrt => ?_⟩
  by_cases hWt : W ≤ 8 * t
  · have hsub : {v : Ed (d1 + 1) | ‖v - v0‖ ≤ t ∧ W - r ≤ ‖v‖ ∧ ‖v‖ ≤ W + r} ⊆
        {v : Ed (d1 + 1) | max 0 (W - r) ≤ ‖v‖ ∧ ‖v‖ ≤ W + r} :=
      fun v ⟨_, h1, h2⟩ => ⟨max_le (norm_nonneg v) h1, h2⟩
    have hvol := volume_sphere_annulus_ed_le (d1 + 1) (Nat.succ_pos d1)
      (R1 := max 0 (W - r)) (R2 := W + r) (le_max_left 0 (W - r)) (max_le (by linarith) (by linarith))
    have hsub_cb : {v : Ed (d1 + 1) | max 0 (W - r) ≤ ‖v‖ ∧ ‖v‖ ≤ W + r} ⊆
        Metric.closedBall (0 : Ed (d1 + 1)) (W + r) :=
      fun v hv => by rw [Metric.mem_closedBall, dist_zero_right]; exact hv.2
    have hmeas_ne : volume {v : Ed (d1 + 1) | max 0 (W - r) ≤ ‖v‖ ∧ ‖v‖ ≤ W + r} ≠ ⊤ :=
      (measure_mono hsub_cb).trans_lt measure_closedBall_lt_top |>.ne
    have hle1 := (measureReal_mono hsub hmeas_ne).trans hvol
    have hWr : W + r ≤ 9 * t := by linarith
    have hdiff : (W + r) - max 0 (W - r) ≤ 2 * r := by
      have : W - r ≤ max 0 (W - r) := le_max_right _ _
      linarith
    have hdiff_nn : 0 ≤ (W + r) - max 0 (W - r) :=
      sub_nonneg.mpr (max_le (by linarith) (by linarith))
    have hpow : (W + r) ^ d1 ≤ (9 * t) ^ d1 := pow_le_pow_left₀ (by linarith) hWr d1
    simp only [Nat.succ_sub_one] at hle1 ⊢
    calc volume.real {v : Ed (d1 + 1) | ‖v - v0‖ ≤ t ∧ W - r ≤ ‖v‖ ∧ ‖v‖ ≤ W + r}
        ≤ ((d1 + 1 : ℕ) : ℝ) * vol_d * (W + r) ^ d1 * ((W + r) - max 0 (W - r)) := hle1
      _ ≤ ((d1 + 1 : ℕ) : ℝ) * vol_d * (9 * t) ^ d1 * (2 * r) := by gcongr
      _ = (2 * ((d1 + 1 : ℕ) : ℝ) * vol_d * (9 : ℝ) ^ d1) * t ^ d1 * r := by rw [mul_pow]; ring
      _ ≤ C_ann * t ^ d1 * r := by gcongr; exact le_max_left _ _
  · push Not at hWt
    by_cases hv0 : ‖v0‖ < W / 2
    · have hempty : {v : Ed (d1 + 1) | ‖v - v0‖ ≤ t ∧ W - r ≤ ‖v‖ ∧ ‖v‖ ≤ W + r} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩
        have htri : ‖v‖ ≤ ‖v - v0‖ + ‖v0‖ := by
          have := norm_add_le (v - v0) v0; simpa [sub_add_cancel] using this
        linarith
      rw [hempty, measureReal_empty]; positivity
    · push Not at hv0
      have hv0_pos : 0 < ‖v0‖ := by linarith
      set e : Ed (d1 + 1) := ‖v0‖⁻¹ • v0
      have he : ‖e‖ = 1 := by
        dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0_pos),
          inv_mul_cancel₀ hv0_pos.ne']
      obtain ⟨O, hOe⟩ := exists_ed_isometry_to_first d1 he
      have hOv0 : O v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin (d1 + 1)) (1 : ℝ) := by
        have hv0_eq : v0 = ‖v0‖ • e := by
          dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
        conv_lhs => rw [hv0_eq]
        rw [map_smul, hOe]
      set S_orig : Set (Ed (d1 + 1)) := {v | ‖v - v0‖ ≤ t ∧ W - r ≤ ‖v‖ ∧ ‖v‖ ≤ W + r}
      set S_rot : Set (ℝ × Ed d1) :=
        {p | ‖p.2‖ ≤ t ∧ (3 / 8) * W ≤ p.1 ∧ (W - r) ^ 2 ≤ p.1 ^ 2 + ‖p.2‖ ^ 2 ∧
          p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ (W + r) ^ 2}
      have hmp_all : MeasurePreserving (splitEd d1 ∘ O) (volume : Measure (Ed (d1 + 1)))
          ((volume : Measure ℝ).prod (volume : Measure (Ed d1))) :=
        (volume_preserving_splitEd d1).comp O.measurePreserving
      have hsub_pre : S_orig ⊆ (splitEd d1 ∘ O) ⁻¹' S_rot := by
        intro v ⟨h1, h2, h3⟩
        simp only [Set.mem_preimage, Function.comp_apply, S_rot, Set.mem_ofPred_eq]
        have hnorm_eq : ‖O v‖ = ‖v‖ := O.norm_map v
        have hdiff_eq : ‖O v - O v0‖ = ‖v - v0‖ := by rw [← map_sub, O.norm_map]
        have hdiff_sq_le : ‖O v - O v0‖ ^ 2 ≤ t ^ 2 := by
          rw [hdiff_eq]; nlinarith [norm_nonneg (v - v0)]
        have hsplit_v := splitEd_norm_sq d1 (O v)
        have hsplit_diff := splitEd_norm_sq d1 (O v - O v0)
        have hfst_v0 : (splitEd d1 (O v0)).1 = ‖v0‖ := by
          rw [splitEd_first_coord, hOv0]; simp
        have hfst_diff : (splitEd d1 (O v - O v0)).1 = (splitEd d1 (O v)).1 - ‖v0‖ := by
          rw [splitEd_first_coord, PiLp.sub_apply, ← splitEd_first_coord, ← splitEd_first_coord, hfst_v0]
        have hsnd_diff : (splitEd d1 (O v - O v0)).2 = (splitEd d1 (O v)).2 := by
          ext i; rw [splitEd_snd_coord, splitEd_snd_coord, PiLp.sub_apply, hOv0]; simp
        have hw_le : ‖(splitEd d1 (O v)).2‖ ≤ t := by
          have : ‖(splitEd d1 (O v)).2‖ ^ 2 ≤ t ^ 2 := by
            rw [← hsnd_diff]; nlinarith [hsplit_diff, hdiff_sq_le, sq_nonneg (splitEd d1 (O v - O v0)).1]
          nlinarith [norm_nonneg (splitEd d1 (O v)).2]
        have hs_ge : (3 / 8) * W ≤ (splitEd d1 (O v)).1 := by
          have : ((splitEd d1 (O v)).1 - ‖v0‖) ^ 2 ≤ t ^ 2 := by
            rw [← hfst_diff]; nlinarith [hsplit_diff, hdiff_sq_le, sq_nonneg ‖(splitEd d1 (O v - O v0)).2‖]
          have habs : |(splitEd d1 (O v)).1 - ‖v0‖| ≤ t := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq ht.le]; exact Real.sqrt_le_sqrt this
          linarith [(abs_le.mp habs).1]
        refine ⟨hw_le, hs_ge, ?_, ?_⟩
        · rw [← hsplit_v, hnorm_eq]; nlinarith [norm_nonneg v]
        · rw [← hsplit_v, hnorm_eq]; nlinarith [norm_nonneg v]
      have hS_rot_meas : MeasurableSet S_rot := by
        have hm1 : MeasurableSet {p : ℝ × Ed d1 | ‖p.2‖ ≤ t} :=
          measurableSet_le (continuous_snd.norm.measurable) measurable_const
        have hm2 : MeasurableSet {p : ℝ × Ed d1 | (3 / 8) * W ≤ p.1} :=
          measurableSet_le measurable_const continuous_fst.measurable
        have hm3 : MeasurableSet {p : ℝ × Ed d1 | (W - r) ^ 2 ≤ p.1 ^ 2 + ‖p.2‖ ^ 2} :=
          measurableSet_le measurable_const ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)).measurable
        have hm4 : MeasurableSet {p : ℝ × Ed d1 | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ (W + r) ^ 2} :=
          measurableSet_le ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)).measurable measurable_const
        exact hm1.inter (hm2.inter (hm3.inter hm4))
      have hvol_rot : ((volume : Measure ℝ).prod (volume : Measure (Ed d1))) S_rot ≤
          ENNReal.ofReal (6 * vol_sub * t ^ d1 * r) := by
        rw [Measure.prod_apply_symm hS_rot_meas]
        have hslice : ∀ w : Ed d1,
            (volume : Measure ℝ) ((fun s : ℝ => (s, w)) ⁻¹' S_rot) ≤
              (Metric.closedBall (0 : Ed d1) t).indicator (fun _ => ENNReal.ofReal (6 * r)) w := by
          intro w
          by_cases hw : w ∈ Metric.closedBall (0 : Ed d1) t
          · rw [Set.indicator_of_mem hw]
            set A_w : Set ℝ := (fun s : ℝ => (s, w)) ⁻¹' S_rot
            set a_w : ℝ := max ((3 / 8) * W) (Real.sqrt (max 0 ((W - r) ^ 2 - ‖w‖ ^ 2)))
            have hsub_half : A_w ⊆ Set.Icc a_w (a_w + 6 * r) := by
              intro s hs
              simp only [A_w, Set.mem_preimage, S_rot, Set.mem_ofPred_eq] at hs
              have hs_ge_sqrt : Real.sqrt (max 0 ((W - r) ^ 2 - ‖w‖ ^ 2)) ≤ s := by
                rw [Real.sqrt_le_iff]
                exact ⟨by linarith, max_le (sq_nonneg s) (by linarith)⟩
              have hs_ge_a : a_w ≤ s := max_le hs.2.1 hs_ge_sqrt
              have ha_ge : (3 / 8) * W ≤ a_w := le_max_left _ _
              have ha_sq : (W - r) ^ 2 - ‖w‖ ^ 2 ≤ a_w ^ 2 := by
                have h1 : Real.sqrt (max 0 ((W - r) ^ 2 - ‖w‖ ^ 2)) ≤ a_w := le_max_right _ _
                have h2 : max 0 ((W - r) ^ 2 - ‖w‖ ^ 2) ≤ a_w ^ 2 := by
                  rw [← Real.sq_sqrt (le_max_left 0 _)]
                  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
                exact (le_max_right 0 _).trans h2
              have hdiff_sq : s ^ 2 - a_w ^ 2 ≤ 4 * W * r := by
                have hWr4 : (W + r) ^ 2 - (W - r) ^ 2 = 4 * W * r := by ring
                linarith [hs.2.2.2, ha_sq]
              have hprod : (s - a_w) * (s + a_w) ≤ 4 * W * r := by
                have hfac : (s - a_w) * (s + a_w) = s ^ 2 - a_w ^ 2 := by ring
                linarith
              have hsum_ge : (3 / 4) * W ≤ s + a_w := by linarith [hs.2.1, ha_ge]
              have hmul : (s - a_w) * ((3 / 4) * W) ≤ 4 * W * r :=
                (mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hs_ge_a)).trans hprod
              have hmul' : ((s - a_w) * (3 / 4)) * W ≤ (4 * r) * W := by linarith
              have hdiv : (s - a_w) * (3 / 4) ≤ 4 * r := le_of_mul_le_mul_right hmul' hW
              have hs_le : s ≤ a_w + 6 * r := by linarith
              exact ⟨hs_ge_a, hs_le⟩
            calc (volume : Measure ℝ) A_w
                ≤ volume (Set.Icc a_w (a_w + 6 * r)) := measure_mono hsub_half
              _ = ENNReal.ofReal ((a_w + 6 * r) - a_w) := Real.volume_Icc
              _ = ENNReal.ofReal (6 * r) := congr_arg ENNReal.ofReal (by ring)
          · have hempty : ((fun s : ℝ => (s, w)) ⁻¹' S_rot) = ∅ := by
              ext s
              refine ⟨fun hs => False.elim (hw ?_), False.elim⟩
              rw [Metric.mem_closedBall, dist_zero_right]
              exact hs.1
            rw [hempty, measure_empty]; exact bot_le
        calc ∫⁻ w : Ed d1, volume ((fun s : ℝ => (s, w)) ⁻¹' S_rot)
            ≤ ∫⁻ w : Ed d1, (Metric.closedBall (0 : Ed d1) t).indicator
                (fun _ => ENNReal.ofReal (6 * r)) w := lintegral_mono hslice
          _ = ENNReal.ofReal (6 * r) * volume (Metric.closedBall (0 : Ed d1) t) := by
              rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
          _ = ENNReal.ofReal (6 * r) * ENNReal.ofReal (t ^ d1 * vol_sub) := by
              congr 1
              rw [← volume_real_closedBall_ed d1 0 ht.le, Measure.real,
                ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
          _ = ENNReal.ofReal (6 * vol_sub * t ^ d1 * r) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hvol_orig : volume S_orig ≤ ENNReal.ofReal (6 * vol_sub * t ^ d1 * r) := by
        calc volume S_orig ≤ volume ((splitEd d1 ∘ O) ⁻¹' S_rot) := measure_mono hsub_pre
          _ = ((volume : Measure ℝ).prod (volume : Measure (Ed d1))) S_rot :=
              hmp_all.measure_preimage hS_rot_meas.nullMeasurableSet
          _ ≤ ENNReal.ofReal (6 * vol_sub * t ^ d1 * r) := hvol_rot
      have hreal : volume.real S_orig ≤ 6 * vol_sub * t ^ d1 * r := by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_orig).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      simp only [Nat.succ_sub_one]
      calc volume.real S_orig ≤ (6 * vol_sub) * t ^ d1 * r := by linarith
        _ ≤ C_ann * t ^ d1 * r := by gcongr; exact le_max_right _ _

lemma packing_ed_by_volume {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {E : Set (Ed d)}
    (F : Finset (Ed d)) (hF_sep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → r ≤ ‖a - b‖)
    (hF_sub : ∀ a ∈ F, Metric.ball a (r / 2) ⊆ E) (hE_fin : volume E ≠ ⊤) :
    (F.card : ℝ) * ((r / 2) ^ d * volume.real (Metric.closedBall (0 : Ed d) 1)) ≤ volume.real E := by
  have hdisj : Set.PairwiseDisjoint (F : Set (Ed d)) (fun a => Metric.ball a (r / 2)) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    have h1 : ‖x - a‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hxa
    have h2 : ‖x - b‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
    have h3 : ‖a - b‖ ≤ ‖a - x‖ + ‖x - b‖ := norm_sub_le_norm_sub_add_norm_sub a x b
    rw [norm_sub_rev a x] at h3
    linarith [hF_sep a ha b hb hab]
  have hunion_sub : (⋃ a ∈ F, Metric.ball a (r / 2)) ⊆ E :=
    Set.iUnion₂_subset fun a ha => hF_sub a ha
  have hsum_meas : volume (⋃ a ∈ F, Metric.ball a (r / 2)) =
      ∑ a ∈ F, volume (Metric.ball a (r / 2)) :=
    measure_biUnion_finset hdisj fun a _ => measurableSet_ball
  have hball_vol : ∀ a : Ed d, (volume (Metric.ball a (r / 2))).toReal =
      (r / 2) ^ d * volume.real (Metric.closedBall (0 : Ed d) 1) := fun a => by
    change volume.real (Metric.ball a (r / 2)) = _
    rw [volume_real_ball_eq_closedBall_ed hd a (by linarith), volume_real_closedBall_ed d a (by linarith)]
  have hle_enn : ∑ a ∈ F, volume (Metric.ball a (r / 2)) ≤ volume E := by
    rw [← hsum_meas]; exact measure_mono hunion_sub
  have hle_real := ENNReal.toReal_mono hE_fin hle_enn
  rw [ENNReal.toReal_sum fun a _ => measure_ball_lt_top.ne] at hle_real
  have hsum_eq : ∑ a ∈ F, (volume (Metric.ball a (r / 2))).toReal =
      (F.card : ℝ) * ((r / 2) ^ d * volume.real (Metric.closedBall (0 : Ed d) 1)) := by
    trans ∑ _a ∈ F, ((r / 2) ^ d * volume.real (Metric.closedBall (0 : Ed d) 1))
    · exact Finset.sum_congr rfl fun a _ => hball_vol a
    · simp
  rwa [hsum_eq] at hle_real

theorem ellipsoid_shell_packing_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_ell : ℝ, 0 < C_ell ∧
      ∀ (A : Ed d ≃L[ℝ] Ed d),
        |LinearMap.det (A.toLinearMap)| = 1 →
        (∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A u‖ ∧ ‖A u‖ ≤ 2 * ‖u‖) →
        ∀ (u0 : Ed d) (W t r K_w : ℝ) (F : Finset (Ed d)),
          0 < W → 0 < t → 0 < r → r ≤ t → 0 ≤ K_w →
          (∀ u ∈ F, ‖u - u0‖ ≤ t ∧ |‖A u‖ ^ 2 - W ^ 2| ≤ K_w * W * r) →
          (∀ a ∈ F, ∀ b ∈ F, a ≠ b → r ≤ ‖a - b‖) →
          (F.card : ℝ) ≤ C_ell * (1 + K_w) * (t / r) ^ (d - 1) := by
  obtain ⟨C_ann, hC_ann, hann⟩ := volume_sphere_annulus_inter_ball_le hd
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_ell : ℝ := max ((C_ann * (6 : ℝ) ^ (d - 1) * (4 : ℝ) ^ d) / vol1 * 2) ((3 : ℝ) ^ d * (4 : ℝ) ^ d)
  refine ⟨C_ell, by positivity, fun A _ hAbil u0 W t r K_w F hW ht hr hrt hKw hFmem hFsep => ?_⟩
  set K1 : ℝ := K_w + 1
  have hK1 : 1 ≤ K1 := by linarith
  let FA : Finset (Ed d) := F.image A
  have hFA_card : FA.card = F.card := Finset.card_image_of_injective F A.injective
  have hFA_sep : ∀ a ∈ FA, ∀ b ∈ FA, a ≠ b → (r / 2) ≤ ‖a - b‖ := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have huv : u ≠ v := fun h => hab (by rw [h])
    rw [← map_sub]
    linarith [(hAbil (u - v)).1, hFsep u hu v hv huv]
  set r' : ℝ := K1 * r
  by_cases hrt' : r' ≤ 3 * t
  · set E : Set (Ed d) := {v : Ed d | ‖v - A u0‖ ≤ 6 * t ∧ W - r' ≤ ‖v‖ ∧ ‖v‖ ≤ W + r'}
    have hFA_sub : ∀ a ∈ FA, Metric.ball a ((r / 2) / 2) ⊆ E := by
      intro a ha v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      have hv_dist : ‖v - A u‖ < r / 4 := by
        have : ‖v - A u‖ < (r / 2) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
        linarith
      have hAu_dist : ‖A u - A u0‖ ≤ 2 * t := by
        rw [← map_sub]; linarith [(hAbil (u - u0)).2, (hFmem u hu).1]
      have h1 : ‖v - A u0‖ ≤ 6 * t := by
        have htri := norm_sub_le_norm_sub_add_norm_sub v (A u) (A u0)
        linarith
      have hAu_ann : |‖A u‖ - W| ≤ K_w * r := by
        have hsq : |‖A u‖ ^ 2 - W ^ 2| ≤ K_w * W * r := (hFmem u hu).2
        have hprod : |‖A u‖ - W| * (‖A u‖ + W) = |‖A u‖ ^ 2 - W ^ 2| := by
          rw [show ‖A u‖ ^ 2 - W ^ 2 = (‖A u‖ - W) * (‖A u‖ + W) by ring, abs_mul,
            abs_of_pos (show 0 < ‖A u‖ + W by linarith [norm_nonneg (A u)])]
        have hge : W ≤ ‖A u‖ + W := by linarith [norm_nonneg (A u)]
        nlinarith [abs_nonneg (‖A u‖ - W)]
      have htri_v : |‖v‖ - ‖A u‖| ≤ ‖v - A u‖ := abs_norm_sub_norm_le v (A u)
      exact ⟨h1, by dsimp only [r', K1]; linarith [(abs_le.mp hAu_ann).1, (abs_le.mp htri_v).1],
        by dsimp only [r', K1]; linarith [(abs_le.mp hAu_ann).2, (abs_le.mp htri_v).2]⟩
    have hE_cb : E ⊆ Metric.closedBall (0 : Ed d) (W + r') :=
      fun v hv => by rw [Metric.mem_closedBall, dist_zero_right]; exact hv.2.2
    have hE_fin : volume E ≠ ⊤ := (measure_mono hE_cb).trans_lt measure_closedBall_lt_top |>.ne
    have hpk := packing_ed_by_volume (by omega) (r := r / 2) (by linarith) FA hFA_sep hFA_sub hE_fin
    rw [hFA_card] at hpk
    have hvol := hann (A u0) W (6 * t) r' hW (by linarith) (by positivity) (by linarith)
    have hle : (F.card : ℝ) * ((r / 4) ^ d * vol1) ≤ C_ann * (6 * t) ^ (d - 1) * (K1 * r) := by
      have : (r / 2 / 2 : ℝ) = r / 4 := by ring
      rw [this] at hpk; exact hpk.trans hvol
    have hdenom_pos : 0 < (r / 4) ^ d * vol1 := by positivity
    rw [← le_div_iff₀ hdenom_pos] at hle
    refine hle.trans ?_
    have hpow_eq : (6 * t) ^ (d - 1) * r / (r / 4) ^ d =
        (6 : ℝ) ^ (d - 1) * (4 : ℝ) ^ d * (t / r) ^ (d - 1) := by
      obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.succ_sub_one, mul_pow, div_pow, pow_succ]
      field_simp [hr.ne']
    have hK1_eq : K1 = 1 + K_w := by dsimp only [K1]; ring
    have hle_c : (C_ann * (6 : ℝ) ^ (d - 1) * (4 : ℝ) ^ d) / vol1 ≤ C_ell := by
      have hpos : 0 ≤ (C_ann * (6 : ℝ) ^ (d - 1) * (4 : ℝ) ^ d) / vol1 := by positivity
      exact le_trans (by linarith) (le_max_left _ _)
    calc C_ann * (6 * t) ^ (d - 1) * (K1 * r) / ((r / 4) ^ d * vol1)
        = (C_ann / vol1) * K1 * ((6 * t) ^ (d - 1) * r / (r / 4) ^ d) := by ring
      _ = ((C_ann * (6 : ℝ) ^ (d - 1) * (4 : ℝ) ^ d) / vol1) * (1 + K_w) * (t / r) ^ (d - 1) := by
          rw [hK1_eq, hpow_eq]; ring
      _ ≤ C_ell * (1 + K_w) * (t / r) ^ (d - 1) := by gcongr
  · push Not at hrt'
    have hFA_ball : ∀ a ∈ FA, Metric.ball a ((r / 2) / 2) ⊆ Metric.closedBall (A u0) (3 * t) := by
      intro a ha v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      have hv_dist : ‖v - A u‖ < r / 4 := by
        have : ‖v - A u‖ < (r / 2) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
        linarith
      have hAu_dist : ‖A u - A u0‖ ≤ 2 * t := by
        rw [← map_sub]; linarith [(hAbil (u - u0)).2, (hFmem u hu).1]
      simp only [Metric.mem_closedBall, dist_eq_norm]
      have htri := norm_sub_le_norm_sub_add_norm_sub v (A u) (A u0)
      linarith
    have hpk2 := packing_ed_by_volume (by omega) (r := r / 2) (by linarith) FA hFA_sep hFA_ball
      measure_closedBall_lt_top.ne
    rw [hFA_card, volume_real_closedBall_ed d (A u0) (by linarith)] at hpk2
    have hdenom_pos : 0 < (r / 4) ^ d * vol1 := by positivity
    have hle : (F.card : ℝ) * ((r / 4) ^ d * vol1) ≤ (3 * t) ^ d * vol1 := by
      have : (r / 2 / 2 : ℝ) = r / 4 := by ring
      rwa [this] at hpk2
    rw [← le_div_iff₀ hdenom_pos] at hle
    refine hle.trans ?_
    have htr : t / r ≤ 1 + K_w := by
      rw [div_le_iff₀ hr]; dsimp only [r', K1] at hrt'; linarith
    have hpow_split : (3 * t) ^ d * vol1 / ((r / 4) ^ d * vol1) =
        (3 : ℝ) ^ d * (4 : ℝ) ^ d * (t / r) * (t / r) ^ (d - 1) := by
      obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.succ_sub_one, mul_pow, div_pow, pow_succ]
      field_simp [hr.ne', hvol1.ne']
    rw [hpow_split]
    have hc_le : (3 : ℝ) ^ d * (4 : ℝ) ^ d ≤ C_ell := le_max_right _ _
    gcongr

theorem thin_shell_packing_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ (W r δ : ℝ) (F : Finset (Ed d)),
        0 < W → 0 < r → r ≤ 4 * W → 0 ≤ δ → δ ≤ 1 / 2 →
        (∀ u ∈ F, (1 - δ) * W ≤ ‖u‖ ∧ ‖u‖ ≤ W) →
        (∀ a ∈ F, ∀ b ∈ F, a ≠ b → r ≤ ‖a - b‖) →
        (F.card : ℝ) ≤ C_sh * (δ + r / W) * (W / r) ^ d := by
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_sh : ℝ := max ((d : ℝ) * (4 : ℝ) ^ d * (2 : ℝ) ^ d) ((4 : ℝ) ^ d * (4 : ℝ) ^ d)
  refine ⟨C_sh, by positivity, fun W r δ F hW hr hr4W hδ0 hδ1 hFmem hFsep => ?_⟩
  by_cases hrW : r ≤ W
  · set R1 : ℝ := max 0 ((1 - δ) * W - r / 2)
    set R2 : ℝ := W + r / 2
    have hF_sub : ∀ a ∈ F, Metric.ball a (r / 2) ⊆ {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2} := by
      intro a ha v hv
      have hdist : ‖v - a‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have htri : |‖v‖ - ‖a‖| ≤ ‖v - a‖ := abs_norm_sub_norm_le v a
      have ha1 := (hFmem a ha).1
      have ha2 := (hFmem a ha).2
      exact ⟨max_le (norm_nonneg v) (by linarith [(abs_le.mp htri).1]),
        by dsimp only [R2]; linarith [(abs_le.mp htri).2]⟩
    have hE_cb : {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2} ⊆ Metric.closedBall (0 : Ed d) R2 :=
      fun v hv => by rw [Metric.mem_closedBall, dist_zero_right]; exact hv.2
    have hE_fin : volume {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2} ≠ ⊤ :=
      (measure_mono hE_cb).trans_lt measure_closedBall_lt_top |>.ne
    have hpk := packing_ed_by_volume (by omega) hr F hFsep hF_sub hE_fin
    have hvol := volume_sphere_annulus_ed_le d (by omega) (R1 := R1) (R2 := R2)
      (le_max_left 0 _) (max_le (by dsimp only [R2]; linarith) (by dsimp only [R2]; nlinarith))
    have hle : (F.card : ℝ) * ((r / 2) ^ d * vol1) ≤ (d : ℝ) * vol1 * R2 ^ (d - 1) * (R2 - R1) :=
      hpk.trans hvol
    have hdenom : 0 < (r / 2) ^ d * vol1 := by positivity
    rw [← le_div_iff₀ hdenom] at hle
    have hR2_le : R2 ≤ 2 * W := by dsimp only [R2]; linarith
    have hdiff_nn : 0 ≤ R2 - R1 :=
      sub_nonneg.mpr (max_le (by dsimp only [R2]; linarith) (by dsimp only [R2]; nlinarith))
    have hdiff_le : R2 - R1 ≤ δ * W + r := by
      have : (1 - δ) * W - r / 2 ≤ R1 := le_max_right _ _
      dsimp only [R2]; linarith
    refine hle.trans ?_
    have h1 : R2 ^ (d - 1) ≤ (2 * W) ^ (d - 1) := pow_le_pow_left₀ (by dsimp only [R2]; linarith) hR2_le _
    have h2 : (d : ℝ) * vol1 * R2 ^ (d - 1) * (R2 - R1) / ((r / 2) ^ d * vol1) ≤
        (d : ℝ) * vol1 * (2 * W) ^ (d - 1) * (δ * W + r) / ((r / 2) ^ d * vol1) := by gcongr
    refine h2.trans ?_
    have hsimp : (d : ℝ) * vol1 * (2 * W) ^ (d - 1) * (δ * W + r) / ((r / 2) ^ d * vol1) =
        (d : ℝ) * (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ d * (δ + r / W) * (W / r) ^ d := by
      obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.succ_sub_one, mul_pow, div_pow, pow_succ]
      field_simp [hW.ne', hr.ne', hvol1.ne']
    rw [hsimp]
    have hc : (d : ℝ) * (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ d ≤ C_sh := by
      have h24 : (2 : ℝ) ^ (d - 1) ≤ (4 : ℝ) ^ d :=
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      exact le_trans (by gcongr) (le_max_left _ _)
    gcongr
  · push Not at hrW
    have hF_sub : ∀ a ∈ F, Metric.ball a (r / 2) ⊆ Metric.closedBall (0 : Ed d) (2 * r) := by
      intro a ha v hv
      have hdist : ‖v - a‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have htri : ‖v‖ ≤ ‖v - a‖ + ‖a‖ := by
        have := norm_add_le (v - a) a; simpa [sub_add_cancel] using this
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith [(hFmem a ha).2]
    have hpk := packing_ed_by_volume (by omega) hr F hFsep hF_sub measure_closedBall_lt_top.ne
    have hcb_2r : volume.real (Metric.closedBall (0 : Ed d) (2 * r)) = (2 * r) ^ d * vol1 :=
      volume_real_closedBall_ed d 0 (by linarith)
    change (F.card : ℝ) * ((r / 2) ^ d * vol1) ≤ volume.real (Metric.closedBall (0 : Ed d) (2 * r)) at hpk
    rw [hcb_2r] at hpk
    have hdenom : 0 < (r / 2) ^ d * vol1 := by positivity
    rw [← le_div_iff₀ hdenom] at hpk
    have hcard_le : (F.card : ℝ) ≤ (4 : ℝ) ^ d := by
      refine hpk.trans_eq ?_
      rw [mul_pow, div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      field_simp [hr.ne', hvol1.ne']
      rw [← pow_mul, mul_comm]
    have hWr_ge : (1 / 4 : ℝ) ≤ W / r := by rw [div_le_div_iff₀ (by norm_num) hr]; linarith
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ d * (W / r) ^ d := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ δ + r / W := by
      have : 1 ≤ r / W := (one_le_div hW).mpr hrW.le
      linarith
    have hc : (4 : ℝ) ^ d * (4 : ℝ) ^ d ≤ C_sh := le_max_right _ _
    calc (F.card : ℝ) ≤ (4 : ℝ) ^ d * 1 * 1 := by linarith
      _ ≤ (4 : ℝ) ^ d * (δ + r / W) * ((4 : ℝ) ^ d * (W / r) ^ d) := by gcongr
      _ = ((4 : ℝ) ^ d * (4 : ℝ) ^ d) * (δ + r / W) * (W / r) ^ d := by ring
      _ ≤ C_sh * (δ + r / W) * (W / r) ^ d := by gcongr

/-! ## Section 6: Dyadic Sums and Exponent Bounds -/

noncomputable def dyadicN (W : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (4 * W)) + 1

lemma dyadicN_ge {W : ℝ} (_hW : 1 ≤ W) : 4 * W ≤ (2 : ℝ) ^ (dyadicN W) := by
  have h1 : Nat.ceil (4 * W) ≤ 2 ^ Nat.clog 2 (Nat.ceil (4 * W)) := Nat.le_pow_clog (by norm_num) _
  have h2 : 4 * W ≤ (Nat.ceil (4 * W) : ℝ) := Nat.le_ceil _
  have h3 : (Nat.ceil (4 * W) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (4 * W)) := by exact_mod_cast h1
  have h4 : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (4 * W)) ≤ (2 : ℝ) ^ (dyadicN W) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  linarith

lemma dyadicN_le {W : ℝ} (hW : 1 ≤ W) : (2 : ℝ) ^ (dyadicN W) ≤ 32 * W := by
  set n : ℕ := Nat.ceil (4 * W)
  have hn_ge2 : 2 ≤ n := by
    have : (4 : ℝ) ≤ (n : ℝ) := by linarith [Nat.le_ceil (4 * W)]
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (n : ℝ))
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    by_contra h0; push Not at h0
    have hz : Nat.clog 2 n = 0 := by omega
    have := Nat.le_pow_clog (by norm_num : 1 < 2) n
    rw [hz, pow_zero] at this; omega
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < n)
  have hlt_r : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hlt
  have hn_le : (n : ℝ) < 4 * W + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpow_eq : (2 : ℝ) ^ (dyadicN W) = 4 * (2 : ℝ) ^ (Nat.clog 2 n - 1) := by
    unfold dyadicN
    have : Nat.clog 2 n + 1 = (Nat.clog 2 n - 1) + 2 := by omega
    rw [this, pow_add]; norm_num; ring
  rw [hpow_eq]; linarith

lemma dyadicN_le_log {W : ℝ} (hW : 1 ≤ W) :
    (dyadicN W : ℝ) ≤ 6 * (1 + Real.log (2 * W)) := by
  have hle := dyadicN_le hW
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) (dyadicN W)) hle
  rw [Real.log_pow] at hlog
  have h32 : Real.log (32 * W) = Real.log 16 + Real.log (2 * W) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog16 : Real.log 16 ≤ 3 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hlogW : 0 ≤ Real.log (2 * W) := Real.log_nonneg (by linarith)
  rw [h32] at hlog
  nlinarith

noncomputable def dyadicJ (a W : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range (dyadicN W), ((2 : ℝ) ^ k) ^ (1 - a)

noncomputable def energyErr (d : ℕ) (a W : ℝ) : ℝ :=
  W ^ ((d : ℝ) - 1) * dyadicJ a W

noncomputable def logFactor (p α W : ℝ) : ℝ :=
  if p = α then 1 + Real.log (2 * W) else 1

lemma dyadicJ_ge_one (a W : ℝ) : 1 ≤ dyadicJ a W := by
  unfold dyadicJ
  have : 0 ≤ ∑ k ∈ Finset.range (dyadicN W), ((2 : ℝ) ^ k) ^ (1 - a) :=
    Finset.sum_nonneg fun k _ => by positivity
  linarith

lemma logFactor_ge_one {p α W : ℝ} (hW : 1 ≤ W) : 1 ≤ logFactor p α W := by
  unfold logFactor
  split_ifs
  · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
  · exact le_rfl

lemma dyadic_sum_rpow_neg {β : ℝ} (hβ : β < 0) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ β ≤ (1 - (2 : ℝ) ^ β)⁻¹ := by
  have hr_lt : (2 : ℝ) ^ β < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  have hr_pos : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
  have heq : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ β = ∑ k ∈ Finset.range K, ((2 : ℝ) ^ β) ^ k :=
    Finset.sum_congr rfl fun k _ => by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ β) k, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [heq, geom_sum_eq hr_lt.ne]
  have h1 : 0 < 1 - (2 : ℝ) ^ β := by linarith
  rw [show (((2 : ℝ) ^ β) ^ K - 1) / ((2 : ℝ) ^ β - 1) = (1 - ((2 : ℝ) ^ β) ^ K) / (1 - (2 : ℝ) ^ β) by
    field_simp [h1.ne', (show (2 : ℝ) ^ β - 1 ≠ 0 by linarith)]; ring]
  rw [div_le_iff₀ h1, inv_mul_cancel₀ h1.ne']
  linarith [pow_nonneg hr_pos.le K]

lemma dyadic_sum_rpow_pos {β : ℝ} (hβ : 0 < β) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ β ≤ ((2 : ℝ) ^ β - 1)⁻¹ * ((2 : ℝ) ^ K) ^ β := by
  have hr_gt : 1 < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ
  have heq : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ β = ∑ k ∈ Finset.range K, ((2 : ℝ) ^ β) ^ k :=
    Finset.sum_congr rfl fun k _ => by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ β) k, ← Real.rpow_mul (by norm_num), mul_comm]
  have hpowK : ((2 : ℝ) ^ β) ^ K = ((2 : ℝ) ^ K) ^ β := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ β) K, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [heq, geom_sum_eq hr_gt.ne', hpowK, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))

lemma rpow_le_dyadicJ (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → W ^ (1 - a) ≤ C * dyadicJ a W := by
  refine ⟨max 1 ((32 : ℝ) ^ (a - 1)), by positivity, fun W hW => ?_⟩
  have hge := dyadicN_ge hW
  have hle := dyadicN_le hW
  have hlast_pos : 0 < dyadicN W := Nat.succ_pos _
  set k0 : ℕ := dyadicN W - 1
  have hk0_mem : k0 ∈ Finset.range (dyadicN W) := Finset.mem_range.mpr (by omega)
  have hterm : ((2 : ℝ) ^ k0) ^ (1 - a) ≤ dyadicJ a W := by
    unfold dyadicJ
    have h1 := Finset.single_le_sum (fun k _ => by positivity : ∀ k ∈ Finset.range (dyadicN W),
      (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (1 - a)) hk0_mem
    linarith
  have h2k0_lo : 2 * W ≤ (2 : ℝ) ^ k0 := by
    have : (2 : ℝ) ^ (dyadicN W) = 2 * (2 : ℝ) ^ k0 := by
      dsimp only [k0]; conv_lhs => rw [show dyadicN W = (dyadicN W - 1) + 1 by omega]
      rw [pow_succ]; ring
    linarith
  have h2k0_hi : (2 : ℝ) ^ k0 ≤ 16 * W := by
    have : (2 : ℝ) ^ (dyadicN W) = 2 * (2 : ℝ) ^ k0 := by
      dsimp only [k0]; conv_lhs => rw [show dyadicN W = (dyadicN W - 1) + 1 by omega]
      rw [pow_succ]; ring
    linarith
  rcases le_or_gt 0 (1 - a) with h1a | h1a
  · have hW_le : W ^ (1 - a) ≤ ((2 : ℝ) ^ k0) ^ (1 - a) :=
      Real.rpow_le_rpow (by linarith) (by linarith) h1a
    have hC1 : 1 ≤ max 1 ((32 : ℝ) ^ (a - 1)) := le_max_left _ _
    have hJ1 : 1 ≤ dyadicJ a W := dyadicJ_ge_one a W
    nlinarith [hterm, hW_le]
  · have hW_le : ((2 : ℝ) ^ k0) ^ (1 - a) ≥ (16 * W) ^ (1 - a) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) k0) h2k0_hi h1a.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by linarith)] at hW_le
    have hinv : ((16 : ℝ) ^ (1 - a))⁻¹ = (16 : ℝ) ^ (a - 1) := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]; congr 1; ring
    have h16_le : (16 : ℝ) ^ (a - 1) ≤ (32 : ℝ) ^ (a - 1) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
    calc W ^ (1 - a) = (16 : ℝ) ^ (a - 1) * ((16 : ℝ) ^ (1 - a) * W ^ (1 - a)) := by
          rw [← hinv, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', one_mul]
      _ ≤ (32 : ℝ) ^ (a - 1) * dyadicJ a W := by
          exact mul_le_mul h16_le (hW_le.trans hterm) (by positivity) (by positivity)
      _ ≤ max 1 ((32 : ℝ) ^ (a - 1)) * dyadicJ a W := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [dyadicJ_ge_one a W])

lemma log_le_rpow_const {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → 1 + Real.log (2 * W) ≤ C * W ^ ε := by
  refine ⟨1 + (2 : ℝ) ^ ε / ε, by positivity, fun W hW => ?_⟩
  have h1 : Real.log ((2 * W) ^ ε) ≤ (2 * W) ^ ε := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 * W) ε)
    linarith
  rw [Real.log_rpow (by linarith)] at h1
  have h2 : Real.log (2 * W) ≤ ((2 * W) ^ ε) / ε := by
    rw [le_div_iff₀ hε]; linarith
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith)] at h2
  have hWε : 1 ≤ W ^ ε := Real.one_le_rpow hW hε.le
  calc 1 + Real.log (2 * W) ≤ 1 * W ^ ε + ((2 : ℝ) ^ ε / ε) * W ^ ε := by
        rw [div_mul_eq_mul_div]; linarith
    _ = (1 + (2 : ℝ) ^ ε / ε) * W ^ ε := by ring

lemma logFactor_le_dyadicJ {p α : ℝ} (_hα_pos : 0 < α) (hα_lt : α < 1) (_hp_lo : α ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → logFactor p α W ≤ C * dyadicJ (2 * p - α) W := by
  by_cases hpeq : p = α
  · subst hpeq
    obtain ⟨C1, hC1, hlog⟩ := log_le_rpow_const (ε := 1 - p) (by linarith)
    obtain ⟨C2, hC2, hrpow⟩ := rpow_le_dyadicJ (2 * p - p)
    refine ⟨C1 * C2, by positivity, fun W hW => ?_⟩
    simp only [logFactor, ite_true]
    have ha : 1 - (2 * p - p) = 1 - p := by ring
    calc 1 + Real.log (2 * W) ≤ C1 * W ^ (1 - p) := hlog W hW
      _ = C1 * W ^ (1 - (2 * p - p)) := by rw [ha]
      _ ≤ C1 * (C2 * dyadicJ (2 * p - p) W) := mul_le_mul_of_nonneg_left (hrpow W hW) hC1.le
      _ = (C1 * C2) * dyadicJ (2 * p - p) W := by ring
  · refine ⟨1, one_pos, fun W _ => ?_⟩
    simp only [logFactor, hpeq, ite_false, one_mul]
    exact dyadicJ_ge_one _ _

lemma sqrt_dyadicJ_div_le {a γ : ℝ} (_ha_pos : 0 < a) (hγ_pos : 0 < γ)
    (hγ_hi : (a ≤ 1 → γ < a / 2) ∧ (1 < a → γ ≤ 1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → Real.sqrt (dyadicJ a W / W) ≤ C * W ^ (-γ) := by
  by_cases ha_gt : 1 < a
  · have hγ_half : γ ≤ 1 / 2 := hγ_hi.2 ha_gt
    set M : ℝ := 1 + (1 - (2 : ℝ) ^ (1 - a))⁻¹
    have hM_pos : 0 < M := by
      have : (2 : ℝ) ^ (1 - a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have : 0 < (1 - (2 : ℝ) ^ (1 - a))⁻¹ := inv_pos.mpr (by linarith)
      linarith
    refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM_pos, fun W hW => ?_⟩
    have hJ : dyadicJ a W ≤ M := by
      unfold dyadicJ; linarith [dyadic_sum_rpow_neg (by linarith : 1 - a < 0) (dyadicN W)]
    have h1 : Real.sqrt (dyadicJ a W / W) ≤ Real.sqrt M * W ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (by linarith [dyadicJ_ge_one a W]), div_eq_mul_inv,
        Real.sqrt_eq_rpow W, ← Real.rpow_neg (by linarith)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hJ) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hW (by linarith)) (Real.sqrt_nonneg M))
  · push Not at ha_gt
    have hγ_lt : γ < a / 2 := hγ_hi.1 ha_gt
    rcases eq_or_lt_of_le ha_gt with rfl | ha_lt
    · obtain ⟨Clog, hClog, hlog⟩ := log_le_rpow_const (ε := 1 - 2 * γ) (by linarith)
      set M : ℝ := 7 * Clog
      refine ⟨Real.sqrt M, Real.sqrt_pos.mpr (by positivity), fun W hW => ?_⟩
      have hJ : dyadicJ 1 W ≤ 7 * (1 + Real.log (2 * W)) := by
        unfold dyadicJ
        have hsum : ∑ k ∈ Finset.range (dyadicN W), ((2 : ℝ) ^ k) ^ (1 - (1 : ℝ)) = (dyadicN W : ℝ) := by
          simp
        rw [hsum]
        linarith [dyadicN_le_log hW, Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
      have hJ2 : dyadicJ 1 W / W ≤ M * W ^ (-(2 * γ)) := by
        have h1 : dyadicJ 1 W ≤ M * W ^ (1 - 2 * γ) := by
          calc dyadicJ 1 W ≤ 7 * (1 + Real.log (2 * W)) := hJ
            _ ≤ 7 * (Clog * W ^ (1 - 2 * γ)) := mul_le_mul_of_nonneg_left (hlog W hW) (by norm_num)
            _ = M * W ^ (1 - 2 * γ) := by ring
        rw [div_le_iff₀ (by linarith : 0 < W)]
        calc dyadicJ 1 W ≤ M * W ^ (1 - 2 * γ) := h1
          _ = M * (W ^ (-(2 * γ)) * W ^ (1 : ℝ)) := by
              rw [← Real.rpow_add (by linarith)]; congr 2; ring
          _ = M * W ^ (-(2 * γ)) * W := by rw [Real.rpow_one]; ring
      calc Real.sqrt (dyadicJ 1 W / W) ≤ Real.sqrt (M * W ^ (-(2 * γ))) := Real.sqrt_le_sqrt hJ2
        _ = Real.sqrt M * Real.sqrt (W ^ (-(2 * γ))) := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt M * W ^ (-γ) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
    · set M : ℝ := 1 + ((2 : ℝ) ^ (1 - a) - 1)⁻¹ * (32 : ℝ) ^ (1 - a)
      have hM_pos : 0 < M := by
        have : 1 < (2 : ℝ) ^ (1 - a) := Real.one_lt_rpow (by norm_num) (by linarith)
        have : 0 < ((2 : ℝ) ^ (1 - a) - 1)⁻¹ := inv_pos.mpr (by linarith)
        positivity
      refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM_pos, fun W hW => ?_⟩
      have hJ : dyadicJ a W ≤ M * W ^ (1 - a) := by
        unfold dyadicJ
        have hsum := dyadic_sum_rpow_pos (by linarith : 0 < 1 - a) (dyadicN W)
        have hpow : ((2 : ℝ) ^ (dyadicN W)) ^ (1 - a) ≤ (32 * W) ^ (1 - a) :=
          Real.rpow_le_rpow (by positivity) (dyadicN_le hW) (by linarith)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by linarith)] at hpow
        have hW1 : 1 ≤ W ^ (1 - a) := Real.one_le_rpow hW (by linarith)
        have hinv_nn : 0 ≤ ((2 : ℝ) ^ (1 - a) - 1)⁻¹ :=
          inv_nonneg.mpr (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 1 - a)])
        calc 1 + ∑ k ∈ Finset.range (dyadicN W), ((2 : ℝ) ^ k) ^ (1 - a)
            ≤ 1 * W ^ (1 - a) + ((2 : ℝ) ^ (1 - a) - 1)⁻¹ * ((32 : ℝ) ^ (1 - a) * W ^ (1 - a)) := by
              have := mul_le_mul_of_nonneg_left hpow hinv_nn
              linarith
          _ = M * W ^ (1 - a) := by dsimp only [M]; ring
      have hJ2 : dyadicJ a W / W ≤ M * W ^ (-a) := by
        rw [div_le_iff₀ (by linarith : 0 < W)]
        calc dyadicJ a W ≤ M * W ^ (1 - a) := hJ
          _ = M * (W ^ (-a) * W ^ (1 : ℝ)) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
          _ = M * W ^ (-a) * W := by rw [Real.rpow_one]; ring
      calc Real.sqrt (dyadicJ a W / W) ≤ Real.sqrt (M * W ^ (-a)) := Real.sqrt_le_sqrt hJ2
        _ = Real.sqrt M * Real.sqrt (W ^ (-a)) := Real.sqrt_mul hM_pos.le _
        _ = Real.sqrt M * W ^ (-(a / 2)) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
        _ ≤ Real.sqrt M * W ^ (-γ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hW (by linarith)) (Real.sqrt_nonneg M)

lemma gamma_lt_p_and_a {α p γ : ℝ} (hα_pos : 0 < α) (_hp_lo : α ≤ p) (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - α ≤ 1 → γ < (2 * p - α) / 2) ∧ (1 < 2 * p - α → γ ≤ 1 / 2)) :
    γ < p ∧ γ < 2 * p - α := by
  by_cases h1 : 2 * p - α ≤ 1
  · have hlt := hγ_hi.1 h1
    exact ⟨by linarith, by linarith⟩
  · push Not at h1
    have hle := hγ_hi.2 h1
    exact ⟨by linarith, by linarith⟩

lemma logFactor_mul_rpow_le {α p γ : ℝ} (hα_pos : 0 < α) (hp_lo : α ≤ p) (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - α ≤ 1 → γ < (2 * p - α) / 2) ∧ (1 < 2 * p - α → γ ≤ 1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → logFactor p α W * W ^ (-p) ≤ C * W ^ (-γ) := by
  have hγp : γ < p := (gamma_lt_p_and_a hα_pos hp_lo hγ_pos hγ_hi).1
  obtain ⟨Clog, hClog, hlog⟩ := log_le_rpow_const (ε := p - γ) (by linarith)
  refine ⟨max 1 Clog, by positivity, fun W hW => ?_⟩
  unfold logFactor
  split_ifs
  · calc (1 + Real.log (2 * W)) * W ^ (-p) ≤ (Clog * W ^ (p - γ)) * W ^ (-p) :=
          mul_le_mul_of_nonneg_right (hlog W hW) (by positivity)
      _ = Clog * (W ^ (p - γ) * W ^ (-p)) := by ring
      _ = Clog * W ^ (-γ) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
      _ ≤ max 1 Clog * W ^ (-γ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [one_mul]
    calc W ^ (-p) ≤ 1 * W ^ (-γ) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hW (by linarith)
      _ ≤ max 1 Clog * W ^ (-γ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma energyErr_le_rpow {d : ℕ} {a γ : ℝ} (ha_pos : 0 < a) (hγ_pos : 0 < γ)
    (hγ_hi : (a ≤ 1 → γ < a / 2) ∧ (1 < a → γ ≤ 1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → energyErr d a W ≤ C * W ^ ((d : ℝ) - γ) := by
  obtain ⟨C0, hC0, hsqrt⟩ := sqrt_dyadicJ_div_le ha_pos hγ_pos hγ_hi
  refine ⟨C0 ^ 2, by positivity, fun W hW => ?_⟩
  have hsq : dyadicJ a W / W ≤ C0 ^ 2 * W ^ (-(2 * γ)) := by
    have h1 := hsqrt W hW
    have h2 : (Real.sqrt (dyadicJ a W / W)) ^ 2 ≤ (C0 * W ^ (-γ)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hdiv_nn : 0 ≤ dyadicJ a W / W := div_nonneg (by linarith [dyadicJ_ge_one a W]) (by linarith)
    rw [Real.sq_sqrt hdiv_nn, mul_pow, ← Real.rpow_natCast (W ^ (-γ)) 2,
      ← Real.rpow_mul (by linarith)] at h2
    have hexp : -γ * ((2 : ℕ) : ℝ) = -(2 * γ) := by push_cast; ring
    rwa [hexp] at h2
  have hJ : dyadicJ a W ≤ C0 ^ 2 * W ^ (1 - γ) := by
    have h1 : dyadicJ a W ≤ C0 ^ 2 * W ^ (-(2 * γ)) * W := (div_le_iff₀ (by linarith : 0 < W)).mp hsq
    calc dyadicJ a W ≤ C0 ^ 2 * (W ^ (-(2 * γ)) * W ^ (1 : ℝ)) := by rw [Real.rpow_one]; linarith
      _ = C0 ^ 2 * W ^ (1 - 2 * γ) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
      _ ≤ C0 ^ 2 * W ^ (1 - γ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hW (by linarith)) (sq_nonneg C0)
  unfold energyErr
  calc W ^ ((d : ℝ) - 1) * dyadicJ a W
      ≤ W ^ ((d : ℝ) - 1) * (C0 ^ 2 * W ^ (1 - γ)) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = C0 ^ 2 * (W ^ ((d : ℝ) - 1) * W ^ (1 - γ)) := by ring
    _ = C0 ^ 2 * W ^ ((d : ℝ) - γ) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
