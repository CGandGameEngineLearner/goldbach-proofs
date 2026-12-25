import Conjectures.TriangleLogSaving.Bh02.BeurlRegular

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

private lemma analyticAt_tsum_on_halfplane {f : ℕ → ℂ → ℂ} {σ₀ : ℝ}
    (hf_diff : ∀ n, DifferentiableOn ℂ (f n) {z : ℂ | σ₀ < z.re})
    (hf_bd : ∀ σ₁ : ℝ, σ₀ < σ₁ → ∃ g : ℕ → ℝ, Summable g ∧ ∀ n, ∀ z : ℂ, σ₁ ≤ z.re → ‖f n z‖ ≤ g n) :
    ∀ z : ℂ, σ₀ < z.re → AnalyticAt ℂ (fun w => ∑' n, f n w) z := by
  intro z hz
  let σ₁ : ℝ := (σ₀ + z.re) / 2
  have hσ₁ : σ₀ < σ₁ := by dsimp only [σ₁]; linarith
  have hσ₁z : σ₁ < z.re := by dsimp only [σ₁]; linarith
  obtain ⟨g, hg, hbd⟩ := hf_bd σ₁ hσ₁
  let U : Set ℂ := {w : ℂ | σ₁ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsum_on : ∀ w ∈ U, Summable (fun n => f n w) := fun w hw =>
    Summable.of_norm_bounded hg fun n => hbd n w (le_of_lt hw)
  have hdiff : DifferentiableOn ℂ (fun w => ∑' n, f n w) U :=
    differentiableOn_tsum_of_summable_norm hg
      (fun n => (hf_diff n).mono fun w hw => lt_trans hσ₁ hw) hU_open
      (fun n w hw => hbd n w (le_of_lt hw))
  exact (hdiff.analyticOnNhd hU_open) z hσ₁z

private lemma riemannZeta_exp_split_aux (M : ℕ) {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w =
      Complex.exp ((∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-w))) +
        (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) - (p : ℂ) ^ (-w) else 0) +
        (∑' p : ℕ, if M ≤ p ∧ p.Prime then (p : ℂ) ^ (-w) else 0)) := by
  have heuler := riemannZeta_eulerProduct_hasProd hw
  have hlog_summ : Summable (fun p : ℕ => if p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) := by
    let p0 : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (1 / w.re)))
    have hpow : Summable (fun p : ℕ => (p : ℝ) ^ (-w.re)) := Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_norm_bounded_eventually (g := fun p : ℕ => 2 * (p : ℝ) ^ (-w.re))
      (hpow.mul_left 2) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop p0] with p hp
    by_cases hpr : p.Prime
    · rw [ite_eq_left hpr]
      have hp_pow : (p : ℝ) ^ (-w.re) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ^ (1 / w.re) ≤ (p : ℝ) := (Nat.le_ceil _).trans
          (by exact_mod_cast (le_max_right _ _).trans hp)
        have h2 : (2 : ℝ) ≤ (p : ℝ) ^ w.re := by
          have := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ w.re)
          rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (by linarith : w.re ≠ 0),
            Real.rpow_one] at this
        rw [Real.rpow_neg (by positivity), one_div]; exact inv_anti₀ (by norm_num) h2
      have hnz : ‖-((p : ℂ) ^ (-w))‖ ≤ 1 / 2 := by
        rw [norm_neg, Complex.norm_natCast_cpow_of_pos hpr.pos, show (-w).re = -w.re by simp]; exact hp_pow
      have h := Complex.norm_log_one_add_half_le_self hnz
      rw [show 1 + -((p : ℂ) ^ (-w)) = 1 - (p : ℂ) ^ (-w) by ring, norm_neg,
        Complex.norm_natCast_cpow_of_pos hpr.pos, show (-w).re = -w.re by simp] at h
      rw [norm_neg]; linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-w.re)]
    · simp [hpr]; positivity
  have hp_summ : Summable (fun p : ℕ => if M ≤ p ∧ p.Prime then (p : ℂ) ^ (-w) else 0) :=
    Summable.of_norm_bounded (g := fun p : ℕ => (p : ℝ) ^ (-w.re))
      (Real.summable_nat_rpow.mpr (by linarith)) fun p => by
      split_ifs with h
      · rw [Complex.norm_natCast_cpow_of_pos h.2.pos, show (-w).re = -w.re by simp]
      · simp; positivity
  have hS_split : (∑' p : ℕ, if p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) =
      (∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-w))) +
      (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) := by
    have h1 := hlog_summ.sum_add_tsum_nat_add M
    rw [← h1]; congr 1
    · rw [Finset.sum_filter]
    · have hs' : Summable (fun p : ℕ => if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) :=
        Summable.of_norm_bounded hlog_summ.norm fun p => by
          by_cases h : M ≤ p ∧ p.Prime
          · rw [ite_eq_left h, ite_eq_left h.2]
          · rw [ite_eq_right h, norm_zero]; exact norm_nonneg _
      have hzero : (∑ p ∈ Finset.range M,
          if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) = 0 :=
        Finset.sum_eq_zero fun p hp => ite_eq_right fun h => by
          have := Finset.mem_range.mp hp; omega
      have hsub := hs'.sum_add_tsum_nat_add M
      rw [hzero, zero_add] at hsub
      rw [← hsub]
      exact tsum_congr fun p => by simp
  have hT_split : (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) =
      (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) - (p : ℂ) ^ (-w) else 0) +
      (∑' p : ℕ, if M ≤ p ∧ p.Prime then (p : ℂ) ^ (-w) else 0) := by
    have hs1 : Summable (fun p : ℕ => if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) :=
      Summable.of_norm_bounded hlog_summ.norm fun p => by
        by_cases h : M ≤ p ∧ p.Prime
        · rw [ite_eq_left h, ite_eq_left h.2]
        · rw [ite_eq_right h, norm_zero]; exact norm_nonneg _
    have hs2 := hs1.sub hp_summ
    calc (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0)
        = (∑' p : ℕ, ((if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) -
            (if M ≤ p ∧ p.Prime then (p : ℂ) ^ (-w) else 0))) +
          (∑' p : ℕ, if M ≤ p ∧ p.Prime then (p : ℂ) ^ (-w) else 0) := by
          rw [← hs2.tsum_add hp_summ]; exact tsum_congr fun p => by ring
      _ = _ := by
          congr 1; exact tsum_congr fun p => by split_ifs <;> ring
  have hprod_eq : Complex.exp (∑' p : ℕ, if p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) =
      riemannZeta w := by
    have hhp_nat : HasProd (fun p : ℕ => if p.Prime then (1 - (p : ℂ) ^ (-w))⁻¹ else 1) (riemannZeta w) := by
      have heuler' : HasProd (fun p : { p : ℕ // p.Prime } => (1 - (p.val : ℂ) ^ (-w))⁻¹) (riemannZeta w) := heuler
      have hcomp : HasProd ((fun p : ℕ => if p.Prime then (1 - (p : ℂ) ^ (-w))⁻¹ else 1) ∘
          (Subtype.val : { p : ℕ // p.Prime } → ℕ)) (riemannZeta w) :=
        heuler'.congr_fun fun p => by
          dsimp only [Function.comp_apply]
          exact ite_eq_left p.property
      exact (Subtype.val_injective.hasProd_iff fun p hp =>
        ite_eq_right fun hpr => hp ⟨⟨p, hpr⟩, rfl⟩).mp hcomp
    have ht1 : Tendsto (fun N : ℕ => Complex.exp (∑ p ∈ Finset.range N,
          if p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0))
        atTop (𝓝 (Complex.exp (∑' p : ℕ, if p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp hlog_summ.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun N : ℕ => ∏ p ∈ Finset.range N,
          if p.Prime then (1 - (p : ℂ) ^ (-w))⁻¹ else 1) atTop (𝓝 (riemannZeta w)) :=
      hhp_nat.tendsto_prod_nat
    have heq_n : ∀ N : ℕ, Complex.exp (∑ p ∈ Finset.range N,
          if p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) else 0) =
        ∏ p ∈ Finset.range N, if p.Prime then (1 - (p : ℂ) ^ (-w))⁻¹ else 1 := fun N => by
      rw [Complex.exp_sum]; refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hpr : p.Prime
      · rw [ite_eq_left hpr, ite_eq_left hpr]
        have hlt : ‖(p : ℂ) ^ (-w)‖ < 1 := by
          rw [Complex.norm_natCast_cpow_of_pos hpr.pos, show (-w).re = -w.re by simp]
          exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)
        have hne : 1 - (p : ℂ) ^ (-w) ≠ 0 := fun h => by
          have : (p : ℂ) ^ (-w) = 1 := by linear_combination -h
          rw [this, norm_one] at hlt; linarith
        rw [Complex.exp_neg, Complex.exp_log hne]
      · simp [hpr]
    exact tendsto_nhds_unique (ht1.congr heq_n) ht2
  rw [← hprod_eq, hS_split, hT_split, add_assoc]

private lemma riemannZeta_exp_split {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w =
      Complex.exp ((∑ p ∈ (Finset.range P0).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-w))) +
        (∑' p : ℕ, if P0 ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) - (p : ℂ) ^ (-w) else 0) +
        (∑' p : ℕ, if P0 ≤ p ∧ p.Prime then (p : ℂ) ^ (-w) else 0)) :=
  riemannZeta_exp_split_aux P0 hw

private lemma analyticAt_log_one_sub_cpow {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - (k : ℂ) ^ (-w))) s := by
  have hlt : ‖(k : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), show (-s).re = -s.re by simp]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < k)) (by linarith)
  have hslit : 1 - (k : ℂ) ^ (-s) ∈ Complex.slitPlane := by
    left; simp only [Complex.sub_re, Complex.one_re]
    have := Complex.re_le_norm ((k : ℂ) ^ (-s)); linarith
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - (k : ℂ) ^ (-w)) s :=
    (differentiableAt_const 1).sub (differentiableAt_id.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
  exact hd.clog hslit

private lemma norm_neg_log_one_sub_sub_self_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [show 1 + -z = 1 - z by ring, norm_neg, show Complex.log (1 - z) - -z = -(-Complex.log (1 - z) - z) by ring,
    norm_neg] at h
  calc ‖-Complex.log (1 - z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := h
    _ ≤ ‖z‖ ^ 2 * 2 / 2 := by
        gcongr
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    _ = ‖z‖ ^ 2 := by ring

private lemma analyticAt_U_of_bound {c : ℕ → ℝ} {η C : ℝ}
    (hη : 0 < η) (hη1 : η < 1) (hC : 0 < C) (hc_bd : ∀ n : ℕ, |c n| ≤ 1)
    (hbd : ∀ x : ℝ, 1 ≤ x → |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n| ≤ C * x ^ η) :
    (∀ z : ℂ, η < z.re → AnalyticAt ℂ (fun w => w * ∫ x in Ioi (1 : ℝ),
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1))) z) ∧
    (∀ z : ℂ, 1 < z.re →
      LSeries (fun n => (c n : ℂ)) z = z * ∫ x in Ioi (1 : ℝ),
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))) := by
  let S : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n
  let g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun x => (S x : ℂ))
  have hmS : Measurable S :=
    (measurable_of_countable (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, c k)).comp
      (measurable_id'.nat_floor : Measurable fun x : ℝ => ⌊x⌋₊)
  have gm : Measurable g := (Complex.measurable_ofReal.comp hmS).indicator measurableSet_Ioi
  have hgb : ∀ x : ℝ, ‖g x‖ ≤ C * max 1 x ^ η := fun x => by
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [show g x = (S x : ℂ) from indicator_of_mem hx _,
        Complex.norm_real, Real.norm_eq_abs, max_eq_right (le_of_lt hx)]
      exact hbd x (le_of_lt hx)
    · simp only [g, indicator_of_notMem hx, norm_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have hloc : LocallyIntegrable g volume := fun x =>
    ⟨Metric.ball x 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
      (((continuous_const.mul ((continuous_const.max continuous_id).rpow_const
        fun _ => Or.inr hη.le)).continuousOn.integrableOn_compact
        (isCompact_closedBall x 1)).mono_set Metric.ball_subset_closedBall).mono'
        gm.aestronglyMeasurable.restrict (Eventually.of_forall hgb)⟩
  have heq : (fun w : ℂ => w * ∫ x in Ioi (1 : ℝ), (S x : ℂ) * (x : ℂ) ^ (-(w + 1))) =
      fun w => w * mellin g (-w) := by
    ext1 w; congr 1; rw [mellin]
    have he : (fun x : ℝ => (x : ℂ) ^ (-w - 1) • g x) =
        (Ioi (1 : ℝ)).indicator (fun x => (S x : ℂ) * (x : ℂ) ^ (-(w + 1))) := by
      ext1 x; by_cases h : x ∈ Ioi (1 : ℝ) <;> simp [g, h, show -w - 1 = -(w + 1) by ring, mul_comm]
    rw [he, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · have hdiff : DifferentiableOn ℂ (fun w => w * mellin g (-w)) {z : ℂ | η < z.re} := fun z hz => by
      have d : DifferentiableAt ℂ (mellin g) (-z) := by
        refine mellin_differentiableAt_of_isBigO_rpow (a := -η) (b := (-z).re - 1)
          (hloc.locallyIntegrableOn _) ?_ (by simp; linarith [show η < z.re from hz]) ?_ (by linarith)
        · refine Asymptotics.IsBigO.of_bound C ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          have := hgb x; rw [max_eq_right hx] at this
          simpa [neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) η)] using this
        · refine Asymptotics.IsBigO.of_bound 1 ?_
          filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
          simp [g, not_lt.mpr (le_of_lt hx)]
      exact (differentiableAt_id.mul (d.comp z differentiableAt_id.neg)).differentiableWithinAt
    rw [heq]
    exact fun z hz => (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) z hz
  · intro z hz
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (c k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ η := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have := hbd (n : ℝ) (by exact_mod_cast hn)
      rw [Nat.floor_natCast] at this
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) η)]
      exact this
    have hs_c : LSeriesSummable (fun n => (c n : ℂ)) z :=
      Summable.of_norm_bounded (LSeriesSummable_one_iff.mpr hz).norm fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term_zero]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div]
          exact div_le_div_of_nonneg_right (by simpa [Complex.norm_real, Real.norm_eq_abs] using hc_bd n) (norm_nonneg _)
    have hL := LSeries_eq_mul_integral (fun n => (c n : ℂ)) hη.le (by linarith : η < z.re) hs_c hO
    simpa [Complex.ofReal_sum] using hL

private lemma exists_R_for_Q {Q : ℕ → Bool} {M : ℕ}
    (hQP : ∀ p : ℕ, Q p = true → p.Prime ∧ M ≤ p)
    (hsumm_inv : Summable (fun p : ℕ => if Q p then (p : ℝ)⁻¹ else 0))
    (htsum_inv : (∑' p : ℕ, if Q p then (p : ℝ)⁻¹ else 0) ≤ 1 / 48) :
    ∃ (R : ℕ → Bool) (u : ℝ),
      (∀ k, R k = true → ¬ k.Prime) ∧
      (∀ r, R r = true → 2 ≤ r) ∧
      (∀ σ : ℝ, 0 < σ → Summable (fun r : ℕ => if R r then (r : ℝ) ^ (-σ) else 0)) ∧
      (∑' r : ℕ, if R r then -Real.log (1 - (r : ℝ)⁻¹) else 0) = u ∧
      (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * Real.exp u = 1 := by
  let u : ℝ := ∑' p : ℕ, if Q p then -Real.log (1 - (p : ℝ)⁻¹) else 0
  have hlog_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → -Real.log (1 - x) ≤ 2 * x := fun x hx0 hx1 => by
    have hpos : 0 < 1 - x := by linarith
    calc -Real.log (1 - x) = Real.log (1 - x)⁻¹ := (Real.log_inv _).symm
      _ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      _ = x / (1 - x) := by field_simp; ring
      _ ≤ 2 * x := by rw [div_le_iff₀ hpos]; nlinarith
  have hpt_le : ∀ p : ℕ, (if Q p then -Real.log (1 - (p : ℝ)⁻¹) else 0) ≤
      2 * (if Q p then (p : ℝ)⁻¹ else 0) := fun p => by
    by_cases hQp : Q p = true
    · rw [ite_eq_left hQp, ite_eq_left hQp]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hQP p hQp).1.two_le
      exact hlog_le (p : ℝ)⁻¹ (inv_nonneg.mpr (by linarith))
        (by rw [one_div]; exact inv_anti₀ (by norm_num) hp2)
    · rw [ite_eq_right hQp, ite_eq_right hQp, mul_zero]
  have hpt_nn : ∀ p : ℕ, 0 ≤ if Q p then -Real.log (1 - (p : ℝ)⁻¹) else 0 := fun p => by
    by_cases hQp : Q p = true
    · rw [ite_eq_left hQp]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hQP p hQp).1.one_lt
      have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      exact neg_nonneg.mpr (Real.log_nonpos (by linarith)
        (by linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ p by linarith)]))
    · rw [ite_eq_right hQp]
  have hlog_inv_summ : Summable (fun p : ℕ => if Q p then -Real.log (1 - (p : ℝ)⁻¹) else 0) :=
    Summable.of_nonneg_of_le hpt_nn hpt_le (hsumm_inv.mul_left 2)
  have hu0 : 0 ≤ u := tsum_nonneg hpt_nn
  have hu_le : u ≤ 1 / 24 := by
    have h1 := hlog_inv_summ.tsum_le_tsum hpt_le (hsumm_inv.mul_left 2)
    rw [tsum_mul_left] at h1; linarith
  have hu1 : u < -Real.log (1 - (2 * (6 : ℝ))⁻¹) := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 - (2 * (6 : ℝ))⁻¹)
    linarith
  obtain ⟨R, hRprop, hRsumm, hRbal⟩ := exists_composite_balance 6 le_rfl u hu0 hu1
  have hdisj : ∀ k, R k = true → ¬ k.Prime := fun k hk => (hRprop k hk).2.1
  have hR2 : ∀ r, R r = true → 2 ≤ r := fun r hr => by have := (hRprop r hr).1; omega
  have hα_bal : (∏' p : ℕ, if Q p then 1 - (p : ℝ)⁻¹ else 1) * Real.exp u = 1 := by
    have hhp : HasProd (fun p : ℕ => if Q p then 1 - (p : ℝ)⁻¹ else 1) (Real.exp (-u)) := by
      have ht := Real.continuous_exp.continuousAt.tendsto.comp hlog_inv_summ.hasSum.neg
      exact ht.congr fun s => by
        dsimp only [Function.comp_apply]
        rw [Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases hQp : Q p = true
        · rw [ite_eq_left hQp, ite_eq_left hQp, neg_neg]
          have hp2 := (hQP p hQp).1.two_le
          have hpos : 0 < 1 - (p : ℝ)⁻¹ :=
            sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p)))
          exact Real.exp_log hpos
        · simp [hQp]
    rw [hhp.tprod_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact ⟨R, u, hdisj, hR2, hRsumm, hRbal, hα_bal⟩

private lemma analyticAt_HR {R : ℕ → Bool}
    (hR2 : ∀ r, R r = true → 2 ≤ r)
    (hRsumm : ∀ σ : ℝ, 0 < σ → Summable (fun r : ℕ => if R r then (r : ℝ) ^ (-σ) else 0))
    {s : ℂ} (hs : 1 / 5 < s.re) :
    AnalyticAt ℂ (fun s => Complex.exp (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0)) s := by
  refine (analyticAt_tsum_on_halfplane (σ₀ := 0)
    (fun r z hz => by
      by_cases hRr : R r = true
      · have hd := (analyticAt_log_one_sub_cpow (hR2 r hRr) hz).neg
        exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [hRr])).differentiableWithinAt
      · simp [hRr]; exact differentiableWithinAt_const _)
    (fun σ₁ hσ₁ => by
      let r0 : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (1 / σ₁)))
      let g : ℕ → ℝ := fun r =>
        if r < r0 then (if R r then -Real.log (1 - (r : ℝ) ^ (-σ₁)) + 5 else 0)
        else (if R r then 2 * (r : ℝ) ^ (-σ₁) else 0)
      refine ⟨g, ?_, ?_⟩
      · have htail : Summable (fun r : ℕ => if R r then 2 * (r : ℝ) ^ (-σ₁) else 0) :=
          (hRsumm σ₁ hσ₁).mul_left 2 |>.congr fun r => by split_ifs <;> ring
        refine htail.congr_cofinite ?_
        rw [Nat.cofinite_eq_atTop]
        refine Filter.eventually_of_mem (eventually_ge_atTop r0) fun r hr => ?_
        dsimp only [g]; rw [ite_eq_right (not_lt.mpr hr)]
      · intro r z hz
        dsimp only [g]
        by_cases hRr : R r = true
        · have hr2 : 2 ≤ r := hR2 r hRr
          have hr_pow_z : (r : ℝ) ^ (-z.re) ≤ (r : ℝ) ^ (-σ₁) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ r)) (by linarith)
          by_cases hlt : r < r0
          · rw [ite_eq_left hlt, ite_eq_left hRr, ite_eq_left hRr, norm_neg]
            have hlt1 : (r : ℝ) ^ (-σ₁) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < r)) (by linarith)
            have hlo : 1 - (r : ℝ) ^ (-σ₁) ≤ ‖1 - (r : ℂ) ^ (-z)‖ := by
              have h1 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) ^ (-z))
              rw [norm_one, Complex.norm_natCast_cpow_of_pos (by omega), show (-z).re = -z.re by simp] at h1
              linarith
            have hhi : ‖1 - (r : ℂ) ^ (-z)‖ ≤ 2 := by
              calc ‖1 - (r : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) ^ (-z)‖ := norm_sub_le _ _
                _ = 1 + (r : ℝ) ^ (-z.re) := by
                    rw [norm_one, Complex.norm_natCast_cpow_of_pos (by omega), show (-z).re = -z.re by simp]
                _ ≤ 2 := by linarith
            have hpos : 0 < 1 - (r : ℝ) ^ (-σ₁) := by linarith
            have hre_bd : |Real.log ‖1 - (r : ℂ) ^ (-z)‖| ≤ -Real.log (1 - (r : ℝ) ^ (-σ₁)) + 1 := by
              rw [abs_le]
              refine ⟨?_, ?_⟩
              · linarith [Real.log_le_log hpos hlo]
              · have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
                have := Real.log_le_log (lt_of_lt_of_le hpos hlo) hhi
                have hnn : 0 ≤ -Real.log (1 - (r : ℝ) ^ (-σ₁)) :=
                  neg_nonneg.mpr (Real.log_nonpos hpos.le (by linarith [Real.rpow_nonneg (Nat.cast_nonneg r) (-σ₁)]))
                linarith
            have him_bd : |(1 - (r : ℂ) ^ (-z)).arg| ≤ 4 :=
              (Complex.abs_arg_le_pi _).trans (by linarith [Real.pi_le_four])
            have hlog_norm : ‖Complex.log (1 - (r : ℂ) ^ (-z))‖ ≤
                |Real.log ‖1 - (r : ℂ) ^ (-z)‖| + |(1 - (r : ℂ) ^ (-z)).arg| := by
              calc ‖Complex.log (1 - (r : ℂ) ^ (-z))‖
                  = ‖((Real.log ‖1 - (r : ℂ) ^ (-z)‖ : ℝ) : ℂ) + (((1 - (r : ℂ) ^ (-z)).arg : ℝ) : ℂ) * I‖ := by
                    rw [Complex.log]
                _ ≤ ‖((Real.log ‖1 - (r : ℂ) ^ (-z)‖ : ℝ) : ℂ)‖ +
                      ‖(((1 - (r : ℂ) ^ (-z)).arg : ℝ) : ℂ) * I‖ := norm_add_le _ _
                _ = _ := by simp [Complex.norm_real]
            linarith
          · rw [ite_eq_right hlt, ite_eq_left hRr, ite_eq_left hRr, norm_neg]
            push Not at hlt
            have hr_pow : (r : ℝ) ^ (-σ₁) ≤ 1 / 2 := by
              have h1 : (2 : ℝ) ^ (1 / σ₁) ≤ (r : ℝ) := (Nat.le_ceil _).trans
                (by exact_mod_cast (le_max_right _ _).trans hlt)
              have h2 : (2 : ℝ) ≤ (r : ℝ) ^ σ₁ := by
                have := Real.rpow_le_rpow (by positivity) h1 hσ₁.le
                rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hσ₁.ne', Real.rpow_one] at this
              rw [Real.rpow_neg (by positivity), one_div]; exact inv_anti₀ (by norm_num) h2
            have hnz : ‖-((r : ℂ) ^ (-z))‖ ≤ 1 / 2 := by
              rw [norm_neg, Complex.norm_natCast_cpow_of_pos (by omega), show (-z).re = -z.re by simp]
              linarith
            have h := Complex.norm_log_one_add_half_le_self hnz
            rw [show 1 + -((r : ℂ) ^ (-z)) = 1 - (r : ℂ) ^ (-z) by ring, norm_neg,
              Complex.norm_natCast_cpow_of_pos (by omega), show (-z).re = -z.re by simp] at h
            linarith [Real.rpow_nonneg (Nat.cast_nonneg r) (-σ₁)]
        · simp [hRr]) s (by linarith)).cexp

private lemma analyticAt_T2 {Q : ℕ → Bool} {M : ℕ} (hM : 2 ^ 20 ≤ M)
    (hQP : ∀ p : ℕ, Q p = true → p.Prime ∧ M ≤ p)
    (hsumm_25 : Summable (fun p : ℕ => if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0))
    {s : ℂ} (hs : 1 / 5 < s.re) :
    AnalyticAt ℂ (fun s => ∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s) else 0) s := by
  refine analyticAt_tsum_on_halfplane (σ₀ := 1 / 5)
    (fun p z hz => by
      by_cases hQp : Q p = true
      · have hpr := (hQP p hQp).1
        have hz_re : 0 < z.re := by linarith [show 1 / 5 < z.re from hz]
        have hd : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - (p : ℂ) ^ (-w)) + (p : ℂ) ^ (-w)) z :=
          (analyticAt_log_one_sub_cpow hpr.two_le hz_re).add
            (differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hpr.ne_zero)))
        exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun w => by rw [ite_eq_left hQp])).differentiableWithinAt
      · simp [hQp]; exact differentiableWithinAt_const _)
    (fun σ₁ hσ₁ =>
      ⟨fun p => if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0, hsumm_25, fun p z hz => by
        dsimp only
        by_cases hQp : Q p = true
        · rw [ite_eq_left hQp, ite_eq_left hQp]
          have hpM : 2 ^ 20 ≤ p := hM.trans (hQP p hQp).2
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hQP p hQp).1.pos
          have hz_le : ‖(p : ℂ) ^ (-z)‖ ≤ 1 / 2 := by
            rw [Complex.norm_natCast_cpow_of_pos (hQP p hQp).1.pos, show (-z).re = -z.re by simp]
            have hp2 : (2 : ℝ) ^ 20 ≤ (p : ℝ) := by exact_mod_cast hpM
            calc (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-(1 / 5 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hQP p hQp).1.one_le) (by linarith)
              _ ≤ ((2 : ℝ) ^ 20) ^ (-(1 / 5 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by norm_num)
              _ = (2 : ℝ) ^ (-4 : ℝ) := by
                  rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
          have hlog_bd := norm_neg_log_one_sub_sub_self_le hz_le
          rw [show -Complex.log (1 - (p : ℂ) ^ (-z)) - (p : ℂ) ^ (-z) =
            -(Complex.log (1 - (p : ℂ) ^ (-z)) + (p : ℂ) ^ (-z)) by ring, norm_neg] at hlog_bd
          refine hlog_bd.trans ?_
          rw [Complex.norm_natCast_cpow_of_pos (hQP p hQp).1.pos, show (-z).re = -z.re by simp,
            ← Real.rpow_natCast ((p : ℝ) ^ (-z.re)) 2, ← Real.rpow_mul hp_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hQP p hQp).1.one_le)
            (by push_cast; linarith)
        · simp [hQp]⟩) s hs

private lemma analyticAt_Sfin (M : ℕ) {w : ℂ} (hw : 0 < w.re) :
    AnalyticAt ℂ (fun w => ∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-w))) w := by
  have hd : DifferentiableOn ℂ (fun w => ∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-w)))
      {z : ℂ | 0 < z.re} := fun z hz =>
    DifferentiableWithinAt.fun_sum fun p hp =>
      (analyticAt_log_one_sub_cpow (Finset.mem_filter.mp hp).2.two_le hz).neg.differentiableWithinAt
  exact (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) w hw

private lemma analyticAt_R2 (M : ℕ) (hM : 2 ^ 20 ≤ M) {w : ℂ} (hw : 1 / 2 < w.re) :
    AnalyticAt ℂ (fun w => ∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) - (p : ℂ) ^ (-w) else 0) w := by
  refine analyticAt_tsum_on_halfplane (σ₀ := 1 / 2)
    (fun p z hz => by
      by_cases hp : M ≤ p ∧ p.Prime
      · have hz_re : 0 < z.re := by linarith [show 1 / 2 < z.re from hz]
        have hd : DifferentiableAt ℂ (fun v : ℂ => -Complex.log (1 - (p : ℂ) ^ (-v)) - (p : ℂ) ^ (-v)) z :=
          (analyticAt_log_one_sub_cpow hp.2.two_le hz_re).neg.sub
            (differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.2.ne_zero)))
        exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun v => by rw [ite_eq_left hp])).differentiableWithinAt
      · simp [hp]; exact differentiableWithinAt_const _)
    (fun σ₁ hσ₁ =>
      ⟨fun p => (p : ℝ) ^ (-2 * σ₁), Real.summable_nat_rpow.mpr (by linarith), fun p z hz => by
        by_cases hp : M ≤ p ∧ p.Prime
        · rw [ite_eq_left hp]
          have hz_le : ‖(p : ℂ) ^ (-z)‖ ≤ 1 / 2 := by
            rw [Complex.norm_natCast_cpow_of_pos hp.2.pos, show (-z).re = -z.re by simp]
            have hp2 : (2 : ℝ) ^ 20 ≤ (p : ℝ) := by exact_mod_cast (hM.trans hp.1)
            calc (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.2.one_le) (by linarith)
              _ ≤ ((2 : ℝ) ^ 20) ^ (-(1 / 2 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hp2 (by norm_num)
              _ = (2 : ℝ) ^ (-10 : ℝ) := by
                  rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
          refine (norm_neg_log_one_sub_sub_self_le hz_le).trans ?_
          rw [Complex.norm_natCast_cpow_of_pos hp.2.pos, show (-z).re = -z.re by simp,
            ← Real.rpow_natCast ((p : ℝ) ^ (-z.re)) 2, ← Real.rpow_mul (Nat.cast_nonneg p)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.2.one_le)
            (by push_cast; linarith)
        · simp [hp]; positivity⟩) w hw

private lemma bh02_fact_eq {Q R : ℕ → Bool} {M : ℕ} {δ β : ℝ}
    {cU q : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ_eq : β = 2 / 5 - 2 * δ)
    (hQP : ∀ p : ℕ, Q p = true → p.Prime ∧ M ≤ p)
    (hdisj : ∀ k, R k = true → ¬ k.Prime)
    (hR2 : ∀ r, R r = true → 2 ≤ r)
    (hRsumm : ∀ σ : ℝ, 0 < σ → Summable (fun r : ℕ => if R r then (r : ℝ) ^ (-σ) else 0))
    (hsumm_25 : Summable (fun p : ℕ => if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0))
    (hq_eq : ∀ p : ℕ, M ≤ p → p.Prime → q p = (p : ℝ) ^ (β - 1))
    (hq_bd : ∀ p : ℕ, 0 ≤ q p ∧ q p ≤ 1)
    (hcU_eq : ∀ n : ℕ, cU n = if M ≤ n ∧ n.Prime then xiBool (q n) (Q n) * (n : ℝ) ^ (-(1 / 5 - δ / 4)) else 0)
    (hF_eq_L : ∀ s : ℂ, 1 < s.re → FBeurl (PBeurl Q R) s = (s - 1) * LSeries (fun n => (dBeurl (PBeurl Q R) n : ℂ)) s)
    (hU_eq_L : ∀ z : ℂ, 1 < z.re →
      LSeries (fun n => (cU n : ℂ)) z = z * ∫ x in Ioi (1 : ℝ),
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1)))
    {s : ℂ} (hs : 2 < s.re) :
    FBeurl (PBeurl Q R) s =
      ZBeurl s *
        (invZeta (s + 1 - (β : ℂ)) * Complex.exp
          ((∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-(s + 1 - (β : ℂ))))) +
           (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-(s + 1 - (β : ℂ)))) -
             (p : ℂ) ^ (-(s + 1 - (β : ℂ))) else 0) +
           (-((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) * ∫ x in Ioi (1 : ℝ),
             ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n : ℝ) : ℂ) *
               (x : ℂ) ^ (-((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) + 1)))) +
           (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s) else 0))) *
        Complex.exp (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0) := by
  have hs1' : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by subst h; norm_num at hs
  have hw1 : 1 < (s + 1 - (β : ℂ)).re := by simp [hβ_eq]; linarith
  have hwne1 : s + 1 - (β : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [hβ_eq] at this; linarith
  rw [hF_eq_L s hs1', LSeries_dBeurl_eq_mul hdisj (fun p hp => (hQP p hp).1) hR2 hRsumm hs1',
    (LSeries_dOne_eq_mul_zeta (fun p hp => (hQP p hp).1) hs1').2,
    (LSeries_dSet_R hR2 hRsumm (by linarith)).2, ZBeurl, ite_eq_right hs1,
    invZeta_eq_inv hwne1, riemannZeta_exp_split_aux M hw1, ← Complex.exp_neg]
  have hUs : -((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) * ∫ x in Ioi (1 : ℝ),
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n : ℝ) : ℂ) *
        (x : ℂ) ^ (-((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) + 1))) =
      -∑' p : ℕ, if M ≤ p ∧ p.Prime then (xiBool (q p) (Q p) : ℂ) * (p : ℂ) ^ (-s) else 0 := by
    rw [← hU_eq_L (s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) (by simp; linarith)]
    congr 1; unfold LSeries; refine tsum_congr fun p => ?_
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [LSeries.term_zero, Nat.not_prime_zero]
    · rw [LSeries.term_of_ne_zero hp0, hcU_eq p]
      split_ifs with hp
      · have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
        rw [Complex.ofReal_mul, Complex.ofReal_cpow hp_pos.le, Complex.ofReal_natCast, div_eq_mul_inv,
          ← Complex.cpow_neg, mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp0)]
        congr 2; push_cast; ring
      · simp
  have hQ_s : Summable (fun p : ℕ => if Q p then (p : ℂ) ^ (-s) else 0) :=
    Summable.of_norm_bounded (g := fun p : ℕ => (p : ℝ) ^ (-s.re))
      (Real.summable_nat_rpow.mpr (by linarith)) fun p => by
      split_ifs with h
      · rw [Complex.norm_natCast_cpow_of_pos (hQP p h).1.pos, show (-s).re = -s.re by simp]
      · simp; positivity
  have hq_s : Summable (fun p : ℕ => if M ≤ p ∧ p.Prime then (p : ℂ) ^ (-(s + 1 - (β : ℂ))) else 0) :=
    Summable.of_norm_bounded (g := fun p : ℕ => (p : ℝ) ^ (-(s + 1 - (β : ℂ)).re))
      (Real.summable_nat_rpow.mpr (by linarith)) fun p => by
      split_ifs with h
      · rw [Complex.norm_natCast_cpow_of_pos h.2.pos, show (-(s + 1 - (β : ℂ))).re = -(s + 1 - (β : ℂ)).re by simp]
      · simp; positivity
  have hxi_s : Summable (fun p : ℕ => if M ≤ p ∧ p.Prime then (xiBool (q p) (Q p) : ℂ) * (p : ℂ) ^ (-s) else 0) :=
    Summable.of_norm_bounded (g := fun p : ℕ => (p : ℝ) ^ (-s.re))
      (Real.summable_nat_rpow.mpr (by linarith)) fun p => by
      split_ifs with h
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos h.2.pos, show (-s).re = -s.re by simp]
        exact mul_le_of_le_one_left (by positivity) (abs_xiBool_le_one (hq_bd p).1 (hq_bd p).2 _)
      · simp; positivity
  have hT2s : Summable (fun p : ℕ => if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s) else 0) := by
    refine Summable.of_norm_bounded hsumm_25 fun p => ?_
    by_cases hQp : Q p = true
    · rw [ite_eq_left hQp, ite_eq_left hQp]
      have hpr := (hQP p hQp).1
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hz_le : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        rw [Complex.norm_natCast_cpow_of_pos hpr.pos, show (-s).re = -s.re by simp]
        calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le) (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hpr.two_le) (by norm_num)
          _ = 1 / 2 := by norm_num
      have hlog_bd := norm_neg_log_one_sub_sub_self_le hz_le
      rw [show -Complex.log (1 - (p : ℂ) ^ (-s)) - (p : ℂ) ^ (-s) =
        -(Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s)) by ring, norm_neg] at hlog_bd
      refine hlog_bd.trans ?_
      rw [Complex.norm_natCast_cpow_of_pos hpr.pos, show (-s).re = -s.re by simp,
        ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le) (by push_cast; linarith)
    · simp [hQp]
  have hsplit_Q : (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0) =
      -(∑' p : ℕ, if Q p then (p : ℂ) ^ (-s) else 0) +
      (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s) else 0) := by
    rw [← tsum_neg, ← hQ_s.neg.tsum_add hT2s]
    exact tsum_congr fun p => by split_ifs <;> ring
  have hQ_eq : (∑' p : ℕ, if Q p then (p : ℂ) ^ (-s) else 0) =
      (∑' p : ℕ, if M ≤ p ∧ p.Prime then (p : ℂ) ^ (-(s + 1 - (β : ℂ))) else 0) +
      (∑' p : ℕ, if M ≤ p ∧ p.Prime then (xiBool (q p) (Q p) : ℂ) * (p : ℂ) ^ (-s) else 0) := by
    rw [← hq_s.tsum_add hxi_s]; refine tsum_congr fun p => ?_
    by_cases hp : M ≤ p ∧ p.Prime
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hqp : (q p : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (-(s + 1 - (β : ℂ))) := by
        rw [hq_eq p hp.1 hp.2, Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast,
          ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.2.ne_zero)]
        congr 1; push_cast; ring
      unfold xiBool; rw [← hqp]
      cases hQp : Q p with
      | false => simp
      | true => simp; ring
    · have hQf : Q p = false := by
        cases hv : Q p with
        | false => rfl
        | true => exact absurd ⟨(hQP p hv).2, (hQP p hv).1⟩ hp
      simp [hp, hQf]
  have hcomb : (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0) =
      -((∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-(s + 1 - (β : ℂ))))) +
        (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-(s + 1 - (β : ℂ)))) -
          (p : ℂ) ^ (-(s + 1 - (β : ℂ))) else 0) +
        (∑' p : ℕ, if M ≤ p ∧ p.Prime then (p : ℂ) ^ (-(s + 1 - (β : ℂ))) else 0)) +
      ((∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-(s + 1 - (β : ℂ))))) +
       (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-(s + 1 - (β : ℂ)))) -
         (p : ℂ) ^ (-(s + 1 - (β : ℂ))) else 0) +
       (-((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) * ∫ x in Ioi (1 : ℝ),
         ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n : ℝ) : ℂ) *
           (x : ℂ) ^ (-((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) + 1)))) +
       (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s) else 0)) := by
    rw [hUs, hsplit_Q, hQ_eq]; ring
  have heq_exp := congrArg Complex.exp hcomb
  rw [Complex.exp_add] at heq_exp
  calc (s - 1) * (riemannZeta s * Complex.exp (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0) *
          Complex.exp (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0))
      = (s - 1) * riemannZeta s *
          Complex.exp (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) else 0) *
          Complex.exp (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0) := by ring
    _ = _ := by rw [heq_exp]

private lemma bh02_bad_eq {F G H : ℂ → ℂ} {β : ℝ}
    (hβ_gt15 : 1 / 5 < β) (hβ_hi : β < 2 / 5)
    (hZ_an : ∀ s : ℂ, 1 / 5 < s.re → AnalyticAt ℂ ZBeurl s)
    (hG_an : ∀ s : ℂ, 1 / 5 < s.re → AnalyticAt ℂ G s)
    (hH_an : ∀ s : ℂ, 1 / 5 < s.re → AnalyticAt ℂ H s)
    (hH_ne : ∀ s : ℂ, H s ≠ 0)
    (hF_fact : ∀ s : ℂ, 1 / 5 < s.re → F s = ZBeurl s * G s * H s)
    (hG_zero : ∀ s : ℂ, 1 / 5 < s.re → (G s = 0 ↔ s = (β : ℂ))) :
    {s : ℂ | 1 / 5 < s.re ∧ ¬ (analyticOrderAt F s = analyticOrderAt ZBeurl s)} = {(β : ℂ)} := by
  have hconn : IsPreconnected {z : ℂ | 1 / 5 < z.re} :=
    (convex_halfSpace_gt Complex.reCLM.isLinear (1 / 5)).isPreconnected
  have hZ_ne_top : ∀ s : ℂ, 1 / 5 < s.re → analyticOrderAt ZBeurl s ≠ ⊤ := fun s hs htop => by
    have hZ_on : AnalyticOnNhd ℂ ZBeurl {z : ℂ | 1 / 5 < z.re} := hZ_an
    have h1_eq := hZ_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn hs (analyticOrderAt_eq_top.mp htop)
    have h1 := h1_eq (show (1 : ℂ) ∈ {z : ℂ | 1 / 5 < z.re} by show (1 / 5 : ℝ) < (1 : ℂ).re; norm_num)
    simp [ZBeurl] at h1
  have hG_ne_top : analyticOrderAt G (β : ℂ) ≠ ⊤ := fun htop => by
    have hG_on : AnalyticOnNhd ℂ G {z : ℂ | 1 / 5 < z.re} := hG_an
    have h1_eq := hG_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn (by show (1 / 5 : ℝ) < (β : ℂ).re; simp; linarith) (analyticOrderAt_eq_top.mp htop)
    have h1 := h1_eq (show (2 : ℂ) ∈ {z : ℂ | 1 / 5 < z.re} by show (1 / 5 : ℝ) < (2 : ℂ).re; norm_num)
    have h2ne : (2 : ℂ) ≠ (β : ℂ) := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact h2ne ((hG_zero 2 (by show (1 / 5 : ℝ) < (2 : ℂ).re; norm_num)).mp h1)
  ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, hneq⟩
    by_contra hneβ
    have hGnz : G s ≠ 0 := fun h => hneβ ((hG_zero s hs).mp h)
    have hev : F =ᶠ[𝓝 s] (ZBeurl * (G * H)) := by
      have hmem : ∀ᶠ z : ℂ in 𝓝 s, 1 / 5 < z.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
      filter_upwards [hmem] with z hz
      show F z = ZBeurl z * (G z * H z)
      rw [hF_fact z hz, mul_assoc]
    apply hneq
    rw [analyticOrderAt_congr hev,
      analyticOrderAt_mul (hZ_an s hs) ((hG_an s hs).mul (hH_an s hs)),
      ((hG_an s hs).mul (hH_an s hs)).analyticOrderAt_eq_zero.mpr (mul_ne_zero hGnz (hH_ne s))]
    exact add_zero _
  · rintro rfl
    have hβre : 1 / 5 < (β : ℂ).re := by simp; linarith
    refine ⟨hβre, fun heq => ?_⟩
    have hev : F =ᶠ[𝓝 (β : ℂ)] (ZBeurl * (G * H)) := by
      have hmem : ∀ᶠ z : ℂ in 𝓝 (β : ℂ), 1 / 5 < z.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hβre
      filter_upwards [hmem] with z hz
      show F z = ZBeurl z * (G z * H z)
      rw [hF_fact z hz, mul_assoc]
    rw [analyticOrderAt_congr hev,
      analyticOrderAt_mul (hZ_an _ hβre) ((hG_an _ hβre).mul (hH_an _ hβre)),
      analyticOrderAt_mul (hG_an _ hβre) (hH_an _ hβre),
      (hH_an _ hβre).analyticOrderAt_eq_zero.mpr (hH_ne _), add_zero] at heq
    have hGpos : 0 < analyticOrderAt G (β : ℂ) :=
      pos_iff_ne_zero.mpr fun h0 => ((hG_an _ hβre).analyticOrderAt_eq_zero.mp h0)
        ((hG_zero _ hβre).mpr rfl)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hZ_ne_top (β : ℂ) hβre)
    rw [← hn] at heq
    cases hG : analyticOrderAt G (β : ℂ) with
    | top => exact hG_ne_top hG
    | coe m =>
      rw [hG] at heq hGpos
      have hm : 0 < m := by exact_mod_cast hGpos
      have : n + m = n := by exact_mod_cast heq
      omega

private lemma bh02_from_QR (hRH : RiemannHypothesis) {Q R : ℕ → Bool} {M : ℕ}
    {δ β C_P C_U : ℝ} (hM : 2 ^ 20 ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    (hβ_eq : β = 2 / 5 - 2 * δ) (hβ_gt15 : 1 / 5 < β) (hβ_hi : β < 2 / 5)
    (hCP : 0 < C_P) (hCU : 0 < C_U)
    (hQP : ∀ p : ℕ, Q p = true → p.Prime ∧ M ≤ p)
    (hdisj : ∀ k, R k = true → ¬ k.Prime)
    (hR2 : ∀ r, R r = true → 2 ≤ r)
    (hRsumm : ∀ σ : ℝ, 0 < σ → Summable (fun r : ℕ => if R r then (r : ℝ) ^ (-σ) else 0))
    (hsumm_25 : Summable (fun p : ℕ => if Q p then (p : ℝ) ^ (-(2 / 5 : ℝ)) else 0))
    (hP_bd : ∀ x : ℝ, 1 ≤ x → |ABeurl (PBeurl Q R) x - x| ≤ C_P * x ^ (1 / 5 : ℝ))
    {q : ℕ → ℝ} (hq_eq : ∀ p : ℕ, M ≤ p → p.Prime → q p = (p : ℝ) ^ (β - 1))
    (hq_bd : ∀ p : ℕ, 0 ≤ q p ∧ q p ≤ 1)
    (hU_bd : ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ (Finset.Icc M ⌊x⌋₊).filter Nat.Prime,
        xiBool (q p) (Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4))| ≤ C_U * x ^ (δ / 16)) :
    regularBeurl (PBeurl Q R) (1 / 5) C_P ∧
    {s : ℂ | 1 / 5 < s.re ∧ ¬ eqOrdBeurl (PBeurl Q R) s}.Finite ∧
    ¬ eqOrdBeurl (PBeurl Q R) (β : ℂ) := by
  let P : ℕ → Bool := PBeurl Q R
  obtain ⟨hreg, hF_eq_L⟩ := regularBeurl_of_count_bound P (by norm_num) (by norm_num) hCP hP_bd
  let cU : ℕ → ℝ := fun n =>
    if M ≤ n ∧ n.Prime then xiBool (q n) (Q n) * (n : ℝ) ^ (-(1 / 5 - δ / 4)) else 0
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2 ^ 20) hM
  have hcU_bd : ∀ x : ℝ, 1 ≤ x → |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n| ≤ C_U * x ^ (δ / 16) := fun x hx => by
    have heq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n) =
        ∑ p ∈ (Finset.Icc M ⌊x⌋₊).filter Nat.Prime,
          xiBool (q p) (Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4)) := by
      rw [Finset.sum_filter]; symm
      calc (∑ p ∈ Finset.Icc M ⌊x⌋₊, if p.Prime then xiBool (q p) (Q p) * (p : ℝ) ^ (-(1 / 5 - δ / 4)) else 0)
          = ∑ p ∈ Finset.Icc M ⌊x⌋₊, cU p := Finset.sum_congr rfl fun p hp => by
              dsimp only [cU]; by_cases hpr : p.Prime <;> simp [hpr, (Finset.mem_Icc.mp hp).1]
        _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n := Finset.sum_subset
              (fun p hp => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hp).1; omega, (Finset.mem_Icc.mp hp).2⟩)
              fun p hp hnp => by
                have hlt : ¬ M ≤ p := fun hge => hnp (Finset.mem_Icc.mpr ⟨hge, (Finset.mem_Icc.mp hp).2⟩)
                dsimp only [cU]; rw [ite_eq_right (fun h => hlt h.1)]
    rw [heq]; exact hU_bd x hx
  have hcU_le1 : ∀ n : ℕ, |cU n| ≤ 1 := fun n => by
    dsimp only [cU]; split_ifs with h
    · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast h.2.pos) _)]
      exact (mul_le_mul (abs_xiBool_le_one (hq_bd n).1 (hq_bd n).2 _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h.2.one_le) (by linarith))
        (by positivity) zero_le_one).trans_eq (mul_one _)
    · simp
  obtain ⟨hU_an_raw, hU_eq_L⟩ := analyticAt_U_of_bound (c := cU) (by linarith : 0 < δ / 16)
    (by linarith : δ / 16 < 1) hCU hcU_le1 hcU_bd
  let H_R : ℂ → ℂ := fun s =>
    Complex.exp (∑' r : ℕ, if R r then -Complex.log (1 - (r : ℂ) ^ (-s)) else 0)
  let G_Q : ℂ → ℂ := fun s =>
    invZeta (s + 1 - (β : ℂ)) * Complex.exp
      ((∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-(s + 1 - (β : ℂ))))) +
       (∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-(s + 1 - (β : ℂ)))) -
         (p : ℂ) ^ (-(s + 1 - (β : ℂ))) else 0) +
       (-((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) * ∫ x in Ioi (1 : ℝ),
         ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n : ℝ) : ℂ) *
           (x : ℂ) ^ (-((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) + 1)))) +
       (∑' p : ℕ, if Q p then Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s) else 0))
  have hHR_an : ∀ s : ℂ, 1 / 5 < s.re → AnalyticAt ℂ H_R s := fun s hs => analyticAt_HR hR2 hRsumm hs
  have hshift_an : ∀ (f : ℂ → ℂ) (c s : ℂ), AnalyticAt ℂ f (s + c) →
      AnalyticAt ℂ (fun z => f (z + c)) s := fun f c s hf =>
    AnalyticAt.comp (g := f) (f := fun z => z + c) hf (analyticAt_id.add analyticAt_const)
  have hU_an : ∀ s : ℂ, 1 / 5 < s.re → AnalyticAt ℂ (fun s =>
      -((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) * ∫ x in Ioi (1 : ℝ),
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n : ℝ) : ℂ) *
          (x : ℂ) ^ (-((s - ((1 / 5 - δ / 4 : ℝ) : ℂ)) + 1)))) s := fun s hs => by
    have hre : δ / 16 < (s + -((1 / 5 - δ / 4 : ℝ) : ℂ)).re := by simp; linarith
    have h1 := hshift_an
      (fun w => w * ∫ x in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cU n : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1)))
      (-((1 / 5 - δ / 4 : ℝ) : ℂ)) s (hU_an_raw _ hre)
    exact h1.neg.congr (Eventually.of_forall fun z => by
      dsimp only [Pi.neg_apply]
      rw [← sub_eq_add_neg])
  have hiz_an : ∀ w : ℂ, 1 / 2 < w.re → AnalyticAt ℂ invZeta w := fun w hw => by
    have hd : DifferentiableOn ℂ invZeta {z : ℂ | 1 / 2 < z.re} :=
      fun z hz => (invZeta_differentiableAt hRH hz).differentiableWithinAt
    exact (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) w hw
  have hGQ_an : ∀ s : ℂ, 1 / 5 < s.re → AnalyticAt ℂ G_Q s := fun s hs => by
    have hw : 1 / 2 < (s + (1 - (β : ℂ))).re := by simp [hβ_eq]; linarith
    have h1 := hshift_an invZeta (1 - (β : ℂ)) s (hiz_an _ hw)
    have h2 := hshift_an (fun w => ∑ p ∈ (Finset.range M).filter Nat.Prime, -Complex.log (1 - (p : ℂ) ^ (-w)))
      (1 - (β : ℂ)) s (analyticAt_Sfin M (by linarith))
    have h3 := hshift_an (fun w => ∑' p : ℕ, if M ≤ p ∧ p.Prime then -Complex.log (1 - (p : ℂ) ^ (-w)) - (p : ℂ) ^ (-w) else 0)
      (1 - (β : ℂ)) s (analyticAt_R2 M hM hw)
    have h4 := hU_an s hs
    have h5 := analyticAt_T2 hM hQP hsumm_25 hs
    exact (h1.mul (((h2.add h3).add h4).add h5).cexp).congr (Eventually.of_forall fun z => by
      dsimp only [G_Q, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
      rw [show z + 1 - (β : ℂ) = z + (1 - (β : ℂ)) by ring])
  have hF_fact : ∀ s : ℂ, 1 / 5 < s.re → FBeurl P s = ZBeurl s * G_Q s * H_R s := by
    have hconn : IsPreconnected {s : ℂ | 1 / 5 < s.re} :=
      (convex_halfSpace_gt Complex.reCLM.isLinear (1 / 5)).isPreconnected
    have hF_an : AnalyticOnNhd ℂ (FBeurl P) {s : ℂ | 1 / 5 < s.re} := fun s hs => (hreg.2.2.2 s hs).2.1
    have hRHS_an : AnalyticOnNhd ℂ (fun s => ZBeurl s * G_Q s * H_R s) {s : ℂ | 1 / 5 < s.re} :=
      fun s hs => ((hreg.2.2.2 s hs).2.2.mul (hGQ_an s hs)).mul (hHR_an s hs)
    have h3 : (3 : ℂ) ∈ {s : ℂ | 1 / 5 < s.re} := by show (1 / 5 : ℝ) < (3 : ℂ).re; norm_num
    refine hF_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hconn h3 ?_
    have hmem2 : ∀ᶠ s : ℂ in 𝓝 (3 : ℂ), 2 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (2 : ℝ) < (3 : ℂ).re; norm_num)
    filter_upwards [hmem2] with s hs
    exact bh02_fact_eq hδ0 hδ1 hβ_eq hQP hdisj hR2 hRsumm hsumm_25 hq_eq hq_bd (fun _ => rfl)
      hF_eq_L hU_eq_L hs
  have hGQ_zero_iff : ∀ s : ℂ, 1 / 5 < s.re → (G_Q s = 0 ↔ s = (β : ℂ)) := fun s hs => by
    dsimp only [G_Q]
    rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
    have hw : 1 / 2 < (s + 1 - (β : ℂ)).re := by simp [hβ_eq]; linarith
    constructor
    · intro h
      by_contra hne
      have hwne : s + 1 - (β : ℂ) ≠ 1 := fun h1 => hne (by linear_combination h1)
      rw [invZeta_eq_inv hwne, inv_eq_zero] at h
      exact LindelofRH.zeta_ne_zero_of_RH hRH hw hwne h
    · rintro rfl; rw [show (β : ℂ) + 1 - (β : ℂ) = 1 by ring, invZeta_one]
  have hbad_eq : {s : ℂ | 1 / 5 < s.re ∧ ¬ eqOrdBeurl P s} = {(β : ℂ)} :=
    bh02_bad_eq hβ_gt15 hβ_hi (fun s hs => (hreg.2.2.2 s hs).2.2) hGQ_an hHR_an
      (fun _ => Complex.exp_ne_zero _) hF_fact hGQ_zero_iff
  refine ⟨hreg, by rw [hbad_eq]; exact Set.finite_singleton _, ?_⟩
  have : (β : ℂ) ∈ {s : ℂ | 1 / 5 < s.re ∧ ¬ eqOrdBeurl P s} := by rw [hbad_eq]; simp
  exact this.2

theorem bh02_of_rh (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ (P : ℕ → Bool) (C : ℝ),
      regularBeurl P (1 / 5) C ∧
      {s : ℂ | 1 / 5 < s.re ∧ ¬ eqOrdBeurl P s}.Finite ∧
      ∃ s : ℂ, 2 / 5 - ε < s.re ∧ s.re < 2 / 5 ∧ ¬ eqOrdBeurl P s := by
  intro ε hε0 hε1
  let δ : ℝ := min (ε / 4) (1 / 40)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 / 20 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let β : ℝ := 2 / 5 - 2 * δ
  have hβ_lo : 2 / 5 - ε < β := by
    have : δ ≤ ε / 4 := min_le_left _ _; dsimp only [β]; linarith
  have hβ_hi : β < 2 / 5 := by dsimp only [β]; linarith
  have hβ_gt15 : 1 / 5 < β := by
    have : δ ≤ 1 / 40 := min_le_right _ _; dsimp only [β]; linarith
  obtain ⟨C_f, hCf, hmodel⟩ := fModel_count_bound hRH hδ0 hδ1 rfl
  obtain ⟨Q, C_Q, C_U, hCQ, hCU, hQP, hsumm_inv, htsum_inv, hsumm_25, hQ_count, hU_bd⟩ :=
    exists_good_Q hδ0 hδ1 rfl hCf rfl hmodel
  obtain ⟨R, u, hdisj, hR2, hRsumm, hRbal, hα_bal⟩ := exists_R_for_Q hQP hsumm_inv htsum_inv
  obtain ⟨C_P, hCP, hP_bd0⟩ := ABeurl_count_bound hδ0 hδ1 hCQ hdisj hR2 hRsumm hRbal hα_bal hQ_count
  have hP_bd : ∀ x : ℝ, 1 ≤ x → |ABeurl (PBeurl Q R) x - x| ≤ C_P * x ^ (1 / 5 : ℝ) := fun x hx =>
    (hP_bd0 x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hCP.le)
  have hq_eq : ∀ p : ℕ, P0 ≤ p → p.Prime → qProb β p = (p : ℝ) ^ (β - 1) := fun p hp hpr => by
    unfold qProb; exact ite_eq_left ⟨hpr, hp⟩
  have hq_bd : ∀ p : ℕ, 0 ≤ qProb β p ∧ qProb β p ≤ 1 := fun p => by
    have h := qProb_bounds hδ0 hδ1 rfl p
    exact ⟨h.1, h.2.trans (by norm_num)⟩
  obtain ⟨hreg, hfin, hbad⟩ := bh02_from_QR hRH (le_rfl : 2 ^ 20 ≤ P0) hδ0 hδ1 rfl hβ_gt15 hβ_hi
    hCP hCU hQP hdisj hR2 hRsumm hsumm_25 hP_bd hq_eq hq_bd hU_bd
  exact ⟨PBeurl Q R, C_P, hreg, hfin, (β : ℂ), by simpa using hβ_lo, by simpa using hβ_hi, hbad⟩

end Bh02Proof
