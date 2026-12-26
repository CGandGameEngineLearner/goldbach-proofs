import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Basic

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Metric
open scoped Classical

lemma Z_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) : Z s ≠ 0 := by
  unfold Z
  split_ifs with h1
  · norm_num
  · refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
    intro h0
    have hntriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      simp only [mul_re, neg_re, re_ofNat, add_re, natCast_re, one_re, add_im, natCast_im, one_im] at hs
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have := hRH s h0 hntriv h1
    linarith

lemma norm_riemannZeta_four_bounds (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖riemannZeta (4 + (t : ℂ) * Complex.I)‖ ∧
    ‖riemannZeta (4 + (t : ℂ) * Complex.I)‖ ≤ 3 / 2 := by
  let s : ℂ := 4 + (t : ℂ) * Complex.I
  have hsre : s.re = 4 := by simp [s]
  have hs1 : 1 < s.re := by linarith
  have hsum_all : LSeriesSummable (1 : ℕ → ℂ) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ => by simp) hs1
  have hzeta : riemannZeta s = LSeries (1 : ℕ → ℂ) s := (LSeries_one_eq_riemannZeta hs1).symm
  have hsplit : LSeries (1 : ℕ → ℂ) s = 1 + ∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2) := by
    have := hsum_all.sum_add_tsum_nat_add 2
    simpa [LSeries, Finset.sum_range_succ, LSeries.term] using this.symm
  have htail_norm : ‖∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)‖ ≤ 1 / 2 := by
    have hs_tail : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) s (n + 2)‖) :=
      (summable_nat_add_iff 2).mpr hsum_all.norm
    have hterm : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) s (n + 2)‖ = ((n + 2 : ℕ) : ℝ) ^ (-(4 : ℝ)) := by
      intro n
      rw [LSeries.norm_term_eq, hsre]
      simp only [show n + 2 ≠ 0 by omega, ↓reduceIte, Pi.one_apply, norm_one, one_div]
      rw [Real.rpow_neg (by positivity)]
    have hle_tel : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(4 : ℝ)) ≤
        (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
      intro n
      have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      rw [show ((n + 2 : ℕ) : ℝ) ^ (-(4 : ℝ)) = 1 / ((n + 2 : ℕ) : ℝ) ^ 4 by
        rw [Real.rpow_neg h2.le, one_div]; norm_cast]
      have hdiff : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2 =
          (2 * (n : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
        have hp1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
        have hp2 : ((n + 2 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hp1, hp2]; push_cast; ring
      have hrhs : (1 / 2 : ℝ) * ((2 * (n : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2)) =
          (2 * (n : ℝ) + 3) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2) := by ring
      rw [hdiff, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      have hfac : ((n : ℝ) + 2) ^ 4 = ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 2 := by ring
      rw [hfac]
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg (show 0 ≤ (n : ℝ) + 2 by linarith) (sq_nonneg (n : ℝ))]
    have htel_has : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) 1 := by
      have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have ht2 : Tendsto (fun N : ℕ => 1 - 1 / ((N + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
          have := ht.pow 2
          simpa [div_pow, one_pow] using this
        simpa using tendsto_const_nhds.sub h0
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
        have : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by gcongr; omega
        have h1 : 1 / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) this
        linarith)]
      refine ht2.congr fun N => ?_
      have hsub := Finset.sum_range_sub' (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) N
      have heq : (∑ x ∈ Finset.range N, (1 / ((x + 1 : ℕ) : ℝ) ^ 2 - 1 / ((x + 2 : ℕ) : ℝ) ^ 2)) =
          1 / ((0 + 1 : ℕ) : ℝ) ^ 2 - 1 / ((N + 1 : ℕ) : ℝ) ^ 2 := by
        simpa [Nat.add_assoc] using hsub
      simpa using heq.symm
    calc ‖∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) s (n + 2)‖ := norm_tsum_le_tsum_norm hs_tail
      _ = ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(4 : ℝ)) := tsum_congr hterm
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
          refine (hs_tail.congr hterm).tsum_le_tsum hle_tel (htel_has.summable.mul_left _)
      _ = 1 / 2 := by rw [tsum_mul_left, htel_has.tsum_eq, mul_one]
  rw [hzeta, hsplit]
  constructor
  · linarith [norm_sub_le (1 + ∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2))
      (∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)),
      show ‖(1 + ∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)) -
        ∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)‖ = (1 : ℝ) by simp]
  · linarith [norm_add_le (1 : ℂ) (∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)),
      show ‖(1 : ℂ)‖ = 1 by simp]

lemma norm_Z_four_bounds (t : ℝ) :
    (3 / 2 : ℝ) ≤ ‖Z (4 + (t : ℂ) * Complex.I)‖ ∧
    ‖Z (4 + (t : ℂ) * Complex.I)‖ ≤ 3 / 2 * (4 + |t|) := by
  let s : ℂ := 4 + (t : ℂ) * Complex.I
  have hne : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [s] at this
  have hzb := norm_riemannZeta_four_bounds t
  have hre : 3 ≤ ‖s - 1‖ := by
    calc (3 : ℝ) = (s - 1).re := by simp [s]; norm_num
      _ ≤ ‖s - 1‖ := Complex.re_le_norm _
  have hup : ‖s - 1‖ ≤ 4 + |t| := by
    have : s - 1 = (3 : ℂ) + (t : ℂ) * Complex.I := by unfold s; ring
    rw [this]
    calc ‖(3 : ℂ) + (t : ℂ) * Complex.I‖
        ≤ ‖(3 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 3 + |t| := by simp
      _ ≤ 4 + |t| := by linarith
  rw [Z, if_neg hne, norm_mul]
  constructor
  · nlinarith [hzb.1]
  · nlinarith [hzb.2, norm_nonneg (s - 1)]

lemma Z_analyticAt {s : ℂ} (_hs : 0 < s.re) : AnalyticAt ℂ Z s := by
  have hdiff_compl : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ Z z := by
    intro z hz
    have heq : Z =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [eventually_ne_nhds hz] with w hw; simp [Z, hw]
    exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq heq
  by_cases h1 : s = 1
  · subst h1
    have hcont : ContinuousAt Z 1 := by
      have hlim : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] 1) (𝓝 1) :=
        riemannZeta_residue_one
      have hlimZ : Tendsto Z (𝓝[≠] 1) (𝓝 1) := hlim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        change w ≠ 1 at hw
        exact (if_neg hw).symm)
      rw [ContinuousAt, show Z 1 = 1 by simp [Z]]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      rcases Metric.tendsto_nhdsWithin_nhds.mp hlimZ ε hε with ⟨δ, hδ, hδ'⟩
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hδ] with w hw
      by_cases hw1 : w = 1
      · subst hw1; simp [Z, hε]
      · exact hδ' hw1 (Metric.mem_ball.mp hw)
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards [self_mem_nhdsWithin] with w hw; exact hdiff_compl w hw) hcont
  · have hd : DifferentiableOn ℂ Z ({(1 : ℂ)}ᶜ) :=
      fun z hz => (hdiff_compl z hz).differentiableWithinAt
    exact hd.analyticOnNhd isOpen_compl_singleton s h1

lemma norm_Z_le {s : ℂ} (hs : 1 / 4 ≤ s.re) : ‖Z s‖ ≤ 5 * (1 + ‖s‖) ^ 2 := by
  let g : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator (fun x => (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ))
  have gm : Measurable g := by
    have hfl : Measurable (fun x : ℝ => (⌊x⌋₊ : ℝ)) :=
      (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp measurable_id'.nat_floor
    refine Measurable.indicator ?_ measurableSet_Ioi
    fun_prop
  have gb : ∀ x : ℝ, ‖g x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ Set.Ioi (1 : ℝ)
    · rw [show g x = (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) from Set.indicator_of_mem hx _,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le (show 0 ≤ x by linarith [show 1 < x from hx])]⟩
    · simp [g, hx]
  have gi : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1 : ℝ)).mono gm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using gb x)
  let Zf : ℂ → ℂ := fun z => z + z * (z - 1) * mellin g (-z)
  have hZf_an : AnalyticOnNhd ℂ Zf {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    change 0 < z.re at hz
    have hd : DifferentiableAt ℂ (mellin g) (-z) := by
      refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-z).re - 1)
        (gi.locallyIntegrableOn _) ?_ (by simp; linarith) ?_ (by linarith)
      · exact Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => by simpa using gb x)
      · apply Asymptotics.IsBigO.of_bound 1
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
        have h : x ∉ Set.Ioi (1 : ℝ) := not_lt.mpr (le_of_lt hx)
        simp [g, h]
    have hi : DifferentiableAt ℂ (fun t : ℂ => t) z := differentiableAt_id
    exact (hi.add ((hi.mul (hi.sub_const 1)).mul (hd.comp z hi.neg))).differentiableWithinAt
  have hZ_an : AnalyticOnNhd ℂ Z {z : ℂ | 0 < z.re} := fun z hz => Z_analyticAt hz
  have heq : Set.EqOn Zf Z {z : ℂ | 0 < z.re} := by
    refine hZf_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
      (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
      (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) ?_
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with z hz
    change 1 < z.re at hz
    have hne : z ≠ 1 := by rintro rfl; simp at hz
    have hsum_ones : (fun n : ℕ => ((1 : ℝ) : ℂ)) = (1 : ℕ → ℂ) := rfl
    have hbigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
      simp
    have hls := LSeries_eq_mul_integral_of_nonneg (fun _ => (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1) hz hbigO (fun _ => zero_le_one)
    have hI_err : IntegrableOn (fun x : ℝ => (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) (Set.Ioi 1) := by
      have hdom : IntegrableOn (fun x : ℝ => x ^ (-z.re - 1)) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
      refine hdom.mono' ?_ ?_
      · have hfl : Measurable (fun x : ℝ => (⌊x⌋₊ : ℝ)) :=
          (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp measurable_id'.nat_floor
        fun_prop
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 < x := hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        have hab : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := abs_le.mpr
          ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le (by linarith : 0 ≤ x)]⟩
        have hre : (-z - 1).re = -z.re - 1 := by simp
        rw [hre]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hab
    have hI_pow : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-z)) (Set.Ioi 1) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) (by norm_num)
    have hm_eq : mellin g (-z) = ∫ x in Set.Ioi (1 : ℝ), (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1) := by
      have hbad : (fun x : ℝ => (x : ℂ) ^ (-z - 1) • g x) =
          (Set.Ioi (1 : ℝ)).indicator (fun x => (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) := by
        ext x; by_cases hx : x ∈ Set.Ioi (1 : ℝ) <;> simp [g, hx, mul_comm]
      have hsm : mellin g (-z) = ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-z - 1) • g x := by
        rw [mellin]
      rw [hsm, hbad, setIntegral_indicator measurableSet_Ioi,
        Set.Ioi_inter_Ioi, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    have hsplit_int : ∫ x in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((1 : ℝ) : ℂ)) * (x : ℂ) ^ (-(z + 1)) =
        (∫ x in Set.Ioi (1 : ℝ), (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) +
        (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-z)) := by
      rw [← integral_add hI_err hI_pow]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith [show 1 < x from hx])
      have hcard : (∑ _k ∈ Finset.Icc 1 ⌊x⌋₊, ((1 : ℝ) : ℂ)) = (⌊x⌋₊ : ℂ) := by simp
      have hpow : (x : ℂ) ^ (-z) = (x : ℂ) ^ (-z - 1) * (x : ℂ) := by
        simpa [Complex.cpow_one] using Complex.cpow_add (-z - 1) 1 hx0
      rw [hcard, show -(z + 1) = -z - 1 by ring, hpow]; push_cast; ring
    have hz1 : -z + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show Z z = (z - 1) * riemannZeta z by simp [Z, hne], ← LSeries_one_eq_riemannZeta hz,
      ← hsum_ones, hls, hsplit_int, integral_Ioi_cpow_of_lt (by simp; linarith) (by norm_num),
      Complex.ofReal_one, Complex.one_cpow]
    dsimp only [Zf]
    rw [hm_eq]
    field_simp; ring
  rw [← heq (show 0 < s.re by linarith)]
  dsimp only [Zf]
  have hm_norm : ‖mellin g (-s)‖ ≤ 4 := by
    have hm_eq' : mellin g (-s) = ∫ x in Set.Ioi (1 : ℝ), (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
      have hbad : (fun x : ℝ => (x : ℂ) ^ (-s - 1) • g x) =
          (Set.Ioi (1 : ℝ)).indicator (fun x => (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
        ext x; by_cases hx : x ∈ Set.Ioi (1 : ℝ) <;> simp [g, hx, mul_comm]
      change ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (-s - 1) • g x = _
      rw [hbad, setIntegral_indicator measurableSet_Ioi,
        Set.Ioi_inter_Ioi, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hm_eq']
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(5 : ℝ) / 4)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    calc ‖∫ x in Set.Ioi (1 : ℝ), (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
        ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-(5 : ℝ) / 4) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx1 : 1 < x := hx
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
          have hab : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := abs_le.mpr
            ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le (by linarith : 0 ≤ x)]⟩
          have hre : (-s - 1).re ≤ -(5 : ℝ) / 4 := by simp; linarith
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hab).trans
            (Real.rpow_le_rpow_of_exponent_le hx1.le hre)
      _ = 4 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s 1
  have h2 : ‖s‖ * ‖s - 1‖ ≤ (1 + ‖s‖) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul h2 hm_norm (norm_nonneg _) (sq_nonneg (1 + ‖s‖)), norm_nonneg s]

lemma log_Z_on_ball (hRH : RiemannHypothesis) (t : ℝ) :
    ∃ L : ℂ → ℂ, L (4 + (t : ℂ) * Complex.I) = 0 ∧
      AnalyticOnNhd ℂ L (Metric.ball (4 + (t : ℂ) * Complex.I) (7 / 2)) ∧
      ∀ z ∈ Metric.ball (4 + (t : ℂ) * Complex.I) (7 / 2),
        deriv L z = deriv Z z / Z z ∧ Z z = Z (4 + (t : ℂ) * Complex.I) * Complex.exp (L z) := by
  let c : ℂ := 4 + (t : ℂ) * Complex.I
  have hre : ∀ z ∈ Metric.ball c (7 / 2), 1 / 2 < z.re := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm'] at hz
    have := Complex.re_le_norm (c - z)
    rw [Complex.sub_re, show c.re = 4 by simp [c]] at this
    linarith
  have hd : DifferentiableOn ℂ (fun z => deriv Z z / Z z) (Metric.ball c (7 / 2)) :=
    fun z hz => ((Z_analyticAt (by linarith [hre z hz])).deriv.div
      (Z_analyticAt (by linarith [hre z hz])) (Z_ne_zero_of_rh hRH (hre z hz))).differentiableAt.differentiableWithinAt
  obtain ⟨L, h0, hL'⟩ := hd.isExactOn_ball.with_val_at c 0
  let f := fun z => Z z / Complex.exp (L z)
  have hf : ∀ z ∈ Metric.ball c (7 / 2), HasDerivAt f 0 z := fun z hz => by
    have h := (Z_analyticAt (by linarith [hre z hz])).differentiableAt.hasDerivAt.div
      (hL' z hz).cexp (Complex.exp_ne_zero _)
    convert h using 1
    have hnz := Z_ne_zero_of_rh hRH (hre z hz)
    field_simp; ring
  have hL : DifferentiableOn ℂ L (Metric.ball c (7 / 2)) :=
    fun z hz => (hL' z hz).differentiableAt.differentiableWithinAt
  refine ⟨L, h0, hL.analyticOnNhd isOpen_ball, fun z hz => ⟨(hL' z hz).deriv, ?_⟩⟩
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c (7 / 2)).isPreconnected
    (f := f) (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hf w hw).deriv) hz (Metric.mem_ball_self (by norm_num))
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp (by simpa [f, h0] using he)

lemma logDeriv_Z_bound_of_rh (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {s : ℂ} (hlo : 1 / 2 + δ ≤ s.re) (hhi : s.re ≤ 4) :
    ‖deriv Z s / Z s‖ ≤ (1200 / δ ^ 2) * Real.log (2 + |s.im|) := by
  let c : ℂ := 4 + (s.im : ℂ) * Complex.I
  obtain ⟨L, hL0, hLa, hLprop⟩ := log_Z_on_ball hRH s.im
  let R : ℝ := 7 / 2 - δ / 4
  have hR_pos : 0 < R := by unfold R; linarith
  let M : ℝ := 10 * Real.log (2 + |s.im|)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + |s.im|) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact h2.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
  have hM_pos : 0 < M := by unfold M; linarith
  have hre_le : ∀ z ∈ Metric.ball c R, (L z).re ≤ M := by
    intro z hz
    have hz_big : z ∈ Metric.ball c (7 / 2) :=
      Metric.ball_subset_ball (by unfold R; linarith) hz
    have hz_re : 1 / 4 ≤ z.re := by
      rw [Metric.mem_ball, dist_eq_norm'] at hz_big
      have := Complex.re_le_norm (c - z)
      rw [Complex.sub_re, show c.re = 4 by simp [c]] at this; linarith
    have hz_norm : ‖z‖ ≤ 8 + |s.im| := by
      rw [Metric.mem_ball, dist_eq_norm] at hz_big
      have hc : ‖c‖ ≤ 4 + |s.im| := by
        calc ‖(4 : ℂ) + (s.im : ℂ) * Complex.I‖
            ≤ ‖(4 : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 4 + |s.im| := by simp
      linarith [norm_sub_norm_le z c]
    have hZ_ub : ‖Z z‖ ≤ 5 * (9 + |s.im|) ^ 2 := by
      refine (norm_Z_le hz_re).trans ?_
      have : 1 + ‖z‖ ≤ 9 + |s.im| := by linarith
      gcongr
    have hZc_lb : (1 : ℝ) ≤ ‖Z c‖ := by linarith [(norm_Z_four_bounds s.im).1]
    have hrel := (hLprop z hz_big).2
    have hZ_nz : Z z ≠ 0 := by
      rw [hrel]; exact mul_ne_zero (norm_pos_iff.mp (by linarith)) (Complex.exp_ne_zero _)
    have hnorm_eq : ‖Z z‖ = ‖Z c‖ * Real.exp (L z).re := by
      rw [hrel, norm_mul, Complex.norm_exp]
    have hexp_le : Real.exp (L z).re ≤ 5 * (9 + |s.im|) ^ 2 := by
      nlinarith [Real.exp_pos (L z).re]
    have hsq : 5 * (9 + |s.im|) ^ 2 ≤ (2 + |s.im|) ^ 10 := by
      have hu : (2 : ℝ) ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
      have h9 : 9 + |s.im| ≤ 5 * (2 + |s.im|) := by linarith [abs_nonneg s.im]
      calc 5 * (9 + |s.im|) ^ 2
          ≤ 5 * (5 * (2 + |s.im|)) ^ 2 := by gcongr
        _ = 125 * (2 + |s.im|) ^ 2 := by ring
        _ ≤ (2 + |s.im|) ^ 8 * (2 + |s.im|) ^ 2 := by
            gcongr; norm_num; exact (show (125 : ℝ) ≤ 2 ^ 8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hu 8)
        _ = (2 + |s.im|) ^ 10 := by ring
    calc (L z).re = Real.log (Real.exp (L z).re) := (Real.log_exp _).symm
      _ ≤ Real.log ((2 + |s.im|) ^ 10) := Real.log_le_log (Real.exp_pos _) (hexp_le.trans hsq)
      _ = M := by rw [Real.log_pow]; unfold M; push_cast; ring
  let f : ℂ → ℂ := fun z => L (z + c)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    intro z hz
    have hzc : z + c ∈ Metric.ball c (7 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      rw [Metric.mem_ball, dist_zero_right] at hz; unfold R at hz; linarith
    exact ((hLa _ hzc).differentiableAt.comp z (differentiableAt_id.add_const c)).differentiableWithinAt
  have hf_re : Set.MapsTo f (Metric.ball (0 : ℂ) R) {z | z.re ≤ M} := fun z hz =>
    hre_le (z + c) (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [Metric.mem_ball, dist_zero_right] at hz)
  have hs_sub : Metric.closedBall s (δ / 2) ⊆ Metric.ball c (7 / 2) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hsc : ‖s - c‖ ≤ 7 / 2 - δ := by
      have : s - c = ((s.re - 4 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub w s c]
  have hs_mem : s ∈ Metric.ball c (7 / 2) := hs_sub (Metric.mem_closedBall_self (by linarith))
  rw [← (hLprop s hs_mem).1]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < δ / 2)
    (hLa.differentiableOn.diffContOnCl_ball hs_sub) (C := (28 * M) / δ) fun w hw => ?_).trans ?_
  · rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hsc : ‖s - c‖ ≤ 7 / 2 - δ := by
      have : s - c = ((s.re - 4 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    have hwc : ‖w - c‖ ≤ 7 / 2 - δ / 2 := by linarith [norm_sub_le_norm_sub_add_norm_sub w s c]
    have hwc_ball : w - c ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; unfold R; linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hf_diff hf_re hR_pos hwc_ball (by simpa [f] using hL0)
    simp only [f, sub_add_cancel] at hbc
    calc ‖L w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := hbc
      _ ≤ 2 * M * (7 / 2) / (δ / 4) := by
          refine div_le_div₀ (by positivity) (by nlinarith) (by linarith) (by unfold R; linarith)
      _ = 28 * M / δ := by ring
  · have : 28 * M / δ / (δ / 2) = 560 / δ ^ 2 * Real.log (2 + |s.im|) := by unfold M; ring
    rw [this]
    have hnn : 0 ≤ Real.log (2 + |s.im|) := by linarith
    gcongr; norm_num

private lemma norm_riemannZeta_ge_three {s : ℂ} (hs : 3 ≤ s.re) :
    (1 / 2 : ℝ) ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ 3 / 2 := by
  have hs1 : 1 < s.re := by linarith
  have hsum_all : LSeriesSummable (1 : ℕ → ℂ) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ => by simp) hs1
  have hsplit : LSeries (1 : ℕ → ℂ) s = 1 + ∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2) := by
    have := hsum_all.sum_add_tsum_nat_add 2
    simpa [LSeries, Finset.sum_range_succ, LSeries.term] using this.symm
  have htail : ‖∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)‖ ≤ 1 / 2 := by
    have hs_tail : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) s (n + 2)‖) :=
      (summable_nat_add_iff 2).mpr hsum_all.norm
    have hterm_le : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) s (n + 2)‖ ≤
        (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
      intro n
      have h2 : (1 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      rw [LSeries.norm_term_eq]
      simp only [show n + 2 ≠ 0 by omega, ↓reduceIte, Pi.one_apply, norm_one, one_div]
      rw [← Real.rpow_neg (by positivity)]
      have hpow : ((n + 2 : ℕ) : ℝ) ^ (-s.re) ≤ ((n + 2 : ℕ) : ℝ) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
      refine hpow.trans ?_
      have hr : ((n + 2 : ℕ) : ℝ) ^ (-(3 : ℝ)) = 1 / ((n + 2 : ℕ) : ℝ) ^ 3 := by
        rw [Real.rpow_neg (by positivity), one_div]; norm_cast
      rw [hr]
      have hdiff : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ - (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ =
          (2 * (n : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
        have hp1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
        have hp2 : ((n + 2 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hp1, hp2]; push_cast; ring
      have hrhs : (2 : ℝ)⁻¹ * ((2 * (n : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2)) =
          (2 * (n : ℝ) + 3) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2) := by ring
      rw [hdiff, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg (show 0 ≤ (n : ℝ) + 2 by linarith) (sq_nonneg (n : ℝ))]
    have htel_has : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) 1 := by
      have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have ht2 : Tendsto (fun N : ℕ => 1 - 1 / ((N + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
          simpa [div_pow, one_pow] using ht.pow 2
        simpa using tendsto_const_nhds.sub h0
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
        have : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by gcongr; omega
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) this])]
      refine ht2.congr fun N => ?_
      have hsub := Finset.sum_range_sub' (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) N
      have heq : (∑ x ∈ Finset.range N, (1 / ((x + 1 : ℕ) : ℝ) ^ 2 - 1 / ((x + 2 : ℕ) : ℝ) ^ 2)) =
          1 / ((0 + 1 : ℕ) : ℝ) ^ 2 - 1 / ((N + 1 : ℕ) : ℝ) ^ 2 := by
        simpa [Nat.add_assoc] using hsub
      simpa using heq.symm
    calc ‖∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) s (n + 2)‖ := norm_tsum_le_tsum_norm hs_tail
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) :=
          hs_tail.tsum_le_tsum hterm_le (htel_has.summable.mul_left _)
      _ = 1 / 2 := by rw [tsum_mul_left, htel_has.tsum_eq, mul_one]
  rw [← LSeries_one_eq_riemannZeta hs1, hsplit]
  constructor
  · linarith [norm_sub_le (1 + ∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2))
      (∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)),
      show ‖(1 + ∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)) -
        ∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)‖ = (1 : ℝ) by simp]
  · linarith [norm_add_le (1 : ℂ) (∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s (n + 2)),
      show ‖(1 : ℂ)‖ = 1 by simp]

set_option maxHeartbeats 1200000 in
lemma lindelof_of_rh (hRH : RiemannHypothesis) {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 3 / 4 →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ η := by
  let l_s : ℝ := Real.log (1 / 2)
  let u_s : ℝ := Real.log (7 / 2 - δ / 2)
  have hlu : l_s < u_s := Real.log_lt_log (by norm_num) (by linarith)
  let α : ℝ := (Real.log (7 / 2 - δ) - l_s) / (u_s - l_s)
  have hα0 : 0 < α := div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by linarith))) (sub_pos.mpr hlu)
  have hα1 : α < 1 := (div_lt_one (sub_pos.mpr hlu)).mpr
    (sub_lt_sub_right (Real.log_lt_log (by linarith) (by linarith)) l_s)
  let K1 : ℝ := 4 ^ (1 - α) * (280 / δ) ^ α
  have hK1 : 0 < K1 := by unfold K1; positivity
  let A0 : ℝ := max 2 ((K1 / η) ^ (1 / (1 - α)))
  let C_log : ℝ := K1 * A0 ^ α
  let C_big : ℝ := (9 / 2) * Real.exp C_log * 2 ^ η
  refine ⟨max 320 C_big, by positivity, fun s hlo hhi => ?_⟩
  by_cases hsmall : |s.im| ≤ 2
  · have hre_ge : 1 / 4 ≤ s.re := by linarith
    have hs1 : 1 / 4 ≤ ‖s - 1‖ := by
      have : (1 / 4 : ℝ) ≤ (1 - s).re := by simp; linarith
      exact this.trans ((Complex.re_le_norm _).trans (by rw [norm_sub_rev]))
    have hne : s ≠ 1 := by intro h; rw [h] at hs1; norm_num at hs1
    have hsn : ‖s‖ ≤ 3 := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 3 / 4 + 2 := by rw [abs_of_pos (by linarith)]; linarith
        _ ≤ 3 := by norm_num
    have hZ : ‖Z s‖ ≤ 80 := by
      refine (norm_Z_le hre_ge).trans ?_
      have h1 : 1 + ‖s‖ ≤ 4 := by linarith
      nlinarith [norm_nonneg s]
    have hζ : ‖riemannZeta s‖ ≤ 320 := by
      have hmul : ‖s - 1‖ * ‖riemannZeta s‖ = ‖Z s‖ := by rw [Z, if_neg hne, norm_mul]
      nlinarith
    have hp1 : (1 : ℝ) ≤ (1 + |s.im|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hη.le
    calc ‖riemannZeta s‖ ≤ 320 := hζ
      _ ≤ 320 * (1 + |s.im|) ^ η := le_mul_of_one_le_right (by norm_num) hp1
      _ ≤ max 320 C_big * (1 + |s.im|) ^ η := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hsmall
    let c : ℂ := 4 + (s.im : ℂ) * Complex.I
    obtain ⟨L, hL0, hLa, hLprop⟩ := log_Z_on_ball hRH s.im
    have hM_bound : ∀ w ∈ Metric.closedBall c (7 / 2 - δ / 2),
        ‖L w‖ ≤ (280 / δ) * Real.log (2 + |s.im|) := by
      intro w hw
      let R : ℝ := 7 / 2 - δ / 4
      have hR_pos : 0 < R := by unfold R; linarith
      let M : ℝ := 10 * Real.log (2 + |s.im|)
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + |s.im|) := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num),
          Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [abs_nonneg s.im] : 2 ≤ 2 + |s.im|)]
      have hM_pos : 0 < M := by unfold M; linarith
      have hre_le : ∀ z ∈ Metric.ball c R, (L z).re ≤ M := by
        intro z hz
        have hz_big : z ∈ Metric.ball c (7 / 2) := Metric.ball_subset_ball (by unfold R; linarith) hz
        have hz_re : 1 / 4 ≤ z.re := by
          rw [Metric.mem_ball, dist_eq_norm'] at hz_big
          have := Complex.re_le_norm (c - z)
          rw [Complex.sub_re, show c.re = 4 by simp [c]] at this; linarith
        have hz_norm : ‖z‖ ≤ 8 + |s.im| := by
          rw [Metric.mem_ball, dist_eq_norm] at hz_big
          have hc : ‖c‖ ≤ 4 + |s.im| := (norm_add_le _ _).trans (by simp)
          linarith [norm_sub_norm_le z c]
        have hZ_ub : ‖Z z‖ ≤ 5 * (9 + |s.im|) ^ 2 :=
          (norm_Z_le hz_re).trans (by
            have h1 : 1 + ‖z‖ ≤ 9 + |s.im| := by linarith
            gcongr)
        have hZc_lb : (1 : ℝ) ≤ ‖Z c‖ := by linarith [(norm_Z_four_bounds s.im).1]
        have hnorm_eq : ‖Z z‖ = ‖Z c‖ * Real.exp (L z).re := by
          rw [(hLprop z hz_big).2, norm_mul, Complex.norm_exp]
        have hexp_le : Real.exp (L z).re ≤ 5 * (9 + |s.im|) ^ 2 := by nlinarith [Real.exp_pos (L z).re]
        have hsq : 5 * (9 + |s.im|) ^ 2 ≤ (2 + |s.im|) ^ 10 := by
          have hu : (2 : ℝ) ≤ 2 + |s.im| := by linarith
          calc 5 * (9 + |s.im|) ^ 2 ≤ 5 * (5 * (2 + |s.im|)) ^ 2 := by gcongr; linarith
            _ = 125 * (2 + |s.im|) ^ 2 := by ring
            _ ≤ (2 + |s.im|) ^ 8 * (2 + |s.im|) ^ 2 := by
                gcongr; exact (show (125 : ℝ) ≤ 2 ^ 8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hu 8)
            _ = (2 + |s.im|) ^ 10 := by ring
        calc (L z).re = Real.log (Real.exp (L z).re) := (Real.log_exp _).symm
          _ ≤ Real.log ((2 + |s.im|) ^ 10) := Real.log_le_log (Real.exp_pos _) (hexp_le.trans hsq)
          _ = M := by rw [Real.log_pow]; unfold M; push_cast; ring
      let f : ℂ → ℂ := fun z => L (z + c)
      have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := fun z hz => by
        have hzc : z + c ∈ Metric.ball c (7 / 2) := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
          rw [Metric.mem_ball, dist_zero_right] at hz; unfold R at hz; linarith
        exact ((hLa _ hzc).differentiableAt.comp z (differentiableAt_id.add_const c)).differentiableWithinAt
      have hf_re : Set.MapsTo f (Metric.ball (0 : ℂ) R) {z | z.re ≤ M} := fun z hz =>
        hre_le (z + c) (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [Metric.mem_ball, dist_zero_right] at hz)
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hwc_ball : w - c ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]; unfold R; linarith
      have hbc := Complex.borelCaratheodory_zero hM_pos hf_diff hf_re hR_pos hwc_ball (by simpa [f] using hL0)
      simp only [f, sub_add_cancel] at hbc
      calc ‖L w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := hbc
        _ ≤ 2 * M * (7 / 2) / (δ / 4) :=
            div_le_div₀ (by positivity) (by nlinarith) (by linarith) (by unfold R; linarith)
        _ = (280 / δ) * Real.log (2 + |s.im|) := by unfold M; ring
    have hinner_bound : ∀ w ∈ Metric.sphere c (1 / 2), ‖L w‖ ≤ 4 := by
      intro w hw
      have hre2 : ∀ z ∈ Metric.ball c 1, (L z).re ≤ 2 := by
        intro z hz
        have hz_big : z ∈ Metric.ball c (7 / 2) := Metric.ball_subset_ball (by norm_num) hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hz_re : 3 ≤ z.re := by
          have := Complex.re_le_norm (c - z)
          rw [Complex.sub_re, show c.re = 4 by simp [c], norm_sub_rev] at this; linarith
        have hzc_re : 3 ≤ c.re := by simp [c]; norm_num
        have hne_z : z ≠ 1 := by intro h; rw [h] at hz_re; norm_num at hz_re
        have hne_c : c ≠ 1 := by intro h; rw [h] at hzc_re; norm_num at hzc_re
        have hcm1 : 2 ≤ ‖c - 1‖ := by
          have hcim : (c - 1).im = s.im := by
            dsimp only [c]; rw [Complex.sub_im, Complex.add_im, Complex.mul_im]; simp
          have := Complex.abs_im_le_norm (c - 1)
          rw [hcim] at this; linarith only [this, hsmall]
        have hrat : ‖z - 1‖ ≤ (3 / 2) * ‖c - 1‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub z c 1; linarith
        have hZrat : ‖Z z‖ ≤ (9 / 2) * ‖Z c‖ := by
          rw [Z, if_neg hne_z, Z, if_neg hne_c, norm_mul, norm_mul]
          have hz1 := (norm_riemannZeta_ge_three hz_re).2
          have hc1 := (norm_riemannZeta_ge_three hzc_re).1
          nlinarith [norm_nonneg (z - 1), norm_nonneg (c - 1)]
        have hexp : Real.exp (L z).re ≤ 9 / 2 := by
          have hZc_pos : 0 < ‖Z c‖ := lt_of_lt_of_le (by norm_num) (norm_Z_four_bounds s.im).1
          have hnorm_eq : ‖Z z‖ = ‖Z c‖ * Real.exp (L z).re := by
            rw [(hLprop z hz_big).2, norm_mul, Complex.norm_exp]
          have hmul : ‖Z c‖ * Real.exp (L z).re ≤ ‖Z c‖ * (9 / 2) := by linarith only [hZrat, hnorm_eq]
          exact le_of_mul_le_mul_left hmul hZc_pos
        have h92 : (9 / 2 : ℝ) ≤ Real.exp 2 := by
          have hb := Real.exp_bound (x := (1 : ℝ)) (n := 3) (by norm_num) (by norm_num)
          have hsum3 : (∑ m ∈ Finset.range 3, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 5 / 2 := by
            norm_num [Finset.sum_range_succ]
          rw [hsum3] at hb
          have hlow : (5 / 2 : ℝ) - 1 / 3 ≤ Real.exp 1 := by
            have := (abs_le.mp hb).1; norm_num at this; linarith
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        exact (Real.log_le_log (Real.exp_pos _) (hexp.trans h92)).trans_eq (Real.log_exp 2) |> fun h =>
          (Real.log_exp (L z).re).symm.trans_le h
      let f : ℂ → ℂ := fun z => L (z + c)
      have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz => by
        have hzc : z + c ∈ Metric.ball c (7 / 2) := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
          rw [Metric.mem_ball, dist_zero_right] at hz; linarith
        exact ((hLa _ hzc).differentiableAt.comp z (differentiableAt_id.add_const c)).differentiableWithinAt
      have hf_re : Set.MapsTo f (Metric.ball (0 : ℂ) 1) {z | z.re ≤ 2} := fun z hz =>
        hre2 (z + c) (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [Metric.mem_ball, dist_zero_right] at hz)
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      have hwc : w - c ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; linarith
      have hbc := Complex.borelCaratheodory_zero (by norm_num : (0 : ℝ) < 2) hf_diff hf_re (by norm_num : (0 : ℝ) < 1) hwc (by simpa [f] using hL0)
      simp only [f, sub_add_cancel] at hbc
      rw [hw] at hbc; linarith
    let G : ℂ → ℂ := fun z => L (c - Complex.exp z)
    have hmap_sub : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip l_s u_s,
        c - Complex.exp z ∈ Metric.closedBall c (7 / 2 - δ / 2) := fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp]
      have hre_hi : z.re ≤ u_s := hz.2
      exact (Real.exp_le_exp.mpr hre_hi).trans_eq (Real.exp_log (by linarith))
    have hG_diff : DiffContOnCl ℂ G (Complex.HadamardThreeLines.verticalStrip l_s u_s) := by
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · have hm : c - Complex.exp z ∈ Metric.ball c (7 / 2) :=
          Metric.closedBall_subset_ball (by linarith) (hmap_sub z ⟨hz.1.le, hz.2.le⟩)
        exact ((hLa _ hm).differentiableAt.comp z (differentiableAt_const c |>.sub Complex.differentiableAt_exp)).differentiableWithinAt
      · have hcl : z ∈ Complex.HadamardThreeLines.verticalClosedStrip l_s u_s := by
          have hclosed : IsClosed (Complex.HadamardThreeLines.verticalClosedStrip l_s u_s) :=
            isClosed_Icc.preimage Complex.continuous_re
          have hsub : Complex.HadamardThreeLines.verticalStrip l_s u_s ⊆
              Complex.HadamardThreeLines.verticalClosedStrip l_s u_s :=
            fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
          exact closure_minimal hsub hclosed hz
        have hm : c - Complex.exp z ∈ Metric.ball c (7 / 2) :=
          Metric.closedBall_subset_ball (by linarith) (hmap_sub z hcl)
        exact ((hLa _ hm).differentiableAt.comp z
          ((differentiableAt_const c).sub Complex.differentiableAt_exp)).continuousAt.continuousWithinAt
    have hG_bdd : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip l_s u_s) :=
      ⟨(280 / δ) * Real.log (2 + |s.im|), by
        rintro _ ⟨z, hz, rfl⟩; exact hM_bound _ (hmap_sub z hz)⟩
    have hG_l : ∀ z ∈ Complex.re ⁻¹' {l_s}, ‖G z‖ ≤ 4 := fun z hz => by
      have hz' : z.re = l_s := hz
      apply hinner_bound
      rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp, hz',
        Real.exp_log (by norm_num)]
    have hG_u : ∀ z ∈ Complex.re ⁻¹' {u_s}, ‖G z‖ ≤ (280 / δ) * Real.log (2 + |s.im|) := fun z hz => by
      have hz' : z.re = u_s := hz
      exact hM_bound _ (hmap_sub z ⟨by linarith [hlu], hz'.le⟩)
    let z0 : ℂ := (Real.log (4 - s.re) : ℂ)
    have hz0_mem : z0 ∈ Complex.HadamardThreeLines.verticalClosedStrip l_s u_s := by
      simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc, z0, Complex.ofReal_re]
      exact ⟨Real.log_le_log (by norm_num) (by linarith), Real.log_le_log (by linarith) (by linarith)⟩
    have hGz0 : G z0 = L s := by
      have : c - Complex.exp z0 = s := by
        unfold c z0
        rw [← Complex.ofReal_exp, Real.exp_log (by linarith)]
        apply Complex.ext <;> simp
      dsimp only [G]; rw [this]
    have hH := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hlu hz0_mem hG_diff hG_bdd hG_l hG_u
    rw [hGz0] at hH
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + |s.im|) := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num),
        Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [abs_nonneg s.im] : 2 ≤ 2 + |s.im|)]
    let β : ℝ := (z0.re - l_s) / (u_s - l_s)
    have hβ_le : β ≤ α := by
      unfold β α; simp only [z0, Complex.ofReal_re]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.log_le_log (by linarith) (by linarith)) l_s)
        (sub_pos.mpr hlu).le
    have hβ_nn : 0 ≤ β := div_nonneg (sub_nonneg.mpr hz0_mem.1) (sub_pos.mpr hlu).le
    have hbase_ge : 4 ≤ (280 / δ) * Real.log (2 + |s.im|) := by
      have : (560 : ℝ) ≤ 280 / δ := by rw [le_div_iff₀ hδ0]; linarith
      nlinarith
    have hL_le : ‖L s‖ ≤ K1 * (Real.log (2 + |s.im|)) ^ α := by
      have h1 : (4 : ℝ) ^ (1 - β) * ((280 / δ) * Real.log (2 + |s.im|)) ^ β ≤
          (4 : ℝ) ^ (1 - α) * ((280 / δ) * Real.log (2 + |s.im|)) ^ α := by
        have hq : (1 : ℝ) ≤ ((280 / δ) * Real.log (2 + |s.im|)) / 4 := (one_le_div (by norm_num)).mpr hbase_ge
        have heq1 : (4 : ℝ) ^ (1 - β) * ((280 / δ) * Real.log (2 + |s.im|)) ^ β =
            4 * (((280 / δ) * Real.log (2 + |s.im|)) / 4) ^ β := by
          rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]; ring
        have heq2 : (4 : ℝ) ^ (1 - α) * ((280 / δ) * Real.log (2 + |s.im|)) ^ α =
            4 * (((280 / δ) * Real.log (2 + |s.im|)) / 4) ^ α := by
          rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]; ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq hβ_le) (by norm_num)
      refine hH.trans (h1.trans_eq ?_)
      rw [Real.mul_rpow (by positivity) (by linarith)]; unfold K1; ring
    have hyoung : K1 * (Real.log (2 + |s.im|)) ^ α ≤ C_log + η * Real.log (2 + |s.im|) := by
      set A := Real.log (2 + |s.im|)
      by_cases hA : A ≤ A0
      · have : K1 * A ^ α ≤ C_log := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hA hα0.le) hK1.le
        linarith [mul_nonneg hη.le (show 0 ≤ A by linarith)]
      · push Not at hA
        have hA_gt : (K1 / η) ^ (1 / (1 - α)) ≤ A := (le_max_right _ _).trans hA.le
        have hpow : K1 / η ≤ A ^ (1 - α) := by
          have := Real.rpow_le_rpow (by positivity) hA_gt (show 0 ≤ 1 - α by linarith)
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at this
          exact this
        have hmul : K1 * A ^ α ≤ η * A := by
          have h1 : K1 ≤ η * A ^ (1 - α) := by
            have := (div_le_iff₀ hη).mp hpow; linarith
          calc K1 * A ^ α ≤ (η * A ^ (1 - α)) * A ^ α := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = η * (A ^ (1 - α) * A ^ α) := by ring
            _ = η * A := by rw [← Real.rpow_add (by linarith)]; simp
        linarith [show 0 ≤ C_log by unfold C_log; positivity]
    have hLre : (L s).re ≤ C_log + η * Real.log (2 + |s.im|) :=
      ((Complex.re_le_norm (L s)).trans hL_le).trans hyoung
    have hs_mem : s ∈ Metric.ball c (7 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : s - c = ((s.re - 4 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    have hZ_ub : ‖Z s‖ ≤ (3 / 2 * (4 + |s.im|)) * Real.exp C_log * (2 + |s.im|) ^ η := by
      rw [(hLprop s hs_mem).2, norm_mul, Complex.norm_exp]
      have h1 := (norm_Z_four_bounds s.im).2
      have h2 : Real.exp (L s).re ≤ Real.exp C_log * (2 + |s.im|) ^ η := by
        calc Real.exp (L s).re ≤ Real.exp (C_log + η * Real.log (2 + |s.im|)) := Real.exp_le_exp.mpr hLre
          _ = Real.exp C_log * Real.exp (Real.log (2 + |s.im|) * η) := by rw [Real.exp_add, mul_comm η]
          _ = Real.exp C_log * (2 + |s.im|) ^ η := by rw [Real.rpow_def_of_pos (by linarith)]
      calc ‖Z c‖ * Real.exp (L s).re
          ≤ (3 / 2 * (4 + |s.im|)) * (Real.exp C_log * (2 + |s.im|) ^ η) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = (3 / 2 * (4 + |s.im|)) * Real.exp C_log * (2 + |s.im|) ^ η := by ring
    have hne : s ≠ 1 := by intro h; rw [h] at hsmall; norm_num at hsmall
    have hsm1 : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    have hζ_ub : ‖riemannZeta s‖ ≤ C_big * (1 + |s.im|) ^ η := by
      have hmul : ‖s - 1‖ * ‖riemannZeta s‖ = ‖Z s‖ := by rw [Z, if_neg hne, norm_mul]
      have hrat : (4 + |s.im|) ≤ 3 * |s.im| := by linarith
      have h2p : (2 + |s.im|) ^ η ≤ 2 ^ η * (1 + |s.im|) ^ η := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hη.le
      have h1 : |s.im| * ‖riemannZeta s‖ ≤ |s.im| * (C_big * (1 + |s.im|) ^ η) := by
        calc |s.im| * ‖riemannZeta s‖ ≤ ‖s - 1‖ * ‖riemannZeta s‖ := mul_le_mul_of_nonneg_right hsm1 (norm_nonneg _)
          _ = ‖Z s‖ := hmul
          _ ≤ (3 / 2 * (3 * |s.im|)) * Real.exp C_log * (2 ^ η * (1 + |s.im|) ^ η) := by
              refine hZ_ub.trans ?_
              have hA : 3 / 2 * (4 + |s.im|) ≤ 3 / 2 * (3 * |s.im|) := by linarith
              calc (3 / 2 * (4 + |s.im|)) * Real.exp C_log * (2 + |s.im|) ^ η
                  ≤ (3 / 2 * (3 * |s.im|)) * Real.exp C_log * (2 + |s.im|) ^ η := by gcongr
                _ ≤ (3 / 2 * (3 * |s.im|)) * Real.exp C_log * (2 ^ η * (1 + |s.im|) ^ η) := by gcongr
          _ = |s.im| * (C_big * (1 + |s.im|) ^ η) := by unfold C_big; ring
      exact le_of_mul_le_mul_left h1 (by linarith)
    exact hζ_ub.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

lemma divisor_card_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊ + 1
  let f : ℕ → ℝ := fun p => max 1 (1 / (η * Real.log 2))
  let C : ℝ := ∏ _p ∈ Finset.range B, (1 + 1 / (η * Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, Finset.prod_pos fun _ _ => by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    have := Nat.card_divisors hn0
    rw [this]; push_cast; rfl
  have hpow : (n : ℝ) ^ η = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ η) ^ (n.factorization p) := by
    have hself : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn0).symm
    have hr : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      have := congrArg (Nat.cast (R := ℝ)) hself
      push_cast at this; exact this
    rw [hr]
    have hprod_rpow : ∀ (S : Finset ℕ) (g : ℕ → ℝ), (∀ x ∈ S, 0 ≤ g x) →
        (∏ x ∈ S, g x) ^ η = ∏ x ∈ S, (g x) ^ η := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx,
          Real.mul_rpow (hg x (Finset.mem_insert_self x S))
            (Finset.prod_nonneg fun y hy => hg y (Finset.mem_insert_of_mem hy)),
          ih (fun y hy => hg y (Finset.mem_insert_of_mem hy))]
    rw [hprod_rpow _ _ (fun _ _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast ((p : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ η) ^ (n.factorization p) ≤
        if p < B then 1 + 1 / (η * Real.log 2) else 1 := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    set a := n.factorization p
    have hexp : 1 + (a : ℝ) * η * Real.log (p : ℝ) ≤ ((p : ℝ) ^ η) ^ a := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ η) a, ← Real.rpow_mul (by linarith),
        Real.rpow_def_of_pos (by linarith), mul_comm (Real.log _)]
      have h := Real.add_one_le_exp ((a : ℝ) * η * Real.log (p : ℝ))
      have heq : η * (a : ℝ) * Real.log (p : ℝ) = (a : ℝ) * η * Real.log (p : ℝ) := by ring
      rw [heq]; linarith
    rw [div_le_iff₀ (by positivity)]
    by_cases hlt : p < B
    · rw [if_pos hlt]
      have hlp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
      have hmul : (a : ℝ) ≤ (1 / (η * Real.log 2)) * ((a : ℝ) * η * Real.log (p : ℝ)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        have hstep : (a : ℝ) * (η * Real.log 2) ≤ (a : ℝ) * (η * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlp hη.le) ha0
        linarith
      have h1 : ((a + 1 : ℕ) : ℝ) ≤ (1 + 1 / (η * Real.log 2)) * (1 + (a : ℝ) * η * Real.log (p : ℝ)) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, show 0 ≤ (a : ℝ) * η * Real.log (p : ℝ) by positivity,
          show 0 ≤ 1 / (η * Real.log 2) by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    · rw [if_neg hlt, one_mul]
      have hpB : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
        have h1 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hlt)
        have h2 : (2 : ℝ) ^ (1 / η) ≤ (⌈(2 : ℝ) ^ (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
        push_cast [B] at h1; linarith
      have hp_eta : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        have h := Real.rpow_le_rpow (by positivity) hpB hη.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one] at h
        exact h
      have h2a : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast (Nat.succ_le_of_lt Nat.lt_two_pow_self)
      exact h2a.trans (pow_le_pow_left₀ (by norm_num) hp_eta a)
  rw [hcard, hpow, ← div_le_iff₀ (Finset.prod_pos fun p hp => by
    have : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity)]
  rw [← Finset.prod_div_distrib]
  have hple : ∀ (S : Finset ℕ), (∀ p ∈ S, p ∈ n.primeFactors) →
      ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ η) ^ (n.factorization p) ≤
      ∏ p ∈ S, (if p < B then 1 + 1 / (η * Real.log 2) else 1) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      exact mul_le_mul (hterm p (hS p (Finset.mem_insert_self p S)))
        (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
        (Finset.prod_nonneg fun _ _ => by positivity)
        (by split_ifs <;> positivity)
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ η) ^ (n.factorization p)
      ≤ ∏ p ∈ n.primeFactors, (if p < B then 1 + 1 / (η * Real.log 2) else 1) :=
        hple n.primeFactors fun _ h => h
    _ = ∏ _p ∈ n.primeFactors.filter (fun p => p < B), (1 + 1 / (η * Real.log 2)) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ ≤ C := by
        have hsub : n.primeFactors.filter (fun p => p < B) ⊆ Finset.range B := fun p hp =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        have hone : ∀ p : ℕ, 1 ≤ 1 + 1 / (η * Real.log 2) := fun _ => by
          linarith [show 0 ≤ 1 / (η * Real.log 2) by positivity]
        calc ∏ _p ∈ n.primeFactors.filter (fun p => p < B), (1 + 1 / (η * Real.log 2))
            = (1 + 1 / (η * Real.log 2)) ^ (n.primeFactors.filter (fun p => p < B)).card := Finset.prod_const _
          _ ≤ (1 + 1 / (η * Real.log 2)) ^ (Finset.range B).card :=
              pow_le_pow_right₀ (hone 0) (Finset.card_le_card hsub)
          _ = C := by simp [C]

end BH04
end
