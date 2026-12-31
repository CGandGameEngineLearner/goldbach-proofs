import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

/-! ### 1. Target Three-Regime Discrepancy Bound and Smooth-Count Interface (§11) -/

/-- The exact three-regime discrepancy profile on `t = r / h0 d N` from the main theorem. -/
noncomputable def targetBound (d : ℕ) (s t : ℝ) : ℝ :=
  let α : ℝ := (d : ℝ) - s
  if 1 / 2 < α then (1 + t) ^ (d - 1)
  else if α = 1 / 2 then (1 + t) ^ (d - 1) * Real.log (2 + t)
  else (1 + t) ^ (s - 1 / 2)

/-- The sharp smooth-count bound `(S1)` at exponent `s - 1/2` together with microscopic
separation (the output of `Part6aFirstVarAndBootstrap`). -/
def SmoothCountHalfPower (d : ℕ) (s : ℝ) : Prop :=
  (∃ c_sep : ℝ, 0 < c_sep ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
      ∀ i j : Fin N, i ≠ j → c_sep * h0 d N ≤ ‖(x i : Amb d) - (x j : Amb d)‖) ∧
  (∃ (m_sc : ℕ) (C_sc : ℝ), 0 < C_sc ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
      ∀ (z : S d) {T B : ℝ}, 1 ≤ T → 0 ≤ B →
        ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (m_sc : ℕ) ψ →
          (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
          (∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
            ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
          |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
            C_sc * B * T ^ (s - 1 / 2))

private lemma coe_le_top_inf (n : ℕ) : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

lemma targetBound_pos {d : ℕ} (_hd : 2 ≤ d) {s : ℝ} (_hs_gt : (d : ℝ) - 1 < s)
    {t : ℝ} (ht : 0 ≤ t) : 0 < targetBound d s t := by
  unfold targetBound
  dsimp only
  split_ifs
  · positivity
  · exact mul_pos (by positivity) (Real.log_pos (by linarith))
  · exact Real.rpow_pos_of_pos (by linarith) _

/-- In all three regimes, `Real.log 2 * (1 + t)^(d - 1) ≤ targetBound d s t`. -/
lemma log_two_mul_pow_le_targetBound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (_hs_gt : (d : ℝ) - 1 < s) {t : ℝ} (ht : 0 ≤ t) :
    Real.log 2 * (1 + t) ^ (d - 1) ≤ targetBound d s t := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h1t : 1 ≤ 1 + t := by linarith
  unfold targetBound
  dsimp only
  split_ifs with h1 h2
  · calc Real.log 2 * (1 + t) ^ (d - 1) ≤ 1 * (1 + t) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hlog2_le1 (by positivity)
      _ = (1 + t) ^ (d - 1) := one_mul _
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by positivity)
  · have hexp : ((d - 1 : ℕ) : ℝ) ≤ s - 1 / 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hne : (d : ℝ) - s < 1 / 2 := lt_of_le_of_ne (not_lt.mp h1) h2
      linarith
    have hpow : (1 + t) ^ (d - 1) ≤ (1 + t) ^ (s - 1 / 2) := by
      rw [← Real.rpow_natCast (1 + t) (d - 1)]
      exact Real.rpow_le_rpow_of_exponent_le h1t hexp
    calc Real.log 2 * (1 + t) ^ (d - 1) ≤ 1 * (1 + t) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hlog2_le1 (by positivity)
      _ = (1 + t) ^ (d - 1) := one_mul _
      _ ≤ (1 + t) ^ (s - 1 / 2) := hpow

/-- In all three regimes, `Real.log 2 * (1 + t)^(s - 1/2) ≤ targetBound d s t`? Wait: for `α > 1/2`,
`s - 1/2 < d - 1`, so `(1 + t)^(s - 1/2) ≤ (1 + t)^(d - 1)`. Thus `Real.log 2 * (1 + t)^(s - 1/2) ≤ targetBound d s t`
holds in ALL three regimes! -/
lemma log_two_mul_rpow_le_targetBound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (_hs_gt : (d : ℝ) - 1 < s) {t : ℝ} (ht : 0 ≤ t) :
    Real.log 2 * (1 + t) ^ (s - 1 / 2) ≤ targetBound d s t := by
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h1t : 1 ≤ 1 + t := by linarith
  unfold targetBound
  dsimp only
  split_ifs with h1 h2
  · have hexp : s - 1 / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; linarith
    have hpow : (1 + t) ^ (s - 1 / 2) ≤ (1 + t) ^ (d - 1) := by
      rw [← Real.rpow_natCast (1 + t) (d - 1)]
      exact Real.rpow_le_rpow_of_exponent_le h1t hexp
    calc Real.log 2 * (1 + t) ^ (s - 1 / 2) ≤ 1 * (1 + t) ^ (s - 1 / 2) :=
          mul_le_mul_of_nonneg_right hlog2_le1 (by positivity)
      _ = (1 + t) ^ (s - 1 / 2) := one_mul _
      _ ≤ (1 + t) ^ (d - 1) := hpow
  · have hexp : s - 1 / 2 = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; linarith
    rw [hexp, Real.rpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by positivity)
  · calc Real.log 2 * (1 + t) ^ (s - 1 / 2) ≤ 1 * (1 + t) ^ (s - 1 / 2) :=
          mul_le_mul_of_nonneg_right hlog2_le1 (by positivity)
      _ = (1 + t) ^ (s - 1 / 2) := one_mul _

/-! ### 2. Smooth Transition Derivatives and Radial Cap Cutoffs -/

lemma smoothTransition_iteratedFDeriv_le (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ M := by
  have h1 : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ Cj := by
    intro j
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_isMaxOn
      ⟨0, by norm_num⟩
      (Real.smoothTransition.contDiff.continuous_iteratedFDeriv (coe_le_top_inf j)).norm.continuousOn
    refine ⟨max ‖iteratedFDeriv ℝ j Real.smoothTransition t0‖ 1, by positivity, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
    · exact (ht0 ht).trans (le_max_left _ _)
    · simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds (show t < 0 by linarith)] with u hu
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        cases j with
        | zero => simp
        | succ j' =>
          rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) (Nat.succ_ne_zero j') (0 : ℝ)) t,
            Pi.zero_apply, norm_zero]
          positivity
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds (show (1 : ℝ) < t by linarith)] with u hu
          exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        cases j with
        | zero =>
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_one]
          exact le_max_right _ _
        | succ j' =>
          rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) (Nat.succ_ne_zero j') (1 : ℝ)) t,
            Pi.zero_apply, norm_zero]
          positivity
  choose C hC_nn hC using h1
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), C j, by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k + 1)) => hC_nn j], fun j hj t => ?_⟩
  have ha : ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ C j := hC j t
  have hb : C j ≤ ∑ i ∈ Finset.range (k + 1), C i :=
    Finset.single_le_sum (fun i _ => hC_nn i) (Finset.mem_range.mpr (by omega))
  linarith

/-- Smooth radial cutoff on `Amb d` equal to `1` on `‖v - z‖ ≤ a` and `0` on `‖v - z‖ ≥ b`. -/
noncomputable def capCut {d : ℕ} (z : Amb d) (a b : ℝ) (v : Amb d) : ℝ :=
  Real.smoothTransition ((b ^ 2 - ‖v - z‖ ^ 2) / (b ^ 2 - a ^ 2))

lemma capCut_contDiff {d : ℕ} (z : Amb d) (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (capCut z a b) := by
  unfold capCut
  have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun v : Amb d => ‖v - z‖ ^ 2) := by
    have : (fun v : Amb d => ‖v - z‖ ^ 2) = fun v => ⟪v - z, v - z⟫ := by
      ext v; exact (real_inner_self_eq_norm_sq _).symm
    rw [this]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)

lemma capCut_nonneg {d : ℕ} (z : Amb d) (a b : ℝ) (v : Amb d) : 0 ≤ capCut z a b v :=
  Real.smoothTransition.nonneg _

lemma capCut_le_one {d : ℕ} (z : Amb d) (a b : ℝ) (v : Amb d) : capCut z a b v ≤ 1 :=
  Real.smoothTransition.le_one _

lemma capCut_eq_one {d : ℕ} (z : Amb d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {v : Amb d}
    (hv : ‖v - z‖ ≤ a) : capCut z a b v = 1 := by
  unfold capCut
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hsq : ‖v - z‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))

lemma capCut_eq_zero {d : ℕ} (z : Amb d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {v : Amb d}
    (hv : b ≤ ‖v - z‖) : capCut z a b v = 0 := by
  unfold capCut
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hsq : b ^ 2 ≤ ‖v - z‖ ^ 2 := pow_le_pow_left₀ (by linarith) hv 2
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)

/-- Global `C^k` derivative bound on `capCut z a b` of order `O((b - a)^(-j))` for ANY `0 ≤ a < b`. -/
lemma capCut_iteratedFDeriv_le (d k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (z : Amb d) {a b : ℝ}, 0 ≤ a → a < b →
        ∀ j ≤ k, ∀ v : Amb d, ‖iteratedFDeriv ℝ j (capCut z a b) v‖ ≤ C * (b - a) ^ (-(j : ℝ)) := by
  obtain ⟨M, hM1, hM⟩ := smoothTransition_iteratedFDeriv_le k
  refine ⟨(k.factorial : ℝ) * M * (2 : ℝ) ^ k, by
    have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h12 : (1 : ℝ) ≤ (k.factorial : ℝ) * M := by nlinarith
    nlinarith, fun z a b ha hab j hj v => ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  by_cases hv_in : ‖v - z‖ < a
  · have hopen : IsOpen {w : Amb d | ‖w - z‖ < a} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hev : capCut z a b =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hv_in] with w hw
      exact capCut_eq_one z ha hab hw.le
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_one, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h12 : (1 : ℝ) ≤ (k.factorial : ℝ) * M := by nlinarith
      nlinarith
    | succ j' =>
      rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero j') (1 : ℝ)) v,
        Pi.zero_apply, norm_zero]
      positivity
  · by_cases hv_out : b < ‖v - z‖
    · have hopen : IsOpen {w : Amb d | b < ‖w - z‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev : capCut z a b =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hv_out] with w hw
        exact capCut_eq_zero z ha hab hw.le
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
      | succ j' =>
        rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero j') (0 : ℝ)) v,
          Pi.zero_apply, norm_zero]
        positivity
    · push Not at hv_in hv_out
      let f : Amb d → ℝ := fun w => (b ^ 2 - ‖w - z‖ ^ 2) / (b ^ 2 - a ^ 2)
      have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
        have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun w : Amb d => ‖w - z‖ ^ 2) := by
          have : (fun w : Amb d => ‖w - z‖ ^ 2) = fun w => ⟪w - z, w - z⟫ := by
            ext w; exact (real_inner_self_eq_norm_sq _).symm
          rw [this]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
        exact (contDiff_const.sub hnsq).div_const _
      let c : ℝ := -2 / (b ^ 2 - a ^ 2)
      let L0 := c • innerSL ℝ (E := Amb d)
      have hf_fderiv : fderiv ℝ f = fun w => L0 (w - z) := by
        ext w u
        have hsq : HasFDerivAt (fun x : Amb d => ‖x - z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (w - z)) w := by
          have : (fun x : Amb d => ‖x - z‖ ^ 2) = fun x => ⟪x - z, x - z⟫ := by
            ext x; exact (real_inner_self_eq_norm_sq _).symm
          rw [this]
          have hid : HasFDerivAt (fun x : Amb d => x - z) (ContinuousLinearMap.id ℝ (Amb d)) w :=
            (hasFDerivAt_id w).sub_const z
          refine (hid.inner ℝ hid).congr_fderiv (ContinuousLinearMap.ext fun q => by
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
              innerSL_apply_apply, smul_eq_mul]
            rw [real_inner_comm (w - z) q]; ring)
        have hfd : HasFDerivAt f (L0 (w - z)) w := by
          have h1 := ((hasFDerivAt_const (b ^ 2) w).sub hsq).mul_const (b ^ 2 - a ^ 2)⁻¹
          have h1' : HasFDerivAt f _ w := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
            dsimp only [f]; simp only [Pi.sub_apply, div_eq_mul_inv])
          refine h1'.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
          simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, L0, c, smul_eq_mul]
          ring
        rw [hfd.fderiv]
      have hf_fderiv2 : fderiv ℝ (fderiv ℝ f) = fun _ => L0 := by
        rw [hf_fderiv]
        ext w u q
        have h1 : HasFDerivAt (fun x : Amb d => L0 (x - z)) L0 w := by
          have h2 := L0.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z)
          exact h2.congr_fderiv (by ext a b; simp)
        rw [h1.fderiv]
      have hL0_norm : ‖L0‖ ≤ 2 / (b ^ 2 - a ^ 2) := by
        refine ContinuousLinearMap.opNorm_le_bound L0 (by positivity) fun w => ?_
        refine ContinuousLinearMap.opNorm_le_bound (L0 w) (by positivity) fun u => ?_
        simp only [L0, c, smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
        rw [abs_mul]
        have hc_abs : |-2 / (b ^ 2 - a ^ 2)| = 2 / (b ^ 2 - a ^ 2) := by
          rw [show -2 / (b ^ 2 - a ^ 2) = -(2 / (b ^ 2 - a ^ 2)) by ring, abs_neg,
            abs_of_pos (by positivity)]
        rw [hc_abs]
        calc 2 / (b ^ 2 - a ^ 2) * |⟪w, u⟫| ≤ 2 / (b ^ 2 - a ^ 2) * (‖w‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w u) (by positivity)
          _ = 2 / (b ^ 2 - a ^ 2) * ‖w‖ * ‖u‖ := by ring
      have hf_bd : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f v‖ ≤ (2 / (b - a)) ^ i := by
        intro i hi1 _
        match i with
        | 0 => omega
        | 1 =>
          rw [norm_iteratedFDeriv_one, hf_fderiv, pow_one]
          have h1 : ‖L0 (v - z)‖ ≤ ‖L0‖ * ‖v - z‖ := ContinuousLinearMap.le_opNorm L0 (v - z)
          have h2 : 2 / (b ^ 2 - a ^ 2) * b ≤ 2 / (b - a) := by
            have hfac : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
            rw [hfac, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hba (by linarith)) hba]
            nlinarith
          calc ‖L0 (v - z)‖ ≤ (2 / (b ^ 2 - a ^ 2)) * b :=
                h1.trans (mul_le_mul hL0_norm hv_out (norm_nonneg _) (by positivity))
            _ ≤ 2 / (b - a) := h2
        | 2 =>
          rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hf_fderiv2]
          have h2 : 2 / (b ^ 2 - a ^ 2) ≤ (2 / (b - a)) ^ 2 := by
            have hfac : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
            rw [hfac, div_pow, div_le_div_iff₀ (mul_pos hba (by linarith)) (pow_pos hba 2)]
            nlinarith
          exact hL0_norm.trans h2
        | m + 3 =>
          rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hf_fderiv2,
            congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero m) L0) v,
            Pi.zero_apply, norm_zero]
          positivity
      have hcomp := norm_iteratedFDeriv_comp_le (g := Real.smoothTransition) (f := f)
        Real.smoothTransition.contDiff hf_cd (by simp) v (C := M) (D := 2 / (b - a))
        (fun i hi => hM i (by omega) (f v)) hf_bd
      have hjfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
      have hpow_eq : (2 / (b - a)) ^ j = (2 : ℝ) ^ j * (b - a) ^ (-(j : ℝ)) := by
        rw [div_pow, Real.rpow_neg hba.le, Real.rpow_natCast, div_eq_mul_inv]
      rw [hpow_eq] at hcomp
      change ‖iteratedFDeriv ℝ j (Real.smoothTransition ∘ f) v‖ ≤ _
      calc ‖iteratedFDeriv ℝ j (Real.smoothTransition ∘ f) v‖
          ≤ (j.factorial : ℝ) * M * ((2 : ℝ) ^ j * (b - a) ^ (-(j : ℝ))) := hcomp
        _ = ((j.factorial : ℝ) * M * (2 : ℝ) ^ j) * (b - a) ^ (-(j : ℝ)) := by ring
        _ ≤ ((k.factorial : ℝ) * M * (2 : ℝ) ^ k) * (b - a) ^ (-(j : ℝ)) := by gcongr

/-! ### 3. Smooth Partition of Unity and Discrepancy on Thin Spherical Annuli -/

/-- Globally positive smooth padding `t ↦ t * smoothTransition (2 * t) + (1/2) * smoothTransition (2 - 2 * t)`:
equals `t` for `t ≥ 1` and stays `≥ 1/2` for ALL `t : ℝ`. -/
noncomputable def smoothPad (t : ℝ) : ℝ :=
  t * Real.smoothTransition (2 * t) + (1 / 2) * Real.smoothTransition (2 - 2 * t)

lemma smoothPad_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothPad :=
  (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))

lemma smoothPad_eq_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothPad t = t := by
  unfold smoothPad
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma smoothPad_ge_half (t : ℝ) : 1 / 2 ≤ smoothPad t := by
  unfold smoothPad
  by_cases h0 : t ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · push Not at h0
    by_cases h1 : t ≤ 1 / 2
    · rw [Real.smoothTransition.one_of_one_le (x := 2 - 2 * t) (by linarith)]
      have : 0 ≤ t * Real.smoothTransition (2 * t) := mul_nonneg h0.le (Real.smoothTransition.nonneg _)
      linarith
    · push Not at h1
      rw [Real.smoothTransition.one_of_one_le (x := 2 * t) (by linarith)]
      have : 0 ≤ (1 / 2 : ℝ) * Real.smoothTransition (2 - 2 * t) :=
        mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)
      linarith

/-- Global derivative bound for `t ↦ (smoothPad t)⁻¹` on `[0, ∞)` (globally `C^∞` on all of `ℝ`!). -/
lemma inv_smoothPad_iteratedFDeriv_le (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ k, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedFDeriv ℝ j (fun u : ℝ => (smoothPad u)⁻¹) t‖ ≤ M := by
  have hinv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (smoothPad u)⁻¹) :=
    smoothPad_contDiff.inv fun u => (by linarith [smoothPad_ge_half u] : 0 < smoothPad u).ne'
  have hinv_deriv_ge1 : ∀ j : ℕ, ∀ u : ℝ, 1 < u →
      ‖iteratedFDeriv ℝ j (fun x : ℝ => (smoothPad x)⁻¹) u‖ ≤ (j.factorial : ℝ) := by
    intro j u hu
    have hev : (fun x : ℝ => (smoothPad x)⁻¹) =ᶠ[𝓝 u] fun x => x⁻¹ := by
      filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds hu] with x hx
      rw [smoothPad_eq_of_one_le (le_of_lt hx)]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hinv_form : ∀ n : ℕ, ∀ x : ℝ, 0 < x →
        iteratedDeriv n (fun y : ℝ => y⁻¹) x = (-1 : ℝ) ^ n * (n.factorial : ℝ) * x ^ (-((n : ℤ) + 1)) := by
      intro n
      induction n with
      | zero =>
        intro x _; simp
      | succ n ih =>
        intro x hx
        rw [iteratedDeriv_succ]
        have hev' : iteratedDeriv n (fun y : ℝ => y⁻¹) =ᶠ[𝓝 x]
            fun y => (-1 : ℝ) ^ n * (n.factorial : ℝ) * y ^ (-((n : ℤ) + 1)) := by
          filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hx] with y hy
          exact ih y hy
        rw [hev'.deriv_eq]
        have hhd : HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ n * (n.factorial : ℝ) * y ^ (-((n : ℤ) + 1)))
            ((-1 : ℝ) ^ n * (n.factorial : ℝ) * (((-((n : ℤ) + 1) : ℤ) : ℝ) * x ^ (-((n : ℤ) + 1) - 1))) x :=
          (hasDerivAt_zpow (-((n : ℤ) + 1)) x (Or.inl hx.ne')).const_mul _
        rw [hhd.deriv]
        have hexp_eq : -((n : ℤ) + 1) - 1 = -(((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
        rw [hexp_eq, Nat.factorial_succ, pow_succ]
        push_cast; ring
    rw [hinv_form j u (by linarith), Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (zpow_pos (by linarith) _)]
    have hz_le1 : u ^ (-((j : ℤ) + 1)) ≤ 1 := by
      rw [zpow_neg]
      have hge1 : 1 ≤ u ^ ((j : ℤ) + 1) := by
        rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        exact one_le_pow₀ hu.le
      exact inv_le_one_of_one_le₀ hge1
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hz_le1
  have hbd_each : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t : ℝ, 0 ≤ t →
      ‖iteratedFDeriv ℝ j (fun u : ℝ => (smoothPad u)⁻¹) t‖ ≤ Cj := fun j => by
    have hcont : Continuous (fun u : ℝ => ‖iteratedFDeriv ℝ j (fun x : ℝ => (smoothPad x)⁻¹) u‖) :=
      (hinv_cd.continuous_iteratedFDeriv (coe_le_top_inf j)).norm
    obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_isMaxOn
      ⟨0, by norm_num⟩ hcont.continuousOn
    refine ⟨max ‖iteratedFDeriv ℝ j (fun u : ℝ => (smoothPad u)⁻¹) t0‖ (j.factorial : ℝ),
      by positivity, fun t ht => ?_⟩
    by_cases ht2 : t ≤ 2
    · exact (ht0 ⟨ht, ht2⟩).trans (le_max_left _ _)
    · exact (hinv_deriv_ge1 j t (by linarith)).trans (le_max_right _ _)
  choose C hC_nn hC using hbd_each
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), C j, by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k + 1)) => hC_nn j], fun j hj t ht => ?_⟩
  have ha := hC j t ht
  have hb : C j ≤ ∑ i ∈ Finset.range (k + 1), C i :=
    Finset.single_le_sum (fun i _ => hC_nn i) (Finset.mem_range.mpr (by omega))
  linarith

/-- Smooth partition of unity subordinated to a maximal `w`-net on an arbitrary subset `A ⊆ S d`,
with scale-invariant `C^{m_sc}` derivative bounds `O(w^{-j})`. -/
private lemma net_partition_of_unity {d : ℕ} (hd : 2 ≤ d) (m_sc : ℕ) :
    ∃ C_ζ : ℝ, 0 < C_ζ ∧
      ∀ (A : Set (S d)) {w : ℝ}, 0 < w → w ≤ 2 →
        ∀ (P : Finset (S d)),
          (∀ a ∈ P, ∀ b ∈ P, a ≠ b → w ≤ ‖(a : Amb d) - (b : Amb d)‖) →
          (∀ y ∈ A, ∃ p ∈ P, dist y p < w) →
          ∃ ζ : S d → Amb d → ℝ,
            (∀ p : S d, ContDiff ℝ (⊤ : ℕ∞) (ζ p)) ∧
            (∀ p : S d, ∀ v : Amb d, 2 * w ≤ ‖v - (p : Amb d)‖ → ζ p v = 0) ∧
            (∀ p : S d, ∀ j ≤ m_sc, ∀ v : Amb d,
              ‖iteratedFDeriv ℝ j (ζ p) v‖ ≤ C_ζ * w ^ (-(j : ℝ))) ∧
            (∀ y ∈ A, ∑ p ∈ P, ζ p (y : Amb d) = 1) := by
  obtain ⟨C_pack, hCpack, hpack⟩ := packing_card_le_ball hd
  obtain ⟨C_cut, hCcut1, hcut⟩ := capCut_iteratedFDeriv_le d m_sc
  obtain ⟨M_inv, hMinv1, hinv_bd⟩ := inv_smoothPad_iteratedFDeriv_le m_sc
  let K_ov : ℝ := max 1 (C_pack * (6 : ℝ) ^ d)
  let C_D : ℝ := max 1 (K_ov * C_cut)
  let C_inv : ℝ := (m_sc.factorial : ℝ) * M_inv * C_D ^ m_sc
  let C_ζ : ℝ := (2 : ℝ) ^ m_sc * C_cut * C_inv
  refine ⟨C_ζ, by positivity, fun A w hw_pos hw_le2 P hP_sep hP_cov => ?_⟩
  let raw : S d → Amb d → ℝ := fun p v => capCut (p : Amb d) w (2 * w) v
  let sumRaw : Amb d → ℝ := fun v => ∑ p ∈ P, raw p v
  let denomInv : Amb d → ℝ := fun v => (smoothPad (sumRaw v))⁻¹
  let ζ : S d → Amb d → ℝ := fun p v => raw p v * denomInv v
  have hraw_cd : ∀ p : S d, ContDiff ℝ (⊤ : ℕ∞) (raw p) := fun p => capCut_contDiff (p : Amb d) w (2 * w)
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) sumRaw := ContDiff.sum fun p _ => hraw_cd p
  have hsum_nn : ∀ v : Amb d, 0 ≤ sumRaw v := fun v => Finset.sum_nonneg fun p _ => capCut_nonneg _ _ _ _
  have hden_cd : ContDiff ℝ (⊤ : ℕ∞) denomInv :=
    (smoothPad_contDiff.comp hsum_cd).inv fun v =>
      (by linarith [smoothPad_ge_half (sumRaw v)] : 0 < smoothPad (sumRaw v)).ne'
  have hoverlap : ∀ v : Amb d,
      ((P.filter fun p : S d => ‖v - (p : Amb d)‖ < 3 * w).card : ℝ) ≤ K_ov := by
    intro v
    set F := P.filter fun p : S d => ‖v - (p : Amb d)‖ < 3 * w
    by_cases hne : F.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      have hp0_lt : ‖v - (p0 : Amb d)‖ < 3 * w := (Finset.mem_filter.mp hp0).2
      have hsub_ball : ∀ p ∈ F, ‖(p : Amb d) - (p0 : Amb d)‖ ≤ 6 * w := fun p hp => by
        have hp_lt : ‖v - (p : Amb d)‖ < 3 * w := (Finset.mem_filter.mp hp).2
        have htri : ‖(p : Amb d) - (p0 : Amb d)‖ ≤ ‖(p : Amb d) - v‖ + ‖v - (p0 : Amb d)‖ := by
          have := norm_add_le ((p : Amb d) - v) (v - (p0 : Amb d)); simpa using this
        rw [norm_sub_rev (p : Amb d) v] at htri; linarith
      have hF_sep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → w ≤ ‖(a : Amb d) - (b : Amb d)‖ :=
        fun a ha b hb hab => hP_sep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
      have hpk := hpack p0 w (6 * w) F hw_pos hw_le2 (by linarith) hsub_ball hF_sep
      rw [mul_div_cancel_right₀ _ hw_pos.ne'] at hpk
      exact hpk.trans (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact (zero_le_one).trans (le_max_left _ _)
  have hraw_der : ∀ p : S d, ∀ j ≤ m_sc, ∀ v : Amb d,
      ‖iteratedFDeriv ℝ j (raw p) v‖ ≤ C_cut * w ^ (-(j : ℝ)) := fun p j hj v => by
    have h1 := hcut (p : Amb d) hw_pos.le (by linarith : w < 2 * w) j hj v
    rwa [show 2 * w - w = w by ring] at h1
  have hsum_der : ∀ j ≤ m_sc, ∀ v : Amb d,
      ‖iteratedFDeriv ℝ j sumRaw v‖ ≤ C_D * w ^ (-(j : ℝ)) := fun j hj v => by
    set F := P.filter fun p : S d => ‖v - (p : Amb d)‖ < 3 * w
    have hsum_eq : iteratedFDeriv ℝ j sumRaw v = ∑ p ∈ F, iteratedFDeriv ℝ j (raw p) v := by
      have h1 := iteratedFDeriv_sum (u := P) (f := raw) (i := j) fun p _ => (hraw_cd p).of_le (coe_le_top_inf j)
      have h1v : iteratedFDeriv ℝ j sumRaw v = ∑ p ∈ P, iteratedFDeriv ℝ j (raw p) v := by
        simpa only [Finset.sum_apply] using congr_fun h1 v
      rw [h1v]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ P) fun p hp hpF => ?_
      have hge : 3 * w ≤ ‖v - (p : Amb d)‖ := by
        simp only [F, Finset.mem_filter, hp, true_and, not_lt] at hpF; exact hpF
      have hopen : IsOpen {q : Amb d | 2 * w < ‖q - (p : Amb d)‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev : raw p =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds (show 2 * w < ‖v - (p : Amb d)‖ by linarith)] with q hq
        exact capCut_eq_zero (p : Amb d) hw_pos.le (by linarith) hq.le
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => ext; simp
      | succ j' => exact congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero j') (0 : ℝ)) v
    rw [hsum_eq]
    calc ‖∑ p ∈ F, iteratedFDeriv ℝ j (raw p) v‖
        ≤ ∑ p ∈ F, ‖iteratedFDeriv ℝ j (raw p) v‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ F, (C_cut * w ^ (-(j : ℝ))) := Finset.sum_le_sum fun p _ => hraw_der p j hj v
      _ = (F.card : ℝ) * (C_cut * w ^ (-(j : ℝ))) := by simp
      _ ≤ K_ov * (C_cut * w ^ (-(j : ℝ))) := mul_le_mul_of_nonneg_right (hoverlap v) (by positivity)
      _ = (K_ov * C_cut) * w ^ (-(j : ℝ)) := by ring
      _ ≤ C_D * w ^ (-(j : ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hden_der : ∀ j ≤ m_sc, ∀ v : Amb d,
      ‖iteratedFDeriv ℝ j denomInv v‖ ≤ C_inv * w ^ (-(j : ℝ)) := fun j hj v => by
    have hinv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (smoothPad u)⁻¹) :=
      smoothPad_contDiff.inv fun u => (by linarith [smoothPad_ge_half u] : 0 < smoothPad u).ne'
    have hcomp := norm_iteratedFDeriv_comp_le (g := fun u : ℝ => (smoothPad u)⁻¹) (f := sumRaw)
      hinv_cd hsum_cd (coe_le_top_inf j) v (C := M_inv) (D := C_D * w⁻¹)
      (fun i hi => hinv_bd i (by omega) (sumRaw v) (hsum_nn v))
      (fun i hi1 hij => by
        have h1 := hsum_der i (by omega) v
        have hCD1 : 1 ≤ C_D := le_max_left _ _
        have hCD_pow : C_D ≤ C_D ^ i := by
          calc C_D = C_D ^ 1 := (pow_one C_D).symm
            _ ≤ C_D ^ i := pow_le_pow_right₀ hCD1 hi1
        have hwi : (C_D * w⁻¹) ^ i = C_D ^ i * w ^ (-(i : ℝ)) := by
          rw [mul_pow, inv_pow, ← Real.rpow_natCast w i, ← Real.rpow_neg hw_pos.le]
        rw [hwi]
        exact h1.trans (mul_le_mul_of_nonneg_right hCD_pow (by positivity)))
    have hjfac : (j.factorial : ℝ) ≤ (m_sc.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
    have hCDj : C_D ^ j ≤ C_D ^ m_sc := pow_le_pow_right₀ (le_max_left _ _) hj
    have hwj : (C_D * w⁻¹) ^ j = C_D ^ j * w ^ (-(j : ℝ)) := by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast w j, ← Real.rpow_neg hw_pos.le]
    rw [hwj] at hcomp
    calc ‖iteratedFDeriv ℝ j denomInv v‖
        ≤ (j.factorial : ℝ) * M_inv * (C_D ^ j * w ^ (-(j : ℝ))) := hcomp
      _ = ((j.factorial : ℝ) * M_inv * C_D ^ j) * w ^ (-(j : ℝ)) := by ring
      _ ≤ ((m_sc.factorial : ℝ) * M_inv * C_D ^ m_sc) * w ^ (-(j : ℝ)) := by gcongr
  have hζ_der : ∀ p : S d, ∀ j ≤ m_sc, ∀ v : Amb d,
      ‖iteratedFDeriv ℝ j (ζ p) v‖ ≤ C_ζ * w ^ (-(j : ℝ)) := fun p j hj v => by
    have hmul := norm_iteratedFDeriv_mul_le (hraw_cd p) hden_cd v (coe_le_top_inf j)
    have hsum_c : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m_sc := pow_le_pow_right₀ (by norm_num) hj
    calc ‖iteratedFDeriv ℝ j (ζ p) v‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (raw p) v‖ * ‖iteratedFDeriv ℝ (j - i) denomInv v‖ := hmul
      _ ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * (C_cut * w ^ (-(i : ℝ))) * (C_inv * w ^ (-((j - i : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := hraw_der p i (by omega) v
          have h2 := hden_der (j - i) (by omega) v
          have h3 : (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (raw p) v‖ ≤
              (j.choose i : ℝ) * (C_cut * w ^ (-(i : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          exact mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (C_cut * C_inv * w ^ (-(j : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hw_p : w ^ (-(i : ℝ)) * w ^ (-((j - i : ℕ) : ℝ)) = w ^ (-(j : ℝ)) := by
            rw [← Real.rpow_add hw_pos]; congr 1; rw [Nat.cast_sub hij]; ring
          calc (j.choose i : ℝ) * (C_cut * w ^ (-(i : ℝ))) * (C_inv * w ^ (-((j - i : ℕ) : ℝ)))
              = (j.choose i : ℝ) * (C_cut * C_inv * (w ^ (-(i : ℝ)) * w ^ (-((j - i : ℕ) : ℝ)))) := by ring
            _ = _ := by rw [hw_p]
      _ = (2 : ℝ) ^ j * (C_cut * C_inv * w ^ (-(j : ℝ))) := by rw [hsum_c]
      _ ≤ (2 : ℝ) ^ m_sc * (C_cut * C_inv * w ^ (-(j : ℝ))) := by gcongr
      _ = C_ζ * w ^ (-(j : ℝ)) := by dsimp [C_ζ]; ring
  refine ⟨ζ, fun p => (hraw_cd p).mul hden_cd, fun p v hv => ?_, hζ_der, fun y hy => ?_⟩
  · have hraw0 : raw p v = 0 := capCut_eq_zero (p : Amb d) hw_pos.le (by linarith) hv
    simp [ζ, hraw0]
  · obtain ⟨p0, hp0, hdist⟩ := hP_cov y hy
    have hraw0 : raw p0 (y : Amb d) = 1 :=
      capCut_eq_one (p0 : Amb d) hw_pos.le (by linarith)
        (by simpa [Subtype.dist_eq, dist_eq_norm] using hdist.le)
    have hsum_ge1 : 1 ≤ sumRaw (y : Amb d) := by
      rw [← hraw0]; exact Finset.single_le_sum (fun p _ => capCut_nonneg _ _ _ _) hp0
    simp only [ζ, denomInv, ← Finset.sum_mul, smoothPad_eq_of_one_le hsum_ge1]
    exact mul_inv_cancel₀ (by linarith)

/-- Product Leibniz derivative bound at scale `2 * w` from factors bounded at scale `w`. -/
private lemma mul_deriv_bound_2w {d m_sc : ℕ} {w C_ζ B : ℝ} (hw_pos : 0 < w)
    (hCζ : 0 ≤ C_ζ) (hB : 0 ≤ B) {f g : Amb d → ℝ}
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hg_cd : ContDiff ℝ (m_sc : ℕ) g)
    (hf_der : ∀ j ≤ m_sc, ∀ v : Amb d, ‖iteratedFDeriv ℝ j f v‖ ≤ C_ζ * w ^ (-(j : ℝ)))
    (hg_der : ∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 → ‖iteratedFDeriv ℝ j g v‖ ≤ B * w ^ (-(j : ℝ))) :
    ∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
      ‖iteratedFDeriv ℝ j (fun q : Amb d => f q * g q) v‖ ≤
        (((2 : ℝ) ^ m_sc * C_ζ * (2 : ℝ) ^ m_sc) * B) * (2 * w) ^ (-(j : ℝ)) := by
  intro j hj v hv
  have hj_le : (j : WithTop ℕ∞) ≤ (m_sc : ℕ) := by exact_mod_cast hj
  have hleib := norm_iteratedFDeriv_mul_le (hf_cd.of_le (coe_le_top_inf m_sc)) hg_cd v hj_le
  have hsum_c : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m_sc := pow_le_pow_right₀ (by norm_num) hj
  have hw_2w : w ^ (-(j : ℝ)) = (2 : ℝ) ^ j * (2 * w) ^ (-(j : ℝ)) := by
    have h2neg : (2 : ℝ) ^ (-(j : ℝ)) = ((2 : ℝ) ^ j)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [Real.mul_rpow (by norm_num) hw_pos.le, h2neg]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) j).ne']
  calc ‖iteratedFDeriv ℝ j (fun q => f q * g q) v‖
      ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (j - i) g v‖ := hleib
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (C_ζ * w ^ (-(i : ℝ))) * (B * w ^ (-((j - i : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hf_der i (by omega) v
        have h2 := hg_der (j - i) (by omega) v hv
        have h3 : (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ ≤
            (j.choose i : ℝ) * (C_ζ * w ^ (-(i : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        exact mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (C_ζ * B * w ^ (-(j : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hw_p : w ^ (-(i : ℝ)) * w ^ (-((j - i : ℕ) : ℝ)) = w ^ (-(j : ℝ)) := by
          rw [← Real.rpow_add hw_pos]; congr 1; rw [Nat.cast_sub hij]; ring
        calc (j.choose i : ℝ) * (C_ζ * w ^ (-(i : ℝ))) * (B * w ^ (-((j - i : ℕ) : ℝ)))
            = (j.choose i : ℝ) * (C_ζ * B * (w ^ (-(i : ℝ)) * w ^ (-((j - i : ℕ) : ℝ)))) := by ring
          _ = _ := by rw [hw_p]
    _ = (2 : ℝ) ^ j * (C_ζ * B * ((2 : ℝ) ^ j * (2 * w) ^ (-(j : ℝ)))) := by rw [hsum_c, hw_2w]
    _ = ((2 : ℝ) ^ j * C_ζ * (2 : ℝ) ^ j) * B * (2 * w) ^ (-(j : ℝ)) := by ring
    _ ≤ ((2 : ℝ) ^ m_sc * C_ζ * (2 : ℝ) ^ m_sc) * B * (2 * w) ^ (-(j : ℝ)) := by gcongr

/-- Integral partition identity on `S d` with respect to `sigma d`. -/
private lemma integral_finset_sum_mul_sigma {d : ℕ} (P : Finset (S d))
    {ζ : S d → Amb d → ℝ} {ψ : Amb d → ℝ}
    (hζ_cont : ∀ p ∈ P, Continuous (ζ p)) (hψ_cont : Continuous ψ)
    (hpart : ∀ y : S d, ψ (y : Amb d) = ∑ p ∈ P, ζ p (y : Amb d) * ψ (y : Amb d)) :
    ∫ y : S d, ψ (y : Amb d) ∂(sigma d) =
      ∑ p ∈ P, ∫ y : S d, (ζ p (y : Amb d) * ψ (y : Amb d)) ∂(sigma d) := by
  have hint_p : ∀ p ∈ P, Integrable (fun y : S d => ζ p (y : Amb d) * ψ (y : Amb d)) (sigma d) :=
    fun p hp =>
      (((hζ_cont p hp).comp continuous_subtype_val).mul
        (hψ_cont.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hcongr : ∫ y : S d, ψ (y : Amb d) ∂(sigma d) =
      ∫ y : S d, (∑ p ∈ P, ζ p (y : Amb d) * ψ (y : Amb d)) ∂(sigma d) :=
    integral_congr_ae (ae_of_all (sigma d) hpart)
  rw [hcongr]
  exact integral_finsetSum P hint_p

/-- Combining piece-wise `(S1)` bounds over a finite partition `P`. -/
private lemma sum_piece_discrepancy_le {d N : ℕ} (P : Finset (S d))
    (x : Fin N → S d) {ζ : S d → Amb d → ℝ} {ψ : Amb d → ℝ} {M : ℝ}
    (hζ_cont : ∀ p ∈ P, Continuous (ζ p)) (hψ_cont : Continuous ψ)
    (hpart : ∀ y : S d, ψ (y : Amb d) = ∑ p ∈ P, ζ p (y : Amb d) * ψ (y : Amb d))
    (hpiece : ∀ p ∈ P,
      |(∑ i : Fin N, ζ p (x i : Amb d) * ψ (x i : Amb d)) -
        (N : ℝ) * ∫ y : S d, ζ p (y : Amb d) * ψ (y : Amb d) ∂(sigma d)| ≤ M) :
    |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
      (P.card : ℝ) * M := by
  have hsum_part : (∑ i : Fin N, ψ (x i : Amb d)) =
      ∑ p ∈ P, ∑ i : Fin N, (ζ p (x i : Amb d) * ψ (x i : Amb d)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => hpart (x i)
  have hint_part : ∫ y : S d, ψ (y : Amb d) ∂(sigma d) =
      ∑ p ∈ P, ∫ y : S d, (ζ p (y : Amb d) * ψ (y : Amb d)) ∂(sigma d) :=
    integral_finset_sum_mul_sigma P hζ_cont hψ_cont hpart
  rw [hsum_part, hint_part, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ p ∈ P, ((∑ i : Fin N, ζ p (x i : Amb d) * ψ (x i : Amb d)) -
          (N : ℝ) * ∫ y : S d, ζ p (y : Amb d) * ψ (y : Amb d) ∂(sigma d))|
      ≤ ∑ p ∈ P, |(∑ i : Fin N, ζ p (x i : Amb d) * ψ (x i : Amb d)) -
          (N : ℝ) * ∫ y : S d, ζ p (y : Amb d) * ψ (y : Amb d) ∂(sigma d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, M := Finset.sum_le_sum hpiece
    _ = (P.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Thin-annulus discrepancy lemma: for ANY `C^{m_sc}` function `ψ` supported on a thin spherical
annulus `{y : S d | r₁ ≤ ‖y - z‖ ≤ r₂}` with `r₂ - r₁ ≤ 4 * w`, `w ≥ h0`, `r₂ ≤ 2`, and
`‖iteratedFDeriv j ψ v‖ ≤ B * w^(-j)`, partitioning the annulus by a maximal `w`-net of size
`O((r₂ / w)^(d - 1))` and applying `(S1)` gives
`|∑ ψ(x_i) - N ∫ ψ dσ| ≤ C * B * (r₂ / w)^(d - 1) * (w / h0)^(s - 1/2)`. -/
lemma thin_annulus_discrepancy {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    {m_sc : ℕ} {C_sc : ℝ} (hCsc : 0 < C_sc)
    (hS1 : ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
      ∀ (z : S d) {T B : ℝ}, 1 ≤ T → 0 ≤ B →
        ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (m_sc : ℕ) ψ →
          (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
          (∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
            ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
          |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
            C_sc * B * T ^ (s - 1 / 2)) :
    ∃ C_ann_sc : ℝ, 0 < C_ann_sc ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
        ∀ (z : S d) {r₁ r₂ w B : ℝ},
          0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 2 → h0 d N ≤ w → w ≤ r₂ → r₂ - r₁ ≤ 4 * w → 0 ≤ B →
          ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (m_sc : ℕ) ψ →
            (∀ y : S d, ¬ (r₁ ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧ ‖(y : Amb d) - (z : Amb d)‖ ≤ r₂) →
              ψ (y : Amb d) = 0) →
            (∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
              ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * w ^ (-(j : ℝ))) →
            |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
              C_ann_sc * B * (r₂ / w) ^ (d - 1) * (w / h0 d N) ^ (s - 1 / 2) := by
  have hs_half : 0 < s - 1 / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_ann, hCann, hann⟩ := packing_card_le_annulus hd
  obtain ⟨C_ζ, hCζ, hpou⟩ := net_partition_of_unity hd m_sc
  let C_piece : ℝ := (2 : ℝ) ^ m_sc * C_ζ * (2 : ℝ) ^ m_sc
  have hCpiece_pos : 0 < C_piece := mul_pos (mul_pos (pow_pos (by norm_num) m_sc) hCζ) (pow_pos (by norm_num) m_sc)
  let C_ann_sc : ℝ := C_ann * C_sc * C_piece * (2 : ℝ) ^ (s - 1 / 2)
  have hCann_sc_pos : 0 < C_ann_sc :=
    mul_pos (mul_pos (mul_pos hCann hCsc) hCpiece_pos) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C_ann_sc, hCann_sc_pos, fun N hN x hmin z r₁ r₂ w B hr₁ h12 hr₂ hw_h hwr₂ hthick hB ψ hψ_cd hψ_supp hψ_der => ?_⟩
  set h := h0 d N
  have hh : 0 < h := h0_pos (by omega)
  have hw_pos : 0 < w := lt_of_lt_of_le hh hw_h
  have hw_le2 : w ≤ 2 := hwr₂.trans hr₂
  let A_set : Set (S d) := {y : S d | r₁ ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧ ‖(y : Amb d) - (z : Amb d)‖ ≤ r₂}
  obtain ⟨P, hP_sub, hP_sep, hP_cov⟩ := exists_maximal_net hd A_set hw_pos hw_le2
  have hP_card : (P.card : ℝ) ≤ C_ann * (r₂ / w) ^ (d - 1) :=
    hann z w r₁ r₂ P hw_pos hw_le2 hr₁ h12 hr₂ hwr₂ hthick hP_sub hP_sep
  obtain ⟨ζ, hζ_cd, hζ_supp, hζ_der, hζ_one⟩ := hpou A_set hw_pos hw_le2 P hP_sep hP_cov
  have hpart_S : ∀ y : S d, ψ (y : Amb d) = ∑ p ∈ P, ζ p (y : Amb d) * ψ (y : Amb d) := fun y => by
    by_cases hy : y ∈ A_set
    · rw [← Finset.sum_mul, hζ_one y hy, one_mul]
    · have hψ0 : ψ (y : Amb d) = 0 := hψ_supp y hy
      simp [hψ0]
  have hTp_ge1 : 1 ≤ 2 * w / h := by rw [one_le_div hh]; linarith
  have hTp_h : (2 * w / h) * h = 2 * w := div_mul_cancel₀ (2 * w) hh.ne'
  have hpiece : ∀ p ∈ P,
      |(∑ i : Fin N, ζ p (x i : Amb d) * ψ (x i : Amb d)) -
        (N : ℝ) * ∫ y : S d, ζ p (y : Amb d) * ψ (y : Amb d) ∂(sigma d)| ≤
      C_sc * (C_piece * B) * (2 * w / h) ^ (s - 1 / 2) := fun p _ => by
    have hcd_p : ContDiff ℝ (m_sc : ℕ) (fun v : Amb d => ζ p v * ψ v) :=
      ((hζ_cd p).of_le (coe_le_top_inf m_sc)).mul hψ_cd
    have hsupp_p : ∀ y : S d, (2 * w / h) * h0 d N < ‖(y : Amb d) - (p : Amb d)‖ →
        ζ p (y : Amb d) * ψ (y : Amb d) = 0 := fun y hy => by
      change (2 * w / h) * h < ‖(y : Amb d) - (p : Amb d)‖ at hy
      rw [hTp_h] at hy
      rw [hζ_supp p (y : Amb d) hy.le, zero_mul]
    have hder_p : ∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
        ‖iteratedFDeriv ℝ j (fun q : Amb d => ζ p q * ψ q) v‖ ≤
          (C_piece * B) * ((2 * w / h) * h0 d N) ^ (-(j : ℝ)) := fun j hj v hv => by
      change ‖iteratedFDeriv ℝ j (fun q : Amb d => ζ p q * ψ q) v‖ ≤
        (C_piece * B) * ((2 * w / h) * h) ^ (-(j : ℝ))
      rw [hTp_h]
      exact mul_deriv_bound_2w hw_pos hCζ.le hB (hζ_cd p) hψ_cd (hζ_der p) hψ_der j hj v hv
    exact hS1 N hN x hmin p (T := 2 * w / h) (B := C_piece * B) hTp_ge1
      (mul_nonneg hCpiece_pos.le hB) (ψ := fun v : Amb d => ζ p v * ψ v) hcd_p hsupp_p hder_p
  have hsum_le := sum_piece_discrepancy_le P x (fun p _ => (hζ_cd p).continuous) hψ_cd.continuous hpart_S hpiece
  have hTp_pow : (2 * w / h) ^ (s - 1 / 2) = (2 : ℝ) ^ (s - 1 / 2) * (w / h) ^ (s - 1 / 2) := by
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) (div_nonneg hw_pos.le hh.le)]
  have hM_nn : 0 ≤ C_sc * (C_piece * B) * (2 * w / h) ^ (s - 1 / 2) :=
    mul_nonneg (mul_nonneg hCsc.le (mul_nonneg hCpiece_pos.le hB))
      (Real.rpow_nonneg (div_nonneg (by linarith) hh.le) _)
  calc |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)|
      ≤ (P.card : ℝ) * (C_sc * (C_piece * B) * (2 * w / h) ^ (s - 1 / 2)) := hsum_le
    _ ≤ (C_ann * (r₂ / w) ^ (d - 1)) * (C_sc * (C_piece * B) * (2 * w / h) ^ (s - 1 / 2)) :=
        mul_le_mul_of_nonneg_right hP_card hM_nn
    _ = C_ann_sc * B * (r₂ / w) ^ (d - 1) * (w / h) ^ (s - 1 / 2) := by
        rw [hTp_pow]; dsimp [C_ann_sc]; ring

/-! ### 4. Cap Area Strip Estimate and Main Three-Regime Cap Discrepancy Theorem (§11) -/

/-- Chordal strip volume bound: for `0 ≤ a ≤ b ≤ 2`, `capArea d b - capArea d a ≤ (b - a) * b^(d - 1)`. -/
lemma capArea_sub_le {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    capArea d b - capArea d a ≤ (b - a) * b ^ (d - 1) := by
  have hint_a : IntervalIntegrable (capWeight d) volume 0 a :=
    ((capWeight_continuousOn hd).mono (Set.Icc_subset_Icc le_rfl (hab.trans hb))).intervalIntegrable_of_Icc ha
  have hint_ab : IntervalIntegrable (capWeight d) volume a b :=
    ((capWeight_continuousOn hd).mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hsub : capArea d b - capArea d a = ∫ t in a..b, capWeight d t := by
    unfold capArea
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab
    linarith
  rw [hsub]
  have hle : ∀ t ∈ Set.Icc a b, capWeight d t ≤ b ^ (d - 1) := fun t ht => by
    unfold capWeight
    have ht0 : 0 ≤ t := ha.trans ht.1
    have ht2 : t ≤ 2 := ht.2.trans hb
    have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h1 : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
      Real.rpow_le_one (by nlinarith) (by nlinarith) hexp
    have h2 : t ^ (d - 1) ≤ b ^ (d - 1) := pow_le_pow_left₀ ht0 ht.2 (d - 1)
    nlinarith [pow_nonneg ht0 (d - 1)]
  calc ∫ t in a..b, capWeight d t
      ≤ ∫ _t in a..b, b ^ (d - 1) :=
        intervalIntegral.integral_mono_on hab hint_ab intervalIntegrable_const hle
    _ = (b - a) * b ^ (d - 1) := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Dyadic sum across the three regimes `1/2 < α`, `α = 1/2`, `α < 1/2` for `2^K ≤ t / 4` (`t > 8`). -/
lemma dyadic_sum_three_regimes {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ C_sum : ℝ, 0 < C_sum ∧
      ∀ {t : ℝ} {K : ℕ}, 8 < t → (2 : ℝ) ^ K ≤ t / 4 →
        t ^ (d - 1) * ∑ m ∈ Finset.range K, ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m ≤
          C_sum * targetBound d s t := by
  let α : ℝ := (d : ℝ) - s
  let q : ℝ := (2 : ℝ) ^ (1 / 2 - α)
  have hq_pos : 0 < q := by positivity
  by_cases hgt : 1 / 2 < α
  · have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine ⟨(1 - q)⁻¹, by positivity, fun {t K} ht _ => ?_⟩
    have hgeom : ∑ m ∈ Finset.range K, q ^ m ≤ (1 - q)⁻¹ := by
      rw [geom_sum_eq hq_lt1.ne, show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
        have h1 : q - 1 = -(1 - q) := by ring
        have h2 : q ^ K - 1 = -(1 - q ^ K) := by ring
        rw [h1, h2, neg_div_neg_eq], div_eq_mul_inv]
      calc (1 - q ^ K) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ := by gcongr; linarith [pow_nonneg hq_pos.le K]
        _ = (1 - q)⁻¹ := one_mul _
    have ht_le : t ^ (d - 1) ≤ (1 + t) ^ (d - 1) := pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
    unfold targetBound
    dsimp only
    simp only [show 1 / 2 < (d : ℝ) - s from hgt, ↓reduceIte]
    calc t ^ (d - 1) * ∑ m ∈ Finset.range K, q ^ m
        ≤ (1 + t) ^ (d - 1) * (1 - q)⁻¹ := mul_le_mul ht_le hgeom (Finset.sum_nonneg fun _ _ => pow_nonneg hq_pos.le _) (by positivity)
      _ = (1 - q)⁻¹ * (1 + t) ^ (d - 1) := mul_comm _ _
  · by_cases heq : α = 1 / 2
    · have hq1 : (2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s)) = 1 := by
        show (2 : ℝ) ^ (1 / 2 - α) = 1; rw [heq, sub_self, Real.rpow_zero]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨(Real.log 2)⁻¹, by positivity, fun {t K} ht h2K => ?_⟩
      simp only [hq1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hK_log : (K : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (2 + t) := by
        have h1 : Real.log ((2 : ℝ) ^ K) ≤ Real.log (2 + t) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_pow] at h1
        rw [← div_eq_inv_mul, le_div_iff₀ hlog2]
        exact h1
      have ht_le : t ^ (d - 1) ≤ (1 + t) ^ (d - 1) := pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
      unfold targetBound
      dsimp only
      simp only [show (d : ℝ) - s = 1 / 2 from heq, lt_irrefl, ↓reduceIte]
      calc t ^ (d - 1) * (K : ℝ)
          ≤ (1 + t) ^ (d - 1) * ((Real.log 2)⁻¹ * Real.log (2 + t)) :=
            mul_le_mul ht_le hK_log (Nat.cast_nonneg K) (by positivity)
        _ = (Real.log 2)⁻¹ * ((1 + t) ^ (d - 1) * Real.log (2 + t)) := by ring
    · have hlt : α < 1 / 2 := lt_of_le_of_ne (not_lt.mp hgt) heq
      have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
      refine ⟨(q - 1)⁻¹, by positivity, fun {t K} ht h2K => ?_⟩
      have hgeom : ∑ m ∈ Finset.range K, q ^ m ≤ (q - 1)⁻¹ * t ^ (1 / 2 - α) := by
        rw [geom_sum_eq hq_gt1.ne', div_eq_inv_mul]
        have hqK : q ^ K = ((2 : ℝ) ^ K) ^ (1 / 2 - α) := by
          dsimp [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 - α)) K, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        have hle_t : q ^ K - 1 ≤ t ^ (1 / 2 - α) := by
          rw [hqK]
          have h1 : ((2 : ℝ) ^ K) ^ (1 / 2 - α) ≤ t ^ (1 / 2 - α) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_left hle_t (inv_nonneg.mpr (by linarith))
      have hprod_t : t ^ (d - 1) * t ^ (1 / 2 - α) = t ^ (s - 1 / 2) := by
        rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add (by linarith)]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; dsimp [α]; ring
      have ht_le : t ^ (s - 1 / 2) ≤ (1 + t) ^ (s - 1 / 2) := by
        have hs_half : 0 < s - 1 / 2 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        exact Real.rpow_le_rpow (by linarith) (by linarith) hs_half.le
      unfold targetBound
      dsimp only
      simp only [show ¬ (1 / 2 < (d : ℝ) - s) from hgt, show (d : ℝ) - s ≠ 1 / 2 from heq, ↓reduceIte]
      calc t ^ (d - 1) * ∑ m ∈ Finset.range K, q ^ m
          ≤ t ^ (d - 1) * ((q - 1)⁻¹ * t ^ (1 / 2 - α)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (q - 1)⁻¹ * (t ^ (d - 1) * t ^ (1 / 2 - α)) := by ring
        _ = (q - 1)⁻¹ * t ^ (s - 1 / 2) := by rw [hprod_t]
        _ ≤ (q - 1)⁻¹ * (1 + t) ^ (s - 1 / 2) := mul_le_mul_of_nonneg_left ht_le (by positivity)

/-- Dyadic smooth discrepancy bound for the upper cap envelope `capCut z r (r + h)` when `8 * h < r ≤ √2`. -/
private lemma upper_capCut_discrepancy {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    {m_sc : ℕ} {C_sc C_cut C_ann_sc C_sum : ℝ}
    (hCsc : 0 < C_sc) (hCcut1 : 1 ≤ C_cut) (hCann_sc : 0 < C_ann_sc) (_hCsum : 0 < C_sum)
    (hS1 : ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
      ∀ (z : S d) {T B : ℝ}, 1 ≤ T → 0 ≤ B →
        ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (m_sc : ℕ) ψ →
          (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
          (∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
            ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
          |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
            C_sc * B * T ^ (s - 1 / 2))
    (hcut : ∀ (z : Amb d) {a b : ℝ}, 0 ≤ a → a < b →
      ∀ j ≤ m_sc, ∀ v : Amb d, ‖iteratedFDeriv ℝ j (capCut z a b) v‖ ≤ C_cut * (b - a) ^ (-(j : ℝ)))
    (hann_sc : ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
      ∀ (z : S d) {r₁ r₂ w B : ℝ},
        0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 2 → h0 d N ≤ w → w ≤ r₂ → r₂ - r₁ ≤ 4 * w → 0 ≤ B →
        ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (m_sc : ℕ) ψ →
          (∀ y : S d, ¬ (r₁ ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧ ‖(y : Amb d) - (z : Amb d)‖ ≤ r₂) →
            ψ (y : Amb d) = 0) →
          (∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 → ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * w ^ (-(j : ℝ))) →
          |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
            C_ann_sc * B * (r₂ / w) ^ (d - 1) * (w / h0 d N) ^ (s - 1 / 2))
    (hsum_reg : ∀ {t : ℝ} {K : ℕ}, 8 < t → (2 : ℝ) ^ K ≤ t / 4 →
      t ^ (d - 1) * ∑ m ∈ Finset.range K, ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m ≤
        C_sum * targetBound d s t)
    {N : ℕ} (hN : 2 ≤ N) {x : Fin N → S d} (hmin : IsMinimizer d s N x) (z : S d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_sqrt2 : r ≤ Real.sqrt 2) (ht_gt8 : 8 < r / h0 d N)
    {K : ℕ} (hK_le : (2 : ℝ) ^ K ≤ (r / h0 d N) / 4) (hK_gt : (r / h0 d N) / 8 < (2 : ℝ) ^ K) :
    let C_core : ℝ := (Real.log 2)⁻¹ * (C_sc * (C_cut * (10 : ℝ) ^ m_sc) * (5 / 4 : ℝ) ^ (s - 1 / 2))
    let C_layer : ℝ := C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * C_sum
    |(∑ i : Fin N, capCut (z : Amb d) r (r + h0 d N) (x i : Amb d)) -
      (N : ℝ) * ∫ y : S d, capCut (z : Amb d) r (r + h0 d N) (y : Amb d) ∂(sigma d)| ≤
      (C_core + C_layer) * targetBound d s (r / h0 d N) := by
  intro C_core C_layer
  let _ := hsd
  set h := h0 d N
  have hh : 0 < h := h0_pos (by omega)
  set t : ℝ := r / h
  have ht0 : 0 ≤ t := by linarith
  have hs_half : 0 < s - 1 / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2Kh_le : (2 : ℝ) ^ K * h ≤ r / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hK_le hh.le
    rw [show t / 4 * h = r / 4 by dsimp [t]; field_simp [hh.ne']] at h1
    exact h1
  have h2Kh_gt : r / 8 < (2 : ℝ) ^ K * h := by
    have h1 := mul_lt_mul_of_pos_right hK_gt hh
    rw [show t / 8 * h = r / 8 by dsimp [t]; field_simp [hh.ne']] at h1
    exact h1
  have h54r_lt2 : (5 / 4 : ℝ) * r < 2 := by
    have hsq : Real.sqrt 2 < 8 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  let χ_p : ℕ → Amb d → ℝ := fun m => capCut (z : Amb d) r (r + (2 : ℝ) ^ m * h)
  have hχ0 : χ_p 0 = capCut (z : Amb d) r (r + h) := by simp [χ_p]
  rw [← hχ0]
  have htel : ∀ v : Amb d, χ_p 0 v = χ_p K v - ∑ m ∈ Finset.range K, (χ_p (m + 1) v - χ_p m v) := fun v => by
    have h1 := Finset.sum_range_sub (fun m => χ_p m v) K
    linarith
  have hcore : |(∑ i : Fin N, χ_p K (x i : Amb d)) -
      (N : ℝ) * ∫ y : S d, χ_p K (y : Amb d) ∂(sigma d)| ≤ C_core * targetBound d s t := by
    set T_K : ℝ := (5 / 4 : ℝ) * t
    have hTK_ge1 : 1 ≤ T_K := by dsimp [T_K]; linarith
    have hTK_h : T_K * h = (5 / 4 : ℝ) * r := by dsimp [T_K, t]; field_simp [hh.ne']
    have hr_pos : 0 < r := by
      have : 8 * h < r := (lt_div_iff₀ hh).mp ht_gt8
      linarith
    have hr_lt_K : r < r + (2 : ℝ) ^ K * h := by
      have : 0 < (2 : ℝ) ^ K * h := mul_pos (pow_pos (by norm_num) K) hh
      linarith
    have hsupp_K : ∀ y : S d, T_K * h < ‖(y : Amb d) - (z : Amb d)‖ → χ_p K (y : Amb d) = 0 := fun y hy => by
      rw [hTK_h] at hy
      exact capCut_eq_zero (z : Amb d) hr0 hr_lt_K (by linarith)
    have hder_K : ∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
        ‖iteratedFDeriv ℝ j (χ_p K) v‖ ≤ (C_cut * (10 : ℝ) ^ m_sc) * (T_K * h) ^ (-(j : ℝ)) := fun j hj v _ => by
      have h1 := hcut (z : Amb d) hr0 hr_lt_K j hj v
      rw [show r + (2 : ℝ) ^ K * h - r = (2 : ℝ) ^ K * h by ring] at h1
      have hTK_h_pos : 0 < T_K * h := by rw [hTK_h]; positivity
      have hrat : (T_K * h) / 10 ≤ (2 : ℝ) ^ K * h := by rw [hTK_h]; linarith
      have hpow : ((2 : ℝ) ^ K * h) ^ (-(j : ℝ)) ≤ (10 : ℝ) ^ j * (T_K * h) ^ (-(j : ℝ)) := by
        have ha : ((2 : ℝ) ^ K * h) ^ (-(j : ℝ)) ≤ ((T_K * h) / 10) ^ (-(j : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hrat (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have hdiv : ((T_K * h) / 10) ^ (-(j : ℝ)) = (10 : ℝ) ^ j * (T_K * h) ^ (-(j : ℝ)) := by
          have h10neg : (10 : ℝ) ^ (-(j : ℝ)) = ((10 : ℝ) ^ j)⁻¹ := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
          rw [Real.div_rpow hTK_h_pos.le (by norm_num), h10neg, div_inv_eq_mul, mul_comm]
        exact ha.trans_eq hdiv
      have h10j : (10 : ℝ) ^ j ≤ (10 : ℝ) ^ m_sc := pow_le_pow_right₀ (by norm_num) hj
      calc ‖iteratedFDeriv ℝ j (χ_p K) v‖
          ≤ C_cut * ((2 : ℝ) ^ K * h) ^ (-(j : ℝ)) := h1
        _ ≤ C_cut * ((10 : ℝ) ^ j * (T_K * h) ^ (-(j : ℝ))) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ C_cut * ((10 : ℝ) ^ m_sc * (T_K * h) ^ (-(j : ℝ))) := by gcongr
        _ = (C_cut * (10 : ℝ) ^ m_sc) * (T_K * h) ^ (-(j : ℝ)) := by ring
    have h1 := hS1 N hN x hmin z hTK_ge1 (by positivity)
      ((capCut_contDiff _ _ _).of_le (coe_le_top_inf m_sc)) hsupp_K hder_K
    have hTK_pow : T_K ^ (s - 1 / 2) = (5 / 4 : ℝ) ^ (s - 1 / 2) * t ^ (s - 1 / 2) :=
      Real.mul_rpow (by norm_num) ht0
    have ht_le : t ^ (s - 1 / 2) ≤ (1 + t) ^ (s - 1 / 2) :=
      Real.rpow_le_rpow ht0 (by linarith) hs_half.le
    have htb := log_two_mul_rpow_le_targetBound hd hs_gt ht0
    calc |(∑ i : Fin N, χ_p K (x i : Amb d)) - (N : ℝ) * ∫ y : S d, χ_p K (y : Amb d) ∂(sigma d)|
        ≤ C_sc * (C_cut * (10 : ℝ) ^ m_sc) * ((5 / 4 : ℝ) ^ (s - 1 / 2) * t ^ (s - 1 / 2)) := by
          rwa [hTK_pow] at h1
      _ ≤ C_sc * (C_cut * (10 : ℝ) ^ m_sc) * ((5 / 4 : ℝ) ^ (s - 1 / 2) * (1 + t) ^ (s - 1 / 2)) := by gcongr
      _ = C_core * (Real.log 2 * (1 + t) ^ (s - 1 / 2)) := by dsimp [C_core]; field_simp [hlog2.ne']
      _ ≤ C_core * targetBound d s t := mul_le_mul_of_nonneg_left htb (by positivity)
  have hlayer : ∀ m ∈ Finset.range K,
      |(∑ i : Fin N, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d))) -
        (N : ℝ) * ∫ y : S d, (χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d)) ∂(sigma d)| ≤
      C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) *
        ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m := by
    intro m hm
    have hmK : m < K := Finset.mem_range.mp hm
    set w : ℝ := (2 : ℝ) ^ m * h
    have hw_h : h ≤ w := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      dsimp [w]; nlinarith
    have hw_pos : 0 < w := lt_of_lt_of_le hh hw_h
    have h2w_eq : (2 : ℝ) ^ (m + 1) * h = 2 * w := by dsimp [w]; rw [pow_succ]; ring
    have h2w_le_r4 : 2 * w ≤ r / 4 := by
      have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hmK
      rw [← h2w_eq]; linarith [mul_le_mul_of_nonneg_right hpow hh.le]
    have hr2_le : r + 2 * w ≤ (5 / 4 : ℝ) * r := by linarith
    have hr_lt_m : r < r + (2 : ℝ) ^ m * h := by linarith [hw_pos]
    have hr_lt_m1 : r < r + (2 : ℝ) ^ (m + 1) * h := by rw [h2w_eq]; linarith
    have hsupp_m : ∀ y : S d, ¬ (r ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧ ‖(y : Amb d) - (z : Amb d)‖ ≤ r + 2 * w) →
        χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d) = 0 := fun y hy => by
      rw [not_and_or, not_le, not_le] at hy
      rcases hy with hlt | hgt
      · dsimp only [χ_p]
        rw [capCut_eq_one (z : Amb d) hr0 hr_lt_m1 hlt.le,
          capCut_eq_one (z : Amb d) hr0 hr_lt_m hlt.le, sub_self]
      · dsimp only [χ_p]
        rw [capCut_eq_zero (z : Amb d) hr0 hr_lt_m1 (by rw [h2w_eq]; linarith),
          capCut_eq_zero (z : Amb d) hr0 hr_lt_m (by linarith), sub_self]
    have hder_m : ∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
        ‖iteratedFDeriv ℝ j (fun q : Amb d => χ_p (m + 1) q - χ_p m q) v‖ ≤
          (2 * C_cut) * w ^ (-(j : ℝ)) := fun j hj v _ => by
      have hsub_fd : iteratedFDeriv ℝ j (fun q : Amb d => χ_p (m + 1) q - χ_p m q) v =
          iteratedFDeriv ℝ j (χ_p (m + 1)) v - iteratedFDeriv ℝ j (χ_p m) v :=
        iteratedFDeriv_sub_apply ((capCut_contDiff _ _ _).contDiffAt.of_le (coe_le_top_inf j))
          ((capCut_contDiff _ _ _).contDiffAt.of_le (coe_le_top_inf j))
      rw [hsub_fd]
      have h1 := hcut (z : Amb d) hr0 hr_lt_m1 j hj v
      have h2 := hcut (z : Amb d) hr0 hr_lt_m j hj v
      rw [show r + (2 : ℝ) ^ (m + 1) * h - r = 2 * w by rw [h2w_eq]; ring] at h1
      rw [show r + (2 : ℝ) ^ m * h - r = w by dsimp [w]; ring] at h2
      have h2w_le : (2 * w) ^ (-(j : ℝ)) ≤ w ^ (-(j : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hw_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      calc ‖iteratedFDeriv ℝ j (χ_p (m + 1)) v - iteratedFDeriv ℝ j (χ_p m) v‖
          ≤ ‖iteratedFDeriv ℝ j (χ_p (m + 1)) v‖ + ‖iteratedFDeriv ℝ j (χ_p m) v‖ := norm_sub_le _ _
        _ ≤ C_cut * (2 * w) ^ (-(j : ℝ)) + C_cut * w ^ (-(j : ℝ)) := add_le_add h1 h2
        _ ≤ C_cut * w ^ (-(j : ℝ)) + C_cut * w ^ (-(j : ℝ)) := by gcongr
        _ = (2 * C_cut) * w ^ (-(j : ℝ)) := by ring
    have hann_m := hann_sc N hN x hmin z (r₁ := r) (r₂ := r + 2 * w) (w := w) (B := 2 * C_cut)
      hr0 (by linarith) (by linarith) hw_h (by linarith) (by linarith) (by positivity)
      (((capCut_contDiff _ _ _).sub (capCut_contDiff _ _ _)).of_le (coe_le_top_inf m_sc)) hsupp_m hder_m
    have hrat_le : (r + 2 * w) / w ≤ (5 / 4 : ℝ) * t / (2 : ℝ) ^ m := by
      rw [show (5 / 4 : ℝ) * t / (2 : ℝ) ^ m = ((5 / 4 : ℝ) * r) / w by
        dsimp [t, w]; field_simp [hh.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']]
      exact div_le_div_of_nonneg_right hr2_le hw_pos.le
    have hwh_eq : w / h = (2 : ℝ) ^ m := by dsimp [w]; field_simp [hh.ne']
    have halg_m : ((5 / 4 : ℝ) * t / (2 : ℝ) ^ m) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (s - 1 / 2) =
        (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) * ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m := by
      rw [div_pow, mul_pow, div_eq_mul_inv, ← Real.rpow_natCast ((2 : ℝ) ^ m) (d - 1),
        ← Real.rpow_neg (by positivity),
        show ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m = ((2 : ℝ) ^ m) ^ (1 / 2 - ((d : ℝ) - s)) by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) m,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]]
      have hpow2 : ((2 : ℝ) ^ m) ^ (-((d - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ m) ^ (s - 1 / 2) =
          ((2 : ℝ) ^ m) ^ (1 / 2 - ((d : ℝ) - s)) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
      calc (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) * ((2 : ℝ) ^ m) ^ (-((d - 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ m) ^ (s - 1 / 2)
          = (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) *
            (((2 : ℝ) ^ m) ^ (-((d - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ m) ^ (s - 1 / 2)) := by ring
        _ = _ := by rw [hpow2]
    calc |(∑ i : Fin N, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d))) -
            (N : ℝ) * ∫ y : S d, (χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d)) ∂(sigma d)|
        ≤ C_ann_sc * (2 * C_cut) * ((r + 2 * w) / w) ^ (d - 1) * (w / h) ^ (s - 1 / 2) := hann_m
      _ ≤ C_ann_sc * (2 * C_cut) * ((5 / 4 : ℝ) * t / (2 : ℝ) ^ m) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (s - 1 / 2) := by
          rw [hwh_eq]; gcongr
      _ = C_ann_sc * (2 * C_cut) * (((5 / 4 : ℝ) * t / (2 : ℝ) ^ m) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (s - 1 / 2)) := by ring
      _ = C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) *
            ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m := by rw [halg_m]; ring
  have hsum_tel : (∑ i : Fin N, χ_p 0 (x i : Amb d)) - (N : ℝ) * ∫ y : S d, χ_p 0 (y : Amb d) ∂(sigma d) =
      ((∑ i : Fin N, χ_p K (x i : Amb d)) - (N : ℝ) * ∫ y : S d, χ_p K (y : Amb d) ∂(sigma d)) -
      ∑ m ∈ Finset.range K,
        ((∑ i : Fin N, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d))) -
          (N : ℝ) * ∫ y : S d, (χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d)) ∂(sigma d)) := by
    have hint_sub : ∀ m : ℕ, Integrable (fun y : S d => χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d)) (sigma d) :=
      fun m => (((capCut_contDiff _ _ _).continuous.sub (capCut_contDiff _ _ _).continuous).comp
        continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_K : Integrable (fun y : S d => χ_p K (y : Amb d)) (sigma d) :=
      ((capCut_contDiff _ _ _).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : (∑ i : Fin N, χ_p 0 (x i : Amb d)) = (∑ i : Fin N, χ_p K (x i : Amb d)) -
        ∑ m ∈ Finset.range K, ∑ i : Fin N, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d)) := by
      calc ∑ i : Fin N, χ_p 0 (x i : Amb d)
          = ∑ i : Fin N, (χ_p K (x i : Amb d) - ∑ m ∈ Finset.range K, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d))) :=
            Finset.sum_congr rfl fun i _ => htel (x i : Amb d)
        _ = (∑ i : Fin N, χ_p K (x i : Amb d)) -
            ∑ i : Fin N, ∑ m ∈ Finset.range K, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d)) :=
            Finset.sum_sub_distrib _ _
        _ = _ := by rw [Finset.sum_comm]
    have h2 : ∫ y : S d, χ_p 0 (y : Amb d) ∂(sigma d) = (∫ y : S d, χ_p K (y : Amb d) ∂(sigma d)) -
        ∑ m ∈ Finset.range K, ∫ y : S d, (χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d)) ∂(sigma d) := by
      have hcongr : ∫ y : S d, χ_p 0 (y : Amb d) ∂(sigma d) =
          ∫ y : S d, (χ_p K (y : Amb d) - ∑ m ∈ Finset.range K, (χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d))) ∂(sigma d) :=
        integral_congr_ae (ae_of_all _ fun y : S d => htel (y : Amb d))
      rw [hcongr, integral_sub hint_K (integrable_finsetSum _ fun m _ => hint_sub m),
        integral_finsetSum _ fun m _ => hint_sub m]
    rw [h1, h2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  rw [hsum_tel]
  have hlayers_tot : |∑ m ∈ Finset.range K,
        ((∑ i : Fin N, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d))) -
          (N : ℝ) * ∫ y : S d, (χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d)) ∂(sigma d))| ≤
      C_layer * targetBound d s t := by
    calc _ ≤ ∑ m ∈ Finset.range K,
            |(∑ i : Fin N, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d))) -
              (N : ℝ) * ∫ y : S d, (χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d)) ∂(sigma d)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range K, C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) *
            ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m := Finset.sum_le_sum hlayer
      _ = C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) *
            (t ^ (d - 1) * ∑ m ∈ Finset.range K, ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * (C_sum * targetBound d s t) :=
          mul_le_mul_of_nonneg_left (hsum_reg ht_gt8 hK_le) (by positivity)
      _ = C_layer * targetBound d s t := by dsimp [C_layer]; ring
  calc _ ≤ |(∑ i : Fin N, χ_p K (x i : Amb d)) - (N : ℝ) * ∫ y : S d, χ_p K (y : Amb d) ∂(sigma d)| +
          |∑ m ∈ Finset.range K,
            ((∑ i : Fin N, (χ_p (m + 1) (x i : Amb d) - χ_p m (x i : Amb d))) -
              (N : ℝ) * ∫ y : S d, (χ_p (m + 1) (y : Amb d) - χ_p m (y : Amb d)) ∂(sigma d))| :=
        abs_sub _ _
    _ ≤ C_core * targetBound d s t + C_layer * targetBound d s t := add_le_add hcore hlayers_tot
    _ = (C_core + C_layer) * targetBound d s t := by ring

/-- Dyadic smooth discrepancy bound for the lower cap envelope `capCut z (r - h) r` when `8 * h < r ≤ √2`. -/
private lemma lower_capCut_discrepancy {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    {m_sc : ℕ} {C_sc C_cut C_ann_sc C_sum : ℝ}
    (hCsc : 0 < C_sc) (hCcut1 : 1 ≤ C_cut) (hCann_sc : 0 < C_ann_sc) (_hCsum : 0 < C_sum)
    (hS1 : ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
      ∀ (z : S d) {T B : ℝ}, 1 ≤ T → 0 ≤ B →
        ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (m_sc : ℕ) ψ →
          (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
          (∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
            ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
          |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
            C_sc * B * T ^ (s - 1 / 2))
    (hcut : ∀ (z : Amb d) {a b : ℝ}, 0 ≤ a → a < b →
      ∀ j ≤ m_sc, ∀ v : Amb d, ‖iteratedFDeriv ℝ j (capCut z a b) v‖ ≤ C_cut * (b - a) ^ (-(j : ℝ)))
    (hann_sc : ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
      ∀ (z : S d) {r₁ r₂ w B : ℝ},
        0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 2 → h0 d N ≤ w → w ≤ r₂ → r₂ - r₁ ≤ 4 * w → 0 ≤ B →
        ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (m_sc : ℕ) ψ →
          (∀ y : S d, ¬ (r₁ ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧ ‖(y : Amb d) - (z : Amb d)‖ ≤ r₂) →
            ψ (y : Amb d) = 0) →
          (∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 → ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * w ^ (-(j : ℝ))) →
          |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
            C_ann_sc * B * (r₂ / w) ^ (d - 1) * (w / h0 d N) ^ (s - 1 / 2))
    (hsum_reg : ∀ {t : ℝ} {K : ℕ}, 8 < t → (2 : ℝ) ^ K ≤ t / 4 →
      t ^ (d - 1) * ∑ m ∈ Finset.range K, ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m ≤
        C_sum * targetBound d s t)
    {N : ℕ} (hN : 2 ≤ N) {x : Fin N → S d} (hmin : IsMinimizer d s N x) (z : S d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_sqrt2 : r ≤ Real.sqrt 2) (ht_gt8 : 8 < r / h0 d N)
    {K : ℕ} (hK_le : (2 : ℝ) ^ K ≤ (r / h0 d N) / 4) (hK_gt : (r / h0 d N) / 8 < (2 : ℝ) ^ K) :
    let C_core : ℝ := (Real.log 2)⁻¹ * (C_sc * (C_cut * (10 : ℝ) ^ m_sc) * (5 / 4 : ℝ) ^ (s - 1 / 2))
    let C_layer : ℝ := C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * C_sum
    |(∑ i : Fin N, capCut (z : Amb d) (r - h0 d N) r (x i : Amb d)) -
      (N : ℝ) * ∫ y : S d, capCut (z : Amb d) (r - h0 d N) r (y : Amb d) ∂(sigma d)| ≤
      (C_core + C_layer) * targetBound d s (r / h0 d N) := by
  intro C_core C_layer
  let _ := hsd
  set h := h0 d N
  have hh : 0 < h := h0_pos (by omega)
  set t : ℝ := r / h
  have ht0 : 0 ≤ t := by linarith
  have hs_half : 0 < s - 1 / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2Kh_le : (2 : ℝ) ^ K * h ≤ r / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hK_le hh.le
    rw [show t / 4 * h = r / 4 by dsimp [t]; field_simp [hh.ne']] at h1
    exact h1
  have h2Kh_gt : r / 8 < (2 : ℝ) ^ K * h := by
    have h1 := mul_lt_mul_of_pos_right hK_gt hh
    rw [show t / 8 * h = r / 8 by dsimp [t]; field_simp [hh.ne']] at h1
    exact h1
  have hr2 : r ≤ 2 := by
    have hsq : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  let χ_m : ℕ → Amb d → ℝ := fun m => capCut (z : Amb d) (r - (2 : ℝ) ^ m * h) r
  have hχ0 : χ_m 0 = capCut (z : Amb d) (r - h) r := by simp [χ_m]
  rw [← hχ0]
  have htel : ∀ v : Amb d, χ_m 0 v = χ_m K v + ∑ m ∈ Finset.range K, (χ_m m v - χ_m (m + 1) v) := fun v => by
    have h1 := Finset.sum_range_sub' (fun m => χ_m m v) K
    linarith
  have hcore : |(∑ i : Fin N, χ_m K (x i : Amb d)) -
      (N : ℝ) * ∫ y : S d, χ_m K (y : Amb d) ∂(sigma d)| ≤ C_core * targetBound d s t := by
    set T_K : ℝ := (5 / 4 : ℝ) * t
    have hTK_ge1 : 1 ≤ T_K := by dsimp [T_K]; linarith
    have hTK_h : T_K * h = (5 / 4 : ℝ) * r := by dsimp [T_K, t]; field_simp [hh.ne']
    have hr_pos : 0 < r := by
      have : 8 * h < r := (lt_div_iff₀ hh).mp ht_gt8
      linarith
    have h2Kh_pos : 0 < (2 : ℝ) ^ K * h := mul_pos (pow_pos (by norm_num) K) hh
    have hsupp_K : ∀ y : S d, T_K * h < ‖(y : Amb d) - (z : Amb d)‖ → χ_m K (y : Amb d) = 0 := fun y hy => by
      rw [hTK_h] at hy
      exact capCut_eq_zero (z : Amb d) (by linarith) (by linarith) (by linarith)
    have hder_K : ∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
        ‖iteratedFDeriv ℝ j (χ_m K) v‖ ≤ (C_cut * (10 : ℝ) ^ m_sc) * (T_K * h) ^ (-(j : ℝ)) := fun j hj v _ => by
      have h1 := hcut (z : Amb d) (a := r - (2 : ℝ) ^ K * h) (b := r) (by linarith) (by linarith) j hj v
      rw [show r - (r - (2 : ℝ) ^ K * h) = (2 : ℝ) ^ K * h by ring] at h1
      have hTK_h_pos : 0 < T_K * h := by rw [hTK_h]; positivity
      have hrat : (T_K * h) / 10 ≤ (2 : ℝ) ^ K * h := by rw [hTK_h]; linarith
      have hpow : ((2 : ℝ) ^ K * h) ^ (-(j : ℝ)) ≤ (10 : ℝ) ^ j * (T_K * h) ^ (-(j : ℝ)) := by
        have ha : ((2 : ℝ) ^ K * h) ^ (-(j : ℝ)) ≤ ((T_K * h) / 10) ^ (-(j : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hrat (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have hdiv : ((T_K * h) / 10) ^ (-(j : ℝ)) = (10 : ℝ) ^ j * (T_K * h) ^ (-(j : ℝ)) := by
          have h10neg : (10 : ℝ) ^ (-(j : ℝ)) = ((10 : ℝ) ^ j)⁻¹ := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
          rw [Real.div_rpow hTK_h_pos.le (by norm_num), h10neg, div_inv_eq_mul, mul_comm]
        exact ha.trans_eq hdiv
      have h10j : (10 : ℝ) ^ j ≤ (10 : ℝ) ^ m_sc := pow_le_pow_right₀ (by norm_num) hj
      calc ‖iteratedFDeriv ℝ j (χ_m K) v‖
          ≤ C_cut * ((2 : ℝ) ^ K * h) ^ (-(j : ℝ)) := h1
        _ ≤ C_cut * ((10 : ℝ) ^ j * (T_K * h) ^ (-(j : ℝ))) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ C_cut * ((10 : ℝ) ^ m_sc * (T_K * h) ^ (-(j : ℝ))) := by gcongr
        _ = (C_cut * (10 : ℝ) ^ m_sc) * (T_K * h) ^ (-(j : ℝ)) := by ring
    have h1 := hS1 N hN x hmin z hTK_ge1 (by positivity)
      ((capCut_contDiff _ _ _).of_le (coe_le_top_inf m_sc)) hsupp_K hder_K
    have hTK_pow : T_K ^ (s - 1 / 2) = (5 / 4 : ℝ) ^ (s - 1 / 2) * t ^ (s - 1 / 2) :=
      Real.mul_rpow (by norm_num) ht0
    have ht_le : t ^ (s - 1 / 2) ≤ (1 + t) ^ (s - 1 / 2) :=
      Real.rpow_le_rpow ht0 (by linarith) hs_half.le
    have htb := log_two_mul_rpow_le_targetBound hd hs_gt ht0
    calc |(∑ i : Fin N, χ_m K (x i : Amb d)) - (N : ℝ) * ∫ y : S d, χ_m K (y : Amb d) ∂(sigma d)|
        ≤ C_sc * (C_cut * (10 : ℝ) ^ m_sc) * ((5 / 4 : ℝ) ^ (s - 1 / 2) * t ^ (s - 1 / 2)) := by
          rwa [hTK_pow] at h1
      _ ≤ C_sc * (C_cut * (10 : ℝ) ^ m_sc) * ((5 / 4 : ℝ) ^ (s - 1 / 2) * (1 + t) ^ (s - 1 / 2)) := by gcongr
      _ = C_core * (Real.log 2 * (1 + t) ^ (s - 1 / 2)) := by dsimp [C_core]; field_simp [hlog2.ne']
      _ ≤ C_core * targetBound d s t := mul_le_mul_of_nonneg_left htb (by positivity)
  have hlayer : ∀ m ∈ Finset.range K,
      |(∑ i : Fin N, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d))) -
        (N : ℝ) * ∫ y : S d, (χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d)) ∂(sigma d)| ≤
      C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) *
        ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m := by
    intro m hm
    have hmK : m < K := Finset.mem_range.mp hm
    set w : ℝ := (2 : ℝ) ^ m * h
    have hw_h : h ≤ w := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      dsimp [w]; nlinarith
    have hw_pos : 0 < w := lt_of_lt_of_le hh hw_h
    have h2w_eq : (2 : ℝ) ^ (m + 1) * h = 2 * w := by dsimp [w]; rw [pow_succ]; ring
    have h2w_le_r4 : 2 * w ≤ r / 4 := by
      have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hmK
      rw [← h2w_eq]; linarith [mul_le_mul_of_nonneg_right hpow hh.le]
    have ha_m : 0 ≤ r - (2 : ℝ) ^ m * h := by linarith
    have hab_m : r - (2 : ℝ) ^ m * h < r := by linarith
    have ha_m1 : 0 ≤ r - (2 : ℝ) ^ (m + 1) * h := by rw [h2w_eq]; linarith
    have hab_m1 : r - (2 : ℝ) ^ (m + 1) * h < r := by rw [h2w_eq]; linarith
    have hsupp_m : ∀ y : S d, ¬ (r - 2 * w ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧ ‖(y : Amb d) - (z : Amb d)‖ ≤ r) →
        χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d) = 0 := fun y hy => by
      rw [not_and_or, not_le, not_le] at hy
      rcases hy with hlt | hgt
      · dsimp only [χ_m]
        rw [capCut_eq_one (z : Amb d) ha_m hab_m (by linarith),
          capCut_eq_one (z : Amb d) ha_m1 hab_m1 (by rw [h2w_eq]; linarith), sub_self]
      · dsimp only [χ_m]
        rw [capCut_eq_zero (z : Amb d) ha_m hab_m hgt.le,
          capCut_eq_zero (z : Amb d) ha_m1 hab_m1 hgt.le, sub_self]
    have hder_m : ∀ j ≤ m_sc, ∀ v : Amb d, ‖v‖ ≤ 2 →
        ‖iteratedFDeriv ℝ j (fun q : Amb d => χ_m m q - χ_m (m + 1) q) v‖ ≤
          (2 * C_cut) * w ^ (-(j : ℝ)) := fun j hj v _ => by
      have hsub_fd : iteratedFDeriv ℝ j (fun q : Amb d => χ_m m q - χ_m (m + 1) q) v =
          iteratedFDeriv ℝ j (χ_m m) v - iteratedFDeriv ℝ j (χ_m (m + 1)) v :=
        iteratedFDeriv_sub_apply ((capCut_contDiff _ _ _).contDiffAt.of_le (coe_le_top_inf j))
          ((capCut_contDiff _ _ _).contDiffAt.of_le (coe_le_top_inf j))
      rw [hsub_fd]
      have h1 := hcut (z : Amb d) ha_m hab_m j hj v
      have h2 := hcut (z : Amb d) ha_m1 hab_m1 j hj v
      rw [show r - (r - (2 : ℝ) ^ m * h) = w by dsimp [w]; ring] at h1
      rw [show r - (r - (2 : ℝ) ^ (m + 1) * h) = 2 * w by rw [h2w_eq]; ring] at h2
      have h2w_le : (2 * w) ^ (-(j : ℝ)) ≤ w ^ (-(j : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hw_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      calc ‖iteratedFDeriv ℝ j (χ_m m) v - iteratedFDeriv ℝ j (χ_m (m + 1)) v‖
          ≤ ‖iteratedFDeriv ℝ j (χ_m m) v‖ + ‖iteratedFDeriv ℝ j (χ_m (m + 1)) v‖ := norm_sub_le _ _
        _ ≤ C_cut * w ^ (-(j : ℝ)) + C_cut * (2 * w) ^ (-(j : ℝ)) := add_le_add h1 h2
        _ ≤ C_cut * w ^ (-(j : ℝ)) + C_cut * w ^ (-(j : ℝ)) := by gcongr
        _ = (2 * C_cut) * w ^ (-(j : ℝ)) := by ring
    have hann_m := hann_sc N hN x hmin z (r₁ := r - 2 * w) (r₂ := r) (w := w) (B := 2 * C_cut)
      (by linarith) (by linarith) hr2 hw_h (by linarith) (by linarith) (by positivity)
      (((capCut_contDiff _ _ _).sub (capCut_contDiff _ _ _)).of_le (coe_le_top_inf m_sc)) hsupp_m hder_m
    have hrat_le : r / w ≤ (5 / 4 : ℝ) * t / (2 : ℝ) ^ m := by
      rw [show (5 / 4 : ℝ) * t / (2 : ℝ) ^ m = ((5 / 4 : ℝ) * r) / w by
        dsimp [t, w]; field_simp [hh.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']]
      exact div_le_div_of_nonneg_right (by linarith) hw_pos.le
    have hwh_eq : w / h = (2 : ℝ) ^ m := by dsimp [w]; field_simp [hh.ne']
    have halg_m : ((5 / 4 : ℝ) * t / (2 : ℝ) ^ m) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (s - 1 / 2) =
        (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) * ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m := by
      rw [div_pow, mul_pow, div_eq_mul_inv, ← Real.rpow_natCast ((2 : ℝ) ^ m) (d - 1),
        ← Real.rpow_neg (by positivity),
        show ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m = ((2 : ℝ) ^ m) ^ (1 / 2 - ((d : ℝ) - s)) by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) m,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]]
      have hpow2 : ((2 : ℝ) ^ m) ^ (-((d - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ m) ^ (s - 1 / 2) =
          ((2 : ℝ) ^ m) ^ (1 / 2 - ((d : ℝ) - s)) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
      calc (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) * ((2 : ℝ) ^ m) ^ (-((d - 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ m) ^ (s - 1 / 2)
          = (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) *
            (((2 : ℝ) ^ m) ^ (-((d - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ m) ^ (s - 1 / 2)) := by ring
        _ = _ := by rw [hpow2]
    calc |(∑ i : Fin N, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d))) -
            (N : ℝ) * ∫ y : S d, (χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d)) ∂(sigma d)|
        ≤ C_ann_sc * (2 * C_cut) * (r / w) ^ (d - 1) * (w / h) ^ (s - 1 / 2) := hann_m
      _ ≤ C_ann_sc * (2 * C_cut) * ((5 / 4 : ℝ) * t / (2 : ℝ) ^ m) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (s - 1 / 2) := by
          rw [hwh_eq]; gcongr
      _ = C_ann_sc * (2 * C_cut) * (((5 / 4 : ℝ) * t / (2 : ℝ) ^ m) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (s - 1 / 2)) := by ring
      _ = C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) *
            ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m := by rw [halg_m]; ring
  have hsum_tel : (∑ i : Fin N, χ_m 0 (x i : Amb d)) - (N : ℝ) * ∫ y : S d, χ_m 0 (y : Amb d) ∂(sigma d) =
      ((∑ i : Fin N, χ_m K (x i : Amb d)) - (N : ℝ) * ∫ y : S d, χ_m K (y : Amb d) ∂(sigma d)) +
      ∑ m ∈ Finset.range K,
        ((∑ i : Fin N, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d))) -
          (N : ℝ) * ∫ y : S d, (χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d)) ∂(sigma d)) := by
    have hint_sub : ∀ m : ℕ, Integrable (fun y : S d => χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d)) (sigma d) :=
      fun m => (((capCut_contDiff _ _ _).continuous.sub (capCut_contDiff _ _ _).continuous).comp
        continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_K : Integrable (fun y : S d => χ_m K (y : Amb d)) (sigma d) :=
      ((capCut_contDiff _ _ _).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : (∑ i : Fin N, χ_m 0 (x i : Amb d)) = (∑ i : Fin N, χ_m K (x i : Amb d)) +
        ∑ m ∈ Finset.range K, ∑ i : Fin N, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d)) := by
      calc ∑ i : Fin N, χ_m 0 (x i : Amb d)
          = ∑ i : Fin N, (χ_m K (x i : Amb d) + ∑ m ∈ Finset.range K, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d))) :=
            Finset.sum_congr rfl fun i _ => htel (x i : Amb d)
        _ = (∑ i : Fin N, χ_m K (x i : Amb d)) +
            ∑ i : Fin N, ∑ m ∈ Finset.range K, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d)) :=
            Finset.sum_add_distrib
        _ = _ := by rw [Finset.sum_comm]
    have h2 : ∫ y : S d, χ_m 0 (y : Amb d) ∂(sigma d) = (∫ y : S d, χ_m K (y : Amb d) ∂(sigma d)) +
        ∑ m ∈ Finset.range K, ∫ y : S d, (χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d)) ∂(sigma d) := by
      have hcongr : ∫ y : S d, χ_m 0 (y : Amb d) ∂(sigma d) =
          ∫ y : S d, (χ_m K (y : Amb d) + ∑ m ∈ Finset.range K, (χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d))) ∂(sigma d) :=
        integral_congr_ae (ae_of_all _ fun y : S d => htel (y : Amb d))
      rw [hcongr, integral_add hint_K (integrable_finsetSum _ fun m _ => hint_sub m),
        integral_finsetSum _ fun m _ => hint_sub m]
    rw [h1, h2, mul_add, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  rw [hsum_tel]
  have hlayers_tot : |∑ m ∈ Finset.range K,
        ((∑ i : Fin N, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d))) -
          (N : ℝ) * ∫ y : S d, (χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d)) ∂(sigma d))| ≤
      C_layer * targetBound d s t := by
    calc _ ≤ ∑ m ∈ Finset.range K,
            |(∑ i : Fin N, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d))) -
              (N : ℝ) * ∫ y : S d, (χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d)) ∂(sigma d)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range K, C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * t ^ (d - 1) *
            ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m := Finset.sum_le_sum hlayer
      _ = C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) *
            (t ^ (d - 1) * ∑ m ∈ Finset.range K, ((2 : ℝ) ^ (1 / 2 - ((d : ℝ) - s))) ^ m) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * (C_sum * targetBound d s t) :=
          mul_le_mul_of_nonneg_left (hsum_reg ht_gt8 hK_le) (by positivity)
      _ = C_layer * targetBound d s t := by dsimp [C_layer]; ring
  calc _ ≤ |(∑ i : Fin N, χ_m K (x i : Amb d)) - (N : ℝ) * ∫ y : S d, χ_m K (y : Amb d) ∂(sigma d)| +
          |∑ m ∈ Finset.range K,
            ((∑ i : Fin N, (χ_m m (x i : Amb d) - χ_m (m + 1) (x i : Amb d))) -
              (N : ℝ) * ∫ y : S d, (χ_m m (y : Amb d) - χ_m (m + 1) (y : Amb d)) ∂(sigma d))| :=
        abs_add_le _ _
    _ ≤ C_core * targetBound d s t + C_layer * targetBound d s t := add_le_add hcore hlayers_tot
    _ = (C_core + C_layer) * targetBound d s t := by ring

/-- Main §11 cap discrepancy theorem: `SmoothCountHalfPower d s` implies the exact three-regime
spherical cap discrepancy bound `(S2)` for both closed and open caps of chordal radius `0 ≤ r ≤ √2`. -/
theorem cap_discrepancy_of_smooth_count {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hS1_all : SmoothCountHalfPower d s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
        ∀ (z : S d) (r : ℝ) (closed : Bool), 0 ≤ r → r ≤ Real.sqrt 2 →
          |((Finset.univ.filter fun i : Fin N =>
              if closed then ‖(x i : Amb d) - (z : Amb d)‖ ≤ r
              else ‖(x i : Amb d) - (z : Amb d)‖ < r).card : ℝ) -
            (N : ℝ) * (capArea d r / capArea d 2)| ≤
          C * targetBound d s (r / h0 d N) := by
  rcases hS1_all with ⟨⟨c_sep, hcsep, hsep⟩, ⟨m_sc, C_sc, hCsc, hS1⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C_pack, hCpack, hpack⟩ := packing_card_le_ball hd
  obtain ⟨_, c₂, _, hc₂, hcap⟩ := capArea_bounds hd
  obtain ⟨C_cut, hCcut1, hcut⟩ := capCut_iteratedFDeriv_le d m_sc
  obtain ⟨C_ann_sc, hCann_sc, hann_sc⟩ := thin_annulus_discrepancy hd hs_gt hsd hCsc hS1
  obtain ⟨C_sum, hCsum, hsum_reg⟩ := dyadic_sum_three_regimes hd hs_gt hsd
  have hcap2 : 0 < capArea d 2 := capArea_two_pos hd
  let c_s : ℝ := min c_sep 1
  have hcs_pos : 0 < c_s := lt_min hcsep zero_lt_one
  let C_small : ℝ := (Real.log 2)⁻¹ * (max 1 (C_pack * (8 / c_s) ^ d) + c₂ * (8 : ℝ) ^ d)
  let C_core : ℝ := (Real.log 2)⁻¹ * (C_sc * (C_cut * (10 : ℝ) ^ m_sc) * (5 / 4 : ℝ) ^ (s - 1 / 2))
  let C_layer : ℝ := C_ann_sc * (2 * C_cut) * (5 / 4 : ℝ) ^ (d - 1) * C_sum
  let C_strip : ℝ := (Real.log 2)⁻¹ * (capArea d 2)⁻¹ * (2 : ℝ) ^ (d - 1)
  let C_main : ℝ := max C_small (C_core + C_layer + C_strip)
  refine ⟨C_main, by positivity, fun N hN x hmin z r closed hr0 hr_sqrt2 => ?_⟩
  set h := h0 d N
  have hh : 0 < h := h0_pos (by omega)
  have hhd : h ^ d = (N : ℝ)⁻¹ := h0_pow_d (by omega) (by omega)
  set t : ℝ := r / h
  have ht0 : 0 ≤ t := div_nonneg hr0 hh.le
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr2 : r ≤ 2 := hr_sqrt2.trans hsqrt2_lt2.le
  set S_cap := Finset.univ.filter fun i : Fin N =>
    if closed then ‖(x i : Amb d) - (z : Amb d)‖ ≤ r else ‖(x i : Amb d) - (z : Amb d)‖ < r
  by_cases ht_small : t ≤ 8
  · have hr_8h : r ≤ 8 * h := (div_le_iff₀ hh).mp ht_small
    have hcnt_le : (S_cap.card : ℝ) ≤ max 1 (C_pack * (8 / c_s) ^ d) := by
      let A_pts : Finset (S d) := S_cap.image x
      have hcard_eq : S_cap.card = A_pts.card := (Finset.card_image_of_injective S_cap hmin.1).symm
      rw [hcard_eq]
      have hsep_A : ∀ a ∈ A_pts, ∀ b ∈ A_pts, a ≠ b → c_s * h ≤ ‖(a : Amb d) - (b : Amb d)‖ := by
        intro a ha b hb hab
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        have hij : i ≠ j := fun h' => hab (congrArg x h')
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le).trans (hsep N hN x hmin i j hij)
      have hrad_A : ∀ a ∈ A_pts, ‖(a : Amb d) - (z : Amb d)‖ ≤ 8 * h := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        simp only [S_cap, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases closed with
        | true => exact hi.trans hr_8h
        | false => exact hi.le.trans hr_8h
      have hcs_le2 : c_s * h ≤ 2 := by
        have h1 : c_s ≤ 1 := min_le_right _ _
        have h2 : h ≤ 1 := h0_le_one (by omega)
        nlinarith
      have hcs_8 : c_s * h ≤ 8 * h := by
        have h1 : c_s ≤ 1 := min_le_right _ _
        nlinarith
      have hpk := hpack z (c_s * h) (8 * h) A_pts (by positivity) hcs_le2 hcs_8 hrad_A hsep_A
      have hdiv : (8 * h) / (c_s * h) = 8 / c_s := mul_div_mul_right 8 c_s hh.ne'
      rw [hdiv] at hpk
      exact hpk.trans (le_max_right _ _)
    have hexp_le : (N : ℝ) * (capArea d r / capArea d 2) ≤ c₂ * (8 : ℝ) ^ d := by
      have h1 := (hcap r hr0 hr2).2
      have hN_eq : (N : ℝ) * h ^ d = 1 := by rw [hhd]; exact mul_inv_cancel₀ (by positivity)
      calc (N : ℝ) * (capArea d r / capArea d 2)
          ≤ (N : ℝ) * (c₂ * r ^ d) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
        _ ≤ (N : ℝ) * (c₂ * (8 * h) ^ d) := by gcongr
        _ = c₂ * (8 : ℝ) ^ d * ((N : ℝ) * h ^ d) := by rw [mul_pow]; ring
        _ = c₂ * (8 : ℝ) ^ d := by rw [hN_eq, mul_one]
    have htb_ge : Real.log 2 ≤ targetBound d s t := by
      have h1 := log_two_mul_pow_le_targetBound hd hs_gt ht0
      have hpow1 : (1 : ℝ) ≤ (1 + t) ^ (d - 1) := one_le_pow₀ (by linarith)
      nlinarith
    have hexp_nn : 0 ≤ (N : ℝ) * (capArea d r / capArea d 2) :=
      mul_nonneg (Nat.cast_nonneg N) (div_nonneg (capArea_nonneg hd hr0 hr2) hcap2.le)
    calc |(S_cap.card : ℝ) - (N : ℝ) * (capArea d r / capArea d 2)|
        ≤ (S_cap.card : ℝ) + (N : ℝ) * (capArea d r / capArea d 2) := by
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) S_cap.card]
      _ ≤ max 1 (C_pack * (8 / c_s) ^ d) + c₂ * (8 : ℝ) ^ d := add_le_add hcnt_le hexp_le
      _ = C_small * Real.log 2 := by dsimp [C_small]; field_simp [hlog2.ne']
      _ ≤ C_small * targetBound d s t := mul_le_mul_of_nonneg_left htb_ge (by positivity)
      _ ≤ C_main * targetBound d s t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (targetBound_pos hd hs_gt ht0).le
  · push Not at ht_small
    have hr_gt_8h : 8 * h < r := (lt_div_iff₀ hh).mp ht_small
    have hrh_lt2 : r + h ≤ 2 := by
      have hsq : Real.sqrt 2 < 8 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hex_K : ∃ n : ℕ, t / 4 < (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (t / 4)
      exact ⟨n, lt_of_lt_of_le hn (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)⟩
    classical
    let K1 := Nat.find hex_K
    have hK1_pos : 1 ≤ K1 := by
      by_contra h0
      have hK0 : K1 = 0 := by omega
      have hsp := Nat.find_spec hex_K
      rw [show Nat.find hex_K = 0 from hK0, pow_zero] at hsp
      linarith
    let K : ℕ := K1 - 1
    have hK_le : (2 : ℝ) ^ K ≤ t / 4 := not_lt.mp (Nat.find_min hex_K (show K < K1 by omega))
    have hK_gt : t / 8 < (2 : ℝ) ^ K := by
      have hsp : t / 4 < (2 : ℝ) ^ K1 := Nat.find_spec hex_K
      rw [show K1 = K + 1 by omega, pow_succ] at hsp
      linarith
    let χ_p0 : Amb d → ℝ := capCut (z : Amb d) r (r + h)
    let χ_m0 : Amb d → ℝ := capCut (z : Amb d) (r - h) r
    have hdiscr_p0 : |(∑ i : Fin N, χ_p0 (x i : Amb d)) -
        (N : ℝ) * ∫ y : S d, χ_p0 (y : Amb d) ∂(sigma d)| ≤
        (C_core + C_layer) * targetBound d s t :=
      upper_capCut_discrepancy hd hs_gt hsd hCsc hCcut1 hCann_sc hCsum hS1 hcut hann_sc hsum_reg
        hN hmin z hr0 hr_sqrt2 ht_small hK_le hK_gt
    have hdiscr_m0 : |(∑ i : Fin N, χ_m0 (x i : Amb d)) -
        (N : ℝ) * ∫ y : S d, χ_m0 (y : Amb d) ∂(sigma d)| ≤
        (C_core + C_layer) * targetBound d s t :=
      lower_capCut_discrepancy hd hs_gt hsd hCsc hCcut1 hCann_sc hCsum hS1 hcut hann_sc hsum_reg
        hN hmin z hr0 hr_sqrt2 ht_small hK_le hK_gt
    have hcnt_le_p : (S_cap.card : ℝ) ≤ ∑ i : Fin N, χ_p0 (x i : Amb d) := by
      have h1 : ∀ i ∈ S_cap, χ_p0 (x i : Amb d) = 1 := fun i hi => by
        simp only [S_cap, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hle : ‖(x i : Amb d) - (z : Amb d)‖ ≤ r := by cases closed <;> [exact hi.le; exact hi]
        exact capCut_eq_one (z : Amb d) hr0 (by linarith) hle
      calc (S_cap.card : ℝ) = ∑ _i ∈ S_cap, (1 : ℝ) := by simp
        _ = ∑ i ∈ S_cap, χ_p0 (x i : Amb d) := Finset.sum_congr rfl fun i hi => (h1 i hi).symm
        _ ≤ ∑ i : Fin N, χ_p0 (x i : Amb d) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => capCut_nonneg _ _ _ _
    have hm_le_cnt : ∑ i : Fin N, χ_m0 (x i : Amb d) ≤ (S_cap.card : ℝ) := by
      have hzero : ∀ i : Fin N, i ∉ S_cap → χ_m0 (x i : Amb d) = 0 := fun i hi => by
        simp only [S_cap, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hge : r ≤ ‖(x i : Amb d) - (z : Amb d)‖ := by
          cases closed with
          | true => exact (not_le.mp hi).le
          | false => exact not_lt.mp hi
        exact capCut_eq_zero (z : Amb d) (by linarith) (by linarith) hge
      calc ∑ i : Fin N, χ_m0 (x i : Amb d)
          = ∑ i ∈ S_cap, χ_m0 (x i : Amb d) := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
        _ ≤ ∑ _i ∈ S_cap, (1 : ℝ) := Finset.sum_le_sum fun i _ => capCut_le_one _ _ _ _
        _ = (S_cap.card : ℝ) := by simp
    have hN_strip_p : (N : ℝ) * ((∫ y : S d, χ_p0 (y : Amb d) ∂(sigma d)) - capArea d r / capArea d 2) ≤
        C_strip * targetBound d s t := by
      have hσ_rp : (sigma d (Metric.closedBall z (r + h))).toReal = capArea d (r + h) / capArea d 2 := by
        rw [sigma_closedBall_eq_capArea' hd z (by linarith) hrh_lt2,
          ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd (by linarith) hrh_lt2) hcap2.le)]
      have hint_le : ∫ y : S d, χ_p0 (y : Amb d) ∂(sigma d) ≤ capArea d (r + h) / capArea d 2 := by
        have hpt : ∀ y : S d, χ_p0 (y : Amb d) ≤ (Metric.closedBall z (r + h)).indicator (fun _ => (1 : ℝ)) y := fun y => by
          by_cases hy : y ∈ Metric.closedBall z (r + h)
          · rw [Set.indicator_of_mem hy]; exact capCut_le_one _ _ _ _
          · rw [Set.indicator_of_notMem hy]
            have hgt : r + h < ‖(y : Amb d) - (z : Amb d)‖ := by
              simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hy
            exact (capCut_eq_zero (z : Amb d) hr0 (by linarith) hgt.le).le
        have h1 : ∫ y : S d, χ_p0 (y : Amb d) ∂(sigma d) ≤
            ∫ y : S d, (Metric.closedBall z (r + h)).indicator (fun _ => (1 : ℝ)) y ∂(sigma d) :=
          integral_mono (((capCut_contDiff _ _ _).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((integrable_const (1 : ℝ)).indicator isClosed_closedBall.measurableSet) hpt
        rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, hσ_rp] at h1
        exact h1
      have hdiff_area := capArea_sub_le hd hr0 (by linarith : r ≤ r + h) hrh_lt2
      have hN_eq : (N : ℝ) * h ^ d = 1 := by rw [hhd]; exact mul_inv_cancel₀ (by positivity)
      have htb := log_two_mul_pow_le_targetBound hd hs_gt ht0
      have hrh_le : (r + h) ^ (d - 1) ≤ (2 * r) ^ (d - 1) := pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
      have ht_le : t ^ (d - 1) ≤ (1 + t) ^ (d - 1) := pow_le_pow_left₀ ht0 (by linarith) (d - 1)
      calc (N : ℝ) * ((∫ y : S d, χ_p0 (y : Amb d) ∂(sigma d)) - capArea d r / capArea d 2)
          ≤ (N : ℝ) * ((capArea d (r + h) - capArea d r) / capArea d 2) := by
            rw [sub_div]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
        _ ≤ (N : ℝ) * ((h * (2 * r) ^ (d - 1)) / capArea d 2) := by
            gcongr
            calc capArea d (r + h) - capArea d r ≤ (r + h - r) * (r + h) ^ (d - 1) := hdiff_area
              _ = h * (r + h) ^ (d - 1) := by ring
              _ ≤ h * (2 * r) ^ (d - 1) := mul_le_mul_of_nonneg_left hrh_le hh.le
        _ = (capArea d 2)⁻¹ * (2 : ℝ) ^ (d - 1) * t ^ (d - 1) * ((N : ℝ) * h ^ d) := by
            rw [mul_pow, show r ^ (d - 1) = t ^ (d - 1) * h ^ (d - 1) by
              dsimp [t]; rw [div_pow]; field_simp [(pow_pos hh (d - 1)).ne'],
              show h ^ d = h * h ^ (d - 1) by
                conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]]
            ring
        _ = (capArea d 2)⁻¹ * (2 : ℝ) ^ (d - 1) * t ^ (d - 1) := by rw [hN_eq, mul_one]
        _ ≤ (capArea d 2)⁻¹ * (2 : ℝ) ^ (d - 1) * (1 + t) ^ (d - 1) := by gcongr
        _ = C_strip * (Real.log 2 * (1 + t) ^ (d - 1)) := by dsimp [C_strip]; field_simp [hlog2.ne']
        _ ≤ C_strip * targetBound d s t := mul_le_mul_of_nonneg_left htb (by positivity)
    have hN_strip_m : (N : ℝ) * (capArea d r / capArea d 2 - ∫ y : S d, χ_m0 (y : Amb d) ∂(sigma d)) ≤
        C_strip * targetBound d s t := by
      have hσ_rm : (sigma d (Metric.closedBall z (r - h))).toReal = capArea d (r - h) / capArea d 2 := by
        rw [sigma_closedBall_eq_capArea' hd z (by linarith) (by linarith),
          ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd (by linarith) (by linarith)) hcap2.le)]
      have hint_ge : capArea d (r - h) / capArea d 2 ≤ ∫ y : S d, χ_m0 (y : Amb d) ∂(sigma d) := by
        have hpt : ∀ y : S d, (Metric.closedBall z (r - h)).indicator (fun _ => (1 : ℝ)) y ≤ χ_m0 (y : Amb d) := fun y => by
          by_cases hy : y ∈ Metric.closedBall z (r - h)
          · rw [Set.indicator_of_mem hy]
            have hle : ‖(y : Amb d) - (z : Amb d)‖ ≤ r - h := by
              simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hy
            exact (capCut_eq_one (z : Amb d) (by linarith) (by linarith) hle).ge
          · rw [Set.indicator_of_notMem hy]; exact capCut_nonneg _ _ _ _
        have h1 : ∫ y : S d, (Metric.closedBall z (r - h)).indicator (fun _ => (1 : ℝ)) y ∂(sigma d) ≤
            ∫ y : S d, χ_m0 (y : Amb d) ∂(sigma d) :=
          integral_mono ((integrable_const (1 : ℝ)).indicator isClosed_closedBall.measurableSet)
            (((capCut_contDiff _ _ _).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) hpt
        rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, hσ_rm] at h1
        exact h1
      have hdiff_area := capArea_sub_le hd (by linarith : 0 ≤ r - h) (by linarith : r - h ≤ r) hr2
      have hN_eq : (N : ℝ) * h ^ d = 1 := by rw [hhd]; exact mul_inv_cancel₀ (by positivity)
      have htb := log_two_mul_pow_le_targetBound hd hs_gt ht0
      have hr_2r : r ^ (d - 1) ≤ (2 * r) ^ (d - 1) := pow_le_pow_left₀ hr0 (by linarith) (d - 1)
      have ht_le : t ^ (d - 1) ≤ (1 + t) ^ (d - 1) := pow_le_pow_left₀ ht0 (by linarith) (d - 1)
      calc (N : ℝ) * (capArea d r / capArea d 2 - ∫ y : S d, χ_m0 (y : Amb d) ∂(sigma d))
          ≤ (N : ℝ) * ((capArea d r - capArea d (r - h)) / capArea d 2) := by
            rw [sub_div]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
        _ ≤ (N : ℝ) * ((h * (2 * r) ^ (d - 1)) / capArea d 2) := by
            gcongr
            calc capArea d r - capArea d (r - h) ≤ (r - (r - h)) * r ^ (d - 1) := hdiff_area
              _ = h * r ^ (d - 1) := by ring
              _ ≤ h * (2 * r) ^ (d - 1) := mul_le_mul_of_nonneg_left hr_2r hh.le
        _ = (capArea d 2)⁻¹ * (2 : ℝ) ^ (d - 1) * t ^ (d - 1) * ((N : ℝ) * h ^ d) := by
            rw [mul_pow, show r ^ (d - 1) = t ^ (d - 1) * h ^ (d - 1) by
              dsimp [t]; rw [div_pow]; field_simp [(pow_pos hh (d - 1)).ne'],
              show h ^ d = h * h ^ (d - 1) by
                conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]]
            ring
        _ = (capArea d 2)⁻¹ * (2 : ℝ) ^ (d - 1) * t ^ (d - 1) := by rw [hN_eq, mul_one]
        _ ≤ (capArea d 2)⁻¹ * (2 : ℝ) ^ (d - 1) * (1 + t) ^ (d - 1) := by gcongr
        _ = C_strip * (Real.log 2 * (1 + t) ^ (d - 1)) := by dsimp [C_strip]; field_simp [hlog2.ne']
        _ ≤ C_strip * targetBound d s t := mul_le_mul_of_nonneg_left htb (by positivity)
    rw [abs_le]
    have hC_ge : (C_core + C_layer + C_strip) * targetBound d s t ≤ C_main * targetBound d s t :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (targetBound_pos hd hs_gt ht0).le
    have hup : (S_cap.card : ℝ) - (N : ℝ) * (capArea d r / capArea d 2) ≤
        (C_core + C_layer + C_strip) * targetBound d s t := by
      have hp_up := (abs_le.mp hdiscr_p0).2
      linarith
    have hlo : -((C_core + C_layer + C_strip) * targetBound d s t) ≤
        (S_cap.card : ℝ) - (N : ℝ) * (capArea d r / capArea d 2) := by
      have hm_lo := (abs_le.mp hdiscr_m0).1
      linarith
    exact ⟨by linarith, by linarith⟩

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy
