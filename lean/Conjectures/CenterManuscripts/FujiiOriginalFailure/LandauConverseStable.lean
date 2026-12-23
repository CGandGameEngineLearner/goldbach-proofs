import Conjectures.CenterManuscripts.FujiiOriginalFailure.RaceMultiplierAverage
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessWitness
import Conjectures.CenterManuscripts.FujiiOriginalFailure.MellinKernel

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace Fujii

private def logKernel (a y : ℝ) := Real.exp (-Real.exp (-a*y))

private lemma logKernel_eq (a y : ℝ) : logKernel a y = expKernel a (Real.exp (-y)) := by
  rw [logKernel, expKernel, ← Real.exp_mul]; ring_nf

private lemma normSymbol_inverse {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (y : ℝ) :
    raceFourierValue (fun t ↦ mellinSymbol a 1 (vertical d t) / mellinSymbol a 1 d) y =
      ((Real.exp (-(d*y)) * logKernel a y / (mellinSymbol a 1 d).re : ℝ) : ℂ) := by
  have h := mellinInv_symbol_one (σ := d) ha hd (Real.exp_pos (-y))
  rw [← logKernel_eq] at h
  let k : ℂ := (Real.exp (-(d*y)) : ℂ) / mellinSymbol a 1 d
  have hterm (t : ℝ) : mellinSymbol a 1 (vertical d t) / mellinSymbol a 1 d * raceCharacter t y =
      k * (((Real.exp (-y) : ℂ) ^ (-vertical d t)) * mellinSymbol a 1 (vertical d t)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_neg,
      neg_mul_neg, vertical, mul_add, Complex.exp_add, raceCharacter,
      show (y:ℂ)*((t:ℂ)*I) = (t:ℂ)*y*I by ring, ← Complex.ofReal_mul y d, ← Complex.ofReal_exp]
    dsimp [k]; rw [Real.exp_neg, mul_comm y d]; push_cast
    field_simp [mellinSymbol_ne_zero, (Real.exp_pos _).ne']
  have haxis : ((mellinSymbol a 1 d).re : ℂ) = mellinSymbol a 1 d := by
    rw [mellinSymbol_real ha hd]; simp
  rw [raceFourierValue, ofReal_div, ofReal_mul, haxis, ← h]
  simp_rw [hterm, integral_const_mul, mellinInv, Complex.real_smul, smul_eq_mul, vertical]
  dsimp only [k]; ring

private lemma kernel_untilt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ μ : Measure ℝ, ∀ y : ℝ, logKernel a y = ∫ z, logKernel b (y+z) ∂μ := by
  let d : ℝ := 2
  have hd : 0 < d := by norm_num [d]
  have hb := ha.trans hab
  obtain ⟨P,hP⟩ := exists_raceSymbolMultiplier_law (r₁ := 1) (r₂ := 1) hb ha hd
    (fun v hv ↦ (levyDensityDiff_pos_of_a_lt ha hab one_pos hv d).le)
  let A := (mellinSymbol a 1 d).re
  let B := (mellinSymbol b 1 d).re
  have hA : 0 < A := symbol_axis_re_pos ha hd 1
  have hB : 0 < B := symbol_axis_re_pos hb hd 1
  let w (z : ℝ) := A / B * Real.exp (-(d*z))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hpos z : 0 ≤ w z := mul_nonneg (div_nonneg hA.le hB.le) (Real.exp_pos _).le
  refine ⟨(P : Measure ℝ).withDensity (fun z ↦ ENNReal.ofReal (w z)), fun y ↦ ?_⟩
  have h := raceFourierValue_mul_charFun (f := fun t ↦ mellinSymbol b 1 (vertical d t) / mellinSymbol b 1 d)
    ((mellinSymbol_verticalIntegrable hb one_pos hd).div_const (mellinSymbol b 1 d)) P y
  have he (t : ℝ) : mellinSymbol b 1 (vertical d t) / mellinSymbol b 1 d * charFun (P : Measure ℝ) t =
      mellinSymbol a 1 (vertical d t) / mellinSymbol a 1 d := by
    rw [hP, raceSymbolMultiplier]; field_simp [mellinSymbol_ne_zero]
  simp_rw [he, normSymbol_inverse ha hd, normSymbol_inverse hb hd, integral_complex_ofReal] at h
  have hreal := Complex.ofReal_injective h
  let L := A * Real.exp (d*y)
  have hl : L * (Real.exp (-(d*y)) * logKernel a y / A) = logKernel a y := by
    dsimp [L]; rw [Real.exp_neg]; field_simp [hA.ne', (Real.exp_pos _).ne']
  rw [← hl, hreal, ← integral_const_mul,
    integral_withDensity_eq_integral_toReal_smul (hw.ennreal_ofReal) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae; filter_upwards with z
  rw [ENNReal.toReal_ofReal (hpos z), smul_eq_mul]
  dsimp [L,w,A,B]; rw [show -(d*(y+z)) = -(d*y) + -(d*z) by ring, Real.exp_add, Real.exp_neg (d*y)]
  field_simp [(Real.exp_pos _).ne']

private lemma logKernel_tendsto {a : ℝ} (ha : 0 < a) : Tendsto (logKernel a) atTop (𝓝 1) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  change Tendsto (fun x : ℝ ↦ Real.exp (-Real.exp (-a*x))) atTop (𝓝 1)
  simpa only [Function.comp_def, id_eq, neg_zero, Real.exp_zero] using (Real.continuous_exp.tendsto _).comp h.neg



theorem exists_expKernel_stable_translation {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ P : ProbabilityMeasure ℝ, ∀ x > 0, expKernel a x =
      ∫ z, expKernel b (x / Real.exp z) ∂(P : Measure ℝ) := by
  obtain ⟨μ,hμ⟩ := kernel_untilt ha hab
  have hb := ha.trans hab
  let k (n : ℕ) (z : ℝ) := logKernel b ((n:ℝ)+z)
  have hmeas n : Measurable (k n) := by dsimp [k,logKernel]; fun_prop
  have hpos n z : 0 < k n z := Real.exp_pos _
  have hint n : Integrable (k n) μ := by
    by_contra h
    have he := hμ (n:ℝ)
    rw [show (∫ z, logKernel b ((n:ℝ)+z) ∂μ) = 0 from integral_undef h] at he
    exact (Real.exp_pos _).ne' he
  have ht : Tendsto (fun n : ℕ ↦ ∫⁻ z, ENNReal.ofReal (k n z) ∂μ) atTop (𝓝 (μ univ)) := by
    rw [← lintegral_one]
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n ↦ (hmeas n).ennreal_ofReal.aemeasurable
    · filter_upwards with z n m hnm
      apply ENNReal.ofReal_le_ofReal; dsimp [k,logKernel]; apply Real.exp_le_exp.mpr
      apply neg_le_neg; apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hb.le); gcongr
    · filter_upwards with z
      simpa [k, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
        ((logKernel_tendsto hb).comp (tendsto_atTop_add_const_right _ z tendsto_natCast_atTop_atTop))
  have he n : (∫⁻ z, ENNReal.ofReal (k n z) ∂μ) = ENNReal.ofReal (logKernel a n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall fun z ↦ (hpos n z).le), hμ]
  simp_rw [he] at ht
  have ht1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (logKernel a n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
      ((logKernel_tendsto ha).comp tendsto_natCast_atTop_atTop)
  let _ : IsProbabilityMeasure μ := ⟨tendsto_nhds_unique ht ht1⟩
  refine ⟨⟨μ,inferInstance⟩, fun x hx ↦ ?_⟩
  have h := hμ (-Real.log x)
  simp_rw [logKernel_eq, neg_neg, Real.exp_log hx, neg_add, neg_neg, Real.exp_add,
    Real.exp_log hx, Real.exp_neg, ← div_eq_mul_inv] at h
  exact h

private lemma summable_expKernel_scale {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    Summable (fun n : ℕ ↦ expKernel a (n / X)) := by
  have h := expRace_moment_summable ha 0 (inv_pos.mpr (Real.rpow_pos_of_pos hX a))
  apply h.congr; intro n
  rw [expKernel, Real.div_rpow (Nat.cast_nonneg n) hX.le, div_eq_mul_inv, pow_zero, one_mul]
  congr 1; ring

private lemma abs_primeTerm_le_kernel (a x : ℝ) (n : ℕ) :
    ‖primeCoeff n * expKernel a x‖ ≤ expKernel a x := by
  rw [expKernel, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  simpa using mul_le_mul_of_nonneg_right (abs_primeCoeff_le n) (Real.exp_pos _).le



theorem exists_expRace_stable_translation {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ P : ProbabilityMeasure ℝ, ∀ X > 0,
      Integrable (fun z ↦ expRace b (X * Real.exp z)) (P : Measure ℝ) ∧
      expRace a X = ∫ z, expRace b (X * Real.exp z) ∂(P : Measure ℝ) := by
  obtain ⟨P,hP⟩ := exists_expKernel_stable_translation ha hab
  refine ⟨P, fun X hX ↦ ?_⟩
  let K (n : ℕ) (z : ℝ) := expKernel b (n / (X * Real.exp z))
  let F (n : ℕ) (z : ℝ) := primeCoeff n * K n z
  have hK n : Measurable (K n) := by dsimp [K, expKernel]; fun_prop
  have hF n : Measurable (F n) := measurable_const.mul (hK n)
  have hint n : Integrable (K n) (P : Measure ℝ) := by
    apply (integrable_const (1 : ℝ)).mono' (hK n).aestronglyMeasurable
    filter_upwards with z
    dsimp [K, expKernel]
    rw [Real.abs_exp]; apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _)
  have hFi n : Integrable (F n) (P : Measure ℝ) := (hint n).const_mul _
  have hstep (n : ℕ) (hn : n ≠ 0) : ∫ z, K n z ∂(P : Measure ℝ) = expKernel a (n / X) := by
    simpa only [K, div_mul_eq_div_div] using (hP (n/X) (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hX)).symm
  have hs : Summable (fun n ↦ ∫ z, ‖F n z‖ ∂(P : Measure ℝ)) := by
    apply (summable_expKernel_scale ha hX).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, primeCoeff, (Real.exp_pos _).le, expKernel]
    · rw [← hstep n hn]
      exact integral_mono (hFi n).norm (hint n) (fun z ↦ abs_primeTerm_le_kernel _ _ n)
  constructor
  · change Integrable (fun z ↦ ∑' n, F n z) _
    refine ⟨(Measurable.tsum hF).aestronglyMeasurable, ?_⟩
    calc
      ∫⁻ z, ‖∑' n, F n z‖ₑ ∂(P : Measure ℝ) ≤ ∫⁻ z, ∑' n, ‖F n z‖ₑ ∂(P : Measure ℝ) :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' n, ENNReal.ofReal (∫ z, ‖F n z‖ ∂(P : Measure ℝ)) := by
        rw [lintegral_tsum (fun n ↦ (hF n).eNorm.aemeasurable)]
        exact tsum_congr fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hFi n)).symm
      _ < ⊤ := hs.tsum_ofReal_lt_top
  · change _ = ∫ z, ∑' n, F n z ∂(P : Measure ℝ)
    rw [← integral_tsum_of_summable_integral_norm hFi hs, expRace, race]
    apply tsum_congr; intro n
    simp only [F, integral_const_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [primeCoeff]
    · rw [hstep n hn]


theorem expRace_bddAbove_of_eventually_le {b M : ℝ} (hb : 0 < b)
    (h : ∀ᶠ X in atTop, expRace b X ≤ M) : ∃ C : ℝ, ∀ X > 0, expRace b X ≤ C := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 h
  let T := max R 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  let C := ∑' n : ℕ, expKernel b (n / T)
  refine ⟨max M C, fun X hX ↦ ?_⟩
  by_cases hl : R ≤ X
  · exact (hR _ hl).trans (le_max_left _ _)
  have hXT : X ≤ T := (le_of_not_ge hl).trans (le_max_left _ _)
  have hK (n : ℕ) : expKernel b (n/X) ≤ expKernel b (n/T) := by
    apply Real.exp_le_exp.mpr; apply neg_le_neg; apply Real.rpow_le_rpow (by positivity) _ hb.le
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX hXT
  apply le_trans _ (le_max_right M C)
  exact (((summable_expKernel_scale hb hX).of_norm_bounded fun n ↦ abs_primeTerm_le_kernel _ _ n).tsum_le_tsum
    (fun n ↦ (le_abs_self _).trans ((abs_primeTerm_le_kernel _ _ n).trans (hK n))) (summable_expKernel_scale hb hT))


theorem expRace_tendsto_atBot_of_stable {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : Tendsto (expRace b) atTop atBot) : Tendsto (expRace a) atTop atBot := by
  obtain ⟨P,hP⟩ := exists_expRace_stable_translation ha hab
  obtain ⟨C,hC⟩ := expRace_bddAbove_of_eventually_le (ha.trans hab) (tendsto_atBot.1 hb 0)
  apply tendsto_atBot.2; intro B
  let m := min (B-1) C
  have hmC : m ≤ C := min_le_right _ _
  have hmB : m < B := (min_le_left _ _).trans_lt (by linarith)
  let F (X z : ℝ) := max (expRace b (X * Real.exp z)) m
  have hlim : Tendsto (fun X ↦ ∫ z, F X z ∂(P : Measure ℝ)) atTop (𝓝 m) := by
    have he := tendsto_integral_filter_of_norm_le_const (μ := (P : Measure ℝ))
      (F := F) (f := fun _ ↦ m) (l := atTop) (by
        filter_upwards [eventually_gt_atTop 0] with X hX
        exact ((hP X hX).1.aemeasurable.max aemeasurable_const).aestronglyMeasurable) (by
        refine ⟨|C| + |m|, ?_⟩; filter_upwards [eventually_gt_atTop 0] with X hX
        filter_upwards with z
        have hhi : F X z ≤ C := max_le (hC _ (mul_pos hX (Real.exp_pos z))) hmC
        have hlo : m ≤ F X z := le_max_right _ _
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [le_abs_self C,neg_le_abs m,abs_nonneg C,abs_nonneg m]) (by
        filter_upwards with z
        apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_atBot.1 (hb.comp (tendsto_id.atTop_mul_const (Real.exp_pos z))) m] with X hX
        exact (max_eq_right hX).symm)
    simpa using he
  filter_upwards [hlim.eventually_lt_const hmB,eventually_gt_atTop 0] with X hlt hX
  rw [(hP X hX).2]
  exact (integral_mono (hP X hX).1 ((hP X hX).1.sup (integrable_const m)) (fun z ↦ le_max_left _ _)).trans hlt.le

end Fujii
