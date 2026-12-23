import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaPositive
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open LeanLab.PNTPort.DirichletZF (A LFunction_eq_integral measurable_A)
namespace Fujii.EffectiveMangoldt

private def tile (t : ℝ) : ℝ := if ⌊t⌋₊ % 4 = 1 ∨ ⌊t⌋₊ % 4 = 2 then 1 else 0

private lemma partialChar (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, chi4 (j : ZMod 4) =
    (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    change _ + ((ZMod.χ₄ ((n+1 : ℕ) : ZMod 4) : ℤ) : ℂ) = _
    rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num <;> omega

private lemma tile_cast (t : ℝ) : A chi4 t = (tile t : ℂ) := by
  rw [A, partialChar, tile]; split_ifs <;> simp

private lemma tile_meas : Measurable tile := by
  have h := Complex.continuous_re.measurable.comp (measurable_A chi4)
  simpa only [Function.comp_def, tile_cast, Complex.ofReal_re] using h

private lemma tile_mem (t : ℝ) : tile t ∈ Icc (0:ℝ) 1 := by unfold tile; split_ifs <;> constructor <;> norm_num

private lemma tile_shift {t : ℝ} (ht : 0 ≤ t) : tile (t+2) = 1 - tile t := by
  have hf : ⌊t + 2⌋₊ = ⌊t⌋₊ + 2 := Nat.floor_add_natCast ht 2
  simp only [tile, hf]; split_ifs <;> norm_num <;> omega

private def weight (σ t : ℝ) : ℝ := σ * t ^ (-(σ+1))
private def mass (q : ℝ → ℝ) (σ c : ℝ) := ∫ t in Ioi c, q t * weight σ t

private lemma weight_int {σ c : ℝ} (hs : 0 < σ) (hc : 0 < c) : IntegrableOn (weight σ) (Ioi c) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ+1) < -1) hc).const_mul σ

private lemma weight_mass {σ c : ℝ} (hs : 0 < σ) (hc : 0 < c) :
    ∫ t in Ioi c, weight σ t = c ^ (-σ) := by
  unfold weight
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(σ+1)< -1) hc,
    show -(σ+1)+1 = -σ by ring]; field_simp [hs.ne']

private lemma weighted_int {σ c : ℝ} (hs : 0 < σ) (hc : 0 < c) {q : ℝ → ℝ}
    (hm : Measurable q) (hq : ∀ t, q t ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun t ↦ q t * weight σ t) (Ioi c) := by
  apply (weight_int hs hc).mono' (hm.mul (by unfold weight; fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := c))] with t ht
  have hw : 0 ≤ weight σ t := mul_nonneg hs.le (Real.rpow_nonneg (hc.trans ht).le _)
  change ‖q t * weight σ t‖ ≤ weight σ t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq t).1 hw)]
  exact mul_le_of_le_one_left hw (hq t).2

private lemma beta_eq_mass {σ : ℝ} (hs : 0 < σ) : chi4.LFunction (σ : ℂ) = (mass tile σ 1 : ℂ) := by
  rw [LFunction_eq_integral chi4_ne_one (by simpa)]
  have he : (∫ t in Ioi (1:ℝ), A chi4 t * (t:ℂ)^(-((σ:ℂ)+1))) =
      ((∫ t in Ioi (1:ℝ), tile t * t ^ (-(σ+1)) : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun t ↦ tile t * t ^ (-(σ+1))) (μ := volume.restrict (Ioi 1)))
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change A chi4 t * (t:ℂ)^(-((σ:ℂ)+1)) = ((tile t * t ^ (-(σ+1)) : ℝ) : ℂ)
    simp only [tile_cast, Complex.ofReal_mul, Complex.ofReal_cpow (zero_lt_one.trans ht).le,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
  rw [he, ← Complex.ofReal_mul, mass, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _; dsimp [weight]; ring

private lemma shift_integral (g : ℝ → ℝ) : (∫ t in Ioi (1:ℝ), g (t+2)) = ∫ t in Ioi 3, g t := by
  have he : (fun t : ℝ ↦ t+2) ⁻¹' Ioi 3 = Ioi 1 := by ext t; simp; constructor <;> intro h <;> linarith
  rw [← he]
  exact (measurePreserving_add_right volume (2:ℝ)).setIntegral_preimage_emb
    (Homeomorph.addRight (2:ℝ)).measurableEmbedding g (Ioi 3)



private lemma shift_le {σ : ℝ} (hs : 0 < σ) {q p : ℝ → ℝ}
    (hp : Measurable p) (hp01 : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hshift : ∀ t, 1 < t → q (t+2) = p t) : mass q σ 3 ≤ mass p σ 1 := by
  unfold mass
  rw [← shift_integral (fun t ↦ q t * weight σ t)]
  apply integral_mono_of_nonneg _ (weighted_int hs zero_lt_one hp hp01) _
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht
    rw [hshift t ht, weight]; exact mul_nonneg (hp01 t).1 (mul_nonneg hs.le (Real.rpow_nonneg (by linarith [show 1 < t from ht]) _))
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht
    rw [hshift t ht]; apply mul_le_mul_of_nonneg_left _ (hp01 t).1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans ht) (by linarith) (by linarith)) hs.le

private lemma prefix_le {σ : ℝ} (hs : 0 < σ) {q : ℝ → ℝ}
    (hm : Measurable q) (hq : ∀ t, q t ∈ Icc (0:ℝ) 1) :
    mass q σ 1 - mass q σ 3 ≤ 1 - (3:ℝ)^(-σ) := by
  unfold mass
  rw [intervalIntegral.integral_Ioi_sub_Ioi (weighted_int hs zero_lt_one hm hq) (by norm_num)]
  have hw := intervalIntegral.integral_Ioi_sub_Ioi (weight_int hs zero_lt_one) (by norm_num : (1:ℝ)≤3)
  rw [weight_mass hs zero_lt_one, weight_mass hs (by norm_num), Real.one_rpow] at hw
  rw [hw]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1:ℝ)≤3)).mpr
      ((weighted_int hs zero_lt_one hm hq).mono_set Ioc_subset_Ioi_self)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1:ℝ)≤3)).mpr
      ((weight_int hs zero_lt_one).mono_set Ioc_subset_Ioi_self)
  · intro t ht; exact mul_le_of_le_one_left (mul_nonneg hs.le (Real.rpow_nonneg (zero_lt_one.trans_le ht.1).le _)) (hq t).2

private lemma squeeze_beta {σ : ℝ} (hs : 0 < σ) :
    |2 * (chi4.LFunction (σ:ℂ)).re - 1| ≤ 1 - (3:ℝ)^(-σ) := by
  let p (t : ℝ) := 1 - tile t
  have hp : Measurable p := measurable_const.sub tile_meas
  have hp01 (t : ℝ) : p t ∈ Icc (0:ℝ) 1 := by dsimp [p]; constructor <;> linarith [(tile_mem t).1, (tile_mem t).2]
  have hq := shift_le hs hp hp01 (q := tile) (fun t ht ↦ tile_shift (zero_lt_one.trans ht).le)
  have hp' := shift_le hs tile_meas tile_mem (q := p) (fun t ht ↦ by dsimp [p]; rw [tile_shift (zero_lt_one.trans ht).le]; ring)
  have htotal : mass p σ 1 = 1 - mass tile σ 1 := by
    unfold mass; dsimp [p]; simp_rw [sub_mul, one_mul]
    rw [integral_sub (weight_int hs zero_lt_one) (weighted_int hs zero_lt_one tile_meas tile_mem),
      weight_mass hs zero_lt_one, Real.one_rpow]
  rw [beta_eq_mass hs, Complex.ofReal_re, abs_le]
  constructor <;> linarith only [hq, hp', htotal, prefix_le hs hp hp01, prefix_le hs tile_meas tile_mem]


theorem beta_at_zero : chi4.LFunction 0 = 1/2 := by
  have hcont : Continuous (fun σ : ℝ ↦ chi4.LFunction (σ:ℂ)) :=
    (DirichletCharacter.differentiable_LFunction chi4_ne_one).continuous.comp Complex.continuous_ofReal
  have hlim : |2*(chi4.LFunction (0:ℂ)).re-1| ≤ 1-(3:ℝ)^(-(0:ℝ)) := by
    apply le_of_tendsto_of_tendsto (f := fun σ : ℝ ↦ |2*(chi4.LFunction (σ:ℂ)).re-1|)
      (g := fun σ : ℝ ↦ 1-(3:ℝ)^(-σ)) (b := 𝓝[>] (0:ℝ))
    · have hc : Continuous (fun σ : ℝ ↦ |2*(chi4.LFunction (σ:ℂ)).re-1|) :=
        ((continuous_const.mul (Complex.continuous_re.comp hcont)).sub continuous_const).abs
      simpa only [Complex.ofReal_zero] using hc.continuousAt.continuousWithinAt.tendsto (s := Ioi (0:ℝ)) (x := 0)
    · exact (show Continuous (fun σ : ℝ ↦ 1-(3:ℝ)^(-σ)) by fun_prop).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with σ hσ using squeeze_beta hσ
  have him : (chi4.LFunction 0).im = 0 := by
    have hci : Continuous (fun σ : ℝ ↦ (chi4.LFunction (σ:ℂ)).im) := Complex.continuous_im.comp hcont
    have h1 : Tendsto (fun σ : ℝ ↦ (chi4.LFunction (σ:ℂ)).im) (𝓝[>] 0) (𝓝 (chi4.LFunction 0).im) :=
      by simpa only [Complex.ofReal_zero] using hci.continuousAt.continuousWithinAt.tendsto (s := Ioi (0:ℝ)) (x := (0:ℝ))
    apply tendsto_nhds_unique h1 (tendsto_const_nhds.congr' _)
    filter_upwards [self_mem_nhdsWithin] with σ hσ; rw [beta_eq_mass hσ, Complex.ofReal_im]
  norm_num at hlim
  apply Complex.ext <;> norm_num [him]; linarith

private lemma full_tile_interval {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c)
    (htile : ∀ t ∈ Ioo b c, tile t = 1) :
    mass tile 2 b - mass tile 2 c = b^(-(2:ℝ)) - c^(-(2:ℝ)) := by
  unfold mass
  rw [intervalIntegral.integral_Ioi_sub_Ioi (weighted_int (by norm_num) hb tile_meas tile_mem) hbc,
    ← weight_mass (by norm_num : (0:ℝ)<2) hb, ← weight_mass (by norm_num : (0:ℝ)<2) (hb.trans_le hbc),
    intervalIntegral.integral_Ioi_sub_Ioi (weight_int (by norm_num) hb) hbc,
    intervalIntegral.integral_of_le hbc, intervalIntegral.integral_of_le hbc,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by rw [htile t ht, one_mul])


theorem beta_at_two_gt : (8/9 : ℝ) < (chi4.LFunction 2).re := by
  have hon {b c : ℕ} {t : ℝ} (ht : t ∈ Ioo (b:ℝ) (c:ℝ)) : b ≤ ⌊t⌋₊ ∧ ⌊t⌋₊ < c := by
    have ht0 := (Nat.cast_nonneg b).trans ht.1.le
    exact ⟨(Nat.le_floor_iff ht0).2 ht.1.le, (Nat.floor_lt ht0).2 ht.2⟩
  have first := full_tile_interval (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤3) (fun t ht ↦ by
    have hh := hon (b:=1) (c:=3) ht; unfold tile; rw [ite_eq_left (by omega)])
  have second := full_tile_interval (by norm_num : (0:ℝ)<5) (by norm_num : (5:ℝ)≤7) (fun t ht ↦ by
    have hh := hon (b:=5) (c:=7) ht; unfold tile; rw [ite_eq_left (by omega)])
  have hpos {b : ℝ} (hb : 0 < b) : 0 ≤ᵐ[volume.restrict (Ioi b)] fun t ↦ tile t * weight 2 t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=b))] with t ht
    exact mul_nonneg (tile_mem t).1 (mul_nonneg (by norm_num) (Real.rpow_nonneg (hb.trans ht).le _))
  have h37 : mass tile 2 5 ≤ mass tile 2 3 := setIntegral_mono_set
    (weighted_int (by norm_num) (by norm_num) tile_meas tile_mem) (hpos (by norm_num))
    (.of_forall (Ioi_subset_Ioi (by norm_num : (3:ℝ)≤5)))
  have h7 : 0 ≤ mass tile 2 7 := integral_nonneg_of_ae (hpos (by norm_num))
  norm_num [Real.rpow_neg, Real.rpow_two] at first second
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, beta_eq_mass (by norm_num), Complex.ofReal_re]
  linarith


theorem integral_neg_logDeriv_beta :
    (∫ u in (0:ℝ)..2, -(logDeriv chi4.LFunction (u:ℂ)).re) =
      Real.log ((chi4.LFunction 0).re / (chi4.LFunction 2).re) := by
  let B (u : ℝ) := (chi4.LFunction (u:ℂ)).re
  have bp (u : ℝ) (hu : u ∈ Icc (0:ℝ) 2) : 0 < B u := by
    rcases hu.1.eq_or_lt with he | he
    · subst u; norm_num [B, beta_at_zero]
    · exact beta_re_pos_of_real_pos he
  have br (u : ℝ) (hu : u ∈ Icc (0:ℝ) 2) : chi4.LFunction (u:ℂ) = (B u : ℂ) := by
    rcases hu.1.eq_or_lt with he | he
    · subst u; norm_num [B, beta_at_zero]
    · dsimp [B]; rw [beta_eq_mass he, Complex.ofReal_re]
  have hβ := DirichletCharacter.differentiable_LFunction chi4_ne_one
  have hn (u : ℝ) (hu : u ∈ Icc (0:ℝ) 2) : chi4.LFunction (u:ℂ) ≠ 0 := by
    rw [br u hu]; exact Complex.ofReal_ne_zero.mpr (bp u hu).ne'
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 2) : HasDerivAt (fun v ↦ -Real.log (B v))
      (-(logDeriv chi4.LFunction (u:ℂ)).re) u := by
    have hB : HasDerivAt B (deriv chi4.LFunction (u:ℂ)).re u := (hβ _).hasDerivAt.real_of_complex
    rw [logDeriv_apply, br u hu, Complex.div_ofReal_re]
    exact (hB.log (bp u hu).ne').neg
  have hc : ContinuousOn (fun u : ℝ ↦ -(logDeriv chi4.LFunction (u:ℂ)).re) (Icc (0:ℝ) 2) := by
    intro u hu
    have hv := (((analyticAt_beta (u:ℂ)).deriv.div (analyticAt_beta (u:ℂ)) (hn u hu)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)
    exact (Complex.continuous_re.continuousAt.comp hv).neg.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤2)] using hd)
    (hc.intervalIntegrable_of_Icc (by norm_num))
  have h0 := bp 0 ⟨le_rfl,by norm_num⟩
  have h2 := bp 2 ⟨by norm_num,le_rfl⟩
  rw [Real.log_div (by simpa [B] using h0.ne') (by simpa [B] using h2.ne')]
  simpa [B, sub_eq_add_neg, add_comm] using he


theorem integral_neg_logDeriv_beta_lt :
    (∫ u in (0:ℝ)..2, -(logDeriv chi4.LFunction (u:ℂ)).re) < -(1/2:ℝ) := by
  rw [integral_neg_logDeriv_beta, beta_at_zero]
  have h2 := beta_at_two_gt
  have hr : 0 < (chi4.LFunction 2).re := by linarith
  norm_num only [Complex.div_ofNat_re, Complex.one_re]
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  rw [Real.exp_neg, Real.exp_half]
  have hsq := Real.sq_sqrt (Real.exp_pos 1).le
  have hroot : Real.sqrt (Real.exp 1) < 16/9 := by nlinarith [Real.exp_one_lt_d9]
  have hp := Real.sqrt_pos_of_pos (Real.exp_pos 1)
  rw [← one_div, div_lt_div_iff₀ hr hp]; nlinarith

end Fujii.EffectiveMangoldt
