import Conjectures.CenterManuscripts.FujiiCriticalExponent.Crossing
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Shift
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Prime
import Conjectures.CenterManuscripts.FujiiOriginalFailure.OriginalConjectures

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: CriticalScale, ExponentialSlice, new endpoint and inverse-scale deductions
-/

open Filter Set MeasureTheory
open scoped Topology
namespace Fujii
open EffectiveAssembly

lemma atBot_of_critical_log_bound {S : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ y : ℝ in atTop, y^2 * Real.exp (-y/2) * S (Real.exp y) ≤ -c) : Tendsto S atTop atBot := by
  have hscale : Tendsto (fun y : ℝ ↦ y^2 * Real.exp (-y/2)) atTop (𝓝 0) := by
    have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul 4
    apply (show Tendsto (fun y : ℝ ↦ 4*((y/2)^2 * Real.exp (-(y/2)))) atTop (𝓝 0) by simpa using he).congr
    intro y
    rw [neg_div]; ring
  have hlim : Tendsto (fun y : ℝ ↦ S (Real.exp y)) atTop atBot := by
    apply tendsto_atBot.2
    intro B
    have hB := (hscale.mul_const B).eventually_const_lt (show -c < 0*B by linarith)
    filter_upwards [h,hB,eventually_gt_atTop (0:ℝ)] with y hb hB hy
    apply (mul_le_mul_iff_right₀ (mul_pos (pow_pos hy 2) (Real.exp_pos (-y/2)))).mp
    exact hb.trans hB.le
  apply (hlim.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  change S (Real.exp (Real.log X)) = S X
  rw [Real.exp_log hX]

theorem fractionalRace_one_eq_expRace {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    fractionalRace a 1 X = expRace a X := by
  unfold fractionalRace expRace race
  apply tsum_congr
  intro n
  cases n with
  | zero => simp [primeCoeff]
  | succ n =>
    dsimp only
    have hx : 0 < ((n+1 : ℕ) : ℝ) / X := div_pos (by positivity) hX
    rw [inverseKernel, mellinInv_symbol_one ha one_pos hx, Complex.ofReal_re]

theorem endpoint_race (hRH : RH4) {b : ℝ} (hb : b ∈ Ioo (10:ℝ) 45)
    (hp : IsLUB (range (oscillation b)) (squareMean b)) :
    (∀ X > 0, expRace b X < 0) ∧ Tendsto (expRace b) atTop atBot := by
  have hM (X : ℝ) (hX : (10:ℝ)^6 ≤ X) : MangoldtUpperAt b X := by
    have h1 : 1 < X := lt_of_lt_of_le (by norm_num) hX
    exact EffectiveMangoldt.mangoldtUpperAt_of_shift hRH hb.1.le hb.2.le h1
      (EffectiveMangoldt.effectiveContour_shift hRH hb.1.le hb.2.le (Real.log_pos h1).le)
  obtain ⟨neg,margin⟩ := lemma_two_one_of_inputs hb.1.le hb.2.le hM
    (fun _ hX ↦ EffectiveSquares.squareLowerAt_of_dusart DusartBound.prime_count_minorant hb.1.le hX) hp
  refine ⟨neg,atBot_of_critical_log_bound (c := 0.8) (by norm_num) ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop ((10:ℝ)^6)),
    eventually_gt_atTop (0:ℝ)] with y hx hy
  have h := margin (Real.exp y) hx
  rw [Real.log_exp,Real.sqrt_eq_rpow,← Real.exp_mul, mul_one_div] at h
  have h' := (lt_div_iff₀ (sq_pos_of_pos hy)).mp h
  rw [neg_div,Real.exp_neg]
  field_simp
  linarith only [h']

private theorem sign_down {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hn : ∀ X > 0, expRace b X < 0) (X : ℝ) (hX : 0 < X) : expRace a X < 0 := by
  obtain ⟨P,hP⟩ := exists_expRace_stable_translation ha hab
  let f (z : ℝ) := expRace b (X * Real.exp z)
  have hf (z : ℝ) : f z < 0 := hn _ (mul_pos hX (Real.exp_pos z))
  have hi : Integrable f (P : Measure ℝ) := (hP X hX).1
  have hs : Function.support (-f) = univ := eq_univ_of_forall fun z ↦ neg_ne_zero.mpr (hf z).ne
  have hp : 0 < ∫ z, (-f) z ∂(P : Measure ℝ) :=
    (integral_pos_iff_support_of_nonneg (f := -f) (fun z ↦ (neg_pos.mpr (hf z)).le) hi.neg).2
      (by simp [hs])
  rw [(hP X hX).2]
  simpa only [Pi.neg_apply,integral_neg,neg_pos,f] using hp

private theorem inverse_windows (hRH : RH4) {a : ℝ} (ha : 0 < a)
    (hp : 0 < sSup (range (spectralRaceValue a 1))) (M δ : ℝ) (hδ : 0 < δ) :
    (∃ x ∈ Ioo 0 δ, M < expRace a (1/x)) ∧ ∃ y ∈ Ioo 0 δ, expRace a (1/y) < -M := by
  obtain ⟨⟨X,hX,hu⟩,⟨Y,hY,hl⟩⟩ :=
    fractionalRace_unbounded_both_of_sup_pos hRH ha one_pos hp (1/δ) M
  have hx := (one_div_pos.mpr hδ).trans hX
  have hy := (one_div_pos.mpr hδ).trans hY
  rw [fractionalRace_one_eq_expRace ha hx] at hu
  rw [fractionalRace_one_eq_expRace ha hy] at hl
  refine ⟨⟨1/X,⟨one_div_pos.mpr hx,(one_div_lt hx hδ).mpr hX⟩,?_⟩,
    ⟨1/Y,⟨one_div_pos.mpr hy,(one_div_lt hy hδ).mpr hY⟩,?_⟩⟩
  · rwa [one_div_one_div]
  · rwa [one_div_one_div]

theorem critical_inverse (hRH : RH4) :
    ∃ b : ℝ, 0 < b ∧ b < 45 ∧ ∀ a : ℝ, 0 < a →
      (Tendsto (fun x ↦ expRace a (1/x)) (𝓝[>] 0) atBot ↔ a ≤ b) ∧
      (a ≤ b → ∀ x : ℝ, 0 < x → expRace a (1/x) < 0) ∧
      (b < a → ∀ M δ : ℝ, 0 < δ →
        (∃ x ∈ Ioo 0 δ, M < expRace a (1/x)) ∧ ∃ y ∈ Ioo 0 δ, expRace a (1/y) < -M) := by
  obtain ⟨b,hb,hub,hpos⟩ := crossing hRH
  obtain ⟨hs,ht⟩ := endpoint_race hRH hb hub
  refine ⟨b,lt_trans (by norm_num) hb.1,hb.2,?_⟩
  intro a ha
  refine ⟨tendsto_inverseScale_iff.trans ⟨?_,?_⟩,?_,fun h ↦ inverse_windows hRH ha (hpos a h)⟩
  · intro h
    by_contra! hba
    obtain ⟨R,hR⟩ := eventually_atTop.1 (tendsto_atBot.1 h 0)
    obtain ⟨⟨X,hX,hgt⟩,_⟩ := fractionalRace_unbounded_both_of_sup_pos hRH ha one_pos
      (hpos a hba) (max R 0) 0
    rw [fractionalRace_one_eq_expRace ha ((le_max_right _ _).trans_lt hX)] at hgt
    exact hgt.not_ge (hR X ((le_max_left _ _).trans hX.le))
  · intro hab
    rcases hab.eq_or_lt with rfl | h
    · exact ht
    exact expRace_tendsto_atBot_of_stable ha h ht
  · intro hab x hx
    rcases hab.eq_or_lt with rfl | h
    · exact hs _ (one_div_pos.mpr hx)
    exact sign_down ha h hs _ (one_div_pos.mpr hx)

theorem original_scale (a x : ℝ) :
    (∑' p : ℕ, (if p.Prime ∧ 2 < p then ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) else 0)
      * Real.exp (-(((p : ℝ)*x)^a))) = expRace a (1/x) := by
  unfold expRace race expKernel primeCoeff
  apply tsum_congr
  intro p
  rw [div_div_eq_mul_div, div_one]

end Fujii
