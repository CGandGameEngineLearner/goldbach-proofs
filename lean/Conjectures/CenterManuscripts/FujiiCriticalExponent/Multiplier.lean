import Conjectures.CenterManuscripts.FujiiOriginalFailure.SpectralConsequences
import Conjectures.CenterManuscripts.FujiiOriginalFailure.LandauConverseStable

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: RaceMultiplierLaw, new direct spectral average
-/

noncomputable section
open Complex MeasureTheory ProbabilityTheory Set
namespace Fujii

private lemma wave_as_characters (a d y : ℝ) :
    zeroWave a 1 d y = ∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) *
      mellinSymbol a 1 (vertical d ρ.val.im) * raceCharacter ρ.val.im y := by
  unfold zeroWave
  apply tsum_congr
  intro ρ
  rw [raceCharacter, mul_assoc I, mul_comm I]

private lemma wave_mean (hRH : RH4) {a b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (P : ProbabilityMeasure ℝ)
    (hp : ∀ t : ℝ, charFun (P : Measure ℝ) t = raceSymbolMultiplier b 1 a 1 d t)
    (y : ℝ) :
    Integrable (fun z ↦ zeroWave b 1 d (y+z)) (P : Measure ℝ) ∧
    (∫ z, zeroWave b 1 d (y+z) ∂(P : Measure ℝ)) =
      (mellinSymbol b 1 d / mellinSymbol a 1 d) * zeroWave a 1 d y := by
  let F (ρ : StripZero) (z : ℝ) := (zeroMultiplicity ρ : ℂ) *
    mellinSymbol b 1 (vertical d ρ.val.im) * raceCharacter ρ.val.im (y+z)
  let B (ρ : StripZero) := (zeroMultiplicity ρ : ℝ)*‖mellinSymbol b 1 (vertical d ρ.val.im)‖
  have hn (ρ : StripZero) (z : ℝ) : ‖F ρ z‖ = B ρ := by simp [F,B]
  have hs : Summable B := betaZero_symbol_norm_summable hRH hb one_pos hd
  have hi (ρ : StripZero) : Integrable (F ρ) (P : Measure ℝ) := by
    have hc : Continuous (F ρ) := by unfold F raceCharacter; fun_prop
    exact (integrable_const (B ρ)).mono' hc.aestronglyMeasurable (.of_forall fun z ↦ (hn ρ z).le)
  constructor
  · have hc : Continuous (fun z ↦ zeroWave b 1 d (y+z)) :=
      (continuous_zeroWave hRH hb one_pos hd).comp (continuous_const.add continuous_id)
    apply (integrable_const (∑' ρ, B ρ)).mono' hc.aestronglyMeasurable
    refine .of_forall fun z ↦ ?_
    rw [wave_as_characters]
    change ‖∑' ρ, F ρ z‖ ≤ _
    have heq : (fun ρ ↦ ‖F ρ z‖) = B := funext fun ρ ↦ hn ρ z
    exact (norm_tsum_le_tsum_norm (heq.symm ▸ hs : Summable (fun ρ ↦ ‖F ρ z‖))).trans_eq
      (tsum_congr fun ρ ↦ hn ρ z)
  · have hsum : Summable fun ρ ↦ ∫ z, ‖F ρ z‖ ∂(P : Measure ℝ) := by
      simp_rw [hn]
      simpa using hs
    simp_rw [wave_as_characters]
    change (∫ z, ∑' ρ, F ρ z ∂(P : Measure ℝ)) = _
    rw [← integral_tsum_of_summable_integral_norm hi hsum, ← tsum_mul_left]
    apply tsum_congr
    intro ρ
    simp only [F, raceCharacter_add, ← mul_assoc, integral_const_mul]
    have he : (∫ z, raceCharacter ρ.val.im z ∂(P : Measure ℝ)) =
        raceSymbolMultiplier b 1 a 1 d ρ.val.im := by
      rw [← hp,charFun_apply_real]
      rfl
    rw [he,raceSymbolMultiplier]
    field_simp [mellinSymbol_ne_zero]

theorem spectrum_descends (hRH : RH4) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hn : ∀ y, spectralRaceValue b 1 y ≤ 0) (y : ℝ) : spectralRaceValue a 1 y ≤ 0 := by
  have hb := ha.trans hab
  have hd : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨P,hP⟩ := exists_raceSymbolMultiplier_law (r₁ := 1) (r₂ := 1) hb ha hd
    (fun v hv ↦ (levyDensityDiff_pos_of_a_lt ha hab one_pos hv _).le)
  obtain ⟨hi,he⟩ := wave_mean hRH hb hd P hP y
  let A := (mellinSymbol a 1 (1/2)).re
  let B := (mellinSymbol b 1 (1/2)).re
  have hA : 0 < A := by simpa [A] using symbol_axis_re_pos ha hd 1
  have hB : 0 < B := by simpa [B] using symbol_axis_re_pos hb hd 1
  have ar {c : ℝ} (hc : 0 < c) :
      ((mellinSymbol c 1 (1/2)).re : ℂ) = mellinSymbol c 1 ((1/2:ℝ):ℂ) := by
    have h : ((mellinSymbol c 1 ((1/2:ℝ):ℂ)).re : ℂ) = mellinSymbol c 1 ((1/2:ℝ):ℂ) := by
      rw [mellinSymbol_real hc hd]
      simp
    simpa using h
  have ha' : (A:ℂ) = mellinSymbol a 1 ((1/2:ℝ):ℂ) := ar ha
  have hb' : (B:ℂ) = mellinSymbol b 1 ((1/2:ℝ):ℂ) := ar hb
  rw [← ha',← hb',← Complex.ofReal_div] at he
  have hlow : -B/2 ≤ (∫ z, zeroWave b 1 (1/2) (y+z) ∂(P : Measure ℝ)).re := by
    change -B/2 ≤ Complex.reCLM _
    rw [← Complex.reCLM.integral_comp_comm hi]
    have hmono := integral_mono (integrable_const (-B/2)) (Complex.reCLM.integrable_comp hi)
      (fun z ↦ show -B/2 ≤ (zeroWave b 1 (1/2) (y+z)).re by
        simpa only [B,spectralRaceValue,Complex.sub_re,Complex.div_ofNat_re,Complex.neg_re,
          sub_nonpos] using hn (y+z))
    simpa using hmono
  rw [he,Complex.re_ofReal_mul] at hlow
  simp only [spectralRaceValue,Complex.sub_re,Complex.div_ofNat_re,Complex.neg_re,sub_nonpos]
  change -A/2 ≤ _
  apply (mul_le_mul_iff_right₀ (div_pos hB hA)).mp
  rw [show B/A * (-A/2) = -B/2 by field_simp]
  exact hlow

end Fujii
