import Conjectures.CenterManuscripts.FujiiCriticalExponent.Multiplier
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Profile
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFive

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: ExponentialEndpointAssembly, new maximal zero argument
-/

open Set
namespace Fujii
open EffectiveAssembly

private theorem normalized_bdd (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    BddAbove (range (normalizedRaceValue a 1)) := by
  have hf := continuous_phaseProfile_at_params hRH ha one_pos
  apply (isCompact_betaOrbitClosure.bddAbove_image hf.continuousOn).mono
  rintro _ ⟨y,rfl⟩
  exact ⟨betaPhaseOrbit y, subset_closure (mem_range_self y), phaseProfile_orbit a 1 y⟩

private theorem peak_pos_iff (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    0 < normalizedRaceSup a 1 ↔ ∃ y, 0 < spectralRaceValue a 1 y := by
  have hd : 0 < (mellinSymbol a 1 (1/2)).re := by
    simpa using symbol_axis_re_pos ha (show (0:ℝ) < 1/2 by norm_num) 1
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hn y)) hd.le
  · rintro ⟨y,hy⟩
    exact lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hy) hd)
      (le_csSup (normalized_bdd hRH ha) (mem_range_self y))

theorem normalizedRaceValue_one_eq_oscillation (hRH : RH4) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    normalizedRaceValue a 1 y = (oscillation a y - squareMean a) / squareMean a := by
  have hw : oscillation a y = -(zeroWave a 1 (1 / 2) y).re := by
    unfold EffectiveAssembly.oscillation zeroWave
    congr 2
    apply tsum_congr
    intro ρ
    have hρ : vertical (1 / 2) ρ.val.im = ρ.val :=
      Complex.ext (by rw [vertical_re, re_stripZero hRH]) (by simp)
    rw [hρ, mellinSymbol_one ha ρ.property.1]
  have hbias : squareMean a = (mellinSymbol a 1 (1 / 2)).re / 2 := by
    have haxis := symbol_axis_re ha (by norm_num : (0 : ℝ) < 1 / 2) 1
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Real.rpow_one] at haxis
    rw [squareMean_eq_gamma_div ha, haxis]
    simp only [div_div, mul_comm a 2]
  rw [normalizedRaceValue, spectralRaceValue, hw, hbias]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re]
  field_simp [(show 0 < (mellinSymbol a 1 (1/2)).re by simpa using symbol_axis_re_pos ha (show (0:ℝ) < 1/2 by norm_num) 1).ne']
  ring

theorem normalizedRaceSup_one_eq_zero_iff_isLUB_oscillation (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    normalizedRaceSup a 1 = 0 ↔ IsLUB (range (oscillation a)) (squareMean a) := by
  have hm : 0 < squareMean a :=
    Real.Gamma_pos_of_pos (show 0 < 1 + 1 / (2 * a) by positivity)
  let e : ℝ ≃o ℝ := (OrderIso.mulRight₀ (squareMean a) hm).trans (OrderIso.addRight (squareMean a))
  have hmap : e ∘ normalizedRaceValue a 1 = oscillation a := by
    funext y
    change normalizedRaceValue a 1 y * squareMean a + squareMean a = oscillation a y
    rw [normalizedRaceValue_one_eq_oscillation hRH ha, div_mul_cancel₀ _ hm.ne', sub_add_cancel]
  have hzero : e 0 = squareMean a := by
    change 0 * squareMean a + squareMean a = _
    simp
  have hb : BddAbove (range (normalizedRaceValue a 1)) := by
    exact normalized_bdd hRH ha
  have hsup : IsLUB (range (normalizedRaceValue a 1)) (normalizedRaceSup a 1) :=
    isLUB_csSup (range_nonempty _) hb
  calc
    normalizedRaceSup a 1 = 0 ↔ IsLUB (range (normalizedRaceValue a 1)) 0 :=
      ⟨fun h ↦ h ▸ hsup, fun h ↦ hsup.unique h⟩
    _ ↔ IsLUB (e '' range (normalizedRaceValue a 1)) (e 0) := e.isLUB_image'.symm
    _ ↔ IsLUB (range (oscillation a)) (squareMean a) := by rw [← range_comp, hmap, hzero]

private theorem peak45 (hRH : RH4) : 0 < normalizedRaceSup 45 1 := by
  have ha : (0:ℝ) < 45 := by norm_num
  have hm : 0 < squareMean 45 := Real.Gamma_pos_of_pos (by norm_num)
  apply lt_of_lt_of_le _ (le_csSup (normalized_bdd hRH ha)
    (mem_range_self (Real.log SharpnessFortyFive.X)))
  rw [normalizedRaceValue_one_eq_oscillation hRH ha]
  exact div_pos (sub_pos.mpr (SharpnessFortyFive.positive_spectral_witness hRH)) hm

theorem crossing (hRH : RH4) :
    ∃ b ∈ Ioo (10 : ℝ) 45, IsLUB (range (oscillation b)) (squareMean b) ∧
      ∀ a > b, 0 < sSup (range (spectralRaceValue a 1)) := by
  let f (a : ℝ) := normalizedRaceSup a 1
  have hc : ContinuousOn f (Icc 10 45) :=
    (continuousOn_normalizedRaceSup hRH).comp
      (f := fun a : ℝ ↦ (a, (1:ℝ))) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 10) hx.1, show (0 : ℝ) < 1 from one_pos⟩)
  have hn : f 10 < 0 := normalizedRaceSup_ten_neg hRH
  have hp : 0 < f 45 := peak45 hRH
  let K := Icc (10 : ℝ) 45 ∩ f ⁻¹' {0}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hroot {a : ℝ} (ha : a ∈ Icc (10 : ℝ) 45) (hnon : f a ≤ 0) :
      ∃ c ∈ K, a ≤ c := by
    obtain ⟨c,hc',hz⟩ := intermediate_value_Icc ha.2 (hc.mono (Icc_subset_Icc_left ha.1))
      (show (0:ℝ) ∈ Icc (f a) (f 45) from ⟨hnon,hp.le⟩)
    exact ⟨c,⟨⟨ha.1.trans hc'.1,hc'.2⟩,hz⟩,hc'.1⟩
  obtain ⟨c,hc',_⟩ := hroot (left_mem_Icc.mpr (by norm_num)) hn.le
  let b := sSup K
  have hm : b ∈ K := hk.sSup_mem ⟨c,hc'⟩
  have hz : f b = 0 := hm.2
  have h10 : 10 < b := lt_of_le_of_ne hm.1.1 fun h ↦ hn.ne (h.symm ▸ hz)
  have h45 : b < 45 := lt_of_le_of_ne hm.1.2 fun h ↦ hp.ne' (h ▸ hz)
  have hb : 0 < b := lt_trans (by norm_num) h10
  refine ⟨b,⟨h10,h45⟩,(normalizedRaceSup_one_eq_zero_iff_isLUB_oscillation hRH hb).mp hz,?_⟩
  intro a hba
  have ha := hb.trans hba
  have hv : ∃ y, 0 < spectralRaceValue a 1 y := by
    rcases le_or_gt a 45 with h | h
    · apply (peak_pos_iff hRH ha).mp
      by_contra! hnon
      obtain ⟨z,hz',haz⟩ := hroot ⟨(h10.trans hba).le,h⟩ hnon
      exact hba.not_ge (haz.trans (le_csSup hk.bddAbove hz'))
    · have ht : (0:ℝ) < 45 := by norm_num
      obtain ⟨y,hy⟩ := (peak_pos_iff hRH ht).mp hp
      by_contra! hn'
      exact hy.not_ge (spectrum_descends hRH ht h hn' y)
  obtain ⟨y,hy⟩ := hv
  exact hy.trans_le (le_csSup (spectralRaceValue_bddAbove hRH ha one_pos) (mem_range_self y))

end Fujii
