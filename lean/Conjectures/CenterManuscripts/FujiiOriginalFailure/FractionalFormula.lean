import Conjectures.CenterManuscripts.FujiiOriginalFailure.IntegratedShift
import Conjectures.CenterManuscripts.FujiiOriginalFailure.PrimeSquareAbel

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Fujii


def spectralProfile (a r σ y : ℝ) : ℂ :=
  -mellinSymbol a r (σ : ℂ) / 2 - zeroWave a r σ y


theorem spectralProfile_deriv_sigma (hRH : RH4) {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hσ : σ ∈ Ioo (5/16) (11/16)) (y : ℝ) :
    deriv (fun x : ℝ ↦ spectralProfile a r x y) σ =
      -deriv (mellinSymbol a r) (σ : ℂ) / 2 - deriv (fun x : ℝ ↦ zeroWave a r x y) σ := by
  have hm : HasDerivAt (fun x : ℝ ↦ mellinSymbol a r (x : ℂ))
      (deriv (mellinSymbol a r) (σ : ℂ)) σ := by
    simpa [vertical, iteratedDeriv_succ] using
      hasDerivAt_mellinSymbol_horizontal ha (lt_trans (by norm_num) hσ.1) r 0 0
  have hw := hasDerivAt_zeroWave_sigma hRH ha hr hσ y
  rw [hw.deriv]
  exact ((hm.neg.div_const 2).sub hw).deriv

private lemma normalized_exponential_tail :
    ∀ᶠ y : ℝ in atTop, y * Real.exp (-y/16) ≤ 4096 / y^2 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (tendsto_id.atTop_div_const (by norm_num : 0 < (16:ℝ)))
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ) < 1), eventually_gt_atTop (0:ℝ)] with y h hy
  change (y/16)^3 * Real.exp (-(y/16)) < 1 at h
  rw [neg_div, le_div_iff₀ (pow_pos hy 2)]
  linarith only [h]

private lemma normalized_remainder_le {z : ℂ} {C b y : ℝ} (hC : 0 ≤ C) (hy : 0 < y)
    (hb : b ≤ 7/16) (hz : ‖z‖ ≤ C * Real.exp (b*y))
    (ht : y * Real.exp (-y/16) ≤ 4096 / y^2) :
    ‖((y * Real.exp (-y/2) : ℝ) : ℂ) * z‖ ≤ (4096*C) / y^2 := by
  have hscale : 0 ≤ y * Real.exp (-y/2) := mul_nonneg hy.le (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale]
  calc
    _ ≤ (y * Real.exp (-y/2)) * (C * Real.exp (b*y)) := mul_le_mul_of_nonneg_left hz hscale
    _ ≤ (y * Real.exp (-y/2)) * (C * Real.exp ((7/16)*y)) := by
      gcongr
    _ = C * (y * Real.exp (-y/16)) := by
      rw [show -y/16 = -y/2 + (7/16)*y by ring, Real.exp_add]; ring
    _ ≤ C * (4096 / y^2) := mul_le_mul_of_nonneg_left ht hC
    _ = _ := by ring

private lemma normalized_square_eq (a r y : ℝ) :
    PrimeSquareAbel.normalizedOddPrimeSquares a r y = ((y * Real.exp (-y/2) : ℝ) : ℂ) *
      (PrimeSquareAbel.oddPrimeSquareSum (inverseKernel a r) (Real.exp y) / 2) := by
  rw [PrimeSquareAbel.normalizedOddPrimeSquares, Complex.real_smul,
    neg_div, Real.exp_neg]
  push_cast
  rw [div_mul_eq_div_div]
  ring

private lemma collect_terms (n J R W Q P H S U : ℂ) (hJ : J = S+U+H) (hP : P = n*U) :
    n*S - (W-Q) = (n*(J-R) + (n*R-W) - (P-Q)) - n*H := by rw [hJ,hP]; ring

set_option maxHeartbeats 800000 in

theorem fractionalFormula_uniform_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) : ∃ C > 0, ∀ᶠ y : ℝ in atTop,
    ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
    ‖((y * Real.exp (-y/2) : ℝ) : ℂ) * fractionalRace a r (Real.exp y) -
      (spectralProfile a r (1/2) y - deriv (fun σ : ℝ ↦ spectralProfile a r σ y) (1/2) / (y : ℂ))‖ ≤ C / y^2 := by
  obtain ⟨A,hA,hshift⟩ := integratedShift_uniform_box (a₁:=a₁) (r₁:=r₁) hRH ha₀ hr₀
  obtain ⟨D,hD,hpowers⟩ := higherDegreeSum_uniform_box (a₁:=a₁) (r₁:=r₁) ha₀ hr₀
  obtain ⟨Z,hZ,hzeros⟩ := shiftedResidues_laplace_box (a₁:=a₁) (r₁:=r₁) hRH ha₀ hr₀
  obtain ⟨P,hP,hsquares⟩ := PrimeSquareAbel.oddPrimeSquares_uniform_box (a₁:=a₁) (r₁:=r₁) ha₀ hr₀
  refine ⟨4096*A + Z + P + 4096*D, by positivity, ?_⟩
  filter_upwards [hsquares, normalized_exponential_tail, eventually_gt_atTop (0:ℝ)] with y hs ht hy
  intro a ha r hr
  have ha' := ha₀.trans_le ha.1
  have hr' := hr₀.trans_le hr.1
  let n : ℂ := (y * Real.exp (-y/2) : ℝ)
  let J : ℂ := ∫ u in Ioi 0, VerticalIntegral' (shiftedIntegrand a r u y) 2
  let R : ℂ := ∫ u in (0:ℝ)..(1/8), ∑' ρ, shiftedResidue a r u y ρ
  let W : ℂ := -zeroWave a r (1/2) y + deriv (fun σ : ℝ ↦ zeroWave a r σ y) (1/2) / (y : ℂ)
  let Q : ℂ := mellinSymbol a r (1/2) / 2 - deriv (mellinSymbol a r) (1/2) / (2*(y : ℂ))
  let P₂ := PrimeSquareAbel.normalizedOddPrimeSquares a r y
  let D₃ := higherDegreeSum a r y
  have h1 : ‖n*(J-R)‖ ≤ (4096*A)/y^2 := normalized_remainder_le hA hy le_rfl (hshift a ha r hr y hy.le) ht
  have h2 : ‖n*R-W‖ ≤ Z/y^2 := hzeros a ha r hr y hy
  have h3 : ‖P₂-Q‖ ≤ P/y^2 := (hs a ha r hr).2
  have h4 : ‖n*D₃‖ ≤ (4096*D)/y^2 := normalized_remainder_le hD hy (by norm_num) (hpowers a ha r hr y) ht
  have hj : J = (fractionalRace a r (Real.exp y) : ℂ) +
      PrimeSquareAbel.oddPrimeSquareSum (inverseKernel a r) (Real.exp y) / 2 + D₃ :=
    fractionalPrimePower_decomposition ha' hr' y
  have hform : spectralProfile a r (1/2) y - deriv (fun σ : ℝ ↦ spectralProfile a r σ y) (1/2) / (y : ℂ) = W-Q := by
    rw [spectralProfile_deriv_sigma hRH ha' hr' (by constructor <;> norm_num)]
    dsimp only [spectralProfile,W,Q]
    push_cast
    rw [div_mul_eq_div_div]
    ring
  change ‖n * (fractionalRace a r (Real.exp y) : ℂ) - _‖ ≤ _
  rw [hform, collect_terms n J R W Q P₂ D₃ _ _ hj (normalized_square_eq a r y)]
  calc
    _ ≤ (‖n*(J-R)‖ + ‖n*R-W‖ + ‖P₂-Q‖) + ‖n*D₃‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (4096*A)/y^2 + Z/y^2 + P/y^2 + (4096*D)/y^2 := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by ring



theorem fractionalFormula_uniform_compact (hRH : RH4) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hpos : S ⊆ Ioi 0 ×ˢ Ioi 0) : ∃ C > 0, ∃ Y : ℝ, ∀ y ≥ Y, ∀ q ∈ S,
    ‖((y * Real.exp (-y/2) : ℝ) : ℂ) * fractionalRace q.1 q.2 (Real.exp y) -
      (spectralProfile q.1 q.2 (1/2) y - deriv (fun σ : ℝ ↦ spectralProfile q.1 q.2 σ y) (1/2) / (y : ℂ))‖ ≤ C / y^2 := by
  rcases S.eq_empty_or_nonempty with he | hne
  · subst S; exact ⟨1,one_pos,1,by simp⟩
  obtain ⟨al,hal,hminA⟩ := hS.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨au,_,hmaxA⟩ := hS.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨rl,hrl,hminR⟩ := hS.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨ru,_,hmaxR⟩ := hS.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨C,hC,hbox⟩ := fractionalFormula_uniform_box (a₁:=au.1) (r₁:=ru.2) hRH (hpos hal).1 (hpos hrl).2
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hbox
  exact ⟨C,hC,Y,fun y hy q hq ↦ hY y hy q.1 ⟨hminA hq,hmaxA hq⟩ q.2 ⟨hminR hq,hmaxR hq⟩⟩

end Fujii
