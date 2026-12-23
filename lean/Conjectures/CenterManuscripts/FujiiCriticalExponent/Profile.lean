import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Order.Compact
import Conjectures.CenterManuscripts.FujiiOriginalFailure.LargeOrder
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Mass
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SpectralConsequences

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: SpectralContinuity, SharpnessTenEuler, SharpnessTenComparison, SharpnessTen
-/

noncomputable section

open Set Filter Complex
open scoped Topology
namespace Fujii

abbrev BetaPhaseSpace := StripZero → Circle

def betaPhaseOrbit (y : ℝ) : BetaPhaseSpace := fun ρ ↦ Circle.exp (ρ.val.im * y)

def betaOrbitClosure : Set BetaPhaseSpace := closure (range betaPhaseOrbit)

lemma isCompact_betaOrbitClosure : IsCompact betaOrbitClosure := isClosed_closure.isCompact

lemma betaOrbitClosure_nonempty : betaOrbitClosure.Nonempty :=
  (range_nonempty betaPhaseOrbit).mono subset_closure

def normalizedRaceValue (a r y : ℝ) : ℝ :=
  2 * spectralRaceValue a r y / (mellinSymbol a r (1/2)).re

def normalizedRaceSup (a r : ℝ) : ℝ := sSup (range (normalizedRaceValue a r))

def phaseWave (a r : ℝ) (u : BetaPhaseSpace) : ℂ :=
  ∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) * mellinSymbol a r (vertical (1/2) ρ.val.im) * (u ρ : ℂ)

def phaseProfile (a r : ℝ) (u : BetaPhaseSpace) : ℝ :=
  2 * (-mellinSymbol a r (1/2) / 2 - phaseWave a r u).re / (mellinSymbol a r (1/2)).re

@[simp] lemma phaseWave_orbit (a r y : ℝ) : phaseWave a r (betaPhaseOrbit y) = zeroWave a r (1/2) y := by
  unfold phaseWave zeroWave
  apply tsum_congr; intro ρ
  rw [betaPhaseOrbit, Circle.coe_exp, Complex.ofReal_mul]
  congr 2; ring

@[simp] lemma phaseProfile_orbit (a r y : ℝ) :
    phaseProfile a r (betaPhaseOrbit y) = normalizedRaceValue a r y := by
  simp only [phaseProfile, normalizedRaceValue, spectralRaceValue, phaseWave_orbit]

lemma continuousAt_mellinSymbol_params {p : ℝ × ℝ} (ha : 0 < p.1) {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt (fun q : ℝ × ℝ ↦ mellinSymbol q.1 q.2 s) p := by
  have hpos : s / (p.1 : ℂ) ∈ rightHalfPlane := by change 0 < (s / (p.1 : ℂ)).re; simpa using div_pos hs ha
  have harg : ContinuousAt (fun q : ℝ × ℝ ↦ s / (q.1 : ℂ)) p := by fun_prop (disch := exact_mod_cast ha.ne')
  have hlog := (continuousOn_logGamma.continuousAt (isOpen_rightHalfPlane.mem_nhds hpos)).comp (f := fun q : ℝ × ℝ ↦ s / (q.1 : ℂ)) harg
  have hloga : ContinuousAt (fun q : ℝ × ℝ ↦ (Real.log q.1 : ℂ)) p := by fun_prop (disch := exact ha.ne')
  have hrc : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p := by fun_prop
  exact (hrc.mul (hlog.sub hloga)).cexp

abbrev PositiveRaceParameters := (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))

set_option maxHeartbeats 1000000 in
lemma continuous_phaseWave (hRH : RH4) :
    Continuous fun x : PositiveRaceParameters × BetaPhaseSpace ↦ phaseWave x.1.val.1 x.1.val.2 x.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := x.1.val.1
  let r := x.1.val.2
  have ha : 0 < a := x.1.property.1
  have hr : 0 < r := x.1.property.2
  have hc : (0 : ℝ) < 1/2 := by norm_num
  have hp : Continuous (fun v : PositiveRaceParameters × BetaPhaseSpace ↦ v.1.val) := continuous_subtype_val.comp continuous_fst
  have hca := (continuous_fst.comp hp).tendsto x
  have hcr := (continuous_snd.comp hp).tendsto x
  obtain ⟨C, hC, hbound⟩ := mellinSymbol_polyBound_box (a₁ := a+1) (r₁ := r+1) (b := 1/2)
    (half_pos ha) (half_pos hr) hc 3
  let term (v : PositiveRaceParameters × BetaPhaseSpace) (ρ : StripZero) := (zeroMultiplicity ρ : ℂ) *
    mellinSymbol v.1.val.1 v.1.val.2 (vertical (1/2) ρ.val.im) * (v.2 ρ : ℂ)
  apply tendsto_tsum_of_dominated_convergence (f := term) (g := term x) ((betaZero_weight_summable hRH).mul_left C)
  · intro ρ
    have hM := (continuousAt_mellinSymbol_params ha (s := vertical (1/2) ρ.val.im) (by simp)).comp (f := fun v : PositiveRaceParameters × BetaPhaseSpace ↦ v.1.val) hp.continuousAt
    have hu : Continuous fun v : PositiveRaceParameters × BetaPhaseSpace ↦ (v.2 ρ : ℂ) :=
      continuous_subtype_val.comp ((continuous_apply ρ).comp continuous_snd)
    exact ((continuousAt_const.mul hM).mul hu.continuousAt).tendsto
  · filter_upwards [hca.eventually_const_lt (show a/2 < a by linarith), hca.eventually_lt_const (show a < a+1 by linarith),
      hcr.eventually_const_lt (show r/2 < r by linarith), hcr.eventually_lt_const (show r < r+1 by linarith)] with v ha₀ ha₁ hr₀ hr₁ ρ
    simp only [term, norm_mul, Complex.norm_natCast, Circle.norm_coe, mul_one]
    exact (mul_le_mul_of_nonneg_left (hbound v.1.val.1 ⟨ha₀.le,ha₁.le⟩ v.1.val.2 ⟨hr₀.le,hr₁.le⟩ _ ⟨le_rfl,le_rfl⟩ ρ.val.im)
      (Nat.cast_nonneg _)).trans_eq (by ring)

private lemma continuous_phaseProfile (hRH : RH4) :
    Continuous fun x : PositiveRaceParameters × BetaPhaseSpace ↦ phaseProfile x.1.val.1 x.1.val.2 x.2 := by
  rw [continuous_iff_continuousAt]; intro x
  have hM := (continuousAt_mellinSymbol_params x.1.property.1 (s := 1/2) (by norm_num)).comp (f := fun v : PositiveRaceParameters × BetaPhaseSpace ↦ v.1.val)
    (continuous_subtype_val.comp (continuous_fst (X := PositiveRaceParameters) (Y := BetaPhaseSpace))).continuousAt
  have hden : 0 < (mellinSymbol x.1.val.1 x.1.val.2 (1/2)).re := by
    simpa using symbol_axis_re_pos x.1.property.1 (σ := 1/2) (by norm_num) x.1.val.2
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    ((hM.neg.div_const 2).sub (continuous_phaseWave hRH).continuousAt))).div
    (Complex.continuous_re.continuousAt.comp hM) hden.ne'

lemma continuous_phaseProfile_at_params (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Continuous (phaseProfile a r) := by
  let p : PositiveRaceParameters := ⟨(a,r),ha,hr⟩
  let embed (u : BetaPhaseSpace) : PositiveRaceParameters × BetaPhaseSpace := (p,u)
  have he : Continuous embed := Continuous.prodMk_right (Y := BetaPhaseSpace) p
  change Continuous ((fun x : PositiveRaceParameters × BetaPhaseSpace ↦
    phaseProfile x.1.val.1 x.1.val.2 x.2) ∘ embed)
  exact (continuous_phaseProfile hRH).comp he

theorem normalizedRaceSup_eq_phaseSup (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    normalizedRaceSup a r = sSup (phaseProfile a r '' betaOrbitClosure) := by
  have hf := continuous_phaseProfile_at_params hRH ha hr
  have hb := isCompact_betaOrbitClosure.bddAbove_image hf.continuousOn
  have hsub : range (normalizedRaceValue a r) ⊆ phaseProfile a r '' betaOrbitClosure := by
    rintro _ ⟨y,rfl⟩
    exact ⟨betaPhaseOrbit y, subset_closure (mem_range_self y), phaseProfile_orbit a r y⟩
  apply le_antisymm (csSup_le_csSup hb (range_nonempty _) hsub)
  apply csSup_le (betaOrbitClosure_nonempty.image _)
  rintro _ ⟨u,hu,rfl⟩
  apply le_on_closure (g := fun _ ↦ normalizedRaceSup a r) _ hf.continuousOn continuousOn_const hu
  rintro _ ⟨y,rfl⟩
  rw [phaseProfile_orbit]
  exact le_csSup (hb.mono hsub) (mem_range_self y)

theorem continuousOn_normalizedRaceSup (hRH : RH4) :
    ContinuousOn (fun q : ℝ × ℝ ↦ normalizedRaceSup q.1 q.2) PositiveRaceParameters := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := isCompact_betaOrbitClosure.continuous_sSup (f := fun (p : PositiveRaceParameters) u ↦ phaseProfile p.val.1 p.val.2 u)
    (continuous_phaseProfile hRH)
  exact h.congr (fun q ↦ (normalizedRaceSup_eq_phaseSup hRH q.property.1 q.property.2).symm)

end Fujii

end

noncomputable section
open Complex Finset
namespace Fujii

theorem gamma_ratio_sq_mul_euler_factors_le_one {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    (‖Complex.Gamma z‖ / Real.Gamma z.re)^2 *
      ∏ j ∈ range n, (1 + (z.im / (z.re + j))^2) ≤ 1 := by
  have hpos (k : ℕ) : 0 < (z + k).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod (k : ℕ) : (‖Complex.Gamma z‖ / Real.Gamma z.re)^2 *
      ∏ j ∈ range k, (1 + (z.im / (z.re + j))^2) =
      (‖Complex.Gamma (z+k)‖ / Real.Gamma (z.re+k))^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < z.re + k := by simpa using hpos k
      have hn : z + k ≠ 0 := fun h => by simpa [h] using hpos k
      have hs := Complex.sq_norm_sub_sq_re (z+k)
      simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero] at hs
      have he : 1 + (z.im / (z.re + k))^2 = (‖z+k‖ / (z.re+k))^2 := by
        field_simp
        linarith only [hs]
      rw [prod_range_succ, ← mul_assoc, ih, he, Nat.cast_succ, Nat.cast_succ,
        ← add_assoc, ← add_assoc, Complex.Gamma_add_one _ hn, Real.Gamma_add_one hp.ne', norm_mul,
        mul_div_mul_comm, mul_pow, mul_comm]
  rw [hprod]
  have hp := Real.Gamma_pos_of_pos (hpos n)
  have hRatio : ‖Complex.Gamma (z+n)‖ / Real.Gamma (z.re+n) ≤ 1 :=
    (div_le_one (by simpa using hp)).mpr (by simpa using norm_Gamma_le_real (hpos n))
  have hnn : 0 ≤ ‖Complex.Gamma (z+n)‖ / Real.Gamma (z.re+n) :=
    div_nonneg (norm_nonneg _) (by simpa using hp.le)
  simpa using pow_le_pow_left₀ hnn hRatio 2

theorem six_euler_factors_ten_lower {x : ℝ} (hx : 0 ≤ x) :
    1 + 0.01379*x + 0.00005037*x^2 ≤
      ∏ j ∈ range 6, (1 + x / (10*((j : ℝ)+1) + 1/2)^2) := by
  norm_num [Finset.prod_range_succ]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem six_euler_quadratic_ten_gt (x : ℝ) :
    (x+1/4)/36 < 1 + 0.01379*x + 0.00005037*x^2 := by
  nlinarith only [sq_nonneg (x - 6294500 / 45333)]

theorem gammaRatio_ten_le (t : ℝ) : gammaRatio 10 (1/2) t ≤ 3 / (1/4 + t^2) := by
  let z := vertical (1/2) t / (10 : ℂ)
  have hre : z.re = (1/2 : ℝ)/10 := by norm_num [z, vertical, Complex.div_re]
  have him : z.im = t/10 := by norm_num [z, vertical, Complex.div_im]
  have he := gamma_ratio_sq_mul_euler_factors_le_one (z := z) (by rw [hre]; norm_num) 7
  have hf (k : ℕ) : (z.im / (z.re + k))^2 = t^2 / (10*(k:ℝ)+1/2)^2 := by
    rw [hre, him, div_pow]
    have hk : (0 : ℝ) ≤ k := by positivity
    field_simp; ring
  have hratio : ‖Complex.Gamma z‖ / Real.Gamma z.re = gammaRatio 10 (1/2) t := by
    simp only [hre, gammaRatio]; norm_num [z]
  simp_rw [hf] at he
  rw [hratio, show 7 = 6 + 1 by decide, prod_range_succ'] at he
  simp only [Nat.cast_add_one, Nat.cast_zero, mul_zero, zero_add] at he
  let D : ℝ := 1/4 + t^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hfirst : 1 + t^2 / (1/2:ℝ)^2 = 4 * D := by dsimp [D]; ring
  have hlow := (six_euler_quadratic_ten_gt (t^2)).le.trans (six_euler_factors_ten_lower (sq_nonneg t))
  rw [hfirst] at he
  have hfac : D/36 ≤ ∏ j ∈ range 6, (1 + t^2 / (10*((j:ℝ)+1)+1/2)^2) := by
    simpa only [D, add_comm (1/4 : ℝ)] using hlow
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ 4*D))
    (sq_nonneg (gammaRatio 10 (1/2) t))
  have hsq : (gammaRatio 10 (1/2) t * D)^2 ≤ 9 := by
    nlinarith only [hb.trans he]
  exact (le_div_iff₀ hD).mpr (by nlinarith only [hsq, sq_nonneg (gammaRatio 10 (1/2) t * D - 3)])

end Fujii

end

noncomputable section
open Set
namespace Fujii

theorem nonconstantAmplitude_ten_le (hRH : RH4) :
    nonconstantAmplitude 10 1 (1/2) ≤ 3 * betaZeroMass := by
  let w (z : StripZero) := (zeroMultiplicity z : ℝ) / (1/4 + z.val.im^2)
  let a (z : StripZero) := if z.val.im = 0 then 0 else
    (zeroMultiplicity z : ℝ) * (gammaRatio 10 (1/2) z.val.im) ^ (1:ℝ)
  have hs : Summable (fun z ↦ 3 * w z) := (betaZeroMass_hasSum_completed hRH).summable.mul_left _
  have hpos (z : StripZero) : 0 ≤ a z := by
    simp only [a,Real.rpow_one]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (gammaRatio_pos (by norm_num) (by norm_num) _).le
  have he (z : StripZero) : a z ≤ 3 * w z := by
    simp only [a,w,Real.rpow_one]; split_ifs
    · positivity
    · calc
        _ ≤ (zeroMultiplicity z : ℝ) * (3 / (1/4 + z.val.im^2)) :=
          mul_le_mul_of_nonneg_left (gammaRatio_ten_le _) (Nat.cast_nonneg _)
        _ = _ := by ring
  change (∑' z, a z) ≤ 3 * ∑' z, w z
  rw [← tsum_mul_left]
  exact (hs.of_nonneg_of_le hpos he).tsum_le_tsum he hs

theorem normalizedRaceSup_ten_le (hRH : RH4) : normalizedRaceSup 10 1 ≤ 6 * betaZeroMass - 1 := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨y,rfl⟩
  have hp := symbol_axis_re_pos (a:=10) (σ:=1/2) (by norm_num) (by norm_num) 1
  have hw := neg_zeroWave_re_le_amplitude hRH (a:=10) (σ:=1/2) (r:=1)
    (by norm_num) (by norm_num) one_pos y
  have hm := mul_le_mul_of_nonneg_left (nonconstantAmplitude_ten_le hRH) hp.le
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hp hw hm
  simp only [normalizedRaceValue,spectralRaceValue,Complex.sub_re,Complex.div_ofNat_re,Complex.neg_re]
  apply (div_le_iff₀ hp).mpr
  linarith only [hw,hm]

end Fujii

end

section
namespace Fujii

theorem normalizedRaceSup_ten_lt_neg_one_div_250 (hRH : RH4) :
    normalizedRaceSup 10 1 < -(1/250 : ℝ) := by
  linarith only [normalizedRaceSup_ten_le hRH, betaZeroMass_lt_83_div_500 hRH]

theorem normalizedRaceSup_ten_neg (hRH : RH4) : normalizedRaceSup 10 1 < 0 :=
  (normalizedRaceSup_ten_lt_neg_one_div_250 hRH).trans (by norm_num)

end Fujii

end
