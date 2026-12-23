import Conjectures.CenterManuscripts.FujiiOriginalFailure.ExponentialMellin
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Fujii

def rightHalfPlane : Set ℂ := {z | 0 < z.re}

lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma rightHalfPlane_simplyConnected : IsSimplyConnected rightHalfPlane := by
  have hc : Convex ℝ rightHalfPlane := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0
  letI : ContractibleSpace rightHalfPlane := hc.contractibleSpace ⟨1, by norm_num [rightHalfPlane]⟩
  change SimplyConnectedSpace rightHalfPlane
  infer_instance

private lemma gamma_diff {z : ℂ} (hz : z ∈ rightHalfPlane) : DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro n he
  have h := congrArg Complex.re he
  simp at h
  change 0 < z.re at hz
  linarith [show (0:ℝ) ≤ n by positivity]

private lemma exists_logGamma : ∃ f : ℂ → ℂ, ContinuousOn f rightHalfPlane ∧
    (∀ z ∈ rightHalfPlane, Complex.exp (f z) = Complex.Gamma z) ∧ f 1 = 0 := by
  have hne : 0 ∉ Complex.Gamma '' rightHalfPlane := by
    rintro ⟨z,hz,he⟩
    exact Complex.Gamma_ne_zero_of_re_pos hz he
  obtain ⟨g,hcont,hg⟩ := Complex.exists_continuousOn_eqOn_exp_comp rightHalfPlane_simplyConnected
    isOpen_rightHalfPlane (fun z hz => (gamma_diff hz).continuousAt.continuousWithinAt) hne
  have h1 : Complex.exp (g 1) = 1 := (hg (by norm_num [rightHalfPlane] : (1 : ℂ) ∈ rightHalfPlane)).trans Complex.Gamma_one
  refine ⟨fun z => g z - g 1, hcont.sub continuousOn_const, ?_, sub_self _⟩
  intro z hz
  rw [Complex.exp_sub, h1, div_one]
  exact hg hz


def logGamma : ℂ → ℂ := exists_logGamma.choose

lemma continuousOn_logGamma : ContinuousOn logGamma rightHalfPlane := exists_logGamma.choose_spec.1
lemma exp_logGamma {z : ℂ} (hz : z ∈ rightHalfPlane) :
    Complex.exp (logGamma z) = Complex.Gamma z := exists_logGamma.choose_spec.2.1 z hz
@[simp] lemma logGamma_one : logGamma 1 = 0 := exists_logGamma.choose_spec.2.2

lemma logGamma_real {x : ℝ} (hx : 0 < x) : logGamma x = (Real.log (Real.Gamma x) : ℝ) := by
  let f : ℝ → ℂ := fun t => logGamma t
  let g : ℝ → ℂ := fun t => (Real.log (Real.Gamma t) : ℝ)
  have hf : ContinuousOn f (Ioi 0) := continuousOn_logGamma.comp Complex.continuous_ofReal.continuousOn (fun _ h => h)
  have hg : ContinuousOn g (Ioi 0) := Complex.continuous_ofReal.comp_continuousOn
    (Real.differentiableOn_Gamma_Ioi.continuousOn.log (fun _ h => (Real.Gamma_pos_of_pos h).ne'))
  apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Ioi hf hg (a := 1) _ (by norm_num) _ hx
  · intro t ht
    apply Subtype.ext
    change Complex.exp (logGamma t) = Complex.exp (Real.log (Real.Gamma t) : ℝ)
    rw [exp_logGamma (show (t:ℂ) ∈ rightHalfPlane from ht), Complex.Gamma_ofReal,
      ← Complex.ofReal_exp, Real.exp_log (Real.Gamma_pos_of_pos ht)]
  · simp [f,g]

lemma differentiableAt_logGamma {z : ℂ} (hz : z ∈ rightHalfPlane) : DifferentiableAt ℂ logGamma z := by
  have hcont := continuousOn_logGamma.continuousAt (isOpen_rightHalfPlane.mem_nhds hz)
  have hc : ContinuousAt (fun w => (logGamma w - logGamma z).im) z :=
    Complex.continuous_im.continuousAt.comp (hcont.sub continuousAt_const)
  have hlo : ∀ᶠ w in 𝓝 z, -Real.pi < (logGamma w - logGamma z).im :=
    hc.eventually (eventually_gt_nhds (by simpa using Real.pi_pos : -Real.pi < (logGamma z - logGamma z).im))
  have hhi : ∀ᶠ w in 𝓝 z, (logGamma w - logGamma z).im < Real.pi :=
    hc.eventually (eventually_lt_nhds (by simpa using Real.pi_pos : (logGamma z - logGamma z).im < Real.pi))
  have heq : (fun w => Complex.log (Complex.Gamma w / Complex.Gamma z) + logGamma z) =ᶠ[𝓝 z] logGamma := by
    filter_upwards [hlo,hhi,isOpen_rightHalfPlane.mem_nhds hz] with w hl hh hw
    rw [← exp_logGamma hw, ← exp_logGamma hz, ← Complex.exp_sub, Complex.log_exp hl hh.le, sub_add_cancel]
  refine (DifferentiableAt.add ?_ (differentiableAt_const (logGamma z))).congr_of_eventuallyEq heq.symm
  apply ((gamma_diff hz).div_const (Complex.Gamma z)).clog
  simp [div_self (Complex.Gamma_ne_zero_of_re_pos hz), Complex.slitPlane]

lemma analyticOnNhd_logGamma : AnalyticOnNhd ℂ logGamma rightHalfPlane :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (differentiableAt_logGamma hz).differentiableWithinAt) isOpen_rightHalfPlane


def mellinSymbol (a r : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (r * (logGamma (s/a) - Real.log a))

lemma mellinSymbol_one {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    mellinSymbol a 1 s = Complex.Gamma (s / a) / a := by
  have hz : s/(a:ℂ) ∈ rightHalfPlane := by change 0 < (s/(a:ℂ)).re; simpa using div_pos hs ha
  simp [mellinSymbol, Complex.exp_sub, exp_logGamma hz, ← Complex.ofReal_exp, Real.exp_log ha]

lemma mellinSymbol_real {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (r : ℝ) :
    mellinSymbol a r x = ((Real.Gamma (x/a) / a)^r : ℝ) := by
  have hga := Real.Gamma_pos_of_pos (div_pos hx ha)
  rw [mellinSymbol, ← Complex.ofReal_div, logGamma_real (div_pos hx ha),
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.log_div hga.ne' ha.ne', mul_comm, ← Real.rpow_def_of_pos (div_pos hga ha)]

lemma mellinSymbol_add (a r q : ℝ) (s : ℂ) :
    mellinSymbol a (r + q) s = mellinSymbol a r s * mellinSymbol a q s := by
  simp only [mellinSymbol, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma mellinSymbol_ne_zero (a r : ℝ) (s : ℂ) : mellinSymbol a r s ≠ 0 := Complex.exp_ne_zero _

lemma analyticOnNhd_mellinSymbol {a : ℝ} (ha : 0 < a) (r : ℝ) :
    AnalyticOnNhd ℂ (mellinSymbol a r) rightHalfPlane := by
  intro z hz
  have hpos : z/(a:ℂ) ∈ rightHalfPlane := by change 0 < (z/(a:ℂ)).re; simpa using div_pos hz ha
  have hsub := ((analyticOnNhd_logGamma _ hpos).comp (f := fun w : ℂ => w / (a:ℂ)) (analyticAt_id.div_const)).sub (analyticAt_const (v := (Real.log a:ℂ)))
  exact (analyticAt_const.mul hsub).cexp

end Fujii
