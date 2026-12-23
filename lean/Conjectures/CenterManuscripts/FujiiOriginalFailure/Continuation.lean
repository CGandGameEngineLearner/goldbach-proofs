import Conjectures.CenterManuscripts.FujiiOriginalFailure.LandauConverseLaplace
import Conjectures.CenterManuscripts.FujiiOriginalFailure.LandauConverseEuler
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaPositive
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Fujii.IntroProgress
open Landau

private lemma eventually_re_gt {a : ℝ} {s : ℂ} (h : a < s.re) :
    ∀ᶠ w in 𝓝 s, a < w.re := continuous_re.continuousAt.eventually (eventually_gt_nhds h)


structure MellinMultiplier (G : ℂ → ℂ) : Prop where
  analytic : ∀ {s : ℂ}, 1 / 2 < s.re → AnalyticAt ℂ G s
  nonzero : ∀ {s : ℂ}, 1 / 2 < s.re → G s ≠ 0
  realAxis : ∀ {x : ℝ}, 1 / 2 < x → ∃ r : ℝ, G x = (r : ℂ)

private def candidate (G : ℂ → ℂ) (C : ℝ) (μ : Measure ℝ) (s : ℂ) :=
  C + eulerRemainder s - complexMGF Real.log μ s / G s

variable {G : ℂ → ℂ}

private lemma candidate_analytic (hG : MellinMultiplier G) {C a : ℝ} {μ : Measure ℝ}
    (ha : 1/2 ≤ a) (hi : Ioi a ⊆ interior (integrableExpSet Real.log μ)) {s : ℂ}
    (hs : a < s.re) : AnalyticAt ℂ (candidate G C μ) s :=
  (analyticAt_const.add (eulerRemainder_analyticAt (ha.trans_lt hs))).sub
    ((analyticAt_complexMGF (hi hs)).div (hG.analytic (ha.trans_lt hs)) (hG.nonzero (ha.trans_lt hs)))

private lemma candidate_im (hG : MellinMultiplier G) {C x : ℝ} {μ : Measure ℝ}
    (hx : 1/2 < x) : (candidate G C μ x).im = 0 := by
  obtain ⟨r, hr⟩ := hG.realAxis hx
  rw [candidate, complexMGF_ofReal, hr, ← ofReal_div, sub_im, add_im,
    ofReal_im, eulerRemainder_im hx, ofReal_im]; ring

private lemma exp_candidate_eq_beta (hG : MellinMultiplier G) {C a : ℝ} {μ : Measure ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hi : Ioi a ⊆ interior (integrableExpSet Real.log μ))
    (hF : ∀ s : ℂ, 1 < s.re → complexMGF Real.log μ s = G s * (C - primeSeries s)) :
    EqOn (fun s ↦ exp (candidate G C μ s)) chi4.LFunction {s : ℂ | a < s.re} := by
  have hE : AnalyticOnNhd ℂ (fun s ↦ exp (candidate G C μ s)) {s : ℂ | a < s.re} :=
    fun _ hs ↦ (candidate_analytic hG ha hi hs).cexp
  apply hE.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ analyticAt_beta z)
    (convex_halfSpace_re_gt a).isPreconnected (z₀ := 2) (by change a < (2 : ℂ).re; norm_num; linarith)
  filter_upwards [eventually_re_gt (by norm_num : 1 < (2 : ℂ).re)] with z hz
  rw [beta_eq_exp_primeSeries hz, candidate, hF z hz,
    mul_div_cancel_left₀ _ (hG.nonzero (lt_trans (by norm_num : (1:ℝ)/2 < 1) hz))]
  congr 1; ring



theorem beta_ne_zero_of_multiplier_measure (hG : MellinMultiplier G) {C : ℝ} {μ : Measure ℝ}
    (hF : ∀ s : ℂ, 1 < s.re → s.re ∈ integrableExpSet Real.log μ ∧
      complexMGF Real.log μ s = G s * (C - primeSeries s)) :
    ∀ s : ℂ, 1/2 < s.re → chi4.LFunction s ≠ 0 := by
  let S := integrableExpSet Real.log μ
  let E : Set ℝ := insert (1/2) Sᶜ
  let a := sSup E
  have hmem : (1/2 : ℝ) ∈ E := mem_insert _ _
  have hE : E.Nonempty := ⟨_, hmem⟩
  have h1 : ∀ x ∈ E, x ≤ 1 := by
    intro x hx
    rcases mem_insert_iff.mp hx with he | hn
    · rw [he]; norm_num
    · exact le_of_not_gt fun h ↦ hn (hF (x : ℂ) h).1
  have ha : 1/2 ≤ a := le_csSup ⟨1,h1⟩ hmem
  have ha' : a ≤ 1 := csSup_le hE h1
  have hi : Ioi a ⊆ interior S := by
    apply interior_maximal _ isOpen_Ioi
    intro x (hx : a < x)
    by_contra hn
    exact hx.not_ge (le_csSup ⟨1,h1⟩ (mem_insert_of_mem _ hn))
  have hβ := exp_candidate_eq_beta hG ha ha' hi (C := C) (fun s hs ↦ (hF s hs).2)
  have hab : a = 1/2 := by
    apply le_antisymm _ ha
    by_contra! hh
    let g (s : ℂ) := G s * (C + eulerRemainder s - log (chi4.LFunction s))
    have hp : 0 < a := by linarith
    have hg : AnalyticAt ℂ g a := (hG.analytic (s := (a : ℂ)) hh).mul
      ((analyticAt_const.add (eulerRemainder_analyticAt hh)).sub
        ((analyticAt_beta a).clog (Or.inl (beta_re_pos_of_real_pos hp))))
    have hgF : ∀ᶠ x : ℝ in 𝓝[>] a, g =ᶠ[𝓝 (x : ℂ)] complexMGF Real.log μ := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
      have hc : ContinuousAt (fun z ↦ (candidate G C μ z).im) (x : ℂ) := continuous_im.continuousAt.comp (candidate_analytic hG (C := C) ha hi (s := (x : ℂ)) hx).continuousAt
      have him : (candidate G C μ x).im = 0 := candidate_im hG (ha.trans_lt hx)
      have hlo : ∀ᶠ z in 𝓝 (x : ℂ), -Real.pi < (candidate G C μ z).im :=
        hc.eventually (eventually_gt_nhds ((neg_lt_zero.mpr Real.pi_pos).trans_eq him.symm))
      have hup : ∀ᶠ z in 𝓝 (x : ℂ), (candidate G C μ z).im < Real.pi :=
        hc.eventually (eventually_lt_nhds (him.trans_lt Real.pi_pos))
      filter_upwards [hlo, hup, eventually_re_gt (s := (x:ℂ)) hx] with z hl hu hz
      change G z * (C + eulerRemainder z - log (chi4.LFunction z)) = _
      rw [← hβ hz, log_exp hl hu.le, candidate, sub_sub_cancel]
      field_simp [hG.nonzero (hh.trans hz)]
    obtain ⟨b,hb,hbS⟩ := extend_past_abscissa Real.measurable_log hi hg hgF
    have hu : a ≤ max (1/2) b := by
      apply csSup_le hE
      intro x hx
      rcases mem_insert_iff.mp hx with he | hn
      · rw [he]; exact le_max_left _ _
      · exact (le_of_not_gt fun h ↦ hn (hbS h)).trans (le_max_right _ _)
    exact (max_lt hh hb).not_ge hu
  intro s hs
  have hz : a < s.re := hab ▸ hs
  rw [← hβ hz]; exact exp_ne_zero _


def stretchedSymbol (a : ℝ) (s : ℂ) : ℂ := Gamma (s / a) / a

private lemma gamma_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gamma s := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_re_gt hs] with z hz
  apply differentiableAt_Gamma
  intro n h
  rw [h, neg_re, natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) n]


theorem stretchedSymbol_multiplier {a : ℝ} (ha : 0 < a) : MellinMultiplier (stretchedSymbol a) := by
  have h₀ := ofReal_ne_zero.mpr ha.ne'
  have hp {s : ℂ} (hs : 1 / 2 < s.re) : 0 < (s / (a : ℂ)).re := by
    simpa using div_pos (show 0 < s.re by linarith) ha
  constructor
  · intro s hs
    have hd : AnalyticAt ℂ (fun z : ℂ ↦ z / (a : ℂ)) s :=
      (analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := s)).div analyticAt_const h₀
    have hg : AnalyticAt ℂ (fun z : ℂ ↦ Gamma (z / (a : ℂ))) s :=
      AnalyticAt.comp (f := fun z : ℂ ↦ z / (a : ℂ)) (gamma_analytic (hp hs)) hd
    exact hg.div analyticAt_const h₀
  · intro s hs
    exact div_ne_zero (Gamma_ne_zero_of_re_pos (hp hs)) h₀
  · intro x _
    exact ⟨Real.Gamma (x / a) / a, by
      rw [stretchedSymbol, ← ofReal_div, Gamma_ofReal, ofReal_div]⟩

end Fujii.IntroProgress
