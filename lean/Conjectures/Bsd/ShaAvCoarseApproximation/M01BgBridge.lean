import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvBgKitsV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw
import Conjectures.Bsd.ClosureShaAvTorusV1
import Conjectures.Bsd.ShaAvApproxP257S1Pads
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Filter

private def infToP257 {X : SAV.PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : Conjectures.Bsd.ShaAvSmoothV1.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : Conjectures.Bsd.ShaAvSmoothV1.Inf X R) :
    ShaAvApproxBaseV1.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

private def infFromP257 {X : SAV.PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : Conjectures.Bsd.ShaAvSmoothV1.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) :
    Conjectures.Bsd.ShaAvSmoothV1.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

private lemma augRes_mvps_eq (σ : Type*) :
    (inferInstance : Conjectures.Bsd.ShaAvSmoothV1.Aug (MvPowerSeries σ ℂ)).res =
      (inferInstance : ShaAvApproxBaseV1.Aug (MvPowerSeries σ ℂ)).res := by
  ext f
  rfl

private def paramToSmooth {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X) :
    Conjectures.Bsd.ShaAvSmoothV1.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

private def paramFromSmooth {X : SAV.AV} (p : Conjectures.Bsd.ShaAvSmoothV1.Params X) :
    ShaAvApproxBaseV1.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

private lemma smooth_eval_eq {X : SAV.PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : Conjectures.Bsd.ShaAvSmoothV1.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : Conjectures.Bsd.ShaAvSmoothV1.Inf X R) (f : X.pts → ℂ) :
    (infToP257 hres ξ).eval f = ξ.eval f := rfl

private lemma p257_eval_eq {X : SAV.PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : Conjectures.Bsd.ShaAvSmoothV1.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) (f : X.pts → ℂ) :
    (infFromP257 hres ξ).eval f = ξ.eval f := rfl

private lemma p257_aff_eq {X : SAV.PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : Conjectures.Bsd.ShaAvSmoothV1.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) (i j : X.ι) :
    (infFromP257 hres ξ).aff i j = ξ.aff i j := rfl

private lemma smooth_evalInf_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X)
    (ξ : ShaAvApproxBaseV1.Arc X.toPV (Fin (SAV.AV.g X))) (a : Fin (SAV.AV.g X)) :
    (paramToSmooth p).evalInf (infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ξ) a =
      p.evalInf ξ a := rfl

theorem smoothKit_p257 : ShaAvApproxBaseV1.SmoothKit where
  dim X x i hi := Conjectures.Bsd.ShaAvSmoothV1.smoothKit_uncond.dim X x i hi
  exists_arc p x hx := by
    obtain ⟨ξ, hbase, hev⟩ :=
      Conjectures.Bsd.ShaAvSmoothV1.smoothKit_uncond.exists_arc (paramToSmooth p) x hx
    exact ⟨infToP257 (augRes_mvps_eq (Fin (SAV.AV.g _))) ξ, hbase, hev⟩

private lemma pvx_aff_eq (X : SAV.PV) (x : X.pts) (i j : X.ι) :
    Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX.aff X x i j = PVH.aff X x i j := rfl

private lemma arc_fromP257_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X)
    {x : X.pts} (hx : p.Reg x) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) (p.arc x) =
      @Conjectures.Bsd.ShaAvSmoothV1.Params.arc X (paramToSmooth p) x := by
  let _ : Conjectures.Bsd.ShaAvSmoothV1.SmoothKit := Conjectures.Bsd.ShaAvSmoothV1.smoothKit_uncond
  have hex : ∃ ξ, p.IsArc x ξ := smoothKit_p257.exists_arc p x hx
  have harc : p.IsArc x (p.arc x) := by
    unfold ShaAvApproxBaseV1.Params.arc
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have his : (paramToSmooth p).IsArc x
      (infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) (p.arc x)) :=
    ⟨harc.1, fun a => (smooth_evalInf_eq p (p.arc x) a).trans (harc.2 a)⟩
  exact Conjectures.Bsd.ShaAvSmoothV1.Params.IsArc.eq_arc his hx

private lemma arc_coord_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X)
    {x : X.pts} (hx : p.Reg x) :
    (p.arc x).coord = ((paramToSmooth p).arc x).coord := by
  have h := arc_fromP257_eq p hx
  exact congrArg Conjectures.Bsd.ShaAvSmoothV1.Inf.coord h

private lemma arc_aff_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X)
    {x : X.pts} (hx : p.Reg x) (i j : X.ι) :
    (p.arc x).aff i j = ((paramToSmooth p).arc x).aff i j := by
  rw [← arc_fromP257_eq p hx]
  rfl

private lemma arc_eval_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X)
    {x : X.pts} (hx : p.Reg x) (f : X.pts → ℂ) :
    (p.arc x).eval f = ((paramToSmooth p).arc x).eval f := by
  rw [← arc_fromP257_eq p hx]
  rfl

private lemma disc_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X)
    (w : World) (t : Fin (SAV.AV.g X) → ℂ) :
    p.disc w t = Conjectures.Bsd.ShaAvDiscV1.ParamsD.disc (paramToSmooth p) w t := by
  have h0 : p.Reg (letI := X.add; 0) :=
    Conjectures.Bsd.ShaAvSmoothV1.Params.reg_zero (paramToSmooth p)
  have hc := arc_coord_eq p h0
  unfold ShaAvApproxBaseV1.Params.disc Conjectures.Bsd.ShaAvDiscV1.ParamsD.disc
  congr 1
  funext x
  simp only [hc]
  rfl

private lemma disc_of_smooth {X : SAV.AV} {p : ShaAvApproxBaseV1.Params X} {w : World} {r : ℝ}
    (h : Conjectures.Bsd.ShaAvDiscV1.ParamsD.Disc (paramToSmooth p) w r) :
    p.Disc w r := by
  have h0 : p.Reg (letI := X.add; 0) :=
    Conjectures.Bsd.ShaAvSmoothV1.Params.reg_zero (paramToSmooth p)
  have hc0 := arc_coord_eq p h0
  have hd : p.disc w = Conjectures.Bsd.ShaAvDiscV1.ParamsD.disc (paramToSmooth p) w :=
    funext (disc_eq p w)
  exact {
    pos := h.pos
    le := h.le
    mat := h.mat
    zero := by rw [hd]; exact h.zero
    reg := fun ht => by rw [hd]; exact h.reg ht
    eval := fun ht => by rw [hd]; exact h.eval ht
    lip := fun hs ht => by rw [hd]; exact h.lip hs ht
    antilip := fun hs ht => by rw [hd]; exact h.antilip hs ht
    surj := fun hx => by rw [hd]; exact h.surj hx
    analytic := fun j => by
      have ha := h.analytic j
      rw [hd]
      exact ha
    aff_bound := fun ht j => by rw [hd]; exact h.aff_bound ht j
    seriesAt := fun {t} ht j => by
      have hreg : p.Reg (p.disc w t) := by rw [hd]; exact h.reg ht
      rw [arc_aff_eq p hreg, hd]
      exact h.seriesAt ht j
    gauss := fun j => by
      have hg := h.gauss j
      rw [hc0]
      exact ⟨hg.converges, hg.bound⟩
    act := by
      intro w' g hg hp hw t ht
      rw [hd, disc_eq p w']
      exact h.act hg hp hw ht
    addLip := by
      intro _ _ x s t hs ht
      rw [hd]
      exact h.tr_lip x hs ht
    addAntilip := by
      intro _ _ x s t hs ht
      rw [hd]
      exact h.tr_antilip x hs ht
    addSurj := by
      intro _ _ x y hy
      rw [hd]
      exact h.tr_surj hy
    addNe := by
      intro _ _ x i hi t ht
      rw [hd]
      exact h.tr_ne hi ht
    addPeak := by
      intro _ _ _ x i hi t ht
      rw [hd]
      exact h.tr_peak hi ht
    addAnalytic := by
      intro _ _ x i hi j
      rw [hd]
      exact h.tr_analytic hi j
    addSeriesAtEval := by
      intro _ _ x i hi t ht j
      have hreg : p.Reg (p.disc w t) := by rw [hd]; exact h.reg ht
      rw [arc_eval_eq p hreg, hd]
      exact h.tr_seriesAt_eval hi ht j
    addGaussEval := by
      intro _ _ x i hi j
      have hg := h.tr_gauss_eval hi j
      rw [arc_eval_eq p h0]
      exact ⟨hg.converges, hg.bound⟩
    addFormAnalytic := by
      intro _ _ x i hi d f hf
      rw [hd]
      exact h.tr_form_analytic hi hf
    addFormSeriesAtEval := by
      intro _ _ x i hi d f hf t ht
      have hreg : p.Reg (p.disc w t) := by rw [hd]; exact h.reg ht
      rw [arc_eval_eq p hreg, hd]
      exact h.tr_form_seriesAt_eval hi hf ht
  }

theorem discKit_p257 : ShaAvApproxBaseV1.DiscKit where
  local_disc p w := by
    obtain ⟨r, hr⟩ := Conjectures.Bsd.ShaAvDiscV1.discKit_uncond.local_disc (paramToSmooth p) w
    exact ⟨r, disc_of_smooth hr⟩
  global_disc {X} _ {p} hp w := by
    have hex : ∃ C : Slack, ∀ w', p.Disc w' (C.toFun w')⁻¹ := by
      refine ⟨Conjectures.Bsd.ShaAvDiscV1.ParamsD.discSlack (paramToSmooth p), fun w' => disc_of_smooth ?_⟩
      exact Conjectures.Bsd.ShaAvDiscV1.discKit_uncond.global_disc (p := paramToSmooth p) hp w'
    exact Classical.epsilon_spec hex w
  arc_gauss {X} _ {p} hp {x} hx hr := by
    obtain ⟨C, hC⟩ :=
      Conjectures.Bsd.ShaAvDiscV1.discKit_uncond.arc_gauss (p := paramToSmooth p) hp hx hr
    refine ⟨C, fun w j => ?_⟩
    rw [arc_coord_eq p hr]
    exact ⟨(hC w j).converges, (hC w j).bound⟩

theorem exists_nnTheory_p257 :
    ∃ D : ShaAvApproxBaseV1.NNData, @ShaAvApproxBaseV1.NNTheory D := by
  obtain ⟨D₀, hT₀⟩ := Conjectures.Bsd.ShaAvNnV1.exists_nnTheory_uncond
  let D : ShaAvApproxBaseV1.NNData :=
    { data := fun X =>
        { e := (D₀.data X).e
          e_pos := (D₀.data X).e_pos
          param := paramFromSmooth (D₀.data X).param
          slack := (D₀.data X).slack } }
  letI : ShaAvApproxBaseV1.NNData := D
  have harc0 (X : SAV.AV) :
      ((avParam X).arc (letI := X.add; 0)).coord =
        ((@Conjectures.Bsd.ShaAvNnV1.nn_param D₀ X).arc (letI := X.add; 0)).coord := by
    have h0 : (avParam X).Reg (letI := X.add; 0) :=
      Conjectures.Bsd.ShaAvSmoothV1.Params.reg_zero (D₀.data X).param
    exact arc_coord_eq (avParam X) h0
  refine ⟨D, {
    hilbert_lower := fun X n => hT₀.hilbert_lower X n
    hilbert_upper := fun X n => hT₀.hilbert_upper X n
    param_defined := fun X _ hX => hT₀.param_defined X hX
    jetSurj := fun X _ hX n α => by
      obtain ⟨f, hf, hmem, hcoeff⟩ := hT₀.jetSurj X hX n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]
      exact hcoeff β hβ
    eventually_goodJet := fun X => by
      filter_upwards [hT₀.eventually_goodJet X] with p hp v hv F hF n α
      have hv' : ∀ j β,
          ‖v (MvPowerSeries.coeff β
            (((@Conjectures.Bsd.ShaAvNnV1.nn_param D₀ X).arc (letI := X.add; 0)).coord j))‖ ≤ 1 := by
        intro j β
        rw [← harc0 X]
        exact hv j β
      obtain ⟨f, hf, hmem, hcoeff⟩ := hp v hv' F hF n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]
      exact hcoeff β hβ
    detect := fun {X} p {x} hx {d} {f} hf h => by
      refine hT₀.detect (paramToSmooth p) hx hf ?_
      rw [← arc_coord_eq p hx]
      exact h
  }⟩

theorem coarseApproximation_of_s4
    (hS4 : ShaAvApproxBaseV1.BlockS4SmallTrapAux) :
    Conjectures.Bsd.ShaAvCoarseV1.Block5Approximation := by
  obtain ⟨hNNData, hNNTheory⟩ := exists_nnTheory_p257
  letI : ShaAvApproxBaseV1.NNData := hNNData
  haveI : ShaAvApproxBaseV1.NNTheory := hNNTheory
  haveI : SAV.MetricKit := Conjectures.Bsd.ShaAvCoarseShiftLaw.MetricBuild.metricKit_uncond
  haveI : SAV.TorusKit := Conjectures.Bsd.ShaAvTorusV1.torusKit_uncond
  haveI : ShaAvApproxBaseV1.SmoothKit := smoothKit_p257
  haveI : ShaAvApproxBaseV1.DiscKit := discKit_p257
  haveI : ShaAvApproxBaseV1.Pads := Conjectures.Bsd.ShaAvApproxP257S1Pads
  obtain ⟨hCI, hBert, hPkt, hPatch, hLift, hTarg⟩ := Conjectures.Bsd.ShaAvApproxP257S2GeomMark
  haveI : ShaAvApproxBaseV1.CI.Theory := hCI
  haveI : ShaAvApproxBaseV1.BertiniTheory := hBert
  haveI : ShaAvApproxBaseV1.PacketKit := hPkt
  haveI : ShaAvApproxBaseV1.Inner.PatchKit := hPatch
  haveI : ShaAvApproxBaseV1.Mark.Lifting := hLift
  haveI : ShaAvApproxBaseV1.Mark.Target := hTarg
  obtain ⟨hVol, hMaj, hIdx, hSpan⟩ := Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan
  haveI : ShaAvApproxBaseV1.Volume.Theory := hVol
  haveI : ShaAvApproxBaseV1.Inner.MajorityKit := hMaj
  haveI : ShaAvApproxBaseV1.IndexTheory := hIdx
  haveI : ShaAvApproxBaseV1.Span.API := hSpan
  obtain ⟨hSmall, hTrap, hAux⟩ := hS4
  haveI : ShaAvApproxBaseV1.SeedSmall.Theory := hSmall
  haveI : ShaAvApproxBaseV1.Trap.Theory := hTrap
  haveI : ShaAvApproxBaseV1.Auxiliary.Theory := hAux
  exact Conjectures.Bsd.ShaAvApproxP257GlueStageTwo

end Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge
