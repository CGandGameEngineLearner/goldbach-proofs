import Conjectures.Bsd.ClosureShaAvBgKitsV1
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U12MxPathCoreB
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U13MxEvalB
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U14MxGridRI

/-!
# U20BgKitsBridge — Unconditional wiring onto `ClosureShaAvBgKitsV1` (`p359`)

Bridges the merged unconditional kits from `Conjectures.Bsd.ClosureShaAvBgKitsV1`
(`SmoothV1`, `NnV1`, `DiscV1`) directly onto `ClosureShaAvCoarseV1.SAV.*` /
`ShaAvMxU` with zero shadow proofs:
- `smoothKit_uncond : SAV.SmoothKit`
- `exists_nnTheory_uncond : ∃ D : SAV.NNData, @SAV.NNTheory D`
- `nnData_uncond : SAV.NNData` / `nnTheory_uncond : @SAV.NNTheory nnData_uncond`
- `arcGauss_uncond` (`SAV.MX.Path.pathKit` hypothesis)
- `pathKit_uncond : SAV.MX.PathKit`
- `evalKit_uncond : @SAV.MX.EvalKit nnData_uncond`
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxU.BgKitsBridge

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Filter

/-! ## `Aug` / `Inf` / `Arc` / `Params` transport (`ShaAvSmoothV1` ↔ `SAV`) -/

def infToSAV {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvSmoothV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvSmoothV1.Inf X R) : SAV.PV.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

def paramToSAV {X : AV} (p : ShaAvSmoothV1.Params X) : SAV.AV.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

def paramFromSAV {X : AV} (p : SAV.AV.Params X) : ShaAvSmoothV1.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

lemma augRes_mvps_eq (σ : Type*) :
    (inferInstance : ShaAvSmoothV1.Aug (MvPowerSeries σ ℂ)).res =
      (inferInstance : SAV.Aug (MvPowerSeries σ ℂ)).res := by
  ext f
  rfl

/-! ## Unconditional `SAV.SmoothKit` -/

theorem smoothKit_uncond : SAV.SmoothKit where
  dim X x i hi := ShaAvSmoothV1.smoothKit_uncond.dim X x i hi
  exists_arc p x hx := by
    obtain ⟨ξ, hbase, hev⟩ := ShaAvSmoothV1.smoothKit_uncond.exists_arc (paramFromSAV p) x hx
    exact ⟨infToSAV (augRes_mvps_eq (Fin (SAV.AV.g _))) ξ, hbase, hev⟩

theorem arc_toSAV_eq {X : AV} (p : ShaAvSmoothV1.Params X) {x : X} (hx : p.Reg x) :
    infToSAV (augRes_mvps_eq (Fin X.g)) (p.arc x) = (paramToSAV p).arc x := by
  haveI : ShaAvSmoothV1.SmoothKit := ShaAvSmoothV1.smoothKit_uncond
  haveI : SAV.SmoothKit := smoothKit_uncond
  have his : (paramToSAV p).IsArc x (infToSAV (augRes_mvps_eq (Fin X.g)) (p.arc x)) :=
    ⟨ShaAvSmoothV1.Params.arc_base p x, fun a => ShaAvSmoothV1.Params.evalInf_arc p hx a⟩
  exact his.eq_arc hx

theorem arc_fromSAV_eq {X : AV} (p : SAV.AV.Params X) {x : X} (hx : p.Reg x) :
    infToSAV (augRes_mvps_eq (Fin X.g)) ((paramFromSAV p).arc x) = p.arc x :=
  arc_toSAV_eq (paramFromSAV p) hx

/-! ## Unconditional `SAV.NNData` + `SAV.NNTheory` -/

theorem exists_nnTheory_uncond : ∃ D : SAV.NNData, @SAV.NNTheory D := by
  haveI : SAV.SmoothKit := smoothKit_uncond
  haveI : ShaAvSmoothV1.SmoothKit := ShaAvSmoothV1.smoothKit_uncond
  obtain ⟨D₀, hT₀⟩ := ShaAvNnV1.exists_nnTheory_uncond
  letI : ShaAvNnV1.NNData := D₀
  let D : SAV.NNData :=
    { data := fun X =>
        { e := (D₀.data X).e
          e_pos := (D₀.data X).e_pos
          param := paramToSAV (D₀.data X).param
          slack := (D₀.data X).slack } }
  letI : SAV.NNData := D
  have harc0 (X : AV) :
      ((@SAV.AV.param D X).arc 0).coord = ((@ShaAvNnV1.nn_param D₀ X).arc 0).coord := by
    have h := arc_toSAV_eq (D₀.data X).param (ShaAvSmoothV1.Params.reg_zero (D₀.data X).param)
    exact (congrArg SAV.PV.Inf.coord h).symm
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
      have hv' : ∀ j β, ‖v (MvPowerSeries.coeff β (((@ShaAvNnV1.nn_param D₀ X).arc 0).coord j))‖ ≤ 1 := by
        intro j β
        rw [← harc0 X]
        exact hv j β
      obtain ⟨f, hf, hmem, hcoeff⟩ := hp v hv' F hF n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]
      exact hcoeff β hβ
    detect := fun {X} p {x} hx {d} {f} hf h => by
      have ha : ((paramFromSAV p).arc x).coord = (p.arc x).coord := by
        have heq := arc_fromSAV_eq p hx
        exact congrArg SAV.PV.Inf.coord heq
      refine hT₀.detect (paramFromSAV p) hx hf ?_
      rw [ha]
      exact h
  }⟩

def nnData_uncond : SAV.NNData := exists_nnTheory_uncond.choose

theorem nnTheory_uncond : @SAV.NNTheory nnData_uncond := exists_nnTheory_uncond.choose_spec

/-! ## Unconditional `ArcGaussH`, `PathKit`, `EvalKit` -/

lemma aw_hasSum_iff {α : Type*} (w : World) (f : α → ℂ) (a : ℂ) :
    ShaAvDiscV1.AW.HasSum w f a ↔ w.HasSum f a := Iff.rfl

lemma aw_sums_iff {ι : Type*} (w : World) (F : MvPowerSeries ι ℂ) (x : ι → ℂ) (y : ℂ) :
    ShaAvDiscV1.AW.Sums w F x y ↔ w.Sums F x y := Iff.rfl

lemma aw_gauss_to_world {ι : Type*} (w : World) (r : ι → ℝ) (F : MvPowerSeries ι ℂ) (B : ℝ)
    (h : ShaAvDiscV1.AW.Gauss w r F B) : w.Gauss r F B :=
  ⟨h.converges, h.bound⟩

theorem arcGauss_uncond {X : AV} [X.Algebraic] {p : SAV.AV.Params X} (hp : p.Defined alg)
    {x : X} (hx : X.Rat alg x) (hr : p.Reg x) :
    ∃ C : Slack, ∀ (w : World) j,
      w.Gauss (fun _ => (C.toFun w)⁻¹) ((p.arc x).coord j) (C.toFun w) := by
  haveI : ShaAvSmoothV1.SmoothKit := ShaAvSmoothV1.smoothKit_uncond
  obtain ⟨C, hC⟩ := ShaAvDiscV1.discKit_uncond.arc_gauss (p := paramFromSAV p) hp hx hr
  have hc : ((paramFromSAV p).arc x).coord = (p.arc x).coord :=
    congrArg SAV.PV.Inf.coord (arc_fromSAV_eq p hr)
  refine ⟨C, fun w j => ?_⟩
  rw [← hc]
  exact aw_gauss_to_world w _ _ _ (hC w j)

theorem pathKit_uncond : SAV.PathKit :=
  @SAV.MX.Path.pathKit smoothKit_uncond (fun {_} _ {_} hp {_} hx hr => arcGauss_uncond hp hx hr)

theorem evalKit_uncond : @SAV.MX.EvalKit nnData_uncond :=
  @SAV.MX.evalKit nnData_uncond nnTheory_uncond MetricBuild.metricKit_uncond pathKit_uncond

end Conjectures.Bsd.ShaAvMxU.BgKitsBridge
