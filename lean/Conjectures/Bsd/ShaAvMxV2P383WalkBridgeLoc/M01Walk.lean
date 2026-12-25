import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M02ParamVTimingEncoding
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M10bMetricFacts
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs.

Proof of Conjectures.Bsd.ShaAvMxBaseV1.WalkKit
(L-bsd-sha-av-mx-p281-m6-walk-bridge-loc): ports SAV.MX.Path.{Side, Space,
Rank, Shear, Translate, Forward, Overlap, Compare, WalkProof} and bridges
onto ShaAvMxBaseV1.WalkKit.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.WalkMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
open Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX
open Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX
open Conjectures.Bsd.ShaAvMxU
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.SF
open Conjectures.Bsd.ShaAvBridgeV1.Metric
open Filter MvPowerSeries

/-! ## Section 1: Transport between ShaAvApproxBaseV1 / ShaAvMxBaseV1 and SAV -/

private lemma augRes_mvps_eq (σ : Type*) :
    (inferInstance : SAV.Aug (MvPowerSeries σ ℂ)).res =
      (inferInstance : ShaAvApproxBaseV1.Aug (MvPowerSeries σ ℂ)).res := by
  ext f; rfl

private def infToP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : SAV.PV.Inf X R) : ShaAvApproxBaseV1.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

private def infFromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) : SAV.PV.Inf X R where
  base := ξ.base
  coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm
  vanish h h' := ξ.vanish h h'

@[simp] private lemma infFromP257_base {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) :
    (infFromP257 hres ξ).base = ξ.base := rfl

private lemma inf_eq_of_coord_eq {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [ShaAvApproxBaseV1.Aug R] {p q : ShaAvApproxBaseV1.Inf X R}
    (h : ∀ i, p.coord i = q.coord i) : p = q := by
  have hb : p.base = q.base :=
    X.coord_injective (funext fun i => by rw [← p.reduce, ← q.reduce, h])
  have hc := funext h
  cases p; cases q; cases hb; cases hc; rfl

private lemma from_toP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : SAV.PV.Inf X R) :
    infFromP257 hres.symm (infToP257 hres ξ) = ξ :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma to_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) :
    infToP257 hres.symm (infFromP257 hres ξ) = ξ :=
  inf_eq_of_coord_eq fun _ => rfl

private lemma lift_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (x : X.pts) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.lift X x) = SAV.PV.lift X x :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma add_fromP257 {X : AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (p q : ShaAvApproxBaseV1.Inf X.toPV R) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.add X p q) =
      infFromP257 hres p + infFromP257 hres q :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma rename_fromP257 {X : PV} {σ τ : Type*} (p : ShaAvApproxBaseV1.Arc X σ)
    (f : σ → τ) [TendstoCofinite f] :
    infFromP257 (augRes_mvps_eq τ).symm (arcRename p f) =
      (infFromP257 (augRes_mvps_eq σ).symm p).rename f :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma nsmul_toP257 {X : AV} {σ : Type*} (n : ℕ) (p : SAV.PV.Arc X.toPV σ) :
    infToP257 (augRes_mvps_eq σ) (n • p) =
      arcNsmul X n (infToP257 (augRes_mvps_eq σ) p) := by
  induction n with
  | zero => exact inf_eq_of_coord_eq fun _ => rfl
  | succ n ih =>
    rw [succ_nsmul, arcNsmul, ← ih]
    exact inf_eq_of_coord_eq fun _ => rfl

private lemma nsmul_fromP257 {X : AV} {σ : Type*} (n : ℕ) (p : ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq σ).symm (arcNsmul X n p) =
      n • infFromP257 (augRes_mvps_eq σ).symm p := by
  induction n with
  | zero => exact SAV.PV.Inf.ext fun _ => rfl
  | succ n ih =>
    rw [arcNsmul, succ_nsmul, add_fromP257 (augRes_mvps_eq σ).symm, ih]

private def paramFromP257 {X : AV} (p : ShaAvApproxBaseV1.Params X) : SAV.AV.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

private lemma arc_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) {x : X.pts} (hx : p.Reg x) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x) = (paramFromP257 p).arc x := by
  let _ : SAV.SmoothKit := smoothKit_uncond
  have hex : ∃ ξ, p.IsArc x ξ := by
    obtain ⟨ξ, hbase, hev⟩ := smoothKit_uncond.exists_arc (paramFromP257 p) x hx
    exact ⟨infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ξ, hbase, hev⟩
  have harc : p.IsArc x (p.arc x) := by
    rw [ShaAvApproxBaseV1.Params.arc, dite_eq_left hex]
    exact hex.choose_spec
  have his : (paramFromP257 p).IsArc x
      (infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x)) :=
    ⟨harc.1, harc.2⟩
  exact his.eq_arc hx

private lemma paramInc_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) (l : ℕ) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc p l) =
      (paramFromP257 p).inc l := by
  let _ : SAV.PathKit := pathKit_uncond
  have hex1 : ∃ z : ShaAvApproxBaseV1.Arc X.toPV (Fin (SAV.AV.g X)),
      z.base = (letI := X.add; 0) ∧ arcNsmul X (2 ^ l) z = p.arc (letI := X.add; 0) := by
    refine ⟨infToP257 (augRes_mvps_eq _) ((paramFromP257 p).inc l), ?_, ?_⟩
    · exact SAV.AV.Params.inc_base (paramFromP257 p) l
    · rw [← nsmul_toP257, SAV.PathKit.nsmul_inc (paramFromP257 p) l,
        ← arc_fromP257_eq p (by exact (paramFromP257 p).reg_zero)]
      exact inf_eq_of_coord_eq fun _ => rfl
  have hz : (infFromP257 (augRes_mvps_eq _).symm (paramInc p l)).base = (letI := X.add; 0) := by
    change (paramInc p l).base = _
    rw [paramInc, dite_eq_left hex1]
    exact hex1.choose_spec.1
  have hmul : (2 ^ l : ℕ) • infFromP257 (augRes_mvps_eq _).symm (paramInc p l) =
      (paramFromP257 p).arc (letI := X.add; 0) := by
    rw [← nsmul_fromP257, paramInc, dite_eq_left hex1, hex1.choose_spec.2,
      arc_fromP257_eq p (by exact (paramFromP257 p).reg_zero)]
  exact SAV.PathKit.nsmul_inj (paramFromP257 p) l hz
    (SAV.AV.Params.inc_base (paramFromP257 p) l)
    (hmul.trans (SAV.PathKit.nsmul_inc (paramFromP257 p) l).symm)

private lemma paramAxis_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) (i : Fin (SAV.AV.g X)) :
    infFromP257 (augRes_mvps_eq Unit).symm (paramAxis p i) =
      (paramFromP257 p).axis i := by
  let a : Fin (SAV.AV.g X) → MvPowerSeries Unit ℂ :=
    fun j => if j = i then MvPowerSeries.X () else 0
  have hsub : HasSubst a := hasSubst_of_constantCoeff_zero fun j => by
    dsimp [a]; split <;> simp
  refine SAV.PV.Inf.ext fun k => ?_
  change ShaAvMxBaseV1.substHom a ((p.arc (letI := X.add; 0)).coord k) =
    SAV.PV.Inf.substHom a (((paramFromP257 p).arc (letI := X.add; 0)).coord k)
  rw [ShaAvMxBaseV1.substHom, SAV.PV.Inf.substHom, dite_eq_left hsub]
  exact congrArg (substAlgHom hsub)
    (congrFun (congrArg SAV.PV.Inf.coord (arc_fromP257_eq p (paramFromP257 p).reg_zero)) k)

private def savNNData (D : ShaAvApproxBaseV1.NNData) : SAV.NNData where
  data X :=
    { e := (D.data X).e
      e_pos := (D.data X).e_pos
      param := paramFromP257 (D.data X).param
      slack := (D.data X).slack }

private lemma savNNTheory (D : ShaAvApproxBaseV1.NNData) (hT : @ShaAvApproxBaseV1.NNTheory D) :
    @SAV.NNTheory (savNNData D) := by
  let _ : ShaAvApproxBaseV1.NNData := D
  let _ : SAV.NNData := savNNData D
  let _ : SAV.SmoothKit := smoothKit_uncond
  have harc0 (X : AV) :
      ((@SAV.AV.param (savNNData D) X).arc (letI := X.add; 0)).coord =
        ((avParam X).arc (letI := X.add; 0)).coord := by
    have h := arc_fromP257_eq (avParam X) (paramFromP257 (avParam X)).reg_zero
    exact (congrArg SAV.PV.Inf.coord h).symm
  exact {
    hilbert_lower := fun X n => hT.hilbert_lower X n
    hilbert_upper := fun X n => hT.hilbert_upper X n
    param_defined := fun X _ hX => hT.param_defined X hX
    jetSurj := fun X _ hX n α => by
      obtain ⟨f, hf, hmem, hcoeff⟩ := hT.jetSurj X hX n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]; exact hcoeff β hβ
    eventually_goodJet := fun X => by
      filter_upwards [hT.eventually_goodJet X] with p hp v hv F hF n α
      have hv' : ∀ j β, ‖v (MvPowerSeries.coeff β (((avParam X).arc (letI := X.add; 0)).coord j))‖ ≤ 1 := by
        intro j β; rw [← harc0 X]; exact hv j β
      obtain ⟨f, hf, hmem, hcoeff⟩ := hp v hv' F hF n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]; exact hcoeff β hβ
    detect := fun {X} p {x} hx {d} {f} hf h => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have ha : (p'.arc x).coord = (p.arc x).coord :=
        congrArg SAV.PV.Inf.coord (arc_fromP257_eq p' hx)
      refine hT.detect p' hx hf ?_
      rw [ha]; exact h
  }

private lemma admToP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : SAV.Adm K f) : ShaAvMxBaseV1.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma admFromP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : ShaAvMxBaseV1.Adm K f) : SAV.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma arcAdm_toP281 {σ : Type*} {X : PV} {K : Amb} {p : SAV.PV.Arc X σ}
    (hp : p.Adm K) :
    ShaAvMxBaseV1.ArcAdm K (infToP257 (augRes_mvps_eq σ) p) :=
  ⟨fun i => admToP281 (hp.coord i)⟩

private lemma arcAdm_fromP281 {σ : Type*} {X : PV} {K : Amb} {p : ShaAvApproxBaseV1.Arc X σ}
    (hp : ShaAvMxBaseV1.ArcAdm K p) :
    (infFromP257 (augRes_mvps_eq σ).symm p).Adm K :=
  ⟨fun i => admFromP281 (hp.coord i)⟩

private def idxEquiv [D : ShaAvApproxBaseV1.NNData] {X : AV} {N : ℕ} :
    ShaAvMxBaseV1.Taylor.idx (avWt X) N ≃
      @SAV.Taylor.idx (Fin (SAV.AV.g X)) (@SAV.AV.wt (savNNData D) X) N where
  toFun a := ⟨a.val, a.property⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def spurEquiv [D : ShaAvApproxBaseV1.NNData] {X : AV}
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l j k : ℕ) :
    Jets.Raw.Spur A.u (2 ^ l) (dynShape A l j).I k ≃
      Row (pGrid A.u (2 ^ l)) (@SAV.AV.wt (savNNData D) X) (dynN A l j) k :=
  ((Equiv.refl _).prodCongr (idxEquiv (D := D))).prodCongr (Equiv.refl _)

private lemma packetPoint_fromP257 [D : ShaAvApproxBaseV1.NNData] (X : AV) (l : ℕ) (x : X.pts) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (ShaAvMxBaseV1.packetPoint X l x) =
      @SAV.MX.packetPoint (savNNData D) X l x := by
  let _ : SAV.NNData := savNNData D
  change infFromP257 _ (ShaAvApproxBaseV1.Inf.add X _ _) = _
  rw [add_fromP257, lift_fromP257, paramInc_fromP257_eq]
  rfl

private lemma pathPoint_fromP257 [D : ShaAvApproxBaseV1.NNData] {σ : Type*} [Finite σ]
    (X : AV) (l : ℕ) (t : ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq (σ ⊕ Fin (SAV.AV.g X))).symm (ShaAvMxBaseV1.pathPoint X l t) =
      @SAV.MX.pathPoint (savNNData D) X σ _ l (infFromP257 (augRes_mvps_eq σ).symm t) := by
  let _ : SAV.NNData := savNNData D
  change infFromP257 _ (ShaAvApproxBaseV1.Inf.add X _ _) = _
  rw [add_fromP257, rename_fromP257, rename_fromP257, paramInc_fromP257_eq]
  rfl

private lemma frameEval_fromP257 {σ : Type*} (X : AV) (b : X.ι → ℂ) (l J : ℕ)
    (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : X.pts → ℂ) :
    ShaAvMxBaseV1.frameEval X b l J t f =
      SAV.MX.frameEval X b l J (infFromP257 (augRes_mvps_eq σ).symm t) f := rfl

private lemma packet_eq_sav [D : ShaAvApproxBaseV1.NNData] (X : AV) (b : X.ι → ℂ)
    (l J : ℕ) (x : X.pts) (f : X.pts → ℂ) :
    ShaAvMxBaseV1.packet X b l J x f =
      @SAV.MX.packet (savNNData D) X b l J x f := by
  unfold ShaAvMxBaseV1.packet SAV.MX.packet
  rw [frameEval_fromP257, packetPoint_fromP257]

private lemma currySeries_eq {σ τ R : Type*} [CommRing R] (f : MvPowerSeries (σ ⊕ τ) R) :
    ShaAvMxBaseV1.currySeries σ τ R f = MvPowerSeries.curry σ τ R f := by
  ext b a; rfl

private lemma pathPacket_eq_sav [D : ShaAvApproxBaseV1.NNData] {σ : Type*} [Finite σ]
    (X : AV) (b : X.ι → ℂ) (l J : ℕ) (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : X.pts → ℂ) :
    ShaAvMxBaseV1.pathPacket X b l J t f =
      @SAV.MX.pathPacket (savNNData D) X b σ _ l J (infFromP257 (augRes_mvps_eq σ).symm t) f := by
  unfold ShaAvMxBaseV1.pathPacket SAV.MX.pathPacket
  rw [currySeries_eq, frameEval_fromP257, pathPoint_fromP257]

private lemma staticEval_eq_sav [D : ShaAvApproxBaseV1.NNData] {ι κ : Type}
    (X : AV) (b : X.ι → ℂ) (l J N : ℕ) (g : ι → X.pts) (x : X.pts)
    (f : κ → X.pts → ℂ) (i : ι × ShaAvMxBaseV1.Taylor.idx (avWt X) N) (c : κ) :
    ShaAvMxBaseV1.staticEval X b l J N g x f i c =
      @SAV.MX.staticEval (savNNData D) X b ι κ l J N g x f (i.1, idxEquiv i.2) c := by
  change coeff i.2.val (ShaAvMxBaseV1.packet X b l J _ (f c)) =
    coeff i.2.val (@SAV.MX.packet (savNNData D) X b l J _ (f c))
  rw [packet_eq_sav]

private lemma pathEval_eq_sav [D : ShaAvApproxBaseV1.NNData] {σ : Type*} [Finite σ] {ι κ : Type}
    (X : AV) (b : X.ι → ℂ) (l J N : ℕ) (g : ι → X.pts) (x : X.pts)
    (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : κ → X.pts → ℂ)
    (i : ι × ShaAvMxBaseV1.Taylor.idx (avWt X) N) (c : κ) :
    ShaAvMxBaseV1.pathEval X b l J N g x t f i c =
      @SAV.MX.pathEval (savNNData D) X b σ _ ι κ l J N g x
        (infFromP257 (augRes_mvps_eq σ).symm t) f (i.1, idxEquiv i.2) c := by
  change coeff i.2.val (ShaAvMxBaseV1.pathPacket X b l J _ (f c)) =
    coeff i.2.val (@SAV.MX.pathPacket (savNNData D) X b σ _ l J _ (f c))
  rw [pathPacket_eq_sav, add_fromP257, lift_fromP257]

private lemma columns_eq_sav (X : AV) {l m n : ℕ} {κ : Type}
    (A : Matrix (ShaAvMxBaseV1.Atom X l m n) κ ℂ) :
    ShaAvMxBaseV1.columns X A = SAV.MX.columns X A := rfl

private lemma atomEval_eq_sav [D : ShaAvApproxBaseV1.NNData] {ι : Type}
    (X : AV) (b : X.ι → ℂ) (l m n N : ℕ) (g : ι → X.pts) (x : X.pts)
    (i : ι × ShaAvMxBaseV1.Taylor.idx (avWt X) N) (a : ShaAvMxBaseV1.Atom X l m n) :
    ShaAvMxBaseV1.atomEval X b l m n N g x i a =
      @SAV.MX.atomEval (savNNData D) X b ι l m n N g x (i.1, idxEquiv i.2) a :=
  staticEval_eq_sav X b l (m + n) N g x (ShaAvMxBaseV1.atom X l m n) i a

/-! ## Section 2: Spaces of simultaneous evaluations (MX.Path.Space) -/

section SpaceSec

variable {X : AV} (b : X.ι → ℂ) (l : ℕ)
variable {σ S : Type} (x : S → SAV.PV.Arc X.toPV (Unit ⊕ σ))

private abbrev Series (σ : Type) := MvPowerSeries (Unit ⊕ σ) ℂ

private def out (n : ℕ) (f : X.pts → ℂ) (a : MvPowerSeries Unit ℂ) (s : S) : Series σ :=
  SAV.MX.frameEval X b l n (x s) f * MvPowerSeries.rename Sum.inl a

private def space (n : ℕ) : Submodule ℂ (S → Series σ) :=
  Submodule.span ℂ { F | ∃ f ∈ X.toPV.forms (4 ^ l * n), ∃ a, F = out b l x n f a }

variable {n m : ℕ} {f : X.pts → ℂ}

private lemma out_mem (hf : f ∈ X.toPV.forms (4 ^ l * n)) (a) :
    out b l x n f a ∈ space b l x n :=
  Submodule.subset_span ⟨f, hf, a, rfl⟩

private lemma out_mul {g} (hf : f ∈ X.toPV.forms (4 ^ l * n))
    (hg : g ∈ X.toPV.forms (4 ^ l * m)) (a c) :
    out b l x n f a * out b l x m g c = out b l x (n + m) (f * g) (a * c) := by
  funext s
  rw [Pi.mul_apply, out, out, out, SAV.MX.frameEval_mul X _ _ _ hf hg, map_mul, mul_mul_mul_comm]

private lemma space_mul : space b l x n * space b l x m ≤ space b l x (n + m) := by
  rw [space, space, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨f, hf, a, rfl⟩, _, ⟨g, hg, c, rfl⟩, rfl⟩
  dsimp only
  rw [out_mul _ _ _ hf hg]
  exact out_mem b l x (by rw [mul_add]; exact PV.mul_mem hf hg) _

private lemma out_zero (x' : S → SAV.PV.Arc X.toPV (Unit ⊕ σ))
    (hf : f ∈ X.toPV.forms (4 ^ l * 0)) (a) :
    out b l x 0 f a = out b l x' 0 f a := by
  rw [mul_zero, PV.forms_zero, Submodule.mem_one] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [show algebraMap ℂ (X.pts → ℂ) c = fun _ => c from rfl]
  funext s
  simp [out, SAV.MX.frameEval]

private lemma extend_out (x' : S → SAV.PV.Arc X.toPV (Unit ⊕ σ)) (u : S → Series σ)
    (h : ∀ f ∈ X.toPV.forms (4 ^ l * n),
      u * out b l x' n f 1 ∈ space b l x m)
    (t : ℕ) (hf : f ∈ X.toPV.forms (4 ^ l * (n * t))) (a) :
    u ^ t * out b l x' (n * t) f a ∈ space b l x (m * t) := by
  induction t generalizing f with
  | zero =>
    rw [mul_zero] at hf
    rw [mul_zero, mul_zero, pow_zero, one_mul, out_zero b l x' x hf]
    exact out_mem _ _ _ hf a
  | succ t ih =>
    rw [Nat.mul_succ] at hf
    rw [Nat.mul_succ, Nat.mul_succ]
    have e : X.toPV.forms (4 ^ l * (n * t + n)) =
        X.toPV.forms (4 ^ l * (n * t)) * X.toPV.forms (4 ^ l * n) := by
      rw [PV.forms_mul, mul_add]
    rw [e] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem f hf g hg =>
      have ht := out_mul b l x' hf hg a 1
      rw [mul_one] at ht
      rw [pow_succ, ← ht, mul_mul_mul_comm]
      exact space_mul b l x (Submodule.mul_mem_mul (ih hf) (h g hg))
    | add f hf g hg ihf ihg =>
      rw [← e] at hf hg
      have ht : out b l x' (n * t + n) (f + g) a =
          out b l x' (n * t + n) f a + out b l x' (n * t + n) g a := by
        funext s
        rw [Pi.add_apply, out, out, out, SAV.MX.frameEval_add X _ _ _ _ hf hg, add_mul]
      rw [ht, mul_add]
      exact Submodule.add_mem _ ihf ihg

variable [X.Standard]

private lemma frameEval_ratio (ξ : SAV.PV.Arc X.toPV σ) (hx : SAV.MX.frame X b l ξ.base ≠ 0)
    (hf : f ∈ X.toPV.forms (4 ^ l * n)) :
    ξ.eval (f / SAV.MX.frame X b l ^ n) = SAV.MX.frameEval X b l n ξ f := by
  rw [ξ.eval_ratio hf (PV.pow_mem (SAV.MX.frame_mem X b l) n) (pow_ne_zero _ hx),
    SAV.MX.frameEval, mul_comm (4 ^ l), ξ.form_pow (SAV.MX.frame_mem X b l),
    ← Ring.inverse_pow, SAV.MX.series_inverse]

private lemma frameEval_frame (ξ : SAV.PV.Arc X.toPV σ) (hx : SAV.MX.frame X b l ξ.base ≠ 0) (k) :
    SAV.MX.frameEval X b l k ξ (SAV.MX.frame X b l ^ k) = 1 := by
  rw [SAV.MX.frameEval, mul_comm (4 ^ l), ξ.form_pow (SAV.MX.frame_mem X b l), ← mul_pow,
    ← SAV.MX.series_inverse, Ring.mul_inverse_cancel _ (ξ.unit_form.mpr hx), one_pow]

private lemma space_mono (hx : ∀ s, SAV.MX.frame X b l (x s).base ≠ 0) (h : n ≤ m) :
    space b l x n ≤ space b l x m := by
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  have e : out b l x k (SAV.MX.frame X b l ^ k) 1 = 1 := by
    funext s
    simp [out, frameEval_frame b l _ (hx s)]
  have h₁ := out_mem b l x (PV.pow_mem (SAV.MX.frame_mem X b l) k) 1
  rw [e] at h₁
  intro y hy
  simpa using space_mul b l x (Submodule.mul_mem_mul hy h₁)

end SpaceSec

/-! ## Section 3: Kernel rank and simultaneous evaluation rank bound (MX.Loc.Rank + MX.Path.Rank) -/

section RankSec

private lemma kernel_rank {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (V : Matrix ι ι ℂ) (src dst : E →ₗ[ℂ] (ι → ℂ))
    (hri : ∀ j, ∃ e, src e = Pi.single j 1 ∧ dst e = V.col j) (f : ι → E) :
    Fintype.card ι + (Matrix.of fun i j => dst (f j) i - Matrix.mulVec V (src (f j)) i).rank ≤
      Module.finrank ℂ E := by
  choose r hrs hrd using hri
  let extend (x : ι → ℂ) := ∑ i, x i • r i
  have hs x : src (extend x) = x := by
    ext
    simp [extend, hrs, Pi.single_apply]
  have hd x : dst (extend x) = Matrix.mulVec V x := by
    ext
    simp [extend, hrd, Matrix.mulVec, dotProduct, mul_comm]
  have hsurj : src.range = ⊤ := Submodule.eq_top_iff'.mpr fun x => ⟨_, hs x⟩
  rw [Matrix.rank_eq_finrank_span_cols, ← src.finrank_range_add_finrank_ker, hsurj]
  apply Nat.add_le_add (by simp)
  refine le_trans ?_ (Submodule.finrank_map_le dst src.ker)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine ⟨f j - extend (src (f j)),
    by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hs, sub_self], ?_⟩
  rw [map_sub, hd]
  rfl

variable {X : AV} (b : X.ι → ℂ) (l n : ℕ)
variable {σ G : Type} (x : Bool × G → SAV.PV.Arc X.toPV (Unit ⊕ σ))
variable {w : σ → ℕ} {N k : ℕ}

private def Comes (V : Bool → Matrix (Row G w N k) (Row G w N k) ℂ) : Prop :=
  ∀ j, ∃ F ∈ space b l x n, ∀ d i, V d i j = coeff (key i) (F (d, i.1.1))

private def output (e : Fin k → X.toPV.forms (4 ^ l * n)) (s : Bool × G) : Series σ :=
  ∑ i : Fin k, SAV.MX.frameEval X b l n (x s) (e i) * MvPowerSeries.X (.inl ()) ^ i.val

private def readOut (d : Bool) :
    (Fin k → X.toPV.forms (4 ^ l * n)) →ₗ[ℂ] (Row G w N k → ℂ) where
  toFun e i := coeff (key i) (output b l n x e (d, i.1.1))
  map_add' e e' := by
    have h s : output b l n x (e + e') s =
        output b l n x e s + output b l n x e' s := by
      simp only [output, Pi.add_apply, Submodule.coe_add,
        SAV.MX.frameEval_add X _ _ _ _ (e _).property (e' _).property, add_mul,
        Finset.sum_add_distrib]
    ext
    simp [h]
  map_smul' c e := by
    have h s : output b l n x (c • e) s = c • output b l n x e s := by
      simp only [output, Pi.smul_apply, Submodule.coe_smul_of_tower,
        SAV.MX.frameEval_smul X _ _ _ _ _ (e _).property, smul_mul_assoc, Finset.smul_sum]
    ext
    simp [h]

private lemma remainder (a : MvPowerSeries Unit ℂ) (k : ℕ) :
    ∃ c : Fin k → ℂ, MvPowerSeries.X () ^ k ∣
      a - ∑ i, c i • MvPowerSeries.X () ^ i.val := by
  refine ⟨fun i => coeff (Finsupp.single () i.val) a, X_pow_dvd_iff.mpr fun d hd => ?_⟩
  rw [map_sub, map_sum, Finset.sum_eq_single_of_mem (⟨_, hd⟩ : Fin k) (Finset.mem_univ _)]
  · dsimp only
    rw [coeff_smul, coeff_X_pow, show Finsupp.single () (d ()) = d by ext; simp,
      if_pos rfl, mul_one, sub_self]
  intro i _ hi
  rw [coeff_smul, coeff_X_pow, if_neg, mul_zero]
  intro h
  exact hi (Fin.ext (by change _ = d (); rw [h, Finsupp.single_eq_same]))

private lemma code (w : σ → ℕ) (N k : ℕ) {F} (h : F ∈ space b l x n) :
    ∃ e : Fin k → X.toPV.forms (4 ^ l * n), ∀ (d : Bool) (i : Row G w N k),
      coeff (key i) (F (d, i.1.1)) = readOut b l n x d e i := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨e, he⟩ := h₁
    obtain ⟨e', he'⟩ := h₂
    exact ⟨e + e', by simp [he, he']⟩
  | smul c _ _ h =>
    obtain ⟨e, he⟩ := h
    exact ⟨c • e, by simp [he]⟩
  | mem _ h =>
    obtain ⟨f, hf, a, rfl⟩ := h
    obtain ⟨c, hc⟩ := remainder a k
    let e : Fin k → X.toPV.forms (4 ^ l * n) := fun i => ⟨c i • f, Submodule.smul_mem _ _ hf⟩
    refine ⟨e, fun d i => ?_⟩
    change _ = coeff _ (output b l n x e _)
    rw [← sub_eq_zero, ← map_sub]
    refine X_pow_dvd_iff.mp ?_ _ (visible_key i).probe
    have hr := map_dvd (MvPowerSeries.rename (Sum.inl (β := σ))) hc
    rw [map_pow, rename_X, map_sub, map_sum] at hr
    convert dvd_mul_of_dvd_right hr (SAV.MX.frameEval X b l n (x (d, i.1.1)) f) using 1
    simp only [out, output, mul_sub, Finset.mul_sum, map_smul, map_pow, rename_X, e,
      SAV.MX.frameEval_smul X _ _ _ _ _ hf, smul_mul_assoc, mul_smul_comm]

private lemma comes_code {b : X.ι → ℂ} {l n : ℕ}
    {x : Bool × G → SAV.PV.Arc X.toPV (Unit ⊕ σ)}
    {V : Bool → Matrix (Row G w N k) (Row G w N k) ℂ}
    (h : Comes b l n x V) (j) :
    ∃ e : Fin k → X.toPV.forms (4 ^ l * n), ∀ d, readOut b l n x d e = (V d).col j := by
  obtain ⟨_, hf, hj⟩ := h j
  obtain ⟨e, he⟩ := code b l n x w N k hf
  exact ⟨e, fun d => funext fun i => (he d i).symm.trans (hj d i).symm⟩

private lemma rank_bound {b : X.ι → ℂ} {l n : ℕ}
    {x : Bool × G → SAV.PV.Arc X.toPV (Unit ⊕ σ)}
    [Fintype (Row G w N k)] [DecidableEq (Row G w N k)]
    {V U : Bool → Matrix (Row G w N k) (Row G w N k) ℂ}
    (hV : Comes b l n x V) (hU : Comes b l n x U) (hid : V false = 1) :
    Fintype.card (Row G w N k) + (U true - V true * U false).rank ≤
      k * Module.finrank ℂ (X.toPV.forms (4 ^ l * n)) := by
  let read : Bool → (Fin k → X.toPV.forms (4 ^ l * n)) →ₗ[ℂ] (Row G w N k → ℂ) :=
    readOut b l n x
  choose e he using comes_code hU
  have hi (j) : ∃ f, read false f = Pi.single j 1 ∧ read true f = (V true).col j := by
    obtain ⟨f, hf⟩ := comes_code hV j
    refine ⟨f, (hf false).trans ?_, hf true⟩
    ext i
    simp [hid, Matrix.one_apply, Pi.single_apply]
  have h := kernel_rank (V true) (read false) (read true) hi e
  simp only [read, he, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  exact h

end RankSec

/-! ## Section 4: Side operators and invertible probe-change operators (MX.Path.Side) -/

section SideSec

private structure Side (K : Amb) (G σ : Type) where
  var : Unit ⊕ σ → MvPowerSeries (Unit ⊕ σ) ℂ
  subst : HasSubst var
  adm_var i : SAV.Adm K (var i)
  fac : G → MvPowerSeries (Unit ⊕ σ) ℂ
  adm_fac g : SAV.Adm K (fac g)

namespace Side

variable {K : Amb} {G σ : Type} (s : Side K G σ) (w : σ → ℕ)

def op (t : ℕ) (g : G) : Op (Unit ⊕ σ) ℂ :=
  (LinearMap.mulLeft ℂ (s.fac g ^ t)).comp (substAlgHom s.subst).toLinearMap

lemma op_apply (t : ℕ) (g : G) (f) :
    s.op t g f = s.fac g ^ t * MvPowerSeries.subst s.var f := by
  simp [op]

lemma op_monomial (t : ℕ) (g : G) (d) :
    s.op t g (monomial d 1) = s.fac g ^ t * d.prod (fun i n => s.var i ^ n) := by
  rw [op_apply, subst_monomial s.subst, map_one, one_mul]

def mat (N k t : ℕ) := block w N k (s.op t)

variable [Finite σ]

lemma mem [SAV.AdmKit] [NumberField K] (N k t : ℕ) (x y) : s.mat w N k t x y ∈ K := by
  classical
  rw [mat, block_apply]
  split
  · rw [op_monomial]
    exact (((s.adm_fac _).pow _).mul
      (SAV.Adm.prod (fun i _ => (s.adm_var i).pow _))).mem _
  exact K.zero_mem

lemma bound [Finite G] (hw : ∀ i, 0 < w i) :
    ∃ A : Slack, ∀ N k t (v : World) x y,
      v.v (s.mat w N k t x y) ≤ A.toFun v ^ (t + 2 * (k + N)) := by
  classical
  obtain ⟨A, hA⟩ := SAV.Adm.uniform (K := K) (f := Sum.elim s.var s.fac)
    (by rintro (i | g); exact s.adm_var i; exact s.adm_fac g)
  refine ⟨A, fun N k t v x y => ?_⟩
  rw [mat, block_apply]
  split
  swap
  · rw [map_zero]; exact pow_nonneg (Sl.nonneg A v) _
  rw [op_monomial]
  have h := (((hA v (.inr x.1.1)).pow t).mul
    (v.gauss_prod (key y).support (fun i _ => (hA v (.inl i)).pow (key y i)))).coeff_uniform
    (inv_pos.mpr (Sl.pos A v)) (key x)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (Sl.pos A v) _),
    Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add] at h
  refine h.trans (pow_le_pow_right₀ (Sl.one_le A v) ?_)
  change t + Finsupp.degree (key y) + Finsupp.degree (key x) ≤ _
  have := degree_key_le hw x
  have := degree_key_le hw y
  omega

end Side

private structure ProbeSide (K : Amb) (G σ : Type) where
  change : Change K
  fac : G → MvPowerSeries (Unit ⊕ σ) ℂ
  adm_fac g : SAV.Adm K (fac g)
  unit g : IsUnit (fac g)

namespace ProbeSide

variable [SAV.AdmKit] {K : Amb} [NumberField K] {G σ : Type} [Finite σ]
variable (s : ProbeSide K G σ) (w : σ → ℕ) (N k t : ℕ)

def side : Side K G σ where
  var := s.change.extVar σ
  subst := s.change.hs_extVar σ
  adm_var := s.change.extVar_adm σ
  fac := s.fac
  adm_fac := s.adm_fac

def symm : ProbeSide K G σ where
  change := s.change.symm
  fac g := subst (s.change.symm.extVar σ) (Ring.inverse (s.fac g))
  adm_fac g := (s.adm_fac g).inverse.subst (s.change.symm.hs_extVar σ)
    (s.change.symm.extVar_adm σ)
  unit g := by
    rw [← substAlgHom_apply (s.change.symm.hs_extVar σ)]
    exact IsUnit.map _ (IsUnit.of_mul_eq_one _ (Ring.inverse_mul_cancel _ (s.unit g)))

lemma tracks (g : G) : Tracks (· ≤ ·) (s.side.op t g) :=
  Tracks.comp (fun _ _ _ h₁ h₂ => le_trans h₁ h₂) (Tracks.mulLeft _) (s.change.tracks σ)

lemma op_apply (g : G) (f) :
    s.side.op t g f = s.fac g ^ t * subst (s.change.extVar σ) f :=
  s.side.op_apply ..

lemma support (x y) (h : s.side.mat w N k t x y ≠ 0) :
    x.1.1 = y.1.1 ∧ x.2 ≤ y.2 := by
  obtain ⟨hg, hle⟩ := block_support _ (s.tracks t) h
  have hp := hle (.inl ())
  rw [key_inl, key_inl] at hp
  exact ⟨hg, Fin.rev_le_rev.mp hp⟩

variable [Fintype (Row G w N k)]

lemma action {ι : Type*} (V : Matrix (Row G w N k) ι ℂ)
    (x : Row G w N k) (y : ι) (f : MvPowerSeries (Unit ⊕ σ) ℂ)
    (hv : ∀ z, x.1.1 = z.1.1 → V z y = coeff (key z) f) :
    (s.side.mat w N k t * V) x y =
      coeff (key x) (s.fac x.1.1 ^ t * subst (s.change.extVar σ) f) := by
  rw [Matrix.mul_apply, ← op_apply]
  exact block_exact _ (s.tracks t) x (V · y) f hv

variable [DecidableEq (Row G w N k)]

lemma mul_symm : s.side.mat w N k t * s.symm.side.mat w N k t = 1 := by
  rw [Side.mat, Side.mat, block_mul _ _ (s.tracks t), ← block_id]
  apply congrArg
  funext g
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply, op_apply, op_apply]
  change _ * subst _ (subst (s.change.symm.extVar σ) (Ring.inverse (s.fac g)) ^ t *
    subst (s.change.symm.extVar σ) f) = f
  rw [subst_mul (s.change.hs_extVar σ), subst_pow (s.change.hs_extVar σ),
    s.change.subst_subst_extVar, s.change.subst_subst_extVar,
    ← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (s.unit g), one_pow, one_mul]

lemma isUnit : IsUnit (s.side.mat w N k t) :=
  IsUnit.of_mul_eq_one _ (s.mul_symm w N k t)

end ProbeSide

end SideSec

/-! ## Section 5: Packet-variable shear (MX.Path.Shear) -/

section ShearSec

open Finsupp

private structure Shear (K : Amb) (σ : Type) where
  dst : σ → MvPowerSeries (Unit ⊕ σ) ℂ
  cc i : constantCoeff (dst i) = 0
  adm i : SAV.Adm K (dst i)
  init i : subst (Sum.elim (fun _ => 0) MvPowerSeries.X) (dst i) =
    (MvPowerSeries.X i : MvPowerSeries σ ℂ)

namespace Shear

variable {K : Amb} {σ : Type} (G : Type) (s : Shear K σ)

def var : Unit ⊕ σ → MvPowerSeries (Unit ⊕ σ) ℂ :=
  Sum.elim (fun i => MvPowerSeries.X (.inl i)) s.dst

lemma hs [Finite σ] : HasSubst s.var :=
  hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp [var, s.cc])

variable (w : σ → ℕ) (e : ℕ)

def load (d : Unit ⊕ σ →₀ ℕ) : ℝ :=
  (Path.packet d).weight w / (e : ℝ) + d (.inl ())

structure Step (b d : Unit ⊕ σ →₀ ℕ) : Prop where
  probe : b (.inl ()) ≤ d (.inl ())
  eq : b (.inl ()) = d (.inl ()) → b = d
  load : load w e b ≤ load w e d

lemma load_add (a b : Unit ⊕ σ →₀ ℕ) :
    load w e (a + b) = load w e a + load w e b := by
  rw [load, load, load,
    show Path.packet (a + b) = Path.packet a + Path.packet b from Finsupp.ext (fun _ => rfl)]
  rw [map_add, Nat.cast_add, add_div, Finsupp.add_apply, Nat.cast_add, add_add_add_comm]

variable {w e}

lemma Step.refl (b) : Step w e b b := ⟨le_rfl, fun _ => rfl, le_rfl⟩

lemma Step.add {b d b' d'} (h : Step w e b d) (h' : Step w e b' d') :
    Step w e (b + b') (d + d') where
  probe := Nat.add_le_add h.probe h'.probe
  eq he := by
    rw [Finsupp.add_apply, Finsupp.add_apply] at he
    have := h.probe
    have := h'.probe
    rw [h.eq (by omega), h'.eq (by omega)]
  load := by rw [load_add, load_add]; exact add_le_add h.load h'.load

variable [Finite σ]

lemma step_var (he : 0 < e) (hw : ∀ i, w i ≤ e)
    (i : Unit ⊕ σ) (d) (hd : coeff d (s.var i) ≠ 0) :
    Step w e (single i 1) d := by
  classical
  cases i with
  | inl i =>
    rw [eq_of_coeff_monomial_ne_zero hd]
    exact .refl _
  | inr i =>
    change coeff d (s.dst i) ≠ 0 at hd
    by_cases hz : d (.inl ()) = 0
    · rw [show d = sumElim 0 (Path.packet d) by ext (_ | _) <;> simp [hz]] at hd ⊢
      rw [← coeff_subst_zero_inl, s.init] at hd
      rw [eq_of_coeff_monomial_ne_zero hd]
      simpa using Step.refl (w := w) (e := e) (single (.inr i) 1)
    have hp : single (Sum.inr i) (1 : ℕ) (Sum.inl ()) < d (.inl ()) := by
      simpa using Nat.pos_of_ne_zero hz
    refine ⟨hp.le, fun h => (hp.ne h).elim, le_trans (b := 1) ?_ ?_⟩
    · rw [load, show Path.packet (single (.inr i) 1) = single i 1 by ext; simp [single_apply]]
      simpa [weight_single] using
        (div_le_one (Nat.cast_pos.mpr he)).mpr (Nat.cast_le.mpr (hw i) : (_ : ℝ) ≤ _)
    unfold load
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)

variable [SAV.AdmKit] [NumberField K]

def side : Side K G σ where
  var := s.var
  subst := s.hs
  adm_var := by
    rintro (i | i)
    · exact SAV.Adm.X _
    · exact s.adm i
  fac _ := 1
  adm_fac _ := SAV.Adm.one

variable {G}

lemma op_apply (g : G) (f) :
    (s.side G).op 0 g f = subst s.var f := by
  rw [Side.op_apply, pow_zero, one_mul]; rfl

variable (he : 0 < e) (hw : ∀ i, w i ≤ e)
include he hw

lemma tracks (g : G) : Tracks (Step w e) ((s.side G).op 0 g) := by
  rw [show (s.side G).op 0 g = (substAlgHom s.hs).toLinearMap by
    apply LinearMap.ext; intro f; simp [op_apply]]
  exact Tracks.subst _ (.refl _) (fun a b => a.add b) (s.step_var he hw)

omit he hw [SAV.AdmKit] in
private lemma rev_weight {k : ℕ} {a b : ℝ} {i j : Fin k}
    (h : a + i.rev.val ≤ b + j.rev.val) :
    a + j.val ≤ b + i.val := by
  have hs (x : Fin k) : (x.val : ℝ) + x.rev.val + 1 = k := by
    exact_mod_cast (show x.val + x.rev.val + 1 = k by simp; omega)
  linarith [hs i, hs j]

variable {N k : ℕ}

lemma support (x y : Row G w N k) (h : (s.side G).mat w N k 0 x y ≠ 0) :
    x = y ∨ x.1.1 = y.1.1 ∧ x.2 < y.2 ∧
      y.1.2.val.weight w / (e : ℝ) + x.2.val ≤ x.1.2.val.weight w / (e : ℝ) + y.2.val := by
  obtain ⟨hg, hs⟩ := block_support _ (s.tracks he hw) h
  rcases hs.probe.eq_or_lt with heq | hlt
  · exact .inl (key_ext hg (hs.eq heq).symm)
  rw [key_inl, key_inl] at hlt
  exact .inr ⟨hg, Fin.rev_lt_rev.mp hlt, rev_weight (by
    simpa only [load, key_packet, key_inl] using hs.load)⟩

lemma overflow [Fintype (Row G w N k)] (V : Matrix (Row G w N k) (Row G w N k) ℂ)
    (x y : Row G w N k) (f : MvPowerSeries (Unit ⊕ σ) ℂ)
    (hf : MvPowerSeries.X (.inl ()) ^ y.2.rev.val ∣ f)
    (hv : ∀ z, x.1.1 = z.1.1 → V z y = coeff (key z) f)
    (hne : coeff (key x) (subst s.var f) ≠ ((s.side G).mat w N k 0 * V) x y) :
    x.2 ≤ y.2 ∧
      (N + 1 : ℝ) / e + x.2.val ≤ x.1.2.val.weight w / (e : ℝ) + y.2.val := by
  rw [← s.op_apply x.1.1, Matrix.mul_apply] at hne
  obtain ⟨d, hnv, hd, hs⟩ := block_error _ (s.tracks he hw) x (V · y) f hv hne
  have hlow : y.2.rev.val ≤ d (.inl ()) :=
    le_of_not_gt (fun h => hd (X_pow_dvd_iff.mp hf d h))
  have hhigh := hs.probe
  rw [key_inl] at hhigh
  have hp : N + 1 ≤ (Path.packet d).weight w :=
    lt_of_not_ge (fun h => hnv ⟨h, hhigh.trans_lt x.2.rev.isLt⟩)
  refine ⟨Fin.rev_le_rev.mp (hlow.trans hhigh), rev_weight ?_⟩
  have hload := hs.load
  rw [load, load, key_packet, key_inl] at hload
  exact le_trans (add_le_add
    (div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity))
    (Nat.cast_le.mpr hlow)) hload

end Shear

end ShearSec

/-! ## Section 6: Translating waves of evaluations (MX.Path.Translate) -/

section TranslateSec

variable {X : AV} (b : X.ι → ℂ) (l n : ℕ)
variable {σ S : Type} (x : S → SAV.PV.Arc X.toPV (Unit ⊕ σ)) (y : SAV.PV.Arc X.toPV Unit)

private def moved (s : S) : SAV.PV.Arc X.toPV (Unit ⊕ σ) :=
  x s + y.rename (Sum.inl (β := σ))

private def site (s : S) : (X.toPV.prod X.toPV).Arc (Unit ⊕ σ) :=
  (x s).pair (y.rename Sum.inl)

private def Good (G : (X.toPV.prod X.toPV).pts → ℂ) : Prop :=
  (∀ s, (X.toPV.prod X.toPV).RegAt (site x y s).base G) ∧
  (fun s => (site x y s).eval G) ∈ space b l x n

variable [X.Standard] (hx : ∀ s, SAV.MX.frame X b l (x s).base ≠ 0)

include hx in
private lemma good_pure {f g : X.pts → ℂ} (hf : f ∈ X.toPV.forms (4 ^ l * n))
    (hg : X.toPV.RegAt y.base g) :
    Good b l n x y
      ((fun p : (X.toPV.prod X.toPV).pts => (f / SAV.MX.frame X b l ^ n) p.1) *
       (fun p : (X.toPV.prod X.toPV).pts => g p.2)) := by
  let P := X.toPV.prod X.toPV
  let F : X.pts → ℂ := f / SAV.MX.frame X b l ^ n
  have hr (s) : X.toPV.RegAt (x s).base F :=
    PV.regAt_div hf (PV.pow_mem (SAV.MX.frame_mem X b l) n) (pow_ne_zero _ (hx s))
  have h₁ (s) : P.RegAt (site x y s).base (fun p : P.pts => F p.1) :=
    PV.RegAt.comp (hr s) (PV.Reg.fst X.toPV X.toPV)
  have h₂ (s) : P.RegAt (site x y s).base (fun p : P.pts => g p.2) :=
    PV.RegAt.comp hg (PV.Reg.snd X.toPV X.toPV)
  refine ⟨fun s => (h₁ s).mul (h₂ s), ?_⟩
  convert out_mem b l x hf (y.eval g) using 1
  funext s
  have h1e : (site x y s).eval (fun p : P.pts => F p.1) = (site x y s).fst.eval F :=
    ((site x y s).push_eval (PV.Reg.fst X.toPV X.toPV) (hr s)).symm
  have h2e : (site x y s).eval (fun p : P.pts => g p.2) = (site x y s).snd.eval g :=
    ((site x y s).push_eval (PV.Reg.snd X.toPV X.toPV) hg).symm
  change (site x y s).eval ((fun p : P.pts => F p.1) * (fun p : P.pts => g p.2)) = _
  rw [SAV.PV.Inf.eval_mul _ (h₁ s) (h₂ s), h1e, h2e,
    site, SAV.PV.Inf.pair_fst, SAV.PV.Inf.pair_snd, SAV.PV.Inf.rename_eval, out]
  unfold F
  rw [frameEval_ratio b l _ (hx s) hf]

include hx in
private lemma good_split {D : ℕ} {H : X.pts → ℂ}
    (hH : H ∈ X.toPV.forms D) (hy : H y.base ≠ 0)
    {G : (X.toPV.prod X.toPV).pts → ℂ}
    (h : G ∈ Submodule.span ℂ {g : (X.toPV.prod X.toPV).pts → ℂ |
      ∃ v ∈ X.toPV.forms (4 ^ l * n), ∃ w ∈ X.toPV.forms D,
        g = fun p => v p.1 * w p.2}) :
    Good b l n x y
      (G * ((fun p : (X.toPV.prod X.toPV).pts => SAV.MX.frame X b l p.1 ^ n) *
        (fun p : (X.toPV.prod X.toPV).pts => H p.2))⁻¹) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, hv, w, hw, rfl⟩ := h
    convert good_pure b l n x y hx hv (PV.regAt_div hw hH hy) using 1
    funext p
    simp [div_eq_mul_inv]
    ring
  | zero =>
    rw [zero_mul]
    refine ⟨fun _ => PV.RegAt.const 0, ?_⟩
    simp only [SAV.PV.Inf.eval_zero]
    exact (space b l x n).zero_mem
  | add _ _ _ _ h₁ h₂ =>
    rw [add_mul]
    refine ⟨fun s => (h₁.1 s).add (h₂.1 s), ?_⟩
    simp only [SAV.PV.Inf.eval_add _ (h₁.1 _) (h₂.1 _)]
    exact (space b l x n).add_mem h₁.2 h₂.2
  | smul c _ _ ih =>
    rw [smul_mul_assoc]
    refine ⟨fun s => (PV.RegAt.const c).mul (ih.1 s), ?_⟩
    simp only [SAV.PV.Inf.eval_smul _ c (ih.1 _)]
    exact (space b l x n).smul_mem c ih.2

private def fee (l n : ℕ) := 4 ^ l * n + (4 ^ l - 1)

private def topDeg (m : ℕ) := m * (m + 1)

private def corr (h f : X.pts → ℂ) : (X.toPV.prod X.toPV).pts → ℂ :=
  (fun p : (X.toPV.prod X.toPV).pts => X.shift (fee l n) p.1 p.2 *
    (f * h ^ (4 ^ l - 1)) (p.1 + p.2) * h (p.1 - fee l n • p.2)) *
    ((fun p : (X.toPV.prod X.toPV).pts => SAV.MX.frame X b l p.1 ^ (n + 1)) *
      (fun p : (X.toPV.prod X.toPV).pts => h p.2 ^ topDeg (fee l n)))⁻¹

variable [SAV.ShiftLaw] {h : X.pts → ℂ} (hh : h ∈ X.toPV.forms 1) (hy : h y.base ≠ 0)

include hx hh hy in
private lemma good_corr {f} (hf : f ∈ X.toPV.forms (4 ^ l * n)) :
    Good b l (n + 1) x y (corr b l n h f) := by
  have hm : fee l n + 1 = 4 ^ l * (n + 1) := by
    rw [fee, Nat.mul_succ, add_assoc, Nat.sub_add_cancel (one_le_pow₀ (by decide))]
  have hp (k) : h ^ k ∈ X.toPV.forms k := by simpa using PV.pow_mem hh k
  refine good_split b l (n + 1) x y hx (hp _) (pow_ne_zero _ hy) ?_
  rw [← hm]
  exact SAV.ShiftLaw.split X (PV.mul_mem hf (hp _)) hh

private def wave (h f : X.pts → ℂ) (s : S) := (site x y s).eval (corr b l n h f)

variable (hz : ∀ s, SAV.MX.frame X b l (moved x y s).base ≠ 0)

include hx hh hy hz in
private lemma wave_block {f} (hf : f ∈ X.toPV.forms (4 ^ l * n)) :
    wave b l n x y h (SAV.MX.frame X b l ^ n) * out b l (moved x y) n f 1 ∈
      space b l x (n + 1) := by
  have hc := good_corr b l n x y hx hh hy hf
  convert hc.2 using 1
  funext s
  let F : X.pts → ℂ := SAV.MX.frame X b l ^ n
  have hF : F ∈ X.toPV.forms (4 ^ l * n) := PV.pow_mem (SAV.MX.frame_mem X b l) n
  let R (g : X.pts → ℂ) : (X.toPV.prod X.toPV).pts → ℂ :=
    (g / F) ∘ fun p : (X.toPV.prod X.toPV).pts => p.1 + p.2
  let t := site x y s
  have pair {g} (hg : g ∈ X.toPV.forms (4 ^ l * n)) :
      (X.toPV.prod X.toPV).RegAt t.base (R g) ∧
      t.eval (R g) = SAV.MX.frameEval X b l n (moved x y s) g := by
    have hr : X.toPV.RegAt (moved x y s).base (g / F) :=
      PV.regAt_div hg hF (pow_ne_zero _ (hz s))
    exact ⟨hr.comp (φ := fun p : (X.toPV.prod X.toPV).pts => p.1 + p.2) (x := t.base) X.reg_add,
      (t.push_eval X.reg_add hr).symm.trans (frameEval_ratio b l _ (hz s) hg)⟩
  have e : corr b l n h F * R f = corr b l n h f * R F := by
    funext p
    simp [corr, R, div_eq_mul_inv]
    ring
  have ht := congrArg t.eval e
  rw [t.eval_mul ((good_corr b l n x y hx hh hy hF).1 s) (pair hf).1,
    t.eval_mul (hc.1 s) (pair hF).1, (pair hf).2, (pair hF).2,
    frameEval_frame b l _ (hz s), mul_one] at ht
  rw [Pi.mul_apply, out, map_one, mul_one]
  exact ht

include hx hy hz in
private lemma wave_unit (s : S) (h₁ : h (moved x y s).base ≠ 0)
    (h₂ : h ((x s).base - fee l n • y.base) ≠ 0) :
    IsUnit (wave b l n x y h (SAV.MX.frame X b l ^ n) s) := by
  rw [wave, SAV.PV.Inf.unit_eval]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (SAV.ShiftLaw.ne X _ _ _)
      (mul_ne_zero (pow_ne_zero _ (hz s)) (pow_ne_zero _ h₁))) h₂)
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ (hx s)) (pow_ne_zero _ hy)))

variable {K : Amb} (hX : X.Defined K) (hb : ∀ i, b i ∈ K)

include hX hb in
private lemma corr_act (g : AutC) (hg : Fixes g K)
    (hhg : ∀ z, h (X.toPV.act g z) = g (h z)) (p : (X.toPV.prod X.toPV).pts) :
    corr b l n h (SAV.MX.frame X b l ^ n) ((X.toPV.prod X.toPV).act g p) =
      g (corr b l n h (SAV.MX.frame X b l ^ n) p) := by
  have hs := hX hg
  have hF (z) : SAV.MX.frame X b l (X.toPV.act g z) = g (SAV.MX.frame X b l z) :=
    SAV.MX.frame_act hs (fun i => hg _ (hb i)) l z
  have hactp : (X.toPV.prod X.toPV).act g p = (X.toPV.act g p.1, X.toPV.act g p.2) :=
    hs.toStable.act_prod hs.toStable p
  simp only [corr, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
  rw [hactp]
  simp only [map_mul, map_inv₀, map_pow, SAV.ShiftLaw.equivariant X hs,
    ← AVX.stable_act_add X hs, ← AVX.stable_act_sub X hs, ← AVX.stable_act_nsmul X hs, hhg, hF]

omit [X.Standard] [SAV.ShiftLaw] in
include hX in
private lemma avoids (A : Set X.pts) (hA : A.Finite) :
    ∃ h ∈ X.toPV.forms 1, (∀ g, Fixes g K → ∀ z, h (X.toPV.act g z) = g (h z)) ∧
      ∀ z ∈ A, h z ≠ 0 := by
  classical
  let L := Submodule.span ℚ (Set.range X.toPV.var)
  haveI : Finite A := hA
  let e (z : A) : L →ₗ[ℚ] ℂ := ⟨⟨fun f => f.1 z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hp (z) : LinearMap.ker (e z) ≠ ⊤ := by
    intro h
    let f : L := ⟨X.toPV.var (X.toPV.lead z), Submodule.subset_span (Set.mem_range_self _)⟩
    have h₁ : f ∈ LinearMap.ker (e z) := by rw [h]; trivial
    exact one_ne_zero ((PV.coord_lead X.toPV z).symm.trans h₁)
  obtain ⟨⟨f, hf⟩, he⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hp
  have hL : L ≤ (X.toPV.forms 1).restrictScalars ℚ :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact PV.var_mem X.toPV i)
  refine ⟨f, hL hf, fun g hg z => ?_, fun z hz => he ⟨z, hz⟩⟩
  clear he
  induction hf using Submodule.span_induction with
  | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact (hX hg).toStable.coord_act _ _
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ ih => simp [ih, Rat.smul_def]

include hx hz hX hb in
private lemma translate [Finite σ] [Finite S] [SAV.AdmKit] [NumberField K]
    (hxA : ∀ s, (x s).Adm K) (hyA : y.Adm K) :
    ∃ u : S → Series σ, (∀ s, SAV.Adm K (u s)) ∧ (∀ s, IsUnit (u s)) ∧
      ∀ t, ∀ f ∈ X.toPV.forms (4 ^ l * (n * t)), ∀ a,
        u ^ t * out b l (moved x y) (n * t) f a ∈ space b l x ((n + 1) * t) := by
  let A := insert y.base (Set.range (fun s => (moved x y s).base) ∪
    Set.range fun s => (x s).base - fee l n • y.base)
  obtain ⟨h, hh, hact, hn⟩ := avoids hX A
    (((Set.finite_range _).union (Set.finite_range _)).insert _)
  have hy : h y.base ≠ 0 := hn _ (Set.mem_insert ..)
  have hXpv : X.toPV.Defined K := fun _ hg => (hX hg).toStable
  refine ⟨wave b l n x y h (SAV.MX.frame X b l ^ n), fun s => ?_, fun s => ?_, ?_⟩
  · exact ((hxA s).pair (hyA.rename Sum.inl)).eval (PV.Defined.prod hXpv hXpv)
      (fun g hg => corr_act b l n hX hb g hg (hact g hg))
  · exact wave_unit b l n x y hx hy hz s
      (hn _ (.inr (.inl ⟨s, rfl⟩))) (hn _ (.inr (.inr ⟨s, rfl⟩)))
  · intro t f hf
    exact extend_out b l x _ _
      (fun _ => wave_block b l n x y hx hh hy hz) t hf

end TranslateSec

/-! ## Section 7: Size, Dimension, and Forward/Reindex Helpers (MX.{Sizes,Dimension,Loc.Rows,Path.Forward}) -/

section HelpersSec

private lemma exp_1e100_gt : (10 : ℝ) ^ (12 : ℕ) ≤ Real.exp 1e100 := by
  have h1 : (10 : ℝ) ^ (12 : ℕ) ≤ (Real.exp 3) ^ (12 : ℕ) := by
    apply pow_le_pow_left₀ (by norm_num)
    have h2 : (2.71828 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    calc (10 : ℝ) ≤ (2.71828 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  refine h1.trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by norm_num)

private lemma pv_t_ge_pow (u : ParamV) : (10 : ℝ) ^ (12 : ℕ) ≤ u.t :=
  exp_1e100_gt.trans u.base.t_big

private lemma pv_L_ge_t (u : ParamV) : (u.t : ℝ) ≤ u.L := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL : u.L = 100 * (u.t : ℝ) * Real.log 2 := by
    unfold ParamV.L Param.L Param.h Param.X
    rw [param_r_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  rw [hL]
  have ht : (0 : ℝ) ≤ u.t := Nat.cast_nonneg _
  nlinarith

private lemma pv_L_le_100t (u : ParamV) : u.L ≤ 100 * (u.t : ℝ) := by
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hL : u.L = 100 * (u.t : ℝ) * Real.log 2 := by
    unfold ParamV.L Param.L Param.h Param.X
    rw [param_r_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  rw [hL]
  have ht : (0 : ℝ) ≤ u.t := Nat.cast_nonneg _
  nlinarith

private lemma pv_L_ge_pow (u : ParamV) : (10 : ℝ) ^ (12 : ℕ) ≤ u.L :=
  (pv_t_ge_pow u).trans (pv_L_ge_t u)

private lemma pv_L_pos (u : ParamV) : 0 < u.L :=
  lt_of_lt_of_le (by positivity) (pv_L_ge_pow u)

private lemma pv_dim_le_L (u : ParamV) : (u.dim : ℝ) ≤ u.L := by
  have h : u.dim ≤ stepsAux u.dim := by
    unfold stepsAux Param.B
    have hd := u.dim_pos
    nlinarith
  have hY : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast h.trans u.steps_bound
  exact hY.trans ((Nat.cast_le.mpr (pv_Y_le_t u)).trans (pv_L_ge_t u))

private lemma pv_L_sq_le_P (u : ParamV) : u.L ^ 2 ≤ u.P := by
  have hL : u.L ≤ 100 * (u.t : ℝ) := pv_L_le_100t u
  have ht : (10 : ℝ) ^ (12 : ℕ) ≤ u.t := pv_t_ge_pow u
  have htpos : (0 : ℝ) < u.t := Nat.cast_pos.mpr (pv_t_pos u)
  have h1 : u.L ^ 2 ≤ (100 * (u.t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (pv_L_pos u).le hL 2
  have h2 : (100 * (u.t : ℝ)) ^ 2 ≤ Real.exp ((u.t : ℝ) / 2) := by
    have hlin : 100 * (u.t : ℝ) ≤ Real.exp ((u.t : ℝ) / 4) := by
      have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ (u.t : ℝ) / 4 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one, Nat.cast_ofNat] at hexp
      nlinarith only [hexp, ht]
    calc (100 * (u.t : ℝ)) ^ 2
        ≤ (Real.exp ((u.t : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
      _ = Real.exp ((u.t : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp ((u.t : ℝ) / 2) ≤ u.X := by
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hX : u.X = Real.exp ((u.t : ℝ) * Real.log 2) := by
      unfold ParamV.X Param.X
      rw [param_r_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hX]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlog, htpos])
  have h4 : u.X ≤ u.P := by
    rw [pv_P_eq]
    exact le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (param_X_ge_two u.base)) (by omega)
  exact h1.trans (h2.trans (h3.trans h4))

private lemma dynT_full {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)
    {l : ℕ} (hl : 2 ^ l = A.u.D) :
    A.u.P ^ (200 * Param.A) ≤ dynT A l := by
  unfold dynT
  rw [ite_eq_left hl]
  exact Nat.le_ceil _

private lemma div_one_pow_pos {P : ℝ} (hP : (2 : ℝ) ≤ P) (n : ℕ) : 0 < 1 / P ^ n :=
  div_pos one_pos (pow_pos (by linarith) n)

private lemma dynT_ge_100 {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) :
    100 ≤ dynT A l := by
  have hL : (100 : ℝ) ≤ A.u.L := (by norm_num : (100 : ℝ) ≤ 10 ^ 12).trans (pv_L_ge_pow A.u)
  have h1 : (100 : ℝ) ≤ dynT A l := by
    unfold dynT
    split_ifs
    · refine le_trans ?_ (Nat.le_ceil _)
      have hP : (100 : ℝ) ≤ A.u.P := by
        have hsq : (100 : ℝ) ≤ A.u.L ^ 2 := by nlinarith only [hL]
        exact hsq.trans (pv_L_sq_le_P A.u)
      have hk : 200 * Param.A ≠ 0 := by unfold Param.A; omega
      exact hP.trans (le_self_pow₀ (by linarith only [hP]) hk)
    · refine le_trans ?_ (Nat.le_ceil _)
      exact hL.trans (le_self_pow₀ (by linarith only [hL]) (by decide))
  exact_mod_cast h1

private lemma dynT_pos {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) :
    0 < dynT A l :=
  lt_of_lt_of_le (by decide) (dynT_ge_100 A l)

private lemma dynRate_pos {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) :
    0 < dynRate A l := by
  unfold dynRate
  split_ifs
  · have hP2 := pv_P_ge_two A.u
    generalize (2000 * Param.A : ℕ) = k
    exact div_one_pow_pos hP2 k
  · have := A.u.dim_pos; positivity

private lemma dynMult_all {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l j : ℕ) :
    j * dynRate A l / dynT A l ≤ (dynMult A l j : ℝ) + 1 ∧
    (dynMult A l j : ℝ) ≤ j * dynRate A l / dynT A l := by
  unfold dynMult
  have hnn : 0 ≤ (j : ℝ) * dynRate A l / dynT A l :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (dynRate_pos A l).le) (Nat.cast_nonneg _)
  exact ⟨(Nat.lt_floor_add_one _).le, Nat.floor_le hnn⟩

private lemma tendsto_dynMult {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) :
    Tendsto (dynMult A l) atTop atTop :=
  tendsto_nat_floor_atTop.comp <|
    (tendsto_natCast_atTop_atTop.atTop_mul_const (dynRate_pos A l)).atTop_div_const
      (Nat.cast_pos.mpr (dynT_pos A l))

private lemma dynH_le_J {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l j : ℕ) :
    dynH A l j ≤ dynJ A l j :=
  Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by decide) _)

private lemma dynJ_le {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l j : ℕ) :
    (dynJ A l j : ℝ) ≤ j * dynRate A l := by
  unfold dynJ
  have hT : 0 < (dynT A l : ℝ) := Nat.cast_pos.mpr (dynT_pos A l)
  have hsub : ((dynT A l - 1 : ℕ) : ℝ) ≤ dynT A l := by exact_mod_cast Nat.sub_le _ 1
  calc ((dynT A l - 1) * dynMult A l j : ℕ)
      = ((dynT A l - 1 : ℕ) : ℝ) * (dynMult A l j : ℝ) := Nat.cast_mul ..
    _ ≤ (dynT A l : ℝ) * (j * dynRate A l / dynT A l) :=
        mul_le_mul hsub (dynMult_all A l j).2 (Nat.cast_nonneg _) hT.le
    _ = j * dynRate A l := mul_div_cancel₀ _ hT.ne'

private lemma tendsto_dynH {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) :
    Tendsto (dynH A l) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by have := dynT_ge_100 A l; omega))
    (tendsto_dynMult A l)

private lemma dynN_le [ShaAvApproxBaseV1.NNData] {X : AV}
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l j : ℕ) :
    dynN A l j ≤ avE X * dynJ A l j :=
  le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left _ (dynH_le_J A l j))

private lemma card_pGrid (u : ParamV) (l : ℕ) :
    Fintype.card (pGrid u (2 ^ l)) = (4 ^ l) ^ u.dim := by
  change Fintype.card (GridV u.dim (2 ^ l)) = (4 ^ l) ^ u.dim
  rw [← Fintype.card_congr (GridV.ofCoord (dim := u.dim) (n := 2 ^ l)).toEquiv,
    Fintype.card_fun, Fintype.card_fin, ZMod.card,
    pow_mul, pow_right_comm 2 l 2]
  norm_num

private lemma card_dynIdx [D : ShaAvApproxBaseV1.NNData] {X : AV}
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l j : ℕ) (hh : 1 ≤ dynH A l j) :
    Fintype.card (dynIdx A l j) = avE X * (dynH A l j - 1 + AV.g X).choose (AV.g X) := by
  rw [← Nat.card_eq_fintype_card]
  let e : dynIdx A l j ≃
      SAV.Taylor.idx (fun i : Fin (AV.g X) => if i.val + 1 = AV.g X then 1 else avE X)
        (avE X * dynH A l j - 1) :=
    ⟨fun a => ⟨a.val, a.property⟩, fun a => ⟨a.val, a.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e]
  exact SAV.Taylor.card_idx_last (A.dim ▸ A.u.dim_pos) (D.data X).e_pos hh

private lemma card_dynSlot [ShaAvApproxBaseV1.NNData] {X : AV}
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l j : ℕ) :
    Fintype.card (dynSlot A l j) = (4 ^ l) ^ AV.g X * Fintype.card (dynIdx A l j) := by
  unfold dynSlot
  rw [Fintype.card_prod, card_pGrid, A.dim]

private lemma exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hpos : 0 < 1 - y := by linarith
  have h2 : Real.exp y ≤ (1 - y)⁻¹ := by
    rw [← inv_inv (Real.exp y), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  refine h2.trans ?_
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith only [hy0, hy1]

private lemma amplification_aux {P T : ℝ} {g k₁ k₂ : ℕ}
    (hP2 : (2 : ℝ) ≤ P) (hT : P ^ k₂ ≤ T) (hk : k₁ + 1 ≤ k₂)
    (hdimP : 48 * (g : ℝ) ≤ P) :
    (1 + 24 / T) ^ g ≤ 1 + 1 / P ^ k₁ := by
  have hP1 : (1 : ℝ) ≤ P := by linarith only [hP2]
  have hPpos : (0 : ℝ) < P := by linarith only [hP2]
  have hPk1_pos : 0 < P ^ k₁ := pow_pos hPpos k₁
  have hTpos : 0 < T := lt_of_lt_of_le (pow_pos hPpos k₂) hT
  let ε : ℝ := 1 / P ^ k₁
  let x : ℝ := 24 / T
  have hdx : (g : ℝ) * x ≤ ε / 2 := by
    have hpow : P ^ k₁ * P ≤ P ^ k₂ := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hP1 hk
    have h1 : (g : ℝ) * x * (2 * P ^ k₁) ≤ 1 := by
      dsimp only [x]
      rw [show (g : ℝ) * (24 / T) * (2 * P ^ k₁) = (48 * (g : ℝ) * P ^ k₁) / T by ring,
        div_le_one hTpos]
      calc 48 * (g : ℝ) * P ^ k₁
          ≤ P * P ^ k₁ := mul_le_mul_of_nonneg_right hdimP hPk1_pos.le
        _ = P ^ k₁ * P := mul_comm ..
        _ ≤ P ^ k₂ := hpow
        _ ≤ T := hT
    have hden : 0 < 2 * P ^ k₁ := mul_pos two_pos hPk1_pos
    calc (g : ℝ) * x
        ≤ 1 / (2 * P ^ k₁) := (le_div_iff₀ hden).mpr h1
      _ = ε / 2 := by dsimp only [ε]; ring
  have hε0 : 0 ≤ ε := div_nonneg zero_le_one hPk1_pos.le
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hP1) hPk1_pos.le
  have hx0 : 0 ≤ 1 + x := by dsimp only [x]; positivity
  calc (1 + x) ^ g
      ≤ (Real.exp x) ^ g :=
        pow_le_pow_left₀ hx0 (by rw [add_comm]; exact Real.add_one_le_exp x) _
    _ = Real.exp ((g : ℝ) * x) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (ε / 2) := Real.exp_le_exp.mpr hdx
    _ ≤ 1 + 2 * (ε / 2) := exp_le_one_add_two_mul (by linarith) (by linarith)
    _ = 1 + ε := by ring

private lemma amplification_full {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)
    {l : ℕ} (hl : 2 ^ l = A.u.D) :
    (1 + 24 / (dynT A l : ℝ)) ^ AV.g X ≤ 1 + 1 / A.u.P ^ (20 * Param.A) := by
  rw [← A.dim]
  refine amplification_aux (pv_P_ge_two A.u) (dynT_full A hl) (by unfold Param.A; omega) ?_
  have hL : (10 : ℝ) ^ (12 : ℕ) ≤ A.u.L := pv_L_ge_pow A.u
  have hdL : (A.u.dim : ℝ) ≤ A.u.L := pv_dim_le_L A.u
  calc 48 * (A.u.dim : ℝ) ≤ 48 * A.u.L := by linarith only [hdL]
    _ ≤ A.u.L * A.u.L := mul_le_mul_of_nonneg_right (by linarith only [hL]) (pv_L_pos A.u).le
    _ = A.u.L ^ 2 := (sq _).symm
    _ ≤ A.u.P := pv_L_sq_le_P A.u

private lemma lower_choose (h g : ℕ) (hh : 1 ≤ h) :
    (h : ℝ) ^ g / g.factorial ≤ ((h - 1 + g).choose g : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  have he := Nat.ascFactorial_eq_factorial_mul_choose (h - 1) g
  rw [Nat.sub_add_cancel hh] at he
  exact_mod_cast (he ▸ Nat.pow_succ_le_ascFactorial h g :
    h ^ g ≤ g.factorial * (h - 1 + g).choose g)

private lemma dimension_bound_aux [D : ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory]
    {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hamp : (1 + 24 / (dynT A l : ℝ)) ^ AV.g X ≤ 1 + ε) :
    ∀ᶠ j in atTop,
      ∀ n ≤ 4 ^ l * (dynJ A l j + 10 * dynMult A l j),
        (Module.finrank ℂ (X.toPV.forms n) : ℝ) ≤
          (1 + ε) * Fintype.card (dynSlot A l j) := by
  have hT100 : 100 ≤ dynT A l := dynT_ge_100 A l
  have hTreal : (100 : ℝ) ≤ dynT A l := by exact_mod_cast hT100
  have hTpos : (0 : ℝ) < dynT A l := by linarith only [hTreal]
  filter_upwards [
    (tendsto_dynMult A l).eventually (eventually_ge_atTop (avJetSlack X + AV.g X)),
    (tendsto_dynH A l).eventually (eventually_ge_atTop 1)] with j hj hj' n hn
  let b := 1 + 24 / (dynT A l : ℝ)
  have rnat : n + avJetSlack X + AV.g X ≤ 4 ^ l * (dynJ A l j + 11 * dynMult A l j) := by
    rw [Nat.add_assoc, show 11 * dynMult A l j = 10 * dynMult A l j + dynMult A l j by omega,
      ← Nat.add_assoc (dynJ A l j), Nat.mul_add]
    exact Nat.add_le_add hn (hj.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have rreal : ((n + avJetSlack X + AV.g X : ℕ) : ℝ) ≤
      4 ^ l * (b * (dynH A l j : ℝ)) := by
    apply le_trans (Nat.cast_le.mpr rnat)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold dynJ dynH
    push_cast [Nat.cast_sub (show 1 ≤ dynT A l by omega),
      Nat.cast_sub (show 2 ≤ dynT A l by omega)]
    rw [← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold b
    rw [one_add_div hTpos.ne', div_mul_eq_mul_div, le_div_iff₀ hTpos]
    nlinarith only [hTreal]
  have hch : ((n + avJetSlack X + AV.g X).choose (AV.g X) : ℝ) ≤
      (1 + ε) * ((4 ^ l : ℝ) ^ AV.g X * ((dynH A l j - 1 + AV.g X).choose (AV.g X) : ℝ)) := by
    apply le_trans (Nat.choose_le_pow_div _ _)
    apply le_trans <| div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) rreal (AV.g X)) (by positivity)
    rw [mul_pow, mul_pow, mul_div_assoc, mul_div_assoc, mul_left_comm]
    gcongr
    exact lower_choose _ _ hj'
  apply le_trans (Nat.cast_le.mpr (hT.hilbert_upper X n))
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left hch (by positivity))
  rw [card_dynSlot A l j, card_dynIdx A l j hj']
  push_cast
  exact le_of_eq (by ring)

private lemma dimension_bound_full [D : ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory]
    {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} (hl : 2 ^ l = A.u.D) :
    ∀ᶠ j in atTop,
      ∀ n ≤ 4 ^ l * (dynJ A l j + 10 * dynMult A l j),
        (Module.finrank ℂ (X.toPV.forms n) : ℝ) ≤
          (1 + 1 / A.u.P ^ (20 * Param.A)) * Fintype.card (dynSlot A l j) := by
  have hamp := amplification_full A hl
  have hP2 := pv_P_ge_two A.u
  generalize (20 * Param.A : ℕ) = k at hamp ⊢
  exact dimension_bound_aux A (div_one_pow_pos hP2 k) hamp

private lemma dynPoint_killed [ArchTorusKit] {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} (a : pGrid A.u (2 ^ l)) :
    (2 ^ l : ℕ) • dynPoint A l a = 0 :=
  ((A.torsionGrid (2 ^ l)).symm a).property

private lemma dynPoint_mem [ArchTorusKit] {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} (hl : 2 ^ l ∣ A.u.D)
    (a : pGrid A.u (2 ^ l)) :
    dynPoint A l a ∈ A.Z := by
  apply A.full
  obtain ⟨d, hd⟩ := hl
  rw [hd, Nat.mul_comm, mul_smul, dynPoint_killed A a, smul_zero]

private lemma dyn_avoid_ne {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)
    {d : ℕ} (hd : d ∣ A.u.D) {z : X.pts} (hz : z ∈ A.Z) :
    A.b ⬝ᵥ X.coord (d • z) ≠ 0 := by
  letI := A.num
  letI : Fact A.p.val.Prime := ⟨A.p.property⟩
  obtain ⟨e, _⟩ := extend_pair_Cp (K := ℚ) (p := A.p) (algebraMap ℚ ℂ) (algebraMap ℚ (Cp A.p))
  intro h
  have := A.avoid A.p (.inl rfl) e d hd z hz
  rw [h, map_zero] at this
  exact this.not_gt (pv_size_pos X.toPV _ _)

private lemma draw_center_eq_mul [D : ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory]
    [ArchTorusKit] [ShaAvMxBaseV1.PathKit] {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (W : Draw A l) (j : ℕ) (z : X.pts) :
    letI := A.num; letI := A.gal
    (W.pack j).center z =
      ShaAvMxBaseV1.atomEval X A.b l W.m (W.n j) (dynN A l j) (dynPoint A l) z * W.R j := by
  letI := A.num; letI := A.gal; letI : SAV.NNData := savNNData D
  ext i c
  let i' : pGrid A.u (2 ^ l) × ShaAvMxBaseV1.Taylor.idx (avWt X) (dynN A l j) := i
  let c' : dynSlot A l j := c
  change ShaAvMxBaseV1.staticEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) z
      (ShaAvMxBaseV1.columns X (W.R j)) i' c' =
    (ShaAvMxBaseV1.atomEval X A.b l W.m (W.n j) (dynN A l j) (dynPoint A l) z * W.R j) i' c'
  rw [staticEval_eq_sav, columns_eq_sav, SAV.MX.staticEval_columns, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [atomEval_eq_sav]

private lemma draw_identity [ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory]
    [ArchTorusKit] [ShaAvMxBaseV1.PathKit] {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l) :
    letI := A.num; letI := A.gal
    ∀ᶠ j in atTop, (W.pack j).center 0 = 1 :=
  W.good.mono fun _ h => (draw_center_eq_mul W ..).trans h.identity

private lemma draw_eval_still [D : ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory]
    [ArchTorusKit] [ShaAvMxBaseV1.PathKit] {X : AV} [X.Algebraic]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l)
    (j : ℕ) (z : X.pts) (x y : dynSlot A l j) :
    letI := A.num; letI := A.gal
    (W.pack j).eval z (dynStill A) x y = PowerSeries.C ((W.pack j).center z x y) := by
  letI := A.num; letI := A.gal; letI : SAV.NNData := savNNData D
  change ShaAvMxBaseV1.pathEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) z
      (arcZero X) (W.col j) x y = PowerSeries.C _
  rw [pathEval_eq_sav]
  unfold arcZero
  rw [lift_fromP257]
  change @SAV.MX.pathEval (savNNData D) X A.b Unit _ _ _ l (W.m + W.n j) (dynN A l j)
      (dynPoint A l) z (0 : SAV.PV.Arc X.toPV Unit) (W.col j) (x.1, idxEquiv x.2) y =
      PowerSeries.C (ShaAvMxBaseV1.staticEval X A.b l (W.m + W.n j) (dynN A l j)
        (dynPoint A l) z (W.col j) x y)
  rw [staticEval_eq_sav]
  exact SAV.MX.pathEval_zero X A.b l (W.m + W.n j) (dynN A l j)
    (dynPoint A l) z (W.col j) (x.1, idxEquiv x.2) y

private lemma press_one {ι : Type*} [DecidableEq ι] (k : ℕ) :
    Jets.Jet.press k (1 : Matrix ι ι (PowerSeries ℂ)) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [Jets.Jet.press, Matrix.one_apply]
  · simp only [Jets.Jet.press, Matrix.of_apply, Matrix.one_apply, if_neg hxy]
    by_cases h1 : x.2 ≤ y.2
    · rw [if_pos h1]
      by_cases h2 : x.1 = y.1
      · rw [if_pos h2]
        have hlt : x.2 < y.2 := lt_of_le_of_ne h1 (fun he => hxy (Prod.ext h2 he))
        have hne : y.2.val - x.2.val ≠ 0 := by omega
        rw [PowerSeries.coeff_one, if_neg hne]
      · rw [if_neg h2, map_zero]
    · rw [if_neg h1]

private lemma coeff_probe_shift {σ : Type} {k : ℕ}
    (f : MvPowerSeries (Unit ⊕ σ) ℂ) (i j : Fin k) (a : σ →₀ ℕ) :
    coeff ((Finsupp.single () i.rev.val).sumElim a)
      (f * MvPowerSeries.X (.inl ()) ^ j.rev.val) =
      if i ≤ j then PowerSeries.coeff (j.val - i.val) (coeff a (MvPowerSeries.curry Unit σ ℂ f))
      else 0 := by
  rw [← coeff_coeff_curry, map_mul, map_pow, curry_X_inl, ← map_pow, coeff_mul_C]
  let p : PowerSeries ℂ := coeff a (MvPowerSeries.curry Unit σ ℂ f)
  change PowerSeries.coeff i.rev.val (p * PowerSeries.X ^ j.rev.val) = _
  have h : i.rev.val - j.rev.val = j.val - i.val := by simp [Fin.rev]; omega
  rw [PowerSeries.coeff_mul_X_pow', h]
  simp only [Fin.val_fin_le, Fin.rev_le_rev, p]

private lemma growth_bound [ShaAvApproxBaseV1.NNData] {X : AV}
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ j k t, t ≤ dynMult A l j →
      ((t + 2 * (k + dynN A l j) : ℕ) : ℝ) ≤ (j + (k : ℝ)) * r := by
  let a := dynRate A l / (dynT A l : ℝ)
  let b := (avE X : ℝ) * dynRate A l
  have hp := dynRate_pos A l
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨a + 2 * b + 2, by positivity, fun j k t ht => ?_⟩
  have ht' : (t : ℝ) ≤ j * a :=
    (Nat.cast_le.mpr ht).trans (by simpa [a, mul_div_assoc] using (dynMult_all A l j).2)
  have hN : (dynN A l j : ℝ) ≤ j * b := by
    apply (Nat.cast_le.mpr (dynN_le A l j)).trans
    unfold b
    rw [Nat.cast_mul, mul_left_comm (j : ℝ)]
    exact mul_le_mul_of_nonneg_left (dynJ_le A l j) (by positivity)
  push_cast
  nlinarith only [ht', hN, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hb, Nat.cast_nonneg (α := ℝ) j]

private lemma side_price [D : ShaAvApproxBaseV1.NNData] {X : AV}
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (s : Side A.K (pGrid A.u (2 ^ l)) (Fin (AV.g X))) :
    ∃ c₀ : ℝ, ∀ c ≥ c₀, ∀ j k t, t ≤ dynMult A l j →
      Jets.Raw.Cost
        (Matrix.reindex (spurEquiv A l j k).symm (spurEquiv A l j k).symm
          (s.mat (@SAV.AV.wt (savNNData D) X) (dynN A l j) k t))
        ((j + (k : ℝ)) * c) := by
  letI : SAV.NNData := savNNData D
  obtain ⟨r, hr, hg⟩ := growth_bound A l
  obtain ⟨B, hB⟩ := s.bound X.wt X.wt_pos
  refine ⟨r * asum (fun v => Real.log (B.toFun v)), fun c hc j k t ht =>
    ⟨fun v => (j + (k : ℝ)) * r * Real.log (B.toFun v),
      WFinite.const_mul (slack_wFinite_log B) _,
      fun v => mul_nonneg (by positivity) (Real.log_nonneg (Sl.one_le B v)), ?_, fun v x y => ?_⟩⟩
  · rw [asum_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    refine (hB _ _ _ _ _ _).trans ?_
    rw [← Real.log_le_iff_le_exp (pow_pos (Sl.pos B v) _), Real.log_pow]
    exact mul_le_mul_of_nonneg_right (hg _ _ _ ht) (Real.log_nonneg (Sl.one_le B v))

private lemma side_margin [D : ShaAvApproxBaseV1.NNData] [SAV.AdmKit] {X : AV}
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (s : ProbeSide A.K (pGrid A.u (2 ^ l)) (Fin (AV.g X))) :
    letI := A.num
    ∃ c₀ : ℝ, ∀ c ≥ c₀, ∀ j k, Jets.Raw.Margin A.K
      (Matrix.reindex (spurEquiv A l j k).symm (spurEquiv A l j k).symm
        (s.side.mat (@SAV.AV.wt (savNNData D) X) (dynN A l j) k (dynMult A l j)))
      ((j + (k : ℝ)) * c) := by
  letI := A.num
  letI : SAV.NNData := savNNData D
  obtain ⟨c₀, h⟩ := side_price (A := A) (l := l) s.side
  refine ⟨c₀, fun c hc j k => ⟨?_, h c hc j k _ le_rfl, ?_, ?_⟩⟩
  · intro x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact s.side.mem _ _ _ _ _ _
  · exact IsUnit.map (Matrix.reindexAlgEquiv ℂ ℂ (spurEquiv A l j k).symm).toMonoidHom
      (s.isUnit ..)
  · intro x y hne
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at hne
    exact s.support _ _ _ _ _ _ hne

private def spot [D : ShaAvApproxBaseV1.NNData] [ArchTorusKit] [ShaAvMxBaseV1.PathKit]
    {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ)
    (z : X.pts) (a : DynPath A) (g : pGrid A.u (2 ^ l)) :
    SAV.PV.Arc X.toPV (Unit ⊕ Fin (AV.g X)) :=
  @SAV.MX.pathPoint (savNNData D) X Unit _ l
    (SAV.PV.lift X.toPV (dynPoint A l g + z) + infFromP257 (augRes_mvps_eq Unit).symm a.1)

private def signal [D : ShaAvApproxBaseV1.NNData] [ArchTorusKit] [ShaAvMxBaseV1.PathKit]
    {X : AV} [X.Algebraic]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (W : Draw A l) (j : ℕ) (z : X.pts) (a : DynPath A) {k : ℕ}
    (y : Row (pGrid A.u (2 ^ l)) (@SAV.AV.wt (savNNData D) X) (dynN A l j) k)
    (g : pGrid A.u (2 ^ l)) :
    MvPowerSeries (Unit ⊕ Fin (AV.g X)) ℂ :=
  SAV.MX.frameEval X A.b l (W.m + W.n j) (spot A l z a g)
      (W.col j ((spurEquiv A l j k).symm y).1) *
    MvPowerSeries.X (.inl ()) ^ y.2.rev.val

private def forwardRow [D : ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory]
    [ArchTorusKit] [ShaAvMxBaseV1.PathKit] {X : AV} [X.Algebraic]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (W : Draw A l) (j : ℕ) (z : X.pts) (a : DynPath A) (k : ℕ) :
    Matrix (Row (pGrid A.u (2 ^ l)) (@SAV.AV.wt (savNNData D) X) (dynN A l j) k)
      (Row (pGrid A.u (2 ^ l)) (@SAV.AV.wt (savNNData D) X) (dynN A l j) k) ℂ :=
  letI := A.num; letI := A.gal
  Matrix.reindex (spurEquiv A l j k) (spurEquiv A l j k) ((W.pack j).forward z a k)

private lemma forwardRow_eq [D : ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory]
    [ArchTorusKit] [ShaAvMxBaseV1.PathKit] {X : AV} [X.Algebraic]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (W : Draw A l) (j : ℕ) (z : X.pts) (a : DynPath A) (k : ℕ) (x y) :
    forwardRow W j z a k x y = coeff (key x) (signal W j z a y x.1.1) := by
  letI := A.num; letI := A.gal; letI : SAV.NNData := savNNData D
  dsimp only [forwardRow, Matrix.reindex_apply, Matrix.submatrix_apply]
  change Jets.Jet.press k ((W.pack j).eval z a)
      ((spurEquiv A l j k).symm x) ((spurEquiv A l j k).symm y) = _
  simp only [Jets.Jet.press, Matrix.of_apply, signal, key, coeff_probe_shift]
  have h1 : ((spurEquiv A l j k).symm x).2 = x.2 := rfl
  have h2 : ((spurEquiv A l j k).symm y).2 = y.2 := rfl
  rw [h1, h2]
  split_ifs with hle
  · let x₁ : dynSlot A l j := (x.1.1, idxEquiv.symm x.1.2)
    let y₁ : dynSlot A l j := (y.1.1, idxEquiv.symm y.1.2)
    change PowerSeries.coeff (y.2.val - x.2.val)
      (ShaAvMxBaseV1.pathEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) z a.1
        (W.col j) x₁ y₁) = _
    rw [pathEval_eq_sav]
    rfl
  · rfl

private lemma forwardRow_identity [D : ShaAvApproxBaseV1.NNData] [ShaAvApproxBaseV1.NNTheory]
    [ArchTorusKit] [ShaAvMxBaseV1.PathKit] {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l) :
    ∀ᶠ j in atTop, ∀ k, forwardRow W j 0 (dynStill A) k = 1 := by
  letI := A.num; letI := A.gal
  filter_upwards [draw_identity W] with j hj k
  have hv : (W.pack j).eval 0 (dynStill A) = 1 := by
    refine Matrix.ext fun i c => ?_
    rw [draw_eval_still W j 0 i c, hj, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  have hf : (W.pack j).forward 0 (dynStill A) k = 1 := by
    change Jets.Jet.press k ((W.pack j).eval 0 (dynStill A)) = 1
    rw [hv, press_one]
  dsimp only [forwardRow]
  rw [hf]
  ext x y
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

end HelpersSec

/-! ## Section 8: Coarse packet overlap along paths (MX.Path.Overlap) -/

section OverlapSec

variable [D : ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory]
  [ArchTorusKit] [ShaAvMxBaseV1.PathKit]
  {X : AV} [X.Algebraic] {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}

private lemma sum_adm (l : ℕ) (a : DynPath A) :
    letI : SAV.NNData := savNNData D
    (SAV.MX.pathPoint X l (infFromP257 (augRes_mvps_eq Unit).symm a.1)).Adm A.K := by
  letI := A.num
  letI : SAV.NNData := savNNData D
  letI : SAV.NNTheory := savNNTheory D hT
  letI : SAV.PathKit := pathKit_uncond
  exact ((arcAdm_fromP281 a.2.2).rename _).add
    ((SAV.AV.Params.adm_inc X.param A.defined (X.param_defined A.defined) l).rename _) A.defined

private lemma patch (l : ℕ) (a : DynPath A) :
    letI : SAV.NNData := savNNData D
    ∃ s : Shear A.K (Fin (AV.g X)),
      (X.param.inc l).subst s.dst =
        SAV.MX.pathPoint X l (infFromP257 (augRes_mvps_eq Unit).symm a.1) := by
  letI := A.num
  letI : SAV.NNData := savNNData D
  letI : SAV.NNTheory := savNNTheory D hT
  letI : SAV.PathKit := pathKit_uncond
  letI : SAV.SmoothKit := smoothKit_uncond
  let a' := infFromP257 (augRes_mvps_eq Unit).symm a.1
  let z := SAV.MX.pathPoint X l a'
  have hz : z.base = 0 := by simp [z, a', a.2.1]
  let t := (2 ^ l : ℕ) • z
  have ht : t.base = 0 := by simp [t, hz]
  let r : Unit ⊕ Fin (AV.g X) → MvPowerSeries (Fin (AV.g X)) ℂ :=
    Sum.elim (fun _ => 0) MvPowerSeries.X
  have hr : HasSubst r :=
    hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp [r])
  have he : z.subst r = X.param.inc l := by
    unfold z
    rw [SAV.MX.pathPoint, SAV.PV.Inf.add_subst,
      SAV.PV.Inf.subst_rename _ _ hr, SAV.PV.Inf.subst_rename _ _ hr]
    change a'.subst 0 + (X.param.inc l).subst MvPowerSeries.X = _
    simp [a', a.2.1]
  have hi (i) : subst r (X.param.evalInf t i) = MvPowerSeries.X i := by
    unfold t
    rw [← X.param.evalInf_subst _ hr, SAV.PV.Inf.nsmul_subst, he, X.param.nsmul_inc,
      X.param.evalInf_arc_zero]
  refine ⟨⟨X.param.evalInf t, X.param.cc_center ht,
    X.param.adm_evalInf (X.param_defined A.defined)
      ((sum_adm l a).nsmul _ A.defined), hi⟩, ?_⟩
  apply X.param.nsmul_inj l (by simp) hz
  rw [← SAV.PV.Inf.nsmul_subst, X.param.nsmul_inc]
  exact X.param.arc_center ht

private lemma overlap (W : Draw A l) (z : X.pts) (a : DynPath A) :
    letI := A.num; letI := A.gal
    ∃ c, ∀ j, Jets.Raw.Overlap (W.pack j) z a j c := by
  letI := A.num; letI := A.gal
  letI : SAV.NNData := savNNData D
  letI : SAV.PathKit := pathKit_uncond
  obtain ⟨s, hs⟩ := patch (A := A) l a
  have he (g : pGrid A.u (2 ^ l)) :
      (spot A l z (dynStill A) g).subst s.var = spot A l z a g := by
    have hstill : infFromP257 (augRes_mvps_eq Unit).symm (dynStill A).1 = 0 :=
      lift_fromP257 (augRes_mvps_eq Unit).symm 0
    simp only [spot, hstill, add_zero, SAV.MX.pathPoint, SAV.PV.Inf.add_subst,
      SAV.PV.Inf.add_rename, SAV.PV.Inf.rename_lift, SAV.PV.Inf.subst_lift,
      SAV.PV.Inf.subst_rename _ _ s.hs, add_assoc]
    exact congrArg (X.lift (dynPoint A l g + z) + ·) hs
  obtain ⟨c, hc⟩ := side_price (A := A) (l := l) (s.side (pGrid A.u (2 ^ l)))
  refine ⟨c, fun j k => ?_⟩
  let Mrow := (s.side (pGrid A.u (2 ^ l))).mat X.wt (dynN A l j) k 0
  let M := Matrix.reindex (spurEquiv A l j k).symm (spurEquiv A l j k).symm Mrow
  refine ⟨M, ?_, hc c le_rfl j k 0 (Nat.zero_le _), ?_, ?_⟩
  · intro x y
    dsimp only [M]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact (s.side (pGrid A.u (2 ^ l))).mem _ _ _ _ _ _
  · intro x y hne
    dsimp only [M] at hne
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at hne
    rcases s.support X.e_pos X.wt_le _ _ hne with heq | hlt
    · exact Or.inl ((spurEquiv A l j k).injective heq)
    · exact Or.inr hlt
  · intro x y hne
    have hne' : coeff (key (spurEquiv A l j k x))
        (subst s.var (signal W j z (dynStill A) (spurEquiv A l j k y) (spurEquiv A l j k x).1.1)) ≠
        (Mrow * forwardRow W j z (dynStill A) k) (spurEquiv A l j k x) (spurEquiv A l j k y) := by
      have hmul : (M * (W.pack j).forward z (dynStill A) k) x y =
          (Mrow * forwardRow W j z (dynStill A) k) (spurEquiv A l j k x) (spurEquiv A l j k y) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Fintype.sum_equiv (spurEquiv A l j k) _ _ fun r => ?_
        dsimp only [M, forwardRow]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      change (W.pack j).forward z a k x y - (M * (W.pack j).forward z (dynStill A) k) x y ≠ 0 at hne
      rw [sub_ne_zero, hmul] at hne
      have hfwd : (W.pack j).forward z a k x y =
          forwardRow W j z a k (spurEquiv A l j k x) (spurEquiv A l j k y) := by
        dsimp only [forwardRow]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
      rw [hfwd, forwardRow_eq] at hne
      rw [signal, subst_mul s.hs, subst_pow s.hs, subst_X s.hs,
        ← SAV.MX.frameEval_subst _ _ _ _ _ _ s.hs, he]
      exact hne
    exact s.overflow X.e_pos X.wt_le (forwardRow W j z (dynStill A) k)
      (spurEquiv A l j k x) (spurEquiv A l j k y)
      (signal W j z (dynStill A) (spurEquiv A l j k y) (spurEquiv A l j k x).1.1)
      (dvd_mul_left _ _) (fun i hi => by rw [forwardRow_eq, hi]) hne'

end OverlapSec

/-! ## Section 9: Pair comparison through a common section space (MX.Path.Compare) -/

section CompareSec

variable [D : ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory]
  [ArchTorusKit] [ShaAvMxBaseV1.PathKit]
  {X : AV} [X.Algebraic] {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}

private lemma spot_base (z : X.pts) (a : DynPath A) (g : pGrid A.u (2 ^ l)) :
    (spot A l z a g).base = dynPoint A l g + z := by
  letI : SAV.NNData := savNNData D
  simp [spot, a.2.1]

private lemma frame_ne [X.Standard] (hl : 2 ^ l ∣ A.u.D) {z : X.pts} (hz : z ∈ A.Z)
    (a : DynPath A) (g : pGrid A.u (2 ^ l)) :
    SAV.MX.frame X A.b l (spot A l z a g).base ≠ 0 := by
  rw [spot_base, SAV.MX.frame, smul_add, dynPoint_killed A g, zero_add]
  exact mul_ne_zero (AVX.normer_ne_zero X _ _) (dyn_avoid_ne A hl hz)

private lemma adm_spot (hl : 2 ^ l ∣ A.u.D) (a : DynPath A) (g : pGrid A.u (2 ^ l)) :
    (spot A l 0 a g).Adm A.K := by
  letI := A.num
  letI : SAV.NNData := savNNData D
  letI : SAV.NNTheory := savNNTheory D hT
  letI : SAV.PathKit := pathKit_uncond
  rw [spot, add_zero]
  have h := A.rat _ (dynPoint_mem A hl g)
  exact (((SAV.PV.Inf.adm_lift h).add (arcAdm_fromP281 a.2.2) A.defined).rename _).add
    ((SAV.AV.Params.adm_inc X.param A.defined (X.param_defined A.defined) l).rename _) A.defined

private lemma shifted [SAV.AdmKit] (W : Draw A l) (j k : ℕ) (z : X.pts) (a : DynPath A)
    (s : ProbeSide A.K (pGrid A.u (2 ^ l)) (Fin (AV.g X))) (i h) :
    letI := A.num
    (s.side.mat (@SAV.AV.wt (savNNData D) X) (dynN A l j) k (dynMult A l j) *
        forwardRow W j z a k) i h =
      coeff (key i) (s.fac i.1.1 ^ dynMult A l j *
        (SAV.MX.frameEval X A.b l (W.m + W.n j)
          ((spot A l z a i.1.1).subst (s.change.extVar (Fin (AV.g X))))
          (W.col j ((spurEquiv A l j k).symm h).1) *
        MvPowerSeries.rename Sum.inl (s.change.var () ^ h.2.rev.val))) := by
  letI := A.num
  rw [s.action _ _ _ _ _ i h (signal W j z a h i.1.1) (fun i' he => by rw [forwardRow_eq, he])]
  have hs := s.change.hs_extVar (Fin (AV.g X))
  rw [signal, subst_mul hs, subst_pow hs, subst_X hs, Change.extVar_inl,
    SAV.MX.frameEval_subst _ _ _ _ _ _ hs, map_pow]

variable [X.Standard]

private def target (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l j : ℕ) :=
  (dynT A l - 1 + 1) * dynMult A l j

private lemma original (W : Draw A l) (a : Bool → DynPath A) :
    ∀ᶠ j in atTop, ∀ k, Comes A.b l (target A l j)
      (fun p => spot A l 0 (a p.1) p.2) (fun d => forwardRow W j 0 (a d) k) := by
  let x := fun p : Bool × pGrid A.u (2 ^ l) => spot A l 0 (a p.1) p.2
  filter_upwards [W.good] with j hj k h
  have he : W.m + W.n j ≤ target A l j := by
    rw [hj.degree]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hcol : W.col j ((spurEquiv A l j k).symm h).1 ∈ X.toPV.forms (4 ^ l * (W.m + W.n j)) :=
    SAV.MX.columns_mem X (W.R j) _
  refine ⟨_, space_mono A.b l x (fun _ => frame_ne W.dvd (A.full 0 (smul_zero _)) _ _) he
    (out_mem A.b l x hcol (MvPowerSeries.X () ^ h.2.rev.val)),
    fun d i => ?_⟩
  dsimp only
  rw [forwardRow_eq, signal, out, map_pow, rename_X]

private lemma transformed [SAV.AdmKit] (W : Draw A l) {z : X.pts} (hz : z ∈ A.Z)
    (a b : Bool → DynPath A)
    (c : Change A.K) {y : SAV.PV.Arc X.toPV Unit} (hy : y.Adm A.K)
    (h : ∀ d, X.lift z + (infFromP257 (augRes_mvps_eq Unit).symm (b d).1).subst c.var =
      infFromP257 (augRes_mvps_eq Unit).symm (a d).1 + y) :
    letI := A.num
    ∃ s : Bool → ProbeSide A.K (pGrid A.u (2 ^ l)) (Fin (AV.g X)),
      ∀ᶠ j in atTop, ∀ k, Comes A.b l (target A l j)
        (fun p => spot A l 0 (a p.1) p.2)
        (fun d =>
          (s d).side.mat (@SAV.AV.wt (savNNData D) X) (dynN A l j) k (dynMult A l j) *
            forwardRow W j z (b d) k) := by
  letI := A.num
  letI : SAV.ShiftLaw := Conjectures.Bsd.ShaAvCoarseShiftLaw
  let x := fun p : Bool × pGrid A.u (2 ^ l) => spot A l 0 (a p.1) p.2
  have he (p : Bool × pGrid A.u (2 ^ l)) :
      (spot A l z (b p.1) p.2).subst (c.extVar (Fin (AV.g X))) = moved x y p := by
    letI : SAV.NNData := savNNData D
    dsimp only [spot, moved, x, Change.extVar]
    rw [← SAV.MX.pathPoint_subst _ _ _ c.cc, SAV.PV.Inf.add_subst, SAV.PV.Inf.subst_lift,
      SAV.PV.Inf.lift_add, add_assoc, h, ← add_assoc, add_zero]
    rw [SAV.MX.pathPoint, SAV.MX.pathPoint, SAV.PV.Inf.add_rename, add_right_comm]
  have hx' (p) : SAV.MX.frame X A.b l (moved x y p).base ≠ 0 := by
    rw [← he]
    exact frame_ne W.dvd hz _ _
  obtain ⟨u, hA, hU, hm⟩ := translate A.b l (dynT A l - 1) x y
    (fun _ => frame_ne W.dvd (A.full 0 (smul_zero _)) _ _) hx' A.defined A.pole.mem
    (fun _ => adm_spot W.dvd _ _) hy
  let s (d) : ProbeSide A.K (pGrid A.u (2 ^ l)) (Fin (AV.g X)) :=
    ⟨c, fun g => u (d, g), fun _ => hA _, fun _ => hU _⟩
  refine ⟨s, ?_⟩
  filter_upwards [W.good] with j hj k q
  have hd : W.m + W.n j = (dynT A l - 1) * dynMult A l j := hj.degree
  have hf : W.col j ((spurEquiv A l j k).symm q).1 ∈ X.toPV.forms (4 ^ l * (W.m + W.n j)) :=
    SAV.MX.columns_mem X (W.R j) _
  rw [hd] at hf
  refine ⟨_, hm _ _ hf (c.var () ^ q.2.rev.val), fun d i => ?_⟩
  dsimp only
  rw [shifted W j k z (b d) (s d) i q, hd, Pi.mul_apply, out, ← he]
  rfl

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun r => rfl

private lemma reindex_sub {α β : Type*} (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A - Matrix.reindex e e B = Matrix.reindex e e (A - B) := rfl

private lemma compare_rank_aux {RowI SpurI SlotI : Type}
    [Fintype RowI] [Fintype SpurI] [Fintype SlotI]
    (eqv : RowI ≃ SpurI) (k dimD : ℕ) {ε : ℝ}
    (hcard : Fintype.card RowI = Fintype.card SlotI * k)
    (M1 E : Matrix RowI RowI ℂ)
    (hr : Fintype.card RowI + E.rank ≤ k * dimD)
    (hd : (dimD : ℝ) ≤ (1 + ε) * Fintype.card SlotI) :
    ((Matrix.reindex eqv eqv (M1 * E)).rank : ℝ) ≤ ε * Fintype.card SpurI := by
  rw [Matrix.rank_reindex, ← Fintype.card_congr eqv]
  refine le_trans (Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)) ?_
  rw [← add_le_add_iff_left (Fintype.card RowI : ℝ), ← Nat.cast_add, ← one_add_mul]
  refine (Nat.cast_le.mpr hr).trans ?_
  rw [hcard, Nat.cast_mul, Nat.cast_mul, mul_comm (k : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)

private lemma compare [SAV.AdmKit] (W : Draw A l) {z : X.pts} (hz : z ∈ A.Z)
    (a b : Bool → DynPath A)
    (c : Change A.K) {y : SAV.PV.Arc X.toPV Unit} (hy : y.Adm A.K)
    (h : ∀ d, X.lift z + (infFromP257 (augRes_mvps_eq Unit).symm (b d).1).subst c.var =
      infFromP257 (augRes_mvps_eq Unit).symm (a d).1 + y)
    (hl : 2 ^ l = A.u.D) (e : Fin A.u.dim)
    (ha₀ : a false = dynStill A) (ha₁ : a true = dynAxis A e) :
    letI := A.num; letI := A.gal
    ∃ p, ∀ᶠ j in atTop, Jets.Raw.Step (W.pack j) z (b false) (b true) e j p := by
  letI := A.num; letI := A.gal
  obtain ⟨s, hs⟩ := transformed W hz a b c hy h
  obtain ⟨p, hp⟩ := side_margin (A := A) (l := l) (s true).symm
  obtain ⟨q, hq⟩ := side_margin (A := A) (l := l) (s false)
  refine ⟨max p q, ?_⟩
  filter_upwards [hs, original W a, forwardRow_identity W, dimension_bound_full A hl]
    with j hu hv hid hd k
  refine ⟨_, _, hp _ (le_max_left ..) j k, hq _ (le_max_right ..) j k, ?_⟩
  let eqv := (spurEquiv A l j k).symm
  let RowI := Row (pGrid A.u (2 ^ l)) (@SAV.AV.wt (savNNData D) X) (dynN A l j) k
  let F (z : X.pts) (a : DynPath A) : Matrix RowI RowI ℂ := forwardRow W j z a k
  let M (s : ProbeSide A.K (pGrid A.u (2 ^ l)) (Fin (AV.g X))) : Matrix RowI RowI ℂ :=
    s.side.mat (@SAV.AV.wt (savNNData D) X) (dynN A l j) k (dynMult A l j)
  let dimD := Module.finrank ℂ (X.toPV.forms (4 ^ l * target A l j))
  have hr := rank_bound (hv k) (hu k) (by rw [ha₀]; exact hid k)
  have hinv : M (s true).symm * M (s true) = 1 :=
    mul_eq_one_comm.mp ((s true).mul_symm ..)
  have hreF (z' : X.pts) (a' : DynPath A) :
      (W.pack j).forward z' a' k = Matrix.reindex eqv eqv (F z' a') := by
    ext x y
    change (W.pack j).forward z' a' k x y =
      ((W.pack j).forward z' a' k) ((spurEquiv A l j k).symm (spurEquiv A l j k x))
        ((spurEquiv A l j k).symm (spurEquiv A l j k y))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hrew : (W.pack j).forward z (b true) k -
      Matrix.reindex eqv eqv (M (s true).symm) *
        (W.pack j).forward A.arena.zero.zero ((dynDom A l).axis e) k *
        Matrix.reindex eqv eqv (M (s false)) * (W.pack j).forward z (b false) k =
      Matrix.reindex eqv eqv (M (s true).symm *
        (M (s true) * F z (b true) - F 0 (a true) * (M (s false) * F z (b false)))) := by
    have hreF0 : (W.pack j).forward A.arena.zero.zero ((dynDom A l).axis e) k =
        Matrix.reindex eqv eqv (F 0 (dynAxis A e)) := hreF 0 (dynAxis A e)
    rw [hreF z (b true), hreF0, hreF z (b false), ← ha₁]
    simp only [reindex_mul, reindex_sub, mul_sub, ← mul_assoc, hinv, one_mul]
  have hcard : Fintype.card RowI = Fintype.card (dynSlot A l j) * k := by
    rw [← Fintype.card_congr (spurEquiv A l j k)]
    change Fintype.card (dynSlot A l j × Fin k) = _
    rw [Fintype.card_prod, Fintype.card_fin]
  have hdim : (dimD : ℝ) ≤ (1 + 1 / A.u.P ^ (20 * Param.A)) * Fintype.card (dynSlot A l j) := by
    refine hd _ ?_
    rw [target, add_mul, one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
  rw [hrew]
  generalize (20 * Param.A : ℕ) = m at hdim ⊢
  exact compare_rank_aux eqv k dimD hcard (M (s true).symm) _ hr hdim

end CompareSec

/-! ## Section 10: WalkProof assembly (MX.Path.WalkProof) -/

section WalkProofSec

variable [D : ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory]
  [ArchTorusKit] [ShaAvMxBaseV1.PathKit]

private lemma single_step {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l)
    (hl : 2 ^ l = A.u.D) {z : X.pts} (hz : z ∈ A.Z)
    (a b : DynPath A) (i : Fin A.u.dim) (c : Change A.K)
    (h : infFromP257 (augRes_mvps_eq Unit).symm b.1 =
      infFromP257 (augRes_mvps_eq Unit).symm a.1 +
        (infFromP257 (augRes_mvps_eq Unit).symm (dynAxis A i).1).subst c.var) :
    letI := A.num; letI := A.gal
    ∃ p, ∀ᶠ j in atTop, Jets.Raw.Step (W.pack j) z a b i j p := by
  letI := A.num; letI := A.gal
  letI : SAV.AdmKit := pathKit_uncond.toAdmKit
  let a' := infFromP257 (augRes_mvps_eq Unit).symm a.1
  let y := X.lift z + a'.subst c.symm.var
  have hy : y.Adm A.K := (SAV.PV.Inf.adm_lift (A.rat _ hz)).add
    ((arcAdm_fromP281 a.2.2).subst c.symm.hs c.symm.adm) A.defined
  refine compare W hz (fun d => cond d (dynAxis A i) (dynStill A)) (fun d => cond d b a)
    c.symm hy ?_ hl i rfl rfl
  rintro (_ | _)
  · have hstill : infFromP257 (augRes_mvps_eq Unit).symm (dynStill A).1 = 0 :=
      lift_fromP257 (augRes_mvps_eq Unit).symm 0
    simp only [cond_false, hstill]
    exact (zero_add y).symm
  simp only [cond_true, y]
  rw [h, SAV.PV.Inf.add_subst, SAV.PV.Inf.subst_subst _ c.hs c.symm.hs,
    funext c.symm_subst_var, SAV.PV.Inf.subst_X, ← add_assoc, add_comm]

private lemma solution {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l) :
    letI := A.num; letI := A.gal
    Jets.Raw.SolPath W.pack := by
  letI := A.num; letI := A.gal
  letI : SAV.NNData := savNNData D
  letI : SAV.NNTheory := savNNTheory D hT
  letI : SAV.PathKit := pathKit_uncond
  letI : SAV.SmoothKit := smoothKit_uncond
  refine {
    walk := fun hl z hz a => by
      change DynPath A at a
      let a' := infFromP257 (augRes_mvps_eq Unit).symm a.1
      obtain ⟨b', h₀, h₁, hs⟩ := SAV.MX.Path.exists_chain X.param A.defined
        (X.param_defined A.defined) a.2.1 (arcAdm_fromP281 a.2.2)
      let b : ℕ → DynPath A := fun t =>
        ⟨infToP257 (augRes_mvps_eq Unit) (b' t).1, (b' t).2.1, arcAdm_toP281 (b' t).2.2⟩
      refine ⟨b, ?_, ?_, fun t ht => ?_⟩
      · apply Subtype.ext
        change infToP257 (augRes_mvps_eq Unit) (b' 0).1 = arcZero X
        rw [h₀]
        exact inf_eq_of_coord_eq fun _ => rfl
      · apply Subtype.ext
        change infToP257 (augRes_mvps_eq Unit) (b' (2 * A.u.dim)).1 = a.1
        rw [A.dim, h₁]
        exact to_fromP257 (augRes_mvps_eq Unit).symm a.1
      · rw [A.dim] at ht
        obtain ⟨i, c, h⟩ := hs t ht
        right
        refine ⟨i.cast A.dim.symm, single_step W hl hz (b t) (b (t + 1)) (i.cast A.dim.symm) c ?_⟩
        have hb1 : infFromP257 (augRes_mvps_eq Unit).symm (b (t + 1)).1 = (b' (t + 1)).1 :=
          from_toP257 (augRes_mvps_eq Unit) _
        have hb0 : infFromP257 (augRes_mvps_eq Unit).symm (b t).1 = (b' t).1 :=
          from_toP257 (augRes_mvps_eq Unit) _
        have hax : infFromP257 (augRes_mvps_eq Unit).symm (dynAxis A (i.cast A.dim.symm)).1 =
            X.param.axis i := by
          change infFromP257 (augRes_mvps_eq Unit).symm
            (paramAxis (avParam X) ((i.cast A.dim.symm).cast A.dim)) = _
          rw [show (i.cast A.dim.symm).cast A.dim = i from Fin.ext rfl]
          exact paramAxis_fromP257_eq (avParam X) i
        rw [hb1, hb0, hax]
        exact h
    overlap := fun _ z _ a => by
      obtain ⟨p, hp⟩ := overlap W z a
      exact ⟨p, Eventually.of_forall hp⟩
  }

theorem walkKit_proof : Conjectures.Bsd.ShaAvMxBaseV1.WalkKit where
  step _ := Eventually.of_forall fun _ _ W _ => solution W

end WalkProofSec

end Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.WalkMod
