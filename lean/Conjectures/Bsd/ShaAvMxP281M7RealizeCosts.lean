import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M02ParamVTimingEncoding
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M10bMetricFacts

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs.

Proof of Conjectures.Bsd.ShaAvMxBaseV1.BlockM7RealizeCosts
(L-bsd-sha-av-mx-p281-m7-realize-costs): realizes interpolation Draws from RIKit,
verifies SolCost via U13MxEvalB.evalKit and MetricBuild.metricKit_uncond, and
assembles Jets.Raw.Theory A.arena with dynShape.fit and Draw.perm.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/ShaAV/MX/{Sizes,Layout,Packing,Eval/*,Assembly/*}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxP281M7

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvMxU
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.SF
open Conjectures.Bsd.ShaAvBridgeV1.Metric
open Filter Real MvPowerSeries

/-! ## Section 1: Transport between ShaAvApproxBaseV1 / ShaAvMxBaseV1 and SAV.MX -/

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

private lemma inf_eq_of_coord_eq {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [ShaAvApproxBaseV1.Aug R] {p q : ShaAvApproxBaseV1.Inf X R}
    (h : ∀ i, p.coord i = q.coord i) : p = q := by
  have hb : p.base = q.base :=
    X.coord_injective (funext fun i => by rw [← p.reduce, ← q.reduce, h])
  have hc := funext h
  cases p; cases q; cases hb; cases hc; rfl

private lemma eval_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) (f : X.pts → ℂ) :
    (infFromP257 hres ξ).eval f = ξ.eval f := rfl

private lemma form_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) (d : ℕ) (f : X.pts → ℂ) :
    (infFromP257 hres ξ).form d f = ξ.form d f := rfl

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
  let _ : SAV.PathKit := pathKit_uncond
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

private lemma admFromP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : ShaAvMxBaseV1.Adm K f) : SAV.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma arcAdm_fromP281 {σ : Type*} {X : PV} {K : Amb} {p : ShaAvApproxBaseV1.Arc X σ}
    (hp : ShaAvMxBaseV1.ArcAdm K p) :
    (infFromP257 (augRes_mvps_eq σ).symm p).Adm K :=
  ⟨fun i => admFromP281 (hp.coord i)⟩

private def idxToSAV [D : ShaAvApproxBaseV1.NNData] {X : AV} {N : ℕ}
    (a : ShaAvMxBaseV1.Taylor.idx (avWt X) N) :
    @SAV.Taylor.idx (Fin (SAV.AV.g X)) (@SAV.AV.wt (savNNData D) X) N :=
  ⟨a.val, a.property⟩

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
      @SAV.MX.staticEval (savNNData D) X b ι κ l J N g x f (i.1, idxToSAV i.2) c := by
  change coeff i.2.val (ShaAvMxBaseV1.packet X b l J _ (f c)) =
    coeff i.2.val (@SAV.MX.packet (savNNData D) X b l J _ (f c))
  rw [packet_eq_sav]

private lemma pathEval_eq_sav [D : ShaAvApproxBaseV1.NNData] {σ : Type*} [Finite σ] {ι κ : Type}
    (X : AV) (b : X.ι → ℂ) (l J N : ℕ) (g : ι → X.pts) (x : X.pts)
    (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : κ → X.pts → ℂ)
    (i : ι × ShaAvMxBaseV1.Taylor.idx (avWt X) N) (c : κ) :
    ShaAvMxBaseV1.pathEval X b l J N g x t f i c =
      @SAV.MX.pathEval (savNNData D) X b σ _ ι κ l J N g x
        (infFromP257 (augRes_mvps_eq σ).symm t) f (i.1, idxToSAV i.2) c := by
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
      @SAV.MX.atomEval (savNNData D) X b ι l m n N g x (i.1, idxToSAV i.2) a :=
  staticEval_eq_sav X b l (m + n) N g x (ShaAvMxBaseV1.atom X l m n) i a

/-! ## Section 2: Elementary ParamV & DynData Size Inequalities -/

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

private lemma pv_Y_ge_pow (u : ParamV) : (10 : ℝ) ^ (12 : ℕ) ≤ u.Y :=
  exp_1e100_gt.trans u.y_big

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

private lemma pv_Y_le_L (u : ParamV) : (u.Y : ℝ) ≤ u.L :=
  (Nat.cast_le.mpr (pv_Y_le_t u)).trans (pv_L_ge_t u)

private lemma pv_dim_le_Y (u : ParamV) : (u.dim : ℝ) ≤ u.Y := by
  have h : u.dim ≤ stepsAux u.dim := by
    unfold stepsAux Param.B
    have hd := u.dim_pos
    nlinarith
  exact_mod_cast h.trans u.steps_bound

private lemma pv_Y_pow_four_le_t (u : ParamV) : (u.Y : ℝ) ^ 4 ≤ u.t := by
  have ht0 : (0 : ℝ) ≤ u.t := Nat.cast_nonneg _
  have ht1 : (1 : ℝ) ≤ u.t := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans (pv_t_ge_pow u)
  have h1 : (u.Y : ℝ) ^ 4 ≤ ((u.t : ℝ) ^ (1e-8 : ℝ)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) u.y_small 4
  refine h1.trans ?_
  rw [← Real.rpow_natCast ((u.t : ℝ) ^ (1e-8 : ℝ)) 4, ← Real.rpow_mul ht0]
  calc (u.t : ℝ) ^ ((1e-8 : ℝ) * (4 : ℕ))
      ≤ (u.t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    _ = u.t := Real.rpow_one _

private lemma pv_L_pow_le_X (u : ParamV) {k : ℕ} (hk : k ≤ 1000) :
    u.L ^ k ≤ u.X := by
  have hL : u.L ≤ 100 * (u.t : ℝ) := pv_L_le_100t u
  have ht : (10 : ℝ) ^ (12 : ℕ) ≤ u.t := pv_t_ge_pow u
  have htpos : (0 : ℝ) < u.t := Nat.cast_pos.mpr (pv_t_pos u)
  have h100 : (1 : ℝ) ≤ 100 * (u.t : ℝ) := by linarith [ht]
  have h1 : u.L ^ k ≤ (100 * (u.t : ℝ)) ^ 1000 :=
    (pow_le_pow_left₀ (pv_L_pos u).le hL k).trans (pow_le_pow_right₀ h100 hk)
  have h2 : (100 * (u.t : ℝ)) ^ 1000 ≤ Real.exp ((u.t : ℝ) / 2) := by
    have hlin : (100 * (u.t : ℝ)) ≤ Real.exp ((u.t : ℝ) / 2000) := by
      have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ (u.t : ℝ) / 2000 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one, Nat.cast_ofNat] at hexp
      nlinarith only [hexp, ht]
    calc (100 * (u.t : ℝ)) ^ 1000
        ≤ (Real.exp ((u.t : ℝ) / 2000)) ^ 1000 := pow_le_pow_left₀ (by positivity) hlin 1000
      _ = Real.exp ((u.t : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp ((u.t : ℝ) / 2) ≤ u.X := by
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hX : u.X = Real.exp ((u.t : ℝ) * Real.log 2) := by
      unfold ParamV.X Param.X
      rw [param_r_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hX]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlog, htpos])
  exact h1.trans (h2.trans h3)

private lemma pv_X_pow_200_le_P (u : ParamV) : u.X ^ 200 ≤ u.P := by
  rw [pv_P_eq]
  have hX1 : (1 : ℝ) ≤ u.X := (by norm_num : (1 : ℝ) ≤ 2).trans (param_X_ge_two u.base)
  exact pow_le_pow_right₀ hX1 (by have := u.dim_pos; omega)

private lemma pv_L_pow_le_P (u : ParamV) {k : ℕ} (hk : k ≤ 1000) : u.L ^ k ≤ u.P :=
  (pv_L_pow_le_X u hk).trans ((le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (param_X_ge_two u.base)) (by decide : 200 ≠ 0)).trans (pv_X_pow_200_le_P u))

private lemma pv_D_eq_P_pow_B (u : ParamV) : (u.D : ℝ) = u.P ^ Param.B := by
  have hD : u.D = (u.big.r) ^ (100 * Param.B) := param_D_eq u.big
  rw [hD, Nat.cast_pow, show 100 * Param.B = 100 * Param.B from rfl, pow_mul]
  rfl

private lemma pv_dF_lt_D (u : ParamV) : pdF u < u.D := by
  have h1 : pdF u = 2 ^ (5 * u.t) := by
    unfold pdF; rw [pv_r_eq, ← pow_mul, mul_comm]
  have h2 : u.D = 2 ^ (100 * Param.B * (u.t * (1 + u.dim))) := rfl
  rw [h1, h2]
  apply Nat.pow_lt_pow_right (by decide)
  have ht := pv_t_pos u
  have hd := u.dim_pos
  unfold Param.B
  nlinarith

private lemma pv_level_bound {u : ParamV} {l : ℕ} (hl : 2 ^ l ∣ u.D) :
    (l : ℝ) ≤ (u.Y : ℝ) * (u.t : ℝ) := by
  have hle : 2 ^ l ≤ 2 ^ (100 * Param.B * (u.t * (1 + u.dim))) :=
    Nat.le_of_dvd (pv_D_pos u) hl
  have hl' : l ≤ 100 * Param.B * (u.t * (1 + u.dim)) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hs : 100 * Param.B * (1 + u.dim) ≤ stepsAux u.dim := by
    unfold stepsAux
    have hd := u.dim_pos
    calc 100 * Param.B * (1 + u.dim)
        = (100 * (1 + u.dim) * Param.B) * 1 := by ring
      _ ≤ (100 * (1 + u.dim) * Param.B) * (2 * u.dim) :=
          Nat.mul_le_mul_left _ (by omega)
  have hfin : l ≤ u.Y * u.t := by
    calc l ≤ (100 * Param.B * (1 + u.dim)) * u.t := by
            simpa only [mul_assoc, mul_left_comm, mul_comm] using hl'
      _ ≤ stepsAux u.dim * u.t := Nat.mul_le_mul_right _ hs
      _ ≤ u.Y * u.t := Nat.mul_le_mul_right _ u.steps_bound
  exact_mod_cast hfin

private lemma pv_level_le_L_sq {u : ParamV} {l : ℕ} (hl : 2 ^ l ∣ u.D) :
    (l : ℝ) ≤ u.L ^ 2 := by
  calc (l : ℝ) ≤ (u.Y : ℝ) * (u.t : ℝ) := pv_level_bound hl
    _ ≤ u.L * u.L := mul_le_mul (pv_Y_le_L u) (pv_L_ge_t u) (Nat.cast_nonneg _) (pv_L_pos u).le
    _ = u.L ^ 2 := (sq u.L).symm

section DynSizes
variable {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)

private lemma dynT_coarse {l : ℕ} (hl : 2 ^ l ≠ A.u.D) :
    A.u.L ^ 100 ≤ dynT A l ∧ (dynT A l : ℝ) ≤ 2 * A.u.L ^ 100 := by
  unfold dynT
  rw [ite_eq_right hl]
  have h1 : (1 : ℝ) ≤ A.u.L ^ 100 := one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans (pv_L_ge_pow A.u))
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩

private lemma dynT_full {l : ℕ} (hl : 2 ^ l = A.u.D) :
    A.u.P ^ (200 * Param.A) ≤ dynT A l ∧ (dynT A l : ℝ) ≤ 2 * A.u.P ^ (200 * Param.A) := by
  unfold dynT
  rw [ite_eq_left hl]
  have h1 : (1 : ℝ) ≤ A.u.P ^ (200 * Param.A) :=
    one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (pv_P_ge_two A.u))
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩

private lemma dynT_ge_L100 (l : ℕ) : A.u.L ^ 100 ≤ dynT A l := by
  by_cases h : 2 ^ l = A.u.D
  · refine le_trans ?_ (dynT_full A h).1
    exact (pv_L_pow_le_P A.u (by decide)).trans
      (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (pv_P_ge_two A.u)) (by decide))
  · exact (dynT_coarse A h).1

private lemma dynT_ge_100 (l : ℕ) : 100 ≤ dynT A l := by
  have h1 : (100 : ℝ) ≤ A.u.L ^ 100 := by
    have hL : (10 : ℝ) ^ (12 : ℕ) ≤ A.u.L := pv_L_ge_pow A.u
    have hL2 : (100 : ℝ) ≤ A.u.L := (by norm_num : (100 : ℝ) ≤ 10 ^ 12).trans hL
    exact hL2.trans (le_self_pow₀ (by linarith only [hL2]) (by decide))
  exact_mod_cast h1.trans (dynT_ge_L100 A l)

private lemma dynT_pos (l : ℕ) : 0 < dynT A l := lt_of_lt_of_le (by decide) (dynT_ge_100 A l)

private lemma dynRate_coarse {l : ℕ} (hl : 2 ^ l ≠ A.u.D) : dynRate A l = 20 * A.u.dim :=
  ite_eq_right hl

private lemma dynRate_full {l : ℕ} (hl : 2 ^ l = A.u.D) :
    dynRate A l = 1 / A.u.P ^ (2000 * Param.A) :=
  ite_eq_left hl

private lemma div_one_pow_pos {P : ℝ} (hP : (2 : ℝ) ≤ P) (n : ℕ) : 0 < 1 / P ^ n :=
  div_pos one_pos (pow_pos (by linarith) n)

private lemma inv_pow_mul_le_one {P c : ℝ} (hP : (1 : ℝ) ≤ P) {a b : ℕ}
    (h : c * P ^ a ≤ P ^ b) : 1 / P ^ b * (c * P ^ a) ≤ 1 := by
  rw [one_div, inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hP) b), mul_one]
  exact h

private lemma one_le_pow_div_pow {P : ℝ} (hP : (1 : ℝ) ≤ P) {a b : ℕ} (hab : b ≤ a) :
    (1 : ℝ) ≤ P ^ a / P ^ b := by
  rw [one_le_div (pow_pos (zero_lt_one.trans_le hP) b)]
  exact pow_le_pow_right₀ hP hab

private lemma div_pow_le_div_pow {P C : ℝ} (hP : (1 : ℝ) ≤ P) {a b : ℕ} (hab : b ≤ a)
    (hC : 2 * C ≤ P ^ (a - b)) : C / P ^ a ≤ (1 / 2) / P ^ b := by
  have hpos : 0 < P := zero_lt_one.trans_le hP
  rw [div_le_div_iff₀ (pow_pos hpos a) (pow_pos hpos b),
    show P ^ a = P ^ (a - b) * P ^ b by rw [← pow_add, Nat.sub_add_cancel hab]]
  have hmul := mul_le_mul_of_nonneg_right hC (pow_nonneg hpos.le b)
  linarith only [hmul]

private lemma div_mul_pow_cancel {P j x : ℝ} (hP : (1 : ℝ) ≤ P) (n : ℕ) :
    (j / P ^ n) * (P ^ n * x) = j * x := by
  field_simp [(pow_pos (zero_lt_one.trans_le hP) n).ne']

private lemma dynRate_pos (l : ℕ) : 0 < dynRate A l := by
  by_cases h : 2 ^ l = A.u.D
  · rw [dynRate_full A h]
    have hP2 := pv_P_ge_two A.u
    generalize A.u.P = P at hP2 ⊢
    generalize (2000 * Param.A : ℕ) = k
    exact div_one_pow_pos hP2 k
  · rw [dynRate_coarse A h]
    have := A.u.dim_pos; positivity

private lemma dynMult_all (l j : ℕ) :
    j * dynRate A l / dynT A l ≤ (dynMult A l j : ℝ) + 1 ∧
    (dynMult A l j : ℝ) ≤ j * dynRate A l / dynT A l := by
  unfold dynMult
  have hnn : 0 ≤ (j : ℝ) * dynRate A l / dynT A l :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (dynRate_pos A l).le) (Nat.cast_nonneg _)
  exact ⟨(Nat.lt_floor_add_one _).le, Nat.floor_le hnn⟩

private lemma tendsto_dynMult (l : ℕ) : Tendsto (dynMult A l) atTop atTop :=
  tendsto_nat_floor_atTop.comp <|
    (tendsto_natCast_atTop_atTop.atTop_mul_const (dynRate_pos A l)).atTop_div_const
      (Nat.cast_pos.mpr (dynT_pos A l))

private lemma dynH_le_J (l j : ℕ) : dynH A l j ≤ dynJ A l j :=
  Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by decide) _)

private lemma dynJ_le (l j : ℕ) : (dynJ A l j : ℝ) ≤ j * dynRate A l := by
  unfold dynJ
  have hT : 0 < (dynT A l : ℝ) := Nat.cast_pos.mpr (dynT_pos A l)
  have hsub : ((dynT A l - 1 : ℕ) : ℝ) ≤ dynT A l := by exact_mod_cast Nat.sub_le _ 1
  calc ((dynT A l - 1) * dynMult A l j : ℕ)
      = ((dynT A l - 1 : ℕ) : ℝ) * (dynMult A l j : ℝ) := Nat.cast_mul ..
    _ ≤ (dynT A l : ℝ) * (j * dynRate A l / dynT A l) :=
        mul_le_mul hsub (dynMult_all A l j).2 (Nat.cast_nonneg _) hT.le
    _ = j * dynRate A l := mul_div_cancel₀ _ hT.ne'

private lemma dynH_ge (l : ℕ) : ∀ᶠ j in atTop,
    0.7 * (j * dynRate A l) ≤ (dynH A l j : ℝ) := by
  filter_upwards [(tendsto_dynMult A l).eventually (eventually_ge_atTop 10)] with j hj
  have hT := dynT_ge_100 A l
  have h1 := (dynMult_all A l j).1
  have hTpos : (0 : ℝ) < dynT A l := Nat.cast_pos.mpr (dynT_pos A l)
  rw [div_le_iff₀ hTpos] at h1
  unfold dynH
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  have ha' : (100 : ℝ) ≤ dynT A l := by exact_mod_cast hT
  have hb' : (10 : ℝ) ≤ dynMult A l j := by exact_mod_cast hj
  nlinarith

private lemma tendsto_dynH (l : ℕ) : Tendsto (dynH A l) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by have := dynT_ge_100 A l; omega))
    (tendsto_dynMult A l)

private lemma tendsto_dynJ (l : ℕ) : Tendsto (dynJ A l) atTop atTop :=
  tendsto_atTop_mono (dynH_le_J A l) (tendsto_dynH A l)

private lemma dynN_le [ShaAvApproxBaseV1.NNData] (l j : ℕ) :
    dynN A l j ≤ avE X * dynJ A l j :=
  le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left _ (dynH_le_J A l j))

private lemma packet_degree [ShaAvApproxBaseV1.NNData] (l j : ℕ) :
    dynT A l * dynN A l j ≤ (dynT A l - 1) * avE X * dynJ A l j := by
  have hT2 : 2 ≤ dynT A l := le_trans (by decide) (dynT_ge_100 A l)
  have hT : dynT A l * (dynT A l - 2) ≤ (dynT A l - 1) ^ 2 := by
    set x := dynT A l - 2
    have e1 : dynT A l - 1 = x + 1 := by omega
    have e2 : dynT A l = x + 2 := by omega
    rw [e1, e2]; nlinarith
  unfold dynN dynH dynJ
  calc dynT A l * (avE X * ((dynT A l - 2) * dynMult A l j) - 1)
      ≤ dynT A l * (avE X * ((dynT A l - 2) * dynMult A l j)) :=
        Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = (dynT A l * (dynT A l - 2)) * (avE X * dynMult A l j) := by ring
    _ ≤ (dynT A l - 1) ^ 2 * (avE X * dynMult A l j) :=
        Nat.mul_le_mul_right _ hT
    _ = (dynT A l - 1) * avE X * ((dynT A l - 1) * dynMult A l j) := by ring

/-! ### Price bounds (`Assembly/Price.lean`) -/

private lemma price_RI {l j s n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hY : C ≤ A.u.Y)
    (hs : (s : ℝ) ≤ A.u.Y) (hd : 2 ^ l ∣ A.u.D) (hn : n ≤ dynJ A l j) :
    ((s : ℝ) + 1) * (C * ((dynT A l : ℝ) ^ 4 + l + 1) * n) ≤
      dynJ A l j * (dynT A l : ℝ) ^ 6 := by
  have hL : (10 : ℝ) ^ (12 : ℕ) ≤ A.u.L := pv_L_ge_pow A.u
  have hYL : (A.u.Y : ℝ) ≤ A.u.L := pv_Y_le_L A.u
  have hT : A.u.L ^ 100 ≤ dynT A l := dynT_ge_L100 A l
  have hl : (l : ℝ) ≤ A.u.L ^ 2 := pv_level_le_L_sq hd
  have hTpos : (1 : ℝ) ≤ dynT A l := (by norm_num : (1 : ℝ) ≤ 100).trans (by exact_mod_cast dynT_ge_100 A l)
  have hL1 : (1 : ℝ) ≤ A.u.L := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans hL
  have hs1 : (s : ℝ) + 1 ≤ 2 * A.u.L := by linarith only [hs, hYL, hL1]
  have hCL : C ≤ A.u.L := hY.trans hYL
  have hlT : (l : ℝ) + 1 ≤ (dynT A l : ℝ) ^ 4 := by
    have h1 : (l : ℝ) + 1 ≤ 2 * A.u.L ^ 2 := by nlinarith only [hl, hL1]
    have h2 : 2 * A.u.L ^ 2 ≤ A.u.L ^ 100 := by
      have hL98 : (2 : ℝ) ≤ A.u.L ^ 98 := (by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (hL.trans (le_self_pow₀ hL1 (by decide)))
      calc 2 * A.u.L ^ 2 ≤ A.u.L ^ 98 * A.u.L ^ 2 := mul_le_mul_of_nonneg_right hL98 (by positivity)
        _ = A.u.L ^ 100 := by rw [← pow_add]
    exact (h1.trans h2).trans (hT.trans (le_self_pow₀ hTpos (by decide)))
  have h4L2 : 4 * A.u.L ^ 2 ≤ (dynT A l : ℝ) ^ 2 := by
    have h2L : 2 * A.u.L ≤ A.u.L ^ 100 := by
      have hL99 : (2 : ℝ) ≤ A.u.L ^ 99 := (by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (hL.trans (le_self_pow₀ hL1 (by decide)))
      calc 2 * A.u.L ≤ A.u.L ^ 99 * A.u.L := mul_le_mul_of_nonneg_right hL99 (by positivity)
        _ = A.u.L ^ 100 := by rw [← pow_succ]
    have hsq := pow_le_pow_left₀ (by positivity) (h2L.trans hT) 2
    linarith only [hsq, show (2 * A.u.L) ^ 2 = 4 * A.u.L ^ 2 by ring]
  have hn' : (n : ℝ) ≤ dynJ A l j := Nat.cast_le.mpr hn
  calc ((s : ℝ) + 1) * (C * ((dynT A l : ℝ) ^ 4 + l + 1) * n)
      ≤ (2 * A.u.L) * (A.u.L * (2 * (dynT A l : ℝ) ^ 4) * dynJ A l j) := by
        apply mul_le_mul hs1 _ (by positivity) (by positivity)
        apply mul_le_mul _ hn' (Nat.cast_nonneg _) (by positivity)
        apply mul_le_mul hCL (by linarith only [hlT]) (by positivity) (by positivity)
    _ = (4 * A.u.L ^ 2) * (dynT A l : ℝ) ^ 4 * dynJ A l j := by ring
    _ ≤ (dynT A l : ℝ) ^ 2 * (dynT A l : ℝ) ^ 4 * dynJ A l j := by gcongr
    _ = dynJ A l j * (dynT A l : ℝ) ^ 6 := by ring

private lemma price_tor {l j : ℕ} {C : ℝ} (hC : 0 ≤ C) (hY : C ≤ A.u.Y)
    (hd : 2 ^ l ∣ A.u.D) (hl : 2 ^ l ≠ A.u.D) :
    dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j * (l + 1 + 4 ^ l * 0) ≤
      j * A.u.L ^ 900 := by
  have hL : (10 : ℝ) ^ (12 : ℕ) ≤ A.u.L := pv_L_ge_pow A.u
  have hL1 : (1 : ℝ) ≤ A.u.L := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans hL
  have hCL : C ≤ A.u.L := hY.trans (pv_Y_le_L A.u)
  have hlL : (l : ℝ) ≤ A.u.L ^ 2 := pv_level_le_L_sq hd
  have hT : (dynT A l : ℝ) ≤ 2 * A.u.L ^ 100 := (dynT_coarse A hl).2
  have hJ : (dynJ A l j : ℝ) ≤ j * (20 * A.u.L) := by
    refine (dynJ_le A l j).trans ?_
    rw [dynRate_coarse A hl]
    gcongr
    exact (pv_dim_le_Y A.u).trans (pv_Y_le_L A.u)
  have hT6 : (dynT A l : ℝ) ^ 6 ≤ 64 * A.u.L ^ 600 := by
    calc (dynT A l : ℝ) ^ 6 ≤ (2 * A.u.L ^ 100) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT 6
      _ = 64 * A.u.L ^ 600 := by ring
  have hterm : (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1) ≤ 66 * A.u.L ^ 600 := by
    have hc1 : C * ((l : ℝ) + 1) ≤ A.u.L * (2 * A.u.L ^ 2) :=
      mul_le_mul hCL (by nlinarith only [hlL, hL1]) (by positivity) (by positivity)
    have hL3 : A.u.L ^ 3 ≤ A.u.L ^ 600 := pow_le_pow_right₀ hL1 (by decide)
    linarith only [hT6, hc1, hL3, show A.u.L * (2 * A.u.L ^ 2) = 2 * A.u.L ^ 3 by ring]
  have hcoeff : (20 * A.u.L) * (66 * A.u.L ^ 600) ≤ A.u.L ^ 900 := by
    have h1320 : (1320 : ℝ) ≤ A.u.L ^ 299 :=
      (by norm_num : (1320 : ℝ) ≤ 10 ^ 12).trans (hL.trans (le_self_pow₀ hL1 (by decide)))
    calc (20 * A.u.L) * (66 * A.u.L ^ 600)
        = 1320 * A.u.L ^ 601 := by ring
      _ ≤ A.u.L ^ 299 * A.u.L ^ 601 := mul_le_mul_of_nonneg_right h1320 (by positivity)
      _ = A.u.L ^ 900 := by rw [← pow_add]
  calc dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j * (l + 1 + 4 ^ l * 0)
      = dynJ A l j * ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1)) := by ring
    _ ≤ (j * (20 * A.u.L)) * (66 * A.u.L ^ 600) :=
        mul_le_mul hJ hterm (by positivity) (by positivity)
    _ = j * ((20 * A.u.L) * (66 * A.u.L ^ 600)) := by ring
    _ ≤ j * A.u.L ^ 900 := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)

private lemma price_formal {l j : ℕ} {C : ℝ} (hC : 0 ≤ C) (hY : C ≤ A.u.Y)
    (hl : 2 ^ l = A.u.D) (hj : 0 < j) :
    (dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j * (l + 1)) / j + C * (l + 1) ≤
      A.u.L ^ 2 / 4 := by
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hL : (10 : ℝ) ^ (12 : ℕ) ≤ A.u.L := pv_L_ge_pow A.u
  have hL1 : (1 : ℝ) ≤ A.u.L := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans hL
  have hP2 : (2 : ℝ) ≤ A.u.P := pv_P_ge_two A.u
  have hP1 : (1 : ℝ) ≤ A.u.P := by linarith only [hP2]
  have hJj : (dynJ A l j : ℝ) / j ≤ 1 / A.u.P ^ (2000 * Param.A) := by
    rw [div_le_iff₀ hjpos, mul_comm, ← dynRate_full A hl]
    exact dynJ_le A l j
  have hT : (dynT A l : ℝ) ≤ 2 * A.u.P ^ (200 * Param.A) := (dynT_full A hl).2
  have hT6 : (dynT A l : ℝ) ^ 6 ≤ 64 * A.u.P ^ (1200 * Param.A) := by
    calc (dynT A l : ℝ) ^ 6 ≤ (2 * A.u.P ^ (200 * Param.A)) ^ 6 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hT 6
      _ = 64 * (A.u.P ^ (200 * Param.A)) ^ 6 := by ring
      _ = 64 * A.u.P ^ (1200 * Param.A) := by rw [← pow_mul]; congr 2
  have hCl : C * ((l : ℝ) + 1) ≤ A.u.L ^ 2 / 8 := by
    have hl' : (l : ℝ) ≤ (A.u.Y : ℝ) * (A.u.t : ℝ) := pv_level_bound (dvd_of_eq hl)
    have hY1 : (1 : ℝ) ≤ A.u.Y := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans (pv_Y_ge_pow A.u)
    have ht1 : (1 : ℝ) ≤ A.u.t := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans (pv_t_ge_pow A.u)
    have hl2 : (l : ℝ) + 1 ≤ 2 * (A.u.Y : ℝ) * (A.u.t : ℝ) := by nlinarith only [hl', hY1, ht1]
    have hY4 : (A.u.Y : ℝ) ^ 4 ≤ A.u.t := pv_Y_pow_four_le_t A.u
    have ht_big : (16 : ℝ) ^ 2 ≤ A.u.t :=
      (by norm_num : (16 : ℝ) ^ 2 ≤ 10 ^ 12).trans (pv_t_ge_pow A.u)
    have h16 : 16 * (A.u.Y : ℝ) ^ 2 ≤ (A.u.t : ℝ) := by
      have hsq : (16 * (A.u.Y : ℝ) ^ 2) ^ 2 ≤ (A.u.t : ℝ) ^ 2 := by
        calc (16 * (A.u.Y : ℝ) ^ 2) ^ 2 = (16 : ℝ) ^ 2 * (A.u.Y : ℝ) ^ 4 := by ring
          _ ≤ (A.u.t : ℝ) * (A.u.t : ℝ) :=
              mul_le_mul ht_big hY4 (by positivity) (by positivity)
          _ = (A.u.t : ℝ) ^ 2 := (sq _).symm
      exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)
    calc C * ((l : ℝ) + 1)
        ≤ (A.u.Y : ℝ) * (2 * (A.u.Y : ℝ) * (A.u.t : ℝ)) :=
            mul_le_mul hY hl2 (by positivity) (Nat.cast_nonneg _)
      _ = (16 * (A.u.Y : ℝ) ^ 2) * (A.u.t : ℝ) / 8 := by ring
      _ ≤ (A.u.t : ℝ) * (A.u.t : ℝ) / 8 := by gcongr
      _ ≤ A.u.L * A.u.L / 8 := by gcongr <;> exact pv_L_ge_t A.u
      _ = A.u.L ^ 2 / 8 := by ring
  have h1st : (dynJ A l j : ℝ) / j * ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1)) ≤ A.u.L ^ 2 / 8 := by
    have hCL2 : C * ((l : ℝ) + 1) ≤ A.u.P ^ (1200 * Param.A) := by
      refine hCl.trans ?_
      have h1 : A.u.L ^ 2 / 8 ≤ A.u.L ^ 2 := by nlinarith only [sq_nonneg A.u.L]
      exact h1.trans ((pv_L_pow_le_P A.u (by decide)).trans (le_self_pow₀ hP1 (by decide)))
    have hsum : (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1) ≤ 65 * A.u.P ^ (1200 * Param.A) := by
      linarith only [hT6, hCL2]
    have hPbig : (65 : ℝ) ≤ A.u.P ^ (800 * Param.A) := by
      calc (65 : ℝ) ≤ 2 ^ 7 := by norm_num
        _ ≤ A.u.P ^ 7 := pow_le_pow_left₀ (by norm_num) hP2 7
        _ ≤ A.u.P ^ (800 * Param.A) := pow_le_pow_right₀ hP1 (by unfold Param.A; decide)
    have hdiv : 1 / A.u.P ^ (2000 * Param.A) * (65 * A.u.P ^ (1200 * Param.A)) ≤ 1 := by
      refine inv_pow_mul_le_one hP1 ?_
      calc 65 * A.u.P ^ (1200 * Param.A)
          ≤ A.u.P ^ (800 * Param.A) * A.u.P ^ (1200 * Param.A) :=
              mul_le_mul_of_nonneg_right hPbig (by positivity)
        _ = A.u.P ^ (2000 * Param.A) := by rw [← pow_add]; congr 1
    calc (dynJ A l j : ℝ) / j * ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1))
        ≤ 1 / A.u.P ^ (2000 * Param.A) * (65 * A.u.P ^ (1200 * Param.A)) :=
            mul_le_mul hJj hsum (by positivity) (by positivity)
      _ ≤ 1 := hdiv
      _ ≤ A.u.L ^ 2 / 8 := by nlinarith only [hL]
  calc (dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j * (l + 1)) / j + C * (l + 1)
      = (dynJ A l j : ℝ) / j * ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1)) + C * ((l : ℝ) + 1) := by ring
    _ ≤ A.u.L ^ 2 / 8 + A.u.L ^ 2 / 8 := add_le_add h1st hCl
    _ = A.u.L ^ 2 / 4 := by ring

private lemma price_switch {l j : ℕ} {C : ℝ} (hC : 0 ≤ C) (hY : C ≤ A.u.Y)
    (i : pIndex A.u) (hi : pLvl A.u i = 2 ^ l) {h : ℝ} (hh : h ≤ pAllowance A.u i) :
    dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j * (l + 1 + 4 ^ l * h) ≤
      j * Jets.Raw.charge A.u i := by
  have hd : (4 : ℝ) ^ l = (pLvl A.u i : ℝ) ^ 2 := by
    rw [hi, Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      ← pow_mul, ← pow_mul, mul_comm]
  rw [hd]
  have hL : (10 : ℝ) ^ (12 : ℕ) ≤ A.u.L := pv_L_ge_pow A.u
  have hL1 : (1 : ℝ) ≤ A.u.L := (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans hL
  have hX2 : (2 : ℝ) ≤ A.u.X := param_X_ge_two A.u.base
  have hX1 : (1 : ℝ) ≤ A.u.X := by linarith only [hX2]
  have hCL : C ≤ A.u.L := hY.trans (pv_Y_le_L A.u)
  have hlL : (l : ℝ) ≤ A.u.L ^ 2 := pv_level_le_L_sq (hi ▸ pLvl_dvd A.u i)
  cases i with
  | none =>
    have hne : 2 ^ l ≠ A.u.D := hi ▸ (pv_dF_lt_D A.u).ne
    simp only [pAllowance, pLvl, Jets.Raw.charge] at hh ⊢
    have hdF : (pdF A.u : ℝ) = A.u.X ^ 5 := by unfold pdF ParamV.X Param.X; norm_cast
    rw [hdF]
    have hT6 : (dynT A l : ℝ) ^ 6 ≤ 64 * A.u.L ^ 600 := by
      calc (dynT A l : ℝ) ^ 6 ≤ (2 * A.u.L ^ 100) ^ 6 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (dynT_coarse A hne).2 6
        _ = 64 * A.u.L ^ 600 := by ring
    have hJ : (dynJ A l j : ℝ) ≤ j * (20 * A.u.L) := by
      refine (dynJ_le A l j).trans ?_
      rw [dynRate_coarse A hne]
      gcongr; exact (pv_dim_le_Y A.u).trans (pv_Y_le_L A.u)
    have h64 : 64 * A.u.L ^ 600 ≤ A.u.L ^ 601 := by
      calc 64 * A.u.L ^ 600 ≤ A.u.L * A.u.L ^ 600 := by gcongr; linarith only [hL]
        _ = A.u.L ^ 601 := by rw [← pow_succ']
    have hl1 : C * ((l : ℝ) + 1) ≤ A.u.L ^ 601 := by
      have hc1 : C * ((l : ℝ) + 1) ≤ A.u.L * (2 * A.u.L ^ 2) :=
        mul_le_mul hCL (by nlinarith only [hlL, hL1]) (by positivity) (by positivity)
      have h2L3 : 2 * A.u.L ^ 3 ≤ A.u.L ^ 601 := by
        have : (2 : ℝ) ≤ A.u.L ^ 598 := (by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (hL.trans (le_self_pow₀ hL1 (by decide)))
        calc 2 * A.u.L ^ 3 ≤ A.u.L ^ 598 * A.u.L ^ 3 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = A.u.L ^ 601 := by rw [← pow_add]
      linarith only [hc1, h2L3, show A.u.L * (2 * A.u.L ^ 2) = 2 * A.u.L ^ 3 by ring]
    have hL601X : A.u.L ^ 601 ≤ A.u.X := pv_L_pow_le_X A.u (by decide)
    have hX10h : (A.u.X ^ 5) ^ 2 * h ≤ A.u.X ^ 32 := by
      calc (A.u.X ^ 5) ^ 2 * h ≤ (A.u.X ^ 5) ^ 2 * A.u.X ^ 22 :=
              mul_le_mul_of_nonneg_left hh (by positivity)
        _ = A.u.X ^ 32 := by ring
    have h20L2 : 20 * A.u.L * (3 * A.u.L) ≤ A.u.X := by
      have h60 : 60 * A.u.L ^ 2 ≤ A.u.L ^ 3 := by
        calc 60 * A.u.L ^ 2 ≤ A.u.L * A.u.L ^ 2 := by gcongr; linarith only [hL]
          _ = A.u.L ^ 3 := by rw [← pow_succ']
      calc 20 * A.u.L * (3 * A.u.L) = 60 * A.u.L ^ 2 := by ring
        _ ≤ A.u.L ^ 3 := h60
        _ ≤ A.u.X := pv_L_pow_le_X A.u (by decide)
    have hinner : (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1 + (A.u.X ^ 5) ^ 2 * h) ≤
        3 * A.u.L * A.u.X ^ 32 := by
      have h1 : A.u.L ^ 601 ≤ A.u.L * A.u.X ^ 32 :=
        hL601X.trans (le_mul_of_one_le_left (by positivity) hL1 |>.trans
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hX1 (by decide)) (pv_L_pos A.u).le))
      have h2 : C * ((A.u.X ^ 5) ^ 2 * h) ≤ A.u.L * A.u.X ^ 32 := by
        by_cases hh0 : 0 ≤ (A.u.X ^ 5) ^ 2 * h
        · exact mul_le_mul hCL hX10h hh0 (pv_L_pos A.u).le
        · exact (mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_ge hh0)).trans (by positivity)
      calc (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1 + (A.u.X ^ 5) ^ 2 * h)
          = (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1) + C * ((A.u.X ^ 5) ^ 2 * h) := by ring
        _ ≤ A.u.L ^ 601 + A.u.L ^ 601 + A.u.L * A.u.X ^ 32 := by linarith only [hT6, h64, hl1, h2]
        _ ≤ A.u.L * A.u.X ^ 32 + A.u.L * A.u.X ^ 32 + A.u.L * A.u.X ^ 32 := by linarith only [h1]
        _ = 3 * A.u.L * A.u.X ^ 32 := by ring
    calc dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j * (l + 1 + (A.u.X ^ 5) ^ 2 * h)
        = dynJ A l j * ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1 + (A.u.X ^ 5) ^ 2 * h)) := by ring
      _ ≤ (j * (20 * A.u.L)) * (3 * A.u.L * A.u.X ^ 32) := by
          rcases le_or_gt 0 ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1 + (A.u.X ^ 5) ^ 2 * h)) with hnn | hneg
          · exact mul_le_mul hJ hinner hnn (by positivity)
          · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le).trans (by positivity)
      _ = j * (20 * A.u.L * (3 * A.u.L)) * A.u.X ^ 32 := by ring
      _ ≤ j * A.u.X * A.u.X ^ 32 := by gcongr
      _ = j * A.u.X ^ 33 := by ring
  | some _ =>
    have he : 2 ^ l = A.u.D := hi.symm
    simp only [pAllowance, pLvl, Jets.Raw.charge] at hh ⊢
    have hP2 : (2 : ℝ) ≤ A.u.P := pv_P_ge_two A.u
    have hP1 : (1 : ℝ) ≤ A.u.P := by linarith only [hP2]
    have hJ : (dynJ A l j : ℝ) ≤ j / A.u.P ^ (2000 * Param.A) := by
      have := dynJ_le A l j; rw [dynRate_full A he, mul_one_div] at this; exact this
    have hT6 : (dynT A l : ℝ) ^ 6 ≤ 64 * A.u.P ^ (1200 * Param.A) := by
      calc (dynT A l : ℝ) ^ 6 ≤ (2 * A.u.P ^ (200 * Param.A)) ^ 6 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (dynT_full A he).2 6
        _ = 64 * (A.u.P ^ (200 * Param.A)) ^ 6 := by ring
        _ = 64 * A.u.P ^ (1200 * Param.A) := by rw [← pow_mul]; congr 2
    have hD : (A.u.D : ℝ) = A.u.P ^ Param.B := pv_D_eq_P_pow_B A.u
    have h1 : (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1) ≤ A.u.P ^ (2000 * Param.A) / 2 := by
      have hCl : C * ((l : ℝ) + 1) ≤ A.u.L ^ 4 := by
        have h1' : C * ((l : ℝ) + 1) ≤ A.u.L * (2 * A.u.L ^ 2) :=
          mul_le_mul hCL (by nlinarith only [hlL, hL1]) (by positivity) (by positivity)
        have h2' : 2 * A.u.L ^ 3 ≤ A.u.L ^ 4 := by
          calc 2 * A.u.L ^ 3 ≤ A.u.L * A.u.L ^ 3 := by gcongr; linarith only [hL]
            _ = A.u.L ^ 4 := by rw [← pow_succ']
        linarith only [h1', h2', show A.u.L * (2 * A.u.L ^ 2) = 2 * A.u.L ^ 3 by ring]
      have hClP : C * ((l : ℝ) + 1) ≤ A.u.P ^ (1200 * Param.A) :=
        hCl.trans ((pv_L_pow_le_P A.u (by decide)).trans (le_self_pow₀ hP1 (by decide)))
      have h130 : (130 : ℝ) ≤ A.u.P ^ (800 * Param.A) := by
        calc (130 : ℝ) ≤ 2 ^ 8 := by norm_num
          _ ≤ A.u.P ^ 8 := pow_le_pow_left₀ (by norm_num) hP2 8
          _ ≤ A.u.P ^ (800 * Param.A) := pow_le_pow_right₀ hP1 (by unfold Param.A; decide)
      have h65 : 65 * A.u.P ^ (1200 * Param.A) ≤ A.u.P ^ (2000 * Param.A) / 2 := by
        have hmul : 130 * A.u.P ^ (1200 * Param.A) ≤ A.u.P ^ (2000 * Param.A) := by
          calc 130 * A.u.P ^ (1200 * Param.A)
              ≤ A.u.P ^ (800 * Param.A) * A.u.P ^ (1200 * Param.A) :=
                  mul_le_mul_of_nonneg_right h130 (by positivity)
            _ = A.u.P ^ (2000 * Param.A) := by rw [← pow_add]; congr 1
        linarith only [hmul]
      linarith only [hT6, hClP, h65]
    have hD2_big : (1 : ℝ) ≤ (A.u.D : ℝ) ^ 2 / A.u.P ^ (Param.C + 200 * Param.A) := by
      rw [hD, ← pow_mul]
      exact one_le_pow_div_pow hP1 (by unfold Param.B Param.C Param.A; decide)
    have h2 : C * ((A.u.D : ℝ) ^ 2 * h) ≤
        A.u.P ^ (2000 * Param.A) * ((A.u.D : ℝ) ^ 2 / A.u.P ^ (Param.C + 200 * Param.A)) / 2 := by
      have hC_le : 2 * C ≤ A.u.P ^ (100000000 - (Param.C + 200 * Param.A)) := by
        have h2C : 2 * C ≤ A.u.L ^ 2 := by
          calc 2 * C ≤ 2 * A.u.L := by linarith only [hCL]
            _ ≤ A.u.L * A.u.L := by gcongr; linarith only [hL]
            _ = A.u.L ^ 2 := (sq _).symm
        exact h2C.trans ((pv_L_pow_le_P A.u (by decide)).trans
          (le_self_pow₀ hP1 (by unfold Param.C Param.A; decide)))
      have hCh : C * h ≤ (1 / 2) / A.u.P ^ (Param.C + 200 * Param.A) := by
        have h1' : C * h ≤ C / A.u.P ^ 100000000 := by
          have := mul_le_mul_of_nonneg_left hh hC
          simpa only [mul_one_div] using this
        exact h1'.trans (div_pow_le_div_pow hP1
          (by unfold Param.C Param.A; decide) hC_le)
      have hP2000 : (1 : ℝ) ≤ A.u.P ^ (2000 * Param.A) := one_le_pow₀ hP1
      calc C * ((A.u.D : ℝ) ^ 2 * h)
          = (A.u.D : ℝ) ^ 2 * (C * h) := by ring
        _ ≤ (A.u.D : ℝ) ^ 2 * ((1 / 2) / A.u.P ^ (Param.C + 200 * Param.A)) :=
            mul_le_mul_of_nonneg_left hCh (by positivity)
        _ = 1 * ((A.u.D : ℝ) ^ 2 / A.u.P ^ (Param.C + 200 * Param.A)) / 2 := by ring
        _ ≤ A.u.P ^ (2000 * Param.A) * ((A.u.D : ℝ) ^ 2 / A.u.P ^ (Param.C + 200 * Param.A)) / 2 := by
            gcongr
    have hcomb : (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1 + (A.u.D : ℝ) ^ 2 * h) ≤
        A.u.P ^ (2000 * Param.A) * ((A.u.D : ℝ) ^ 2 / A.u.P ^ (Param.C + 200 * Param.A)) := by
      have h1' : (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1) ≤
          A.u.P ^ (2000 * Param.A) * ((A.u.D : ℝ) ^ 2 / A.u.P ^ (Param.C + 200 * Param.A)) / 2 :=
        h1.trans (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hD2_big) (by norm_num))
      linarith only [h1', h2, show (dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1 + (A.u.D : ℝ) ^ 2 * h) =
        ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1)) + C * ((A.u.D : ℝ) ^ 2 * h) by ring]
    calc dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j * (l + 1 + (A.u.D : ℝ) ^ 2 * h)
        = dynJ A l j * ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1 + (A.u.D : ℝ) ^ 2 * h)) := by ring
      _ ≤ (j / A.u.P ^ (2000 * Param.A)) *
          (A.u.P ^ (2000 * Param.A) * ((A.u.D : ℝ) ^ 2 / A.u.P ^ (Param.C + 200 * Param.A))) := by
          rcases le_or_gt 0 ((dynT A l : ℝ) ^ 6 + C * ((l : ℝ) + 1 + (A.u.D : ℝ) ^ 2 * h)) with hnn | hneg
          · exact mul_le_mul hJ hcomb hnn (by positivity)
          · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le).trans (by positivity)
      _ = j * ((A.u.D : ℝ) ^ 2 / A.u.P ^ (Param.C + 200 * Param.A)) :=
          div_mul_pow_cancel hP1 (2000 * Param.A)

private lemma price_growth {l j : ℕ} {C : ℝ} (hC : 0 ≤ C) (hj : 0 < j) :
    (dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j) / j + C ≤
      dynRate A l * ((dynT A l : ℝ) ^ 6 + C) + C := by
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have h : (dynJ A l j : ℝ) / j ≤ dynRate A l :=
    (div_le_iff₀ hjpos).mpr (by rw [mul_comm]; exact dynJ_le A l j)
  calc (dynJ A l j * (dynT A l : ℝ) ^ 6 + C * dynJ A l j) / j + C
      = ((dynJ A l j : ℝ) / j) * ((dynT A l : ℝ) ^ 6 + C) + C := by ring
    _ ≤ dynRate A l * ((dynT A l : ℝ) ^ 6 + C) + C := by gcongr

end DynSizes

/-! ## Section 3: Local/Global Cost Bookkeeping (`Eval/{LocalSum,RateSum,Slope,CostAux,Cost,Short}`) -/

private lemma cost_mono {ι κ : Type} {A : Matrix ι κ ℂ} {a b : ℝ}
    (ha : Jets.Raw.Cost A a) (h : a ≤ b) : Jets.Raw.Cost A b := by
  obtain ⟨f, h1, h2, h3, h4⟩ := ha
  exact ⟨f, h1, h2, h3.trans h, h4⟩

private lemma seriesCost_mono {ι κ : Type} {A : Matrix ι κ (PowerSeries ℂ)} {j : ℕ} {a b : ℝ}
    (ha : Jets.Raw.SeriesCost j A a) (h : a ≤ b) : Jets.Raw.SeriesCost j A b := by
  obtain ⟨f, h1, h2, h3, h4⟩ := ha
  exact ⟨f, h1, h2, h3.trans h, h4⟩

private lemma slopedCost_mono {ι κ : Type} {A : Matrix ι κ (PowerSeries ℂ)} {j : ℕ}
    {s : World → ℝ} {a b : ℝ}
    (ha : Jets.Raw.SlopedCost j s A a) (h : a ≤ b) : Jets.Raw.SlopedCost j s A b := by
  obtain ⟨hs, ns, f, h1, h2, h3, h4⟩ := ha
  exact ⟨hs, ns, f, h1, h2, h3.trans h, h4⟩

private lemma slopedCost_series {ι κ : Type} {A : Matrix ι κ (PowerSeries ℂ)} {j : ℕ}
    {s : World → ℝ} {a : ℝ} (h : Jets.Raw.SlopedCost j s A a) :
    Jets.Raw.SeriesCost j A a := by
  obtain ⟨hs, ns, f, hf, nf, hb, hA⟩ := h
  refine ⟨fun w => f w + s w, WFinite.add hf hs, fun w => add_nonneg (nf w) (ns w),
    by rwa [asum_add], fun w x y n => ?_⟩
  refine (hA w x y n).trans (Real.exp_le_exp.mpr ?_)
  rw [add_mul]
  gcongr
  · exact le_add_of_nonneg_right (ns w)
  · exact le_add_of_nonneg_left (nf w)

private lemma cost_of_short {ι κ : Type} {A : Matrix ι κ ℂ} {K : Amb}
    {S : Set Nat.Primes} {a : ℝ}
    (hS : S.Finite) (ha : 0 ≤ a) (h : ∀ i j, ShaAvMxBaseV1.Short K S a (A i j)) :
    Jets.Raw.Cost A (((S.ncard : ℝ) + 1) * a) := by
  classical
  let f (p : Nat.Primes) := if p ∈ S then a else 0
  refine ⟨wbase a f, WFinite.wbase a ?_, ?_, ?_, ?_⟩
  · filter_upwards [hS.eventually_cofinite_notMem] with p hp using ite_eq_right hp
  · rintro (_ | _)
    · exact ha
    · change 0 ≤ f _; unfold f; split <;> positivity
  · rw [asum_wbase a hS.toFinset]
    · rw [Finset.sum_congr rfl (g := fun _ => a)
        (fun p hp => ite_eq_left (hS.mem_toFinset.mp hp)), Finset.sum_const, nsmul_eq_mul,
        Set.ncard_eq_toFinset_card S hS]
      exact le_of_eq (by ring)
    · exact fun _ hp => ite_eq_right (mt hS.mem_toFinset.mpr hp)
  · intro w i j
    cases w with
    | inf => exact (h i j).bound _
    | @fin p e =>
      change _ ≤ Real.exp (f p)
      unfold f
      split
      · exact (h i j).bound _
      · rw [Real.exp_zero]
        exact (h i j).integral _ ‹_›

private def BothCosts {ι κ : Type} (A : Matrix ι κ (PowerSeries ℂ))
    (J a b : ℝ) (s : World → ℝ) : Prop :=
  Jets.Raw.Cost (A.map PowerSeries.constantCoeff) (a + J * b) ∧
    ∀ j : ℕ, 0 < j → Jets.Raw.SlopedCost j s A ((a + J * b) / j + b)

private lemma bothCosts_of_bound {ι κ : Type} {A : Matrix ι κ (PowerSeries ℂ)}
    {r s : World → ℝ} {J a b : ℝ} (hJ : 0 ≤ J)
    (fr : WFinite r) (nr : ∀ w, 0 ≤ r w) (ar : asum r ≤ a)
    (fs : WFinite s) (ns : ∀ w, 0 ≤ s w) (as' : asum s ≤ b)
    (h : ∀ w x y n, w.v (PowerSeries.coeff n (A x y)) ≤
      Real.exp (r w + (J + n) * s w)) :
    BothCosts A J a b s := by
  let t := fun w => r w + J * s w
  have ft : WFinite t := WFinite.add fr (WFinite.const_mul fs _)
  have nt : ∀ w, 0 ≤ t w := fun _ => add_nonneg (nr _) (mul_nonneg hJ (ns _))
  have ht : asum t ≤ a + J * b := by
    rw [asum_add, asum_const_mul]
    exact add_le_add ar (mul_le_mul_of_nonneg_left as' hJ)
  constructor
  · refine ⟨t, ft, nt, ht, fun w x y => ?_⟩
    simpa [t] using h w x y 0
  · intro j hj
    have hpos : 0 ≤ (j : ℝ)⁻¹ := by positivity
    refine ⟨fs, ns, fun w => (j : ℝ)⁻¹ * t w, WFinite.const_mul ft _,
      fun w => mul_nonneg hpos (nt w), ?_, ?_⟩
    · rw [asum_const_mul, div_eq_inv_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ht hpos) as'
    · intro w x y n
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (j : ℝ) ≠ 0), one_mul]
      simpa only [t, add_mul, add_assoc] using h w x y n

private def slackMass (s : Slack) : ℝ := asum (fun w => Real.log (s.toFun w))

private lemma slackMass_nonneg (s : Slack) : 0 ≤ slackMass s :=
  asum_nonneg (slack_wFinite_log s) (fun w => Real.log_nonneg (slack_one_le s w))

private def rateConst (X : AV) (s : Slack) (e : ℕ) : ℝ :=
  ((e : ℝ) + 4) * (slackMass s + 3 * slackMass (SAV.MX.baseSlack X) + 1)

private lemma rateConst_nonneg (X : AV) (s : Slack) (e : ℕ) : 0 ≤ rateConst X s e := by
  have := slackMass_nonneg s
  have := slackMass_nonneg (SAV.MX.baseSlack X)
  unfold rateConst; positivity

private lemma atom_sum_le {X : AV} {w : World} {l m n : ℕ} {M r : ℝ}
    (hM : (SAV.MX.baseSlack X).toFun w ≤ M) (hm : 4 ^ l * m ≤ m + n)
    {d e k : ℕ} (hd : d ≤ e * (m + n)) {f : SAV.MX.Atom X l m n → ℂ}
    (hf : ∀ a, w.v (f a) ≤ Real.exp r * M ^ (4 ^ l * m + n + d + k)) :
    letI := X.fin
    w.v (∑ a, f a) ≤
      Real.exp (r + ((m : ℝ) + n + k) * (((e : ℝ) + 4) * Real.log M)) := by
  letI := X.fin
  have hM' : 1 ≤ M := (slack_one_le _ _).trans hM
  have hM'' : 0 < M := one_pos.trans_le hM'
  have hc : w.loss (Fintype.card (SAV.MX.Atom X l m n)) ≤ M ^ (4 ^ l * m + n) := by
    rw [SAV.MX.card_atom, Nat.cast_pow]
    cases w with
    | inf g =>
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        ((SAV.MX.card_le_base X (.inf g)).trans hM) _
    | fin => exact one_le_pow₀ hM'
  refine (v_sum w _ f (by positivity) (fun a _ => hf a)).trans ?_
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [mul_left_comm, ← pow_add]
  have hn : 4 ^ l * m + n + (4 ^ l * m + n + d + k) ≤ (m + n + k) * (e + 4) := by
    rw [add_mul (m + n), mul_add (m + n), mul_comm _ e, mul_add k]; omega
  suffices Real.exp r * M ^ ((m + n + k) * (e + 4)) = _ from
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM' hn) (Real.exp_pos r).le) this.le
  rw [Real.exp_add, ← mul_assoc, ← Nat.cast_add, ← Nat.cast_add,
    show (e : ℝ) + 4 = ((e + 4 : ℕ) : ℝ) by norm_cast, ← Nat.cast_mul,
    Real.exp_nat_mul, Real.exp_log hM'']

private lemma proximity_log {X : AV} [X.Standard] [X.Algebraic]
    {b : X.ι → ℂ} {y : X.pts} (h : letI := X.fin; b ⬝ᵥ X.coord y ≠ 0) (w : World) :
    letI : MetricKit := MetricBuild.metricKit_uncond
    letI := X.fin
    Real.log (SAV.MX.proximity X b y w) =
      3 * Real.log ((SAV.MX.baseSlack X).toFun w) - Real.log (X.weight w y) -
        Real.log (w.v (b ⬝ᵥ X.coord y)) := by
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI := X.fin
  have h1 := (Metric.av_weight_pos X w y).ne'
  have h2 := (w.v.pos h).ne'
  have hb := (slack_pos (SAV.MX.baseSlack X) w).ne'
  change Real.log ((SAV.MX.baseSlack X).toFun w ^ 3 / (X.weight w y * w.v (b ⬝ᵥ X.coord y))) = _
  rw [Real.log_div (pow_ne_zero _ hb) (mul_ne_zero h1 h2), Real.log_pow, Real.log_mul h1 h2,
    ← sub_sub]
  norm_num

private lemma evalRate_asum {X : AV} [X.Standard] [X.Algebraic]
    {b : X.ι → ℂ} {y : X.pts}
    (h : letI := X.fin; b ⬝ᵥ X.coord y ≠ 0)
    (ha : letI := X.fin; b ⬝ᵥ X.coord y ∈ alg)
    (hf : WFinite (fun w => Real.log (X.weight w y)))
    (hy : 0 ≤ X.height y) (s : Slack) (l e : ℕ) :
    let f := fun w => ((e : ℝ) + 4) * Real.log (SAV.MX.evalRate s l w (SAV.MX.proximity X b y w))
    WFinite f ∧ asum f ≤ rateConst X s e * (l + 1 + X.height y) := by
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI := X.fin
  have hpl : ∀ w, Real.log (SAV.MX.proximity X b y w) =
      3 * Real.log ((SAV.MX.baseSlack X).toFun w) - Real.log (X.weight w y) -
        Real.log (w.v (b ⬝ᵥ X.coord y)) := proximity_log h
  have hp : WFinite (fun w => Real.log (SAV.MX.proximity X b y w)) :=
    WFinite.congr (WFinite.sub (WFinite.sub (WFinite.const_mul (slack_wFinite_log _) 3) hf)
      (WFinite.log_v ha)) (fun w => (hpl w).symm)
  have hr : (fun w => Real.log (SAV.MX.evalRate s l w (SAV.MX.proximity X b y w))) =
      fun w => ((l : ℝ) + 1) * Real.log (s.toFun w) + Real.log (SAV.MX.proximity X b y w) := by
    funext w
    have ne : SAV.MX.proximity X b y w ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (slack_pos _ w).ne')
        (mul_ne_zero (Metric.av_weight_pos X w y).ne' (w.v.pos h).ne')
    change Real.log (s.toFun w ^ (l + 1) * SAV.MX.proximity X b y w) = _
    rw [Real.log_mul (pow_ne_zero _ (slack_pos s w).ne') ne, Real.log_pow,
      Nat.cast_add, Nat.cast_one]
  have hpa : asum (fun w => Real.log (SAV.MX.proximity X b y w)) =
      3 * slackMass (SAV.MX.baseSlack X) + X.height y := by
    rw [asum_congr hpl, asum_sub, asum_sub, asum_const_mul, asum_log_v ha, sub_zero]
    have hh : X.height y = -asum (fun w => Real.log (X.weight w y)) := rfl
    rw [hh, slackMass]
    ring
  constructor
  · refine WFinite.const_mul ?_ _
    rw [hr]
    exact WFinite.add (WFinite.const_mul (slack_wFinite_log s) _) hp
  · rw [asum_const_mul, hr, asum_add, asum_const_mul, hpa, rateConst, mul_assoc ((e : ℝ) + 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hms := slackMass_nonneg s
    have hmb := slackMass_nonneg (SAV.MX.baseSlack X)
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    unfold slackMass at hms hmb ⊢
    nlinarith only [hms, hmb, hy, hl0]

section EvalCosts
variable [D : ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory]

private def evSlack (X : AV) : Slack :=
  @SAV.MX.evalSlack (savNNData D) X

private def evConst (X : AV) : ℝ :=
  rateConst X (evSlack X) (avE X)

private lemma evConst_nonneg (X : AV) : 0 ≤ evConst X := rateConst_nonneg ..

private def evSlope (X : AV) (b : X.ι → ℂ) (l : ℕ) (s : Slack) (x : X.pts) (w : World) : ℝ :=
  letI := X.add
  ((avE X : ℝ) + 4) * Real.log (SAV.MX.evalRate s l w (SAV.MX.proximity X b ((2 ^ l : ℕ) • x) w))

private def axSlope (X : AV) (b : X.ι → ℂ) (l : ℕ) : World → ℝ :=
  letI := X.add
  evSlope X b l (evSlack X) 0

private lemma sav_evalKit : @SAV.MX.EvalKit (savNNData D) :=
  @SAV.MX.evalKit (savNNData D) (savNNTheory D hT) MetricBuild.metricKit_uncond pathKit_uncond

private lemma sav_growthProps (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)] :
    @SAV.MX.GrowthProps (savNNData D) X (evSlack X) :=
  @SAV.MX.growthProps (savNNData D) sav_evalKit X _ _ _

private lemma slope_nonneg {X : AV} [X.Standard] [X.Algebraic]
    {K : Amb} {b : X.ι → ℂ} {l : ℕ} {x : X.pts}
    (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hb : letI := X.fin; letI := X.add; b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (s : Slack) (w : World) :
    0 ≤ evSlope X b l s x w := by
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI := X.add; letI := X.fin
  have hbp := @SAV.MX.Conjectures.Bsd.ShaAvArenaV2.MX.Pole.budget_proximity
    X K b ((2 ^ l : ℕ) • x) MetricBuild.metricKit_uncond _ _ h hb w
  exact mul_nonneg (by positivity) (Real.log_nonneg (SAV.MX.one_le_evalRate s l w hbp.one))

private lemma slope_asum {X : AV} [X.Standard] [X.Algebraic]
    {K : Amb} [NumberField K] {b : X.ι → ℂ} {l : ℕ} {x : X.pts}
    (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hx : X.toPV.Rat alg x)
    (hb : letI := X.fin; letI := X.add; b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (s : Slack) :
    WFinite (evSlope X b l s x) ∧
    asum (evSlope X b l s x) ≤ rateConst X s (avE X) * (l + 1 + 4 ^ l * X.height x) := by
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI := X.add; letI := X.fin
  have hy : X.toPV.Rat alg ((2 ^ l : ℕ) • x) := av_defined_rat_nsmul X (av_defined_alg X) (2 ^ l) hx
  have he : X.height ((2 ^ l : ℕ) • x) = 4 ^ l * X.height x := by
    rw [av_height_nsmul X (2 ^ l) hx, Nat.cast_pow, Nat.cast_ofNat, pow_right_comm]
    norm_num
  rw [← he]
  refine evalRate_asum hb ?_ (av_wFinite_log_weight X hy) (av_height_nonneg X hy) s l (avE X)
  exact alg.sum_mem fun i _ => alg.mul_mem (le_alg K (h.mem i)) (hy i)

private lemma slope_bound {X : AV} [X.Standard] [X.Algebraic]
    {K : Amb} {b : X.ι → ℂ} {l m n N : ℕ} {x : X.pts}
    {ι κ : Type} {g : ι → X.pts} {s : Slack} {t : ShaAvApproxBaseV1.Arc X.toPV Unit}
    (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hs : ∀ w, (SAV.MX.baseSlack X).toFun w ≤ s.toFun w)
    (ht : @SAV.MX.AtomBound (savNNData D) X s (infFromP257 (augRes_mvps_eq Unit).symm t))
    (hg : letI := X.add; ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hb : letI := X.fin; letI := X.add; b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (hm : 4 ^ l * m ≤ m + n) (hN : N ≤ avE X * (m + n))
    (w : World) {r : ℝ} {A : Matrix (ShaAvMxBaseV1.Atom X l m n) κ ℂ}
    (hA : ∀ a c, w.v (A a c) ≤ Real.exp r) (i c k) :
    w.v (PowerSeries.coeff k
      (ShaAvMxBaseV1.pathEval X b l (m + n) N g x t (ShaAvMxBaseV1.columns X A) i c)) ≤
      Real.exp (r + ((m : ℝ) + n + k) * evSlope X b l s x w) := by
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI : SAV.NNData := savNNData D
  letI := X.add; letI := X.fin
  rw [pathEval_eq_sav, columns_eq_sav]
  change w.v (MvPowerSeries.coeff (Finsupp.single () k) _) ≤ _
  rw [SAV.MX.pathEval_apply, SAV.MX.coeff_pathPacket_columns]
  have hp := @SAV.MX.Conjectures.Bsd.ShaAvArenaV2.MX.Pole.budget_proximity
    X K b ((2 ^ l : ℕ) • x) MetricBuild.metricKit_uncond _ _ h hb w
  have hwpos : ∀ j : Fin (AV.g X), 0 < (@SAV.AV.wt (savNNData D) X) j :=
    (instFactAvWtPos X).out
  refine atom_sum_le ((hs w).trans (SAV.MX.le_evalRate s l w hp.one)) hm
    ((SAV.Taylor.degree_le_weight hwpos _).trans (i.2.property.trans hN)) ?_
  intro a
  rw [map_mul]
  apply mul_le_mul (hA a c) _ (w.v.nonneg _) (Real.exp_pos _).le
  have hbud : SAV.MX.Budget X b ((2 ^ l : ℕ) • (g i.1 + x)) w
      (SAV.MX.proximity X b ((2 ^ l : ℕ) • x) w) := by
    rw [smul_add, hg i.1, zero_add]; exact hp
  have he := ht h hbud a i.2.val (Finsupp.single () k)
  rw [Finsupp.degree_single] at he
  exact he

private lemma pole_costs {X : AV} [X.Standard] [X.Algebraic]
    {K : Amb} [NumberField K] {b : X.ι → ℂ} {l m n N : ℕ} {x : X.pts}
    {ι κ : Type} {g : ι → X.pts} {s : Slack} {t : ShaAvApproxBaseV1.Arc X.toPV Unit}
    {A : Matrix (ShaAvMxBaseV1.Atom X l m n) κ ℂ} {a : ℝ}
    (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hs : ∀ w, (SAV.MX.baseSlack X).toFun w ≤ s.toFun w)
    (ht : @SAV.MX.AtomBound (savNNData D) X s (infFromP257 (augRes_mvps_eq Unit).symm t))
    (hg : letI := X.add; ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hx : X.toPV.Rat alg x)
    (hb : letI := X.fin; letI := X.add; b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (hm : 4 ^ l * m ≤ m + n) (hN : N ≤ avE X * (m + n))
    (hA : Jets.Raw.Cost A a) :
    BothCosts (ShaAvMxBaseV1.pathEval X b l (m + n) N g x t (ShaAvMxBaseV1.columns X A))
      (m + n) a (rateConst X s (avE X) * (l + 1 + 4 ^ l * X.height x)) (evSlope X b l s x) := by
  obtain ⟨_, fr, nr, ar, hr⟩ := hA
  obtain ⟨fs, as'⟩ := slope_asum h hx hb s
  exact bothCosts_of_bound (by positivity) fr nr ar fs (slope_nonneg h hb s) as'
    (fun w => slope_bound h hs ht hg hb hm hN w (hr w))

private lemma pole_cost_static {X : AV} [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
    {K : Amb} [NumberField K] {b : X.ι → ℂ} {l m n N : ℕ} {x : X.pts}
    {ι κ : Type} {g : ι → X.pts} {A : Matrix (ShaAvMxBaseV1.Atom X l m n) κ ℂ} {a : ℝ}
    (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hg : letI := X.add; ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hx : X.toPV.Rat K x)
    (hb : letI := X.fin; letI := X.add; b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (hm : 4 ^ l * m ≤ m + n) (hN : N ≤ avE X * (m + n))
    (hA : Jets.Raw.Cost A a) :
    Jets.Raw.Cost (ShaAvMxBaseV1.staticEval X b l (m + n) N g x (ShaAvMxBaseV1.columns X A))
      (a + (m + n) * (evConst X * (l + 1 + 4 ^ l * X.height x))) := by
  letI : SAV.NNData := savNNData D
  letI := X.add
  have hp := sav_growthProps X
  have hxalg : X.toPV.Rat alg x := fun i => le_alg K (hx i)
  have he : (ShaAvMxBaseV1.pathEval X b l (m + n) N g x (arcZero X)
      (ShaAvMxBaseV1.columns X A)).map PowerSeries.constantCoeff =
      ShaAvMxBaseV1.staticEval X b l (m + n) N g x (ShaAvMxBaseV1.columns X A) := by
    ext i c
    rw [Matrix.map_apply, pathEval_eq_sav, staticEval_eq_sav]
    exact SAV.MX.constantCoeff_pathEval X b l (m + n) N g x
      (infFromP257 (augRes_mvps_eq Unit).symm (arcZero X)) (ShaAvMxBaseV1.columns X A)
      (i.1, idxToSAV i.2) c rfl
  rw [← he]
  have hz : infFromP257 (augRes_mvps_eq Unit).symm (arcZero X) = 0 :=
    lift_fromP257 (augRes_mvps_eq Unit).symm 0
  have hat : @SAV.MX.AtomBound (savNNData D) X (evSlack X)
      (infFromP257 (augRes_mvps_eq Unit).symm (arcZero X)) := by
    rw [hz]; exact hp.atom (.inl rfl)
  exact (pole_costs h hp.le hat hg hxalg hb hm hN hA).1

private lemma pole_cost_axis {X : AV} [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
    {K : Amb} [NumberField K] {b : X.ι → ℂ} {l m n N j : ℕ}
    {ι κ : Type} {g : ι → X.pts} {A : Matrix (ShaAvMxBaseV1.Atom X l m n) κ ℂ} {a : ℝ}
    (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hg : letI := X.add; ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hm : 4 ^ l * m ≤ m + n) (hN : N ≤ avE X * (m + n))
    (hA : Jets.Raw.Cost A a) (hj : 0 < j) (i : Fin (AV.g X)) :
    letI := X.add
    Jets.Raw.SlopedCost j (axSlope X b l)
      (ShaAvMxBaseV1.pathEval X b l (m + n) N g 0 (paramAxis (avParam X) i)
        (ShaAvMxBaseV1.columns X A))
      ((a + (m + n) * (evConst X * (l + 1))) / j + evConst X * (l + 1)) := by
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI : SAV.NNData := savNNData D
  letI := X.add; letI := X.fin
  have hp := sav_growthProps X
  have hat : @SAV.MX.AtomBound (savNNData D) X (evSlack X)
      (infFromP257 (augRes_mvps_eq Unit).symm (paramAxis (avParam X) i)) := by
    rw [paramAxis_fromP257_eq]
    exact hp.atom (.inr ⟨i, rfl⟩)
  have h0 := (pole_costs h hp.le hat hg (av_defined_rat_zero X (av_defined_alg X))
    (by rw [smul_zero, h.zero]; exact one_ne_zero) hm hN hA).2 j hj
  simpa only [axSlope, evConst, av_height_zero X, mul_zero, add_zero] using h0

private lemma pole_cost_path {X : AV} [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
    {K : Amb} [NumberField K] {b : X.ι → ℂ} {l : ℕ} {x : X.pts}
    {ι : Type} {g : ι → X.pts} {t : ShaAvApproxBaseV1.Arc X.toPV Unit}
    (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hg : letI := X.add; ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hx : X.toPV.Rat K x)
    (hb : letI := X.fin; letI := X.add; b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (ht : t.base = (letI := X.add; 0)) (ht' : ShaAvMxBaseV1.ArcAdm K t) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {κ : Type} {m n N j : ℕ} {A : Matrix (ShaAvMxBaseV1.Atom X l m n) κ ℂ} {a : ℝ},
        4 ^ l * m ≤ m + n → N ≤ avE X * (m + n) → Jets.Raw.Cost A a → 0 < j →
        Jets.Raw.SeriesCost j
          (ShaAvMxBaseV1.pathEval X b l (m + n) N g x t (ShaAvMxBaseV1.columns X A))
          ((a + (m + n) * C) / j + C) := by
  letI : MetricKit := MetricBuild.metricKit_uncond
  letI : SAV.NNData := savNNData D
  letI := X.add
  have hp := sav_growthProps X
  have hxalg : X.toPV.Rat alg x := fun i => le_alg K (hx i)
  obtain ⟨s, hs, ha⟩ := hp.adm (t := infFromP257 (augRes_mvps_eq Unit).symm t) ht (arcAdm_fromP281 ht')
  refine ⟨rateConst X s (avE X) * (l + 1 + 4 ^ l * X.height x), ?_, ?_⟩
  · have := av_height_nonneg X hxalg
    exact mul_nonneg (rateConst_nonneg ..) (by positivity)
  · intro κ m n N j A a hm hN hA hj
    exact slopedCost_series ((pole_costs h (fun w => (hp.le w).trans (hs w)) ha hg hxalg hb hm hN hA).2 j hj)

private lemma pole_integral_atomEval {X : AV} [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
    {K : Amb} {b : X.ι → ℂ} {l m n : ℕ} {x : X.pts} {w : World}
    (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b)
    (hs : (evSlack X).toFun w = 1)
    (hb : letI := X.fin; letI := X.add;
      X.size w ((2 ^ l : ℕ) • x) ≤ w.v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x)))
    {ι : Type} {g : ι → X.pts} (hg : letI := X.add; ∀ i, (2 ^ l : ℕ) • g i = 0)
    (N : ℕ) (i) (a : ShaAvMxBaseV1.Atom X l m n) :
    w.v (ShaAvMxBaseV1.atomEval X b l m n N g x i a) ≤ 1 := by
  letI : SAV.NNData := savNNData D
  letI := X.add; letI := X.fin
  rw [atomEval_eq_sav]
  have hp := sav_growthProps X
  have hbud : SAV.MX.Budget X b ((2 ^ l : ℕ) • (g i.1 + x)) w 1 := by
    rw [smul_add, hg i.1, zero_add]
    exact SAV.MX.budget_one hb
  have he := hp.atom (.inl rfl) h hbud a i.2.val 0
  rw [add_zero, SAV.MX.pathPacket_lift, MvPowerSeries.coeff_map] at he
  simpa only [SAV.MX.atomEval_apply, SAV.MX.evalRate, hs, one_pow, mul_one,
    MvPowerSeries.coeff_zero_C, idxToSAV] using he

end EvalCosts

/-! ## Section 4: Packing & Slot Layout (`MX/Packing.lean`, `MX/Layout.lean`) -/

section PackingSec

private def pCount {I : Type} (q : I → ℕ) (k : ℕ) : ℕ := Nat.card {x // q x < k}

private lemma pCount_succ {I : Type} [Finite I] (q : I → ℕ) (k : ℕ) :
    pCount q (k + 1) = pCount q k + Nat.card {x // q x = k} := by
  rw [pCount, pCount, ← Nat.card_sum]
  symm
  apply Nat.card_congr
  exact
    { toFun := Sum.elim
        (fun x => ⟨x.1, Nat.lt_succ_of_lt x.2⟩)
        (fun x => ⟨x.1, x.2.trans_lt (Nat.lt_succ_self _)⟩)
      invFun := fun x => if h : q x.1 < k then .inl ⟨x.1, h⟩ else
        .inr ⟨x.1, by have := x.2; omega⟩
      left_inv := by
        rintro (x | x)
        · simp [x.2]
        · simp [x.2]
      right_inv := by intro x; beta_reduce; split <;> rfl }

private lemma pCount_mono {I : Type} [Finite I] (q : I → ℕ) : Monotone (pCount q) :=
  monotone_nat_of_le_succ fun k => by rw [pCount_succ]; omega

private lemma pCount_le {I : Type} [Finite I] (q : I → ℕ) (k : ℕ) :
    pCount q k ≤ Nat.card I :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

private lemma pCount_end {I : Type} (q : I → ℕ) {k : ℕ} (hk : ∀ x, q x < k) :
    pCount q k = Nat.card I :=
  Nat.card_congr ⟨Subtype.val, fun x => ⟨x, hk x⟩, fun _ => rfl, fun _ => rfl⟩

private lemma pCount_zero {I : Type} (q : I → ℕ) : pCount q 0 = 0 := by
  unfold pCount
  let _ : IsEmpty {x // q x < 0} := ⟨fun x => Nat.not_lt_zero _ x.2⟩
  simp

private def pRank {I : Type} [Finite I] (q : I → ℕ) (x : I) : ℕ :=
  pCount q (q x) + (Finite.equivFin {y // q y = q x} ⟨x, rfl⟩).val

private lemma pRank_bounds {I : Type} [Finite I] (q : I → ℕ) (x : I) :
    pCount q (q x) ≤ pRank q x ∧ pRank q x < pCount q (q x + 1) := by
  unfold pRank; rw [pCount_succ]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (Fin.isLt _) _⟩

private lemma pRank_formula {I : Type} [Finite I] (q : I → ℕ) (x : I) {k : ℕ} (h : q x = k) :
    pRank q x = pCount q k + (Finite.equivFin {y // q y = k} ⟨x, h⟩).val := by
  subst k; rfl

private lemma pRank_injective {I : Type} [Finite I] (q : I → ℕ) : Function.Injective (pRank q) := by
  intro x y h
  have hs : ∀ a b, q a < q b → pRank q a < pRank q b :=
    fun a b hab => (pRank_bounds q a).2.trans_le
      ((pCount_mono q hab).trans (pRank_bounds q b).1)
  rcases lt_trichotomy (q x) (q y) with hl | he | hg
  · exact ((hs x y hl).ne h).elim
  · rw [pRank_formula q x he, pRank_formula q y rfl] at h
    exact congrArg Subtype.val
      ((Finite.equivFin _).injective <| Fin.ext <| Nat.add_left_cancel h)
  · exact ((hs y x hg).ne h.symm).elim

private lemma pCount_add {I : Type} [Finite I] (q : I → ℕ) {c : ℕ}
    (hb : ∀ k, 2 * Nat.card {x // q x = k} ≤ c) (k d : ℕ) :
    2 * pCount q (k + d) ≤ 2 * pCount q k + c * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Nat.add_succ k, ← Nat.add_assoc _ (c * d), pCount_succ, Nat.mul_add]
    exact Nat.add_le_add ih (hb _)

private theorem packing_pack {I : Type} [Finite I] (q : I → ℕ)
    (j c : ℕ) (hc : 0 < c) (hfit : Nat.card I ≤ j * c) :
    ∃ f : I ↪ Fin c × Fin j, (∀ k, 2 * Nat.card {x // q x = k} ≤ c) →
      (∀ x y (m : ℕ), 0 < m → q y ≤ q x + m → (f y).2.val ≤ (f x).2.val + m) ∧
      (∀ x (m k : ℕ), (∀ y, q y < k) → k ≤ q x + m → j ≤ (f x).2.val + m) := by
  let off := j * c - Nat.card I
  have hoff : off + Nat.card I = j * c := Nat.sub_add_cancel hfit
  let e : I ↪ Fin (j * c) :=
    { toFun := fun x => ⟨off + pRank q x, by
        have := (pRank_bounds q x).2.trans_le (pCount_le q _)
        omega⟩
      inj' := fun _ _ h => pRank_injective q (Nat.add_left_cancel (congrArg Fin.val h)) }
  let read : Fin (j * c) ≃ Fin c × Fin j :=
    finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  refine ⟨e.trans read.toEmbedding, fun hb => ⟨?_, ?_⟩⟩
  · intro x y m hm h
    change (off + pRank q y) / c ≤ (off + pRank q x) / c + m
    rw [← Nat.add_mul_div_left _ _ hc]
    apply Nat.div_le_div_right
    have h' : q y + 1 ≤ q x + 2 * m := by omega
    have h1 := pCount_add q hb (q x) (2 * m)
    rw [Nat.mul_left_comm c 2] at h1
    have h2 := (pRank_bounds q y).2.trans_le (pCount_mono q h')
    have h3 := (pRank_bounds q x).1
    omega
  · intro x m k hk h
    change j ≤ (off + pRank q x) / c + m
    rw [← Nat.add_mul_div_left _ _ hc, Nat.le_div_iff_mul_le hc]
    have h1 := pCount_add q hb (q x) m
    have h2 := pCount_mono q h
    rw [pCount_end q hk] at h2
    have h3 := (pRank_bounds q x).1
    omega

private lemma pack_copies {I : Type} (q : I → ℕ) {j c n : ℕ} (hj : 0 < j)
    (hfit : n * Nat.card I ≤ j * c)
    (hb : ∀ k, 2 * j * Nat.card {x // q x = k} ≤ Nat.card I) (k : ℕ) :
    2 * Nat.card {p : Fin n × I // q p.2 = k} ≤ c := by
  let e : {p : Fin n × I // q p.2 = k} ≃ Fin n × {x // q x = k} :=
    ⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩), fun p => ⟨(p.1, p.2.1), p.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin]
  apply Nat.le_of_mul_le_mul_left _ hj
  calc j * (2 * (n * Nat.card {x // q x = k}))
      = n * (2 * j * Nat.card {x // q x = k}) := by ring
    _ ≤ n * Nat.card I := Nat.mul_le_mul_left n (hb k)
    _ ≤ j * c := hfit

private theorem packing_fitsPad {g j : ℕ} {J : Type} [Fintype J] [Nonempty J]
    (wt : J → ℝ) (edge : ℝ) (fek : Prop) (ε : ℝ) (hj : 0 < j)
    (hlow : (Nat.card J : ℝ) ≤ ε * ((j : ℝ) * (j : ℝ) ^ (g + 1)))
    (hb : fek →
      (∀ x, 0 ≤ wt x ∧ ⌊wt x⌋₊ < ⌊edge⌋₊) ∧
      (∀ k, 2 * j * Nat.card {x // ⌊wt x⌋₊ = k} ≤ Nat.card J)) :
    Jets.Raw.FitsPad g j wt edge fek ε := by
  let c := j ^ (g + 1)
  let n := j * c / Nat.card J
  have hfit : n * Nat.card J ≤ j * c := Nat.div_mul_le_self ..
  have hcount : j * c ≤ n * Nat.card J + Nat.card J := by
    have h := Nat.mod_lt (j * c) (Nat.card_pos (α := J))
    have h' : (j * c) % Nat.card J + n * Nat.card J = j * c := by
      rw [Nat.mul_comm n]; exact Nat.mod_add_div ..
    omega
  refine ⟨n, ?_, ?_⟩
  · have hPad : Fintype.card (Conjectures.Bsd.ShaAvArenaV2.Jets.PadV g j) = j * c := by
      simp [Conjectures.Bsd.ShaAvArenaV2.Jets.PadV, c, Nat.mul_comm]
    rw [hPad, ← Nat.card_eq_fintype_card]
    have hlow' : (Nat.card J : ℝ) ≤ ε * ((j * c : ℕ) : ℝ) := by simpa [c] using hlow
    have hcount' : ((j * c : ℕ) : ℝ) ≤ n * (Nat.card J : ℝ) + Nat.card J := by
      exact_mod_cast hcount
    linarith only [hcount', hlow']
  let q : Fin n × J → ℕ := fun p => ⌊wt p.2⌋₊
  have hprod : Nat.card (Fin n × J) ≤ j * c := by
    rw [Nat.card_prod, Nat.card_fin]; exact hfit
  obtain ⟨f, hf⟩ := packing_pack q j c (pow_pos hj _) hprod
  refine ⟨f, fun h => ?_⟩
  obtain ⟨he, hb'⟩ := hb h
  obtain ⟨fst, snd⟩ := hf (pack_copies (fun x : J => ⌊wt x⌋₊) hj hfit hb')
  constructor
  · intro s x y m hm hle
    have hn := Nat.floor_mono hle
    rw [Nat.floor_add_natCast (he x).1] at hn
    exact fst (s, x) (s, y) m hm hn
  · intro s x m hle
    have hn := Nat.floor_mono hle
    rw [Nat.floor_add_natCast (he x).1] at hn
    exact snd (s, x) m ⌊edge⌋₊ (fun y => (he y.2).2) hn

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

private lemma dynIdx_card_bound [D : ShaAvApproxBaseV1.NNData] {X : AV}
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) :
    ∀ᶠ j in atTop, (Fintype.card (dynIdx A l j) : ℝ) ≤
      (avE X : ℝ) * dynRate A l ^ (AV.g X) * (j : ℝ) ^ (AV.g X) := by
  filter_upwards [(tendsto_dynH A l).eventually (eventually_ge_atTop 1)] with j hh
  have h : (dynH A l j : ℝ) ≤ dynRate A l * j := by
    rw [mul_comm]
    exact le_trans (Nat.cast_le.mpr (dynH_le_J A l j)) (dynJ_le A l j)
  rw [card_dynIdx A l j hh, Nat.cast_mul, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (Nat.cast_le.mpr (Nat.choose_add_le_add_one_pow _ _))
  rw [Nat.sub_add_cancel hh, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

private lemma dynShape_fit [D : ShaAvApproxBaseV1.NNData] {X : AV}
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, Jets.Raw.FitsPad A.u.dim j (dynShape A l j).wt
      (dynShape A l j).edge (2 ^ l = pdF A.u) ε := by
  have hepos : 0 < avE X := (D.data X).e_pos
  have hgpos : 0 < AV.g X := A.dim ▸ A.u.dim_pos
  have hnegl : ∀ᶠ j in atTop, (Nat.card (dynIdx A l j) : ℝ) ≤
      ε * ((j : ℝ) * (j : ℝ) ^ (A.u.dim + 1)) := by
    let c : ℝ := (avE X : ℝ) * dynRate A l ^ (AV.g X)
    filter_upwards [dynIdx_card_bound A l,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c / ε)),
      eventually_ge_atTop 1] with j hj hc hj1
    rw [Nat.card_eq_fintype_card, A.dim, pow_succ, ← mul_assoc ε]
    refine hj.trans ?_
    exact mul_le_mul ((div_le_iff₀' hε).mp hc)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hj1))
      (by positivity) (by positivity)
  filter_upwards [dynH_ge A l, (tendsto_dynH A l).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0, hnegl] with j h hH hj hlow
  haveI : Nonempty (dynShape A l j).I := ⟨⟨0, by simp [Finsupp.weight]⟩⟩
  refine packing_fitsPad (dynShape A l j).wt (dynShape A l j).edge _ _ hj hlow ?_
  intro hf
  have hl : 2 ^ l ≠ A.u.D := hf.symm ▸ (pv_dF_lt_D A.u).ne
  have hw : 2 * j * AV.g X ≤ dynH A l j := by
    rw [← A.dim]
    rw [dynRate_coarse A hl] at h
    have h1 : (2 * j * A.u.dim : ℝ) ≤ (dynH A l j : ℝ) := by
      have hnn : 0 ≤ (j : ℝ) * (A.u.dim : ℝ) := by positivity
      linarith [show (j : ℝ) * (20 * (A.u.dim : ℝ)) = 20 * ((j : ℝ) * (A.u.dim : ℝ)) by ring,
        show (2 * j * A.u.dim : ℝ) = 2 * ((j : ℝ) * (A.u.dim : ℝ)) by ring]
    exact_mod_cast h1
  have hwt_nn : ∀ α : dynIdx A l j, 0 ≤ (dynShape A l j).wt α :=
    fun α => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hedge : (dynShape A l j).edge = (dynH A l j : ℝ) := by
    change ((dynN A l j + 1 : ℝ) / avE X) = (dynH A l j : ℝ)
    rw [div_eq_iff (Nat.cast_pos.mpr hepos).ne', mul_comm]
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ avE X * dynH A l j from Nat.mul_pos hepos hH)
  have hwt_lt : ∀ α : dynIdx A l j, (dynShape A l j).wt α < (dynShape A l j).edge := fun α => by
    apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr hepos)
    exact_mod_cast Nat.lt_succ_of_le α.property
  let bucket (α : dynIdx A l j) : ℕ := ⌊(dynShape A l j).wt α⌋₊
  have hblt : ∀ α k, bucket α < k ↔ Finsupp.weight (avWt X) α.val < avE X * k := fun α k => by
    rw [Nat.floor_lt (hwt_nn α)]
    change (Finsupp.weight (avWt X) α.val : ℝ) / avE X < k ↔ _
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hepos), mul_comm]
    norm_cast
  have hcb : ∀ {k}, k ≤ dynH A l j →
      pCount bucket k = avE X * (k + (AV.g X - 1)).choose (AV.g X) := fun {k} hk => by
    by_cases hk0 : k = 0
    · rw [hk0, pCount_zero, zero_add, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    let e : {α : dynIdx A l j // bucket α < k} ≃
        SAV.Taylor.idx (fun i : Fin (AV.g X) => if i.val + 1 = AV.g X then 1 else avE X)
          (avE X * k - 1) :=
      { toFun := fun x => ⟨x.1.val, by
          have hx := (hblt x.1 k).mp x.2
          change Finsupp.weight (avWt X) x.1.val ≤ avE X * k - 1
          omega⟩
        invFun := fun y =>
          ⟨⟨y.val, y.property.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hk) _)⟩,
           (hblt _ k).mpr (Nat.lt_of_le_pred (Nat.mul_pos hepos (Nat.pos_of_ne_zero hk0)) y.property)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [pCount, Nat.card_congr e, show k + (AV.g X - 1) = k - 1 + AV.g X by omega]
    exact SAV.Taylor.card_idx_last hgpos hepos (Nat.pos_of_ne_zero hk0)
  refine ⟨fun α => ⟨hwt_nn α, ?_⟩, fun k => ?_⟩
  · rw [Nat.floor_lt (hwt_nn α), hedge, Nat.floor_natCast, ← hedge]
    exact hwt_lt α
  · have hend : ∀ α : dynIdx A l j, bucket α < dynH A l j := fun α => by
      rw [Nat.floor_lt (hwt_nn α), ← hedge]; exact hwt_lt α
    by_cases hk : k < dynH A l j
    swap
    · change 2 * j * Nat.card {x : dynIdx A l j // bucket x = k} ≤ Nat.card (dynIdx A l j)
      haveI : IsEmpty {x : dynIdx A l j // bucket x = k} := ⟨fun x => hk (x.2 ▸ hend x.1)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      simp
    let r := AV.g X - 1
    have rg : r + 1 = AV.g X := Nat.sub_add_cancel hgpos
    have hs := pCount_succ bucket k
    rw [hcb hk, hcb hk.le, show k + 1 + (AV.g X - 1) = k + r + 1 by omega] at hs
    have hcard : Nat.card {x : dynIdx A l j // bucket x = k} = avE X * (k + r).choose r := by
      have hch := Nat.choose_succ_succ' (k + r) r
      rw [rg] at hch
      rw [hch, Nat.add_comm _ ((k + r).choose (AV.g X)), Nat.mul_add] at hs
      exact (Nat.add_left_cancel hs).symm
    let n := dynH A l j - 1 + r
    have hn : n + 1 = dynH A l j - 1 + AV.g X := by omega
    change 2 * j * Nat.card {x : dynIdx A l j // bucket x = k} ≤ Nat.card (dynIdx A l j)
    rw [hcard, Nat.card_eq_fintype_card, card_dynIdx A l j hH, ← hn,
      Nat.mul_left_comm (2 * j) (avE X)]
    apply Nat.mul_le_mul_left
    apply Nat.le_of_mul_le_mul_left _ hgpos
    rw [← Nat.mul_assoc, Nat.mul_comm (AV.g X) ((n + 1).choose (AV.g X)), ← rg,
      ← Nat.add_one_mul_choose_eq]
    exact Nat.mul_le_mul (by rw [rg, Nat.mul_comm (AV.g X)]; omega)
      (Nat.choose_mono _ (by omega))

end PackingSec

/-! ## Section 5: DynData Helpers, Realize, Costs, Perm, and Assembly -/

section AssemblySec
variable [D : ShaAvApproxBaseV1.NNData] [hT : ShaAvApproxBaseV1.NNTheory]
  [ArchTorusKit] [ShaAvMxBaseV1.PathKit]

private lemma dyn_need_finite {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) :
    A.need.Finite := by
  letI := A.num
  have hr : Set.Finite {q : Nat.Primes | ¬ Unram A.K q} :=
    Conjectures.Bsd.ShaAvBridgeV1.RC.cofinite_unram A.K
  exact (hr.insert A.p).subset fun _ h => Or.imp_right And.right h

private lemma dyn_avoid_ne {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)
    {d : ℕ} (hd : d ∣ A.u.D) {z : X.pts} (hz : z ∈ A.Z) :
    letI := X.fin; letI := X.add
    A.b ⬝ᵥ X.coord (d • z) ≠ 0 := by
  letI := X.fin; letI := X.add
  letI := A.num
  letI : Fact A.p.val.Prime := ⟨A.p.property⟩
  obtain ⟨e, _⟩ := extend_pair_Cp (K := ℚ) (p := A.p) (algebraMap ℚ ℂ) (algebraMap ℚ (Cp A.p))
  intro h
  have := A.avoid A.p (.inl rfl) e d hd z hz
  rw [h, map_zero] at this
  exact this.not_gt (pv_size_pos X.toPV _ _)

private lemma eventually_need (X : AV) {p : Nat.Primes → Prop}
    (hp : ∀ᶠ q in cofinite, p q) :
    ∀ᶠ A in large X, ∀ q ∈ A.need, p q := by
  have h : Set.Finite {q | ¬ p q} := hp
  refine ⟨h.toFinset, Eventually.of_forall ?_⟩
  intro _ A _ hg q hq
  by_contra h'
  exact hg q hq (h.mem_toFinset.mpr h')

private lemma eventually_ge_Y (X : AV) (r : ℝ) :
    ∀ᶠ A in large X, r ≤ (A.u.Y : ℝ) := by
  refine ⟨∅, (tendsto_natCast_atTop_atTop.comp (pv_tendsto_Y (g₀ := X.g))).eventually
    (eventually_ge_atTop r) |>.mono ?_⟩
  intro u hu A hAu _
  show r ≤ (A.u.Y : ℝ)
  rwa [hAu]

private lemma dyn_level_dyadic {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)
    (d : ℕ) (hd : d ∣ A.u.D) : ∃ l : ℕ, d = 2 ^ l := by
  have hD : A.u.D = 2 ^ (pStride A.u * A.u.t) := pv_D_dyadic A.u
  rw [hD] at hd
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨l, hl⟩

private lemma dynPoint_injective {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) :
    Function.Injective (dynPoint A l) := by
  letI := X.add
  intro a b h
  exact (A.torsionGrid (2 ^ l)).symm.injective (Subtype.ext h)

private lemma dynPoint_killed {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} (a : pGrid A.u (2 ^ l)) :
    letI := X.add; (2 ^ l : ℕ) • dynPoint A l a = 0 := by
  letI := X.add
  exact ((A.torsionGrid (2 ^ l)).symm a).property

private lemma dynPoint_surjective {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) (x : X.pts)
    (hx : letI := X.add; (2 ^ l : ℕ) • x = 0) :
    ∃ a, dynPoint A l a = x := by
  letI := X.add
  obtain ⟨a, ha⟩ := (A.torsionGrid (2 ^ l)).symm.surjective ⟨x, hx⟩
  exact ⟨a, congrArg Subtype.val ha⟩

private lemma dynPoint_mem {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} (hl : 2 ^ l ∣ A.u.D)
    (a : pGrid A.u (2 ^ l)) :
    dynPoint A l a ∈ A.Z := by
  letI := X.add
  apply A.full
  obtain ⟨d, hd⟩ := hl
  rw [hd, Nat.mul_comm, mul_smul, dynPoint_killed A a, smul_zero]

private lemma dyn_torus_point {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) {l : ℕ} (a : pGrid A.u (2 ^ l)) :
    A.torus 1 (dynPoint A l a) = a.val := by
  letI := X.add
  exact (A.torus 1).apply_symm_apply a.val

private lemma draw_center_eq_mul {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (W : Draw A l) (j : ℕ) (z : X.pts) :
    letI := A.num; letI := A.gal; letI := X.fin
    (W.pack j).center z =
      ShaAvMxBaseV1.atomEval X A.b l W.m (W.n j) (dynN A l j) (dynPoint A l) z * W.R j := by
  letI := A.num; letI := A.gal; letI := X.fin; letI : SAV.NNData := savNNData D
  ext i c
  let i' : pGrid A.u (2 ^ l) × ShaAvMxBaseV1.Taylor.idx (avWt X) (dynN A l j) := i
  let c' : dynSlot A l j := c
  change ShaAvMxBaseV1.staticEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) z
      (ShaAvMxBaseV1.columns X (W.R j)) i' c' =
    (ShaAvMxBaseV1.atomEval X A.b l W.m (W.n j) (dynN A l j) (dynPoint A l) z * W.R j) i' c'
  rw [staticEval_eq_sav, columns_eq_sav, SAV.MX.staticEval_columns, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [atomEval_eq_sav]

private lemma draw_identity {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l) :
    letI := A.num; letI := A.gal; letI := X.add
    ∀ᶠ j in atTop, (W.pack j).center 0 = 1 :=
  W.good.mono fun _ h => (draw_center_eq_mul W ..).trans h.identity

private lemma draw_good_degree {X : AV} [X.Algebraic]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l) :
    ∀ᶠ j in atTop, 4 ^ l * W.m ≤ W.m + W.n j := by
  filter_upwards [W.good, (tendsto_dynJ A l).eventually (eventually_ge_atTop (4 ^ l * W.m))]
    with _ hg hd
  exact hg.degree.symm ▸ hd

private lemma draw_cc_eval {X : AV} [X.Algebraic]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l)
    (j : ℕ) (z : X.pts) (p : DynPath A) (x y : dynSlot A l j) :
    letI := A.num; letI := A.gal
    PowerSeries.constantCoeff ((W.pack j).eval z p x y) = (W.pack j).center z x y := by
  letI := A.num; letI := A.gal; letI : SAV.NNData := savNNData D
  change PowerSeries.constantCoeff (ShaAvMxBaseV1.pathEval X A.b l (W.m + W.n j) (dynN A l j)
    (dynPoint A l) z p.1 (W.col j) x y) = _
  rw [pathEval_eq_sav]
  change PowerSeries.constantCoeff _ = ShaAvMxBaseV1.staticEval X A.b l (W.m + W.n j)
    (dynN A l j) (dynPoint A l) z (W.col j) x y
  rw [staticEval_eq_sav]
  exact SAV.MX.constantCoeff_pathEval X A.b l (W.m + W.n j) (dynN A l j)
    (dynPoint A l) z (infFromP257 (augRes_mvps_eq Unit).symm p.1) (W.col j) (x.1, idxToSAV x.2) y p.2.1

private lemma draw_eval_still {X : AV} [X.Algebraic]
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
      (dynPoint A l) z (0 : SAV.PV.Arc X.toPV Unit) (W.col j) (x.1, idxToSAV x.2) y =
      PowerSeries.C (ShaAvMxBaseV1.staticEval X A.b l (W.m + W.n j) (dynN A l j)
        (dynPoint A l) z (W.col j) x y)
  rw [staticEval_eq_sav]
  exact SAV.MX.pathEval_zero X A.b l (W.m + W.n j) (dynN A l j)
    (dynPoint A l) z (W.col j) (x.1, idxToSAV x.2) y

private lemma draw_perm {X : AV} [X.Algebraic] [X.Standard]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l)
    (hl : 2 ^ l = A.u.D) :
    letI := A.num; letI := A.gal
    ∀ᶠ j in atTop, ∀ t x y, (W.pack j).center (A.tor t).val x y ≠ 0 →
      y.1.val = x.1.val + (A.arena.iso t).val := by
  letI := A.num; letI := A.gal; letI := X.add
  filter_upwards [draw_identity W] with j h t x y
  obtain ⟨g, hg⟩ := dynPoint_surjective A l (A.tor t).val (hl.symm ▸ (A.tor t).property)
  let r : dynSlot A l j := (x.1 + g, x.2)
  have hr : dynPoint A l r.1 = dynPoint A l x.1 + (A.tor t).val :=
    (map_add (dynPoint A l) x.1 g).trans (congrArg _ hg)
  have eq : (W.pack j).center (A.tor t).val x y = (W.pack j).center 0 r y := by
    change coeff x.2.val (ShaAvMxBaseV1.packet X A.b l (W.m + W.n j)
        (dynPoint A l x.1 + (A.tor t).val) (W.col j y)) =
      coeff r.2.val (ShaAvMxBaseV1.packet X A.b l (W.m + W.n j)
        (dynPoint A l r.1 + 0) (W.col j y))
    rw [add_zero, hr]
  rw [eq, h]
  by_cases heq : r = y
  · have h1 : A.torus 1 (dynPoint A l r.1) = y.1.val := by
      rw [← heq]; exact dyn_torus_point A r.1
    rw [hr, map_add, dyn_torus_point A x.1] at h1
    exact fun _ => h1.symm
  · intro h0
    exact (h0 (Matrix.one_apply_ne heq)).elim

private lemma draw_gl {X : AV} [X.Algebraic] [X.Standard] [NeZero (AV.g X)]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l)
    {j : ℕ} (hj : GoodRI A l W.m (W.n j) j (W.R j))
    {z : X.pts} (hz : z ∈ A.Z) {q : Nat.Primes} (hq : q ∈ A.need)
    (e : ℂ ≃+* Cp q) (hs : (evSlack X).toFun (.fin e) = 1) :
    letI := A.num; letI := A.gal
    Jets.Raw.LocalGL e ((W.pack j).center z) := by
  letI := A.num; letI := A.gal; letI := X.add; letI := X.fin
  letI : Fact q.val.Prime := ⟨q.property⟩
  rw [draw_center_eq_mul W j z]
  refine ⟨fun x y => ?_, hj.det z hz q hq e⟩
  let x' : pGrid A.u (2 ^ l) × ShaAvMxBaseV1.Taylor.idx (avWt X) (dynN A l j) := x
  let y' : dynSlot A l j := y
  change (World.fin e).v
    ((ShaAvMxBaseV1.atomEval X A.b l W.m (W.n j) (dynN A l j) (dynPoint A l) z * W.R j) x' y') ≤ 1
  rw [Matrix.mul_apply]
  apply le_trans (v_sum (World.fin e) _ _ zero_le_one ?_)
  · simp [World.loss]
  intro a _
  rw [map_mul]
  exact mul_le_one₀
    (pole_integral_atomEval A.pole hs (A.avoid q hq e (2 ^ l) W.dvd z hz)
      (fun i => dynPoint_killed A i) (dynN A l j) x' a)
    ((World.fin e).v.nonneg _) (hj.integral q hq e a y')

private lemma draw_center_cost {X : AV} [X.Algebraic] [X.Standard] [NeZero (AV.g X)]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l) :
    letI := A.num; letI := A.gal
    ∀ᶠ j in atTop, ∀ z ∈ A.Z, Jets.Raw.Cost ((W.pack j).center z)
      (dynJ A l j * (dynT A l : ℝ) ^ 6 +
        evConst X * dynJ A l j * (l + 1 + 4 ^ l * X.height z)) := by
  letI := A.num; letI := A.gal
  filter_upwards [W.good, draw_good_degree W] with j hj hm z hz
  have hc := pole_cost_static (N := dynN A l j) A.pole (fun i => dynPoint_killed A i) (A.rat z hz)
    (dyn_avoid_ne A W.dvd hz) hm (by rw [hj.degree]; exact dynN_le A l j) hj.cost
  refine cost_mono hc (le_of_eq ?_)
  rw [← Nat.cast_add, hj.degree]
  ring

private lemma draw_sol_cost {X : AV} [X.Algebraic] [X.Standard] [NeZero (AV.g X)]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ} (W : Draw A l)
    (hY : evConst X ≤ (A.u.Y : ℝ))
    (hs : ∀ q ∈ A.need, ∀ e : ℂ ≃+* Cp q, (evSlack X).toFun (.fin e) = 1) :
    letI := A.num; letI := A.gal
    Jets.Raw.SolCost W.pack := by
  letI := A.num; letI := A.gal; letI := X.add; letI := X.fin
  letI : MetricKit := MetricBuild.metricKit_uncond
  refine {
    static := by
      filter_upwards [W.good, draw_identity W, draw_center_cost W] with j hj hid hc
      exact {
        based := fun z hz p x y k => by
          letI : SAV.NNData := savNNData D
          letI : SAV.NNTheory := savNNTheory D hT
          letI : SAV.PathKit := pathKit_uncond
          let x' : pGrid A.u (2 ^ l) × ShaAvMxBaseV1.Taylor.idx (avWt X) (dynN A l j) := x
          let y' : dynSlot A l j := y
          change coeff (Finsupp.single () k) (ShaAvMxBaseV1.pathEval X A.b l (W.m + W.n j)
            (dynN A l j) (dynPoint A l) z p.1 (W.col j) x' y') ∈ A.K
          rw [pathEval_eq_sav]
          exact SAV.MX.Conjectures.Bsd.ShaAvArenaV2.MX.Pole.coeff_pathEval_mem
            A.pole A.defined
            (fun i => A.rat _ (dynPoint_mem A W.dvd i)) (A.rat z hz)
            (arcAdm_fromP281 p.2.2).rat hj.rat (dynN A l j) (x'.1, idxToSAV x'.2) y'
            (Finsupp.single () k)
        center := fun z _ => draw_cc_eval W j z
        still := fun z _ => draw_eval_still W j z
        identity := hid
        gl := fun _ hz q hq e => draw_gl W hj hz hq e (hs q hq e)
        price := fun S i hi σ => cost_mono (hc _ (S.valid.mem i σ))
          (price_switch A (evConst_nonneg X) hY i hi (S.valid.height i σ)) }
    tor := fun hl => by
      filter_upwards [draw_center_cost W] with j hc t
      have htor : X.height (A.tor t).val = 0 := by
        have hrat : X.toPV.Rat alg (A.tor t).val :=
          fun i => le_alg A.K (A.rat _ (A.full _ (A.tor t).property) i)
        rw [av_height_eq_of_nsmul X (pv_D_pos A.u) hrat
          (av_defined_rat_zero X (av_defined_alg X))
          (by rw [smul_zero]; exact (A.tor t).property), av_height_zero X]
      refine cost_mono (hc _ (A.full _ (A.tor t).property)) ?_
      change dynJ A l j * (dynT A l : ℝ) ^ 6 +
          evConst X * dynJ A l j * (l + 1 + 4 ^ l * X.height (A.tor t).val) ≤ _
      rw [htor]
      exact price_tor A (evConst_nonneg X) hY W.dvd hl.ne
    formal := fun hl => by
      refine ⟨axSlope X A.b l, ?_⟩
      filter_upwards [W.good, draw_good_degree W, eventually_gt_atTop 0] with j hj hm hj' i
      have hc := pole_cost_axis (N := dynN A l j) A.pole (fun a => dynPoint_killed A a) hm
        (by rw [hj.degree]; exact dynN_le A l j) hj.cost hj' (i.cast A.dim)
      refine slopedCost_mono hc ?_
      rw [← Nat.cast_add, hj.degree]
      calc (dynJ A l j * (dynT A l : ℝ) ^ 6 + dynJ A l j * (evConst X * (l + 1))) / j +
            evConst X * (l + 1)
          = (dynJ A l j * (dynT A l : ℝ) ^ 6 + evConst X * dynJ A l j * (l + 1)) / j +
            evConst X * (l + 1) := by ring
        _ ≤ A.u.L ^ 2 / 4 := price_formal A (evConst_nonneg X) hY hl hj'
    growth := fun z hz p => by
      obtain ⟨C, hC, hc⟩ := pole_cost_path A.pole (fun a => dynPoint_killed A a)
        (A.rat z hz) (dyn_avoid_ne A W.dvd hz) p.2.1 p.2.2
      refine ⟨dynRate A l * ((dynT A l : ℝ) ^ 6 + C) + C, ?_⟩
      filter_upwards [W.good, draw_good_degree W, eventually_gt_atTop 0] with j hj hm hj'
      have hs' := hc (N := dynN A l j) hm (by rw [hj.degree]; exact dynN_le A l j) hj.cost hj'
      refine seriesCost_mono hs' ?_
      rw [← Nat.cast_add, hj.degree, mul_comm (dynJ A l j : ℝ) C]
      exact price_growth A hC hj' }

private theorem realize_draws [RIKit]
    (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
    (F : Amb) [NumberField F] (hF : X.Defined F) :
    ∀ᶠ A in large X, F ≤ A.K → ∀ l, 2 ^ l ∣ A.u.D → Nonempty (Draw A l) := by
  obtain ⟨S, hS, c, hc, ri⟩ := RIKit.exists_ri X F hF
  have h : ∀ᶠ q in cofinite, q ∉ S := hS.eventually_cofinite_notMem
  filter_upwards [eventually_need X h, eventually_ge_Y X c, eventually_ge_Y X (S.ncard : ℝ)]
    with A hn hc' hs hK l hl
  letI := A.num; letI := A.gal; letI := X.add; letI := X.fin
  obtain ⟨m, hm⟩ := ri A.K A.b hK A.pole l (pGrid A.u (2 ^ l)) (dynPoint A l)
    (dynPoint_injective A l) (fun i => dynPoint_killed A i)
    (fun i => A.rat _ (dynPoint_mem A hl i))
    A.Z A.need A.finite A.rat (dyn_need_finite A) hn A.largeResidue
    (fun q hq e z hz => A.avoid q hq e (2 ^ l) hl z hz)
  let n := fun j => dynJ A l j - m
  have ht : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_dynJ A l).eventually (eventually_ge_atTop (b + m))]
      with j hj using Nat.le_sub_of_add_le hj
  refine ⟨⟨hl, m, n, fun j => Classical.epsilon (GoodRI A l m (n j) j), ?_⟩⟩
  filter_upwards [ht.eventually (hm (dynT A l) (dynT_pos A l)),
    (tendsto_dynJ A l).eventually (eventually_ge_atTop m)] with j hj hm'
  apply Classical.epsilon_spec
  have hd : m + n j = dynJ A l j := Nat.add_sub_of_le hm'
  obtain ⟨R, hR, hid, hdet⟩ := hj (dynN A l j) (by rw [hd]; exact packet_degree A l j)
  refine ⟨R, hd, fun x y => (hR x y).mem,
    fun q hq e x y => (hR x y).integral e (hn q hq), ?_, hid, hdet⟩
  exact cost_mono (cost_of_short hS (by positivity) hR)
    (price_RI A hc hc' hs hl (Nat.sub_le ..))

private theorem costs_all
    (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)] :
    ∀ᶠ A in large X, ∀ l (W : Draw A l),
      letI := A.num; letI := A.gal; Jets.Raw.SolCost W.pack := by
  filter_upwards [eventually_ge_Y X (evConst X),
    eventually_need X (evSlack X).cofinite'] with A hY hs l W
  exact draw_sol_cost W hY hs

end AssemblySec

end Conjectures.Bsd.ShaAvMxP281M7

theorem Conjectures.Bsd.ShaAvMxP281M7RealizeCosts :
    Conjectures.Bsd.ShaAvMxBaseV1.BlockM7RealizeCosts := by
  intro D hT hArch hPath hWalk hBridge hLoc hRI X hAlg hStd hNeZ F hNF hF
  filter_upwards [
    Conjectures.Bsd.ShaAvMxP281M7.realize_draws X F hF,
    Conjectures.Bsd.ShaAvMxP281M7.costs_all X,
    hWalk.step X,
    hBridge.bridge X F hF,
    hLoc.loc X
  ] with A he hcost hstep hbridge hloc hK
  letI := A.num; letI := A.gal
  intro d nz hd
  obtain ⟨l, rfl⟩ := Conjectures.Bsd.ShaAvMxP281M7.dyn_level_dyadic A d hd
  obtain ⟨W⟩ := he hK l hd
  have hc' := hcost l W
  exact ⟨Conjectures.Bsd.ShaAvMxBaseV1.dynDom A l, Conjectures.Bsd.ShaAvMxBaseV1.dynShape A l, W.pack, {
    toSolCost := hc'
    toSolPath := hstep l W hc'
    toSolBridge := hbridge hK l W hc'
    fit := Conjectures.Bsd.ShaAvMxP281M7.dynShape_fit A l
    perm := Conjectures.Bsd.ShaAvMxP281M7.draw_perm W
    loc := hloc l W hc'
  }⟩
