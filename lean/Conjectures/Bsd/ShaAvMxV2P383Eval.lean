import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ClosureShaAvMxV2
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2EvalProof

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open Filter MvPowerSeries

private lemma augRes_mvps_eq (σ : Type*) :
    (inferInstance : SAV.Aug (MvPowerSeries σ ℂ)).res =
      (inferInstance : ShaAvApproxBaseV1.Aug (MvPowerSeries σ ℂ)).res := by
  ext f
  rfl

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
  cases p; cases q
  cases hb; cases hc; rfl

private lemma eval_toP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : SAV.PV.Inf X R) (f : X.pts → ℂ) :
    (infToP257 hres ξ).eval f = ξ.eval f := rfl

private lemma eval_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) (f : X.pts → ℂ) :
    (infFromP257 hres ξ).eval f = ξ.eval f := rfl

private lemma form_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) (d : ℕ) (f : X.pts → ℂ) :
    (infFromP257 hres ξ).form d f = ξ.form d f := rfl

private lemma aff_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) (i j : X.ι) :
    (infFromP257 hres ξ).aff i j = ξ.aff i j := rfl

private lemma lift_toP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (x : X.pts) :
    infToP257 hres (SAV.PV.lift X x : SAV.PV.Inf X R) = ShaAvApproxBaseV1.Inf.lift X x :=
  inf_eq_of_coord_eq fun _ => rfl

private lemma lift_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (x : X.pts) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.lift X x : ShaAvApproxBaseV1.Inf X R) =
      SAV.PV.lift X x :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma add_toP257 {X : AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (p q : SAV.PV.Inf X.toPV R) :
    infToP257 hres (p + q) =
      ShaAvApproxBaseV1.Inf.add X (infToP257 hres p) (infToP257 hres q) := by
  refine inf_eq_of_coord_eq fun j => ?_
  change (SAV.PV.Inf.pair p q).eval _ =
    (ShaAvApproxBaseV1.Inf.pair (infToP257 hres p) (infToP257 hres q)).eval _
  exact (eval_toP257 hres (SAV.PV.Inf.pair p q) _).symm

private lemma add_fromP257 {X : AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (p q : ShaAvApproxBaseV1.Inf X.toPV R) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.add X p q) =
      infFromP257 hres p + infFromP257 hres q := by
  refine SAV.PV.Inf.ext fun j => ?_
  change (ShaAvApproxBaseV1.Inf.pair p q).eval _ =
    (SAV.PV.Inf.pair (infFromP257 hres p) (infFromP257 hres q)).eval _
  exact (eval_fromP257 hres (ShaAvApproxBaseV1.Inf.pair p q) _).symm

private lemma nsmul_toP257 {X : AV} {σ : Type*} (n : ℕ) (p : SAV.PV.Arc X.toPV σ) :
    infToP257 (augRes_mvps_eq σ) (n • p) =
      arcNsmul X n (infToP257 (augRes_mvps_eq σ) p) := by
  induction n with
  | zero =>
    change infToP257 (augRes_mvps_eq σ) (SAV.PV.lift X.toPV 0) = _
    exact lift_toP257 (augRes_mvps_eq σ) 0
  | succ n ih =>
    rw [succ_nsmul, arcNsmul, add_toP257 (augRes_mvps_eq σ), ih]

private lemma nsmul_fromP257 {X : AV} {σ : Type*} (n : ℕ) (p : ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq σ).symm (arcNsmul X n p) =
      n • infFromP257 (augRes_mvps_eq σ).symm p := by
  induction n with
  | zero =>
    change infFromP257 _ (ShaAvApproxBaseV1.Inf.lift X.toPV 0) = _
    exact SAV.PV.Inf.ext fun _ => rfl
  | succ n ih =>
    rw [arcNsmul, succ_nsmul, add_fromP257 (augRes_mvps_eq σ).symm, ih]

private def paramFromP257 {X : AV} (p : ShaAvApproxBaseV1.Params X) : SAV.AV.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

private def paramToP257 {X : AV} (p : SAV.AV.Params X) : ShaAvApproxBaseV1.Params X where
  mat := p.mat
  center := p.center
  sep := p.sep

private lemma paramFrom_to {X : AV} (p : SAV.AV.Params X) :
    paramFromP257 (paramToP257 p) = p := by
  cases p; rfl

private lemma arc_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) {x : X.pts} (hx : p.Reg x) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x) = (paramFromP257 p).arc x := by
  haveI : SAV.SmoothKit := smoothKit_uncond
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
  haveI : SAV.PathKit := pathKit_uncond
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

private lemma arcSubst_fromP257 {σ τ : Type*} {X : PV}
    (p : ShaAvApproxBaseV1.Arc X σ) (a : σ → MvPowerSeries τ ℂ) :
    infFromP257 (augRes_mvps_eq τ).symm (arcSubst p a) =
      (infFromP257 (augRes_mvps_eq σ).symm p).subst a := by
  refine SAV.PV.Inf.ext fun i => ?_
  change ShaAvMxBaseV1.substHom a (p.coord i) = SAV.PV.Inf.substHom a (p.coord i)
  unfold ShaAvMxBaseV1.substHom SAV.PV.Inf.substHom
  by_cases h : HasSubst a <;> simp [h]

private lemma arcRename_fromP257 {σ τ : Type*} {X : PV}
    (p : ShaAvApproxBaseV1.Arc X σ) (f : σ → τ) [TendstoCofinite f] :
    infFromP257 (augRes_mvps_eq τ).symm (arcRename p f) =
      (infFromP257 (augRes_mvps_eq σ).symm p).rename f :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma paramAxis_fromP257 {X : AV} (p : ShaAvApproxBaseV1.Params X) (a : Fin (SAV.AV.g X)) :
    infFromP257 (augRes_mvps_eq Unit).symm (paramAxis p a) = (paramFromP257 p).axis a := by
  unfold paramAxis SAV.AV.Params.axis
  rw [arcSubst_fromP257, arc_fromP257_eq p (by exact (paramFromP257 p).reg_zero)]

private lemma curry_eq {σ τ : Type*} (f : MvPowerSeries (σ ⊕ τ) ℂ) :
    currySeries σ τ ℂ f = MvPowerSeries.curry σ τ ℂ f := by
  ext b a
  rfl

private def nnDataToSAV (hD : ShaAvApproxBaseV1.NNData) : SAV.NNData where
  data X :=
    { e := (hD.data X).e
      e_pos := (hD.data X).e_pos
      param := paramFromP257 (hD.data X).param
      slack := (hD.data X).slack }

private lemma nnTheoryToSAV (hD : ShaAvApproxBaseV1.NNData)
    (hT : @ShaAvApproxBaseV1.NNTheory hD) :
    @SAV.NNTheory (nnDataToSAV hD) := by
  letI : ShaAvApproxBaseV1.NNData := hD
  letI : SAV.NNData := nnDataToSAV hD
  have harc0 (X : AV) :
      ((@SAV.AV.param (nnDataToSAV hD) X).arc (letI := X.add; 0)).coord =
        ((avParam X).arc (letI := X.add; 0)).coord := by
    have h := arc_fromP257_eq (avParam X) (by exact (paramFromP257 (avParam X)).reg_zero)
    exact (congrArg SAV.PV.Inf.coord h).symm
  refine {
    hilbert_lower := fun X n => hT.hilbert_lower X n
    hilbert_upper := fun X n => hT.hilbert_upper X n
    param_defined := fun X _ hX => hT.param_defined X hX
    jetSurj := fun X _ hX n α => by
      obtain ⟨f, hf, hmem, hcoeff⟩ := hT.jetSurj X hX n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]
      exact hcoeff β hβ
    eventually_goodJet := fun X _ => by
      filter_upwards [hT.eventually_goodJet X] with p hp v hv F hF n α
      have hv' : ∀ j β, ‖v (coeff β (((avParam X).arc (letI := X.add; 0)).coord j))‖ ≤ 1 := by
        intro j β
        rw [← harc0 X]
        exact hv j β
      obtain ⟨f, hf, hmem, hcoeff⟩ := hp v hv' F hF n α
      refine ⟨f, hf, hmem, fun β hβ => ?_⟩
      rw [harc0 X]
      exact hcoeff β hβ
    detect := fun {X} p {x} hx {d} {f} hf h => by
      have ha : ((paramToP257 p).arc x).coord = (p.arc x).coord := by
        have heq := arc_fromP257_eq (paramToP257 p) hx
        rw [paramFrom_to] at heq
        exact congrArg SAV.PV.Inf.coord heq
      refine hT.detect (paramToP257 p) hx hf ?_
      rw [ha]
      exact h
  }

private lemma admFromP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : ShaAvMxBaseV1.Adm K f) : SAV.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma packetPoint_fromP257 (hD : ShaAvApproxBaseV1.NNData) (X : AV) (l : ℕ) (x : X.pts) :
    letI : ShaAvApproxBaseV1.NNData := hD
    letI : SAV.NNData := nnDataToSAV hD
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (packetPoint X l x) =
      SAV.MX.packetPoint X l x := by
  letI : ShaAvApproxBaseV1.NNData := hD
  letI : SAV.NNData := nnDataToSAV hD
  unfold packetPoint SAV.MX.packetPoint
  rw [add_fromP257, lift_fromP257, paramInc_fromP257_eq]
  rfl

private lemma pathPoint_fromP257 (hD : ShaAvApproxBaseV1.NNData) (X : AV) {σ : Type*} [Finite σ]
    (l : ℕ) (t : ShaAvApproxBaseV1.Arc X.toPV σ) :
    letI : ShaAvApproxBaseV1.NNData := hD
    letI : SAV.NNData := nnDataToSAV hD
    infFromP257 (augRes_mvps_eq (σ ⊕ Fin (SAV.AV.g X))).symm (pathPoint X l t) =
      SAV.MX.pathPoint X l (infFromP257 (augRes_mvps_eq σ).symm t) := by
  letI : ShaAvApproxBaseV1.NNData := hD
  letI : SAV.NNData := nnDataToSAV hD
  unfold pathPoint SAV.MX.pathPoint
  rw [add_fromP257, arcRename_fromP257, arcRename_fromP257, paramInc_fromP257_eq]
  rfl

private lemma frameEval_fromP257 {σ : Type*} (X : AV) (b : X.ι → ℂ) (l J : ℕ)
    (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : X.pts → ℂ) :
    frameEval X b l J t f =
      SAV.MX.frameEval X b l J (infFromP257 (augRes_mvps_eq σ).symm t) f := rfl

private lemma pathPacket_fromP257 (hD : ShaAvApproxBaseV1.NNData) (X : AV) (b : X.ι → ℂ)
    {σ : Type*} [Finite σ] (l J : ℕ) (t : ShaAvApproxBaseV1.Arc X.toPV σ) (f : X.pts → ℂ) :
    letI : ShaAvApproxBaseV1.NNData := hD
    letI : SAV.NNData := nnDataToSAV hD
    pathPacket X b l J t f =
      SAV.MX.pathPacket X b l J (infFromP257 (augRes_mvps_eq σ).symm t) f := by
  letI : ShaAvApproxBaseV1.NNData := hD
  letI : SAV.NNData := nnDataToSAV hD
  unfold pathPacket SAV.MX.pathPacket
  rw [curry_eq, frameEval_fromP257, pathPoint_fromP257]

private lemma atomBound_toP281 (hD : ShaAvApproxBaseV1.NNData) {X : AV} {s : Slack}
    {t : ShaAvApproxBaseV1.Arc X.toPV Unit}
    (hA : @SAV.MX.AtomBound (nnDataToSAV hD) X s (infFromP257 (augRes_mvps_eq Unit).symm t)) :
    @ShaAvMxBaseV1.AtomBound hD X s t := by
  letI : ShaAvApproxBaseV1.NNData := hD
  letI : SAV.NNData := nnDataToSAV hD
  intro K b hP l m n x w D hB a d k
  have hB' : SAV.MX.Budget X b ((2 ^ l : ℕ) • x) w D := ⟨hB.one, hB.cover⟩
  have h1 := hA hP hB' a d k
  rw [pathPacket_fromP257 hD, add_fromP257, lift_fromP257]
  exact h1

theorem evalKitV2_proof : Conjectures.Bsd.ShaAvMxV2.EvalKitV2 := by
  intro hD hT hM _hP
  letI : ShaAvApproxBaseV1.NNData := hD
  letI : SAV.NNData := nnDataToSAV hD
  haveI : SAV.NNTheory := nnTheoryToSAV hD hT
  haveI : SAV.PathKit := pathKit_uncond
  have hE : SAV.MX.EvalKit := @SAV.MX.evalKit (nnDataToSAV hD) _ hM pathKit_uncond
  refine ⟨fun X _ _ _ => ?_⟩
  obtain ⟨s, hG⟩ := hE.growth X
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    exact hG.le w
  · intro t ht
    apply atomBound_toP281 hD
    apply hG.atom
    rcases ht with rfl | ⟨a, rfl⟩
    · left
      exact SAV.PV.Inf.ext fun _ => rfl
    · right
      exact ⟨a, paramAxis_fromP257 (avParam X) a⟩
  · intro t K hbase hadm
    have hbase' : (infFromP257 (augRes_mvps_eq Unit).symm t).base = (letI := X.add; 0) := hbase
    have hadm' : (infFromP257 (augRes_mvps_eq Unit).symm t).Adm K :=
      ⟨fun i => admFromP281 (hadm.coord i)⟩
    obtain ⟨s', hs', hA⟩ := hG.adm hbase' hadm'
    exact ⟨s', hs', atomBound_toP281 hD hA⟩
  · intro l x w i hi j
    have hg := hG.packet l x w hi j
    have haff : (packetPoint X l x).aff i j = (SAV.MX.packetPoint X l x).aff i j := by
      rw [← packetPoint_fromP257 hD]; rfl
    rw [haff]
    exact ⟨hg.converges, hg.bound⟩
  · intro l x w t ht i hi j
    have ht' : infFromP257 (augRes_mvps_eq Unit).symm t = 0 ∨
        ∃ a, infFromP257 (augRes_mvps_eq Unit).symm t = (SAV.AV.param X).axis a := by
      rcases ht with rfl | ⟨a, rfl⟩
      · left; exact SAV.PV.Inf.ext fun _ => rfl
      · right; exact ⟨a, paramAxis_fromP257 (avParam X) a⟩
    have hg := hG.path l x w ht' hi j
    have haff : (pathPoint X l (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) t)).aff i j =
        (SAV.MX.pathPoint X l (SAV.PV.lift X.toPV x + infFromP257 (augRes_mvps_eq Unit).symm t)).aff i j := by
      rw [← aff_fromP257 (augRes_mvps_eq _).symm, pathPoint_fromP257 hD, add_fromP257, lift_fromP257]
    rw [haff]
    exact ⟨hg.converges, hg.bound⟩

end Conjectures.Bsd.ShaAvMxV2EvalProof

theorem Conjectures.Bsd.ShaAvMxV2P383Eval : (Conjectures.Bsd.ShaAvMxV2.EvalKitV2) :=
  Conjectures.Bsd.ShaAvMxV2EvalProof.evalKitV2_proof
