import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ClosureShaAvMxV2
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U14MxGridRI
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge

/-!
# Proof of `Conjectures.Bsd.ShaAvMxV2.GridRIKitV2` (`p383` Task 4/8)

Transports the merged proof
`Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.gridRIKit` (`ShaAvMxP281M1PathAdm.U14MxGridRI`),
discharging `hfin2 : ∀ X : AV, Finite {τ : X // (2 : ℕ) • τ = 0}` from `[SAV.TorusKit]`.

Zero placeholders, zero custom axioms, zero custom tactics, standard axioms only.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2P383GridRiPf

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvMxV2
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open MvPowerSeries

/-! ## Finite 2-torsion from `SAV.TorusKit` -/

private lemma finite_two_torsion_addCircle : Finite {x : AddCircle (1 : ℝ) // (2 : ℕ) • x = 0} := by
  let f : {x : AddCircle (1 : ℝ) // (2 : ℕ) • x = 0} → ({0, (1 / 2 : ℝ)} : Set ℝ) := fun x =>
    if h : x.val = 0 then ⟨0, Or.inl rfl⟩ else ⟨1 / 2, Or.inr rfl⟩
  have hfin : Finite ({0, (1 / 2 : ℝ)} : Set ℝ) := by
    exact (Set.finite_singleton (1 / 2 : ℝ)).insert 0
  refine Finite.of_injective f ?_
  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have two_eq (z : AddCircle (1 : ℝ)) (hz : (2 : ℕ) • z = 0) :
      z = 0 ∨ z = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    induction z using QuotientAddGroup.induction_on with
    | H r =>
      have hmem : (2 : ℝ) * r ∈ AddSubgroup.zmultiples (1 : ℝ) := by
        have hq : (((2 : ℕ) • r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          simpa only [QuotientAddGroup.mk_nsmul] using hz
        simpa [nsmul_eq_mul] using (QuotientAddGroup.eq_zero_iff _).mp hq
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      simp only [zsmul_eq_mul, mul_one] at hk
      have hr : r = (k : ℝ) / 2 := by linarith
      rw [hr]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [show ((m + m : ℤ) : ℝ) / 2 = (m : ℝ) by push_cast; ring]
        exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by simp⟩)
      · right
        rw [QuotientAddGroup.eq]
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, ?_⟩
        push_cast; simp; ring
  have hx' := two_eq x hx
  have hy' := two_eq y hy
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · exact Subtype.ext (hx0.trans hy0.symm)
  · have hval : (0 : ℝ) = 1 / 2 := by simpa [f, hx0, hy0] using congrArg Subtype.val hxy
    norm_num at hval
  · have hval : (1 / 2 : ℝ) = 0 := by simpa [f, hx0, hy0] using congrArg Subtype.val hxy
    norm_num at hval
  · exact Subtype.ext ((hx'.resolve_left hx0).trans (hy'.resolve_left hy0).symm)

private lemma hfin2_of_torusKit [SAV.TorusKit] (X : SAV.AV) :
    letI := X.add
    Finite {τ : X.pts // (2 : ℕ) • τ = 0} := by
  letI := X.add
  obtain ⟨e, _⟩ := SAV.TorusKit.torus X
  haveI : Finite {x : AddCircle (1 : ℝ) // (2 : ℕ) • x = 0} := finite_two_torsion_addCircle
  let φ : {τ : X.pts // (2 : ℕ) • τ = 0} →
      (Fin (2 * SAV.AV.g X) → {x : AddCircle (1 : ℝ) // (2 : ℕ) • x = 0}) :=
    fun τ i => ⟨e τ.val i, by
      have h : (2 : ℕ) • e τ.val = 0 := by rw [← map_nsmul, τ.property, map_zero]
      exact congrFun h i⟩
  exact Finite.of_injective φ fun a b h => Subtype.ext (e.injective (funext fun i => congrArg Subtype.val (congrFun h i)))

/-! ## `Inf` / `Arc` / `Params` transport (`SAV` ↔ `ShaAvApproxBaseV1`) -/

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

private lemma infTo_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) :
    infToP257 hres.symm (infFromP257 hres ξ) = ξ :=
  inf_eq_of_coord_eq fun _ => rfl

private lemma atom_eq (X : AV) (l m n : ℕ) (a : SAV.MX.Atom X l m n) :
    SAV.MX.atom X l m n a = ShaAvMxBaseV1.atom X l m n a := by
  funext x
  simp only [SAV.MX.atom, ShaAvMxBaseV1.atom]

private lemma frame_eq (X : AV) (b : X.ι → ℂ) (l : ℕ) :
    SAV.MX.frame X b l = ShaAvMxBaseV1.frame X b l := by
  funext x
  simp only [SAV.MX.frame, ShaAvMxBaseV1.frame]

private lemma infForm_eq {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (p : SAV.PV.Inf X R) (q : ShaAvApproxBaseV1.Inf X R)
    (hb : p.base = q.base) (hc : p.coord = q.coord) (d : ℕ) {f g : X.pts → ℂ} (hf : f = g) :
    SAV.PV.Inf.form p d f = ShaAvApproxBaseV1.Inf.form q d g := by
  cases p; cases q
  dsimp only at hb hc
  subst hb; subst hc; subst hf
  rfl

private lemma lift_toP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (x : X.pts) :
    infToP257 hres (SAV.PV.lift X x : SAV.PV.Inf X R) = ShaAvApproxBaseV1.Inf.lift X x :=
  inf_eq_of_coord_eq fun _ => rfl

private lemma add_toP257 {X : AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (p q : SAV.PV.Inf X.toPV R) :
    infToP257 hres (p + q) =
      ShaAvApproxBaseV1.Inf.add X (infToP257 hres p) (infToP257 hres q) :=
  inf_eq_of_coord_eq fun _ => rfl

private lemma add_fromP257 {X : AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (p q : ShaAvApproxBaseV1.Inf X.toPV R) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.add X p q) =
      infFromP257 hres p + infFromP257 hres q :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma nsmul_toP257 {X : AV} {σ : Type*} (n : ℕ) (p : SAV.PV.Arc X.toPV σ) :
    infToP257 (augRes_mvps_eq σ) (n • p) =
      arcNsmul X n (infToP257 (augRes_mvps_eq σ) p) := by
  induction n with
  | zero => exact lift_toP257 (augRes_mvps_eq σ) 0
  | succ n ih => rw [succ_nsmul, arcNsmul, add_toP257 (augRes_mvps_eq σ), ih]

private lemma nsmul_fromP257 {X : AV} {σ : Type*} (n : ℕ) (p : ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq σ).symm (arcNsmul X n p) =
      n • infFromP257 (augRes_mvps_eq σ).symm p := by
  induction n with
  | zero => exact SAV.PV.Inf.ext fun _ => rfl
  | succ n ih => rw [arcNsmul, succ_nsmul, add_fromP257 (augRes_mvps_eq σ).symm, ih]

private lemma rename_toP257 {X : PV} {σ τ : Type*} {f : σ → τ} [Filter.TendstoCofinite f]
    (p : SAV.PV.Arc X σ) :
    infToP257 (augRes_mvps_eq τ) (p.rename f) =
      arcRename (infToP257 (augRes_mvps_eq σ) p) f :=
  inf_eq_of_coord_eq fun _ => rfl

private def paramFromP257 {X : AV} (p : ShaAvApproxBaseV1.Params X) : SAV.AV.Params X where
  mat := p.mat; center := p.center; sep := p.sep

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
    refine ⟨infToP257 (augRes_mvps_eq _) ((paramFromP257 p).inc l),
      SAV.AV.Params.inc_base (paramFromP257 p) l, ?_⟩
    rw [← nsmul_toP257, SAV.PathKit.nsmul_inc (paramFromP257 p) l,
      ← arc_fromP257_eq p ((paramFromP257 p).reg_zero)]
    exact inf_eq_of_coord_eq fun _ => rfl
  have hz : (infFromP257 (augRes_mvps_eq _).symm (paramInc p l)).base = (letI := X.add; 0) := by
    change (paramInc p l).base = _
    rw [paramInc, dite_eq_left hex1]; exact hex1.choose_spec.1
  have hmul : (2 ^ l : ℕ) • infFromP257 (augRes_mvps_eq _).symm (paramInc p l) =
      (paramFromP257 p).arc (letI := X.add; 0) := by
    rw [← nsmul_fromP257, paramInc, dite_eq_left hex1, hex1.choose_spec.2,
      arc_fromP257_eq p ((paramFromP257 p).reg_zero)]
  exact SAV.PathKit.nsmul_inj (paramFromP257 p) l hz
    (SAV.AV.Params.inc_base (paramFromP257 p) l)
    (hmul.trans (SAV.PathKit.nsmul_inc (paramFromP257 p) l).symm)

private lemma paramAxis_fromP257_eq {X : AV} (p : ShaAvApproxBaseV1.Params X) (a : Fin (SAV.AV.g X)) :
    infFromP257 (augRes_mvps_eq Unit).symm (paramAxis p a) = (paramFromP257 p).axis a := by
  refine SAV.PV.Inf.ext fun j => ?_
  have hc : (p.arc 0).coord j = ((paramFromP257 p).arc 0).coord j :=
    congrFun (congrArg SAV.PV.Inf.coord (arc_fromP257_eq p (paramFromP257 p).reg_zero)) j
  change (substHom _ ((p.arc 0).coord j)) = (SAV.PV.Inf.substHom _ (((paramFromP257 p).arc 0).coord j))
  rw [hc]; rfl

private lemma admToP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : SAV.Adm K f) : ShaAvMxBaseV1.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma admFromP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : ShaAvMxBaseV1.Adm K f) : SAV.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma revertIter_eq {σ : Type*} (f : σ → MvPowerSeries σ ℂ) (n : ℕ) :
    ShaAvMxBaseV1.revertIter f n = MvPowerSeries.revertIter f n := by
  induction n with
  | zero => rfl
  | succ n ih => funext i; simp only [ShaAvMxBaseV1.revertIter, MvPowerSeries.revertIter, ih]

private lemma revert_eq {σ : Type*} (f : σ → MvPowerSeries σ ℂ) (i : σ) :
    ShaAvMxBaseV1.revert f i = MvPowerSeries.revert f i := by
  funext d
  exact congrArg (coeff d) (congrFun (revertIter_eq f d.degree) i)

private def nnDataFromP257 (D : ShaAvApproxBaseV1.NNData) : SAV.NNData where
  data X :=
    { e := (D.data X).e
      e_pos := (D.data X).e_pos
      param := paramFromP257 (D.data X).param
      slack := (D.data X).slack }

private lemma nnTheoryFromP257 (D : ShaAvApproxBaseV1.NNData) (hT : @ShaAvApproxBaseV1.NNTheory D) :
    @SAV.NNTheory (nnDataFromP257 D) := by
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := nnDataFromP257 D
  have harc0 (X : AV) :
      ((@SAV.AV.param (nnDataFromP257 D) X).arc 0).coord = ((@avParam D X).arc 0).coord :=
    (congrArg SAV.PV.Inf.coord (arc_fromP257_eq (D.data X).param (paramFromP257 (D.data X).param).reg_zero)).symm
  exact {
    hilbert_lower := fun X n => hT.hilbert_lower X n
    hilbert_upper := fun X n => hT.hilbert_upper X n
    param_defined := fun X _ hX => hT.param_defined X hX
    jetSurj := fun X _ hX n α => by
      obtain ⟨f, hf, hmem, hc⟩ := hT.jetSurj X hX n α
      exact ⟨f, hf, hmem, fun β hβ => by rw [harc0 X]; exact hc β hβ⟩
    eventually_goodJet := fun X => by
      filter_upwards [hT.eventually_goodJet X] with p hp v hv F hF n α
      obtain ⟨f, hf, hmem, hc⟩ := hp v (fun j β => by rw [← harc0 X]; exact hv j β) F hF n α
      exact ⟨f, hf, hmem, fun β hβ => by rw [harc0 X]; exact hc β hβ⟩
    detect := fun {X} p {x} hx {d} {f} hf h => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have ha : (p'.arc x).coord = (p.arc x).coord :=
        congrArg SAV.PV.Inf.coord (arc_fromP257_eq p' hx)
      exact hT.detect p' hx hf (by rw [ha]; exact h)
  }

private lemma pathKitFromP281 (hP : ShaAvMxBaseV1.PathKit) : SAV.PathKit := by
  letI : ShaAvMxBaseV1.PathKit := hP
  refine {
    C := fun hc => admFromP281 (hP.constC hc)
    X := fun i => admFromP281 (hP.varX i)
    add := fun hf hg => admFromP281 (hP.addS (admToP281 hf) (admToP281 hg))
    mul := fun hf hg => admFromP281 (hP.mulS (admToP281 hf) (admToP281 hg))
    inverse := fun hf => admFromP281 (hP.inverseS (admToP281 hf))
    subst := fun hf hsub ha => admFromP281 (hP.substS (admToP281 hf) hsub (fun i => admToP281 (ha i)))
    revert := fun {K} _ {σ} _ {f} hf ha i => by
      rw [← revert_eq]
      exact admFromP281 (hP.revertS ⟨hf.cc, hf.lin⟩ (fun j => admToP281 (ha j)) i)
    nsmul_inc := fun {X} p l => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have hinc : infFromP257 (augRes_mvps_eq _).symm (paramInc p' l) = p.inc l :=
        paramInc_fromP257_eq p' l
      rw [← hinc, ← nsmul_fromP257, hP.nsmul_inc p' l]
      exact arc_fromP257_eq p' p.reg_zero
    nsmul_inj := fun {X} p {σ} _ l {y z} hy hz heq => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have heq' := congrArg (infToP257 (augRes_mvps_eq σ)) heq
      rw [nsmul_toP257, nsmul_toP257] at heq'
      have hinj := hP.nsmul_inj p' l hy hz heq'
      exact SAV.PV.Inf.ext fun i => congrFun (congrArg ShaAvApproxBaseV1.Inf.coord hinj) i
    adm_arc := fun {X} p {K} _ hX hp {x} hx hr => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      refine ⟨fun i => ?_⟩
      have hc : (p.arc x).coord i = (p'.arc x).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (arc_fromP257_eq p' hr).symm) i
      rw [hc]
      exact admFromP281 ((hP.adm_arc p' hX hp hx hr).coord i)
    adm_inc := fun {X} p {K} _ hX hp l => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      refine ⟨fun i => ?_⟩
      have hc : (p.inc l).coord i = (paramInc p' l).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (paramInc_fromP257_eq p' l).symm) i
      rw [hc]
      exact admFromP281 ((hP.adm_inc p' hX hp l).coord i)
    gauss_inc := fun {X} p {K} _ hX hp => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      obtain ⟨C, hC⟩ := hP.gauss_inc p' hX hp
      refine ⟨C, fun l w i => ?_⟩
      have hc : (p.inc l).coord i = (paramInc p' l).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (paramInc_fromP257_eq p' l).symm) i
      rw [hc]
      exact ⟨(hC l w i).converges, (hC l w i).bound⟩
  }

private lemma curry_eq (σ τ R : Type*) [CommRing R] (f : MvPowerSeries (σ ⊕ τ) R) :
    MvPowerSeries.curry σ τ R f = ShaAvMxBaseV1.currySeries σ τ R f := by
  ext d k; rfl

private def idxEquiv (D : ShaAvApproxBaseV1.NNData) (X : AV) (N : ℕ) :
    @SAV.Taylor.idx (Fin X.g) (@SAV.AV.wt (nnDataFromP257 D) X) N ≃
      ShaAvMxBaseV1.Taylor.idx (@ShaAvApproxBaseV1.avWt D X) N where
  toFun d := ⟨d.1, d.2⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma evalKitFromP281 (D : ShaAvApproxBaseV1.NNData) (hE : @ShaAvMxBaseV1.EvalKit D) :
    @SAV.MX.EvalKit (nnDataFromP257 D) := by
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := nnDataFromP257 D
  refine { growth := ?_ }
  intro X hStd hAlg hNz
  obtain ⟨s, hs⟩ := hE.growth X
  have hinc_eq (l : ℕ) :
      infToP257 (augRes_mvps_eq _) ((@SAV.AV.param (nnDataFromP257 D) X).inc l) =
        paramInc (@avParam D X) l := by
    have h := congrArg (infToP257 (augRes_mvps_eq _)) (paramInc_fromP257_eq (@avParam D X) l)
    exact (inf_eq_of_coord_eq fun _ => rfl).symm.trans h.symm
  have hpp_eq (l : ℕ) (x : X.pts) :
      infToP257 (augRes_mvps_eq _) (@SAV.MX.packetPoint (nnDataFromP257 D) X l x) =
        @ShaAvMxBaseV1.packetPoint D X l x := by
    unfold SAV.MX.packetPoint ShaAvMxBaseV1.packetPoint
    rw [add_toP257, lift_toP257, hinc_eq]
  have hpath_eq (l : ℕ) (t : SAV.PV.Arc X.toPV Unit) :
      infToP257 (augRes_mvps_eq _) (@SAV.MX.pathPoint (nnDataFromP257 D) X Unit _ l t) =
        @ShaAvMxBaseV1.pathPoint D X Unit _ l (infToP257 (augRes_mvps_eq _) t) := by
    unfold SAV.MX.pathPoint ShaAvMxBaseV1.pathPoint
    rw [add_toP257, rename_toP257, rename_toP257, hinc_eq]
  have hab (t : SAV.PV.Arc X.toPV Unit) (s' : Slack)
      (h : @ShaAvMxBaseV1.AtomBound D X s' (infToP257 (augRes_mvps_eq _) t)) :
      @SAV.MX.AtomBound (nnDataFromP257 D) X s' t := by
    intro K b hb l m n x w D' hB a d k
    have h' := h hb ⟨hB.one, hB.cover⟩ a d k
    have heq_p := hpath_eq l (SAV.PV.lift X.toPV x + t)
    rw [add_toP257, lift_toP257] at heq_p
    have hcoord := congrArg ShaAvApproxBaseV1.Inf.coord heq_p
    have hbase := congrArg ShaAvApproxBaseV1.Inf.base heq_p
    have hfe :
        SAV.MX.frameEval X b l (m + n) (@SAV.MX.pathPoint (nnDataFromP257 D) X Unit _ l (SAV.PV.lift X.toPV x + t)) (SAV.MX.atom X l m n a) =
        ShaAvMxBaseV1.frameEval X b l (m + n) (@ShaAvMxBaseV1.pathPoint D X Unit _ l (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) (infToP257 (augRes_mvps_eq _) t))) (ShaAvMxBaseV1.atom X l m n a) := by
      simp only [SAV.MX.frameEval, ShaAvMxBaseV1.frameEval]
      rw [infForm_eq _ _ hbase hcoord _ (atom_eq X l m n a),
          infForm_eq _ _ hbase hcoord _ (frame_eq X b l)]
    have hpp :
        @SAV.MX.pathPacket (nnDataFromP257 D) X b Unit _ l (m + n)
          (SAV.PV.lift X.toPV x + t) (SAV.MX.atom X l m n a) =
        @ShaAvMxBaseV1.pathPacket D X b Unit _ l (m + n)
          (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) (infToP257 (augRes_mvps_eq _) t))
          (ShaAvMxBaseV1.atom X l m n a) := by
      simp only [SAV.MX.pathPacket, ShaAvMxBaseV1.pathPacket, hfe]
      exact curry_eq Unit (Fin X.g) ℂ _
    have h'2 := h'
    rw [← hpp] at h'2
    exact h'2
  refine ⟨s, hs.le, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine hab t s (hs.atom ?_)
    rcases ht with rfl | ⟨a, rfl⟩
    · exact Or.inl (inf_eq_of_coord_eq fun _ => rfl)
    · refine Or.inr ⟨a, ?_⟩
      have h := congrArg (infToP257 (augRes_mvps_eq Unit)) (paramAxis_fromP257_eq (@avParam D X) a)
      exact h.symm
  · intro t K hz hadm
    have hadm' : ShaAvMxBaseV1.ArcAdm K (infToP257 (augRes_mvps_eq _) t) :=
      ⟨fun i => admToP281 (hadm.coord i)⟩
    obtain ⟨s', hle, hbd⟩ := hs.adm hz hadm'
    exact ⟨s', hle, hab t s' hbd⟩
  · intro l x w i hi j
    have := hs.packet l x w hi j
    have hc : ((@SAV.MX.packetPoint (nnDataFromP257 D) X l x).aff i j) =
        ((@ShaAvMxBaseV1.packetPoint D X l x).aff i j) := by rw [← hpp_eq]; rfl
    rw [hc]; exact ⟨this.converges, this.bound⟩
  · intro l x w t ht i hi j
    have ht' : infToP257 (augRes_mvps_eq _) t = arcZero X ∨
        ∃ a, infToP257 (augRes_mvps_eq _) t = paramAxis (@avParam D X) a := by
      rcases ht with rfl | ⟨a, rfl⟩
      · exact Or.inl (inf_eq_of_coord_eq fun _ => rfl)
      · exact Or.inr ⟨a, (congrArg (infToP257 (augRes_mvps_eq Unit)) (paramAxis_fromP257_eq (@avParam D X) a)).symm⟩
    have := hs.path l x w ht' hi j
    have heq_p := hpath_eq l (SAV.PV.lift X.toPV x + t)
    rw [add_toP257, lift_toP257] at heq_p
    have hc : ((@SAV.MX.pathPoint (nnDataFromP257 D) X Unit _ l (SAV.PV.lift X.toPV x + t)).aff i j) =
        ((@ShaAvMxBaseV1.pathPoint D X Unit _ l (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) (infToP257 (augRes_mvps_eq Unit) t))).aff i j) := by
      have hcoord :
          (@SAV.MX.pathPoint (nnDataFromP257 D) X Unit _ l (SAV.PV.lift X.toPV x + t)).coord =
          (@ShaAvMxBaseV1.pathPoint D X Unit _ l (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) (infToP257 (augRes_mvps_eq Unit) t))).coord :=
        congrArg ShaAvApproxBaseV1.Inf.coord heq_p
      dsimp only [SAV.PV.Inf.aff, ShaAvApproxBaseV1.Inf.aff]
      rw [hcoord]
    rw [hc]
    exact ⟨this.converges, this.bound⟩

private lemma wordKitFromP281 (D : ShaAvApproxBaseV1.NNData) (hW : @ShaAvMxBaseV1.WordKit D) :
    @SAV.MX.WordKit (nnDataFromP257 D) := by
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := nnDataFromP257 D
  refine { origin := ?_ }
  intro X hStd hAlg hNz F hNF hF
  obtain ⟨S, hS, c, hc, hor⟩ := hW.origin X F hF
  refine ⟨S, hS, c, hc, fun K b hK hb m T hT => ?_⟩
  filter_upwards [hor K b hK hb m T hT] with n hn N hN
  have harc0 : ((@SAV.AV.param (nnDataFromP257 D) X).arc 0).coord = ((@avParam D X).arc 0).coord :=
    (congrArg SAV.PV.Inf.coord (arc_fromP257_eq (@avParam D X) (paramFromP257 (@avParam D X)).reg_zero)).symm
  obtain ⟨M, hM, hsh⟩ := hn N hN
  let e := idxEquiv D X N
  let M' : Matrix (Fin n → X.ι) (@SAV.Taylor.idx (Fin X.g) (@SAV.AV.wt (nnDataFromP257 D) X) N) ℂ :=
    Matrix.of fun i j => M i (e j)
  refine ⟨M', ?_, fun i j => ⟨(hsh i (e j)).mem, (hsh i (e j)).integral, (hsh i (e j)).bound⟩⟩
  have hwe :
      SAV.MX.wordEval X b ((@SAV.AV.param (nnDataFromP257 D) X).arc 0) n N =
      Matrix.of fun j i => @ShaAvMxBaseV1.wordEval D X b ((@avParam D X).arc 0) n N (e j) i := by
    ext j i
    change coeff j.val (SAV.MX.wordSeries X b ((@SAV.AV.param (nnDataFromP257 D) X).arc 0) i) =
      coeff (e j).val (ShaAvMxBaseV1.wordSeries X b ((@avParam D X).arc 0) i)
    simp only [SAV.MX.wordSeries, ShaAvMxBaseV1.wordSeries, harc0]
    rfl
  rw [hwe]
  ext j₁ j₂
  simpa only [Matrix.mul_apply, Matrix.one_apply, M', Matrix.of_apply, Equiv.apply_eq_iff_eq] using
    congrFun (congrFun hM (e j₁)) (e j₂)

private lemma wordLocalKitFromP281 (D : ShaAvApproxBaseV1.NNData) (hWL : @ShaAvMxBaseV1.WordLocalKit D) :
    @SAV.MX.WordLocalKit (nnDataFromP257 D) := by
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := nnDataFromP257 D
  refine { translated := ?_ }
  intro X hStd hAlg
  filter_upwards [hWL.translated X] with p hp e b z hb hz n N
  have htr : (SAV.PV.lift X.toPV z + (@SAV.AV.param (nnDataFromP257 D) X).arc 0).coord =
      (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV z) ((@avParam D X).arc 0)).coord := by
    have h1 := arc_fromP257_eq (@avParam D X) (paramFromP257 (@avParam D X)).reg_zero
    have h2 : SAV.PV.lift X.toPV z + (@SAV.AV.param (nnDataFromP257 D) X).arc 0 =
        infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm
          (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV z) ((@avParam D X).arc 0)) := by
      rw [add_fromP257, h1]; rfl
    exact congrArg SAV.PV.Inf.coord h2
  let eqv := idxEquiv D X N
  have hwe (j : @SAV.Taylor.idx (Fin X.g) (@SAV.AV.wt (nnDataFromP257 D) X) N) (w : Fin n → X.ι) :
      SAV.MX.wordEval X b (SAV.PV.lift X.toPV z + (@SAV.AV.param (nnDataFromP257 D) X).arc 0) n N j w =
      @ShaAvMxBaseV1.wordEval D X b (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV z) ((@avParam D X).arc 0)) n N (eqv j) w := by
    simp only [SAV.MX.wordEval, ShaAvMxBaseV1.wordEval, SAV.MX.wordSeries, ShaAvMxBaseV1.wordSeries, Matrix.of_apply, htr]
    rfl
  obtain ⟨hint, hri⟩ := hp e b z hb hz n N
  constructor
  · intro j w; rw [hwe]; exact hint (eqv j) w
  · intro hdeg
    obtain ⟨M, hM, hMb⟩ := hri hdeg
    let M' : Matrix (Fin n → X.ι) (@SAV.Taylor.idx (Fin X.g) (@SAV.AV.wt (nnDataFromP257 D) X) N) ℂ :=
      Matrix.of fun i j => M i (eqv j)
    refine ⟨M', ?_, fun i j => hMb i (eqv j)⟩
    ext j₁ j₂
    simpa only [Matrix.mul_apply, Matrix.one_apply, M', Matrix.of_apply, hwe, Equiv.apply_eq_iff_eq] using
      congrFun (congrFun hM (eqv j₁)) (eqv j₂)

theorem gridRIKitV2_proof : GridRIKitV2 := by
  intro D hT hTor hM hP hE hW hWL
  let Du := nnDataFromP257 D
  let hTu := nnTheoryFromP257 D hT
  let hPu := pathKitFromP281 hP
  let hEu := evalKitFromP281 D hE
  let hWu := wordKitFromP281 D hW
  let hWLu := wordLocalKitFromP281 D hWL
  have hG : @SAV.MX.GridRIKit Du :=
    @SAV.MX.gridRIKit hfin2_of_torusKit Du hTu hM hPu hEu hWu hWLu
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := Du
  letI : SAV.TorusKit := hTor
  letI : SAV.MetricKit := hM
  refine { exists_ri := ?_ }
  intro X hStd hAlg hNz F hNF hF
  obtain ⟨S, hS, c, hc, hgri⟩ := hG.exists_ri X F hF
  have hinc_eq (l : ℕ) :
      infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ((@SAV.AV.param Du X).inc l) =
        paramInc (@avParam D X) l := by
    have h := congrArg (infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X)))) (paramInc_fromP257_eq (@avParam D X) l)
    exact h.symm.trans (infTo_fromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc (@avParam D X) l))
  have hae (b : X.ι → ℂ) (l m n N : ℕ) {I : Type} (g : I → X.pts) (x : X.pts)
      (i : I × ShaAvMxBaseV1.Taylor.idx (@ShaAvApproxBaseV1.avWt D X) N) (a : SAV.MX.Atom X l m n) :
      SAV.MX.atomEval X b l m n N g x (i.1, (idxEquiv D X N).symm i.2) a =
      @ShaAvMxBaseV1.atomEval D X b I l m n N g x i a := by
    have hpp : infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) (@SAV.MX.packetPoint Du X l (g i.1 + x)) =
        @ShaAvMxBaseV1.packetPoint D X l (g i.1 + x) := by
      unfold SAV.MX.packetPoint ShaAvMxBaseV1.packetPoint
      rw [add_toP257, lift_toP257, hinc_eq]
    have hc' := congrArg ShaAvApproxBaseV1.Inf.coord hpp
    have hb' := congrArg ShaAvApproxBaseV1.Inf.base hpp
    simp only [SAV.MX.atomEval, ShaAvMxBaseV1.atomEval, SAV.MX.staticEval, ShaAvMxBaseV1.staticEval,
      SAV.MX.packet, ShaAvMxBaseV1.packet, SAV.MX.frameEval, ShaAvMxBaseV1.frameEval,
      Matrix.of_apply]
    rw [infForm_eq _ _ hb' hc' _ (atom_eq X l m n a),
        infForm_eq _ _ hb' hc' _ (frame_eq X b l)]
    rfl
  refine ⟨S, hS, c, hc, fun K _ b hK hb l I _ g hi hg hr => ?_⟩
  obtain ⟨m, hm⟩ := hgri K b hK hb l I g hi hg hr
  refine ⟨m, fun T hT => ?_⟩
  filter_upwards [hm T hT] with n hn N hN
  let eqv := idxEquiv D X N
  obtain ⟨⟨M0, hM0, hM0b⟩, hloc⟩ := hn N hN
  let M0' : Matrix (SAV.MX.Atom X l m n) (I × ShaAvMxBaseV1.Taylor.idx (@ShaAvApproxBaseV1.avWt D X) N) ℂ :=
    Matrix.of fun a j => M0 a (j.1, eqv.symm j.2)
  refine ⟨⟨M0', ?_, fun a j => ⟨(hM0b a (j.1, eqv.symm j.2)).mem, (hM0b a (j.1, eqv.symm j.2)).integral, (hM0b a (j.1, eqv.symm j.2)).bound⟩⟩, ?_⟩
  · ext j₁ j₂
    have h0 := congrFun (congrFun hM0 (j₁.1, eqv.symm j₁.2)) (j₂.1, eqv.symm j₂.2)
    rw [Matrix.mul_apply, Matrix.one_apply] at h0 ⊢
    convert h0 using 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hae b l m n N g 0 j₁ a]
      rfl
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro rfl; rfl
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := eqv.symm.injective (congrArg Prod.snd h)
        exact Prod.ext h1 h2
  · intro p hp e x hx
    obtain ⟨Mx, hMx, hMxb⟩ := hloc p hp e x hx
    let Mx' : Matrix (SAV.MX.Atom X l m n) (I × ShaAvMxBaseV1.Taylor.idx (@ShaAvApproxBaseV1.avWt D X) N) ℂ :=
      Matrix.of fun a j => Mx a (j.1, eqv.symm j.2)
    refine ⟨Mx', ?_, fun a j => hMxb a (j.1, eqv.symm j.2)⟩
    ext j₁ j₂
    have h0 := congrFun (congrFun hMx (j₁.1, eqv.symm j₁.2)) (j₂.1, eqv.symm j₂.2)
    rw [Matrix.mul_apply, Matrix.one_apply] at h0 ⊢
    convert h0 using 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hae b l m n N g x j₁ a]
      rfl
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro rfl; rfl
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := eqv.symm.injective (congrArg Prod.snd h)
        exact Prod.ext h1 h2

end Conjectures.Bsd.ShaAvMxV2P383GridRiPf

theorem Conjectures.Bsd.ShaAvMxV2P383GridRi :
    Conjectures.Bsd.ShaAvMxV2.GridRIKitV2 :=
  Conjectures.Bsd.ShaAvMxV2P383GridRiPf.gridRIKitV2_proof
