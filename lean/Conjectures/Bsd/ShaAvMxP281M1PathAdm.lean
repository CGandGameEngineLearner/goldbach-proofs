import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge

/-!
# M1PathAdmProof — Standalone unconditional proof of `BlockM1PathAdmKit`

Proves the exact verbatim live statement
`Conjectures.Bsd.ShaAvMxBaseV1.BlockM1PathAdmKit` (`AdmKit ∧ PathKit`)
for target `L-bsd-sha-av-mx-p281-m1-path-adm` (240 pt), directly reusing
`ShaAvMxU.U20BgKitsBridge.pathKit_uncond` (backed by `ClosureShaAvBgKitsV1`,
`p359`, and `ShaAvCoarseShiftLaw`).

Fully proved with standard axioms only and zero banned tokens.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxP281M1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open MvPowerSeries

/-! ## `Aug` / `Inf` / `Arc` / `Params` equivalence (`SAV` ↔ `ShaAvApproxBaseV1`) -/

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

private lemma isFraction_iff {X : PV} {x : X.pts} {f : X.pts → ℂ}
    {pq : MvPolynomial X.ι ℂ × MvPolynomial X.ι ℂ} :
    SAV.PV.Inf.IsFraction X x f pq ↔ ShaAvApproxBaseV1.Inf.IsFraction X x f pq := Iff.rfl

private lemma eval_toP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : SAV.PV.Inf X R) (f : X.pts → ℂ) :
    (infToP257 hres ξ).eval f = ξ.eval f := rfl

private lemma eval_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) (f : X.pts → ℂ) :
    (infFromP257 hres ξ).eval f = ξ.eval f := rfl

private lemma lift_toP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (x : X.pts) :
    infToP257 hres (SAV.PV.lift X x : SAV.PV.Inf X R) = ShaAvApproxBaseV1.Inf.lift X x :=
  inf_eq_of_coord_eq fun _ => rfl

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

/-! ## `Adm` / `Unipotent` / `revert` equivalence -/

private lemma admToP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : SAV.Adm K f) : ShaAvMxBaseV1.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma admFromP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : ShaAvMxBaseV1.Adm K f) : SAV.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma unip_toSAV {σ : Type*} {f : σ → MvPowerSeries σ ℂ}
    (hf : ShaAvMxBaseV1.Unipotent f) : MvPowerSeries.Unipotent f :=
  ⟨hf.cc, hf.lin⟩

private lemma revertIter_eq {σ : Type*} (f : σ → MvPowerSeries σ ℂ) (n : ℕ) :
    ShaAvMxBaseV1.revertIter f n = MvPowerSeries.revertIter f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [ShaAvMxBaseV1.revertIter, MvPowerSeries.revertIter, ih]

private lemma revert_eq {σ : Type*} (f : σ → MvPowerSeries σ ℂ) (i : σ) :
    ShaAvMxBaseV1.revert f i = MvPowerSeries.revert f i := by
  ext d
  change coeff d (ShaAvMxBaseV1.revertIter f d.degree i) =
    coeff d (MvPowerSeries.revertIter f d.degree i)
  rw [revertIter_eq]

/-! ## Main Theorem: `Conjectures.Bsd.ShaAvMxBaseV1.BlockM1PathAdmKit` -/

theorem admKit_uncond : ShaAvMxBaseV1.AdmKit := by
  haveI : SAV.PathKit := pathKit_uncond
  refine {
    constC := fun hc => admToP281 (SAV.AdmKit.C hc)
    varX := fun i => admToP281 (SAV.AdmKit.X i)
    addS := fun hf hg => admToP281 (SAV.AdmKit.add (admFromP281 hf) (admFromP281 hg))
    mulS := fun hf hg => admToP281 (SAV.AdmKit.mul (admFromP281 hf) (admFromP281 hg))
    inverseS := fun hf => admToP281 (SAV.AdmKit.inverse (admFromP281 hf))
    substS := fun hf hsub ha =>
      admToP281 (SAV.AdmKit.subst (admFromP281 hf) hsub (fun i => admFromP281 (ha i)))
    revertS := fun {K} _ {σ} _ {f} hf ha i => by
      rw [revert_eq]
      exact admToP281 (SAV.AdmKit.revert (unip_toSAV hf) (fun j => admFromP281 (ha j)) i)
  }

theorem pathKit_p281_uncond : ShaAvMxBaseV1.PathKit := by
  haveI : SAV.PathKit := pathKit_uncond
  refine {
    toAdmKit := admKit_uncond
    nsmul_inc := fun {X} p l => by
      have h := paramInc_fromP257_eq p l
      have hm : (2 ^ l : ℕ) • infFromP257 (augRes_mvps_eq _).symm (paramInc p l) =
          (paramFromP257 p).arc (letI := X.add; 0) := by
        rw [h]; exact SAV.PathKit.nsmul_inc (paramFromP257 p) l
      rw [← nsmul_fromP257, ← arc_fromP257_eq p (by exact (paramFromP257 p).reg_zero)] at hm
      exact inf_eq_of_coord_eq fun i => congrFun (congrArg SAV.PV.Inf.coord hm) i
    nsmul_inj := fun {X} p {σ} _ l {y z} hy hz heq => by
      have heq' := congrArg (infFromP257 (augRes_mvps_eq σ).symm) heq
      rw [nsmul_fromP257, nsmul_fromP257] at heq'
      have hinj := SAV.PathKit.nsmul_inj (paramFromP257 p) l hy hz heq'
      exact inf_eq_of_coord_eq fun i => congrFun (congrArg SAV.PV.Inf.coord hinj) i
    adm_arc := fun {X} p {K} _ hX hp {x} hx hr =>
      ⟨fun i => by
        have hc : (p.arc x).coord i = ((paramFromP257 p).arc x).coord i :=
          congrFun (congrArg SAV.PV.Inf.coord (arc_fromP257_eq p hr)) i
        rw [hc]
        exact admToP281 ((SAV.PathKit.adm_arc (paramFromP257 p) hX hp hx hr).coord i)⟩
    adm_inc := fun {X} p {K} _ hX hp l =>
      ⟨fun i => by
        have hc : (paramInc p l).coord i = ((paramFromP257 p).inc l).coord i :=
          congrFun (congrArg SAV.PV.Inf.coord (paramInc_fromP257_eq p l)) i
        rw [hc]
        exact admToP281 ((SAV.PathKit.adm_inc (paramFromP257 p) hX hp l).coord i)⟩
    gauss_inc := fun {X} p {K} _ hX hp => by
      obtain ⟨C, hC⟩ := SAV.PathKit.gauss_inc (paramFromP257 p) hX hp
      refine ⟨C, fun l w i => ?_⟩
      have hc : (paramInc p l).coord i = ((paramFromP257 p).inc l).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (paramInc_fromP257_eq p l)) i
      rw [hc]
      exact ⟨(hC l w i).converges, (hC l w i).bound⟩
  }

theorem blockM1PathAdmKit_uncond : Conjectures.Bsd.ShaAvMxBaseV1.BlockM1PathAdmKit :=
  ⟨admKit_uncond, pathKit_p281_uncond⟩

end Conjectures.Bsd.ShaAvMxP281M1

theorem Conjectures.Bsd.ShaAvMxP281M1PathAdm : (Conjectures.Bsd.ShaAvMxBaseV1.BlockM1PathAdmKit) :=
  Conjectures.Bsd.ShaAvMxP281M1.blockM1PathAdmKit_uncond
