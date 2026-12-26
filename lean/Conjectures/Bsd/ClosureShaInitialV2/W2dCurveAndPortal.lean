import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore

/-!
Wave 2 (part 4/4) of verbatim `OAI` signature port `ClosureShaInitialV2`
(carrier prime 619):
- `Square.Curve`, `Curve.Bundle.{mark,red,prod,Arrow,score,clip,d,vol,pole,Spec}`,
  `Curve.{Sound,Graded,IsFree}`
- `ShaFiniteness.{Panels,Venue}`
- `ShaFiniteness.RC.{here,Cold,Cold.Base,Cold.Link,Bar,Brief,Heat,Heat.Link,Fits}`
- `ShaFiniteness.RCPortal.{Deck,Deck.Seed,Deck.ContourLaw,Link}`, `RCPortal`,
  and **`class RCPortalTheory : Prop`**

DEFEQ-ANCHORED DIRECTLY onto merged `ClosureShaAvImpossibleV1`:
- `Stage`, `Stage.Obj`, `Stage.Obj.Cut`, `Stage.Obj.Hom`, `Stage.Obj.Iso`,
  `Stage.Motion`, `Tower`, `Tower.Lat`, `Tower.Sub`, `Tower.Hom`, `Tower.Iso`,
  `WC`, `WC.Contour`, `WC.Coat`, `WC.Bundle`, `WC.Sound`
- `W1.FinPlace`, `W1.Scale`, `W2.Roof`, `W2.HX.HXSys`

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/Square/WC/{Base,Red,Spec,Clip,Rebate,Grade,Free}.lean
- OAI/NumberTheory/ShaFiniteness/Initial/Venue.lean
- OAI/NumberTheory/ShaFiniteness/Bundle/RC/{Cold,Heat,Portal}.lean
- OAI/NumberTheory/ShaFiniteness/Bundle/WC/Match.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2

open Filter Module
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W2.HX
open Conjectures.Bsd.ShaAvImpossibleV1
private abbrev Scale := W1.Scale
private abbrev Grow := @W1.Grow
private abbrev Much := @W1.Much
private abbrev AlmostLE := @W1.AlmostLE
private abbrev FinEmb := W1.FinEmb
-- Anchor `FinPlace` directly on `ShaAvImpossibleV1.FinPlace` (`VPlace`, `VPlaceRep`, `VPlaceWeight`)
-- so `RCPortal u.venue S.W` typechecks against `S : ShaAvImpossibleV1.Square u.d`!
private abbrev FinPlace := Conjectures.Bsd.ShaAvImpossibleV1.FinPlace

/-! ## 1. Work Curves (`RankCircuits/Square/WC/*.lean`) -/

namespace Square

/-- Work curve data (verbatim `OAI.NumberTheory.RankCircuits.Square.Curve`). -/
structure Curve {G : Scale} {κC : Sig G} (C : HXSys G κC) {κH : Sig G} (H : HXSys G κH)
    (t : Roof G) where
  Bundle : C.Obj → (HPrime → H.Obj) → Type 1
  space : Space.{2}
  [law : ∀ X X', Law (Bundle X X') space]
  mark' {X X'} : Bundle X X' → X.Sub → G.R
  red' {X X'} : Bundle X X' → (p : HPrime) → X.Sub → (X' p).Sub
  prod' {X Y X' Y'} : Bundle X X' → Bundle Y Y' →
    Bundle (HXSys.Obj.prod X Y) (fun p => HXSys.Obj.prod (X' p) (Y' p))
  Arrow' {X Y X' Y'} : Bundle X X' → Bundle Y Y' →
    HXSys.Obj.Hom X Y → (∀ p, HXSys.Obj.Hom (X' p) (Y' p)) → Prop
  [allLegal : ∀ X X', AllLegal (Bundle X X')]
  legal_hot' {X X'} : Bundle X X' → HXSys.LegalObj X'
  legal_mark' {P : Probe} {X : P → C.Obj} {X' : P → HPrime → H.Obj}
      (a : ∀ i, Bundle (X i) (X' i)) (U : ∀ i, (X i).Sub) :
    HXSys.LegalObj X → (∀ i, HXSys.LegalObj (X' i)) →
    space.plot (fun i => Law.code (a i)) →
    C.zoneSpace.plot (fun i => Law.code (U i).zone) →
    scaleRSpace.plot (fun i => Law.code (mark' (a i) (U i)))
  legal_red' {P : Probe} {X : P → C.Obj} {X' : P → HPrime → H.Obj}
      (a : ∀ i, Bundle (X i) (X' i)) (p : P → HPrime) (U : ∀ i, (X i).Sub) :
    HXSys.LegalObj X → (∀ i, HXSys.LegalObj (X' i)) →
    space.plot (fun i => Law.code (a i)) →
    C.zoneSpace.plot (fun i => Law.code (U i).zone) →
    H.zoneSpace.plot (fun i => Law.code (red' (a i) (p i) (U i)).zone)
  legal_prod' {P : Probe} {X Y : P → C.Obj} {X' Y' : P → HPrime → H.Obj}
      (a : ∀ i, Bundle (X i) (X' i)) (b : ∀ i, Bundle (Y i) (Y' i)) :
    HXSys.LegalObj X → HXSys.LegalObj Y →
    (∀ i, HXSys.LegalObj (X' i)) → (∀ i, HXSys.LegalObj (Y' i)) →
    space.plot (fun i => Law.code (a i)) → space.plot (fun i => Law.code (b i)) →
    space.plot (fun i => Law.code (prod' (a i) (b i)))
  fertile : HXSys.Wealth C
  warm : HXSys.Wealth H
  reward_mark' {I : NSA.Obj.{0}} {X : I → C.Obj} {X' : I → HPrime → H.Obj}
      {a : ∀ i, Bundle (X i) (X' i)} {U : ∀ i, (X i).Sub} :
    HXSys.LegalObj X → (∀ i, HXSys.LegalObj (X' i)) →
    OnKernel (fun i j => X i ≍ X j) →
    OnKernel (fun i j => X' i ≍ X' j) →
    Petit a → HXSys.RichSub C U → Reward (fun i => mark' (a i) (U i))
  rich_red' {I : NSA.Obj.{0}} {X : I → C.Obj} {X' : I → HPrime → H.Obj}
      {a : ∀ i, Bundle (X i) (X' i)} {p : I → HPrime} {U : ∀ i, (X i).Sub} :
    HXSys.LegalObj X → (∀ i, HXSys.LegalObj (X' i)) →
    OnKernel (fun i j => X i ≍ X j) →
    OnKernel (fun i j => X' i ≍ X' j) →
    Petit a → OnKernel (fun i j => p i = p j) → HXSys.RichSub C U →
    HXSys.RichSub H (fun i => red' (a i) (p i) (U i))

namespace Curve

variable {G : Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH} {t : Roof G}

namespace Bundle

variable {W : Curve C H t} {X Y : C.Obj} {X' Y' : HPrime → H.Obj}

def mark (a : W.Bundle X X') : X.Sub → G.R := W.mark' a
def red (a : W.Bundle X X') : (p : HPrime) → X.Sub → (X' p).Sub := W.red' a
def prod (a : W.Bundle X X') (b : W.Bundle Y Y') :
    W.Bundle (HXSys.Obj.prod X Y) (fun p => HXSys.Obj.prod (X' p) (Y' p)) := W.prod' a b
def Arrow (a : W.Bundle X X') (b : W.Bundle Y Y') :
    HXSys.Obj.Hom X Y → (∀ p, HXSys.Obj.Hom (X' p) (Y' p)) → Prop := W.Arrow' a b

/-- Penalized clipping score (verbatim `Curve.Bundle.score`). -/
def score (a : W.Bundle X X') (U V : X.Sub) (k : t.Speed) : G.R :=
  a.mark V - k.rate * HXSys.Obj.Sub.delta U V

/-- Clipped score before normalization (verbatim `Curve.Bundle.clip`). -/
def clip (a : W.Bundle X X') (U : X.Sub) (k : t.Speed) : G.R := by
  classical
  exact if h : ∃ V, ∀ V', a.score U V' k ≤ a.score U V k
    then a.score U h.choose k else 0

/-- Bundle degree (verbatim `Curve.Bundle.d`). -/
def d (a : W.Bundle X X') (U : X.Sub) (k : t.Speed := t.fast) : G.R :=
  a.clip U k - a.clip ⊥ k

/-- Bundle volume (verbatim `Curve.Bundle.vol`). -/
def vol (a : W.Bundle X X') (k : t.Speed := t.fast) : G.R := a.d ⊤ k

/-- Pole of a map (verbatim `Curve.Bundle.pole`). -/
def pole (a : W.Bundle X X') (b : W.Bundle Y Y') (f : HXSys.Obj.Hom X Y)
    (k : t.Speed := t.fast) : G.R :=
  a.vol k - (a.prod b).d f.graph k

/-- Specialization of a map at a prime (verbatim `Curve.Bundle.Spec`). -/
structure Spec (a : W.Bundle X X') (b : W.Bundle Y Y') (p : HPrime)
    (f : HXSys.Obj.Hom X Y) (f' : HXSys.Obj.Hom (X' p) (Y' p)) : Prop where
  mem : p ∈ t.primes
  graph : (a.prod b).red p f.graph = f'.graph

/-- Second-projection image of a subspace of `X × Y` (using `Knobs.snd`). -/
def sndImage {A B : H.Obj} (Z : (HXSys.Obj.prod A B).Sub) : B.Sub where
  zone := H.zoneSup (H.imageZone Z.zone (Knobs.snd A.wire B.wire)) B.den
  lo := H.le_zoneSup_right _ _
  hi := H.zoneSup_le (fun s y hy => by
    obtain ⟨z, hz, rfl⟩ := (H.repr_image _ _ y).mp hy
    exact ((H.repr_prod A.num B.num z).mp (Z.hi s hz)).2) B.le

/-- Local deficit between reduced image-side cut and reduced graph projection (verbatim `Rebate.lean:25`). -/
def refund (a : W.Bundle X X') (b : W.Bundle Y Y') (f : HXSys.Obj.Hom X Y)
    (U : X.Sub) (V : Y.Sub) (p : HPrime) : G.R :=
  HXSys.Obj.Sub.leak (b.red p (f.pass U V))
    (HXSys.Obj.Sub.sup (sndImage ((a.prod b).red p (f.graphOver U))) (b.red p V))

/-- Hyperfinite sum of a `G.R`-valued family over a hyperfinite subset `s` (verbatim `Scale.sumOn`). -/
def sumOn {I : NSA.Obj.{0}} (s : HFinset I) (f : I → G.R) : G.R := by
  classical
  exact if h : ∃ g : Arr I HReal, ∀ i, i ∈ s → G.EqMod (ieval g i) (f i).val then
    let g := h.choose
    let ps := obj_single_tok I
    let j := ps.choose
    let α := ps.choose_spec.choose
    have hI : I.token = GermKit.g j α := ps.choose_spec.choose_spec
    have hS : (HFinset I).token = GermKit.g j (fun k => Finset (α k)) := by
      rw [HFinset, obj₁, Obj.token_ofToken, hI]; rfl
    have hR : HReal.token = GermKit.g j (fun _ => ℝ) := by
      have h1 : (fixed ℝ).token = GermKit.gc Type ℝ := rfl
      rw [HReal, h1, show GermKit.gc Type ℝ = germEquiv Type (std ℝ) from rfl,
        ← germ_const j ℝ]
      exact (germEquiv Type).apply_symm_apply _
    have hF : (Arr I HReal).token = GermKit.g j (fun k => α k → ℝ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hI, hR]; rfl
    let ps0 := GermKit.exists_pay ((tok_payload s).trans hS)
    let rs := ps0.choose
    let sv := ps0.choose_spec.choose
    let pg := GermKit.exists_pay ((tok_payload g).trans (hF.trans (GermKit.g_reidx rs _).symm))
    let rg := pg.choose
    let gv := pg.choose_spec.choose
    ScaleExt.res G (germ rg.stage (fun k => ∑ x ∈ sv (rg k), gv k x))
  else 0

/-- Aggregate of local deficits over paying primes (verbatim `Rebate.lean:32`). -/
def rebate (a : W.Bundle X X') (b : W.Bundle Y Y') (f : HXSys.Obj.Hom X Y)
    (U : X.Sub) (V : Y.Sub) : G.R :=
  sumOn t.pays (a.refund b f U V)

end Bundle

/-- Elementary laws for a work curve (verbatim `Square.Curve.Sound`). -/
class Sound (W : Curve C H t) : Prop where
  mod_dim {X X'} (a : W.Bundle X X') : t.r.Mod X.dim.val
  mark_bot {X X'} (a : W.Bundle X X') : a.mark ⊥ = 0
  mark_top {X X'} (a : W.Bundle X X') : t.r.Mod (a.mark ⊤).val
  mark_upper {X X'} (a : W.Bundle X X') (U : X.Sub) : t.r.Mod (max (a.mark U) 0).val
  red_top {X X'} (a : W.Bundle X X') {p} : p ∈ t.primes → a.red p ⊤ = ⊤
  dim_red {X X'} (a : W.Bundle X X') {p} : p ∈ t.primes → ∀ U,
    (a.red p U).dim = ScaleExt.res G t.bar * U.dim
  red_mono {X X'} (a : W.Bundle X X') {p} : p ∈ t.primes → Monotone (a.red p)
  arrow_zero {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y') :
    a.Arrow b (HXSys.Obj.Hom.zero X Y) (fun p => HXSys.Obj.Hom.zero (X' p) (Y' p))
  arrow_add {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'}
    {f g h : HXSys.Obj.Hom X Y} {f' g' h' : ∀ p, HXSys.Obj.Hom (X' p) (Y' p)} :
    (∀ {s} (x : X.El s), h x = f x + g x) →
    (∀ p {s} (x : (X' p).El s), h' p x = f' p x + g' p x) →
    a.Arrow b f f' → a.Arrow b g g' → a.Arrow b h h'
  arrow_neg {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'}
    {f h : HXSys.Obj.Hom X Y} {f' h' : ∀ p, HXSys.Obj.Hom (X' p) (Y' p)} :
    (∀ {s} (x : X.El s), h x = -f x) →
    (∀ p {s} (x : (X' p).El s), h' p x = -f' p x) →
    a.Arrow b f f' → a.Arrow b h h'
  arrow_id {X X'} (a : W.Bundle X X') :
    a.Arrow a (HXSys.Obj.Hom.id X) (fun p => HXSys.Obj.Hom.id (X' p))
  arrow_comp {X Y Z X' Y' Z'} {a : W.Bundle X X'} {b : W.Bundle Y Y'}
    {c : W.Bundle Z Z'}
    {f : HXSys.Obj.Hom X Y} {g : HXSys.Obj.Hom Y Z} {h : HXSys.Obj.Hom X Z}
    {f' : ∀ p, HXSys.Obj.Hom (X' p) (Y' p)} {g' : ∀ p, HXSys.Obj.Hom (Y' p) (Z' p)}
    {h' : ∀ p, HXSys.Obj.Hom (X' p) (Z' p)} :
    (∀ {s} (x : X.El s), h x = g (f x)) →
    (∀ p {s} (x : (X' p).El s), h' p x = g' p (f' p x)) →
    b.Arrow c g g' → a.Arrow b f f' → a.Arrow c h h'
  arrow_inl {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : HXSys.Obj.Hom X (HXSys.Obj.prod X Y))
    (f' : ∀ p, HXSys.Obj.Hom (X' p) (HXSys.Obj.prod (X' p) (Y' p))) :
    (∀ {s} (x : X.El s), f x = HXSys.Obj.pairEl x 0) →
    (∀ p {s} (x : (X' p).El s), f' p x = HXSys.Obj.pairEl x 0) →
    a.Arrow (a.prod b) f f'
  arrow_inr {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : HXSys.Obj.Hom Y (HXSys.Obj.prod X Y))
    (f' : ∀ p, HXSys.Obj.Hom (Y' p) (HXSys.Obj.prod (X' p) (Y' p))) :
    (∀ {s} (y : Y.El s), f y = HXSys.Obj.pairEl 0 y) →
    (∀ p {s} (y : (Y' p).El s), f' p y = HXSys.Obj.pairEl 0 y) →
    b.Arrow (a.prod b) f f'
  arrow_fst {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : HXSys.Obj.Hom (HXSys.Obj.prod X Y) X)
    (f' : ∀ p, HXSys.Obj.Hom (HXSys.Obj.prod (X' p) (Y' p)) (X' p)) :
    (∀ {s} (z : (HXSys.Obj.prod X Y).El s), f z = HXSys.Obj.pairFst z) →
    (∀ p {s} (z : (HXSys.Obj.prod (X' p) (Y' p)).El s), f' p z = HXSys.Obj.pairFst z) →
    (a.prod b).Arrow a f f'
  arrow_snd {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : HXSys.Obj.Hom (HXSys.Obj.prod X Y) Y)
    (f' : ∀ p, HXSys.Obj.Hom (HXSys.Obj.prod (X' p) (Y' p)) (Y' p)) :
    (∀ {s} (z : (HXSys.Obj.prod X Y).El s), f z = HXSys.Obj.pairSnd z) →
    (∀ p {s} (z : (HXSys.Obj.prod (X' p) (Y' p)).El s), f' p z = HXSys.Obj.pairSnd z) →
    (a.prod b).Arrow b f f'
  arrow_red {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f f'} :
    a.Arrow b f f' → ∀ {p}, p ∈ t.primes → ∀ U,
    (f' p).image (a.red p U) ≤ b.red p (f.image U)

/-- Degree hypothesis for work curves (verbatim `Square.Curve.Graded` with `+ a.rebate b f U V`). -/
class Graded (W : Curve C H t) : Prop extends W.Sound where
  grade_mark {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f f'} :
    a.Arrow b f f' → ∀ U V, t.h.Mod (a.mark U).val → t.h.Mod (b.mark V).val →
    t.h.LeMod (a.mark U + b.mark V + a.rebate b f U V).val
      (a.mark (f.stop U V) + b.mark (f.pass U V)).val

/-- Free rolling bars hypothesis for work curves (verbatim `Square.Curve.IsFree`). -/
class IsFree [HXSys.Rolls H] (W : Curve C H t) : Prop where
  free_red {X X'} (a : W.Bundle X X') {p} : p ∈ t.primes →
    ∀ U, HXSys.Obj.Sub.Free (a.red p U) (ScaleExt.res G t.bar) U.dim

end Curve
end Square

/-! ## 2. Panels and Venue (`ShaFiniteness/Initial/Venue.lean`) -/

/-- Central idempotent splitting of the hot category (verbatim `ShaFiniteness.Panels`). -/
structure Panels {G : Scale} {κH : Sig G} (H : HXSys G κH) (I : Type) where
  proj (i : I) (X : H.Obj) : HXSys.Obj.Hom X X
  natural (i : I) {X Y} (f : HXSys.Obj.Hom X Y) {s} (x : X.El s) :
    proj i Y (f x) = f (proj i X x)
  idem (i : I) (X) {s} (x : X.El s) : proj i X (proj i X x) = proj i X x
  orthog {i j : I} : i ≠ j → ∀ (X : H.Obj) {s} (x : X.El s),
    proj i X (proj j X x) = 0
  total [Fintype I] (X : H.Obj) {s} (x : X.El s) :
    (∑ i : I, proj i X x) = x

/-- Venue bridging a work curve over `K` to real `WC` (verbatim `ShaFiniteness.Venue`). -/
structure Venue {G : Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
    {t : Roof G} (K : Type) [Field K] [NumberField K] (W : Square.Curve C H t) where
  has (p : Nat.Primes) : Conjectures.Bsd.ShaAvArenaV2.NSA.std p ∈ t.primes
  panels (p : Nat.Primes) : Panels H (FinEmb K p)
  red {X X'} (a : W.Bundle X X') (p : Nat.Primes) (v : FinEmb K p) (U : X.Sub) :
    (((panels p).proj v _).image (a.red (Conjectures.Bsd.ShaAvArenaV2.NSA.std p) U)).dim *
      (finrank ℚ K : G.R) = ScaleExt.res G t.bar * U.dim

namespace Venue

variable {G : Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
  {t : Roof G} {W : Square.Curve C H t} {K : Type} [Field K] [NumberField K]

def panel (V : Venue K W) (v : FinPlace K) (X : H.Obj) : HXSys.Obj.Hom X X :=
  (V.panels v.1).proj (VPlaceRep v.2) X

/-- Horizontal leak at one branch, rescaled to full normalization (verbatim `Venue.leak`). -/
def leak (V : Venue K W) (v : FinPlace K) (X : H.Obj) (S T : X.Sub) : G.R :=
  (finrank ℚ K : G.R) *
    HXSys.Obj.Sub.leak ((V.panel v X).image S) ((V.panel v X).image T)

end Venue

/-! ## 3. Cold and Heat Realification (`Bundle/RC/{Cold,Heat}.lean`) -/

namespace RC

open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

/-- Standard-part observation precision (verbatim `RC.here`). -/
def here (G : Scale) : Obs G :=
  ⟨⊥, ScaleExt.mod_iff.mpr ⟨1, by
    rw [pow_one, abs_of_pos (ScaleExt.v_pos (⊥ : Scale))]
    have hbot : (⊥ : Scale).v = 2 := by
      unfold W1.Scale.v
      exact ite_eq_left rfl
    rw [hbot]
    exact ScaleExt.two_le_v G⟩, 1, zero_lt_one⟩

namespace Cold

structure Base {G : Scale} {κ : Sig G} (C : HXSys G κ) (D : Stage) where
  mark (X : C.Obj) : Grow 2 X.dim.val 1 → D.Mark (X.El (here G))

def Base.obj {G : Scale} {κ : Sig G} {C : HXSys G κ} {D : Stage}
    (P : Base C D) (X : C.Obj) (h : Grow 2 X.dim.val 1) : D.Obj :=
  ⟨X.El (here G), P.mark X h⟩

end Cold

/-- Cold realization for realification (verbatim `RC.Cold`). -/
structure Cold {G : Scale} {κ : Sig G} (C : HXSys G κ) (D : Stage) extends Cold.Base C D where
  hom {X Y} (h k) (f : HXSys.Obj.Hom X Y) :
    IsHom (toBase.obj X h) (toBase.obj Y k) (fun u => f u)
  lifts {X} (h) (w : (toBase.obj X h).Cut) :
    ∃ U : X.Sub, ∀ z : X.El (here G), z ∈ w ↔ U.contains z
  cuts {X} (h) (U : X.Sub) :
    ∃ w : (toBase.obj X h).Cut, HasSt U.dim (AR.len w) ∧
      ∀ z : X.El (here G), z ∈ w ↔ U.contains z

namespace Cold

variable {G : Scale} {κ : Sig G} {C : HXSys G κ} {D : Stage}

structure Link (P : Cold C D) (X : C.Obj) (x : D.Obj) where
  finite : Grow 2 X.dim.val 1
  iso : Stage.Obj.Iso (P.toBase.obj X finite) x

def Link.pin {P : Cold C D} {X : C.Obj} {x : D.Obj} (l : P.Link X x) : X.El (here G) ≃+ x :=
  l.iso.toEquiv

def Link.cut {P : Cold C D} {X : C.Obj} {x : D.Obj} (l : P.Link X x) (U : X.Sub) : x.Cut :=
  l.iso.hom.map (P.cuts l.finite U).choose

def Link.map {P : Cold C D} {X Y : C.Obj} {x y : D.Obj} (l : P.Link X x) (m : P.Link Y y)
    (f : HXSys.Obj.Hom X Y) : Stage.Obj.Hom x y :=
  m.iso.hom.comp (Stage.Obj.Hom.comp ⟨_, P.hom l.finite m.finite f⟩ l.iso.symm.hom)

end Cold

/-- A free bar of given depth and bounded density (verbatim `RC.Bar`). -/
def Bar {G : Scale} {κ : Sig G} {H : HXSys G κ} [HXSys.Rolls H] (B : G.R) (X : H.Obj) : Prop :=
  ∃ m, HXSys.Obj.Free X B m ∧ Grow 2 m.val 1

/-- An HX subobject determined at finite depth (verbatim `RC.Brief`). -/
def Brief {G : Scale} {κ : Sig G} {H : HXSys G κ} [HXSys.Rolls H] {X : H.Obj} (U : X.Sub) : Prop :=
  ∃ d : G.R, 0 ≤ d ∧ Grow 2 d.val 1 ∧ HXSys.Obj.rollIm X d ≤ U

/-- Lattice-level realification of free HX bars of fixed depth (verbatim `RC.Heat`). -/
structure Heat {G : Scale} {κ : Sig G} (H : HXSys G κ) [HXSys.Rolls H] (B : G.R)
    (read : ∀ X : H.Obj, X.Sub → X.Sub → G.R) {D : Stage} (M : D.Motion) where
  loc (X : H.Obj) : Bar B X → Tower M
  lat {X : H.Obj} (h) : X.Sub → (loc X h).Lat
  map {X Y} (h k) : HXSys.Obj.Hom X Y → Tower.Hom (loc X h) (loc Y k)
  map_id {X} (h) : map h h (HXSys.Obj.Hom.id X) = (loc X h).id
  map_add {X Y} (h k) (f g fh : HXSys.Obj.Hom X Y) :
    (∀ {s} (x : X.El s), fh x = f x + g x) →
    map h k fh = map h k f + map h k g
  map_comp {X Y Z} (h k l) (g : HXSys.Obj.Hom Y Z) (f : HXSys.Obj.Hom X Y)
    (gf : HXSys.Obj.Hom X Z) :
    (∀ {s} (x : X.El s), gf x = g (f x)) →
    map h l gf = (map k l g).comp (map h k f)
  inf {X} (h : Bar B X) {U V} : Brief U → Brief V →
    lat h (U.inf V) = lat h U ⊓ lat h V
  sup {X} (h : Bar B X) {U V} : Brief U → Brief V →
    lat h (U.sup V) = lat h U ⊔ lat h V
  roll {X} (h : Bar B X) {U : X.Sub} (d : ℝ) : Brief U → 0 ≤ d →
    lat h (HXSys.Obj.Sub.roll U (G.ofReal d)) = (lat h U).down d
  preimage {X Y} (h k) (f : HXSys.Obj.Hom X Y) {V} : Brief V →
    ∀ z, z ∈ lat h (f.preimage V) ↔ z ∈ lat h ⊤ ∧ map h k f z ∈ lat k V
  image {X Y} (h k) (f : HXSys.Obj.Hom X Y) {U V} : Brief U → Brief V →
    (lat k ((f.image U).sup V)).sg = ((lat h U).sg.map (map h k f).toAdd ⊔ (lat k V).sg)
  measure {X} (h : Bar B X) {U V} : Brief U → Brief V →
    HasSt (read X U V) (AR.gap (lat h U) (lat h V))

namespace Heat

variable {G : Scale} {κ : Sig G} {H : HXSys G κ} [HXSys.Rolls H] {B : G.R}
  {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R} {D : Stage} {M : D.Motion}
  (P : Heat H B read M)

structure Link (X : H.Obj) (x : Tower M) where
  bar : Bar B X
  iso : Tower.Iso (P.loc X bar) x

namespace Link

variable {P} {X Y : H.Obj} {x y : Tower M}

def lat (l : P.Link X x) (U : X.Sub) : x.Lat := l.iso.lat (P.lat l.bar U)
def base (l : P.Link X x) : x.Lat := l.lat ⊤
def map (l : P.Link X x) (m : P.Link Y y) (f : HXSys.Obj.Hom X Y) : Tower.Hom x y :=
  m.iso.hom.comp ((P.map l.bar m.bar f).comp l.iso.inv)

/-- Witness that a `Tower` subobject models a free HX subobject (verbatim `Heat.Link.Models`). -/
def Models (l : P.Link X x) (R : X.Sub) (r : x.Sub) : Prop :=
  ∀ {U V}, Brief U → Brief V →
    (l.lat ((R.inf U).sup V)).sg = r.sg ⊓ (l.lat U).sg ⊔ (l.lat V).sg

end Link
end Heat

/-- Acceptance for HX bundles (verbatim `RC.Fits`). -/
structure Fits {G : Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
    {t : Roof G} {R : Square.Curve C H t} {X X'} (a : R.Bundle X X') : Prop where
  dim : Grow 2 X.dim.val 1
  vol : Grow 2 (a.vol).val 1
  upper : ∃ c : G.R, Grow 2 c.val 1 ∧ ∀ U, AlmostLE 2 (a.d U).val c.val

end RC

/-! ## 4. Compatibility of Coats (`Bundle/WC/Match.lean`) & `RCPortal` (`Bundle/RC/Portal.lean`) -/

/-- Compatibility of labels on a common face (verbatim `WC.Coat.Matches`). -/
structure CoatMatches {V : Type} {wt : V → ℝ} {W : WC wt} {F : W.Face}
    (c d : W.Coat F) : Prop where
  integral : c.bundle.Integral d.bundle F.obj.id
  inv : d.bundle.Integral c.bundle F.obj.id
  sync (v) : c.bundle.Sync d.bundle F.obj.id v (F.loc v).id

namespace RCPortal

variable {G : Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
  {t : Roof G} {R : Square.Curve C H t} [HXSys.Rolls H]
  {K : Type} [Field K] [NumberField K]

/-- Portal deck (verbatim `RCPortal.Deck`). -/
structure Deck (V : Venue K R) (D : Stage) {hotStage : FinPlace K → Stage}
    (M : ∀ v, (hotStage v).Motion) where
  cold : RC.Cold C D
  hot (v : FinPlace K) : RC.Heat H (ScaleExt.res G t.bar) (V.leak v) (M v)
  panel (v) {X x} (l : (hot v).Link X x) : l.map l (V.panel v X) = x.id
  deep : Much 2 1 (ScaleExt.res G t.bar).val
  deep_pos : 0 < ScaleExt.res G t.bar
  pays (p : Nat.Primes) : Conjectures.Bsd.ShaAvArenaV2.NSA.std p ∈ t.pays

/-- Seed for linking a label at a given face (verbatim `RCPortal.Deck.Seed`). -/
structure Deck.Seed {V : Venue K R} {D : Stage} {hotStage : FinPlace K → Stage}
    {M : ∀ v, (hotStage v).Motion} (P : Deck V D M)
    {X X'} (a : R.Bundle X X') (F : WC.Contour D M) where
  cold : P.cold.Link X F.obj
  hot (v) : (P.hot v).Link (X' (Conjectures.Bsd.ShaAvArenaV2.NSA.std v.1)) (F.loc v)
  fits : RC.Fits a
  base (v) : (hot v).base = F.base v
  red (v U) : (hot v).Models (a.red (Conjectures.Bsd.ShaAvArenaV2.NSA.std v.1) U)
    (F.red v (cold.cut U))

/-- Existence of reduction operation on a specified footprint (verbatim `RCPortal.Deck.ContourLaw`). -/
structure Deck.ContourLaw {V : Venue K R} {D : Stage} {hotStage : FinPlace K → Stage}
    {M : ∀ v, (hotStage v).Motion} (P : Deck V D M) : Prop where
  exists_red {X X'} (a : R.Bundle X X') (h : RC.Fits a)
    {obj : D.Obj} {loc : ∀ v, Tower (M v)}
    (l : P.cold.Link X obj)
    (k : ∀ v, (P.hot v).Link (X' (Conjectures.Bsd.ShaAvArenaV2.NSA.std v.1)) (loc v)) :
    ∃ red : ∀ v, obj.Cut → (loc v).Sub, (∀ v, Monotone (red v)) ∧
      ∀ v U, (k v).Models (a.red (Conjectures.Bsd.ShaAvArenaV2.NSA.std v.1) U)
        (red v (l.cut U))

end RCPortal

/-- Complete verbatim `OAI.NumberTheory.ShaFiniteness.RCPortal` anchored on `ClosureShaAvImpossibleV1.WC`. -/
structure RCPortal {G : Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
    {t : Roof G} {R : Square.Curve C H t} [HXSys.Rolls H]
    {K : Type} [Field K] [NumberField K] {wt : FinPlace K → ℝ}
    (V : Venue K R) (W : WC wt)
    extends RCPortal.Deck V W.C W.motion where
  weight (v : FinPlace K) : wt v = VPlaceWeight v.2
  contourLaw : toDeck.ContourLaw
  coat {X X'} {a : R.Bundle X X'} {F} : toDeck.Seed a F → W.Coat F
  bias₀ {X X'} {a : R.Bundle X X'} {F} : toDeck.Seed a F → ℝ
  lower₀ {X X'} {a : R.Bundle X X'} {F} (s : toDeck.Seed a F)
    (U) {r : ℝ} (h : AlmostLE 2 (G.ofReal r).val (a.d U).val) :
    ((r - bias₀ s : ℝ) : WithBot ℝ) ≤ (coat s).bundle.deg (s.cold.cut U)
  attain₀ {X X'} {a : R.Bundle X X'} {F} (s : toDeck.Seed a F)
    {U : F.obj.Cut} {r : ℝ} (h : (coat s).bundle.deg U = (r : WithBot ℝ)) :
    ∃ S, s.cold.cut S = U ∧ HasSt (a.d S) (r + bias₀ s)
  fee₀ {X X' Y Y' F J} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
    (s : toDeck.Seed a F) (z : toDeck.Seed b J)
    (f : HXSys.Obj.Hom X Y) {k : ℝ} (h : AlmostLE 2 (a.pole b f).val (G.ofReal k).val) :
    (coat s).bundle.Fee (coat z).bundle (s.cold.map z.cold f) k
  sync₀ {X X' Y Y' F J} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
    (s : toDeck.Seed a F) (z : toDeck.Seed b J)
    (v : FinPlace K) {f g} (h : a.Spec b (Conjectures.Bsd.ShaAvArenaV2.NSA.std v.1) f g) :
    (coat s).bundle.Sync (coat z).bundle (s.cold.map z.cold f) v
      ((s.hot v).map (z.hot v) g)

namespace RCPortal

/-- A bundle link (verbatim `RCPortal.Link`). -/
structure Link {G : Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
    {t : Roof G} {R : Square.Curve C H t} [HXSys.Rolls H]
    {K : Type} [Field K] [NumberField K] {wt : FinPlace K → ℝ}
    {V : Venue K R} {W : WC wt} (P : RCPortal V W)
    {X X'} (a : R.Bundle X X') (A : W.Bundle)
    extends Deck.Seed P.toDeck a A.face where
  matchCoat : CoatMatches A.coat (P.coat toSeed)

end RCPortal

/-- Complete verbatim `OAI.NumberTheory.ShaFiniteness.RCPortalTheory`! -/
class RCPortalTheory : Prop where
  create {G : Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
    [HXSys.Rolls H] {t : Roof G} {R : Square.Curve C H t}
    [HXSys.Compact C] [R.Graded] [R.IsFree]
    {K : Type} [Field K] [NumberField K]
    (V : Venue K R) (wt : FinPlace K → ℝ)
    (weight : ∀ v : FinPlace K, wt v = VPlaceWeight v.2)
    (deep : Much 2 1 t.bar)
    (pays : ∀ p : Nat.Primes, Conjectures.Bsd.ShaAvArenaV2.NSA.std p ∈ t.pays)
    (any : ∃ X X', ∃ a : R.Bundle X X', RC.Fits a) :
    ∃ W : WC wt, W.Sound ∧ Nonempty (RCPortal V W)

end Conjectures.Bsd.ShaInitialV2.W2
