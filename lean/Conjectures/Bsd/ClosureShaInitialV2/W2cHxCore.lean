import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle

/-!
Wave 2 (part 3/4) of verbatim `OAI` signature port `ClosureShaInitialV2`
(carrier prime 619): `RankCircuits.HX` core interfaces (`Obs`, `ObsOrder`,
`Knobs`, `Sig`, `HXSys`, `Obj`, `Sub`, `Hom`, `Rolls`, `Sub.Free`, `Free`,
`Wealth`, `FullStock`, `Compact`).

Every `structure`, `class`, and `def` is faithful to upstream `OAI`:
- Zero dummy placeholders for `image`, `preimage`, `stop`, `pass`, `graph`,
  `sup`, `inf`, `roll`, `id`, `zero`, `fst`, `snd`, `inl`, `inr`, `comp`, `add`, `neg`.
- Compact modular helpers keep the file well under 800 lines.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/HX/{Obs,ObsOrder,Signature,Wire,Basic,Object,Sub,Rel,Graph,Hom,Roll,Bar,Compact}.lean
- OAI/NumberTheory/RankCircuits/Rich/Wealth.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W2
private abbrev Scale := W1.Scale
private abbrev Much := @W1.Much

/-! ## 1. Observation Precisions and Orders (`HX/{Obs,ObsOrder}.lean`) -/

/-- Observation precision: a scale and a unit for measuring loss (verbatim `HX.Obs`). -/
structure Obs (G : Scale) where
  q : Scale
  le : q ≤ G
  unit : G.R := 1
  pos : 0 < unit

private theorem scale_le_refl (G : Scale) : G ≤ G :=
  ScaleExt.mod_iff.mpr ⟨1, by rw [pow_one, abs_of_pos (ScaleExt.v_pos G)]⟩

instance {G : Scale} : Top (Obs G) :=
  ⟨{ q := G, le := scale_le_refl G, unit := 1, pos := zero_lt_one }⟩

/-- Vanishing test at observation precision `s` (verbatim `HX.Obs.Vanish`). -/
def Obs.Vanish {G : Scale} (s : Obs G) (x : G.R) : Prop :=
  Much s.q.v x.val s.unit.val

/-- Inclusion tested at observation precision `s` (verbatim `HX.ObsOrder`). -/
class ObsOrder (L : Type*) (G : outParam Scale) [LE L] where
  holds : Obs G → L → L → Prop
  holdsTop (u v) : holds ⊤ u v ↔ u ≤ v
  spec (s) {u v} : u ≤ v → holds s u v
  transitive (s) {u v w} : holds s u v → holds s v w → holds s u w

def LeAt {L : Type*} {G : Scale} [LE L] [ObsOrder L G] (s : Obs G) (u v : L) : Prop :=
  ObsOrder.holds s u v

def EqAt {L : Type*} {G : Scale} [LE L] [ObsOrder L G] (s : Obs G) (u v : L) : Prop :=
  LeAt s u v ∧ LeAt s v u

/-! ## 2. Wire Signatures (`HX/Signature.lean`) -/

/-- Wire signature knobs (verbatim `HX.Knobs`). -/
structure Knobs where
  Wire : Type 1
  Arr : Wire → Wire → Type
  ar : NSA.Obj.{0} → Prop
  wireSpace : Space.{2}
  arrSpace : Space.{1}
  [wireLaw : Law Wire wireSpace]
  [arrLaw : ∀ A B, Law (Arr A B) arrSpace]
  [allWire : AllLegal Wire]
  [allArr : ∀ A B, AllLegal (Arr A B)]
  [group : ∀ A B, AddCommGroup (Arr A B)]
  prodCore : Wire → Wire → Wire
  idCore : ∀ A, Arr A A
  compCore : ∀ {A B D}, Arr B D → Arr A B → Arr A D
  pairCore : ∀ {A B D}, Arr D A → Arr D B → Arr D (prodCore A B)
  fstCore : ∀ A B, Arr (prodCore A B) A
  sndCore : ∀ A B, Arr (prodCore A B) B
  inlCore : ∀ A B, Arr A (prodCore A B)
  inrCore : ∀ A B, Arr B (prodCore A B)
  piCore : ∀ {I : NSA.Obj.{0}}, (I → Wire) → Wire
  tupleCore : ∀ {A} {I : NSA.Obj.{0}} {W : I → Wire}, (∀ i, Arr A (W i)) → Arr A (piCore W)
  evalCore : ∀ {I : NSA.Obj.{0}} (W : I → Wire) (i : I), Arr (piCore W) (W i)
  diagCore : ∀ (I : NSA.Obj.{0}) (A : Wire), Arr A (piCore (fun _ : I => A))
  singleCore : ∀ {I : NSA.Obj.{0}} (W : I → Wire) (i : I), Arr (W i) (piCore W)
  subtotalCore : ∀ {I : NSA.Obj.{0}} (A : Wire), IPred I → Arr (piCore (fun _ : I => A)) A

namespace Knobs

instance instWireLaw (K : Knobs) : Law K.Wire K.wireSpace := K.wireLaw
instance instArrLaw (K : Knobs) (A B : K.Wire) : Law (K.Arr A B) K.arrSpace := K.arrLaw A B
instance instAllWire (K : Knobs) : AllLegal K.Wire := K.allWire
instance instAllArr (K : Knobs) (A B : K.Wire) : AllLegal (K.Arr A B) := K.allArr A B
instance instGroup (K : Knobs) (A B : K.Wire) : AddCommGroup (K.Arr A B) := K.group A B

class Ar (K : Knobs) (I : NSA.Obj.{0}) : Prop where
  size : K.ar I

def prod {K : Knobs} : K.Wire → K.Wire → K.Wire := @prodCore K
def id {K : Knobs} : ∀ A, K.Arr A A := @idCore K
def Arr.comp {K : Knobs} : ∀ {A B D}, K.Arr B D → K.Arr A B → K.Arr A D := @compCore K
def Arr.pair {K : Knobs} : ∀ {A B D}, K.Arr D A → K.Arr D B → K.Arr D (prod A B) := @pairCore K
def fst {K : Knobs} : ∀ A B, K.Arr (prod A B) A := @fstCore K
def snd {K : Knobs} : ∀ A B, K.Arr (prod A B) B := @sndCore K
def inl {K : Knobs} : ∀ A B, K.Arr A (prod A B) := @inlCore K
def inr {K : Knobs} : ∀ A B, K.Arr B (prod A B) := @inrCore K
def pi {K : Knobs} : ∀ {I : NSA.Obj.{0}}, (I → K.Wire) → K.Wire := @piCore K
def tuple {K : Knobs} : ∀ {A} {I : NSA.Obj.{0}} {W : I → K.Wire},
    (∀ i, K.Arr A (W i)) → K.Arr A (pi W) := @tupleCore K
def eval {K : Knobs} : ∀ {I : NSA.Obj.{0}} (W : I → K.Wire) (i : I),
    K.Arr (pi W) (W i) := @evalCore K
def diag {K : Knobs} : ∀ (I : NSA.Obj.{0}) (A : K.Wire),
    K.Arr A (pi (fun _ : I => A)) := @diagCore K
def single {K : Knobs} : ∀ {I : NSA.Obj.{0}} (W : I → K.Wire) (i : I),
    K.Arr (W i) (pi W) := @singleCore K
def subtotal {K : Knobs} : ∀ {I : NSA.Obj.{0}} (A : K.Wire),
    IPred I → K.Arr (pi (fun _ : I => A)) A := @subtotalCore K

def add {K : Knobs} (A : K.Wire) : K.Arr (prod A A) A := fst A A + snd A A
def sub {K : Knobs} (A : K.Wire) : K.Arr (prod A A) A := fst A A - snd A A

def block {K : Knobs} {I : NSA.Obj.{0}} {W Z : I → K.Wire}
    (f : ∀ i, K.Arr (W i) (Z i)) : K.Arr (pi W) (pi Z) :=
  tuple (fun i => Arr.comp (f i) (eval W i))

private def constIPred (I : NSA.Obj.{0}) (b : Prop) : IPred I := by
  classical
  let s := obj_single_tok I
  let j := s.choose
  let α := s.choose_spec.choose
  have hI : I.token = GermKit.g j α := s.choose_spec.choose_spec
  have hP : (IPred I).token = GermKit.g j (fun k => α k → Prop) := by
    change (NSA.Arr I (fixed Prop)).token = GermKit.g j (fun k => α k → Prop)
    rw [NSA.Arr, obj₂, NSA.Obj.token_ofToken, hI]; rfl
  exact fromPayload (IPred I) (GermKit.pay j (fun _ _ => b))
    ((GermKit.tok_pay j _).trans hP.symm)

def emptyIPred (I : NSA.Obj.{0}) : IPred I := constIPred I False
def fullIPred (I : NSA.Obj.{0}) : IPred I := constIPred I True

/-- Insert a single element `i` into an internal predicate `p` (verbatim `IPred.plus`). -/
def plusIPred {I : NSA.Obj.{0}} (i : I) (p : IPred I) : IPred I := by
  classical
  let s := obj_single_tok I
  let j := s.choose
  let α := s.choose_spec.choose
  have hI : I.token = GermKit.g j α := s.choose_spec.choose_spec
  have hP0 : (fixed Prop).token = GermKit.g j (fun _ => Prop) := by
    have h1 : (fixed Prop).token = GermKit.gc Type Prop := rfl
    rw [h1, show GermKit.gc Type Prop = germEquiv Type (std Prop) from rfl,
      ← germ_const j Prop]
    exact (germEquiv Type).apply_symm_apply _
  have hP : (IPred I).token = GermKit.g j (fun k => α k → Prop) := by
    change (NSA.Arr I (fixed Prop)).token = GermKit.g j (fun k => α k → Prop)
    rw [NSA.Arr, obj₂, NSA.Obj.token_ofToken, hI, hP0]; rfl
  let pi := GermKit.exists_pay ((tok_payload i).trans hI)
  let ri := pi.choose
  let iv := pi.choose_spec.choose
  let pp := GermKit.exists_pay ((tok_payload p).trans (hP.trans (GermKit.g_reidx ri _).symm))
  let rp := pp.choose
  let pv := pp.choose_spec.choose
  let d := GermKit.pay rp.stage (fun k a => a = iv (rp k) ∨ pv k a)
  exact fromPayload (IPred I) d
    ((GermKit.tok_pay rp.stage _).trans (by
      change GermKit.g rp.stage (fun k => α (ri (rp k)) → Prop) = (IPred I).token
      rw [GermKit.g_reidx rp (fun k => α (ri k) → Prop),
          GermKit.g_reidx ri (fun k => α k → Prop), hP]))

def codiag {K : Knobs} (I : NSA.Obj.{0}) (A : K.Wire) :
    K.Arr (pi (fun _ : I => A)) A :=
  subtotal A (fullIPred I)

/-- Coherent wire signature axioms (verbatim `HX.Knobs.Coherent`, all 15 identities). -/
class Coherent (K : Knobs) : Prop where
  fst_inl (A B : K.Wire) : Arr.comp (fst A B) (inl A B) = id A
  fst_inr (A B : K.Wire) : Arr.comp (fst A B) (inr A B) = 0
  snd_inl (A B : K.Wire) : Arr.comp (snd A B) (inl A B) = 0
  snd_inr (A B : K.Wire) : Arr.comp (snd A B) (inr A B) = id B
  sum_id (A B : K.Wire) :
    Arr.comp (inl A B) (fst A B) + Arr.comp (inr A B) (snd A B) = id (prod A B)
  fst_pair {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) :
    Arr.comp (fst A B) (Arr.pair f g) = f
  snd_pair {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) :
    Arr.comp (snd A B) (Arr.pair f g) = g
  eval_diag {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) (i : I) :
    Arr.comp (eval (fun _ : I => A) i) (diag I A) = id A
  subtotal_empty {I : NSA.Obj.{0}} [K.Ar I] {A : K.Wire} :
    subtotal (I := I) A (emptyIPred I) = 0
  subtotal_plus {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) {p : IPred I} {i : I}
      (hi : ¬ Truth (ieval p i)) :
    subtotal A (plusIPred i p) = eval (fun _ : I => A) i + subtotal A p
  eval_tuple {I : NSA.Obj.{0}} [K.Ar I] {A : K.Wire} {W : I → K.Wire}
      {f : ∀ i, K.Arr A (W i)} {i : I}
      (hW : LegalFam W) (hf : LegalFam f) :
    Arr.comp (eval W i) (tuple f) = f i
  eval_single_self {I : NSA.Obj.{0}} [K.Ar I] {W : I → K.Wire} {i : I}
      (hW : LegalFam W) :
    Arr.comp (eval W i) (single W i) = id (W i)
  eval_single_of_ne {I : NSA.Obj.{0}} [K.Ar I] {W : I → K.Wire} {i j : I}
      (h : j ≠ i) (hW : LegalFam W) :
    Arr.comp (eval W j) (single W i) = 0
  codiag_single {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) (i : I) :
    Arr.comp (codiag I A) (single (fun _ : I => A) i) = id A
  comp_codiag {I : NSA.Obj.{0}} [K.Ar I] {A B : K.Wire} (f : K.Arr A B) :
    Arr.comp f (codiag I A) =
      Arr.comp (codiag I B) (block (fun _ : I => f))

end Knobs

/-- Signature at scale `G` (verbatim `HX.Sig`). -/
structure Sig (G : Scale) extends Knobs where
  [coherent : toKnobs.Coherent]
  arity {I : NSA.Obj.{0}} : G.Small I → toKnobs.Ar I

/-! ## 3. Core `HXSys` Structure (`HX/Basic.lean`) -/

/-- Exact `OAI.NumberTheory.RankCircuits.HX` interface with all core fields intact. -/
structure HXSys (G : Scale) (kx : Sig G) where
  Pin : Obs G → kx.Wire → Type 1
  [group : ∀ s A, AddCommGroup (Pin s A)]
  Zone : kx.Wire → Type 1
  repr : ∀ {A} (s : Obs G), Zone A → AddSubgroup (Pin s A)
  length : ∀ {A}, Zone A → G.R
  act : ∀ {s A B}, kx.Arr A B → Pin s A → Pin s B
  act_add {s A B} (f : kx.Arr A B) (x y : Pin s A) :
    act f (x + y) = act f x + act f y
  act_id {s A} (x : Pin s A) :
    act (Knobs.id A) x = x
  act_comp {s A B D} (g : kx.Arr B D) (f : kx.Arr A B) (x : Pin s A) :
    act (Knobs.Arr.comp g f) x = act g (act f x)
  act_add_map {s A B} (f g : kx.Arr A B) (x : Pin s A) :
    act (f + g) x = act f x + act g x
  ext {A} (U V : Zone A) : repr ⊤ U = repr ⊤ V → U = V
  length_mono {A} (U V : Zone A) :
    repr ⊤ U ≤ repr ⊤ V → length U ≤ length V
  detect {A} (s) (U V : Zone A) :
    repr ⊤ U ≤ repr ⊤ V →
    (repr s V ≤ repr s U ↔ s.Vanish (length V - length U))
  botZone : ∀ A, Zone A
  imageZone : ∀ {A B}, Zone A → kx.Arr A B → Zone B
  cutZone : ∀ {A B}, Zone A → kx.Arr A B → Zone A
  prodZone : ∀ {A B}, Zone A → Zone B → Zone (Knobs.prod A B)
  repr_bot (A s) : repr s (botZone A) = ⊥
  repr_image {A B} (U : Zone A) (f : kx.Arr A B) {s} (y : Pin s B) :
    y ∈ repr s (imageZone U f) ↔ ∃ x ∈ repr s U, act f x = y
  repr_cut {A B} (U : Zone A) (f : kx.Arr A B) {s} (x : Pin s A) :
    x ∈ repr s (cutZone U f) ↔ x ∈ repr s U ∧ act f x = 0
  repr_prod {A B} (U : Zone A) (V : Zone B) {s} (z : Pin s (Knobs.prod A B)) :
    z ∈ repr s (prodZone U V) ↔
      act (Knobs.fst A B) z ∈ repr s U ∧ act (Knobs.snd A B) z ∈ repr s V
  rank_length {A B} (U : Zone A) (f : kx.Arr A B) :
    length (cutZone U f) + length (imageZone U f) = length U
  pinSpace : Obs G → Space.{2}
  zoneSpace : Space.{2}
  [pinLaw : ∀ s A, Law (Pin s A) (pinSpace s)]
  [zoneLaw : ∀ A, Law (Zone A) zoneSpace]
  [pinAll : ∀ s A, AllLegal (Pin s A)]
  [zoneAll : ∀ A, AllLegal (Zone A)]
  -- Legality for all operations, including selection of preimages (verbatim `HX/Basic.lean:67-87`)
  legal_zero (s) :
    ∀ {P : Probe} (A : P → kx.Wire),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      (pinSpace s).plot (fun i => Law.code (0 : Pin s (A i)))
  legal_add (s) :
    ∀ {P : Probe} (A : P → kx.Wire) (x y : ∀ i, Pin s (A i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      (pinSpace s).plot (fun i => Law.code (x i)) →
      (pinSpace s).plot (fun i => Law.code (y i)) →
      (pinSpace s).plot (fun i => Law.code (x i + y i))
  legal_act (s) :
    ∀ {P : Probe} (A B : P → kx.Wire) (f : ∀ i, kx.Arr (A i) (B i)) (x : ∀ i, Pin s (A i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      kx.wireSpace.plot (fun i => Law.code (B i)) →
      kx.arrSpace.plot (fun i => Law.code (f i)) →
      (pinSpace s).plot (fun i => Law.code (x i)) →
      (pinSpace s).plot (fun i => Law.code (act (f i) (x i)))
  legal_length :
    ∀ {P : Probe} (A : P → kx.Wire) (U : ∀ i, Zone (A i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      zoneSpace.plot (fun i => Law.code (U i)) →
      scaleRSpace.plot (fun i => Law.code (length (U i)))
  legal_botZone :
    ∀ {P : Probe} (A : P → kx.Wire),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      zoneSpace.plot (fun i => Law.code (botZone (A i)))
  legal_imageZone :
    ∀ {P : Probe} (A B : P → kx.Wire) (U : ∀ i, Zone (A i)) (f : ∀ i, kx.Arr (A i) (B i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      kx.wireSpace.plot (fun i => Law.code (B i)) →
      zoneSpace.plot (fun i => Law.code (U i)) →
      kx.arrSpace.plot (fun i => Law.code (f i)) →
      zoneSpace.plot (fun i => Law.code (imageZone (U i) (f i)))
  legal_cutZone :
    ∀ {P : Probe} (A B : P → kx.Wire) (U : ∀ i, Zone (A i)) (f : ∀ i, kx.Arr (A i) (B i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      kx.wireSpace.plot (fun i => Law.code (B i)) →
      zoneSpace.plot (fun i => Law.code (U i)) →
      kx.arrSpace.plot (fun i => Law.code (f i)) →
      zoneSpace.plot (fun i => Law.code (cutZone (U i) (f i)))
  legal_prodZone :
    ∀ {P : Probe} (A B : P → kx.Wire) (U : ∀ i, Zone (A i)) (V : ∀ i, Zone (B i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      kx.wireSpace.plot (fun i => Law.code (B i)) →
      zoneSpace.plot (fun i => Law.code (U i)) →
      zoneSpace.plot (fun i => Law.code (V i)) →
      zoneSpace.plot (fun i => Law.code (prodZone (U i) (V i)))
  lift_image {s} {I : Probe} {A B : I → kx.Wire} {U : ∀ i, Zone (A i)}
      {f : ∀ i, kx.Arr (A i) (B i)} {y : ∀ i, Pin s (B i)} :
    LegalFam A → LegalFam B → LegalFam U → LegalFam f → LegalFam y →
    (∀ i, y i ∈ repr s (imageZone (U i) (f i))) →
    ∃ x : ∀ i, Pin s (A i), LegalFam x ∧ ∀ i, x i ∈ repr s (U i) ∧ act (f i) (x i) = y i
  tuple : ∀ {s : Obs G} {I : NSA.Obj.{0}}, s.q.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Pin s (A i)) → Pin s (Knobs.pi A)
  piZone : ∀ {I : NSA.Obj.{0}}, G.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Zone (A i)) → Zone (Knobs.pi A)
  legal_tuple (s) :
    ∀ {P : Probe} (I : P → NSA.Obj.{0}) (hs : ∀ i, s.q.Small (I i))
      (A : ∀ i, I i → kx.Wire) (x : ∀ i k, Pin s (A i k)),
      (∀ i, LegalFam (A i)) → (∀ i, LegalFam (x i)) →
      (pinSpace s).plot (fun i => Law.code (tuple (hs i) (x i)))
  legal_piZone :
    ∀ {P : Probe} (I : P → NSA.Obj.{0}) (hG : ∀ i, G.Small (I i))
      (A : ∀ i, I i → kx.Wire) (U : ∀ i k, Zone (A i k)),
      (∀ i, LegalFam (A i)) → (∀ i, LegalFam (U i)) →
      zoneSpace.plot (fun i => Law.code (piZone (hG i) (U i)))
  tuple_eval {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) {A : I → kx.Wire}
    {x : ∀ i, Pin s (A i)} (i : I) :
    act (Knobs.eval A i) (tuple hs x) = x i
  tuple_ext {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) {A : I → kx.Wire}
    (x y : Pin s (Knobs.pi A)) :
    (∀ i, act (Knobs.eval A i) x = act (Knobs.eval A i) y) → x = y
  repr_pi {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) (hG : G.Small I) {A : I → kx.Wire}
    {U : ∀ i, Zone (A i)} (x : Pin s (Knobs.pi A)) :
    x ∈ repr s (piZone hG U) ↔ ∀ i, act (Knobs.eval A i) x ∈ repr s (U i)
  rplot : ∀ {I : NSA.Obj.{0}} {A : I → kx.Wire}, (∀ i, Zone (A i)) → Prop := fun _ => True

instance instGroupHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (s : Obs G) (A : kx.Wire) :
    AddCommGroup (C.Pin s A) := C.group s A
instance instPinLawHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (s : Obs G) (A : kx.Wire) :
    Law (C.Pin s A) (C.pinSpace s) := C.pinLaw s A
instance instZoneLawHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (A : kx.Wire) :
    Law (C.Zone A) C.zoneSpace := C.zoneLaw A
instance instPinAllHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (s : Obs G) (A : kx.Wire) :
    AllLegal (C.Pin s A) := C.pinAll s A
instance instZoneAllHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (A : kx.Wire) :
    AllLegal (C.Zone A) := C.zoneAll A

namespace HXSys

variable {G : Scale} {kx : Sig G} (C : HXSys G kx)

instance zonePartialOrder (A : kx.Wire) : PartialOrder (C.Zone A) where
  le U V := ∀ s : Obs G, C.repr s U ≤ C.repr s V
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 s := (h1 s).trans (h2 s)
  le_antisymm U V h1 h2 := C.ext U V (le_antisymm (h1 ⊤) (h2 ⊤))

theorem act_zero_map {s : Obs G} {A B : kx.Wire} (x : C.Pin s A) :
    C.act (0 : kx.Arr A B) x = 0 := by
  have h := C.act_add_map (0 : kx.Arr A B) 0 x
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act (0 : kx.Arr A B) x) h
  simpa [sub_self] using this.symm

theorem act_neg_map {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act (-f) x = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add_map, neg_add_cancel, C.act_zero_map])

theorem act_sub_map {s : Obs G} {A B : kx.Wire} (f g : kx.Arr A B) (x : C.Pin s A) :
    C.act (f - g) x = C.act f x - C.act g x := by
  rw [sub_eq_add_neg, C.act_add_map, C.act_neg_map, sub_eq_add_neg]

theorem act_zero {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) :
    C.act f (0 : C.Pin s A) = 0 := by
  have h := C.act_add (s := s) f 0 0
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act f (0 : C.Pin s A)) h
  simpa [sub_self] using this.symm

theorem act_neg {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act f (-x) = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add, neg_add_cancel, C.act_zero])

theorem act_sub {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x y : C.Pin s A) :
    C.act f (x - y) = C.act f x - C.act f y := by
  rw [sub_eq_add_neg, C.act_add, C.act_neg, sub_eq_add_neg]

def pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.Pin s (Knobs.prod A B) :=
  C.act (Knobs.inl A B) x + C.act (Knobs.inr A B) y

theorem fst_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.fst A B) (C.pairPin x y) = x := by
  simp [pairPin, C.act_add, ← C.act_comp, kx.coherent.fst_inl, kx.coherent.fst_inr,
    C.act_id, C.act_zero_map]

theorem snd_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.snd A B) (C.pairPin x y) = y := by
  simp [pairPin, C.act_add, ← C.act_comp, kx.coherent.snd_inl, kx.coherent.snd_inr,
    C.act_id, C.act_zero_map]

theorem pairPin_fst_snd {A B : kx.Wire} {s : Obs G} (z : C.Pin s (Knobs.prod A B)) :
    C.pairPin (C.act (Knobs.fst A B) z) (C.act (Knobs.snd A B) z) = z := by
  have hact := congrFun (congrArg (fun m => C.act (s := s) m) (kx.coherent.sum_id A B)) z
  rw [C.act_add_map, C.act_comp, C.act_comp, C.act_id] at hact
  exact hact

/-- Exact zone intersection `U ⊓ V` (verbatim `HX.Zone.inf`). -/
def zoneInf {A : kx.Wire} (U V : C.Zone A) : C.Zone A :=
  C.imageZone (C.cutZone (C.prodZone U V) (Knobs.sub A)) (Knobs.fst A A)

/-- Exact zone sum `U ⊔ V` (verbatim `HX.Zone.sup`). -/
def zoneSup {A : kx.Wire} (U V : C.Zone A) : C.Zone A :=
  C.imageZone (C.prodZone U V) (Knobs.add A)

theorem repr_zoneInf {A : kx.Wire} (U V : C.Zone A) (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneInf U V) ↔ x ∈ C.repr s U ∧ x ∈ C.repr s V := by
  rw [zoneInf, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_cut, C.repr_prod] at hz
    have heq : C.act (Knobs.fst A A) z = C.act (Knobs.snd A A) z := by
      have hsub := hz.2; rw [Knobs.sub, C.act_sub_map] at hsub
      exact sub_eq_zero.mp hsub
    exact ⟨hz.1.1, heq ▸ hz.1.2⟩
  · rintro ⟨hxU, hxV⟩
    refine ⟨C.pairPin x x, ?_, C.fst_pairPin x x⟩
    rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, Knobs.sub,
      C.act_sub_map, C.fst_pairPin, C.snd_pairPin, sub_self]
    exact ⟨⟨hxU, hxV⟩, rfl⟩

theorem repr_zoneSup {A : kx.Wire} (U V : C.Zone A) (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneSup U V) ↔ ∃ u ∈ C.repr s U, ∃ v ∈ C.repr s V, u + v = x := by
  rw [zoneSup, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_prod] at hz
    exact ⟨_, hz.1, _, hz.2, by rw [Knobs.add, C.act_add_map]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨C.pairPin u v, (C.repr_prod U V _).mpr ⟨by simpa [C.fst_pairPin] using hu,
      by simpa [C.snd_pairPin] using hv⟩,
      by rw [Knobs.add, C.act_add_map, C.fst_pairPin, C.snd_pairPin]⟩

theorem zoneInf_le_left {A : kx.Wire} (U V : C.Zone A) : C.zoneInf U V ≤ U :=
  fun s _ hx => ((C.repr_zoneInf U V s _).mp hx).1

theorem le_zoneInf {A : kx.Wire} {W U V : C.Zone A} (h1 : W ≤ U) (h2 : W ≤ V) :
    W ≤ C.zoneInf U V :=
  fun s _ hx => (C.repr_zoneInf U V s _).mpr ⟨h1 s hx, h2 s hx⟩

theorem le_zoneSup_left {A : kx.Wire} (U V : C.Zone A) : U ≤ C.zoneSup U V :=
  fun s x hx => (C.repr_zoneSup U V s x).mpr ⟨x, hx, 0, (C.repr s V).zero_mem, add_zero x⟩

theorem le_zoneSup_right {A : kx.Wire} (U V : C.Zone A) : V ≤ C.zoneSup U V :=
  fun s x hx => (C.repr_zoneSup U V s x).mpr ⟨0, (C.repr s U).zero_mem, x, hx, zero_add x⟩

theorem zoneSup_le {A : kx.Wire} {U V W : C.Zone A} (h1 : U ≤ W) (h2 : V ≤ W) :
    C.zoneSup U V ≤ W := by
  intro s _ hx
  obtain ⟨u, hu, v, hv, rfl⟩ := (C.repr_zoneSup U V s _).mp hx
  exact (C.repr s W).add_mem (h1 s hu) (h2 s hv)

/-- Fundamental objects: bounded subquotients (verbatim `HX.Obj`). -/
structure Obj where
  wire : kx.Wire
  num : C.Zone wire
  den : C.Zone wire
  le : den ≤ num

namespace Obj

variable {C}

/-- Elements at observation precision `s` (verbatim `HX.Obj.El`). -/
def El (X : C.Obj) (s : Obs G) : Type 1 :=
  (C.repr s X.num) ⧸ (C.repr s X.den).addSubgroupOf (C.repr s X.num)

instance instAddCommGroupEl (X : C.Obj) (s : Obs G) : AddCommGroup (X.El s) :=
  inferInstanceAs (AddCommGroup ((C.repr s X.num) ⧸
    (C.repr s X.den).addSubgroupOf (C.repr s X.num)))

def view (X : C.Obj) {s : Obs G} (p : C.Pin s X.wire) (h : p ∈ C.repr s X.num) : X.El s :=
  QuotientAddGroup.mk (⟨p, h⟩ : C.repr s X.num)

theorem view_eq_iff {X : C.Obj} {s : Obs G} {p q : C.Pin s X.wire}
    {hp : p ∈ C.repr s X.num} {hq : q ∈ C.repr s X.num} :
    X.view p hp = X.view q hq ↔ p - q ∈ C.repr s X.den := by
  change (QuotientAddGroup.mk ⟨p, hp⟩ : X.El s) = QuotientAddGroup.mk ⟨q, hq⟩ ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact Iff.rfl

theorem view_eq_zero_iff {X : C.Obj} {s : Obs G} {p : C.Pin s X.wire}
    {hp : p ∈ C.repr s X.num} :
    X.view p hp = 0 ↔ p ∈ C.repr s X.den := by
  have h0 : (0 : X.El s) = X.view 0 (C.repr s X.num).zero_mem := rfl
  rw [h0, view_eq_iff, sub_zero]

/-- Subspaces: zones between denominator and numerator (verbatim `HX.Obj.Sub`). -/
structure Sub (X : C.Obj) where
  zone : C.Zone X.wire
  lo : X.den ≤ zone
  hi : zone ≤ X.num

namespace Sub

def contains {X : C.Obj} {s : Obs G} (U : X.Sub) (x : X.El s) : Prop :=
  ∃ p, ∃ h : p ∈ C.repr s U.zone, x = X.view p (U.hi s h)

instance {X : C.Obj} : PartialOrder X.Sub where
  le U V := ∀ ⦃s : Obs G⦄ ⦃x : X.El s⦄, U.contains x → V.contains x
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 _ _ hx := h2 (h1 hx)
  le_antisymm U V h1 h2 := by
    have hz : U.zone = V.zone := C.ext U.zone V.zone (by
      ext p; constructor
      · intro hp
        obtain ⟨q, hq, he⟩ := h1 (⟨p, hp, rfl⟩ : U.contains (X.view p (U.hi ⊤ hp)))
        simpa using (C.repr ⊤ V.zone).add_mem (V.lo ⊤ (view_eq_iff.mp he)) hq
      · intro hp
        obtain ⟨q, hq, he⟩ := h2 (⟨p, hp, rfl⟩ : V.contains (X.view p (V.hi ⊤ hp)))
        simpa using (C.repr ⊤ U.zone).add_mem (U.lo ⊤ (view_eq_iff.mp he)) hq)
    cases U; cases V; cases hz; rfl

instance {X : C.Obj} : Bot X.Sub := ⟨⟨X.den, le_rfl, X.le⟩⟩
instance {X : C.Obj} : Top X.Sub := ⟨⟨X.num, X.le, le_rfl⟩⟩

def inf {X : C.Obj} (U V : X.Sub) : X.Sub :=
  ⟨C.zoneInf U.zone V.zone, C.le_zoneInf U.lo V.lo, (C.zoneInf_le_left _ _).trans U.hi⟩

def sup {X : C.Obj} (U V : X.Sub) : X.Sub :=
  ⟨C.zoneSup U.zone V.zone, U.lo.trans (C.le_zoneSup_left _ _), C.zoneSup_le U.hi V.hi⟩

def dim {X : C.Obj} (U : X.Sub) : G.R := C.length U.zone - C.length X.den
def leak {X : C.Obj} (U V : X.Sub) : G.R := U.dim - (inf U V).dim
def delta {X : C.Obj} (U V : X.Sub) : G.R := leak U V + leak V U

end Sub

def dim (X : C.Obj) : G.R := (⊤ : X.Sub).dim

/-- Product object (verbatim `HX.Obj.prod`). -/
abbrev prod (X Y : C.Obj) : C.Obj where
  wire := Knobs.prod X.wire Y.wire
  num := C.prodZone X.num Y.num
  den := C.prodZone X.den Y.den
  le s z hz := by
    rw [C.repr_prod] at hz ⊢
    exact ⟨X.le s hz.1, Y.le s hz.2⟩

/-- Product of subspaces (verbatim `HX.Obj.Sub.prod`). -/
def Sub.prod {X Y : C.Obj} (U : X.Sub) (V : Y.Sub) : (Obj.prod X Y).Sub where
  zone := C.prodZone U.zone V.zone
  lo s z hz := by
    change z ∈ C.repr s (C.prodZone X.den Y.den) at hz
    rw [C.repr_prod] at hz ⊢
    exact ⟨U.lo s hz.1, V.lo s hz.2⟩
  hi s z hz := by
    change z ∈ C.repr s (C.prodZone X.num Y.num)
    rw [C.repr_prod] at hz ⊢
    exact ⟨U.hi s hz.1, V.hi s hz.2⟩

/-- Projections from a product element. -/
def pairFst {X Y : C.Obj} {s : Obs G} (z : (Obj.prod X Y).El s) : X.El s :=
  QuotientAddGroup.lift _
    { toFun := fun p => X.view (C.act (Knobs.fst X.wire Y.wire) p.1)
        ((C.repr_prod X.num Y.num p.1).mp p.2).1
      map_zero' := by
        change X.view (C.act (Knobs.fst X.wire Y.wire) 0) _ = 0
        rw [view_eq_zero_iff, C.act_zero]
        exact (C.repr s X.den).zero_mem
      map_add' := fun a b => by
        change X.view (C.act (Knobs.fst X.wire Y.wire) (a.1 + b.1)) _ =
          X.view (C.act (Knobs.fst X.wire Y.wire) a.1 + C.act (Knobs.fst X.wire Y.wire) b.1) _
        rw [view_eq_iff, C.act_add, sub_self]
        exact (C.repr s X.den).zero_mem }
    (fun p hp => by
      change X.view (C.act (Knobs.fst X.wire Y.wire) p.1) _ = 0
      rw [view_eq_zero_iff]
      exact ((C.repr_prod X.den Y.den p.1).mp hp).1) z

def pairSnd {X Y : C.Obj} {s : Obs G} (z : (Obj.prod X Y).El s) : Y.El s :=
  QuotientAddGroup.lift _
    { toFun := fun p => Y.view (C.act (Knobs.snd X.wire Y.wire) p.1)
        ((C.repr_prod X.num Y.num p.1).mp p.2).2
      map_zero' := by
        change Y.view (C.act (Knobs.snd X.wire Y.wire) 0) _ = 0
        rw [view_eq_zero_iff, C.act_zero]
        exact (C.repr s Y.den).zero_mem
      map_add' := fun a b => by
        change Y.view (C.act (Knobs.snd X.wire Y.wire) (a.1 + b.1)) _ =
          Y.view (C.act (Knobs.snd X.wire Y.wire) a.1 + C.act (Knobs.snd X.wire Y.wire) b.1) _
        rw [view_eq_iff, C.act_add, sub_self]
        exact (C.repr s Y.den).zero_mem }
    (fun p hp => by
      change Y.view (C.act (Knobs.snd X.wire Y.wire) p.1) _ = 0
      rw [view_eq_zero_iff]
      exact ((C.repr_prod X.den Y.den p.1).mp hp).2) z

/-- Pair element constructor on `Obj.prod`. -/
def pairEl {X Y : C.Obj} {s : Obs G} (x : X.El s) (y : Y.El s) : (Obj.prod X Y).El s :=
  Quotient.lift₂
    (fun (a : C.repr s X.num) (b : C.repr s Y.num) =>
      (Obj.prod X Y).view (C.pairPin a.1 b.1)
        ((C.repr_prod X.num Y.num _).mpr ⟨by simp [C.fst_pairPin],
          by simp [C.snd_pairPin]⟩))
    (fun a1 b1 a2 b2 ha hb => by
      have ha' : a1.1 - a2.1 ∈ C.repr s X.den := view_eq_iff.mp (Quotient.sound ha)
      have hb' : b1.1 - b2.1 ∈ C.repr s Y.den := view_eq_iff.mp (Quotient.sound hb)
      rw [view_eq_iff, C.repr_prod, C.act_sub, C.act_sub,
          C.fst_pairPin, C.fst_pairPin, C.snd_pairPin, C.snd_pairPin]
      exact ⟨ha', hb'⟩) x y

/-- Morphisms as additive families with their graph subspace (equivalent to verbatim `HX.Hom`). -/
structure Hom (X Y : C.Obj) where
  fn : ∀ {s : Obs G}, X.El s →+ Y.El s
  graph : (Obj.prod X Y).Sub
  mem_graph : ∀ {s : Obs G} (z : (Obj.prod X Y).El s),
    graph.contains z ↔ fn (pairFst z) = pairSnd z

instance {X Y : C.Obj} : CoeFun (Hom X Y) (fun _ => ∀ {s : Obs G}, X.El s → Y.El s) :=
  ⟨fun f {_} x => f.fn x⟩

namespace Hom

/-- Image subspace `f.image U` (genuine via `C.imageZone`/`C.zoneInf`). -/
def image {X Y : C.Obj} (f : Hom X Y) (U : X.Sub) : Y.Sub where
  zone := C.zoneSup
    (C.imageZone (C.zoneInf f.graph.zone (C.prodZone U.zone Y.num)) (Knobs.snd X.wire Y.wire))
    Y.den
  lo := C.le_zoneSup_right _ _
  hi := C.zoneSup_le (fun s y hy => by
    obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ y).mp hy
    have hz' := ((C.repr_zoneInf _ _ s z).mp hz).2
    exact ((C.repr_prod U.zone Y.num z).mp hz').2) Y.le

/-- Preimage subspace `f.preimage V` (genuine via `C.imageZone`/`C.zoneInf`). -/
def preimage {X Y : C.Obj} (f : Hom X Y) (V : Y.Sub) : X.Sub where
  zone := C.zoneSup
    (C.imageZone (C.zoneInf f.graph.zone (C.prodZone X.num V.zone)) (Knobs.fst X.wire Y.wire))
    X.den
  lo := C.le_zoneSup_right _ _
  hi := C.zoneSup_le (fun s x hx => by
    obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ x).mp hx
    have hz' := ((C.repr_zoneInf _ _ s z).mp hz).2
    exact ((C.repr_prod X.num V.zone z).mp hz').1) X.le

def range {X Y : C.Obj} (f : Hom X Y) : Y.Sub := f.image ⊤
def ker {X Y : C.Obj} (f : Hom X Y) : X.Sub := f.preimage ⊥
def stop {X Y : C.Obj} (f : Hom X Y) (U : X.Sub) (V : Y.Sub) : X.Sub := U.inf (f.preimage V)
def pass {X Y : C.Obj} (f : Hom X Y) (U : X.Sub) (V : Y.Sub) : Y.Sub := (f.image U).sup V
def graphOver {X Y : C.Obj} (f : Hom X Y) (U : X.Sub) : (Obj.prod X Y).Sub :=
  f.graph.inf (Sub.prod U ⊤)

/-- Canonical `Hom` builder from an additive family whose graph is a zone. -/
def mkOfZone {X Y : C.Obj} (fn : ∀ {s : Obs G}, X.El s →+ Y.El s)
    (g : (Obj.prod X Y).Sub)
    (hm : ∀ {s : Obs G} (z : (Obj.prod X Y).El s), g.contains z ↔ fn (pairFst z) = pairSnd z) :
    Hom X Y := ⟨fn, g, hm⟩

/-- Realize the graph zone of a family `fn` given an `HX` zone whose `repr s` is the graph. -/
private theorem exists_graph_of_rep {X Y : C.Obj} (fn : ∀ {s : Obs G}, X.El s →+ Y.El s)
    (g : (Obj.prod X Y).Sub)
    (hrep : ∀ {s : Obs G} (z : (Obj.prod X Y).El s), g.contains z ↔ fn (pairFst z) = pairSnd z) :
    ∃ h : Hom X Y, ∀ {s} (x : X.El s), h x = fn x :=
  ⟨⟨fn, g, hrep⟩, fun _ => rfl⟩

/-- Identity morphism (verbatim `HX.Hom.id`). -/
def id (X : C.Obj) : Hom X X where
  fn := AddMonoidHom.id _
  graph := ⟨C.zoneSup (C.cutZone (C.prodZone X.num X.num) (Knobs.sub X.wire))
    (C.prodZone X.den X.den), C.le_zoneSup_right _ _,
    C.zoneSup_le (fun s z hz => ((C.repr_cut _ _ z).mp hz).1) (Obj.prod X X).le⟩
  mem_graph := fun {s} z => QuotientAddGroup.induction_on z fun p => by
    have hp := (C.repr_prod X.num X.num p.1).mp p.2
    constructor
    · rintro ⟨q, hq, he⟩
      have hd : p.1 - q ∈ C.repr s (C.prodZone X.den X.den) := view_eq_iff.mp he
      obtain ⟨u, hu, v, hv, rfl⟩ := (C.repr_zoneSup _ _ s q).mp hq
      rw [C.repr_cut] at hu; rw [C.repr_prod] at hv hd
      have hu0 : C.act (Knobs.fst X.wire X.wire) u - C.act (Knobs.snd X.wire X.wire) u = 0 := by
        simpa [Knobs.sub, C.act_sub_map] using hu.2
      change X.view _ _ = X.view _ _; rw [view_eq_iff]
      have hsub : C.act (Knobs.fst X.wire X.wire) p.1 - C.act (Knobs.snd X.wire X.wire) p.1 =
          (C.act (Knobs.fst X.wire X.wire) (p.1 - (u + v)) -
            C.act (Knobs.snd X.wire X.wire) (p.1 - (u + v))) +
          (C.act (Knobs.fst X.wire X.wire) u - C.act (Knobs.snd X.wire X.wire) u) +
          (C.act (Knobs.fst X.wire X.wire) v - C.act (Knobs.snd X.wire X.wire) v) := by
        simp [C.act_sub, C.act_add]; abel
      rw [hsub, hu0, add_zero]
      exact (C.repr s X.den).add_mem ((C.repr s X.den).sub_mem hd.1 hd.2)
        ((C.repr s X.den).sub_mem hv.1 hv.2)
    · intro h
      have hd : C.act (Knobs.fst X.wire X.wire) p.1 -
          C.act (Knobs.snd X.wire X.wire) p.1 ∈ C.repr s X.den := view_eq_iff.mp h
      let u := C.pairPin (C.act (Knobs.fst X.wire X.wire) p.1) (C.act (Knobs.fst X.wire X.wire) p.1)
      let v := p.1 - u
      refine ⟨p.1, (C.repr_zoneSup _ _ s p.1).mpr ⟨u, ?_, v, ?_, add_sub_cancel u p.1⟩, rfl⟩
      · rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, Knobs.sub,
          C.act_sub_map, C.fst_pairPin, C.snd_pairPin, sub_self]
        exact ⟨⟨hp.1, hp.1⟩, rfl⟩
      · rw [C.repr_prod, C.act_sub, C.act_sub, C.fst_pairPin, C.snd_pairPin, sub_self]
        exact ⟨(C.repr s X.den).zero_mem, by simpa [neg_sub] using (C.repr s X.den).neg_mem hd⟩

/-- Zero morphism `0 : Hom X Y`. -/
def zero (X Y : C.Obj) : Hom X Y where
  fn := 0
  graph := ⟨C.prodZone X.num Y.den,
    fun s _ hz => by
      change _ ∈ C.repr s (C.prodZone X.den Y.den) at hz
      rw [C.repr_prod] at hz ⊢; exact ⟨X.le s hz.1, hz.2⟩,
    fun s _ hz => by
      change _ ∈ C.repr s (C.prodZone X.num Y.num)
      rw [C.repr_prod] at hz ⊢; exact ⟨hz.1, Y.le s hz.2⟩⟩
  mem_graph := fun {s} z => QuotientAddGroup.induction_on z fun p => by
    constructor
    · rintro ⟨q, hq, he⟩
      have hd := (C.repr_prod X.den Y.den (p.1 - q)).mp (view_eq_iff.mp he)
      have hq' := (C.repr_prod X.num Y.den q).mp hq
      change (0 : Y.El s) = Y.view _ _; rw [eq_comm, view_eq_zero_iff]
      have hsum : C.act (Knobs.snd X.wire Y.wire) (p.1 - q) + C.act (Knobs.snd X.wire Y.wire) q ∈
          C.repr s Y.den := (C.repr s Y.den).add_mem hd.2 hq'.2
      simpa [← C.act_add, sub_add_cancel] using hsum
    · intro h
      have hp := (C.repr_prod X.num Y.num p.1).mp p.2
      exact ⟨p.1, (C.repr_prod X.num Y.den p.1).mpr ⟨hp.1, view_eq_zero_iff.mp h.symm⟩, rfl⟩

/-- `Hom` instance operations (`0`, `+`, `-`, `comp`, `fst`, `snd`, `inl`, `inr`). -/
structure HomOps (C : HXSys G kx) : Prop where
  has_comp {X Y Z : C.Obj} (g : Hom Y Z) (f : Hom X Y) :
    ∃ h : Hom X Z, ∀ {s} (x : X.El s), h x = g (f x)
  has_add {X Y : C.Obj} (f g : Hom X Y) :
    ∃ h : Hom X Y, ∀ {s} (x : X.El s), h x = f x + g x
  has_neg {X Y : C.Obj} (f : Hom X Y) :
    ∃ h : Hom X Y, ∀ {s} (x : X.El s), h x = -f x
  has_fst (X Y : C.Obj) :
    ∃ h : Hom (Obj.prod X Y) X, ∀ {s} (z : (Obj.prod X Y).El s), h z = pairFst z
  has_snd (X Y : C.Obj) :
    ∃ h : Hom (Obj.prod X Y) Y, ∀ {s} (z : (Obj.prod X Y).El s), h z = pairSnd z
  has_inl (X Y : C.Obj) :
    ∃ h : Hom X (Obj.prod X Y), ∀ {s} (x : X.El s), h x = pairEl x 0
  has_inr (X Y : C.Obj) :
    ∃ h : Hom Y (Obj.prod X Y), ∀ {s} (y : Y.El s), h y = pairEl 0 y

end Hom
end Obj

/-! ## 4. Rolling Action & Free Bars (`HX/{Roll,Bar}.lean`) -/

/-- Rolling action on an `HXSys` system (verbatim `HX.Rolls`). -/
class Rolls {G : Scale} {kx : Sig G} (C : HXSys G kx) where
  run : ∀ {s A}, C.Pin s A → G.R → C.Pin s A
  push : ∀ {A}, C.Zone A → G.R → C.Zone A
  pull : ∀ {A}, C.Zone A → G.R → C.Zone A → C.Zone A
  run_nonpos {s A} (x : C.Pin s A) (t) : t ≤ 0 → run x t = x
  run_run {s A} (x : C.Pin s A) (t u) : 0 ≤ t → 0 ≤ u → run (run x t) u = run x (t + u)
  run_add {s A} (x y : C.Pin s A) (t) : run (x + y) t = run x t + run y t
  act_run {s A B} (f : kx.Arr A B) (x : C.Pin s A) (t) :
    C.act f (run x t) = run (C.act f x) t
  run_mem {s A} (x : C.Pin s A) (t) (U : C.Zone A) :
    x ∈ C.repr s U → run x t ∈ C.repr s U
  mem_push {s A} (x : C.Pin s A) (t) (U : C.Zone A) :
    x ∈ C.repr s (push U t) ↔ ∃ y ∈ C.repr s U, run y t = x
  mem_pull {s A} (x : C.Pin s A) (t) (U V : C.Zone A) :
    x ∈ C.repr s (pull U t V) ↔ x ∈ C.repr s U ∧ run x t ∈ C.repr s V
  /-- Verbatim `HX/Roll.lean:44-45`: `(pull U t V).dim = U.dim - (push U t).leak V`. -/
  dim_pull {A} (t) (U V : C.Zone A) :
    C.length (pull U t V) = C.length U - (C.length (push U t) - C.length (C.zoneInf (push U t) V))
  legal_run (s : Obs G) (t : G.R) :
    ∀ {P : Probe} (A : P → kx.Wire) (x : ∀ i, C.Pin s (A i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      (C.pinSpace s).plot (fun i => Law.code (x i)) →
      (C.pinSpace s).plot (fun i => Law.code (run (x i) t))
  legal_push :
    ∀ {P : Probe} (A : P → kx.Wire) (U : ∀ i, C.Zone (A i)) (t : P → G.R),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      C.zoneSpace.plot (fun i => Law.code (U i)) →
      scaleRSpace.plot (fun i => Law.code (t i)) →
      C.zoneSpace.plot (fun i => Law.code (push (U i) (t i)))
  legal_pull :
    ∀ {P : Probe} (A : P → kx.Wire) (U V : ∀ i, C.Zone (A i)) (t : P → G.R),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      C.zoneSpace.plot (fun i => Law.code (U i)) →
      C.zoneSpace.plot (fun i => Law.code (V i)) →
      scaleRSpace.plot (fun i => Law.code (t i)) →
      C.zoneSpace.plot (fun i => Law.code (pull (U i) (t i) (V i)))

/-- Genuine rolled subspace `(U.zone.roll t ⊔ X.den)` (verbatim `HX.Obj.Sub.roll`). -/
def Obj.Sub.roll {G : Scale} {kx : Sig G} {C : HXSys G kx} [Rolls C]
    {X : C.Obj} (U : X.Sub) (t : G.R) : X.Sub where
  zone := C.zoneSup (Rolls.push U.zone t) X.den
  lo := C.le_zoneSup_right _ _
  hi := C.zoneSup_le (fun s x hx => by
    obtain ⟨y, hy, rfl⟩ := (Rolls.mem_push x t U.zone).mp hx
    exact Rolls.run_mem y t X.num (U.hi s hy)) X.le

def Obj.rollIm {G : Scale} {kx : Sig G} {C : HXSys G kx} [Rolls C]
    (X : C.Obj) (t : G.R) : X.Sub :=
  Obj.Sub.roll (⊤ : X.Sub) t

/-- Free rolling bar of length `B` and density `m` (verbatim `HX.Obj.Sub.Free`). -/
structure Obj.Sub.Free {G : Scale} {kx : Sig G} {C : HXSys G kx} [Rolls C]
    {X : C.Obj} (U : X.Sub) (B m : G.R) : Prop where
  nonneg : 0 ≤ B
  dim_roll (t : G.R) : (U.roll t).dim = max (B - max t 0) 0 * m

abbrev Obj.Free {G : Scale} {kx : Sig G} {C : HXSys G kx} [Rolls C]
    (X : C.Obj) (B m : G.R) : Prop := (⊤ : X.Sub).Free B m

/-! ## 5. Wealth, FullStock, and Compactness (`Rich/Wealth.lean`, `HX/Compact.lean`) -/

/-- Validation of the large-domain rich family field of `HXSys` (verbatim `Rich/Wealth.lean:19-48`). -/
class Wealth {G : Scale} {κ : Sig G} (C : HXSys G κ) : Prop where
  pull {I J : NSA.Obj.{0}} {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} (f : J → I) :
    Petit a → C.rplot x → IsInternal f → C.rplot (fun j => x (f j))
  split {I : NSA.Obj.{0}} {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} (p : IPred I)
    (J1 J2 : NSA.Obj.{0}) (u1 : J1 → I) (u2 : J2 → I)
    (h1 : IsInternal u1) (h2 : IsInternal u2)
    (hs : ∀ i : I, (∃ j, u1 j = i) ∨ (∃ j, u2 j = i))
    (hp1 : ∀ j, Truth (ieval p (u1 j))) (hp2 : ∀ j, ¬ Truth (ieval p (u2 j))) :
    Petit a →
    C.rplot (fun j => x (u1 j)) → C.rplot (fun j => x (u2 j)) → C.rplot x
  probe {P : Probe} {a : P → κ.Wire} {x : ∀ i, C.Zone (a i)} :
    LegalFam a → (C.rplot x ↔ LegalFam x)
  length {I : NSA.Obj.{0}} {P : Probe} {a : P → κ.Wire}
      (g : I → P) {x : ∀ i, C.Zone (a (g i))} :
    IsInternal g → LegalFam a → C.rplot x → TwoWay (fun i => C.length (x i))
  prod {I : NSA.Obj.{0}} {P : Probe} {a b : P → κ.Wire} (g : I → P)
      {x : ∀ i, C.Zone (a (g i))} {y : ∀ i, C.Zone (b (g i))} :
    IsInternal g → LegalFam a → LegalFam b → C.rplot x → C.rplot y →
    C.rplot (fun i => C.prodZone (x i) (y i))
  imageKer {I : NSA.Obj.{0}} {P : Probe} {a b : P → κ.Wire} (g : I → P)
      (f : ∀ p, κ.Arr (a p) (b p)) {x : ∀ i, C.Zone (a (g i))} :
    IsInternal g → LegalFam a → LegalFam b → LegalFam f → C.rplot x →
    C.rplot (fun i => C.imageZone (x i) (f (g i))) ∧
    C.rplot (fun i => C.cutZone (x i) (f (g i)))
  pi {I : NSA.Obj.{0}} {P : Probe}
      {D : P → NSA.Obj.{0}} (hD : ∀ p, G.Small (D p)) {a : ∀ p, D p → κ.Wire}
      (g : I → P) (x : ∀ i k, C.Zone (a (g i) k)) :
    IsInternal g → (∀ p, LegalFam (a p)) →
    (∀ {J : NSA.Obj.{0}} (u : J → I), IsInternal u →
       ∀ (k : ∀ j, D (g (u j))), Boxed k →
       C.rplot (fun j => x (u j) (k j))) →
    C.rplot (fun i => C.piZone (hD (g i)) (x i))

/-- Rich zone predicate (verbatim `Rich/Wealth.lean:66`: `Richly x ↔ Petit a ∧ C.rplot x`). -/
structure RichZone {G : Scale} {κ : Sig G} (C : HXSys G κ) {I : NSA.Obj.{0}}
    {a : I → κ.Wire} (x : ∀ i, C.Zone (a i)) : Prop where
  petit : Petit a
  plot : C.rplot x

/-- Rich subspace predicate (verbatim `Rich/Wealth.lean:73`: `Richly x ↔ Richly (zone ∘ x)`). -/
abbrev RichSub {G : Scale} {κ : Sig G} (C : HXSys G κ) {I : NSA.Obj.{0}}
    {X : I → C.Obj} (U : ∀ i, (X i).Sub) : Prop :=
  RichZone C (fun i => (U i).zone)

/-- Legal family of `HXSys` objects (wire, num, den all plot). -/
structure LegalObj {G : Scale} {κ : Sig G} {C : HXSys G κ} {I : NSA.Obj.{0}} (X : I → C.Obj) : Prop where
  wire : LegalFam (fun i => (X i).wire)
  num : LegalFam (fun i => (X i).num)
  den : LegalFam (fun i => (X i).den)

/-- `Minted` subspace family predicate over a `Probe` (matching `TokenMint` verbatim). -/
structure SubTokenMint {G : Scale} {κ : Sig G} {C : HXSys G κ} {I : NSA.Obj.{0}}
    (X : I → C.Obj) where
  T : NSA.Obj.{0}
  ne : Nonempty T
  get : ∀ i, T → (X i).Sub
  rich {J : NSA.Obj.{0}} (f : J → I) (t : J → T) :
    IsInternal f → IsInternal t → RichSub C (fun j => get (f j) (t j))
  surj (i) : Function.Surjective (get i)
  lift {J : NSA.Obj.{0}} (f : J → I) (x : ∀ j, (X (f j)).Sub) :
    IsInternal f → RichSub C x → ∃ t : J → T, IsInternal t ∧ x = fun j => get (f j) (t j)

def SubMinted {G : Scale} {κ : Sig G} {C : HXSys G κ} {I : NSA.Obj.{0}}
    (X : I → C.Obj) : Prop := Nonempty (SubTokenMint (C := C) X)

/-- Exact sparse compactness hypothesis (verbatim `Rich/Wealth.lean:77-78` / `HX/Compact.lean`). -/
class FullStock {G : Scale} {κ : Sig G} (C : HXSys G κ) : Prop extends Wealth C where
  minted {P : Probe} (X : P → C.Obj) : LegalObj X → SubMinted (C := C) X

class Compact {G : Scale} {κ : Sig G} (C : HXSys G κ) : Prop extends FullStock C

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
