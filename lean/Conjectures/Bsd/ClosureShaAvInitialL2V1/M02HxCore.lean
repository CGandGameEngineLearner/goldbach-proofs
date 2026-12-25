import Conjectures.Bsd.ClosureShaAvInitialL2V1.M01ScaleAndGrowth

/-!
Pure-germ Layer-2 HX core signatures (Knobs, Sig, HX, Obj, Sub, Hom, Iso, Flag,
and SaleRow tuples/stripes) mirroring OAI.NumberTheory.RankCircuits.HX.* and
OAI.NumberTheory.ShaFiniteness.Initial.Cart.Tuple.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialL2V1

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA

namespace HX

/-- Wiring and integer-arrow knobs for an HX category. -/
structure Knobs where
  Wire : Type 1
  Arr : Wire → Wire → Type
  ar : Obj.{0} → Prop
  prodCore : Wire → Wire → Wire
  idCore : ∀ A, Arr A A
  compCore : ∀ {A B D}, Arr B D → Arr A B → Arr A D
  pairCore : ∀ {A B D}, Arr D A → Arr D B → Arr D (prodCore A B)
  fstCore : ∀ A B, Arr (prodCore A B) A
  sndCore : ∀ A B, Arr (prodCore A B) B
  inlCore : ∀ A B, Arr A (prodCore A B)
  inrCore : ∀ A B, Arr B (prodCore A B)
  piCore : ∀ {I : Obj.{0}}, (I → Wire) → Wire
  evalCore : ∀ {I : Obj.{0}} (W : I → Wire) (i : I), Arr (piCore W) (W i)
  zeroArr : ∀ A B, Arr A B
  addArr : ∀ {A B}, Arr A B → Arr A B → Arr A B
  negArr : ∀ {A B}, Arr A B → Arr A B

namespace Knobs

def prod {K : Knobs} : K.Wire → K.Wire → K.Wire := K.prodCore
def id {K : Knobs} (A : K.Wire) : K.Arr A A := K.idCore A
def comp {K : Knobs} {A B D : K.Wire} (g : K.Arr B D) (f : K.Arr A B) : K.Arr A D :=
  K.compCore g f
def pair {K : Knobs} {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) :
    K.Arr D (prod A B) := K.pairCore f g
def fst {K : Knobs} (A B : K.Wire) : K.Arr (prod A B) A := K.fstCore A B
def snd {K : Knobs} (A B : K.Wire) : K.Arr (prod A B) B := K.sndCore A B
def inl {K : Knobs} (A B : K.Wire) : K.Arr A (prod A B) := K.inlCore A B
def inr {K : Knobs} (A B : K.Wire) : K.Arr B (prod A B) := K.inrCore A B
def pi {K : Knobs} {I : Obj.{0}} (W : I → K.Wire) : K.Wire := K.piCore W
def eval {K : Knobs} {I : Obj.{0}} (W : I → K.Wire) (i : I) : K.Arr (pi W) (W i) :=
  K.evalCore W i

end Knobs

/-- Signature at scale G (wiring knobs bounded by G). -/
structure Sig (G : Scale) where
  knobs : Knobs
  small_ar : ∀ I : Obj.{0}, Scale.Small G I → knobs.ar I

abbrev Sig.Wire {G : Scale} (kx : Sig G) : Type 1 := kx.knobs.Wire
abbrev Sig.Arr {G : Scale} (kx : Sig G) (A B : kx.Wire) : Type := kx.knobs.Arr A B

end HX

/-- Exact linear-algebraic HX category at scale G with wiring signature kx. -/
structure HX (G : Scale) (kx : HX.Sig G) where
  Pin : Obs G → kx.Wire → Type 1
  zeroPin : ∀ s A, Pin s A
  addPin : ∀ {s A}, Pin s A → Pin s A → Pin s A
  negPin : ∀ {s A}, Pin s A → Pin s A
  Zone : kx.Wire → Type 1
  repr : ∀ {A} (s : Obs G), Zone A → Set (Pin s A)
  length : ∀ {A}, Zone A → G.R
  act : ∀ {s A B}, kx.Arr A B → Pin s A → Pin s B
  act_add : ∀ {s A B} (f : kx.Arr A B) (x y : Pin s A),
    act f (addPin x y) = addPin (act f x) (act f y)
  act_id : ∀ {s A} (x : Pin s A), act (kx.knobs.idCore A) x = x
  act_comp : ∀ {s A B D} (g : kx.Arr B D) (f : kx.Arr A B) (x : Pin s A),
    act (kx.knobs.compCore g f) x = act g (act f x)
  act_add_map : ∀ {s A B} (f g : kx.Arr A B) (x : Pin s A),
    act (kx.knobs.addArr f g) x = addPin (act f x) (act g x)
  repr_add_mem : ∀ {A} (U : Zone A) {s} {x y : Pin s A},
    x ∈ repr s U → y ∈ repr s U → addPin x y ∈ repr s U
  botZone : ∀ A, Zone A
  topZone : ∀ A, Zone A
  infZone : ∀ {A}, Zone A → Zone A → Zone A
  supZone : ∀ {A}, Zone A → Zone A → Zone A
  imageZone : ∀ {A B}, Zone A → kx.Arr A B → Zone B
  cutZone : ∀ {A B}, Zone A → kx.Arr A B → Zone A
  prodZone : ∀ {A B}, Zone A → Zone B → Zone (kx.knobs.prodCore A B)
  piZone : ∀ {I : Obj.{0}} (_ : Scale.Small G I) {A : I → kx.Wire},
    (∀ i, Zone (A i)) → Zone (kx.knobs.piCore A)
  repr_inf_left : ∀ {A} (U V : Zone A),
    repr (Obs.top G) (infZone U V) ⊆ repr (Obs.top G) U
  repr_inf_right : ∀ {A} (U V : Zone A),
    repr (Obs.top G) (infZone U V) ⊆ repr (Obs.top G) V
  subset_repr_inf : ∀ {A} (W U V : Zone A),
    repr (Obs.top G) W ⊆ repr (Obs.top G) U →
    repr (Obs.top G) W ⊆ repr (Obs.top G) V →
    repr (Obs.top G) W ⊆ repr (Obs.top G) (infZone U V)
  repr_sup_left : ∀ {A} (U V : Zone A),
    repr (Obs.top G) U ⊆ repr (Obs.top G) (supZone U V)
  repr_sup_right : ∀ {A} (U V : Zone A),
    repr (Obs.top G) V ⊆ repr (Obs.top G) (supZone U V)
  repr_sup_le : ∀ {A} (U V W : Zone A),
    repr (Obs.top G) U ⊆ repr (Obs.top G) W →
    repr (Obs.top G) V ⊆ repr (Obs.top G) W →
    repr (Obs.top G) (supZone U V) ⊆ repr (Obs.top G) W
  repr_bot : ∀ A s, repr s (botZone A) = {zeroPin s A}
  repr_image : ∀ {A B} (U : Zone A) (f : kx.Arr A B) {s} (y : Pin s B),
    y ∈ repr s (imageZone U f) ↔ ∃ x ∈ repr s U, act f x = y
  repr_cut : ∀ {A B} (U : Zone A) (f : kx.Arr A B) {s} (x : Pin s A),
    x ∈ repr s (cutZone U f) ↔ x ∈ repr s U ∧ act f x = zeroPin s B
  repr_prod : ∀ {A B} (U : Zone A) (V : Zone B) {s} (z : Pin s (kx.knobs.prodCore A B)),
    z ∈ repr s (prodZone U V) ↔
      act (kx.knobs.fstCore A B) z ∈ repr s U ∧ act (kx.knobs.sndCore A B) z ∈ repr s V
  length_bot : ∀ A, length (botZone A) = 0
  length_mono : ∀ {A} (U V : Zone A),
    repr (Obs.top G) U ⊆ repr (Obs.top G) V → length U ≤ length V
  rank_length : ∀ {A B} (U : Zone A) (f : kx.Arr A B),
    length (cutZone U f) + length (imageZone U f) = length U
  ext : ∀ {A} (U V : Zone A), repr (Obs.top G) U = repr (Obs.top G) V → U = V

namespace HX

variable {G : Scale} {kx : Sig G}

/-- Object of an HX category: wire equipped with numerator and denominator zones. -/
structure Obj (C : HX G kx) where
  wire : kx.Wire
  num : C.Zone wire
  den : C.Zone wire
  le : C.repr (Obs.top G) num ⊆ C.repr (Obs.top G) den

namespace Obj

/-- Formal dimension of an HX object. -/
def dim {C : HX G kx} (X : C.Obj) : G.R :=
  C.length X.den - C.length X.num

/-- Subobject (cut) sitting between num and den. -/
structure Sub {C : HX G kx} (X : C.Obj) where
  zone : C.Zone X.wire
  lo : C.repr (Obs.top G) X.num ⊆ C.repr (Obs.top G) zone
  hi : C.repr (Obs.top G) zone ⊆ C.repr (Obs.top G) X.den

namespace Sub

variable {C : HX G kx} {X : C.Obj}

def dim (U : X.Sub) : G.R := C.length U.zone - C.length X.num

def bot (X : C.Obj) : X.Sub where
  zone := X.num
  lo := fun _ h => h
  hi := X.le

def top (X : C.Obj) : X.Sub where
  zone := X.den
  lo := X.le
  hi := fun _ h => h

def leSub (U V : X.Sub) : Prop :=
  C.repr (Obs.top G) U.zone ⊆ C.repr (Obs.top G) V.zone

def infSub (U V : X.Sub) : X.Sub where
  zone := C.infZone U.zone V.zone
  lo := C.subset_repr_inf X.num U.zone V.zone U.lo V.lo
  hi := (C.repr_inf_left U.zone V.zone).trans U.hi

def supSub (U V : X.Sub) : X.Sub where
  zone := C.supZone U.zone V.zone
  lo := U.lo.trans (C.repr_sup_left U.zone V.zone)
  hi := C.repr_sup_le U.zone V.zone X.den U.hi V.hi

end Sub

/-- Product of two HX objects. -/
abbrev prod {C : HX G kx} (X Y : C.Obj) : C.Obj where
  wire := kx.knobs.prodCore X.wire Y.wire
  num := C.prodZone X.num Y.num
  den := C.prodZone X.den Y.den
  le := fun z hz => by
    rw [C.repr_prod] at hz ⊢
    exact ⟨X.le hz.1, Y.le hz.2⟩

/-- Morphism of HX objects represented by an ambient wire arrow. -/
structure Hom {C : HX G kx} (X Y : C.Obj) where
  raw : kx.Arr X.wire Y.wire
  maps_num : C.repr (Obs.top G) (C.imageZone X.num raw) ⊆ C.repr (Obs.top G) Y.num
  maps_den : C.repr (Obs.top G) (C.imageZone X.den raw) ⊆ C.repr (Obs.top G) Y.den

namespace Hom

variable {C : HX G kx} {X Y Z : C.Obj}

def id (X : C.Obj) : Hom X X where
  raw := kx.knobs.idCore X.wire
  maps_num := fun y hy => by
    rw [C.repr_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa [C.act_id] using hx
  maps_den := fun y hy => by
    rw [C.repr_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa [C.act_id] using hx

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  raw := kx.knobs.compCore g.raw f.raw
  maps_num := fun z hz => by
    rw [C.repr_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [C.act_comp]
    apply g.maps_num
    rw [C.repr_image]
    exact ⟨C.act f.raw x, f.maps_num ((C.repr_image X.num f.raw _).mpr ⟨x, hx, rfl⟩), rfl⟩
  maps_den := fun z hz => by
    rw [C.repr_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [C.act_comp]
    apply g.maps_den
    rw [C.repr_image]
    exact ⟨C.act f.raw x, f.maps_den ((C.repr_image X.den f.raw _).mpr ⟨x, hx, rfl⟩), rfl⟩

/-- Image of a subobject under an HX morphism. -/
def image (f : Hom X Y) (U : X.Sub) : Y.Sub where
  zone := C.supZone Y.num (C.imageZone U.zone f.raw)
  lo := C.repr_sup_left _ _
  hi := C.repr_sup_le _ _ _ Y.le (fun y hy => by
    rw [C.repr_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact f.maps_den ((C.repr_image X.den f.raw _).mpr ⟨x, U.hi hx, rfl⟩))

/-- Kernel of an HX morphism inside X. -/
def ker (f : Hom X Y) : X.Sub where
  zone := C.supZone X.num (C.cutZone X.den f.raw)
  lo := C.repr_sup_left _ _
  hi := C.repr_sup_le _ _ _ X.le (fun x hx => by
    rw [C.repr_cut] at hx
    exact hx.1)

/-- Injectivity of an HX morphism (trivial kernel). -/
def Injective (f : Hom X Y) : Prop := f.ker = Sub.bot X

/-- Surjectivity of an HX morphism (full image). -/
def Surjective (f : Hom X Y) : Prop := f.image (Sub.top X) = Sub.top Y

/-- Bijectivity of an HX morphism. -/
def Bijective (f : Hom X Y) : Prop := f.Injective ∧ f.Surjective

/-- Copairing of two morphisms out of a product object. -/
def copair {W : C.Obj} (f : Hom X W) (g : Hom Y W) : Hom (prod X Y) W where
  raw := kx.knobs.addArr
    (kx.knobs.compCore f.raw (kx.knobs.fstCore X.wire Y.wire))
    (kx.knobs.compCore g.raw (kx.knobs.sndCore X.wire Y.wire))
  maps_num := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := (C.repr_image (C.prodZone X.num Y.num) _ w).mp hw
    obtain ⟨h1, h2⟩ := (C.repr_prod X.num Y.num z).mp hz
    rw [C.act_add_map, C.act_comp, C.act_comp]
    exact C.repr_add_mem W.num
      (f.maps_num ((C.repr_image X.num f.raw _).mpr ⟨_, h1, rfl⟩))
      (g.maps_num ((C.repr_image Y.num g.raw _).mpr ⟨_, h2, rfl⟩))
  maps_den := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := (C.repr_image (C.prodZone X.den Y.den) _ w).mp hw
    obtain ⟨h1, h2⟩ := (C.repr_prod X.den Y.den z).mp hz
    rw [C.act_add_map, C.act_comp, C.act_comp]
    exact C.repr_add_mem W.den
      (f.maps_den ((C.repr_image X.den f.raw _).mpr ⟨_, h1, rfl⟩))
      (g.maps_den ((C.repr_image Y.den g.raw _).mpr ⟨_, h2, rfl⟩))

end Hom

/-- Isomorphism of HX objects. -/
structure Iso {C : HX G kx} (X Y : C.Obj) where
  hom : Hom X Y
  bijective : hom.Bijective

abbrev Aut {C : HX G kx} (X : C.Obj) := Iso X X
abbrev End {C : HX G kx} (X : C.Obj) := Hom X X

/-- Increasing family of subobjects indexed by HR (a flag on X). -/
structure Flag {C : HX G kx} (X : C.Obj) where
  cut : HR → X.Sub
  mono : ∀ {a b : HR}, a ≤ b → Sub.leSub (cut a) (cut b)
  bot_at : ∀ {a : HR}, a < 0 → cut a = Sub.bot X
  top_at : ∀ {a : HR}, 1 ≤ a → cut a = Sub.top X

namespace Flag

variable {C : HX G kx} {X : C.Obj}

/-- L1-style distance between two flags evaluated at cutoff a. -/
def distAt (F F' : Flag X) (a : HR) : G.R :=
  Scale.R.of |(F.cut a).dim.val - (F'.cut a).dim.val|

/-- Endpoint flag discrepancy (used in Poincare comparisons). -/
def dist (F F' : Flag X) : G.R :=
  Scale.R.of (|(F.cut 0).dim.val - (F'.cut 0).dim.val| + |(F.cut 1).dim.val - (F'.cut 1).dim.val|)

def Within (F : Flag X) (lo hi : HR) : Prop :=
  (∀ a, a < lo → F.cut a = Sub.bot X) ∧ (∀ a, hi ≤ a → F.cut a = Sub.top X)

def box (F : Flag X) (rms : HR) : Prop :=
  F.Within (-rms) rms

def tail (F F' : Flag X) (r : G.R) : G.R :=
  Scale.R.of (max 0 ((F.cut r.val).dim.val - (F'.cut 0).dim.val))

end Flag

end Obj

-- Tuple wiring and row operations (verbatim mirror of Square.SaleRow).
namespace SaleRow

def cord {G : Scale} {kx : Sig G} (w : kx.Wire) : ℕ → kx.Wire
  | 0 => w
  | n + 1 => kx.knobs.prodCore w (cord w n)

def zips {G : Scale} {kx : Sig G} {C : HX G kx} {w : kx.Wire}
    (U : C.Zone w) : ∀ n, C.Zone (cord w n)
  | 0 => U
  | n + 1 => C.prodZone U (zips U n)

def tuple {G : Scale} {kx : Sig G} {C : HX G kx} : ℕ → C.Obj → C.Obj
  | 0, X => X
  | n + 1, X => Obj.prod X (tuple n X)

def stripe {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj} :
    {n : ℕ} → (Fin (n + 1) → Obj.Hom X Y) → Obj.Hom (tuple n X) Y
  | 0, f => f 0
  | _ + 1, f => Obj.Hom.copair (f 0) (stripe (fun i => f i.succ))

end SaleRow

end HX

end Conjectures.Bsd.ShaAvInitialL2V1
