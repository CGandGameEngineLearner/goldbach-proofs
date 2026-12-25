import Conjectures.Bsd.ClosureShaAvInitialL2V1.M02HxCore

/-!
Pure-germ Layer-2 HX.Little and HX.Plate / Plate.Strict / PlateTheorem signatures
mirroring OAI.NumberTheory.EllipticRank.HX.{Little, Plate}.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialL2V1

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA

namespace HX

namespace Little

/-- Small index wire at scale D. -/
structure Wire (D : Scale) where
  ix : NSA.Obj.{0}
  small : Scale.Small D ix

/-- Integer matrix arrow between small wires. -/
structure Arr {D : Scale} (A B : Wire D) where
  mat : HMatrix A.ix B.ix ℤ

/-- Wiring signature of Little HX categories at scale D. -/
structure LittleSig (D : Scale) where
  sig : Sig D
  toWire : Wire D → sig.Wire
  fromWire : sig.Wire → Wire D

end Little

/-- Tight-cut plate on an HX object X at coarser scale D <= G. -/
structure Plate {D G : Scale} {kx : Sig G} (C : HX G kx)
    (h : Scale.leScale D G) (X : C.Obj) where
  onObj : Little.Wire D → C.Obj
  run : ∀ {A B : Little.Wire D}, Little.Arr A B → Obj.Hom (onObj A) (onObj B)
  Tight : ∀ {A : Little.Wire D}, (onObj A).Sub → Prop
  length : ∀ {A : Little.Wire D}, (onObj A).Sub → D.R
  tight_bot : ∀ A, Tight (Obj.Sub.bot (onObj A))
  tight_top : ∀ A, Tight (Obj.Sub.top (onObj A))
  tight_inf : ∀ {A} {U V : (onObj A).Sub}, Tight U → Tight V → Tight (Obj.Sub.infSub U V)
  tight_sup : ∀ {A} {U V : (onObj A).Sub}, Tight U → Tight V → Tight (Obj.Sub.supSub U V)
  tight_image : ∀ {A B} (f : Little.Arr A B) {U}, Tight U → Tight ((run f).image U)
  length_bot : ∀ A, length (Obj.Sub.bot (onObj A)) = 0
  length_mono : ∀ {A} {U V : (onObj A).Sub},
    Tight U → Tight V → Obj.Sub.leSub U V → length U ≤ length V
  length_modular : ∀ {A} {U V : (onObj A).Sub},
    Tight U → Tight V →
    length (Obj.Sub.infSub U V) + length (Obj.Sub.supSub U V) = length U + length V
  browse : ℕ → ∀ A : Little.Wire D, HN → (onObj A).Sub
  enum_all : ∀ {P : Probe} (A : P.I → Little.Wire D)
    (U : ∀ p : P.I, (onObj (A p)).Sub),
    (∀ p, Tight (U p)) →
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : P.I → HN, ∀ p, browse n (A p) (i p) = U p

/-- Strict HX realization of a Plate. -/
structure Plate.Strict {D G : Scale} {kx : Sig G} {C : HX G kx}
    {h : Scale.leScale D G} {X : C.Obj} (p : Plate C h X) where
  sigD : Sig D
  K : HX D sigD
  wireMap : Little.Wire D → sigD.Wire
  pass : ∀ {A : Little.Wire D}, (p.onObj A).Sub → K.Zone (wireMap A)
  dim_pass : ∀ {A} {U : (p.onObj A).Sub}, p.Tight U →
    K.length (pass U) = p.length U
  pass_inf : ∀ {A} {U V : (p.onObj A).Sub}, p.Tight U → p.Tight V →
    pass (Obj.Sub.infSub U V) = K.infZone (pass U) (pass V)
  onto : ∀ {P : Probe} (A : P.I → Little.Wire D)
    (V : ∀ q : P.I, K.Zone (wireMap (A q))),
    ∃ U : ∀ q : P.I, (p.onObj (A q)).Sub,
      (∀ q, p.Tight (U q)) ∧ ∀ q, pass (U q) = V q

/-- Plate theorem target: every plate admits a strict HX realization. -/
def PlateTheorem : Prop :=
  ∀ {D G : Scale} {kx : Sig G} {C : HX G kx} {h : Scale.leScale D G} {X : C.Obj}
    (p : Plate C h X), Nonempty p.Strict

end HX

end Conjectures.Bsd.ShaAvInitialL2V1
