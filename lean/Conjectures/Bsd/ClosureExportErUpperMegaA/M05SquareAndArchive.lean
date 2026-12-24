import Conjectures.Bsd.ClosureExportErUpperMegaA.M04PlaceEcSpd

/-!
Pure zero-sugar data and interface layer for HX, Flag, Arena, Square,
Stamp/Slot, Pas/Air, Freeze/Flare, Station, Archive, and Filing.
Adapted from OAI/NumberTheory/RankCircuits/{HX,Flags,Square,Pas,Freeze,Rectangle,Archive}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA

open Conjectures.Bsd.ErUpperMegaA.NSA Conjectures.Bsd.ErUpperMegaA.Growth Conjectures.Bsd.ErUpperMegaA.ScaleSeq

namespace HX

structure Sig (G : Scale) where
  Idx : NSA.Obj.{0}
  dim : HReal
  dim_pos : 0 < dim

structure SpaceObj (G : Scale) (κ : Sig G) where
  Carrier : NSA.Obj.{0}
  dim : G.R
  dim_nonneg : 0 ≤ dim
  volumeUnit : G.R
  mass : G.R
  Sub : Type
  Flag : Type
  Aut : Type
  cut : Flag → HReal → Sub
  subDim : Sub → G.R
  subLe : Sub → Sub → Prop
  subInf : Sub → Sub → Sub
  subTop : Sub
  subBot : Sub
  subDelta : Sub → Sub → G.R
  subLeak : Sub → Sub → G.R
  box : Flag → HReal → Prop
  nd : Flag → Flag → G.R
  npair : Flag → Flag → G.R
  ntail : Flag → Flag → G.R → G.R
  ntr : Flag → G.R
  nudged : Flag → Flag → HReal → Prop
  fits : Flag → Scale → Prop
  scaleFlag : HReal → Flag → Flag
  addFlag : Flag → Flag → Flag
  segFlag : Flag → Flag → HReal → Flag
  moveAut : Aut → Flag → Flag
  zeroFlag : Flag
  unitPt : Flag → G.R × G.R

structure Hom {G : Scale} {κ : Sig G} (V W : SpaceObj G κ) where
  image : V.Sub → W.Sub

def prodObj {G : Scale} {κ : Sig G} (V W : SpaceObj G κ) : SpaceObj G κ where
  Carrier := ProdObj V.Carrier W.Carrier
  dim := V.dim + W.dim
  dim_nonneg := add_nonneg V.dim_nonneg W.dim_nonneg
  volumeUnit := V.volumeUnit + W.volumeUnit
  mass := V.mass + W.mass
  Sub := V.Sub × W.Sub
  Flag := V.Flag × W.Flag
  Aut := V.Aut × W.Aut
  cut f u := (V.cut f.1 u, W.cut f.2 u)
  subDim s := V.subDim s.1 + W.subDim s.2
  subLe s t := V.subLe s.1 t.1 ∧ W.subLe s.2 t.2
  subInf s t := (V.subInf s.1 t.1, W.subInf s.2 t.2)
  subTop := (V.subTop, W.subTop)
  subBot := (V.subBot, W.subBot)
  subDelta s t := V.subDelta s.1 t.1 + W.subDelta s.2 t.2
  subLeak s t := V.subLeak s.1 t.1 + W.subLeak s.2 t.2
  box f c := V.box f.1 c ∧ W.box f.2 c
  nd f g := V.nd f.1 g.1 + W.nd f.2 g.2
  npair f g := V.npair f.1 g.1 + W.npair f.2 g.2
  ntail f g c := V.ntail f.1 g.1 c + W.ntail f.2 g.2 c
  ntr f := V.ntr f.1 + W.ntr f.2
  nudged f g c := V.nudged f.1 g.1 c ∧ W.nudged f.2 g.2 c
  fits f s := V.fits f.1 s ∧ W.fits f.2 s
  scaleFlag c f := (V.scaleFlag c f.1, W.scaleFlag c f.2)
  addFlag f g := (V.addFlag f.1 g.1, W.addFlag f.2 g.2)
  segFlag f g t := (V.segFlag f.1 g.1 t, W.segFlag f.2 g.2 t)
  moveAut a f := (V.moveAut a.1 f.1, W.moveAut a.2 f.2)
  zeroFlag := (V.zeroFlag, W.zeroFlag)
  unitPt f := (V.unitPt f.1).1 + (W.unitPt f.2).1 |> fun x => (x, (V.unitPt f.1).2 + (W.unitPt f.2).2)

def prodFlag {G : Scale} {κ : Sig G} {V : SpaceObj G κ} (f g : V.Flag) : (prodObj V V).Flag :=
  (f, g)

end HX

namespace Square

structure Band where
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  a_lt_b : a < b

def Band.ell (I : Band) : ℝ := I.b - I.a

structure Stamp extends Band where
  t : ℝ
  t_pos : 0 < t
  b_le : b ≤ 2 * a

structure Slot where
  a : HReal
  b : HReal
  t : HReal
  a_pos : 0 < a
  a_lt_b : a < b
  t_pos : 0 < t

def Slot.ell (s : Slot) : HReal := s.b - s.a
def Slot.mu (s : Slot) : HReal := s.t * s.ell
def Slot.nu (s : Slot) : HReal := s.t * (s.a⁻¹ - s.b⁻¹)
def Slot.self (s : Slot) : HReal := s.mu * s.nu
def Slot.le (t s : Slot) : Prop := s.a ≤ t.a ∧ t.b ≤ s.b ∧ s.t ≤ t.t
def Slot.Good (s : Slot) (g : Scale) : Prop :=
  g.Mod s.a ∧ g.Mod s.b ∧ g.Mod s.t ∧ g.Mod s.mu ∧ g.Mod s.nu ∧ g.Mod s.self

structure HPrime where
  num : HReal
  num_gt_one : 1 < num
  tag : HNat

structure Swatch where
  val : HPrime → HInt
  support_fin : Prop

structure Curve (G : Scale) (κC κH : HX.Sig G) where
  RoofH : Scale
  RoofH_pos : 0 < RoofH.v
  pays : NSA.Obj.{0}
  Bundle : HX.SpaceObj G κC → (HPrime → HX.SpaceObj G κH) → Type
  bundleHeight : ∀ {V V'}, Bundle V V' → V.Flag → G.R
  bundlePair : ∀ {V V'}, Bundle V V' → Bundle (HX.prodObj V V) V'
  bundleD : ∀ {V V'}, Bundle V V' → V.Sub → G.R
  bundleSpec : ∀ {V V'}, Bundle V V' → Swatch → HPrime → V.Sub → G.R → Prop
  bundleRefund : ∀ {V V'}, Bundle V V' → Swatch → HPrime → V.Sub → V.Sub → G.R
  graded : Prop
  compact : Prop

structure Rad (G : Scale) (κ : HX.Sig G) (V : HX.SpaceObj G κ) where
  hl : Slot → V.Sub → G.R
  dimMass : V.Sub → HReal → HReal → G.R
  hlMass : Slot → V.Sub → HReal → HReal → G.R

structure Station where
  G : Scale
  u : Scale
  d : Scale
  r : Scale
  κ : HX.Sig G
  κH : HX.Sig G
  X : Slot → HX.SpaceObj G κ
  Vsec : HReal → HX.SpaceObj G κ
  Hobj : HPrime → HX.SpaceObj G κH
  curve : Curve G κ κH
  n : HReal
  q : HPrime
  dg : HReal
  primes : NSA.Obj.{0}
  Has : HPrime → Prop
  Ram : HPrime → Prop
  diff : HPrime → HReal
  price : HReal → HReal
  scalar : HReal → HReal
  fare : HPrime → HInt → HReal
  ht : HReal → HReal
  rad : ∀ s : Slot, Rad G κ (X s)
  slotBundle : ∀ s : Slot, HReal → Swatch → curve.Bundle (X s) Hobj
  secBundle : ∀ b : HReal, curve.Bundle (Vsec b) Hobj
  ver : ∀ (s : Slot), HReal → HX.Hom (X s) (X s)
  ev : ∀ (s : Slot) (b : HReal), HX.Hom (Vsec b) (X s)
  vx : ∀ (x y : HReal), HReal → HX.Hom (Vsec x) (Vsec y)
  res : ∀ (s t : Slot), HX.Hom (X s) (X t)
  Stable : ∀ (s : Slot), Scale → (X s).Sub → Prop
  ScalarStable : ∀ (s : Slot), Scale → (X s).Sub → Prop
  Live : Slot → Prop
  Pairing : Slot → Slot → HPrime → HNat → Prop
  Budget : ∀ {s t : Slot}, (X s).Sub → (X t).Sub → Scale → HX.Hom (X s) (X t) → HReal → Prop
  moveAut : ∀ {s : Slot}, (X s).Aut → (X s).Flag → (X s).Flag
  tax : Slot → HReal
  solvent : Prop
  pocket : Prop
  warm : Prop
  gridAction : Prop

def Station.Cell (s : Slot) (x y : HReal) : Prop := s.a ≤ x ∧ x ≤ y ∧ y ≤ s.b
def Station.muOn (s : Slot) (x y : HReal) : HReal := s.t * (y - x)
def Station.nuOn (s : Slot) (x y : HReal) : HReal := s.t * (x⁻¹ - y⁻¹)

def Station.Sized (x : HReal) : Prop := 0 < x ∧ pin.Mod x ∧ pin.Mod x⁻¹
def Station.Wide (x : HReal) : Prop := wickRatio * Q 1000001 ≤ x ∧ pin.Mod x
def Station.Low (s : Slot) : Prop := s.b ≤ 1 ∧ s.Good pin
def Station.Needle (s : Slot) : Prop := s.Good gS ∧ AlmostLE gS.v s.ell 1

structure Trial where
  station : Station
  widthOk : 0 < station.n
  calibrated : Prop

end Square

namespace Pas

structure Port (S A : Type) where
  proj : S → A
  surj : Function.Surjective proj

def Cabin (n : HNat) (T : NSA.Obj.{0}) : NSA.Obj.{0} :=
  ProdObj (ProdObj (HFin n) (fixed Bool))
    (ProdObj (fixed Bool) (ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))))

structure HP (S A : NSA.Obj.{0}) where
  tank : HNat
  home : HNat
  orth : tank ≠ home
  link : Port S.El A.El

abbrev Air (S : NSA.Obj.{0}) (n : HNat) (T : NSA.Obj.{0}) : Type :=
  HP S (Cabin n T)

end Pas

namespace Freeze

abbrev Dot (E : EC.Env) : Type := Fin E.r

structure Dome (E : EC.Env) where
  coord : Dot E → ℝ
  shear : ℝ
  charge : ℝ
  diagonal : Prop

def KeysPad (E : EC.Env) : NSA.Obj.{0} := fixed (Dot E → Bool)

structure Torch (main : Square.Station) where
  swing : ∀ s : Square.Slot, HNat → (main.X s).Aut
  calibrated : Prop

end Freeze

structure Filing where
  E : EC.Env
  effective : Prop
  Spect : NSA.Obj.{0}
  even : Prop
  spect_mod : gS.Mod (hlog (hnatToReal (hcard Spect)))
  K0 : HReal
  bound_K0 : 1 ≤ K0 ∧ Grow 2 K0 1
  params : Square.Station

structure Archive extends Filing where
  main : Square.Station
  vf : Square.Station
  torque : Square.Station
  rankR_eq : main.G.v > 0
  main_E : Prop

def Archive.rankR (z : Archive) : ℝ := (z.E.r : ℝ)
lemma Archive.rankR_pos (z : Archive) : 0 < z.rankR := Nat.cast_pos.mpr z.E.r_pos

abbrev Archive.Air (z : Archive) : Type := Pas.Air z.Spect (ScaleSeq.QN 2) (Freeze.KeysPad z.E)
abbrev Filing.Air (z : Filing) : Type := Pas.Air z.Spect (ScaleSeq.QN 2) (Freeze.KeysPad z.E)

end Conjectures.Bsd.ErUpperMegaA
