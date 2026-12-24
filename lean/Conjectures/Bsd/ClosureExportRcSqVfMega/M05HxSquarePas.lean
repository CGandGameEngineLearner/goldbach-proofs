import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega.M04NsaBase

/-!
Pure zero-sugar data and interface layer for PlaceAPI, EC.Env, PNT, HX,
Square, Station, and Pas core (Port, Cabin, HP, Board, Deck, CloudFog,
Rotor, Roll, Seam, Ticket, PORSeam, PFSeam).
Adapted from OAI/NumberTheory/RankCircuits/{Place,EC,HX,Square,Pas}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega

open NSA Growth

class PlaceAPI : Prop where
  has_places : True

namespace PNT

def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card - x / Real.log x| ≤
      C * x / (Real.log x) ^ 2

end PNT

namespace EC

structure Env where
  r : ℕ
  r_pos : 0 < r
  conductor : ℕ
  bad : Set Nat.Primes
  bad_fin : bad.Finite
  θ : Nat.Primes → ℝ
  flip : Bool
  Untwisted : Prop

end EC

namespace HX

structure Sig (G : Scale) where
  Idx : Obj
  dim : HReal
  dim_pos : 0 < dim

structure SpaceObj (G : Scale) (κ : Sig G) where
  Carrier : Obj
  dim : G.R
  dim_nonneg : 0 ≤ dim.val
  volumeUnit : G.R
  volumeUnit_pos : 0 < volumeUnit.val
  mass : G.R
  Sub : Type
  Flag : Type
  Aut : Type
  cut : Flag → HReal → Sub
  subDim : Sub → G.R
  subLe : Sub → Sub → Prop
  subInf : Sub → Sub → Sub
  subSup : Sub → Sub → Sub
  subTop : Sub
  subBot : Sub
  subDelta : Sub → Sub → G.R
  subLeak : Sub → Sub → G.R
  box : Flag → HReal → Prop
  nd : Flag → Flag → G.R
  ndOne : Flag → Flag → G.R
  npair : Flag → Flag → G.R
  ntail : Flag → Flag → G.R → G.R
  ntr : Flag → G.R
  chordSq : Flag → Flag → G.R
  nudged : Flag → Flag → HReal → Prop
  fits : Flag → Scale → Prop
  scaleFlag : HReal → Flag → Flag
  addFlag : Flag → Flag → Flag
  segFlag : Flag → Flag → HReal → Flag
  moveAut : Aut → Flag → Flag
  zeroFlag : Flag
  prodObj : Type
  prodFlag : Flag → Flag → prodObj
  unitPt : Flag → G.R × G.R

structure SpaceHom {G : Scale} {κ : Sig G} (V W : SpaceObj G κ) where
  subImg : V.Sub → W.Sub
  pushFlag : V.Flag → W.Flag
  kerSub : V.Sub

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
  RoofH_pos : 1 < RoofH.v
  pays : Obj
  Bundle : HX.SpaceObj G κC → (HPrime → HX.SpaceObj G κH) → Type
  bundleHeight : ∀ {V V'}, Bundle V V' → V.Flag → G.R
  bundlePair : ∀ {V V'}, Bundle V V' → V.Flag → V.Flag → G.R
  bundleD : ∀ {V V'}, Bundle V V' → V.Sub → G.R
  bundleDg : ∀ {V V'}, Bundle V V' → V.Flag → G.R
  bundleVol : ∀ {V V'}, Bundle V V' → G.R
  bundleSpec : ∀ {V V'}, Bundle V V' → Swatch → HPrime → V.Sub → G.R → Prop
  bundleRefund : ∀ {V V'}, Bundle V V' → Swatch → HPrime → V.Sub → V.Sub → G.R
  graded : Prop
  compact : Prop

structure Rad (G : Scale) (κ : HX.Sig G) (V : HX.SpaceObj G κ) where
  hl : Slot → V.Sub → G.R
  dimMass : V.Sub → HReal → HReal → G.R
  hlMass : Slot → V.Sub → HReal → HReal → G.R
  slice : HReal → HReal → HX.SpaceHom V V

def hiSlot : Slot :=
  ⟨1, 2, 1, zero_lt_one, one_lt_two, zero_lt_one⟩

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
  primes : Obj
  Has : HPrime → Prop
  Ram : HPrime → Prop
  diff : HPrime → HReal
  price : HReal → HReal
  scalar : HReal → HReal
  fare : HPrime → HInt → HReal
  ht : HReal → HReal
  rad : ∀ s : Slot, Rad G κ (X s)
  slotBundle : ∀ s : Slot, HReal → Swatch → curve.Bundle (X s) Hobj
  secBundle : ∀ _b : HReal, curve.Bundle (X hiSlot) Hobj
  vsecBundle : ∀ (b : HReal), curve.Bundle (Vsec b) Hobj
  ver : ∀ (s : Slot), HReal → HX.SpaceHom (X s) (X s)
  ev : ∀ (s : Slot) (b : HReal), HX.SpaceHom (Vsec b) (X s)
  vx : ∀ (x y : HReal), HReal → HX.SpaceHom (Vsec x) (Vsec y)
  res : ∀ (s t : Slot), HX.SpaceHom (X s) (X t)
  Stable : ∀ (s : Slot), Scale → (X s).Sub → Prop
  ScalarStable : ∀ (s : Slot), Scale → (X s).Sub → Prop
  Live : G.R → Prop
  Pairing : Slot → Slot → HPrime → HNat → Prop
  Budget : ∀ {s t : Slot}, (X s).Sub → (X t).Sub → Scale → HX.SpaceHom (X s) (X t) → HReal → Prop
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

def Station.SubNear (z : Station) (s : Slot) (g : Scale) (U V : (z.X s).Sub) : Prop :=
  g.Tiny (((z.X s).subDelta U V).val)

def Station.SubIncl (z : Station) (s : Slot) (g : Scale) (U V : (z.X s).Sub) : Prop :=
  g.Tiny (((z.X s).subLeak U V).val)

end Square

namespace Pas

structure Port (S A : Type) where
  proj : S → A
  surj : Function.Surjective proj

def Cabin (n : HNat) (T : Obj) : Obj :=
  ProdObj (ProdObj (HFin n) (fixed Bool))
    (ProdObj (fixed Bool) (ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))))

structure HP (S A : Obj) where
  tank : HNat
  home : HNat
  orth : tank ≠ home
  link : Port S.El A.El

abbrev Air (S : Obj) (n : HNat) (T : Obj) : Type :=
  HP S (Cabin n T)

structure CloudFog {X : Type*} (d : X → X → HReal) (o : X) where
  pt : Type
  distPt : pt → pt → ℝ
  drop : ∀ (v : X), Grow 2 (d v o) 1 → pt
  has_dist : ∀ {v w : X} (hv : Grow 2 (d v o) 1) (hw : Grow 2 (d w o) 1),
    HasSt (d v w) (distPt (drop v hv) (drop w hw))

structure Rotor (X : Type*) where
  C : ℝ
  θ : ℝ
  p : HInt
  a : HInt
  step : ℤ → HReal
  full : Prop
  d : X → X → HReal
  o : X
  M : ℤ → HInt → X → X

def Rotor.has {X : Type*} (r : Rotor X) (j : ℤ) : Prop := 0 ≤ j ∨ r.full
def Rotor.warm {X : Type*} (r : Rotor X) (j : ℤ) : Prop := 0 < j ∨ r.full
def Rotor.arc {X : Type*} (r : Rotor X) (j : ℤ) (k : HInt) : HReal := ofHInt k * r.step j

structure Rotor.Good {X : Type*} (r : Rotor X) : Prop where
  C_nn : 0 ≤ r.C
  p_pos : 0 < r.p
  phase : HasSt (ofHInt r.a / hsqrt (ofHInt r.p)) (2 * Real.cos r.θ)
  step_next : ∀ j : ℤ, r.has j → r.step (j + 1) = hsqrt (ofHInt r.p) * r.step j
  step_pos : ∀ j : ℤ, r.has j → 0 < r.step j
  step_tiny : ∀ j : ℤ, r.has j → Much 2 (r.step j) 1
  fog : Nonempty (CloudFog r.d r.o)
  iso : ∀ j : ℤ, r.has j → ∀ k x y, r.d (r.M j k x) (r.M j k y) = r.d x y
  add : ∀ j : ℤ, r.has j → ∀ k l, Grow 2 (r.arc j k) 1 → Grow 2 (r.arc j l) 1 →
    Much 2 (r.d (r.M j k (r.M j l r.o)) (r.M j (k + l) r.o)) 1
  comm : ∀ i j : ℤ, (i = 0 ∨ i = 1 ∨ j = i + 1) → r.has i → r.has j →
    ∀ k l, Grow 2 (r.arc i k) 1 → Grow 2 (r.arc j l) 1 →
      Function.Commute (r.M i k) (r.M j l)
  speed : ∀ j : ℤ, r.warm j → ∀ k, Grow 2 (r.arc j k) 1 →
    AlmostLE 2 (r.d (r.M j k r.o) r.o) (std r.C * |r.arc j k|)
  relation : ∀ j : ℤ, r.has j → ∀ k, Grow 2 (r.arc (j + 2) k) 1 →
    Much 2 (r.d (r.M j (r.p * k) r.o) (r.M (j + 1) (r.a * k) (r.M (j + 2) (-k) r.o))) 1

def RollWobble (θ C x : ℝ) (i j : ℤ) : ℝ :=
  C * |x| * (1 + |(i - j : ℝ)|) * (1 + |2 * Real.cos θ|)

structure SeamPAS {z : Square.Station} (s : Square.Slot) where
  bound : ∀ (p q : HReal), 0 < p → 0 < q →
    AlmostLE gS.v (p - q) (std (1 : ℝ) * |p - q|)

structure Ticket {z : Square.Station} where
  s : Square.Slot
  cost : z.G.R
  rebate : z.G.R
  valid : 0 ≤ cost.val ∧ 0 ≤ rebate.val

end Pas

end Conjectures.Bsd.RcSqVfMega
