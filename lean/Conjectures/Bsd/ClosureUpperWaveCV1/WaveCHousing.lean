import Mathlib

/-!
Signature-only interface extracted mechanically from:
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
OAI/NumberTheory/EllipticRank/Housing/{Basic, Ops, Closure}.
Zero proof bodies, zero custom tactics, zero global instances.
-/

noncomputable section

namespace Conjectures.Bsd.UpperWaveCV1.Housing

open scoped Classical

/-- Center and width of a rectangle. -/
structure Rect (d : ℕ) where
  c : Fin d → ℝ
  w : Fin d → ℝ

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Tag := Fin 6
abbrev Tags := Tag → ℝ
abbrev Axis (d : ℕ) := Fin d ⊕ Tag
abbrev Momentum (d : ℕ) := Option (Axis d) → ℝ

namespace Rect

variable {d : ℕ}

def Mem (R : Rect d) (x : Point d) : Prop :=
  ∀ i, |x i - R.c i| ≤ R.w i / 2

def vol (R : Rect d) : ℝ := ∏ i, R.w i

def core (R : Rect d) (σ : ℝ) : Rect d :=
  ⟨R.c, fun i => (1 - σ) * R.w i⟩

def Apart (R T : Rect d) : Prop :=
  ∃ i, (R.w i + T.w i) / 2 ≤ |R.c i - T.c i|

end Rect

/-- Numeric parameters for basic housing geometry. -/
structure Env where
  d : ℕ
  s : ℝ
  zmin : ℝ
  M : ℝ
  eps : ℝ

def Env.delta (e : Env) : ℝ := e.eps * e.s ^ 20
def Env.guard (e : Env) : ℝ := e.s ^ 5
def Env.margin (e : Env) : ℝ := e.s ^ 100
def Env.dust (e : Env) : ℝ := e.s ^ 1000

structure Env.Valid (e : Env) : Prop where
  d_lo : 1000 ≤ (e.d : ℝ)
  s_pos : 0 < e.s
  s_hi : (e.d : ℝ) ^ 2 * e.s ≤ 1
  z_lo : 1 / e.s ^ 1000 ≤ e.zmin
  m_lo : e.zmin ≤ e.M
  eps_pos : 0 < e.eps
  eps_hi : e.eps * e.M ^ 10 ≤ 1

structure Cell (d : ℕ) where
  z : ℝ
  tag : Tags
  box : Rect d

structure Brick (d : ℕ) where
  active : Tag
  shift : Tags
  box : Rect d

def Cell.withH {d : ℕ} (x : Cell d) (h : ℝ) : Cell d :=
  { x with tag := fun i => if i = 0 then h else x.tag i }

structure GoodCell (e : Env) (x : Cell e.d) : Prop where
  z_lo : e.zmin ≤ x.z
  z_hi : x.z ≤ e.M
  tag_bdd (i : Tag) : |x.tag i| ≤ e.d
  near (i : Fin e.d) : |x.box.c i - x.z| ≤ e.dust
  lo (i : Fin e.d) : 1 / e.M ≤ x.box.w i
  hi (i : Fin e.d) : x.box.w i ≤ e.dust

structure GoodBrick (e : Env) (b : Brick e.d) : Prop where
  step : |b.shift b.active| = 1
  shift_bdd (i : Tag) : |b.shift i| ≤ 2 * e.d
  far (i : Fin e.d) : |b.box.c i| ≤ e.M
  lo (i : Fin e.d) : 1 / e.M ≤ b.box.w i
  hi (i : Fin e.d) : b.box.w i ≤ e.dust

structure CellCone (e : Env) (x : Cell e.d) (v : Momentum e.d) (t : ℝ := 0) : Prop where
  r0 : 0 ≤ v none
  tags (i : Tag) : |v (some (.inr i)) - v none * x.tag i| ≤ v none * ((1 - t) * e.eps / 2)
  ball (i : Fin e.d) : |v (some (.inl i)) - v none * x.box.c i| ≤ v none * (x.box.w i / 2)

def Brick.travel {d : ℕ} (b : Brick d) (v : Momentum d) : ℝ :=
  v (some (.inr b.active)) * b.shift b.active

structure BrickCone (e : Env) (b : Brick e.d) (v : Momentum e.d) : Prop where
  travel_nonneg : 0 ≤ b.travel v
  vertical : |v none - b.travel v * e.delta| ≤ b.travel v * e.delta * e.s ^ 10
  tags (i : Tag) : |v (some (.inr i)) - b.travel v * b.shift i| ≤
    b.travel v * e.eps * e.s ^ 10
  ball (i : Fin e.d) : |v (some (.inl i)) - b.travel v * b.box.c i| ≤
    b.travel v * (b.box.w i / 2)

def Cell.payload {d : ℕ} (x : Cell d) : ℝ :=
  x.box.vol / x.z ^ (d + 8)

structure Stock (d : ℕ) where
  C : Type
  cfin : Finite C
  cell : C → Cell d
  Y : Type
  yfin : Finite Y
  brick : Y → Brick d
  slot : Type
  sfin : Finite slot
  color : slot → C

def Stock.place {d : ℕ} (S : Stock d) (i : S.slot) : Cell d := S.cell (S.color i)

structure Fits (e : Env) (S : Stock e.d) : Prop where
  cells (c : S.C) : GoodCell e (S.cell c)
  bricks (y : S.Y) : GoodBrick e (S.brick y)
  tag_h (c : S.C) : (S.cell c).tag 0 = 0
  shift_h (y : S.Y) : (S.brick y).shift 0 = 0
  inhabited : Nonempty S.slot
  count_cell : Nat.card S.C ≤ e.M
  count_brick : Nat.card S.Y ≤ e.M
  count_slot : Nat.card S.slot ≤ e.M

abbrev Stock.Table {d : ℕ} (S : Stock d) := S.slot → S.slot → S.Y → ℤ
abbrev Stock.Scalar {d : ℕ} (S : Stock d) := S.slot → S.slot → ℤ

structure Gate {d : ℕ} (S : Stock d) (G : S.Table) : Prop where
  trit (z x : S.slot) (y : S.Y) : |G z x y| ≤ 1
  tags {z x : S.slot} {y : S.Y} : G z x y ≠ 0 →
    ∀ i : Tag, (S.place z).tag i - (S.place x).tag i = (S.brick y).shift i

structure IsScalar {d : ℕ} (S : Stock d) (u : S.Scalar) : Prop where
  trit (z x : S.slot) : |u z x| ≤ 1
  row {z x x' : S.slot} : u z x ≠ 0 → u z x' ≠ 0 → x = x'
  col {z z' x : S.slot} : u z x ≠ 0 → u z' x ≠ 0 → z = z'
  color {z x : S.slot} : u z x ≠ 0 → S.color z = S.color x

def Stock.identity {d : ℕ} (S : Stock d) : S.Scalar := fun z x => if z = x then 1 else 0
def Stock.mul {d : ℕ} (S : Stock d) (u v : S.Scalar) : S.Scalar := fun z x => ∑ᶠ i, u z i * v i x
def Stock.post {d : ℕ} (S : Stock d) (u : S.Scalar) (G : S.Table) : S.Table :=
  fun z x y => ∑ᶠ i, u z i * G i x y
def Stock.pre {d : ℕ} (S : Stock d) (G : S.Table) (u : S.Scalar) : S.Table :=
  fun z x y => ∑ᶠ i, G z i y * u i x

def Missing (e : Env) (S : Stock e.d) (G : S.Table) : Prop :=
  ∀ z x y h, |h| ≤ 1 →
  ∀ p q, CellCone e ((S.place x).withH h) p →
    BrickCone e (S.brick y) q →
    CellCone e ((S.place z).withH h) (p + q) → (p + q) none = 1 →
    G z x y = 0

structure Vote (e : Env) (S : Stock e.d) (F G : S.Table) (z x : S.slot) (v y : S.Y) (c : ℤ) : Prop where
  agrees (i : S.slot) : F z i v ≠ 0 → G i x y ≠ 0 → F z i v * G i x y = c
  apart (i j : S.slot) : i ≠ j → F z i v ≠ 0 → G i x y ≠ 0 → F z j v ≠ 0 → G j x y ≠ 0 →
    (S.place i).box.Apart (S.place j).box
  cover : c ≠ 0 → ∀ h : ℝ, |h| ≤ 1 →
    ∀ p q r : Momentum e.d,
      CellCone e ((S.place x).withH h) p e.guard →
      BrickCone e (S.brick y) q → BrickCone e (S.brick v) r →
      CellCone e ((S.place z).withH h) (p + q + r) e.guard →
      (p + q + r) none = 1 →
      ∃ i : S.slot, F z i v ≠ 0 ∧ G i x y ≠ 0 ∧ CellCone e ((S.place i).withH h) (p + q)

def Square (e : Env) (S : Stock e.d) (F G F' G' : S.Table) : Prop :=
  ∀ z x v y, ∃ c : ℤ, Vote e S F G z x v y c ∧ Vote e S F' G' z x y v c

/-- Verbatim closure laws from OAI Housing/Closure bundled with
Missing/Vote/Square preservation under scalar negation, identity, and multiplication. -/
def WaveCHousingClosure : Prop :=
  ∀ (d : ℕ) (S : Stock d),
    (∀ (u v : S.Scalar) (z x : S.slot),
      S.mul u v z x ≠ 0 → ∃ i : S.slot, u z i ≠ 0 ∧ v i x ≠ 0) ∧
    (∀ (u : S.Scalar) (G : S.Table) (z x : S.slot) (y : S.Y),
      S.post u G z x y ≠ 0 → ∃ i : S.slot, u z i ≠ 0 ∧ G i x y ≠ 0) ∧
    (∀ (G : S.Table) (u : S.Scalar) (z x : S.slot) (y : S.Y),
      S.pre G u z x y ≠ 0 → ∃ i : S.slot, G z i y ≠ 0 ∧ u i x ≠ 0) ∧
    (∀ (u : S.Scalar) (z x : S.slot), IsScalar S u → u z x ≠ 0 → S.place z = S.place x) ∧
    (∀ (u v : S.Scalar) (z i x : S.slot), IsScalar S u → u z i ≠ 0 → S.mul u v z x = u z i * v i x) ∧
    (∀ (u v : S.Scalar) (z i x : S.slot), IsScalar S u → u i x ≠ 0 → S.mul v u z x = v z i * u i x) ∧
    (∀ (u : S.Scalar) (G : S.Table) (z i x : S.slot) (y : S.Y),
      IsScalar S u → u z i ≠ 0 → S.post u G z x y = u z i * G i x y) ∧
    (∀ (u : S.Scalar) (G : S.Table) (z i x : S.slot) (y : S.Y),
      IsScalar S u → u i x ≠ 0 → S.pre G u z x y = G z i y * u i x) ∧
    (∀ (u v : S.Scalar), IsScalar S u → IsScalar S v → IsScalar S (S.mul u v)) ∧
    (∀ (u : S.Scalar), IsScalar S u → IsScalar S (-u)) ∧
    IsScalar S 0 ∧
    IsScalar S S.identity ∧
    Gate S 0 ∧
    (∀ (G : S.Table), Gate S G → Gate S (-G)) ∧
    (∀ (G : S.Table) (u : S.Scalar), Gate S G → IsScalar S u → Gate S (S.post u G)) ∧
    (∀ (G : S.Table) (u : S.Scalar), Gate S G → IsScalar S u → Gate S (S.pre G u)) ∧
    (∀ (u v w : S.Scalar), IsScalar S u → IsScalar S v → IsScalar S w →
      S.mul (S.mul u v) w = S.mul u (S.mul v w)) ∧
    (∀ (u : S.Scalar), S.mul S.identity u = u ∧ S.mul u S.identity = u)

end Conjectures.Bsd.UpperWaveCV1.Housing
