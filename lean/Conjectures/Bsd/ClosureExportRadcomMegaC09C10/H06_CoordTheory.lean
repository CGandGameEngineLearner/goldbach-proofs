import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H01_Common

/-!
Faithful explicit signature export for `Coh.CoordTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`C03/Lit/{DivFilter,Bill,Budget,Mold,Zone,Zonal,Reading,Lit,Coords,Upgrade,CoordTheory}.lean`.
-/
noncomputable section
namespace Conjectures.Bsd.RadcomMegaC09C10
open Filter Set Topology
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-- Eventually for sufficiently divisible positive `D` (`C03/Lit/DivFilter.lean:10`). -/
def divFilter : Filter ℕ where
  sets := {s | ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → n ∣ D → D ∈ s}
  univ_sets := ⟨1, Nat.zero_lt_one, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨n, hn, h⟩ hst
    exact ⟨n, hn, fun _ h₁ h₂ => hst (h _ h₁ h₂)⟩
  inter_sets := by
    rintro s t ⟨m, hm, h⟩ ⟨n, hn, g⟩
    exact ⟨m * n, Nat.mul_pos hm hn, fun D hD h' =>
      ⟨h D hD (Nat.dvd_trans (Nat.dvd_mul_right ..) h'),
       g D hD (Nat.dvd_trans (Nat.dvd_mul_left ..) h')⟩⟩

/-- Indistinguishable absolute values over `g : Ground` (`C03/Lit/Bill.lean:51`). -/
def groundSame : Ground → ∀ {r : RP}, SeedC03.Abs r → SeedC03.Abs r → Prop
  | ⊤, _, v, w => v = w
  | (F : NF), _, v, w => v.restr F = w.restr F

/-- A bill of local allowances (`C03/Lit/Bill.lean:67`). -/
structure Bill where
  fn : (r : RP) → SeedC03.Abs r → ℝ
  cofinite : ∀ᶠ r in Filter.cofinite, ∀ v, fn r v = 0
  field : ∃ F : NF, ∀ ⦃r v w⦄, AV.restr v F = AV.restr w F → fn r v = fn r w

namespace Bill

def Over (d : Bill) (g : Ground) : Prop :=
  ∀ ⦃r⦄ ⦃v w : SeedC03.Abs r⦄, groundSame g v w → d.fn r v = d.fn r w

def zero : Bill := ⟨fun _ _ => 0, by simp, ⟨⊥, fun _ _ _ _ => rfl⟩⟩

def zip (f : ℝ → ℝ → ℝ) (z : f 0 0 = 0) (a b : Bill) : Bill where
  fn r v := f (a.fn r v) (b.fn r v)
  cofinite := by
    filter_upwards [a.cofinite, b.cofinite] with r ha hb v
    rw [ha, hb, z]
  field := by
    rcases a.field with ⟨Fa, ha⟩
    rcases b.field with ⟨Fb, hb⟩
    refine ⟨⟨Fa.field ⊔ Fb.field, by
      have : FiniteDimensional ℚ Fa.field := Fa.fd
      have : FiniteDimensional ℚ Fb.field := Fb.fd
      infer_instance⟩, fun r v w e => ?_⟩
    have ea : AV.restr v Fa = AV.restr w Fa := by
      have hle : Fa ≤ ⟨Fa.field ⊔ Fb.field, by
        have : FiniteDimensional ℚ Fa.field := Fa.fd
        have : FiniteDimensional ℚ Fb.field := Fb.fd
        infer_instance⟩ := le_sup_left
      exact AV.restr_mono hle e
    have eb : AV.restr v Fb = AV.restr w Fb := by
      have hle : Fb ≤ ⟨Fa.field ⊔ Fb.field, by
        have : FiniteDimensional ℚ Fa.field := Fa.fd
        have : FiniteDimensional ℚ Fb.field := Fb.fd
        infer_instance⟩ := le_sup_right
      exact AV.restr_mono hle e
    exact congrArg₂ f (ha ea) (hb eb)

def add (a b : Bill) : Bill := zip (· + ·) (by simp) a b
def smul (c : ℝ) (a : Bill) : Bill :=
  ⟨fun r v => c * a.fn r v,
   by filter_upwards [a.cofinite] with r hr v; simp [hr v],
   by rcases a.field with ⟨F, hF⟩; exact ⟨F, fun _ _ _ e => by simp [hF e]⟩⟩
def nonneg (a : Bill) : Prop := ∀ r v, 0 ≤ a.fn r v
def localDeg (a : Bill) (r : RP) : ℝ :=
  let F := a.field.choose
  ∑ s : Sector F r, s.weight * a.fn r s.lift
def deg (a : Bill) : ℝ := ∑' r, a.localDeg r

def atRP (r : RP) : Bill :=
  ⟨fun q _ => by classical exact if q = r then 1 else 0,
   by
     filter_upwards [eventually_cofinite_ne r] with q hq _
     classical exact if_neg hq,
   ⟨⊥, fun _ _ _ _ => rfl⟩⟩

end Bill

namespace Budget

def dsq (D : ℕ) : ℝ := (D : ℝ) ^ 2

def Based (g : Ground) (s : ℕ → Set KB) : Prop :=
  ∃ F : NF, (F : Ground) ≤ g ∧ ∀ᶠ D in divFilter, s D ⊆ F

def Covers (b : Bill) (x : KB) : Prop :=
  ∀ ⦃r⦄ (v : SeedC03.Abs r), v.abs x ≤ Real.exp (b.fn r v)

def Pays (d : Bill) (s : ℕ → Set KB) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter,
    ∃ e : Bill, e.nonneg ∧ e.deg ≤ ε ∧ ∀ x ∈ s D, Covers (Bill.smul (dsq D) (Bill.add d e)) x

def entries {m n : ℕ → Type*} (A : ∀ D, Matrix (m D) (n D) KB) (D : ℕ) : Set KB :=
  {x | ∃ i j, A D i j = x}

end Budget

/-- Matrix-shape descriptors (`C03/Lit/Mold.lean:11`). -/
inductive Mold : Type
  | one
  | block
  | atom (g : ℕ) (n : ℕ → ℕ) (e : (D : ℕ) → Matrix (Fin (n D)) (Fin (n D)) KB)
  | add (X Y : Mold)
  | mul (X Y : Mold)

namespace Mold
open scoped Kronecker

def grade : Mold → ℕ :=
  Mold.rec 0 1 (fun g _ _ => g) (fun _ _ g _ => g) (fun _ _ g h => g + h)

def ix : Mold → ℕ → Type :=
  Mold.rec
    (fun _ => Unit)
    (fun D => Fin (D ^ 2))
    (fun _ n _ D => Fin (n D))
    (fun _ _ X Y D => X D ⊕ Y D)
    (fun _ _ X Y D => X D × Y D)

instance (X : Mold) (D : ℕ) : Fintype (X.ix D) :=
  Mold.rec (motive := fun Y => Fintype (Y.ix D))
    (inferInstanceAs (Fintype Unit))
    (inferInstanceAs (Fintype (Fin _)))
    (fun _ _ _ => inferInstanceAs (Fintype (Fin _)))
    (fun Y Z _ _ => inferInstanceAs (Fintype (Y.ix D ⊕ Z.ix D)))
    (fun Y Z _ _ => inferInstanceAs (Fintype (Y.ix D × Z.ix D))) X

instance (X : Mold) (D : ℕ) : DecidableEq (X.ix D) :=
  Mold.rec (motive := fun Y => DecidableEq (Y.ix D))
    (inferInstanceAs (DecidableEq Unit))
    (inferInstanceAs (DecidableEq (Fin _)))
    (fun _ _ _ => inferInstanceAs (DecidableEq (Fin _)))
    (fun Y Z _ _ => inferInstanceAs (DecidableEq (Y.ix D ⊕ Z.ix D)))
    (fun Y Z _ _ => inferInstanceAs (DecidableEq (Y.ix D × Z.ix D))) X

abbrev Mat (X Y : Mold) := (D : ℕ) → Matrix (Y.ix D) (X.ix D) KB

def id : (X : Mold) → X.Mat X :=
  Mold.rec (fun _ => 1) (fun _ => 1) (fun _ _ e => e)
    (fun _ _ e f D => Matrix.fromBlocks (e D) 0 0 (f D))
    (fun _ _ e f D => e D ⊗ₖ f D)

namespace Mat
variable {X Y Z T : Mold}
def comp (B : Y.Mat Z) (A : X.Mat Y) : X.Mat Z := fun D => B D * A D
def ten (A : X.Mat Y) (B : Z.Mat T) : (Mold.mul X Z).Mat (Mold.mul Y T) :=
  fun D => A D ⊗ₖ B D
def pair (A : X.Mat Y) (B : X.Mat Z) : X.Mat (Mold.add Y Z) :=
  fun D => Matrix.fromRows (A D) (B D)
def copair (A : X.Mat Z) (B : Y.Mat Z) : (Mold.add X Y).Mat Z :=
  fun D => Matrix.fromCols (A D) (B D)
def perm (e : (D : ℕ) → X.ix D ≃ Y.ix D) : X.Mat Y :=
  fun D => (X.id D).submatrix (e D).symm (fun x => x)
end Mat

def fst (X Y : Mold) : (Mold.add X Y).Mat X := Mat.copair X.id 0
def snd (X Y : Mold) : (Mold.add X Y).Mat Y := Mat.copair 0 Y.id
def swap (X Y : Mold) : (Mold.mul X Y).Mat (Mold.mul Y X) :=
  Mat.perm fun _ => Equiv.prodComm _ _
def lunit (X : Mold) : (Mold.mul Mold.one X).Mat X :=
  Mat.perm fun _ => Equiv.punitProd _
def runit (X : Mold) : (Mold.mul X Mold.one).Mat X :=
  Mat.perm fun _ => Equiv.prodPUnit _
def assoc (X Y Z : Mold) :
    (Mold.mul (Mold.mul X Y) Z).Mat (Mold.mul X (Mold.mul Y Z)) :=
  Mat.perm fun _ => Equiv.prodAssoc _ _ _
def num (x : ℕ → KB) : Mat Mold.one Mold.one :=
  fun D => Matrix.of fun _ _ => x D

def Fits (k : ℕ) (n : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ D in divFilter, n D ≤ C * (D ^ 2) ^ k

def Good (g : Ground) : Mold → Prop :=
  Mold.rec True True
    (fun k n e => Fits k n ∧ Budget.Based g (Budget.entries e) ∧
      Budget.Pays Bill.zero (Budget.entries e) ∧
      ∀ᶠ D in divFilter, e D * e D = e D)
    (fun X Y h k => h ∧ k ∧ X.grade = Y.grade)
    (fun _ _ h k => h ∧ k)

structure Mat.Good {X Y : Mold} (g : Ground) (A : X.Mat Y) : Prop where
  src : X.Good g
  tgt : Y.Good g
  grade : X.grade = Y.grade
  based : Budget.Based g (Budget.entries A)
  left : ∀ᶠ D in divFilter, Y.id D * A D = A D
  right : ∀ᶠ D in divFilter, A D * X.id D = A D

structure Mat.Global {X Y : Mold} (g : Ground) (A : X.Mat Y) : Prop extends A.Good g where
  paid : ∃ d, Budget.Pays d (Budget.entries A)

def Mat.rate {X Y : Mold} (A : X.Mat Y) (D : ℕ) : ℝ :=
  ((A D).rank : ℝ) / Budget.dsq D ^ X.grade

end Mold

/-- Clopen subset of absolute values at a rational place (`C03/Lit/Zone.lean:15`). -/
structure Zone (r : RP) where
  carrier : Set (SeedC03.Abs r)
  field : ∃ F : NF, ∀ ⦃v w : SeedC03.Abs r⦄,
    v.restr F = w.restr F → (v ∈ carrier ↔ w ∈ carrier)

namespace Zone
variable {r : RP}

instance : SetLike (Zone r) (SeedC03.Abs r) :=
  ⟨carrier, by rintro ⟨⟩ ⟨⟩ e; cases e; rfl⟩
instance : PartialOrder (Zone r) := PartialOrder.lift _ SetLike.coe_injective
instance : Top (Zone r) := ⟨⟨Set.univ, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Bot (Zone r) := ⟨⟨∅, ⊥, fun _ _ _ => Iff.rfl⟩⟩

def zip (f : Prop → Prop → Prop) (S T : Zone r) : Zone r where
  carrier := {v | f (v ∈ S) (v ∈ T)}
  field := by
    rcases S.field with ⟨Fs, hs⟩
    rcases T.field with ⟨Ft, ht⟩
    refine ⟨⟨Fs.field ⊔ Ft.field, by
      have : FiniteDimensional ℚ Fs.field := Fs.fd
      have : FiniteDimensional ℚ Ft.field := Ft.fd
      infer_instance⟩, fun v w e => ?_⟩
    have es : AV.restr v Fs = AV.restr w Fs :=
      AV.restr_mono (show Fs ≤ ⟨Fs.field ⊔ Ft.field, by
        have : FiniteDimensional ℚ Fs.field := Fs.fd
        have : FiniteDimensional ℚ Ft.field := Ft.fd
        infer_instance⟩ from le_sup_left) e
    have et : AV.restr v Ft = AV.restr w Ft :=
      AV.restr_mono (show Ft ≤ ⟨Fs.field ⊔ Ft.field, by
        have : FiniteDimensional ℚ Fs.field := Fs.fd
        have : FiniteDimensional ℚ Ft.field := Ft.fd
        infer_instance⟩ from le_sup_right) e
    exact iff_of_eq (congrArg₂ f (propext (hs es)) (propext (ht et)))

def inf (S T : Zone r) : Zone r := zip And S T
def sup (S T : Zone r) : Zone r := zip Or S T
def compl (S : Zone r) : Zone r := ⟨{v | v ∉ S}, by rcases S.field with ⟨F, h⟩; exact ⟨F, fun _ _ e => not_congr (h e)⟩⟩
def Has (S : Zone r) {q : RP} (v : SeedC03.Abs q) : Prop :=
  ∃ e : q = r, (e ▸ v : SeedC03.Abs r) ∈ S

def bill (S : Zone r) : Bill where
  fn _ u := by classical exact if S.Has u then 1 else 0
  cofinite := by
    filter_upwards [eventually_cofinite_ne r] with q h u
    classical exact if_neg (fun p => h p.choose)
  field := by
    rcases S.field with ⟨F, hF⟩
    refine ⟨F, fun q u u' e => ?_⟩
    classical
    refine if_congr ?_ rfl rfl
    by_cases hq : q = r
    · subst q
      exact ⟨fun ⟨_, hp⟩ => ⟨rfl, (hF e).mp hp⟩, fun ⟨_, hp⟩ => ⟨rfl, (hF e).mpr hp⟩⟩
    · simp [Has, hq]

def weight (S : Zone r) : ℝ := S.bill.deg

end Zone

namespace Coh

/-- Sector projection kit (`C03/Lit/Zonal.lean:20`). -/
structure ZoneKit (W : SeedC03.Coh) [W.Here] where
  pr {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr
  on {r} (S : Zone r) (A) : Arr.On (pr S A) A A
  natural {r A B f} (S : Zone r) :
    (W.place r).Local A → (W.place r).Local B →
    Arr.On f A B → Arr.comp (pr S B) f = Arr.comp f (pr S A)
  left {r A} (S : Zone r) :
    (W.place r).Local A → ∀ B, pr S (A * B) = pr S A * B.id
  right {r B} (S : Zone r) :
    (W.place r).Local B → ∀ A, pr S (A * B) = A.id * pr S B
  top {r A} : (W.place r).Local A → pr (⊤ : Zone r) A = A.id
  bot {r A} : (W.place r).Local A → pr (⊥ : Zone r) A = A.zero A
  inf {r A} (S T : Zone r) :
    (W.place r).Local A → pr (Zone.inf S T) A = Arr.comp (pr S A) (pr T A)
  sup {r A} {S T : Zone r} :
    (W.place r).Local A → Disjoint (S.carrier) (T.carrier) →
    pr (Zone.sup S T) A = pr S A + pr T A
  charge_tape {r} (S : Zone r) {h : ℝ} : 0 ≤ h →
    W.charge (pr S ((W.place r).tape h)).im = S.weight * h

class Zonal (W : SeedC03.Coh) extends W.Here where
  kit : @ZoneKit W toHere

/-- Matrix reading (`C03/Lit/Reading.lean:11`). -/
structure Reading (W : SeedC03.Coh) (ob : Mold → Prop)
    (adm : {X Y : Mold} → X.Mat Y → Prop) where
  obj : Mold → W.C.Ob
  obj_one : obj Mold.one = 1
  obj_add (X Y) : obj (Mold.add X Y) = Ob.plus (obj X) (obj Y)
  obj_mul (X Y) : obj (Mold.mul X Y) = obj X * obj Y
  neutral {X} : ob X → W.Neutral (obj X)
  map {X Y : Mold} : X.Mat Y → W.G.Arr
  map_on {X Y : Mold} (A : X.Mat Y) : Arr.On (map A) (W.η.ob (obj X)) (W.η.ob (obj Y))
  map_id {X} : ob X → map X.id = (W.η.ob (obj X)).id
  map_add {X Y : Mold} {A B : X.Mat Y} : adm A → adm B → map (A + B) = map A + map B
  map_comp {X Y Z : Mold} {B : Y.Mat Z} {A : X.Mat Y} :
    adm B → adm A → map (Mold.Mat.comp B A) = Arr.comp (map B) (map A)
  map_ten {X Y Z T : Mold} {A : X.Mat Y} {B : Z.Mat T} :
    adm A → adm B → map (Mold.Mat.ten A B) = map A * map B
  map_fst {X Y} : ob X → ob Y → X.grade = Y.grade →
    map (Mold.fst X Y) = (W.η.ob (obj X)).fst (W.η.ob (obj Y))
  map_snd {X Y} : ob X → ob Y → X.grade = Y.grade →
    map (Mold.snd X Y) = (W.η.ob (obj X)).snd (W.η.ob (obj Y))
  map_swap {X Y} : ob X → ob Y →
    map (Mold.swap X Y) = (W.η.ob (obj X)).swap (W.η.ob (obj Y))
  map_lunit {X} : ob X → map (Mold.lunit X) = (W.η.ob (obj X)).id
  map_runit {X} : ob X → map (Mold.runit X) = (W.η.ob (obj X)).id
  map_assoc {X Y Z} : ob X → ob Y → ob Z →
    map (Mold.assoc X Y Z) = (W.η.ob (obj X) * W.η.ob (obj Y) * W.η.ob (obj Z)).id
  ultra : Ultrafilter ℕ
  ultra_le : (ultra : Filter ℕ) ≤ divFilter
  rank {X Y : Mold} {A : X.Mat Y} :
    adm A → Tendsto A.rate ultra (𝓝 (len (map A)))

/-- Line twist system (`C03/Lit/Lit.lean:10`). -/
structure Twist (W : SeedC03.Coh) (g : Ground) where
  line : Bill → W.C.Ob
  isLine {d} : d.Over g → W.Line (line d)
  line_zero : line Bill.zero = 1
  line_add {d e} : d.Over g → e.Over g → line (Bill.add d e) = line d * line e
  monotone {d e} : d.Over g → e.Over g → (∀ r v, d.fn r v ≤ e.fn r v) →
    W.Below (line d) (line e)
  d_line {d} : d.Over g → W.d (line d) = d.deg
  cover {d e} : d.Over g → e.Over g → (∀ r v, max (d.fn r v) (e.fn r v) = 0) →
    (W.incl (line d) 1).im ⊔ (W.incl (line e) 1).im = (1 : W.C.Ob).full

/-- Literal coordinates over a ground (`C03/Lit/Lit.lean:22`). -/
structure Lit (W : SeedC03.Coh) (g : Ground) extends
    Reading W (Mold.Good g) (fun A => A.Global g), Twist W g where
  integral {X Y : Mold} {A : X.Mat Y} {d : Bill} :
    A.Good g → d.Over g → Budget.Pays d (Budget.entries A) →
    W.Integral (obj X) (line d * obj Y) (map A)

structure MapPreservesLit {W V : SeedC03.Coh} [W.Strict] [V.Strict] (F : W.Map V)
    {g : Ground} (L : Lit W g) (M : Lit V g) : Prop where
  ultra : L.ultra = M.ultra
  obj {X} : X.Good g → F.c.ob (L.obj X) = M.obj X
  map {X Y : Mold} {A : X.Mat Y} : A.Global g → F.g.arr (L.map A) = M.map A
  line {d : Bill} : d.Over g → F.c.ob (L.line d) = M.line d

/-- Compatibility of literal coordinates with places, projectors, and scalars (`C03/Lit/Coords.lean:11`). -/
structure LitAgrees {W : SeedC03.Coh} [Zonal W] [W.Linear KB] (L : Lit W ⊤) : Prop where
  line (r : RP) (t : ℝ) : L.line (Bill.smul t (Bill.atRP r)) = (W.place r).line t
  project {r : RP} (S : Zone r) {h : ℝ} : 0 ≤ h →
    ((@Zonal.kit W _).pr S ((W.place r).tape h)).im =
      W.bandCut ((W.place r).line (-h)) 1 (L.line (Bill.smul (-h) (Zone.compl S).bill))
  scalar (x : KB) : L.map (Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x

class Coords (W : SeedC03.Coh) extends Zonal W, W.Linear KB where
  coords : Lit W ⊤
  agrees : @LitAgrees W toZonal toLinear coords

class MapZonal {W V : SeedC03.Coh} [Zonal W] [Zonal V] (F : W.Map V) : Prop
    extends F.Here where
  pr {r : RP} (S : Zone r) {A : W.C.Ob} : (W.place r).Local A →
    F.c.arr ((@Zonal.kit W _).pr S A) = (@Zonal.kit V _).pr S (F.c.ob A)

class MapCoords {W V : SeedC03.Coh} [Coords W] [Coords V] (F : W.Map V) : Prop
    extends MapZonal F, F.Linear KB where
  lit : MapPreservesLit F (@Coords.coords W _) (@Coords.coords V _)

/-- Upgrade data for `Here` over `Core` (`C03/Lit/Upgrade.lean:16`). -/
structure HereData (W : SeedC03.Coh) where
  places : RP → W.Place
  weight (r) : (places r).weight = 1
  extended (r) : (places r).Extended
  coprime {r q} : r ≠ q → (places r).Coprime (places q)

def HereData.here {W : SeedC03.Coh} [W.Core] (d : HereData W) : W.Here where
  places := d.places
  weight := d.weight
  extended := d.extended
  coprime := d.coprime

/-- Upgrade data for `Coords` over `Here` (`C03/Lit/Upgrade.lean:34`). -/
structure AddCoords (W : SeedC03.Coh) [W.Here] where
  kit : ZoneKit W
  linear : W.Linear KB
  lit : Lit W ⊤
  agrees : @LitAgrees W ⟨kit⟩ linear lit

def AddCoords.coords {W : SeedC03.Coh} [W.Here] (d : AddCoords W) : Coords W where
  toZonal := ⟨d.kit⟩
  toLinear := d.linear
  coords := d.lit
  agrees := d.agrees

/-- Upgrade data for `Coords` over `Core` (`C03/Lit/Upgrade.lean:47`). -/
structure CoordsData (W : SeedC03.Coh) [W.Core] where
  here : HereData W
  more : @AddCoords W here.here

def CoordsData.coords {W : SeedC03.Coh} [W.Core] (d : CoordsData W) : Coords W :=
  letI := d.here.here
  d.more.coords

/-- Literal coordinates installation and transport theory (`C03/Lit/CoordTheory.lean:8`). -/
class CoordTheory : Prop where
  install {W : SeedC03.Coh} [W.Here] (L : Lit W ⊤) :
    (∀ r (t : ℝ), L.line (Bill.smul t (Bill.atRP r)) = (W.place r).line t) →
    ∃ d : AddCoords W, @Coords.coords W d.coords = L
  install_dense {W : SeedC03.Coh} [W.Core] [W.Dense] [W.Trimmed] [W.TorComplete] (L : Lit W ⊤) :
    ∃ d : CoordsData W, @Coords.coords W d.coords = L
  map_here {W V : SeedC03.Coh} [W.Here] [V.Here] [W.Dense] (F : W.Map V) :
    (∀ r t, F.c.ob ((W.place r).line t) = (V.place r).line t) → F.Here
  map_coords {W V : SeedC03.Coh} [Coords W] [Coords V] (F : W.Map V) [F.Here] :
    MapPreservesLit F (@Coords.coords W _) (@Coords.coords V _) → MapCoords F
  push_here {W V : SeedC03.Coh} [W.Here] [V.Core] [W.Dense] [V.Dense] [V.TorComplete]
    (F : W.Strong V) :
    ∃ d : HereData V, @SeedC03.Coh.Map.Here W V _ d.here F.toMap
  push_lit {W V : SeedC03.Coh} [W.Core] [V.Core] (F : W.Strong V)
    {g : Ground} (L : Lit W g) :
    ∃ M : Lit V g, MapPreservesLit F.toMap L M
  trim_lit {W V : SeedC03.Coh} [W.Core] [V.Core] [W.Dense] [W.Trimmed]
    (F : W.Strong V) [F.Trim] {g : Ground} (M : Lit V g) :
    ∃ L : Lit W g, MapPreservesLit F.toMap L M

end Coh
end Conjectures.Bsd.RadcomMegaC09C10
