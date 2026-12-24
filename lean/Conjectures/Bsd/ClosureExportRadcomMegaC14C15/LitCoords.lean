import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC14C15a
import Conjectures.Bsd.ClosureExportRadcomBook2Keep

/-!
Faithful signature-only mirror of C03/Lit/{Bill,Budget,Mold,Zone,Zonal,Reading,Lit,Coords}.lean
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower (divFilter)
open scoped Kronecker

namespace Ground

/-- Indistinguishable over a ground field. -/
def Same {r : RP} : Ground → Abs r → Abs r → Prop
  | ⊤, v, w => v = w
  | (F : NF), v, w => v.restr F = w.restr F

end Ground

/-- A bill of allowances (real Arakelov divisor). -/
structure Bill where
  fn : (r : RP) → Abs r → ℝ
  cofinite : ∀ᶠ r in Filter.cofinite, ∀ v, fn r v = 0
  field : ∃ F : NF, ∀ ⦃r v w⦄, AV.restr v F = AV.restr w F → fn r v = fn r w

namespace Bill

instance : CoeFun Bill (fun _ => ∀ {r}, Abs r → ℝ) := ⟨fun d {_} => d.fn _⟩

def Over (d : Bill) (g : Ground) : Prop :=
  ∀ ⦃r⦄ ⦃v w : Abs r⦄, Ground.Same g v w → d v = d w

lemma fn_injective : Function.Injective fn := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

private lemma over_zip_field (a b : Bill) :
    ∃ F : NF, (∀ {r : RP} ⦃v w : Abs r⦄, AV.restr v F = AV.restr w F → a v = a w) ∧
      (∀ {r : RP} ⦃v w : Abs r⦄, AV.restr v F = AV.restr w F → b v = b w) := by
  obtain ⟨Fa, ha⟩ := a.field
  obtain ⟨Fb, hb⟩ := b.field
  refine ⟨Fa ⊔ Fb, ?_, ?_⟩
  · intro r v w e; exact ha (AV.restr_mono le_sup_left e)
  · intro r v w e; exact hb (AV.restr_mono le_sup_right e)

def zip (f : ℝ → ℝ → ℝ) (z : f 0 0 = 0) (a b : Bill) : Bill where
  fn _ v := f (a v) (b v)
  cofinite := by
    filter_upwards [a.cofinite, b.cofinite] with r ha hb v
    rw [ha, hb, z]
  field := by
    obtain ⟨F, ha, hb⟩ := over_zip_field a b
    exact ⟨F, fun _ _ _ e => congrArg₂ f (ha e) (hb e)⟩

instance : Zero Bill := ⟨⟨fun _ _ => 0, by simp, ⟨⊥, fun _ _ _ _ => rfl⟩⟩⟩
instance : Add Bill := ⟨zip (· + ·) (by simp)⟩
instance : Sub Bill := ⟨zip (· - ·) (by simp)⟩
instance : Max Bill := ⟨zip (· ⊔ ·) (by simp)⟩
instance : Min Bill := ⟨zip (· ⊓ ·) (by simp)⟩
instance : Neg Bill := ⟨zip (fun _ x => -x) (by simp) 0⟩
instance : SMul ℕ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩
instance : SMul ℤ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩
instance : SMul ℝ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩

instance : AddCommGroup Bill :=
  fn_injective.addCommGroup _ rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

instance : Module ℝ Bill :=
  Function.Injective.module _ (AddMonoidHom.mk' fn fun _ _ => rfl)
    fn_injective (by intros; rfl)

instance : PartialOrder Bill where
  le a b := ∀ ⦃r⦄ (v : Abs r), a v ≤ b v
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ v := le_trans (h v) (k v)
  le_antisymm _ _ h k := fn_injective (by funext r v; exact le_antisymm (h v) (k v))

instance : DistribLattice Bill :=
  fn_injective.distribLattice _ Iff.rfl Iff.rfl (by intros; rfl) (by intros; rfl)

/-- Indicator bill over a rational place. -/
def atRP (r : RP) : Bill where
  fn q _ := if q = r then 1 else 0
  cofinite := by
    filter_upwards [Filter.eventually_cofinite_ne r] with q h v
    simp [h]
  field := ⟨⊥, fun _ _ _ _ => rfl⟩

def localDeg (a : Bill) (r : RP) : ℝ :=
  ∑ s : Sector a.field.choose r, s.weight * a s.lift

def deg (a : Bill) : ℝ := ∑' r, a.localDeg r

end Bill

namespace Budget

def dsq (D : ℕ) : ℝ := (D : ℝ) ^ 2

def Based (g : Ground) (s : ℕ → Set KB) : Prop :=
  ∃ F : NF, (F : Ground) ≤ g ∧ ∀ᶠ D in divFilter, s D ⊆ (F : Set KB)

def Covers (b : Bill) (x : KB) : Prop :=
  ∀ ⦃r⦄ (v : Abs r), v.abs x ≤ Real.exp (b v)

def Pays (d : Bill) (s : ℕ → Set KB) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter,
    ∃ e : Bill, 0 ≤ e ∧ e.deg ≤ ε ∧ ∀ x ∈ s D, Covers (dsq D • (d + e)) x

def entries {m n : ℕ → Type*} (A : ∀ D, Matrix (m D) (n D) KB) (D : ℕ) : Set KB :=
  {x | ∃ i j, A D i j = x}

end Budget

/-- Matrix mold for literal coordinates. -/
inductive Mold : Type
  | one
  | block
  | atom (g : ℕ) (n : ℕ → ℕ) (e : (D : ℕ) → Matrix (Fin (n D)) (Fin (n D)) KB)
  | add (X Y : Mold)
  | mul (X Y : Mold)

namespace Mold

instance : One Mold := ⟨one⟩
instance : Add Mold := ⟨add⟩
instance : Mul Mold := ⟨mul⟩

def grade : Mold → ℕ :=
  Mold.rec 0 1 (fun g _ _ => g) (fun _ _ g _ => g) (fun _ _ g h => g + h)

def ix : Mold → ℕ → Type :=
  Mold.rec
    (fun _ => Unit)
    (fun D => Fin (D ^ 2))
    (fun _ n _ D => Fin (n D))
    (fun _ _ X Y D => X D ⊕ Y D)
    (fun _ _ X Y D => X D × Y D)

instance ixFintype (X : Mold) (D : ℕ) : Fintype (X.ix D) :=
  Mold.rec (motive := fun Y => Fintype (Y.ix D))
    (inferInstanceAs (Fintype Unit))
    (inferInstanceAs (Fintype (Fin _)))
    (fun _ _ _ => inferInstanceAs (Fintype (Fin _)))
    (fun Y Z _ _ => inferInstanceAs (Fintype (Y.ix D ⊕ Z.ix D)))
    (fun Y Z _ _ => inferInstanceAs (Fintype (Y.ix D × Z.ix D))) X

instance ixDecEq (X : Mold) (D : ℕ) : DecidableEq (X.ix D) :=
  Mold.rec (motive := fun Y => DecidableEq (Y.ix D))
    (inferInstanceAs (DecidableEq Unit))
    (inferInstanceAs (DecidableEq (Fin _)))
    (fun _ _ _ => inferInstanceAs (DecidableEq (Fin _)))
    (fun Y Z _ _ => inferInstanceAs (DecidableEq (Y.ix D ⊕ Z.ix D)))
    (fun Y Z _ _ => inferInstanceAs (DecidableEq (Y.ix D × Z.ix D))) X

abbrev Mat (X Y : Mold) := (D : ℕ) → Matrix (Y.ix D) (X.ix D) KB

def id : (X : Mold) → Mat X X :=
  Mold.rec (fun _ => 1) (fun _ => 1) (fun _ _ e => e)
    (fun _ _ e f D => Matrix.fromBlocks (e D) 0 0 (f D))
    (fun _ _ e f D => e D ⊗ₖ f D)

variable {X Y Z T : Mold}

namespace Mat

def comp (B : Mat Y Z) (A : Mat X Y) : Mat X Z := fun D => B D * A D
def ten (A : Mat X Y) (B : Mat Z T) : Mat (X * Z) (Y * T) := fun D => A D ⊗ₖ B D
def pair (A : Mat X Y) (B : Mat X Z) : Mat X (Y + Z) := fun D => Matrix.fromRows (A D) (B D)
def copair (A : Mat X Z) (B : Mat Y Z) : Mat (X + Y) Z := fun D => Matrix.fromCols (A D) (B D)
def perm (e : (D : ℕ) → X.ix D ≃ Y.ix D) : Mat X Y := fun D => (X.id D).submatrix (e D).symm (fun x => x)

def rate (A : Mat X Y) (D : ℕ) : ℝ :=
  ((A D).rank : ℝ) / Budget.dsq D ^ X.grade

end Mat

def fst (X Y : Mold) : Mat (X + Y) X := Mat.copair X.id 0
def snd (X Y : Mold) : Mat (X + Y) Y := Mat.copair 0 Y.id
def swap (X Y : Mold) : Mat (X * Y) (Y * X) := Mat.perm fun _ => Equiv.prodComm _ _
def lunit (X : Mold) : Mat (1 * X) X := Mat.perm fun _ => Equiv.punitProd _
def runit (X : Mold) : Mat (X * 1) X := Mat.perm fun _ => Equiv.prodPUnit _
def assoc (X Y Z : Mold) : Mat (X * Y * Z) (X * (Y * Z)) := Mat.perm fun _ => Equiv.prodAssoc _ _ _
def num (x : ℕ → KB) : Mat 1 1 := fun D => Matrix.of fun _ _ => x D

def Fits (k : ℕ) (n : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ D in divFilter, n D ≤ C * (D ^ 2) ^ k

def Good (g : Ground) : Mold → Prop :=
  Mold.rec True True
    (fun k n e => Fits k n ∧ Budget.Based g (Budget.entries e) ∧ Budget.Pays 0 (Budget.entries e) ∧
      ∀ᶠ D in divFilter, e D * e D = e D)
    (fun X Y h k => h ∧ k ∧ X.grade = Y.grade)
    (fun _ _ h k => h ∧ k)

structure Mat.Good (g : Ground) (A : Mat X Y) : Prop where
  src : X.Good g
  tgt : Y.Good g
  grade : X.grade = Y.grade
  based : Budget.Based g (Budget.entries A)
  left : ∀ᶠ D in divFilter, Y.id D * A D = A D
  right : ∀ᶠ D in divFilter, A D * X.id D = A D

structure Mat.Global (g : Ground) (A : Mat X Y) : Prop extends Mat.Good g A where
  paid : ∃ d, Budget.Pays d (Budget.entries A)

end Mold

/-- A zone over a rational place is a finite union of sectors. -/
structure Zone (r : RP) where
  carrier : Set (Abs r)
  field : ∃ F : NF, ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → (v ∈ carrier ↔ w ∈ carrier)

namespace Zone

variable {r : RP}

instance : SetLike (Zone r) (Abs r) :=
  ⟨carrier, by rintro ⟨⟩ ⟨⟩ e; cases e; rfl⟩

instance : PartialOrder (Zone r) := PartialOrder.lift _ SetLike.coe_injective

private lemma over_pair_field (S T : Zone r) :
    ∃ F : NF, (∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → (v ∈ S ↔ w ∈ S)) ∧
      (∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → (v ∈ T ↔ w ∈ T)) := by
  obtain ⟨Fs, hs⟩ := S.field
  obtain ⟨Ft, ht⟩ := T.field
  refine ⟨Fs ⊔ Ft, ?_, ?_⟩
  · intro v w e; exact hs (AV.restr_mono le_sup_left e)
  · intro v w e; exact ht (AV.restr_mono le_sup_right e)

def zip (f : Prop → Prop → Prop) (S T : Zone r) : Zone r where
  carrier := {v | f (v ∈ S) (v ∈ T)}
  field := by
    obtain ⟨F, hs, ht⟩ := over_pair_field S T
    exact ⟨F, fun _ _ e => iff_of_eq (congrArg₂ f (propext (hs e)) (propext (ht e)))⟩

instance : Top (Zone r) := ⟨⟨Set.univ, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Bot (Zone r) := ⟨⟨∅, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Max (Zone r) := ⟨zip Or⟩
instance : Min (Zone r) := ⟨zip And⟩
instance : Compl (Zone r) := ⟨zip (fun _ b => ¬b) ⊥⟩
instance : SDiff (Zone r) := ⟨zip (fun a b => a ∧ ¬b)⟩
instance : HImp (Zone r) := ⟨zip (fun a b => a → b)⟩

instance : BooleanAlgebra (Zone r) :=
  SetLike.coe_injective.booleanAlgebra _ Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def Over (S : Zone r) (g : Ground) : Prop :=
  ∀ ⦃v w : Abs r⦄, Ground.Same g v w → (v ∈ S ↔ w ∈ S)

def Has (S : Zone r) {q : RP} (v : Abs q) : Prop :=
  ∃ e : q = r, (e ▸ v : Abs r) ∈ S

open Classical in
def bill (S : Zone r) : Bill where
  fn _ u := if S.Has u then 1 else 0
  cofinite := by
    filter_upwards [Filter.eventually_cofinite_ne r] with q h u
    exact ite_eq_right (fun p => h p.choose)
  field := by
    obtain ⟨F, hF⟩ := S.field
    refine ⟨F, fun q u u' e => ?_⟩
    apply if_congr _ rfl rfl
    by_cases hq : q = r
    · subst q
      exact ⟨fun ⟨_, hu⟩ => ⟨rfl, (hF e).mp hu⟩, fun ⟨_, hu⟩ => ⟨rfl, (hF e).mpr hu⟩⟩
    · exact ⟨fun ⟨p, _⟩ => (hq p).elim, fun ⟨p, _⟩ => (hq p).elim⟩

def weight (S : Zone r) : ℝ := S.bill.deg

end Zone

namespace Coh

/-- Sector projector package on local objects. -/
structure ZoneKit (W : Coh) [W.Here] where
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
    (W.place r).Local A → pr (S ⊓ T) A = Arr.comp (pr S A) (pr T A)
  sup {r A} {S T : Zone r} :
    (W.place r).Local A → Disjoint S T → pr (S ⊔ T) A = pr S A + pr T A
  charge_tape {r} (S : Zone r) {h : ℝ} : 0 ≤ h →
    W.charge (pr S ((W.place r).tape h)).im = S.weight * h

/-- Zonal arithmetic system extending `Coh.Here`. -/
class Zonal (W : Coh) extends W.Here where
  kit : ZoneKit W

def project (W : Coh) [Zonal W] {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr :=
  Zonal.kit.pr S A

def part (W : Coh) [Zonal W] {r : RP} (S : Zone r) (A : W.C.Ob) (U : W.C.Cut) : W.C.Cut :=
  (project W S A).map U

class MapZonal {W V : Coh} [Zonal W] [Zonal V] (F : W.Map V) : Prop extends F.Here where
  pr {r : RP} (S : Zone r) {A : W.C.Ob} : (W.place r).Local A →
    F.c.arr (project W S A) = project V S (F.c.ob A)

structure Reading (W : Coh) (ob : Mold → Prop)
    (adm : {X Y : Mold} → Mold.Mat X Y → Prop) where
  obj : Mold → W.C.Ob
  obj_one : obj 1 = 1
  obj_add (X Y) : obj (X + Y) = Ob.plus (obj X) (obj Y)
  obj_mul (X Y) : obj (X * Y) = obj X * obj Y
  neutral {X} : ob X → W.Neutral (obj X)
  map {X Y : Mold} : Mold.Mat X Y → W.G.Arr
  map_on {X Y : Mold} (A : Mold.Mat X Y) : Arr.On (map A) (W.η.ob (obj X)) (W.η.ob (obj Y))
  map_id {X} : ob X → map X.id = (W.η.ob (obj X)).id
  map_add {X Y : Mold} {A B : Mold.Mat X Y} : adm A → adm B → map (A + B) = map A + map B
  map_comp {X Y Z : Mold} {B : Mold.Mat Y Z} {A : Mold.Mat X Y} :
    adm B → adm A → map (Mold.Mat.comp B A) = Arr.comp (map B) (map A)
  map_ten {X Y Z T : Mold} {A : Mold.Mat X Y} {B : Mold.Mat Z T} :
    adm A → adm B → map (Mold.Mat.ten A B) = map A * map B
  map_fst {X Y} : ob X → ob Y → X.grade = Y.grade →
    map (Mold.fst X Y) = Ob.fst (W.η.ob (obj X)) (W.η.ob (obj Y))
  map_snd {X Y} : ob X → ob Y → X.grade = Y.grade →
    map (Mold.snd X Y) = Ob.snd (W.η.ob (obj X)) (W.η.ob (obj Y))
  map_swap {X Y} : ob X → ob Y →
    map (Mold.swap X Y) = Ob.swap (W.η.ob (obj X)) (W.η.ob (obj Y))
  map_lunit {X} : ob X → map (Mold.lunit X) = (W.η.ob (obj X)).id
  map_runit {X} : ob X → map (Mold.runit X) = (W.η.ob (obj X)).id
  map_assoc {X Y Z} : ob X → ob Y → ob Z →
    map (Mold.assoc X Y Z) = (W.η.ob (obj X) * W.η.ob (obj Y) * W.η.ob (obj Z)).id
  ultra : Ultrafilter ℕ
  ultra_le : (ultra : Filter ℕ) ≤ divFilter
  rank {X Y : Mold} {A : Mold.Mat X Y} :
    adm A → Tendsto A.rate ultra (𝓝 (len (map A)))

structure Twist (W : Coh) (g : Ground) where
  line : Bill → W.C.Ob
  isLine {d} : d.Over g → W.Line (line d)
  line_zero : line 0 = 1
  line_add {d e} : d.Over g → e.Over g → line (d + e) = line d * line e
  monotone {d e} : d.Over g → e.Over g → d ≤ e → W.Below (line d) (line e)
  d_line {d} : d.Over g → W.d (line d) = d.deg
  cover {d e} : d.Over g → e.Over g → d ⊔ e = 0 →
    (W.incl (line d) 1).im ⊔ (W.incl (line e) 1).im = (1 : W.C.Ob).full

structure Lit (W : Coh) (g : Ground) extends
    Reading W (Mold.Good g) (fun A => Mold.Mat.Global g A), Twist W g where
  integral {X Y : Mold} {A : Mold.Mat X Y} {d : Bill} :
    Mold.Mat.Good g A → d.Over g → Budget.Pays d (Budget.entries A) →
    W.Integral (obj X) (line d * obj Y) (map A)

structure PreservesLit {W V : Coh} [W.Strict] [V.Strict] {g : Ground}
    (F : W.Map V) (L : Lit W g) (M : Lit V g) : Prop where
  ultra : L.ultra = M.ultra
  obj {X} : X.Good g → F.c.ob (L.obj X) = M.obj X
  map {X Y : Mold} {A : Mold.Mat X Y} : Mold.Mat.Global g A → F.g.arr (L.map A) = M.map A
  line {d : Bill} : d.Over g → F.c.ob (L.line d) = M.line d

/-- Compatibility of literal coordinates with places, projectors, and scalars. -/
structure LitAgrees {W : Coh} [Zonal W] [W.Linear KB] (L : Lit W ⊤) : Prop where
  line (r : RP) (t : ℝ) : L.line (t • Bill.atRP r) = (W.place r).line t
  project {r : RP} (S : Zone r) {h : ℝ} : 0 ≤ h →
    (project W S ((W.place r).tape h)).im =
      W.bandCut ((W.place r).line (-h)) 1 (L.line ((-h) • Sᶜ.bill))
  scalar (x : KB) : L.map (Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x

/-- Full coordinate system on an arithmetic system. -/
class Coords (W : Coh) extends Zonal W, W.Linear KB where
  coords : Lit W ⊤
  agrees : LitAgrees coords

class MapCoords {W V : Coh} [Coords W] [Coords V] (F : W.Map V) :
    Prop extends MapZonal F, F.Linear KB where
  lit : PreservesLit F Coords.coords Coords.coords

end Coh

end Conjectures.Bsd.MegaC14C15
