import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.LitCoords
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.IsoSatRack
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.EcLit

/-!
Faithful signature-only mirror of Pencil/{Defs,Core}.lean,
C04/Horizontal/{Defs,Unary,Marker,Core}.lean, and EC/Tower/BaseMultAPI
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15

open Filter
open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet (Arr Ob Exact ShortExact)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)

/-- Positive definiteness supported on a finite axis set s. -/
def hmatPD (A : HMat ℕ) (s : Finset ℕ) : Prop := A.Width s ∧ A.PosDefOn s

/-- Left multiplication on real column spaces over SeedEcTower.QMat. -/
def qmatColMap {ι κ : Type} (X : QMat ι κ) : QMat κ Unit →ₗ[ℝ] QMat ι Unit where
  toFun v := X * v
  map_add' u v := QMat.mul_add X u v
  map_smul' r v := QMat.mul_smul X r v

/-- Unsigned quaternionic determinant (fourth root of real column determinant). -/
def hmatDet {ι : Type} [Finite ι] (A : HMat ι) : ℝ :=
  Real.sqrt (Real.sqrt |LinearMap.det (qmatColMap A.mat : QMat ι Unit →ₗ[ℝ] QMat ι Unit)|)

/-- Color support predicate on objects of a tagged tensor sheet. -/
inductive Colors {C : Sheet} [C.Tensor] [C.Tag] : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → Colors (X.tag r) s
  | one (s) : Colors 1 s
  | of_zero (h : ∀ Y : C.Ob, (0 : C.Ob).Apart Y) (s) : Colors 0 s
  | mul {X Y s} : Colors X s → Colors Y s → Colors (X * Y) s

namespace PenExt

variable {T : Tower} {C : Sheet} (F : Pen T C)

structure LexAt (u d : HMat ℕ) (s t : T.A) : Prop where
  mono : (F.col u d s t).Mono
  exact : Exact (F.col u d s t) (F.row u d s t)

abbrev ExAt (u d : HMat ℕ) (s t : T.A) : Prop :=
  ShortExact (F.col u d s t) (F.row u d s t)

structure Linear [C.Linear KB] : Prop where
  map_sca {u} : u ∈ F.dom → ∀ a : KB, F.map u u (algebraMap KB T.A a) = (F.obj u).sca a

structure Lex : Prop extends Pen.Domain F.supp F.dom, F.Act where
  lexAt {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → PenExt.LexAt F u d s t

structure Ex : Prop extends PenExt.Lex F where
  epi {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → (F.row u d s t).Epi

/-- Domain of positive definite matrices supported on s. -/
def pdDom (s : Finset ℕ) : Set (HMat ℕ) := {A | hmatPD A s}

end PenExt

/-- Literal multiplier realization of tower sections (abstracting Tower.baseMult). -/
structure BaseMultSpec (T : Tower) [T.CoreBridge] where
  baseMult : HMat ℕ → T.A → LitMult T.E
  baseMult_mem : ∀ W x D, baseMult W x D ∈ (Ec.dLine T.E D W).sects

class BaseMultAPI (T : Tower) [T.CoreBridge] : Prop where
  nonempty : Nonempty (BaseMultSpec T)

/-- Horizontal realization package for marker systems on a coordinate system. -/
structure HorizontalData (W : Coh) [Coh.Coords W] (E : Curve) where
  horiz : HMat ℕ → W.C.Ob
  unary : ℕ → ℚ → W.C.Ob
  hsend : HMat ℕ → HMat ℕ → (ℕ → (Ec.world E).Fn →ₗ[KB] (Ec.world E).Fn) → W.G.Arr
  hsend_on (A B f) : Arr.On (hsend A B f) (W.η.ob (horiz A)) (W.η.ob (horiz B))

namespace HorizontalData

variable {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E)

def act (A B : HMat ℕ) (m : LitMult E) : W.G.Arr :=
  hd.hsend A B (fun D => LinearMap.mulLeft KB (m D))

def actAt (p : Nat.Primes) (h : ℝ) (A B : HMat ℕ) (m : LitMult E) : W.C.Arr :=
  Coh.Place.shadow (W.place p) h (hd.horiz A) (hd.horiz B) (hd.act A B m)

def mark (T : Tower) (bm : HMat ℕ → T.A → LitMult E)
    (A B : HMat ℕ) (s : T.A) : W.C.Arr :=
  W.lift (hd.horiz A) (hd.horiz B) (hd.act A B (bm (B - A) s))

def marker (T : Tower) (bm : HMat ℕ → T.A → LitMult E)
    (s : Finset ℕ) : Pen T W.C where
  supp := s
  dom := PenExt.pdDom s
  obj := hd.horiz
  map := hd.mark T bm
  map_on A B x := by
    change Arr.On (W.lift (hd.horiz A) (hd.horiz B) (hd.act A B (bm (B - A) x)))
      (hd.horiz A) (hd.horiz B)
    unfold Coh.lift
    split
    · rename_i h
      exact h.lift.choose_spec.1
    · exact ⟨rfl, rfl⟩

end HorizontalData

/-- Full horizontal system API matching C04/Horizontal/Core.lean. -/
class HorizontalAPI : Prop where
  data (W : Coh) [Coh.Coords W] (E : Curve) : Nonempty (HorizontalData W E)
  neutral_horiz {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E)
    {s A} : hmatPD A s → W.Neutral (hd.horiz A)
  r_horiz {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E)
    {s A} : hmatPD A s → W.r (hd.horiz A) = hmatDet (A.restr s)
  colors_horiz {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E)
    {s A} : hmatPD A s → @Colors W.C _ (Coh.Zonal.toHere.toCore.toStrict.tag) (hd.horiz A) ((↑) '' (s : Set ℕ))
  horiz_zero {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) :
    hd.horiz 0 = 1
  horiz_axis {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E)
    (i : ℕ) {q : ℚ} : 0 < q → hd.horiz (q • HMat.diagId {i}) = hd.unary i q
  horiz_add {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E)
    {s t A B} : hmatPD A s → hmatPD B t → Disjoint s t →
    hd.horiz (A + B) = hd.horiz A * hd.horiz B
  act_congr {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    {s A B} {m n : LitMult E} :
    hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m → m =ᶠ[divFilter] n →
    hd.act A B m = hd.act A B n
  act_one {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E)
    {s A} : hmatPD A s → hd.act A A 1 = (W.η.ob (hd.horiz A)).id
  act_add {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    {s A B} {m n : LitMult E} :
    hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m → LitMult.Adm gs (B - A) n →
    hd.act A B (m + n) = hd.act A B m + hd.act A B n
  act_smul {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    (x : KB) {s A B} {m : LitMult E} :
    hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m →
    hd.act A B (x • m) = x • hd.act A B m
  act_comp {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    {s A B C} {m n : LitMult E} :
    hmatPD A s → hmatPD B s → hmatPD C s →
    LitMult.Adm gs (B - A) m → LitMult.Adm gs (C - B) n →
    Arr.comp (hd.act B C n) (hd.act A B m) = hd.act A C (n * m)
  act_tensor {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    {s t A B C D} {m n : LitMult E} :
    hmatPD A s → hmatPD B s → hmatPD C t → hmatPD D t → Disjoint s t →
    LitMult.Adm gs (B - A) m → LitMult.Adm gs (D - C) n →
    hd.act (A + C) (B + D) (m * n) = hd.act A B m * hd.act C D n
  integral_act {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    {s A B c} {m : LitMult E} :
    hmatPD A s → hmatPD B s → LitMult.Good gs (B - A) m c →
    W.Integral (hd.horiz A) ((W.place none).shift c (hd.horiz B)) (hd.act A B m)
  spec_act {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    (p : Nat.Primes) {h s A B} {m : LitMult E} :
    0 ≤ h → hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m →
    Coh.Place.Specializes (W.place p) h (hd.horiz A) (hd.horiz B)
      (hd.act A B m) (hd.actAt p h A B m)
  act_image_le {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    {ι : Type} [Fintype ι] {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult E} {t : ι → LitMult E} :
    hmatPD A s → hmatPD (A - d) s → (∀ i, hmatPD (A - e i) s) →
    LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) → LitMult.ImgLE A d m e t →
    (hd.act (A - d) A m).im ≤ Finset.univ.sup fun i => (hd.act (A - e i) A (t i)).im
  actAt_image_le {W : Coh} [Coh.Coords W] {E : Curve} (hd : HorizontalData W E) (gs : GaugeSpec E)
    {ι : Type} [Fintype ι] {p : Nat.Primes} {h} {S : Zone (some p)}
    {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult E} {t : ι → LitMult E} :
    CurveGood E p → 0 ≤ h → hmatPD A s → hmatPD (A - d) s → (∀ i, hmatPD (A - e i) s) →
    LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) →
    (∀ v ∈ S, LitMult.ImgLEAt gs v h A d m e t) →
    Coh.part W S ((W.place (some p)).red h (hd.horiz A)) (hd.actAt p h (A - d) A m).im ≤
      Finset.univ.sup fun i => (hd.actAt p h (A - e i) A (t i)).im
  ob_horiz {W V : Coh} [Coh.Coords W] [Coh.Coords V] {E : Curve}
    (hW : HorizontalData W E) (hV : HorizontalData V E) (F : W.Map V) [Coh.MapCoords F]
    {s A} : hmatPD A s → F.c.ob (hW.horiz A) = hV.horiz A
  arr_act {W V : Coh} [Coh.Coords W] [Coh.Coords V] {E : Curve}
    (hW : HorizontalData W E) (hV : HorizontalData V E) (F : W.Map V) [Coh.MapCoords F]
    (gs : GaugeSpec E) {s A B} {m : LitMult E} :
    hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m →
    F.g.arr (hW.act A B m) = hV.act A B m

end Conjectures.Bsd.MegaC14C15
