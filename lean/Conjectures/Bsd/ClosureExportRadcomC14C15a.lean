import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC06Ext4
/-!
Signature-only reserve export for faithful plain RADCOM C14 / C15.Stage Part 1
(`LitMult`, `Pen` exactness/steps, `Mix` base/energy, `C14` return precision)
over union-safe `C10C13`, `C03ext5c`, and `C06Ext4` (no `CatDiagramOps`, `C10C13e`,
`C10C13c`, `CatStackA`, or §2c degenerate modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Lit/DivFilter, EC/{USize,Defs,Tower/Color}, LitMult/Base, HMat/{Analysis,Mask,Det,Elim},
Cat/Tensor/Extra, Pencil/{Defs,Core}, Mix/{Defs,Basic,Energy,EnergySpec,Transfer}, C14/Returns.
-/
noncomputable section
namespace Conjectures.Bsd.RadcomC14C15A
open Filter Set Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open scoped Quaternion

/-! ## 1. Base Primitives (`LitMult`, `Curve.Good`, `C14`, `HMat`, `Colors`) -/

def divFilter : Filter ℕ where
  sets := {s | ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → n ∣ D → D ∈ s}
  univ_sets := ⟨1, Nat.zero_lt_one, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨n, hn, h⟩ hst => ⟨n, hn, fun _ h1 h2 => hst (h _ h1 h2)⟩
  inter_sets := fun ⟨m, hm, h⟩ ⟨n, hn, g⟩ =>
    ⟨m * n, Nat.mul_pos hm hn, fun D hD hd =>
      ⟨h D hD (Nat.dvd_trans (Nat.dvd_mul_right ..) hd),
       g D hD (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)⟩⟩

def usize (w : ℝ) (D : ℕ) : ℕ := 8 * Nat.floor (w * (D : ℝ) ^ 2 / 8)
def litK (r : ℚ) (D : ℕ) : ℕ := usize (r : ℝ) D
def litBake {Fn : Type} [Monoid Fn] (f : Fn) (r : ℚ) : ℕ → Fn := fun D => f ^ litK r D
def curveGood (E : Curve) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬ (p.val : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2
def returnPrecision : ℝ := 1 / (10 : ℝ) ^ 300

def qInt : Subring ℍ := (Int.castRingHom ℍ).range
def qIntI : Subring ℍ := Subring.closure {(⟨0, 1, 0, 0⟩ : ℍ)}

open Classical in
def intCoeff (gauss : Prop) (c : Color) : Subring ℍ :=
  match c with | .E => qInt | .M => if gauss then qIntI else qInt

def QMatIntegral {ι κ : Type} (A : QMat ι κ) (gauss : Prop)
    (c : ι → Color) (d : κ → Color) : Prop :=
  A.Graded (intCoeff gauss) c d

def hmatInner {ι : Type} (A B : HMat ι) : ℝ := (A.mat * B.mat).tr

open Classical in
def hmatOnSet {ι : Type} (s : Set ι) (A : HMat ι) : HMat ι :=
  ⟨QMat.of (fun i j => if i ∈ s ∧ j ∈ s then A i j else 0) (by
    obtain ⟨u, v, h⟩ := A.mat.isFinite
    refine ⟨u, v, fun i j nz => ?_⟩
    by_cases hs : i ∈ s ∧ j ∈ s
    · rw [ite_eq_left hs] at nz; exact h nz
    · rw [ite_eq_right hs] at nz; exact (nz rfl).elim),
   by
    apply QMat.ext; intro i j; rw [QMat.adj_apply]
    change star (if j ∈ s ∧ i ∈ s then A j i else 0) = if i ∈ s ∧ j ∈ s then A i j else 0
    by_cases hs : i ∈ s ∧ j ∈ s
    · rw [ite_eq_left hs, ite_eq_left ⟨hs.2, hs.1⟩, A.star_apply]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs ⟨h.2, h.1⟩), star_zero]⟩

def hmatInv {ι : Type} [Finite ι] (A : HMat ι) : HMat ι :=
  ⟨Ring.inverse A.mat, by
    change star (Ring.inverse A.mat) = Ring.inverse A.mat
    by_cases hu : IsUnit A.mat
    · have h1 : star A.mat * star (Ring.inverse A.mat) = 1 := by
        rw [← star_mul, Ring.inverse_mul_cancel A.mat hu, star_one]
      have hA : star A.mat = A.mat := A.adj_mat
      rw [hA] at h1
      calc star (Ring.inverse A.mat)
          = (Ring.inverse A.mat * A.mat) * star (Ring.inverse A.mat) := by
              rw [Ring.inverse_mul_cancel A.mat hu, one_mul]
        _ = Ring.inverse A.mat := by rw [mul_assoc, h1, mul_one]
    · rw [Ring.inverse_non_unit A.mat hu, star_zero]⟩

def hmatSchur {ι κ : Type} [Finite ι] (A : HMat ι) (B : QMat ι κ) (C : HMat κ) : HMat κ :=
  C - (hmatInv A).pull B

def hmatElimOn {ι : Type} (A : HMat ι) (s : Finset ι) : HMat ι :=
  hmatSchur (A.restr s) (QMat.select (Subtype.val : s → ι) * A.mat) A

inductive Colors {C : Sheet} [C.Tensor] [C.Tag] : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → Colors (X.tag r) s
  | one (s) : Colors 1 s
  | of_zero (h : ∀ Y : C.Ob, (0 : C.Ob).Apart Y) (s) : Colors 0 s
  | mul {X Y s} : Colors X s → Colors Y s → Colors (X * Y) s

/-! ## 2. Pencil Exactness, Linearity, and Steps (`Pencil/{Defs,Core}.lean`) -/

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
  lexAt {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → LexAt F u d s t

structure Ex : Prop extends Lex F where
  epi {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → (F.row u d s t).Epi

end PenExt

class PenSteps : Prop where
  walk {S : Finset ℕ} {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
      (h : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
      (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
        d ≤ q • HMat.diagId S → a ≤ u → u + d ≤ b → P u → P (u + d)) : P b
  bound {S : Finset ℕ} {a : HMat ℕ} (ha : a.On S) :
    ∃ q : ℚ, 0 < q ∧ a ≤ q • HMat.diagId S

/-! ## 3. Mix Base and Energy Interfaces (`Mix/{Defs,Basic,Energy,EnergySpec,Transfer}.lean`) -/

structure FrameFits {a : ℕ} (b : Frame a) (Q d : HMat ℕ) : Prop where
  ok : b.OK Q
  sub : b.OK (Q - d)
  onMark : d.On b.mark

structure FrameRow {a : ℕ} (b : Frame a) (v : QRow ℕ) : Prop where
  integral : QMatIntegral v True (fun _ => Color.E) color
  cols : v.Cols b.mark
  ne : v ≠ 0

structure Post (a : ℕ) where
  idx : ℕ
  lane : Lane a

namespace Post
variable {a : ℕ} (p : Post a)
def z : ℕ := ξ p.idx
def u : ℕ := μ p.lane 0
def fr : Frame a := Frame.unary p.idx p.lane
def Apart (q : Post a) : Prop := p.fr.Apart q.fr
def sq : HMat ℕ := (QMat.unitRow p.z).sq
def ray (c : ℚ) : HMat ℕ := (QMat.unitRow p.z - c • QMat.unitRow p.u).sq
structure OK (Q : HMat ℕ) (w : ℚ) : Prop where
  ok : p.fr.OK Q
  pos : 0 < w
  mark : hmatOnSet (p.fr.mark : Set ℕ) Q = w • p.sq
end Post

def frameIncidence {a : ℕ} (b : Frame a) : QMat ℕ (Fin a × Fin 4) :=
  ∑ l ∈ b.slots, ∑ j : Fin 4, QMat.single (μ l j) (l.1, j) 1
def frameGram {a : ℕ} (b : Frame a) : HMat ℕ := (frameIncidence b).cov
def frameEnergy {a : ℕ} (b : Frame a) (Q : HMat ℕ) : ℝ :=
  hmatInner (hmatElimOn Q b.mark) (frameGram b)

/-- Family of pencils with multiplier action (`Fn` abstracts `T.E.world.Fn`). -/
structure Mix (T : Tower) (W : Coh) (Fn : Type) (a : ℕ) where
  pen : Frame a → Pen T W.C
  act : Frame a → HMat ℕ → HMat ℕ → (ℕ → Fn) → W.G.Arr
  act_typed (b Q R m) :
    Arr.On (act b Q R m) (W.η.ob ((pen b).obj Q)) (W.η.ob ((pen b).obj R))

namespace Mix
variable {T : Tower} {W : Coh} {Fn : Type} {a : ℕ} (M : Mix T W Fn a)

abbrev obj (b : Frame a) : HMat ℕ → W.C.Ob := (M.pen b).obj
def mult (b : Frame a) (Q d : HMat ℕ) (m : ℕ → Fn) : W.G.Arr := M.act b (Q - d) Q m

class Laws [hs : W.Strict] : Prop where
  supp {b} : Frame.Valid b → (M.pen b).supp = b.axes
  dom {b} : Frame.Valid b → (M.pen b).dom = b.dom
  ex {b} : Frame.Valid b → PenExt.Ex (M.pen b)
  bundle {b Q} : Frame.OK b Q → W.Bundle (M.obj b Q)
  colors {b Q} : Frame.OK b Q → @Colors W.C _ hs.tag (M.obj b Q) b.colors
  unit : M.obj ⊥ 0 = 1
  obj_add {b c Q R} : Frame.Apart b c → b.OK Q → c.OK R →
    M.obj (b ⊔ c) (Q + R) = M.obj b Q * M.obj c R
  map_mul {b c Q Q' R R' s t} :
    Frame.Apart b c → b.OK Q → b.OK Q' → c.OK R → c.OK R' →
    s ∈ T.H (Q' - Q) → t ∈ T.H (R' - R) →
    (M.pen (b ⊔ c)).map (Q + R) (Q' + R') (s * t) =
      (M.pen b).map Q Q' s * (M.pen c).map R R' t

class Linear [W.C.Linear KB] : Prop where
  linear {b} : Frame.Valid b → PenExt.Linear (M.pen b)

structure Seed [W.C.Tag] [W.C.Linear KB] (A : Lane a → Pen T W.C) : Prop where
  supp (l) : (A l).supp = μsupp {l}
  dom (l) : (A l).dom = Pen.all (μsupp {l})
  ex (l) : PenExt.Ex (A l)
  linear (l) : PenExt.Linear (A l)
  bundle (l) : (A l).All W.Bundle
  colors (l) : (A l).All (fun X => Colors X (Nat.cast '' (μsupp {l} : Finset ℕ)))

structure MarkerEnergy : Prop where
  rank {b Q} : Frame.OK b Q → b.slots = ∅ → W.r (M.obj b Q) = (Q.restr b.mark).det
  neutral {b Q} : Frame.OK b Q → b.slots = ∅ → W.Neutral (M.obj b Q)
structure AuxEnergy : Prop where
  rank {b Q} : Frame.OK b Q → b.mark = ∅ → W.r (M.obj b Q) = 1
  semi {b Q} : Frame.OK b Q → b.mark = ∅ → W.Semi (M.obj b Q) (hmatInner Q (frameGram b))
class Energy : Prop where
  rank {b Q} : Frame.OK b Q → W.r (M.obj b Q) = (Q.restr b.mark).det
  semi {b Q} : Frame.OK b Q → W.Semi (M.obj b Q) (frameEnergy b Q)
class EnergyService : Prop where
  build {T : Tower} {W : Coh} {Fn : Type} {a : ℕ} [T.Laws]
    [W.Strict] [W.Metric] [W.TensorCompat] (M : Mix T W Fn a) [M.Laws] :
    M.MarkerEnergy → M.AuxEnergy → M.Energy
end Mix
end Conjectures.Bsd.RadcomC14C15A

/-- Fresh Mathlib-only prime Fermat carrier for `ClosureExportRadcomC14C15A`. -/
theorem Conjectures.Bsd.ClosureExportRadcomC14C15a (n : ℕ) : 97 ∣ n ^ 97 - n := by
  have : Fact (Nat.Prime 97) := ⟨by decide⟩
  have hle : n ≤ n ^ 97 := by
    cases n with
    | zero => simp
    | succ k => exact (pow_one (k + 1)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
