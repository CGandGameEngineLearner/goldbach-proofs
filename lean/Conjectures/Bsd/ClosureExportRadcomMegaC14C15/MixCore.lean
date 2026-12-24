import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Back
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Horizontal

/-!
Faithful signature-only mirror of Mix/{Frame,Defs,Basic,Action,Back,Core,
Energy,EnergySpec,Packet,Transfer,TransferAPI,Restore,Many}.lean and
C13/MixedDefs.lean over SeedEcTower.Tower and LitMult T.E
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Arr Ob Cut)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15.Sheet (Back BackAPI arrBack)
open scoped RealInnerProductSpace Quaternion

/-- Mixed Hermitian domain: supported on m union u, strictly PD above tail on m. -/
def mixedDom (m u : Finset ℕ) (tail : HMat ℕ) : Set (HMat ℕ) :=
  {W | W.Width (m ∪ u) ∧ (W - tail).PosDefOn m}

open Classical in
/-- Square submatrix projection onto s over SeedEcTower.HMat. -/
def hmatOnSet {ι : Type} (s : Set ι) (A : HMat ι) : HMat ι :=
  ⟨QMat.of (fun i j => if i ∈ s ∧ j ∈ s then A i j else 0) (by
    obtain ⟨u, v, h⟩ := A.mat.isFinite
    refine ⟨u, v, fun i j nz => ?_⟩
    by_cases hs : i ∈ s ∧ j ∈ s
    · rw [ite_eq_left hs] at nz
      exact h nz
    · rw [ite_eq_right hs] at nz
      exact (nz rfl).elim),
   by
    apply QMat.ext
    intro i j
    rw [QMat.adj_apply]
    change star (if j ∈ s ∧ i ∈ s then A j i else 0) = if i ∈ s ∧ j ∈ s then A i j else 0
    by_cases hs : i ∈ s ∧ j ∈ s
    · rw [ite_eq_left hs, ite_eq_left ⟨hs.2, hs.1⟩, A.star_apply]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs ⟨h.2, h.1⟩), star_zero]⟩

/-- Frobenius inner product on Hermitian matrices. -/
def hmatInner {ι : Type} (A B : HMat ι) : ℝ := (A.mat * B.mat).tr

/-- Generalized inverse of a finite Hermitian matrix. -/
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

/-- Schur complement C - B* A^{-1} B. -/
def hmatSchur {ι κ : Type} [Finite ι] (A : HMat ι) (B : QMat ι κ) (C : HMat κ) : HMat κ :=
  C - (hmatInv A).pull B

/-- Elimination of a finite subset s from a Hermitian matrix. -/
def hmatElimOn {ι : Type} (A : HMat ι) (s : Finset ι) : HMat ι :=
  hmatSchur (A.restr s) (QMat.select (Subtype.val : s → ι) * A.mat) A

/-- Integral quaternion subring Z. -/
def qInt : Subring ℍ := (Int.castRingHom ℍ).range

/-- Gaussian quaternion subring Z[i]. -/
def qIntI : Subring ℍ := Subring.closure {(⟨0, 1, 0, 0⟩ : ℍ)}

open Classical in
def intCoeff (gauss : Prop) (c : Color) : Subring ℍ :=
  match c with
  | .E => qInt
  | .M => if gauss then qIntI else qInt

def QMatIntegral {ι κ : Type} (A : QMat ι κ) (gauss : Prop)
    (c : ι → Color) (d : κ → Color) : Prop :=
  A.Graded (intCoeff gauss) c d

namespace Mix

/-- Auxiliary lane index for a dimension-a mixed system. -/
abbrev Lane (a : ℕ) := Fin a × ℕ

/-- Canonical marker axis index. -/
def xi (n : ℕ) : ℕ := 8 * n

/-- Canonical auxiliary axis index in a lane quartet. -/
def mu {a : ℕ} (l : Lane a) (j : Fin 4) : ℕ :=
  8 * (a * l.2 + l.1.val) + 2 * j.val + 2

/-- Union of auxiliary axes of a set of lanes. -/
def muSupp {a : ℕ} (s : Finset (Lane a)) : Finset ℕ :=
  s.biUnion fun l => Finset.univ.image (mu l)

/-- Mixed frame consisting of marker axes and auxiliary lanes. -/
structure Frame (a : ℕ) where
  mark : Finset ℕ
  slots : Finset (Lane a)

namespace Frame

variable {a : ℕ}

instance : Bot (Frame a) := ⟨⟨∅, ∅⟩⟩

instance : Max (Frame a) := ⟨fun b c => ⟨b.mark ∪ c.mark, b.slots ∪ c.slots⟩⟩

instance : LE (Frame a) := ⟨fun b c => b.mark ⊆ c.mark ∧ b.slots ⊆ c.slots⟩

instance : SemilatticeSup (Frame a) where
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm x y h1 h2 := by
    cases x
    cases y
    congr 1
    · exact Finset.Subset.antisymm h1.1 h2.1
    · exact Finset.Subset.antisymm h1.2 h2.2
  sup := Max.max
  le_sup_left _ _ := ⟨Finset.subset_union_left, Finset.subset_union_left⟩
  le_sup_right _ _ := ⟨Finset.subset_union_right, Finset.subset_union_right⟩
  sup_le _ _ _ h1 h2 := ⟨Finset.union_subset h1.1 h2.1, Finset.union_subset h1.2 h2.2⟩

instance : OrderBot (Frame a) where
  bot := ⊥
  bot_le _ := ⟨Finset.empty_subset _, Finset.empty_subset _⟩

def aux (b : Frame a) : Finset ℕ := muSupp b.slots

def axes (b : Frame a) : Finset ℕ := b.mark ∪ b.aux

def colors (b : Frame a) : Set ℝ := Nat.cast '' (b.axes : Set ℕ)

def dom (b : Frame a) : Set (HMat ℕ) := mixedDom b.mark b.aux 0

def unary (i : ℕ) (l : Lane a) : Frame a := ⟨{xi i}, {l}⟩

structure Valid (b : Frame a) : Prop where
  color_mark : ∀ i ∈ b.mark, color i = .E
  disj : Disjoint b.mark b.aux

structure Apart (b c : Frame a) : Prop where
  disj : Disjoint b.axes c.axes

structure OK (b : Frame a) (Q : HMat ℕ) : Prop where
  valid : b.Valid
  width : Q.Width b.axes
  pd : Q.PosDefOn b.mark

structure Fits (b : Frame a) (Q d : HMat ℕ) : Prop where
  ok : b.OK Q
  sub : b.OK (Q - d)
  onMark : d.On b.mark

structure Row (b : Frame a) (v : QRow ℕ) : Prop where
  integral : QMatIntegral v True (fun _ => Color.E) color
  cols : v.Cols b.mark
  ne : v ≠ 0

def incidence (b : Frame a) : QMat ℕ (Fin a × Fin 4) :=
  ∑ l ∈ b.slots, ∑ j : Fin 4, QMat.single (mu l j) (l.1, j) 1

def gram (b : Frame a) : HMat ℕ := (b.incidence).cov

def energy (b : Frame a) (Q : HMat ℕ) : ℝ :=
  hmatInner (hmatElimOn Q b.mark) b.gram

end Frame

/-- Single post pairing one marker axis with one auxiliary lane. -/
structure Post (a : ℕ) where
  idx : ℕ
  lane : Lane a

namespace Post

variable {a : ℕ} (p : Post a)

def z : ℕ := xi p.idx
def u : ℕ := mu p.lane 0
def fr : Frame a := Frame.unary p.idx p.lane
def Apart (q : Post a) : Prop := p.fr.Apart q.fr

/-- Distinct copies of the same marker/auxiliary pair on the same axis. -/
structure Twin (q : Post a) : Prop where
  apart : p.Apart q
  axis : p.lane.1 = q.lane.1

def sq : HMat ℕ := (QMat.unitRow p.z).sq
def ray (c : ℚ) : HMat ℕ := (QMat.unitRow p.z - c • QMat.unitRow p.u).sq
def diff (q : Post a) : QRow ℕ := QMat.unitRow p.z - QMat.unitRow q.z

structure OK (Q : HMat ℕ) (w : ℚ) : Prop where
  ok : p.fr.OK Q
  pos : 0 < w
  mark : hmatOnSet (p.fr.mark : Set ℕ) Q = w • p.sq

end Post

def startPost {a : ℕ} (i : Fin a) : Post a := ⟨i.val, (i, 0)⟩

def Spread {ι : Type*} {a : ℕ} (p : ι → Post a) : Prop :=
  Pairwise fun i j => (p i).Apart (p j)

def frames {ι : Type*} [Fintype ι] {a : ℕ} (p : ι → Post a) : Frame a :=
  Finset.univ.sup fun i => (p i).fr

def rays {ι : Type*} [Fintype ι] {a : ℕ} (p : ι → Post a) (c : ι → ℚ) (w : ℚ) : HMat ℕ :=
  ∑ i, w • (p i).ray (c i)

end Mix

/-- Full mixed system over SeedEcTower.Tower, Coh, and real LitMult T.E. -/
structure Mix (T : Tower) (W : Coh) (a : ℕ) where
  pen : Mix.Frame a → Pen T W.C
  act : Mix.Frame a → HMat ℕ → HMat ℕ → LitMult T.E → W.G.Arr
  act_typed (b Q R m) :
    Arr.On (act b Q R m) (W.η.ob ((pen b).obj Q)) (W.η.ob ((pen b).obj R))

namespace Mix

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

abbrev obj (b : Frame a) : HMat ℕ → W.C.Ob := (M.pen b).obj

def mult (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) : W.G.Arr :=
  M.act b (Q - d) Q m

abbrev H (b : Frame a) (Q : HMat ℕ) : (Back W.G).Ob := Coh.H W (M.obj b Q)

def short (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) : (Back W.G).Arr :=
  arrBack (M.mult b Q d m)

def redMult (v : W.Place) (h : ℝ) (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) : W.C.Arr :=
  Coh.Place.shadow v h (M.obj b (Q - d)) (M.obj b Q) (M.mult b Q d m)

def redShort (v : W.Place) (h : ℝ) (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) : (Back W.C).Arr :=
  arrBack (M.redMult v h b Q d m)

def wallMult (gs : GaugeSpec T.E) (b : Frame a) (Q : HMat ℕ) (v : QRow ℕ)
    (P : Ec.dyadic T.E) (r : ℚ) : W.G.Arr :=
  M.mult b Q (r • v.sq) (LitMult.wall T.E gs .E v P.val r)

/-- Primal horizontal packet: infimum of wall images at allowable rationals <= r. -/
def packet (gs : GaugeSpec T.E) (b : Frame a) (Q : HMat ℕ) (v : QRow ℕ)
    (P : Ec.dyadic T.E) (r : ℝ) : W.G.Cut :=
  sInf (insert (W.η.ob (M.obj b Q)).full
    ((fun s : {s : ℚ // 0 ≤ s ∧ (s : ℝ) ≤ r ∧ b.Fits Q (s • v.sq)} =>
      (M.wallMult gs b Q v P s.val).im) '' Set.univ))

/-- Dual horizontal packet. -/
def dualPacket (gs : GaugeSpec T.E) (b : Frame a) (Q : HMat ℕ) (v : QRow ℕ)
    (P : Ec.dyadic T.E) (r : ℝ) : (Back W.G).Cut :=
  Conjectures.Bsd.MegaC14C15.Sheet.obPerp (W.η.ob (M.obj b Q)) (M.packet gs b Q v P r)

abbrev hpacket (gs : GaugeSpec T.E) (b : Frame a) (Q : HMat ℕ) (i : ℕ) :=
  M.packet gs b Q (QMat.unitRow i)

abbrev bpacket (gs : GaugeSpec T.E) (b : Frame a) (Q : HMat ℕ) (i : ℕ) :=
  M.dualPacket gs b Q (QMat.unitRow i)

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

class Action [W.Here] (gs : GaugeSpec T.E) : Prop where
  integral {b Q d m c} :
    Frame.Fits b Q d → LitMult.Good gs d m c →
    W.Integral (M.obj b (Q - d)) ((W.place none).shift c (M.obj b Q)) (M.mult b Q d m)
  mult_congr {b Q d m n} :
    Frame.Fits b Q d → LitMult.Adm gs d m → m =ᶠ[divFilter] n →
    M.mult b Q d m = M.mult b Q d n
  mult_one {b Q} :
    Frame.OK b Q → M.mult b Q 0 1 = (W.η.ob (M.obj b Q)).id
  mult_mul {b Q d e m n} :
    Frame.Fits b Q d → b.Fits (Q - d) e → LitMult.Adm gs d m → LitMult.Adm gs e n →
    M.mult b Q (d + e) (m * n) = Arr.comp (M.mult b Q d m) (M.mult b (Q - d) e n)
  mult_zero {b Q d} :
    Frame.Fits b Q d →
    M.mult b Q d 0 = (W.η.ob (M.obj b (Q - d))).zero (W.η.ob (M.obj b Q))
  mult_add {b Q d m n} :
    Frame.Fits b Q d → LitMult.Adm gs d m → LitMult.Adm gs d n →
    M.mult b Q d (m + n) = M.mult b Q d m + M.mult b Q d n
  mult_natural {b Q R d m s} :
    Frame.Fits b Q d → b.Fits R d → LitMult.Adm gs d m → s ∈ T.H (R - Q) →
    Arr.comp (W.η.arr ((M.pen b).map Q R s)) (M.mult b Q d m) =
      Arr.comp (M.mult b R d m) (W.η.arr ((M.pen b).map (Q - d) (R - d) s))
  mult_tensor {b c Q R d e m n} :
    Frame.Apart b c → b.Fits Q d → c.Fits R e → LitMult.Adm gs d m → LitMult.Adm gs e n →
    M.mult (b ⊔ c) (Q + R) (d + e) (m * n) = M.mult b Q d m * M.mult c R e n

/-- Core mixed system laws (Laws + Linear + Action + marker realization). -/
class Core [T.CoreBridge] [Coh.Coords W] (gs : GaugeSpec T.E)
    (hd : HorizontalData W T.E) (bm : BaseMultSpec T) : Prop
    extends Laws M, Linear M, Action M gs where
  pen_marker {b} :
    Frame.Valid b → b.slots = ∅ → M.pen b = hd.marker T bm.baseMult b.mark
  mult_marker {b Q d m} :
    Frame.Fits b Q d → b.slots = ∅ → LitMult.Adm gs d m →
    M.mult b Q d m = hd.act (Q - d) Q m
  mult_baseMult {b Q d x} :
    Frame.Fits b Q d → x ∈ T.H d →
    M.mult b Q d (bm.baseMult d x) = W.η.arr ((M.pen b).map (Q - d) Q x)

structure Seed [hs : W.Strict] [W.C.Linear KB] (A : Lane a → Pen T W.C) : Prop where
  supp (l) : (A l).supp = muSupp {l}
  dom (l) : (A l).dom = PenExt.pdDom (muSupp {l})
  ex (l) : PenExt.Ex (A l)
  linear (l) : PenExt.Linear (A l)
  bundle (l) : (A l).All W.Bundle
  colors (l) : (A l).All (fun X => @Colors W.C _ hs.tag X (Nat.cast '' (muSupp {l} : Set ℕ)))

class Construction : Prop where
  extend {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] {a : ℕ} (gs : GaugeSpec T.E)
      (hd : HorizontalData W T.E) (bm : BaseMultSpec T) (A : Lane a → Pen T W.C) :
    Seed A → ∃ M : Mix T W a, Core M gs hd bm ∧ ∀ l, M.pen ⟨∅, {l}⟩ = A l

structure MarkerEnergy : Prop where
  rank {b Q} : Frame.OK b Q → b.slots = ∅ → W.r (M.obj b Q) = hmatDet (Q.restr b.mark)
  neutral {b Q} : Frame.OK b Q → b.slots = ∅ → W.Neutral (M.obj b Q)

structure AuxEnergy : Prop where
  rank {b Q} : Frame.OK b Q → b.mark = ∅ → W.r (M.obj b Q) = 1
  semi {b Q} : Frame.OK b Q → b.mark = ∅ → W.Semi (M.obj b Q) (hmatInner Q b.gram)

class Energy : Prop where
  rank {b Q} : Frame.OK b Q → W.r (M.obj b Q) = hmatDet (Q.restr b.mark)
  semi {b Q} : Frame.OK b Q → W.Semi (M.obj b Q) (b.energy Q)

class EnergyService : Prop where
  build {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat]
      (M : Mix T W a) [Laws M] : MarkerEnergy M → AuxEnergy M → Energy M

/-- Image transfer and wall injectivity for a mixed system. -/
class Transfer [Coh.Zonal W] (gs : GaugeSpec T.E) : Prop where
  im_le {ι : Type} [Fintype ι] {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    Frame.Fits b Q d → LitMult.Adm gs d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, LitMult.Adm gs (e i) (t i)) →
    LitMult.ImgLE (hmatOnSet (b.mark : Set ℕ) Q) d m e t →
    (M.mult b Q d m).im ≤ Finset.univ.sup fun i => (M.mult b Q (e i) (t i)).im
  wall_mono {b Q v r} (P : Ec.dyadic T.E) :
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.wallMult gs b Q v P r).Mono
  im_le_at {p h} {S : Zone (some p)} {ι : Type} [Fintype ι]
      {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    CurveGood T.E p → 0 ≤ h →
    Frame.Fits b Q d → LitMult.Adm gs d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, LitMult.Adm gs (e i) (t i)) →
    (∀ v ∈ S, LitMult.ImgLEAt gs v h (hmatOnSet (b.mark : Set ℕ) Q) d m e t) →
    Coh.part W S ((W.place (some p)).red h (M.obj b Q))
      (M.redMult (W.place (some p)) h b Q d m).im ≤
      Finset.univ.sup fun i => (M.redMult (W.place (some p)) h b Q (e i) (t i)).im
  wall_red_mono {p h} {b Q v r} (P : Ec.dyadic T.E) :
    CurveGood T.E p → 0 ≤ h →
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.redMult (W.place (some p)) h b Q (r • v.sq)
      (LitMult.wall T.E gs .E v P.val r)).Mono

class TransferAPI : Prop where
  transfer {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] {a : ℕ}
      (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Core M gs hd bm] [Energy M] :
    Coh.IsoSat W W.place → Transfer M gs

/-- Jointly monic family of integral shortenings. -/
structure Reaches (b : Frame a) (Q P : HMat ℕ) (s : Finset (Back W.G).Arr) : Prop where
  typed {f} : f ∈ s → Arr.On f (M.H b Q) (M.H b P)
  integral {f} : f ∈ s →
    W.Integral (M.obj b P) (M.obj b Q) (Conjectures.Bsd.MegaC14C15.Sheet.arrFront f)
  map_ker {f d m} : f ∈ s → b.Fits Q d → b.Fits P d → ∀ (gs : GaugeSpec T.E),
    LitMult.Adm gs d m → f.map (M.short b Q d m).ker ≤ (M.short b P d m).ker
  joint {U} : U ≤ (M.H b Q).full → (∀ f ∈ s, U ≤ f.ker) → U = ⊥

class Restores : Prop where
  reaches {b : Frame a} {Q P D : HMat ℕ} :
    b.OK Q → b.OK P → D.Step → D.On b.aux → hmatInner D b.gram = 0 →
    P - D ≤ Q → ∃ s, M.Reaches b Q P s

class RestorationThm : Prop where
  restores {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Here]
      (gs : GaugeSpec T.E) (M : Mix T W a) [Laws M] [Action M gs] [Energy M] :
    Nonempty (W.Linear ℂ) → Restores M

end Mix

end Conjectures.Bsd.MegaC14C15
