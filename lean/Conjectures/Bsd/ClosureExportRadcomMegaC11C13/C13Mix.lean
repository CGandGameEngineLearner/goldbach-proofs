import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.Coords
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C08Ext
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Core

/-!
Faithful pure-signature signatures for HorizontalAPI, Mix system, EnergyService,
TransferAPI, SeedService, Construction, Mix.Calibrated, Mix.Aligned.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C04/Horizontal/{Core,Defs,Marker}.lean,
Mix/{Defs,Basic,Action,Core,Energy,EnergySpec,Transfer,TransferAPI,Copies}.lean,
C13/BuildMix/Seed.lean, C13/Reference.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC11C13

open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC11C13
open Conjectures.Bsd.RadcomMegaC11C13.C12

/-! ## 1. HorizontalAPI (`C04/Horizontal/Core.lean`) -/

structure HorizontalOps where
  horiz : (W : Coh) → [CohCoords W] → Curve → HMat ℕ → W.C.Ob
  act : (W : Coh) → [CohCoords W] → (E : Curve) → HMat ℕ → HMat ℕ → LitMult E → W.G.Arr
  marker : (W : Coh) → [CohCoords W] → (T : Tower) → [TowerCoreBridge T] → Finset ℕ → Pen T W.C

class HorizontalAPI : Type 2 where
  ops : HorizontalOps
  neutral_horiz (W : Coh) [CohCoords W] (E : Curve) {s A} :
    hmatPD A s → W.Neutral (ops.horiz W E A)
  r_horiz (W : Coh) [CohCoords W] (E : Curve) {s A} :
    hmatPD A s → W.r (ops.horiz W E A) = (A.restr s).det
  horiz_zero (W : Coh) [CohCoords W] (E : Curve) :
    ops.horiz W E 0 = 1
  horiz_add (W : Coh) [CohCoords W] (E : Curve) {s t A B} :
    hmatPD A s → hmatPD B t → Disjoint s t →
    ops.horiz W E (A + B) = ops.horiz W E A * ops.horiz W E B
  act_one (W : Coh) [CohCoords W] (E : Curve) {s A} :
    hmatPD A s → ops.act W E A A LitMult.one = (W.η.ob (ops.horiz W E A)).id
  act_add (W : Coh) [CohCoords W] {E : Curve} {s A B} {m n : LitMult E} :
    hmatPD A s → hmatPD B s → LitMult.Adm (B - A) m → LitMult.Adm (B - A) n →
    ops.act W E A B (m.add n) = ops.act W E A B m + ops.act W E A B n
  act_comp (W : Coh) [CohCoords W] {E : Curve} {s A B C} {m n : LitMult E} :
    hmatPD A s → hmatPD B s → hmatPD C s →
    LitMult.Adm (B - A) m → LitMult.Adm (C - B) n →
    Arr.comp (ops.act W E B C n) (ops.act W E A B m) = ops.act W E A C (n.mul m)
  integral_act (W : Coh) [CohCoords W] {E : Curve} {s A B c} {m : LitMult E} :
    hmatPD A s → hmatPD B s → LitMult.Good (B - A) m c →
    W.Integral (ops.horiz W E A) ((W.place none).shift c (ops.horiz W E B)) (ops.act W E A B m)
  ob_horiz {W V : Coh} [CohCoords W] [CohCoords V] (F : W.Map V) [MapCoords F]
    (E : Curve) {s A} : hmatPD A s → F.c.ob (ops.horiz W E A) = ops.horiz V E A
  arr_act {W V : Coh} [CohCoords W] [CohCoords V] (F : W.Map V) [MapCoords F]
    {E : Curve} {s A B} {m : LitMult E} :
    hmatPD A s → hmatPD B s → LitMult.Adm (B - A) m →
    F.g.arr (ops.act W E A B m) = ops.act V E A B m

/-! ## 2. Mix system (`Mix/{Defs,Basic,Energy,EnergySpec,Action,Core,Copies,TransferAPI}.lean`) -/

namespace MixX

structure FrameFits {a : ℕ} (b : Frame a) (Q d : HMat ℕ) : Prop where
  ok : b.OK Q
  sub : b.OK (Q - d)
  onMark : d.On b.mark

structure FrameRow {a : ℕ} (b : Frame a) (v : SeedC03.QRow ℕ) : Prop where
  integral : v.Graded (fun _ => qInt) (fun _ => .E) color
  cols : ∀ i j, v i j ≠ 0 → j ∈ b.mark
  ne : v ≠ 0

structure Post (a : ℕ) where
  idx : ℕ
  lane : Lane a

def Post.fr {a : ℕ} (p : Post a) : Frame a := Frame.unary p.idx p.lane
def Post.z {a : ℕ} (p : Post a) : ℕ := ξ p.idx
def Post.u {a : ℕ} (p : Post a) : ℕ := μ p.lane 0

def frameIncidence {a : ℕ} (b : Frame a) : QMat ℕ (Fin a × Fin 4) :=
  ∑ l ∈ b.slots, ∑ j : Fin 4, QMat.single (μ l j) (l.1, j) 1

def frameGram {a : ℕ} (b : Frame a) : HMat ℕ := (frameIncidence b).cov

def frameQInc {a : ℕ} (b : Frame a) : QMat ℕ (Fin a) :=
  ∑ l ∈ b.slots, ∑ j : Fin 4, QMat.single (μ l j) l.1 (qb j)

def frameEnergy {a : ℕ} (b : Frame a) (Q : HMat ℕ) : ℝ :=
  hmatInner (hmatElimOn Q b.mark) (frameGram b)

structure Mix (T : Tower) (W : Coh) (a : ℕ) where
  pen : Frame a → Pen T W.C
  act : Frame a → HMat ℕ → HMat ℕ → LitMult T.E → W.G.Arr
  act_on (b Q R m) :
    Arr.On (act b Q R m) (W.η.ob ((pen b).obj Q)) (W.η.ob ((pen b).obj R))

variable {T : Tower} {W : Coh} {a : ℕ}

abbrev obj (M : Mix T W a) (b : Frame a) : HMat ℕ → W.C.Ob := (M.pen b).obj

def mult (M : Mix T W a) (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) : W.G.Arr :=
  M.act b (Q - d) Q m

class Laws (M : Mix T W a) [W.Strict] : Prop where
  supp {b} : Frame.Valid b → (M.pen b).supp = b.axes
  dom {b} : Frame.Valid b → (M.pen b).dom = b.dom
  ex {b} : Frame.Valid b → PenExt.Ex (M.pen b)
  bundle {b Q} : Frame.OK b Q → W.Bundle (obj M b Q)
  unit : obj M ⊥ 0 = 1
  obj_add {b c Q R} : Frame.Apart b c → b.OK Q → c.OK R →
    obj M (b ⊔ c) (Q + R) = obj M b Q * obj M c R
  map_mul {b c Q Q' R R' s t} :
    Frame.Apart b c → b.OK Q → b.OK Q' → c.OK R → c.OK R' →
    s ∈ T.H (Q' - Q) → t ∈ T.H (R' - R) →
    (M.pen (b ⊔ c)).map (Q + R) (Q' + R') (s * t) =
      (M.pen b).map Q Q' s * (M.pen c).map R R' t

class Linear (M : Mix T W a) [W.C.Linear KB] : Prop where
  linear {b} : Frame.Valid b → PenX.Linear (M.pen b)

class Action (M : Mix T W a) [W.Here] : Prop where
  integral {b Q d m c} :
    FrameFits b Q d → LitMult.Good d m c →
    W.Integral (obj M b (Q - d)) ((W.place none).shift c (obj M b Q)) (mult M b Q d m)
  mult_congr {b Q d m n} :
    FrameFits b Q d → LitMult.Adm d m → LitMult.eqEv m n →
    mult M b Q d m = mult M b Q d n
  mult_one {b Q} :
    Frame.OK b Q → mult M b Q 0 LitMult.one = (W.η.ob (obj M b Q)).id

structure Seed [W.C.Tag] [W.C.Linear KB] (A : Lane a → Pen T W.C) : Prop where
  supp (l) : (A l).supp = μsupp {l}
  dom (l) : (A l).dom = Pen.all (μsupp {l})
  ex (l) : PenExt.Ex (A l)
  linear (l) : PenX.Linear (A l)
  bundle (l) : PenExt.Bun (A l)
  colors (l) : (A l).All (fun X => Colors X (Nat.cast '' (μsupp {l} : Set ℕ)))

class Core (M : Mix T W a) [TowerCoreBridge T] [CohCoords W] [HorizontalAPI] : Prop
    extends Laws M, Linear M, Action M where
  pen_marker {b} :
    Frame.Valid b → b.slots = ∅ → M.pen b = (HorizontalAPI.ops (self := inferInstance)).marker W T b.mark
  mult_marker {b Q d m} :
    FrameFits b Q d → b.slots = ∅ → LitMult.Adm d m →
    mult M b Q d m = (HorizontalAPI.ops (self := inferInstance)).act W T.E (Q - d) Q m
  mult_baseMult {b Q d x} :
    FrameFits b Q d → x ∈ T.H d →
    mult M b Q d (LitMult.baseMult T d x) = W.η.arr ((M.pen b).map (Q - d) Q x)

structure MarkerEnergy (M : Mix T W a) : Prop where
  rank {b Q} : Frame.OK b Q → b.slots = ∅ → W.r (obj M b Q) = (Q.restr b.mark).det
  neutral {b Q} : Frame.OK b Q → b.slots = ∅ → W.Neutral (obj M b Q)

structure AuxEnergy (M : Mix T W a) : Prop where
  rank {b Q} : Frame.OK b Q → b.mark = ∅ → W.r (obj M b Q) = 1
  semi {b Q} : Frame.OK b Q → b.mark = ∅ → W.Semi (obj M b Q) (hmatInner Q (frameGram b))

class Energy (M : Mix T W a) : Prop where
  rank {b Q} : Frame.OK b Q → W.r (obj M b Q) = (Q.restr b.mark).det
  semi {b Q} : Frame.OK b Q → W.Semi (obj M b Q) (frameEnergy b Q)

class EnergyService : Prop where
  build {T : Tower} {W : Coh} {a : ℕ} [T.Laws]
    [W.Strict] [W.Metric] [W.TensorCompat] (M : Mix T W a) [Laws M] :
    MarkerEnergy M → AuxEnergy M → Energy M

def redMult (M : Mix T W a) (v : W.Place) (h : ℝ) (b : Frame a)
    (Q d : HMat ℕ) (m : LitMult T.E) : W.C.Arr :=
  PlaceExt.shadow v h (obj M b (Q - d)) (obj M b Q) (mult M b Q d m)

class Transfer (M : Mix T W a) [Zonal W] : Prop where
  im_le {ι : Type} [Fintype ι] {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    FrameFits b Q d → LitMult.Adm d m →
    (∀ i, FrameFits b Q (e i)) → (∀ i, LitMult.Adm (e i) (t i)) →
    LitMult.ImgLE (onSet (b.mark : Set ℕ) Q) d m e t →
    (mult M b Q d m).im ≤ Finset.univ.sup fun i => (mult M b Q (e i) (t i)).im
  im_le_at {p : Nat.Primes} {h : ℝ} {S : Zone (some p)}
    {ι : Type} [Fintype ι] {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    0 ≤ h → FrameFits b Q d → LitMult.Adm d m →
    (∀ i, FrameFits b Q (e i)) → (∀ i, LitMult.Adm (e i) (t i)) →
    (∀ _ : Unit, LitMult.ImgLEAt p h (onSet (b.mark : Set ℕ) Q) d m e t) →
    Coh.part W S ((W.place (some p)).red h (obj M b Q))
      (redMult M (W.place (some p)) h b Q d m).im ≤
      Finset.univ.sup fun i => (redMult M (W.place (some p)) h b Q (e i) (t i)).im

class TransferAPI : Prop where
  transfer {T : Tower} [T.Laws] [TowerLevels T] [TowerBridge T]
    {W : Coh} [CohCoords W] [HorizontalAPI] {a : ℕ}
    (M : Mix T W a) [Core M] [Energy M] :
    IsoSat W W.place → Transfer M

def LaneCopies (A : Lane a → Pen T W.C) : Prop :=
  ∀ ⦃l m : Lane a⦄, l.1 = m.1 → ∀ ⦃f : ℕ → ℕ⦄, (∀ j, f (μ l j) = μ m j) →
    ∃ e, (A l).IsoOn (PenX.ren (A m) (μsupp {l}) f) e (Pen.all (μsupp {l}))

class Copies (M : Mix T W a) : Prop where
  lanes : LaneCopies fun l => M.pen ⟨∅, {l}⟩

class Construction : Prop where
  extend {T : Tower} [T.Laws] [TowerLevels T] [TowerBridge T]
    {W : Coh} [CohCoords W] [HorizontalAPI] {a : ℕ} (A : Lane a → Pen T W.C) :
    Seed A → ∃ M : Mix T W a, Core M ∧ ∀ l, M.pen ⟨∅, {l}⟩ = A l

def row (a : ℕ) : ℕ → Fin a → ℍ :=
  Function.extend (Function.uncurry (μ (a := a)))
    (fun p : Lane a × Fin 4 => Pi.single p.1.1 (qb p.2)) (fun _ => 0)

class SeedService : Prop where
  exists_seed {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.C.Linear KB] [W.Strict]
    (S : Spectrum T W a) [SpectrumLaws S] :
    ∃ A : Lane a → Pen T W.C, Seed A ∧ LaneCopies A ∧ ∀ l : Lane a, S.Shows (A l) (row a)

structure Calibrated (M : Mix T W a) (Y : CohTests T W.C) : Prop where
  gram {b : Frame a} : b.mark = ∅ → penGram (M.pen b) Y W.d 0 = (frameQInc b).cov
  neutral {b : Frame a} : b.mark = ∅ → W.Neutral (obj M b 0)
  rank {b : Frame a} : b.mark = ∅ → ∀ {u}, u ∈ (M.pen b).dom → W.r (obj M b u) = 1

structure Renewal {V D : Coh} [V.Here] [D.Here] [D.C.Linear KB]
    {P : GoodSet} {G : QGroup} (M : Mix T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop)
    (j : Fin a) (x : ℕ) (o : Renew.Output V D P G T) : Prop where
  valid : o.Valid i old new x
  mixes {b : Frame a} (hm : b.mark = ∅) {l : Lane a}
    (hl : l ∈ b.slots) (he : l.1 = j) (k : Fin 4) (hne : x ≠ μ l k) :
    o.Mixes old x (μ l k) (PenX.slice (M.pen b) {μ l k} 0) (fun z => ‖zS z + qb k‖ ^ 2)

def Aligned {V D : Coh} [V.Here] [D.Here] [D.C.Linear KB]
    {P : GoodSet} {G : QGroup} (M : Mix T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) : Prop :=
  ∀ (j : Fin a) ⦃x : ℕ⦄, color x = .E → ∃ o, Renewal M i old new j x o

end MixX

end Conjectures.Bsd.RadcomMegaC11C13
