import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.BaseExt

/-!
Faithful plain signature export for `C08.CoreTheory` and its eight
internal subtasks (`Atlas`, `Passage`, `Audit`, `Action`, `Fuse`, `Kernels`,
`Gain`, `Focus`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/BSD/RADCOM/C08/Core/{OutputDefs,Theory,Internal}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine

def VisibleSeq (W : Coh) (A : W.C.Ob) (x : ℝ → W.G.Cut) : Prop :=
  ∀ n : ℝ, W.Visible A (x n)

def ulen {C : Sheet} [C.Length] (u : Ultrafilter ℝ) (x : ℝ → C.Cut) : ℝ :=
  limUnder u.toFilter (fun n => len (x n))

def ugap {C : Sheet} [C.Length] (u : Ultrafilter ℝ) (x y : ℝ → C.Cut) : ℝ :=
  ulen u x - ulen u (x ⊓ y)

def cylSeq (W : Coh) (A B : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ → W.G.Cut :=
  fun n => cohCyl W A B (x n) (y n)

def surplus (W : Coh) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) - W.deg A X - W.deg A Y

def Pays (W : Coh) (l : Filter ℝ) (A : W.C.Ob) (q : ℝ) (y : ℝ → W.G.Cut) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in l, ∃ Y : W.G.Cut, W.Reg A Y ∧ dist (y n) Y ≤ ε ∧ s ≤ W.deg A Y + q * len Y + ε

namespace RotorExt

variable {W : Coh} {G : QGroup} (R : Rotor W G)

def disc (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  b * ugap (g.u.map Prod.fst) x y - R.leak g b A x y

def Relay (g : Germ R.rotation) (L b : ℝ) (A : W.C.Ob) (x y x' y' : ℝ → W.G.Cut) : Prop :=
  Tendsto (fun i =>
    let p := i.2.1
    (R.eval p i.2.2).gap
      ((R.down p L b A).map (R.spec p L A (x i.1) ⊓ R.spec p L A (y i.1)))
      (R.spec p b A (x' i.1) ⊓ R.spec p b A (y' i.1)) / pWeight p.val)
    g.u.toFilter (𝓝 0)

structure Collapse (A : W.C.Ob) (x : ℝ → W.G.Cut) (Y : W.G.Cut) : Prop where
  visible (n : ℝ) : W.Visible A (x n)
  target : W.Visible A Y
  leak (g : Germ R.rotation) : g.z = 1 →
    Tendsto (fun b => R.leak g b A x (fun _ => Y) / b) (𝓝[>] 0) (𝓝 0)

structure Agree (A : W.C.Ob) (F P : Profile G) (X Y : W.G.Cut) (D : ℝ) : Prop where
  visible : W.Visible A X
  core : R.action.Core A Y
  nonneg : 0 ≤ D
  bound (g : Germ R.rotation) (u : Z G) (b : ℝ) : 0 < P u → 0 < F (u * g.z) →
    0 < b → b < (u * g.z).R * (F (u * g.z) + P u) →
      R.leak g b A (fun _ => X) (fun n => R.action.tr A Y (Z.tau (-n))) ≤ b * D

structure Gain (T : Kernel W G) (A : W.C.Ob) (F : Profile G) (X U : W.G.Cut)
    (L : ℝ) : Prop where
  core : R.action.Core (T.obj * A) U
  move (u : Ultrafilter ℝ) (hu : u.toFilter ≤ atTop) (y : ℝ → W.G.Cut)
    (hy : ∀ n : ℝ, W.Visible (T.obj * A) (y n))
    (hle : ∀ n : ℝ, y n ≤ cohCyl W T.obj A (T.ker F) X)
    (s : ℝ) (hs : Pays W u.toFilter (T.obj * A) F.comass y s) :
      Pays W u.toFilter (T.obj * A) F.comass
        (fun n => y n ⊓ R.action.tr (T.obj * A) U (Z.tau (-n))) (s - F.comass * L)

class ActionRules : Prop where
  basic : R.action.Basic
  orbit_of_cancellation {A : W.C.Ob} {x : Z G → W.G.Cut} :
    W.Neutral A → (∀ z, W.Visible A (x z)) → W.Cheap A Z.early x →
    (∀ ε : ℝ, 0 < ε → ∃ (S : W.C.Ob) (K B : W.G.Cut),
      R.action.Core S K ∧ R.action.Core (S * A) B ∧ len K < W.r S ∧
      ∀ z, dist (cohCyl W S A (R.action.tr S K z) (x z)) (R.action.tr (S * A) B z)
        ≤ ε * (W.r S - len K)) →
    R.action.Orbit A x
  collapse_tr {A : W.C.Ob} {X : W.G.Cut} : R.action.Core A X →
    Collapse R A (fun n => R.action.tr A X (Z.tau (-n))) X
  cyl {A B : W.C.Ob} {x y : ℝ → W.G.Cut} {X Y : W.G.Cut} :
    Collapse R A x X → Collapse R B y Y →
    Collapse R (A * B) (fun n => cohCyl W A B (x n) (y n)) (cohCyl W A B X Y)
  gap_le {A : W.C.Ob} {x : ℝ → W.G.Cut} {Y X : W.G.Cut} {ε : ℝ} :
    Collapse R A x Y → W.Visible A X →
    (∀ᶠ n in atTop, gap X (x n) ≤ ε) → gap X Y ≤ ε
  agree_len {A : W.C.Ob} {X Y : W.G.Cut} : R.action.Core A Y → W.Visible A X →
    ∀ F P, Agree R A F P X Y (len X)
  exists_agree_thin {A : W.C.Ob} {Y : W.G.Cut} : R.action.Core A Y →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃z y : Z G⦄ ⦃X : W.G.Cut⦄ ⦃F P : Profile G⦄,
        W.Visible A X → X ≤ R.action.tr A Y z →
        F.ThinAt z δ → P.ThinAt y δ →
        Agree R A F P X (R.action.tr A Y y) ε

class KernelRules [W.Strict] : Prop where
  amplify {T : Kernel W G} {A : W.C.Ob} : T.Input R → W.Neutral A →
    0 < W.r A → (KernelExt.amplify T A).Input R
  amplifyRight {T : Kernel W G} {A : W.C.Ob} : T.Input R → W.Neutral A →
    0 < W.r A → (KernelExt.amplifyRight T A).Input R
  map {T : Kernel W G} {B : W.C.Ob} {f : W.G.Arr} : T.Input R → W.Integral T.obj B f →
    f.Iso → W.Neutral B → (KernelExt.map T B f).Input R
  tag {T : Kernel W G} : T.Input R → ∀ r : ℝ, (KernelExt.tag T r).Input R
  core {T : Kernel W G} : T.Input R → ∀ P, R.action.Core T.obj (T.ker P)
  tr_ker {T : Kernel W G} : T.Input R →
    ∀ P z, R.action.tr T.obj (T.ker P) z = T.ker (P.rt z)
  collapse {T : Kernel W G} : T.Input R →
    ∀ M P : Profile G,
      Collapse R T.obj (fun n => T.ker M ⊓ T.ker (P.rt (Z.tau (-n)))) (T.ker (M + P))
  agree_zero {T : Kernel W G} {F P D Q : Profile G} : T.Input R →
    (∀ (θ x y : Z G), 0 < P x → 0 < F (x * θ) → 0 < Q y →
      (x * θ).R * (F (x * θ) + P x) + (y * θ).R * Q y ≤ (y * θ).R * D (y * θ)) →
    Agree R T.obj F P (T.ker D) (T.ker Q) 0

class GainRules : Prop where
  gain {T : Kernel W G} {A : W.C.Ob} {F P : Profile G} {X Y : W.G.Cut} {D : ℝ} :
    Agree R A F P X Y D → KernelExt.Normal T R → F.Lsc →
    Gain R T A F X (cohCyl W T.obj A (T.ker P) Y)
      (D * (P.mass + F.height * (kappa G).real P.support))
  gain_full {T : Kernel W G} {A : W.C.Ob} : KernelExt.Normal T R → W.Neutral A →
    ∀ F X, Gain R T A F X (W.η.ob (T.obj * A)).full 0
  inf {T : Kernel W G} {A : W.C.Ob} {F : Profile G} {X U V : W.G.Cut} {L M : ℝ} :
    Gain R T A F X U L → Gain R T A F X V M → Gain R T A F X (U ⊓ V) (L + M)
  gain_closed (T : Kernel W G) (A : W.C.Ob) (F : Profile G) (X : W.G.Cut) (L : ℝ) :
    IsClosed {U | Gain R T A F X U L}
  bound {T : Kernel W G} {A : W.C.Ob} {F : Profile G} {X U Y : W.G.Cut} {L : ℝ} :
    Gain R T A F X U L → W.Reg (T.obj * A) Y →
    Y ≤ cohCyl W T.obj A (T.ker F) X →
    W.deg (T.obj * A) Y + F.comass * len Y ≤ F.comass * (len U + L)
  clip {T : Kernel W G} {A : W.C.Ob} {F : Profile G} {X U Y : W.G.Cut} {L : ℝ} :
    Gain R T A F X U L → W.Reg (T.obj * A) Y →
    Y ≤ cohCyl W T.obj A (T.ker F) X → W.Clear (T.obj * A) U →
    W.deg (T.obj * A) Y + F.comass * len Y ≤
      W.deg (T.obj * A) (Y ⊓ U) + F.comass * (len (Y ⊓ U) + L)
  nonpos {T : Kernel W G} {F : Profile G} {Y : W.G.Cut} :
    KernelExt.Normal T R → F.Lsc → W.Reg T.obj Y → Y ≤ T.ker F →
    W.deg T.obj Y + F.comass * len Y ≤ 0

class FocusRules : Prop where
  exists_focus {T : Kernel W G} : KernelExt.Normal T R → 0 < T.width →
    ∀ (z : Z G) (ε : ℝ), 0 < ε →
      ∃ F, KernelExt.GoodFocus T F z (W.η.ob T.obj).full ε
  exists_focus_mask [Scaling R.action] {T : Kernel W G} {P : Profile G} :
    KernelExt.Normal T R → P.mass < T.width → P.Lsc → W.Reg T.obj (T.ker P) →
    ∀ (z : Z G) (ε : ℝ), 0 < ε →
      ∃ F, KernelExt.GoodFocus T F z (W.η.ob T.obj).full ε ∧
        ∀ᶠ n in atTop, KernelExt.GoodFocus T F z (T.ker (P.rt (Z.tau (-n)))) ε

class Atlas where
  Lat (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) : Type 1
  rank (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) : RankLat (Lat g b A)
  pin (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) (x : ℝ → W.G.Cut) : Lat g b A
  shorter {g : Germ R.rotation} {L : ℝ} {A : W.C.Ob} (b : ℝ) : Lat g L A → Lat g b A
  pin_mono (g : Germ R.rotation) {b : ℝ} {A : W.C.Ob} {x y : ℝ → W.G.Cut} :
    0 < b → VisibleSeq W A x → VisibleSeq W A y → x ≤ y →
    letI := rank g b A; pin g b A x ≤ pin g b A y
  pin_full (g : Germ R.rotation) {b : ℝ} {A : W.C.Ob} :
    0 < b → W.Bundle A →
    letI := rank g b A; pin g b A (fun _ => (W.η.ob A).full) = ⊤
  len_pin (g : Germ R.rotation) {b : ℝ} {A : W.C.Ob} {x : ℝ → W.G.Cut} :
    0 < b → VisibleSeq W A x →
    letI := rank g b A; len (pin g b A x) = b * ulen (g.u.map Prod.fst) x
  gap_pin (g : Germ R.rotation) {b : ℝ} {A : W.C.Ob} {x y : ℝ → W.G.Cut} :
    0 < b → VisibleSeq W A x → VisibleSeq W A y →
    letI := rank g b A; gap (pin g b A x) (pin g b A y) = R.leak g b A x y
  shorter_pin (g : Germ R.rotation) {b L : ℝ} {A : W.C.Ob} {x : ℝ → W.G.Cut} :
    0 < b → b ≤ L → VisibleSeq W A x →
    shorter b (pin g L A x) = pin g b A x
  gap_shorter {g : Germ R.rotation} {b L : ℝ} {A : W.C.Ob} :
    0 < b → b ≤ L → W.Bundle A → ∀ U V : Lat g L A,
    letI := rank g b A; letI := rank g L A
    gap (shorter b U) (shorter b V) ≤ gap U V
  shorter_sup {g : Germ R.rotation} {b L : ℝ} {A : W.C.Ob} :
    0 < b → b ≤ L → W.Bundle A → ∀ U V : Lat g L A,
    letI := rank g b A; letI := rank g L A
    shorter b (U ⊔ V) = shorter b U ⊔ shorter b V
  relay_iff (g : Germ R.rotation) {b L : ℝ} {A : W.C.Ob} {x y x' y' : ℝ → W.G.Cut} :
    0 < b → b ≤ L →
    VisibleSeq W A x → VisibleSeq W A y → VisibleSeq W A x' → VisibleSeq W A y' →
    letI := rank g b A; letI := rank g L A
    (Relay R g L b A x y x' y' ↔
      shorter b (pin g L A x ⊓ pin g L A y) ≤ pin g b A x' ⊓ pin g b A y')

class Passage : Prop where
  leak_cyl_left (g : Germ R.rotation) {b : ℝ} {A B : W.C.Ob} {s x y : ℝ → W.G.Cut} :
    0 < b → VisibleSeq W A s → VisibleSeq W B x → VisibleSeq W B y →
    R.leak g b (A * B) (cylSeq W A B s x) (cylSeq W A B s y)
      = (W.r A - ulen (g.u.map Prod.fst) s) * R.leak g b B x y
  leak_cyl_right (g : Germ R.rotation) {b : ℝ} {A B : W.C.Ob} {x y s : ℝ → W.G.Cut} :
    0 < b → VisibleSeq W A x → VisibleSeq W A y → VisibleSeq W B s →
    R.leak g b (A * B) (cylSeq W A B x s) (cylSeq W A B y s)
      = R.leak g b A x y * (W.r B - ulen (g.u.map Prod.fst) s)
  relay_cyl_right {g : Germ R.rotation} {b L : ℝ} {A B : W.C.Ob}
    {x y x' y' s : ℝ → W.G.Cut} :
    0 < b → b ≤ L →
    VisibleSeq W A x → VisibleSeq W A y → VisibleSeq W A x' → VisibleSeq W A y' →
    VisibleSeq W B s → Relay R g L b A x y x' y' →
    Relay R g L b (A * B) (cylSeq W A B x s) (cylSeq W A B y s)
      (cylSeq W A B x' s) (cylSeq W A B y' s)
  leak_map (g : Germ R.rotation) {b : ℝ} {A B : W.C.Ob} {f : W.G.Arr} {x y : ℝ → W.G.Cut} :
    0 < b → W.Neutral A → W.Neutral B → W.Integral A B f → f.Mono →
    VisibleSeq W A x → VisibleSeq W A y →
    R.leak g b B (fun n => f.map (x n)) (fun n => f.map (y n)) = R.leak g b A x y
  relay_map {g : Germ R.rotation} {b L : ℝ} {A B : W.C.Ob} {f : W.G.Arr}
    {x y x' y' : ℝ → W.G.Cut} :
    0 < b → b ≤ L → W.Neutral A → W.Neutral B → W.Integral A B f → f.Mono →
    VisibleSeq W A x → VisibleSeq W A y → VisibleSeq W A x' → VisibleSeq W A y' →
    Relay R g L b A x y x' y' →
    Relay R g L b B (fun n => f.map (x n)) (fun n => f.map (y n))
      (fun n => f.map (x' n)) (fun n => f.map (y' n))

class Audit : Prop where
  disc_const (g : Germ R.rotation) {b : ℝ} {A : W.C.Ob} {X Y : W.G.Cut} :
    0 < b → W.Visible A X → W.Visible A Y →
    disc R g b A (fun _ => X) (fun _ => Y) = 0
  disc_cheap (g : Germ R.rotation) {b : ℝ} {A : W.C.Ob} {x y : ℝ → W.G.Cut} :
    0 < b → W.Neutral A → VisibleSeq W A x → VisibleSeq W A y →
    W.Cheap A (g.u.map Prod.fst).toFilter x → W.Cheap A (g.u.map Prod.fst).toFilter y →
    disc R g b A x y = 0
  lower {b : ℝ} {u : Ultrafilter ℝ} (N : ℕ) {A : W.C.Ob} (x y : ℕ → ℝ → W.G.Cut) :
    0 < b → u.toFilter ≤ atTop →
    (∀ i < N, ∀ n, W.Reg A (x i n)) → (∀ i < N, ∀ n, W.Reg A (y i n)) →
    ∀ f : Z G → ℝ, Integrable f (kappa G) →
      (∀ g : Germ R.rotation, g.u.map Prod.fst = u →
        f g.z ≤ ∑ i ∈ Finset.range N, disc R g b A (x i) (y i)) →
      ∀ s < ∫ z, f z ∂kappa G,
        ∀ᶠ n in u.toFilter, s < ∑ i ∈ Finset.range N, surplus W A (x i n) (y i n)

class Fuse : Prop where
  fusion (g : Germ R.rotation) {T : Kernel W G} (P Q D : Profile G) {L b : ℝ} :
    T.Input R → 0 < b → b ≤ L →
    (∀ z, 0 < D z → D z + b / z.R ≤ min (P z + Q z) (L / z.R)) →
    T.Fusion R g P Q D L b

end RotorExt

namespace CoreTasks

def AtlasTask : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law], Nonempty (RotorExt.Atlas R)

def PassageTask : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law], RotorExt.Passage R

def AuditTask : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law] [RotorExt.Atlas R],
    RotorExt.Audit R

def ActionTask : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [RotorExt.Atlas R] [RotorExt.Passage R] [RotorExt.Audit R],
    RotorExt.ActionRules R

def FuseTask : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [RotorExt.Atlas R] [RotorExt.Audit R],
    RotorExt.Fuse R

def KernelsTask : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [RotorExt.Atlas R] [RotorExt.Passage R] [RotorExt.Audit R]
    [RotorExt.ActionRules R] [RotorExt.Fuse R],
    RotorExt.KernelRules R

def GainTask : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [RotorExt.Atlas R] [RotorExt.Passage R] [RotorExt.Audit R]
    [RotorExt.ActionRules R] [RotorExt.Fuse R] [RotorExt.KernelRules R],
    RotorExt.GainRules R

def FocusTask : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [RotorExt.Atlas R] [RotorExt.Passage R] [RotorExt.Audit R]
    [RotorExt.ActionRules R] [RotorExt.Fuse R] [RotorExt.KernelRules R]
    [RotorExt.GainRules R],
    RotorExt.FocusRules R

end CoreTasks

class CoreTheory : Prop where
  action {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : RotorExt.ActionRules R
  kernel {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : RotorExt.KernelRules R
  gain {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : RotorExt.GainRules R
  focus {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : RotorExt.FocusRules R

end Conjectures.Bsd.RadcomMegaC07C08
