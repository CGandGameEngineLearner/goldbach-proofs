import Conjectures.Bsd.ClosureShaAvImpossibleV1.I04OpFsAndFee
import Mathlib.Data.Nat.Prime.Infinite

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Filter Topology

/-! ## Plates, Cabinets, and Basic Squares (FoldedSq.{Plate, Square}) -/

def OpScalar {D : Script} (f : D.R) : Prop :=
  ∃ x : Conjectures.Bsd.ShaAvArenaV2.NSA.Hy D.K, f = Op.scalar x

structure Plate (D : Script) (W : WC (scriptWt D)) [W.Sound] (s : Stamp) extends
    Board D W s where
  calibrated : toBoard.Cal ⊤
  fee_id (w w' : ℝ) :
    (toBoard.can w).Fee (toBoard.can w') toBoard.obj.id
      (max (w - w') 0 * (s.rate * toBoard.obj.vol))
  fee_pow (q) (w w' d : ℝ) (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (toBoard.can w).Fee (toBoard.can w') (toBoard.vert (scriptPow D q d)) 0
  pow_other (u) {q} (hq : q ≠ u.1) (d) :
    (hot u (scriptLift D (scriptPow D q d))).Sends (base u) (base u)
  le_enf (u) : base u ≤ enf u
  ram (u) : (enf u).down (s.ram D u.1) ≤ base u

namespace Plate
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp} (P : Plate D W s)

structure Full : Prop where
  rank_vert {T : D.R} : Op.Pure T → Op.Rat D.n T →
    len (P.vert T).range = P.obj.vol * Op.rank T
  integral {T : D.R} (h : Op.Good D.n T) (w w' : ℝ) (hc : w + Op.cost D.n T ≤ w') :
    (P.can w).Fee (P.can w') (P.vert T) 0
  integral_pr (br : D.Br) (w : ℝ) :
    (P.sep w).Fee (P.sep w) (P.pr {br}) 0
  enf_maps {T : D.Bop} : scriptBopRat D T → ∀ u, scriptBopIntegralAt D T (VPlaceRep u.2) →
    (P.hot u T).Sends (P.enf u) (P.enf u)
  base_maps {T : D.Bop} : scriptBopRat D T → ∀ u, scriptBopIntegralAt D T (VPlaceRep u.2) →
    Script.Bop.BlockConst T (VPlaceRep u.2) → (P.hot u T).Sends (P.base u) (P.base u)

end Plate

structure Cabinet (D : Script) where
  W : WC (scriptWt D)
  [sound : W.Sound]
  menu : Menu
  slot (s : menu) : Plate D W s.val
  full (s) : (slot s).Full
  V (w : ℝ) : W.Bundle
  neutral (w) : (V w).Semistable
  ev (s) (w) : Stage.Obj.Hom (V w).obj (slot s).obj
  ev_integral (s w) : (V w).Fee ((slot s).can w) (ev s w) 0
  surj (s) : ∃ w, Function.Surjective (ev s w)
  inj (s) {w} : w ≤ s.val.width → Function.Injective (ev s w)
  send (T : D.R) (w w') : Stage.Obj.Hom (V w).obj (V w').obj
  send_integral {T : D.R} : Op.Good D.n T → ∀ {w w'}, w + Op.cost D.n T ≤ w' →
    (V w).Fee (V w') (send T w w') 0
  ev_send (s) {T : D.R} : Op.Good D.n T → ∀ {w w'}, w + Op.cost D.n T ≤ w' →
    (ev s w').comp (send T w w') = ((slot s).vert T).comp (ev s w)
  radix (q) {d w w'} : 0 ≤ d → 0 ≤ w → w' = d + w →
    (send 1 d w').range ⊓ (send (scriptPow D q d) w w').range = ⊥
  res (s t) : Stage.Obj.Hom (slot s).obj (slot t).obj
  rhot (s t) (u) : Tower.Hom ((slot s).loc u) ((slot t).loc u)
  res_ev {s t : menu} : t.val.Thin s.val → ∀ w, (res s t).comp (ev s w) = ev t w
  res_act {s t : menu} : t.val.Thin s.val → ∀ {T : D.Bop}, scriptBopRat D T →
    (res s t).comp ((slot s).act T) = ((slot t).act T).comp (res s t)
  rsync {s t : menu} : t.val.Thin s.val → ∀ w w' u,
    ((slot s).can w).Sync ((slot t).can w') (res s t) u (rhot s t u)
  rhot_base {s t : menu} : t.val.Thin s.val → ∀ u,
    (rhot s t u).Sends ((slot s).base u) ((slot t).base u)
  rhot_enf {s t : menu} : t.val.Thin s.val → ∀ u,
    (rhot s t u).Sends ((slot s).enf u) ((slot t).enf u)

instance instCabinetSound {D : Script} (C : Cabinet D) : C.W.Sound := C.sound

structure Square (D : Script) extends Cabinet D where
  V_vol (w) : (V w).obj.vol = max w 0
  slot_vol (s : menu) : (slot s).obj.vol = s.val.width

namespace Cabinet
variable {D : Script} (C : Cabinet D)

def long (n : ℕ) : C.menu := ⟨Stamp.long n, C.menu.reserved n⟩

end Cabinet

/-! ## Pure-Germ Spectator Block Operator & Verbatim Cabinet Fee (Op.Block, Fee.Value) -/

section OpBlockSec
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit

private def opBlock {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {N : ℕ} (b : Arr S (HFin (std N))) (i : Fin N) : Op S K G := by
  classical
  let pt := obj_single_tok S
  let st := pt.choose
  let α := pt.choose_spec.choose
  have hS : S.token = NSA.GermKit.g st α := pt.choose_spec.choose_spec
  have hH : (HFin (std N)).token = NSA.GermKit.g st (fun _ => Fin N) := by
    rw [HFin, NSA.Obj.token_ofToken]
    exact Subtype.ext rfl
  have hD : (DecEqObj S).token = NSA.GermKit.g st (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hS]; rfl
  have hF : (Arr S (HFin (std N))).token = NSA.GermKit.g st (fun k => α k → Fin N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hS, hH]; rfl
  have hM : (opObj S K G).token = NSA.GermKit.g st (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, NSA.Obj.token_ofToken, hS]; rfl
  let pd := exists_pay ((tok_payload (HIdx.idxDec (I := S))).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let pf := exists_pay ((tok_payload b).trans (hF.trans (g_reidx rd _).symm))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let r1 := rd.comp rf
  let d := pay r1.stage (fun k =>
    letI := dv (rf k)
    Matrix.diagonal (fun x => if fv k x = i then (1 : MonoidAlgebra K G) else 0))
  have hd : tok d = (opObj S K G).token := (tok_pay ..).trans (by
    change NSA.GermKit.g rf.stage (fun k => Matrix (α (rd (rf k))) (α (rd (rf k))) (MonoidAlgebra K G)) = _
    rw [g_reidx rf (fun k => Matrix (α (rd k)) (α (rd k)) (MonoidAlgebra K G)),
      g_reidx rd (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)), hM])
  exact fromPayload _ d hd

end OpBlockSec

namespace Fee

open Classical in
def request (M : Menu) (s : Stamp) : Option Stamp → Option M
  | none => none
  | some t => if h : t ∈ M ∧ t.Thin s then some ⟨t, h.1⟩ else none

end Fee

namespace Cabinet
variable {D : Script} (C : Cabinet D) (s : C.menu)

def suffix (t : Option Stamp) : (C.slot s).obj.Cut :=
  (Fee.request C.menu s.val t).elim ⊤ (fun v => (C.res s v).ker)

def web {N : ℕ} (b : NSA.Arr D.S (NSA.HFin (NSA.std N))) (thinner : Fin N → Option Stamp) :
    (C.slot s).obj.Cut :=
  ⨆ i : Fin N, ((C.slot s).vert (opBlock b i)).map (C.suffix s (thinner i))

def probe (p : FeeProbe D) : (C.slot s).obj.Cut :=
  ((C.slot s).act p.A).map (C.web s p.block p.thinner)

open Classical in
def shrink (p : FeeProbe D) (u : FinPlace D.K) : ((C.slot s).loc u).Lat :=
  if (C.slot s).enf u = (C.slot s).base u then (C.slot s).base u
  else ((C.slot s).base u).imposeSet p.extra ((C.slot s).hot u) ((C.slot s).base u)

theorem shrink_le (p : FeeProbe D) (u : FinPlace D.K) :
    C.shrink s p u ≤ (C.slot s).base u := by
  unfold shrink
  split
  · exact le_rfl
  · exact fun _ h => ((Tower.Lat.mem_imposeSet).mp h).1

theorem shrink_eq (p : FeeProbe D) {u : FinPlace D.K}
    (h : (C.slot s).enf u = (C.slot s).base u) :
    C.shrink s p u = (C.slot s).base u := by
  unfold shrink; exact ite_eq_left h

theorem shrink_fin (p : FeeProbe D) :
    ∀ᶠ u in cofinite, C.shrink s p u = (C.slot s).base u :=
  (C.slot s).enf_fin.mono fun _ => C.shrink_eq s p

abbrev shrunk (p : FeeProbe D) (w : ℝ) : C.W.Bundle :=
  ((C.slot s).can w).modify (C.shrink s p) (C.shrink_fin s p)

def ordinary : ℝ := ((C.slot s).can s.val.width).mass

def extra (p : FeeProbe D) : ℝ :=
  C.ordinary s - (C.shrunk s p s.val.width).price (C.probe s p)

open Classical in
def fee (f : Fee D) : ℝ :=
  if h : f.Valid C.menu then
    f.probe.elim (C.ordinary ⟨_, h.mem⟩) (C.extra ⟨_, h.mem⟩)
  else 0

end Cabinet

namespace Square
variable {D : Script} (S : Square D)

abbrev Sections := ∀ w : ℝ, (S.V w).obj.Cut

def Module (T : S.Sections) : Prop :=
  ∀ ⦃f : D.R⦄, Op.Good D.n f → OpScalar f → ∀ ⦃w w'⦄, w + Op.cost D.n f ≤ w' →
    (S.send f w w').map (T w) ≤ T w'

def PrefixClosed (T : S.Sections) : Prop :=
  ∀ ⦃w w'⦄, w ≤ w' → (S.send 1 w w').comap (T w') = T w

def gen (T : S.Sections) (s : ℝ) : S.Sections :=
  fun w => ⨆ (f : D.R) (_ : Op.Good D.n f) (_ : OpScalar f) (_ : s + Op.cost D.n f ≤ w),
    (S.send f s w).map (T s)

abbrev LongSeq := ∀ n, (S.slot (S.long n)).obj.Cut

def evalLong (T : S.Sections) : S.LongSeq :=
  fun n => (S.ev _ _).map (T ((n : ℕ) + 1 : ℝ))

def vertMotion (v : AllVPlace D.K) : S.W.C.Motion :=
  S.W.C.trivialMotion (VPlaceWeight v.2) (VPlaceWeight_pos v.2)

end Square

/-! ## Histories & Delays (Tape.{History, Delay}) -/

structure Move (K : Type) [Field K] (L : Type*) where
  v : AllVPlace K
  d : ℝ
  nonneg : 0 ≤ d
  X : L

abbrev History (K : Type) [Field K] (L : Type*) := List (Move K L)

namespace History
variable {K : Type} [Field K] {L M : Type*}

def instCut (f : L → M) (B : History K L) : History K M :=
  B.map fun m => ⟨m.v, m.d, m.nonneg, f m.X⟩

def On (P : L → Prop) (B : History K L) : Prop := ∀ m ∈ B, P m.X
def At (P : AllVPlace K → Prop) (B : History K L) : Prop := ∀ m ∈ B, P m.v
abbrev Active [NumberField K] (B : History K L) : Prop := B.At fun v => Unram K v.1

end History

structure Delay (L : Type*) [RankLat L] where
  Small : L → Prop
  deg : L → ℝ
  value : ℝ → ℝ

namespace Delay
variable {L : Type*} [RankLat L] (D : Delay L)

def Opt (s : ℝ) (X : L) : Prop := D.Small X ∧ D.deg X + s * len X = D.value s
def leader (s : ℝ) : L := sSup {X | D.Opt s X}

structure Good : Prop where
  sup {X Y} : D.Small X → D.Small Y → D.Small (X ⊔ Y)
  inf {X Y} : D.Small X → D.Small Y → D.Small (X ⊓ Y)
  super {X Y} : D.Small X → D.Small Y →
    D.deg X + D.deg Y ≤ D.deg (X ⊓ Y) + D.deg (X ⊔ Y)
  closed : IsClosed {z : L × ℝ | D.Small z.1 ∧ z.2 ≤ D.deg z.1}
  bound {X} : D.Small X → ∀ s, D.deg X + s * len X ≤ D.value s
  attain (s) : ∃ X, D.Opt s X

end Delay

/-! ## Vertical Arithmetic on the Tape & TapeTheory (Tape.{Basic, Theory}) -/

structure Tape {D : Script} (S : Square D) where
  catR : Stage
  [fullR : catR.Full]
  Reg : catR.Obj
  take : S.LongSeq → Reg.Cut
  act : D.R → Stage.Obj.Hom Reg Reg
  vert (v : AllVPlace D.K) : Tower (S.vertMotion v)
  put (v : AllVPlace D.K) (w : ℝ) : (S.V w).obj →+ vert v
  digit (q : Nat.Primes) (d w : ℝ) : Stage.Obj.Hom (S.V w).obj (S.V d).obj
  digAct (q : Nat.Primes) (d : ℝ) : D.R → Stage.Obj.Hom (S.V d).obj (S.V d).obj

instance instTapeFullR {D : Script} {S : Square D} (t : Tape S) : t.catR.Full := t.fullR

namespace Tape
variable {D : Script} {S : Square D} (t : Tape S)

abbrev Cut := t.Reg.Cut
abbrev Hist := History D.K t.Cut

def generic (T : S.Sections) : t.Cut := t.take (S.evalLong T)
def span (T : S.Sections) (s : ℝ) : t.Cut := t.generic (S.gen T s)

def sat (X : t.Cut) : S.Sections :=
  fun w => ⨆ (T : S.Sections) (_ : S.Module T) (_ : ∀ u, (S.V u).deg (T u) = 0) (_ : t.generic T ≤ X), T w

def Small (X : t.Cut) : Prop :=
  ∃ h : ℝ, ∀ w : ℝ, w * len X ≤ len (t.sat X w) + h

def ht (X : t.Cut) : ℝ :=
  ⨆ w : ℝ, w * len X - len (t.sat X w)

def Cheap (X : t.Cut) : Prop := t.Small X ∧ t.ht X = 0
def Adm (X : t.Cut) : Prop := X ∈ closure {Y | t.Small Y}

def read (q : Nat.Primes) (d : ℝ) (X : t.Cut) : (S.V d).obj.Cut :=
  limUnder (𝓝[{Y | t.Small Y}] X) (fun Y => ⨆ w, (t.digit q d w).map (t.sat Y w))

def red (v : AllVPlace D.K) (X : t.Cut) : (t.vert v).Sub := by
  classical
  exact if t.Adm X then Classical.epsilon fun U =>
    ∀ d : ℝ, 0 ≤ d →
      let L : (t.vert v).Lat := 0
      ∀ x : t.vert v,
        (∃ y ∈ L, y ∈ U ∧ x - y ∈ L.down d) ↔
        ∃ z ∈ t.read v.1 d X, x - t.put v d z ∈ L.down d
  else ⊥

private theorem adm_part_i {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L K : T.Lat) : T.Adm (fun x => x ∈ L.sg ⊓ U.sg ⊔ K.sg) := by
  have h : T.Adm (fun x => x ∈ L.sg ⊓ U.sg) := by
    rw [inf_comm]
    exact U.adm.inter L.adm L.lower.choose_spec
  obtain ⟨a, ha⟩ := (L.prod K).upper
  refine ((h.prod K.adm).image a (fun _ hp => ha ⟨hp.1.1, hp.2⟩)
    (T.fst T + T.snd T).safe).congr fun x => ?_
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨_, hp, e⟩ => ⟨_, hp.1, _, hp.2, e⟩,
    fun ⟨y, h, _, k, e⟩ => ⟨(y, _), ⟨h, k⟩, e⟩⟩

def subPart {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L K : T.Lat) : T.Lat where
  sg := L.sg ⊓ U.sg ⊔ K.sg
  adm := adm_part_i U L K
  rolls := by
    intro s h x k
    obtain ⟨_, hy, _, hz, rfl⟩ := AddSubgroup.mem_sup.mp k
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_, ⟨L.rolls h hy.1, U.rolls s hy.2⟩, _, K.rolls h hz, rfl⟩
  lower := let ⟨a, h⟩ := K.lower; ⟨a, h.trans le_sup_right⟩
  upper := let ⟨a, h, k⟩ := (L.upper_ev.and K.upper_ev).exists
           ⟨a, sup_le (le_trans inf_le_left h) k⟩

def step (v : AllVPlace D.K) (X : t.Cut) (d : ℝ) (L : (t.vert v).Lat) :
    (t.vert v).Lat :=
  subPart (t.red v X) L (L.down d)

def lat (B : t.Hist) (v : AllVPlace D.K) : (t.vert v).Lat := by
  classical
  exact B.foldr (fun m L => if m.v = v then t.step v m.X m.d L else L) 0

def loss (B : t.Hist) (v : AllVPlace D.K) (X : t.Cut) : ℝ :=
  (t.red v X).idx 0 (t.lat B v)

def deg (B : t.Hist) (X : t.Cut) : ℝ :=
  -t.ht X - ∑ᶠ v, VPlaceWeight v.2 * t.loss B v X

def sol (B : t.Hist) : S.Sections :=
  fun w => sSup {Y | ∀ x ∈ Y, ∀ v, t.put v w x ∈ t.lat B v}

def sec (B : t.Hist) (X : t.Cut) : S.Sections :=
  fun w => t.sol B w ⊓ t.sat X w

def delay (B : t.Hist) : Delay t.Cut where
  Small := t.Small
  deg := t.deg B
  value := fun w => len (t.sol B w)

def Opt (B : t.Hist) (s : ℝ) (X : t.Cut) : Prop :=
  t.Small X ∧ t.deg B X + s * len X = len (t.sol B s)

def hn (B : t.Hist) (s : ℝ) : t.Cut := (t.delay B).leader s
def Stable (f : D.R) (X : t.Cut) : Prop := (t.act f).map X ≤ X
def Sp (X : t.Cut) : Prop := ∀ ⦃f : D.R⦄, Op.Good D.n f → Op.Pure f → t.Stable f X

structure Color (q : Nat.Primes) (w : ℝ) (m : ℕ) where
  proj : Fin m → Stage.Obj.Hom t.Reg t.Reg
  ortho (i j) : proj i * proj j = if i = j then proj i else 0
  sum : ∑ i, proj i = 1
  rank (i) : len (proj i).range = 1 / (m : ℝ)
  cheap (i) {X} : t.Cheap X → (proj i).map X ≤ X
  commute (i) {f : D.R} : Op.Good D.n f → Op.cost D.n f ≤ 0 →
    t.act f * proj i = proj i * t.act f
  shift (i j) : j.val = (i.val + 1) % m →
    t.act (scriptPow D q w) * proj i = proj j * t.act (scriptPow D q w)
  speed {f : D.R} {k : ℕ} : Op.Good D.n f → Op.cost D.n f ≤ k * w → ∀ i j : Fin m,
    (∀ a : ℕ, a ≤ k → j.val ≠ (i.val + a) % m) → proj j * t.act f * proj i = 0

structure Valid : Prop where
  total_cut : total t.Cut = 1
  act_one : t.act 1 = 1
  act_add {f g : D.R} : Op.Rat D.n f → Op.Rat D.n g → t.act (f + g) = t.act f + t.act g
  act_mul {f g : D.R} : Op.Rat D.n f → Op.Rat D.n g → t.act (f * g) = t.act f * t.act g
  len_act_range {f : D.R} : Op.Rat D.n f → Op.Pure f → len (t.act f).range = Op.rank f
  take_bot : t.take ⊥ = ⊥
  take_top : t.take ⊤ = ⊤
  take_inf (X Y) : t.take (X ⊓ Y) = t.take X ⊓ t.take Y
  take_sup (X Y) : t.take (X ⊔ Y) = t.take X ⊔ t.take Y
  len_take (X : S.LongSeq) {r : ℝ} :
    Tendsto (fun n => len (X n) / (n + 1 : ℝ)) atTop (𝓝 r) → len (t.take X) = r
  take_act {f : D.R} (hf : Op.Rat D.n f) (X : S.LongSeq) :
    t.take (fun n => ((S.slot _).vert f).map (X n)) = (t.act f).map (t.take X)
  generic_inf (T U) : t.generic (T ⊓ U) = t.generic T ⊓ t.generic U
  generic_sup (T U) : t.generic (T ⊔ U) = t.generic T ⊔ t.generic U
  len_le_generic {T} (hT : S.Module T) {w : ℝ} (hw : 0 ≤ w) :
    len (T w) ≤ w * len (t.generic T)
  tendsto_generic {T} (hT : S.Module T) :
    Tendsto (fun w => len (T w) / w) atTop (𝓝 (len (t.generic T)))
  module_sat (X) : S.Module (t.sat X)
  deg_sat (X w) : (S.V w).deg (t.sat X w) = 0
  sat_inf (X Y) : t.sat (X ⊓ Y) = t.sat X ⊓ t.sat Y
  generic_sat_le (X) : t.generic (t.sat X) ≤ X
  generic_sat {X} (hX : t.Small X) : t.generic (t.sat X) = X
  le_sat {X} {T} (hT : S.Module T) (hneut : ∀ w, (S.V w).deg (T w) = 0)
      (hle : t.generic T ≤ X) : T ≤ t.sat X
  le_sat_of_small {X} {T} (hT : S.Module T) (hX : t.Small X) (hle : t.generic T ≤ X) :
    T ≤ t.sat X
  sat_act {f : D.R} (hf : Op.Good D.n f) {w w'} (hw : w + Op.cost D.n f ≤ w') (Y) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w')
  comap_sat_scalar {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f) (hne : f ≠ 0)
      {w w'} (hw : w + Op.cost D.n f ≤ w') (Y) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w
  stable_scalar {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) {X} (hX : t.Adm X) :
    t.Stable f X
  generic_map_le {f : D.R} (hf : Op.Good D.n f) {T U} (hT : S.Module T) {c}
      (hc : Op.cost D.n f ≤ c)
      (h : ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) :
    (t.act f).map (t.generic T) ≤ t.generic U
  module_gen (T s) : S.Module (S.gen T s)
  gen_le {T} (hT : S.Module T) (s) : S.gen T s ≤ T
  gen_self {T} (hT : S.Module T) (s) : S.gen T s s = T s
  len_gen {T} (hT : S.Module T) (hpr : S.PrefixClosed T) {s w : ℝ} (hs : s ≤ w) :
    len (S.gen T s w) = len (T s) + (w - s) * len (t.span T s)
  len_support {T} (hT : S.Module T) (hpr : S.PrefixClosed T) (s w : ℝ) :
    len (T s) + (w - s) * len (t.span T s) ≤ len (T w)
  span_mono {T} (hT : S.Module T) : Monotone (t.span T)
  gen_cover {T} (hT : S.Module T) {q r : Nat.Primes} (hqr : q ≠ r)
      {s w δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hw : w = s + (n + 1 : ℝ) * δ) :
    S.gen T s w ≤ ⨆ i : Fin (n + 1),
      (S.send (scriptPow D q (i.val * δ) * scriptPow D r ((n - (i.val : ℝ)) * δ)) (s + δ) w).map (T (s + δ))
  digit_self (q d) : t.digit q d d = Stage.Obj.id (S.V d).obj
  digit_ker (q) {d} (hd : 0 ≤ d) (w) :
    (t.digit q d w).ker = (S.send (scriptPow D q d) (w - d) w).range
  digit_prefix (q d) {w w'} (hw : w ≤ w') :
    (t.digit q d w').comp (S.send 1 w w') = t.digit q d w
  digit_integral (q d w) : (S.V w).Fee (S.V d) (t.digit q d w) 0
  digAct_integral (q d) {f : D.R} (hf : Op.Good D.n f) :
    (S.V d).Fee (S.V d) (t.digAct q d f) 0
  digit_act (q d) {f : D.R} (hf : Op.Good D.n f) {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (t.digit q d w').comp (S.send f w w') = (t.digAct q d f).comp (t.digit q d w)
  read_sat (q d) {X} (hX : t.Small X) :
    t.read q d X = ⨆ w, (t.digit q d w).map (t.sat X w)
  len_read (q) {d} (hd : 0 ≤ d) {X} (hX : t.Adm X) :
    len (t.read q d X) = d * len X
  deg_read (q d) {X} (hX : t.Adm X) : (S.V d).deg (t.read q d X) = 0
  read_mono (q d) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (h : X ≤ Y) :
    t.read q d X ≤ t.read q d Y
  read_map (q d) {f : D.R} (hf : Op.Good D.n f) {X Y}
      (hX : t.Adm X) (hY : t.Adm Y) (h : (t.act f).map X ≤ Y) :
    (t.digAct q d f).map (t.read q d X) ≤ t.read q d Y
  len_digAct_map_read_crt {X} (hX : t.Small X)
      {p} {v : FinEmb D.K p} {d : ℝ} (hd : 0 ≤ d)
      {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
      (h : Op.DivAt D.n v d (1 - f))
      (he : ∀ w : FinEmb D.K p, VPlace.mk w ≠ VPlace.mk v → Op.DivAt D.n w d f) :
    len ((t.digAct p d f).map (t.read p d X)) = VPlaceWeight (VPlace.mk v) * d * len X
  read_cheap (q d) {X} (hX : t.Cheap X) : t.read q d X = t.sat X d
  read_rebate (s : Finset Nat.Primes) {f : D.R} (hf : Op.Good D.n f) {X Y}
      (hX : t.Small X) (hY : t.Small Y) (d : Nat.Primes → ℝ) :
    let I := (t.act f).map X ⊔ Y
    (∑ q ∈ s, gap (t.read q (d q) I)
        ((t.digAct q (d q) f).map (t.read q (d q) X) ⊔ t.read q (d q) Y))
      ≤ t.ht X + t.ht Y + Op.cost D.n f
  vert_rank (v) : (t.vert v).rank = 1
  rank_red (v) {X} (hX : t.Adm X) : (t.red v X).rank = len X
  red_mono (v) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (h : X ≤ Y) :
    t.red v X ≤ t.red v Y
  red_cheap (v) {X Y} (hX : t.Cheap X) (hY : t.Cheap Y) :
    let L : (t.vert v).Lat := 0
    L.sg ⊓ (t.red v (X ⊔ Y)).sg =
      L.sg ⊓ (t.red v X).sg ⊔ L.sg ⊓ (t.red v Y).sg
  sol_nil : t.sol [] = ⊤
  deg_sol (B w) : (S.V w).deg (t.sol B w) = 0
  module_sol (B) : S.Module (t.sol B)
  prefixClosed_sol (B) : S.PrefixClosed (t.sol B)
  sol_act {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
      {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol B w'
  sol_gate (g : Gate) (B : t.Hist) (w) :
    t.sol (B.instCut (t.act (Op.gate g)).map) w =
      (S.send (Op.gate g) w w).map (t.sol B w)
  comap_sol_block {q} {B : t.Hist} (hq : B.At (fun v => v.1 ≠ q)) {d w w'}
      (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (S.send (scriptPow D q d) w w').comap (t.sol B w') = t.sol B w
  sol_anti (m B) : t.sol (m :: B) ≤ t.sol B
  sol_cons {m : Move D.K t.Cut} (h : t.Small m.X) (B) :
    t.sec B m.X ≤ t.sol (m :: B)
  sol_shift (m : Move D.K t.Cut) (B) {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
      (hdiv : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol (m :: B) w'
  len_sec_le (B) {X} (hX : t.Small X) {a b} (hab : a ≤ b) :
    len (t.sec B X b) ≤ len (t.sec B X a) + (b - a) * len X
  sec_growth (B) {X} (hX : t.Small X) :
    Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X))
  cheap_top : t.Cheap ⊤
  cheap_bot : t.Cheap ⊥
  small_map {f : D.R} (hf : Op.Good D.n f) {X} (hX : t.Small X) :
    t.Small ((t.act f).map X)
  small_comap {f : D.R} (hf : Op.Good D.n f) {Y} (hY : t.Small Y) :
    t.Small ((t.act f).comap Y)
  deg_grade {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
      {X Y} (hX : t.Small X) (hY : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deg B X + t.deg B Y ≤ t.deg B K + t.deg B I + Op.cost D.n f * (len I - len Y)
  delay_good (B) : (t.delay B).Good
  opt_span (B s) : t.Opt B s (t.span (t.sol B) s)
  sp_hn {B : t.Hist} (hB : B.On t.Sp) (s) : t.Sp (t.hn B s)
  stable_hn {f : D.R} (hf : Op.Good D.n f) (hz : Op.cost D.n f ≤ 0)
      {B : t.Hist} (hB : B.On (t.Stable f)) (s) :
    t.Stable f (t.hn B s)
  close_history {B : t.Hist} (hB : B.On t.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)
  exists_color (q : Nat.Primes) {w : ℝ} {m : ℕ} : 0 < w → 0 < m → Nonempty (t.Color q w m)

end Tape

class TapeTheory : Prop where
  exists_valid {D : Script} (S : Square D) : ∃ t : Tape S, t.Valid

namespace Square
variable [TapeTheory] {D : Script} (S : Square D)

def tape : Tape S := (TapeTheory.exists_valid S).choose
theorem tape_valid : S.tape.Valid := (TapeTheory.exists_valid S).choose_spec

end Square

/-! ## Folded Squares & Models (FoldedSq.Tie, Ops.Model) -/

namespace Square
variable {D : Script} [TapeTheory]

structure Core (S : Square D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop where
  adm {X} : Good X → S.tape.Adm X
  bot : Good ⊥
  top : Good ⊤
  grade {X Y} (hx : Good X) (hy : Good Y) {T : D.R} (h : Op.Good D.n T) :
    Good (X ⊓ (S.tape.act T).comap Y) ∧ Good ((S.tape.act T).map X ⊔ Y)
  show_grade (s) {X Y} (hx : Good X) (hy : Good Y) {T : D.R} (h : Op.Good D.n T) :
    view s (X ⊓ (S.tape.act T).comap Y) =
      view s X ⊓ ((S.slot s).vert T).comap (view s Y) ∧
    view s ((S.tape.act T).map X ⊔ Y) =
      ((S.slot s).vert T).map (view s X) ⊔ view s Y
  split (s) {X} : Good X → (S.slot s).Split (view s X)
  len_branch (s br) {X} : Good X →
    len ((S.slot s).branch br (view s X)) = s.val.width / scriptG D * len X
  cal_branch (s br) {X} : Good X →
    (S.slot s).Cal ((S.slot s).branch br (view s X))

structure Kernel (S : Square D) (Good : S.tape.Cut → Prop) : Prop where
  ev_kernel {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (s w) :
    len (S.tape.sol B w ⊓ (S.ev s w).ker) =
      len (S.tape.sol B (w - s.val.width))

structure Dense (S : Square D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends S.Core Good view, S.Kernel Good where
  small {X} : Good X → S.tape.Small X
  hits {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ X, Good X ∧ S.tape.Opt B w X ∧ ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ view s X

structure Tie (S : Square D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends S.Core Good view, S.Kernel Good where
  closed : IsClosed {X | Good X}
  dense {X} : Good X → X ∈ closure {Y | Good Y ∧ S.tape.Small Y}
  good_hn {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (w) :
    Good (S.tape.hn B w)
  ev_le {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (s w) :
    (S.ev s w).map (S.tape.sol B w) ≤ view s (S.tape.hn B w)

end Square

structure FoldedSq (D : Script) [TapeTheory] extends Square D where
  Good : toSquare.tape.Cut → Prop
  view : ∀ s, toSquare.tape.Cut → (slot s).obj.Cut
  tie : toSquare.Tie Good view

namespace FoldedSq
variable {D : Script} [TapeTheory] (S : FoldedSq D)

structure Fine (X : S.tape.Cut) : Prop where
  good : S.Good X
  small : S.tape.Small X

structure Nice (X : S.tape.Cut) : Prop extends S.Fine X where
  inv : S.tape.Sp X

private theorem gap_sup_sum {L : Type*} [ValLat L] [OrderBot L] {ι : Type*}
    (s : Finset ι) (f : ι → L) (x : L) :
    gap (s.sup f) x ≤ ∑ i ∈ s, gap (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_of_le (bot_le : ⊥ ≤ x)]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have h := gap_sup_le (f a) (s.sup f) x x
    rw [sup_idem] at h
    exact h.trans (add_le_add le_rfl ih)

private theorem isClosed_completeSublattice {L : Type*} [RankLat L] (S : CompleteSublattice L) :
    IsClosed (S : Set L) := by
  apply isClosed_of_closure_subset
  intro x hx
  let y := sInf ((S : Set L) ∩ Set.Ici x)
  have ym : y ∈ S := S.sInfClosed Set.inter_subset_left
  have xy : x ≤ y := le_sInf fun _ h => h.2
  suffices yx : y ≤ x from le_antisymm yx xy ▸ ym
  by_contra ne
  have pos : 0 < gap y x := by
    rw [gap_of_ge xy]
    exact sub_pos_of_lt (strictMono_len (lt_of_le_not_ge xy ne))
  obtain ⟨ε, εpos, εlt⟩ := exists_between pos
  let b := fun n : ℕ => ε / 2 / 2 ^ n
  have sum : HasSum b ε := hasSum_geometric_two' _
  choose f fm fd using fun n => Metric.mem_closure_iff.mp hx (b n) (by unfold b; positivity)
  have d n : dist (f n) x ≤ b n := by rw [dist_comm]; exact (fd n).le
  have lim : Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) d sum.summable.tendsto_atTop_zero)
  have hsup : Tendsto (fun s : Finset ℕ => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
    have : (⨆ s : Finset ℕ, s.sup f) = ⨆ i, f i :=
      le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
        (iSup_le fun i => le_iSup_of_le {i} (by simp))
    rw [← this]
    exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)
  have yi : y ≤ ⨆ i, f i := sInf_le
    ⟨S.sSupClosed (Set.range_subset_iff.mpr fm), le_of_tendsto' lim (le_iSup _)⟩
  have hgle : gap (⨆ i, f i) x ≤ ε :=
    le_of_tendsto_of_tendsto' (tendsto_gap hsup tendsto_const_nhds) sum
      (fun s => (gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _ =>
        (by rw [dist_eq_d1]; exact le_add_of_nonneg_right (gap_nonneg ..) : gap (f i) x ≤ dist (f i) x).trans (d i)))
  exact εlt.not_ge ((gap_mono_left yi x).trans hgle)

instance instValLatSublat {L : Type*} [RankLat L] (S : CompleteSublattice L) : ValLat S where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance instRankLatSublat {L : Type*} [RankLat L] (S : CompleteSublattice L) : RankLat S where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  strict := ⟨fun _ _ h => strictMono_len (L := L) h⟩
  complete := (isClosed_completeSublattice S).completeSpace_coe

def states : CompleteSublattice S.tape.Cut :=
  sInf {L | (∀ ⦃X⦄, S.Nice X → X ∈ L) ∧ (∀ g ⦃X⦄, X ∈ L → (S.tape.act (Op.gate g)).map X ∈ L)}

def motion : GateAction S.states :=
  Classical.epsilon fun ρ => ∀ g (X : S.states), (ρ g X).val = (S.tape.act (Op.gate g)).map X.val

def cheapSet : Set S.states := {X | S.tape.Cheap X.val}

abbrev State [FlagTheory.{1}] : Type 1 := F S.states

theorem total_cut : total S.states = 1 := by
  have h1 : total S.states = total S.tape.Cut := rfl
  rw [h1]
  exact S.tape_valid.total_cut

end FoldedSq

structure Model (D : Script) [TapeTheory] [FlagTheory.{1}] extends FoldedSq D where
  meter : Meter (FoldedSq.State toFoldedSq)
  action : meter.action = FoldedSq.motion toFoldedSq
  cheap_dial (a t) : toFoldedSq.tape.Cheap (cut (meter.dial a) t).val
  cheap_eval (z : Chamber) (t) : toFoldedSq.tape.Cheap (cut (meter.eval z) t).val

abbrev Requested (D : Script) [TapeTheory] [FlagTheory.{1}] (M : Menu) :=
  {S : Model D // M ≤ S.menu}

/-! ## Ops Sites, Space, PriceTheory, OpsTheory (Ops.{Site, Space, BasicTheory, Theory}) -/

namespace Ops

structure CashLaw {X I : Type*} [Flags X] [Fintype I] (w : I → ℝ) (D : Set X) (p : (I → X) → X) : Prop where
  pos : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1
  sup_mem : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ⊔ y ∈ D
  shift_mem : ∀ ⦃x⦄, x ∈ D → ∀ r, shift x r ∈ D
  mono : ∀ ⦃x y⦄, (∀ i, x i ∈ D) → (∀ i, y i ∈ D) → x ≤ y → p x ≤ p y
  cash : ∀ ⦃x⦄, (∀ i, x i ∈ D) → ∀ r : I → ℝ,
    p (fun i => shift (x i) (r i)) = shift (p x) (∑ i, w i * r i)
  trace : ∀ ⦃x⦄, (∀ i, x i ∈ D) → len (p x) = ∑ i, w i * len (x i)
  dist_le : ∀ ⦃x y⦄, (∀ i, x i ∈ D) → (∀ i, y i ∈ D) →
    dist (p x) (p y) ≤ ∑ i, w i * dist (x i) (y i)

structure PriceLaw {V X : Type*} [Fintype V] [Flags X]
    (w : V → ℝ) (meter : Meter X) (price : (V → X) → X) : Prop where
  zero : price 0 = 0
  lip (x y) : dist (price x) (price y) ≤ ∑ v, w v * dist (x v) (y v)
  mono : Monotone price
  cash (x : V → X) (r : V → ℝ) :
    price (fun v => shift (x v) (r v)) = shift (price x) (∑ v, w v * r v)
  trace (x) : len (price x) = ∑ v, w v * len (x v)
  act (x : V → X) (g : Gate) :
    price (fun v => meter.act g (x v)) = meter.act g (price x)
  diag (z : Chamber) : price (fun _ => meter.eval z) = meter.eval z

structure Site [FlagTheory.{1}] {V : Type} [Fintype V] (w : V → ℝ) (B : Type) where
  w_pos : ∀ v, 0 < w v
  w_sum : ∑ v, w v = 1
  budget : B → ℝ
  budget_nonneg : ∀ b, 0 ≤ budget b
  L : Type 1
  [rankLat : RankLat L]
  total_one : total L = 1
  meter : Meter (F L)
  price : (V → F L) → F L
  aux : F L → F L
  law : PriceLaw w meter price
  price_inc {A J : Set ℕ} (h : Disjoint A J) (c d : V → Chamber)
      (hc : ∀ v, (c v).On A) (hd : ∀ v, (d v).On J) :
    size (price (meter.eval ∘ c)) ^ 2 ≤
      pair (price (fun v => cadd (meter.eval (c v)) (meter.eval (d v))))
        (price (meter.eval ∘ c))
  aux_act (x) (g : Gate) : aux (meter.act g x) = meter.act g (aux x)
  aux_size (x) : size (aux x) ≤ size x
  aux_asymptote (x) : Tendsto (fun t : ℝ => dil t⁻¹ (aux (dil t x))) atTop (𝓝 x)

instance instSiteRankLat [FlagTheory.{1}] {V : Type} [Fintype V] {w : V → ℝ} {B : Type}
    (s : Site w B) : RankLat s.L := s.rankLat

namespace Site
variable [FlagTheory.{1}] {V : Type} [Fintype V] {w : V → ℝ} {B : Type} (s : Site w B)

abbrev X := F s.L
def atom (c : V → Chamber) : s.X := s.price (s.meter.eval ∘ c)

inductive Term (A : Set ℕ) : s.X → Prop
  | zero : Term A 0
  | atom (c : V → Chamber) (hc : ∀ v, (c v).On A) : Term A (s.atom c)
  | shift {x} : Term A x → (a : ℝ) → Term A (shift x a)
  | dil {x} : Term A x → (a : ℝ) → Term A (dil a x)
  | sup {x y} : Term A x → Term A y → Term A (x ⊔ y)
  | inf {x y} : Term A x → Term A y → Term A (x ⊓ y)

end Site

structure Transfer [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (u : Filter ℕ) (s : ℕ → Site w B) (t : Site w B) where
  budget (b : B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in u, t.budget b ≤ (s n).budget b + ε
  Rel : ((n : ℕ) → (s n).X) → t.X → Prop
  atom (c : V → Chamber) : Rel (fun n => (s n).atom c) (t.atom c)
  zero : Rel (fun _ => 0) 0
  shift {X x} : Rel X x → ∀ a, Rel (fun n => shift (X n) a) (shift x a)
  dil {X x} : Rel X x → ∀ a, Rel (fun n => dil a (X n)) (dil a x)
  sup {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊔ Y n) (x ⊔ y)
  inf {X x Y y} : Rel X x → Rel Y y → Rel (fun n => X n ⊓ Y n) (x ⊓ y)
  trace {X x} : Rel X x → Tendsto (fun n => len (X n)) u (𝓝 (len x))
  size_limit {X x} : Rel X x → Tendsto (fun n => size (X n)) u (𝓝 (size x))

structure Comparison [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Site w B) (t : Bool → Site w B) (l : s.X) (H : s.L) where
  wt : Bool → ℝ
  pos (i) : 0 < wt i
  sum_one : ∑ i, wt i = 1
  budget (b) : ∑ i, wt i * (t i).budget b ≤ s.budget b
  g (i : Bool) : s.X → (t i).X
  mono (i) : Monotone (g i)
  zero (i) : g i 0 = 0
  g_shift (i) (x) (a) : g i (shift x a) = shift (g i x) a
  g_dil (i) (x) (a) : g i (dil a x) = dil a (g i x)
  g_len (x) : ∑ i, wt i * len (g i x) = len x
  g_size (x) : ∑ i, wt i * size (g i x) ^ 2 = size x ^ 2
  conditional (x) : pair (indic H) x = len H * len (g true x)
  upper (x) (c : V → Chamber) :
    pair l x ≤ size l * √(∑ i, wt i * dist (g i x) ((t i).atom c) ^ 2)

def gateRenameFn (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) : TapeBits :=
  Function.extend e (g (w ∘ e)) w

private theorem gateRenameFn_eval (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) (i : ℕ) :
    gateRenameFn e g w (e i) = g (w ∘ e) i :=
  e.injective.extend_apply ..

private theorem gateRenameFn_out (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) {i : ℕ}
    (h : i ∉ Set.range e) : gateRenameFn e g w i = w i :=
  Function.extend_apply' _ _ _ h

private theorem gateRenameFn_one (e : ℕ ↪ ℕ) (w : TapeBits) :
    gateRenameFn e 1 w = w := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h; exact gateRenameFn_eval e 1 w j
  · exact gateRenameFn_out e 1 w h

private theorem gateRenameFn_mul (e : ℕ ↪ ℕ) (g h : Gate) (w : TapeBits) :
    gateRenameFn e (g * h) w = gateRenameFn e g (gateRenameFn e h w) := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [gateRenameFn_eval, gateRenameFn_eval, Gate.mul_apply,
      show gateRenameFn e h w ∘ e = h (w ∘ e) from funext (gateRenameFn_eval e h w)]
  · rw [gateRenameFn_out _ _ _ hi, gateRenameFn_out _ _ _ hi, gateRenameFn_out _ _ _ hi]

private theorem based_gateRenameFn (e : ℕ ↪ ℕ) {g : Gate} {A : Set ℕ} (h : Based g A) :
    Based (gateRenameFn e g) (e '' A) where
  out w i hi := by
    by_cases him : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := him
      rw [gateRenameFn_eval]
      exact h.out _ fun hj => hi ⟨j, hj, rfl⟩
    · exact gateRenameFn_out _ _ _ him
  agree x y a := by
    rintro _ ⟨i, hi, rfl⟩
    rw [gateRenameFn_eval, gateRenameFn_eval]
    exact h.agree (fun j hj => a _ ⟨j, hj, rfl⟩) _ hi

def gateRename (e : ℕ ↪ ℕ) (g : Gate) : Gate where
  perm :=
    { toFun := gateRenameFn e g
      invFun := gateRenameFn e g⁻¹
      left_inv := fun w => by rw [← gateRenameFn_mul, inv_mul_cancel, gateRenameFn_one]
      right_inv := fun w => by rw [← gateRenameFn_mul, mul_inv_cancel, gateRenameFn_one] }
  finite := by
    obtain ⟨A, h⟩ := g.finite
    refine ⟨A.map e, ?_⟩
    rw [Finset.coe_map]
    exact based_gateRenameFn e h

def Chamber.rename (z : Chamber) (e : ℕ ↪ ℕ) : Chamber :=
  ⟨gateRename e z.gate, z.vec.mapDomain e⟩

def readdr {V : Type} (e : ℕ ↪ ℕ) (c : V → Chamber) : V → Chamber :=
  fun v => Chamber.rename (c v) e

structure Space [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {M : Type*} (s : M → Site w B) : Prop where
  compact :
    ∃ need : Set B, need.Countable ∧ ∀ m : ℕ → M,
      (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        (s (m n)).budget b ≤ C) →
      ∃ m' : M, Nonempty (Transfer (Filter.hyperfilter ℕ : Filter ℕ) (s ∘ m) (s m'))
  main (m : M) (e : ℕ ↪ ℕ) (d : V → Chamber)
      (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := (s m).atom d
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r),
      ∀ c : V → Chamber,
        -pair l ((s m).atom (readdr e c)) ≤
          (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (readdr e c)))) -
            size ((s m).atom (readdr e c)) ^ 2
  auxiliary (m : M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := (s m).aux x
    ∃ m' : Bool → M, ∃ f : Comparison (s m) (s ∘ m') l (cut l r),
      ∀ c : V → Chamber,
        pair x ((s m).atom (readdr e c)) - pair l ((s m).atom (readdr e c)) ≤
          (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (readdr e c)))) -
            size ((s m).atom (readdr e c)) ^ 2

end Ops

structure Levels where
  n : ℕ
  val : Fin (n + 1) → ℝ
  strictMono : StrictMono val

def Levels.hi (g : Levels) : ℝ := g.val (.last _)

def Levels.Supports [FlagTheory.{1}] {L : Type 1} [RankLat L] (g : Levels) (x : F L) : Prop :=
  ∀ t, ∃ i : Fin (g.n + 1), cut x t = cut x (g.val i)

structure Pricing [TapeTheory] [FlagTheory.{1}] {D : Script} (S : FoldedSq D) (p : Nat.Primes)
    (price : (VPlace D.K p → FoldedSq.State S) → FoldedSq.State S) : Prop where
  law : Ops.CashLaw VPlaceWeight Set.univ price
  act (Q : VPlace D.K p → FoldedSq.State S) (k : Gate) :
    price (fun v => gateAct (FoldedSq.motion S) k (Q v)) = gateAct (FoldedSq.motion S) k (price Q)
  zero : price 0 = 0

class PriceTheory [TapeTheory] [FlagTheory.{1}] : Prop where
  price {D : Script} (S : FoldedSq D) {p : Nat.Primes} (hp : Unram D.K p) :
    ∃ f : (VPlace D.K p → FoldedSq.State S) → FoldedSq.State S, Pricing S p f ∧
      (∀ {x : FoldedSq.State S}, (∀ t, cut x t ∈ FoldedSq.cheapSet S) → f (fun _ => x) = x) ∧
      (∀ (x : FoldedSq.State S), Tendsto (fun t : ℝ => dil t⁻¹ (f (fun _ => dil t x))) atTop (𝓝 x))
  inc {D : Script} (S : Model D) {p : Nat.Primes} (hp : Unram D.K p)
      {A J : Set ℕ} (h : Disjoint A J) (c d : VPlace D.K p → Chamber)
      (hc : ∀ v, (c v).On A) (hd : ∀ v, (d v).On J) :
    let f := (price S.toFoldedSq hp).choose
    size (f (S.meter.eval ∘ c)) ^ 2 ≤
      pair (f (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (f (S.meter.eval ∘ c))
  fee_nonneg {D : Script} (S : Square D) (b : Fee D) : 0 ≤ S.fee b

namespace Script
variable (D : Script)

theorem exists_active_ne (p : Nat.Primes) :
    ∃ q : Nat.Primes, Unram D.K q ∧ q ≠ p := by
  letI := D.field; letI := D.numberField
  let N : ℕ := max p.val (NumberField.discr D.K).natAbs
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (N + 1)
  refine ⟨⟨q, hq_prime⟩, ?_, ?_⟩
  · intro hd
    have hnat : q ∣ (NumberField.discr D.K).natAbs :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hd)
    have hne : (NumberField.discr D.K).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero D.K)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hnat
    have hN : (NumberField.discr D.K).natAbs ≤ N := le_max_right _ _
    omega
  · intro h
    have : q = p.val := congrArg Subtype.val h
    have hN : p.val ≤ N := le_max_left _ _
    omega

def otherPrime (p : Nat.Primes) : Nat.Primes := (Script.exists_active_ne D p).choose

theorem unram_otherPrime (p : Nat.Primes) : Unram D.K (Script.otherPrime D p) :=
  (Script.exists_active_ne D p).choose_spec.1

end Script

namespace Model
variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : Model D)

open Classical in
def budget (M : Menu) (b : Fee D) : ℝ :=
  if b.Valid M then S.fee b else 0

theorem budget_nonneg (M : Menu) [PriceTheory] (b : Fee D) : 0 ≤ S.budget M b := by
  rw [budget]
  split
  · exact PriceTheory.fee_nonneg S.toSquare b
  · exact le_rfl

variable [PriceTheory] {p : Nat.Primes}

def price (hp : Unram D.K p) : (VPlace D.K p → FoldedSq.State S.toFoldedSq) → FoldedSq.State S.toFoldedSq :=
  (PriceTheory.price S.toFoldedSq hp).choose

private theorem price_spec (hp : Unram D.K p) :
    Pricing S.toFoldedSq p (S.price hp) ∧
      (∀ {x : FoldedSq.State S.toFoldedSq}, (∀ t, cut x t ∈ FoldedSq.cheapSet S.toFoldedSq) →
        S.price hp (fun _ => x) = x) ∧
      (∀ (x : FoldedSq.State S.toFoldedSq),
        Tendsto (fun t : ℝ => dil t⁻¹ (S.price hp (fun _ => dil t x))) atTop (𝓝 x)) :=
  (PriceTheory.price S.toFoldedSq hp).choose_spec

theorem price_law (hp : Unram D.K p) :
    Ops.PriceLaw VPlaceWeight S.meter (S.price hp) where
  zero := (S.price_spec hp).1.zero
  lip x y := (S.price_spec hp).1.law.dist_le (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  mono _ _ h := (S.price_spec hp).1.law.mono (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) h
  cash x r := (S.price_spec hp).1.law.cash (fun _ => Set.mem_univ _) r
  trace x := (S.price_spec hp).1.law.trace (fun _ => Set.mem_univ _)
  act x g := by
    change S.price hp (fun v => gateAct S.meter.action g (x v)) = gateAct S.meter.action g (S.price hp x)
    rw [S.action]
    exact (S.price_spec hp).1.act x g
  diag z := (S.price_spec hp).2.1 (fun t => S.cheap_eval z t)

def site (hp : Unram D.K p) (M : Menu) :
    Ops.Site (V := VPlace D.K p) VPlaceWeight (Fee D) where
  w_pos := VPlaceWeight_pos
  w_sum := sum_VPlaceWeight
  budget := S.budget M
  budget_nonneg := S.budget_nonneg M
  L := FoldedSq.states S.toFoldedSq
  total_one := FoldedSq.total_cut S.toFoldedSq
  meter := S.meter
  price := S.price hp
  aux x := S.price (Script.unram_otherPrime D p) (fun _ => x)
  law := S.price_law hp
  price_inc := PriceTheory.inc S hp
  aux_act x g := (S.price_law (Script.unram_otherPrime D p)).act (fun _ => x) g
  aux_size x := by
    have h0 : S.price (Script.unram_otherPrime D p) 0 = 0 := (S.price_law (Script.unram_otherPrime D p)).zero
    have h := (S.price_law (Script.unram_otherPrime D p)).lip (fun _ => x) 0
    simpa [h0, dist_origin, ← Finset.sum_mul, sum_VPlaceWeight] using h
  aux_asymptote := (S.price_spec (Script.unram_otherPrime D p)).2.2

end Model

class OpsTheory [TapeTheory] [FlagTheory.{1}] : Prop extends PriceTheory where
  space {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    Ops.Space (fun w : Requested D M => w.val.site hp M)

end Conjectures.Bsd.ShaAvImpossibleV1
