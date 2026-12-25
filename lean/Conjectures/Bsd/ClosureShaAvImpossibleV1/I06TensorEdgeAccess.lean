import Conjectures.Bsd.ClosureShaAvImpossibleV1.I05TapeAndOps

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Filter Topology Set

/-! ## Tensorization Interface (Tensor.Interface) -/

structure TensorModel [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) where
  block : BlockSystem s.L
  phi : (V → s.X) → s.X
  law : Ops.PriceLaw w s.meter phi
  dilate (x : V → s.X) (r : ℝ) : phi (fun v => dil r (x v)) = dil r (phi x)
  ch_on {A x} : s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  phi_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (phi x)
  price_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  phi_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    phi (fun v => cadd (x v) (y v)) = cadd (phi x) (phi y)
  tensor : s.meter.Tensor

def Ops.Site.leaf [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) (x : V → s.X) (q : ℚ) : s.X :=
  dil (scale q)⁻¹ (s.price (fun v => dil (scale q) (x v)))

def TensorModel.Approx [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} (T : TensorModel s) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ (x : V → s.X) (ε : ℝ), 0 < ε → ∃ t : Blend ℚ,
    dist (t.eval (s.leaf x)) (T.phi x) ≤ ε ∧
    9 / 10 ≤ t.avg (fun q => if bill q s.budget ≤ 21 then 1 else 0)

universe u

class Tensorization : Prop where
  tensorize [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {M : Type u}
      {s : M → Ops.Site w B} (space : Ops.Space s) (bill : ℚ → (B → ℝ) → ℝ)
      (fee : ∀ q, IsFee (bill q))
      (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), T.Approx bill

/-! ## Edge Collision Interface (SF.Edge.{Packet, Interface}) -/

structure PacketV (u : ParamV) where
  m : Reg (pBox u × pΓ u)
  b : Reg (Fin u.r)
  disj : Disjoint m.bits b.bits

namespace PacketV
variable {u : ParamV} (p : PacketV u)

def tag (q : Fin u.d → pΓ u) (e : Fin u.d → ℤ) (w : TapeBits) : pΓ u :=
  tagV q e (p.m w).1 (p.m w).2 (p.b w)

def full : Reg ((pBox u × pΓ u) × Fin u.r) := p.m.prod p.b p.disj

end PacketV

def TensorModel.digitV [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → pΓ u)
    (p : PacketV u) (e : Fin u.d → ℤ) : ℝ :=
  let Z := T.phi fun v => s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full) - pair Z (s.meter.read p.m)

class EdgeCollisionV : Prop where
  digit_eq [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Ops.Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → pΓ u)
      (p p' : PacketV u) (e : Fin u.d → ℤ) :
    T.digitV q p e = T.digitV q p' e
  collision [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Ops.Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → pΓ u) (p : PacketV u) :
    ∃ e : Fin u.d → ℤ, IsEdgeV e ∧ |T.digitV q p e| ≤ 1 / u.P ^ 4

/-! ## Terminal Switching & Winnable (Terminal.{Link, Stage, Winnable}) -/

namespace Terminal

structure IsSublattice {L : Type*} [Lattice L] (dom : Set L) : Prop where
  infClosed {a b} : a ∈ dom → b ∈ dom → a ⊓ b ∈ dom
  supClosed {a b} : a ∈ dom → b ∈ dom → a ⊔ b ∈ dom

structure Link {L : Type*} [RankLat L] (dom : Set L) where
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  fee : L → L → ℝ
  bot : fee ⊥ ⊥ = 0
  top : fee ⊤ ⊤ = 0
  bound {a b} : a ∈ dom → b ∈ dom → |len a - len b| ≤ fee a b
  submod {a b c d} : a ∈ dom → b ∈ dom → c ∈ dom → d ∈ dom →
    fee (a ⊓ c) (b ⊓ d) + fee (a ⊔ c) (b ⊔ d) ≤ fee a b + fee c d

structure Link.Free {L : Type*} [RankLat L] {D : Set L} (p : Link D) (a b : L) : Prop where
  left : a ∈ D
  right : b ∈ D
  zero : p.fee a b = 0

def Link.cost [FlagTheory.{1}] {L : Type 1} [RankLat L] {D : Set L} (p : Link D) (x y : F L) : ℝ :=
  ∫ t, p.fee (cut x t) (cut y t)

def width : ℝ := 1e90 + 1e90

abbrev Step (n k : ℕ) := Fin n × Fin k
abbrev Moves (n k : ℕ) := Step n k → Bool → Set Gate

def SimpleOn [FlagTheory.{1}] {M : Type 1} [RankLat M] (dom : Set M) (x : F M) : Prop :=
  ∃ g : Levels, g.Supports x ∧ ∀ t, cut x t ∈ dom

structure Projection [FlagTheory.{1}] {n k : ℕ} {L : Type 1} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) (M : Type 1) [RankLat M] (d : ℝ) where
  read : L → M
  grade : Grade d read
  add {x y} : m.Ch univ x → m.Ch univ y →
    pushF read (cadd x y) = cadd (pushF read x) (pushF read y)
  gate (g x y) :
    pair (pushF read (m.act g x)) (pushF read (m.act g y)) =
      pair (pushF read x) (pushF read y)
  dom : Set M
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  mem (a) : read a ∈ dom
  link (step : Step n k) (b : Bool) : Link dom
  free (step b) {a c} :
    (∀ g ∈ moves step b, m.action g a = c) →
    (link step b).Free (read a) (read c)

namespace Projection
variable [FlagTheory.{1}] {n k : ℕ} {L M : Type 1} [RankLat L] [RankLat M]
  {m : Meter (F L)} {moves : Moves n k} {d : ℝ} (p : Projection m moves M d)

abbrev showFlag : F L → F M := pushF p.read

def merit (S : F L) (x : F M) (y : Step n k → F M) : ℝ :=
  n * pair x (p.showFlag S) - width * ∑ step, ∑ b, (p.link step b).cost x (y step)

def Carries (S : F L) (H : F M) (r value : ℝ) : Prop :=
  ∃ x y, SimpleOn p.dom x ∧ (∀ step, SimpleOn p.dom (y step)) ∧
    dist x H ≤ r ∧ value ≤ p.merit S x y

def Won (S H : F L) (v : ℝ) : Prop :=
  p.Carries S (p.showFlag H) (√d) (v * d)

end Projection

structure Family [FlagTheory.{1}] {n k : ℕ} {L : Type 1} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) where
  d : ℝ
  pos : 0 < d
  M : Type 1
  [rankLat : RankLat M]
  proj : Nat.Primes → Projection m moves M d
  limit (x y) :
    Tendsto (fun q => dist ((proj q).showFlag x) ((proj q).showFlag y) ^ 2)
      cofinite (𝓝 (d * dist x y ^ 2))

instance instFamilyRankLat [FlagTheory.{1}] {n k : ℕ} {L : Type 1} [RankLat L]
    {m : Meter (F L)} {moves : Moves n k} (f : Family m moves) : RankLat f.M :=
  f.rankLat

def Winnable [FlagTheory.{1}] {n k : ℕ} {L : Type 1} [RankLat L] {α : Type*}
    (m : Meter (F L)) (moves : Moves n k) (S : F L)
    (leaf : α → F L) (good : α → Prop) (v : ℝ) : Prop :=
  ∀ req : Finset α, ∃ f : Family m moves, ∀ a ∈ req, good a →
    ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v

end Terminal

/-! ## Accounts, Trial Readiness, AccessV (SF.Activation.Account, SF.Assembly.{Trial, Access}) -/

structure AccountV {u : ParamV} (d : ActDataV u) where
  bill : ℚ → (Fee d.script → ℝ) → ℝ
  isFee q : IsFee (bill q)
  congr {q f f'} :
    (∀ b : Fee d.script, b.Valid targetMenu → f b = f' b) → bill q f = bill q f'
  opening {C f} :
    1e30 * C ≤ u.L → Opening C d.script f → ∀ q, bill q f ≤ 1

def pSteps (u : ParamV) : ℕ := (100 * (1 + u.dim) * Param.B) * (2 * u.dim)
def pG (u : ParamV) : ℝ := Real.log (Nat.card (pΓ u))

structure DimensionsV (u : ParamV) (n k : ℕ) : Prop where
  blocks : (n : ℝ) = (u.Y : ℝ) ^ 40
  digits : (k : ℝ) = pSteps u

def targetV (u : ParamV) : ℝ := (u.Y : ℝ) ^ 31
def multiplierV (u : ParamV) : ℝ := u.P * u.L / √u.h
def shrinkV (u : ParamV) : ℝ := 1 / (u.Y : ℝ) ^ 4
def normerV (u : ParamV) : ℝ := shrinkV u * (√(pG u))⁻¹

abbrev WordV (u : ParamV) (n k : ℕ) := Terminal.Step n k → (pBox u × pΓ u) × Fin u.r
abbrev TagsV (u : ParamV) (n k : ℕ) := Terminal.Step n k → pΓ u

def tagsV {u : ParamV} {n k : ℕ} (q : Fin u.d → pΓ u) (e : Fin u.d → ℤ)
    (w : WordV u n k) : TagsV u n k :=
  fun step => tagV q e (w step).1.1 (w step).1.2 (w step).2

def offsetV {u : ParamV} {n k : ℕ} (τ : Fin k → pΓ u) (step : Terminal.Step n k)
    (ℓ : Bool) (f : pBox u → pΓ u) (w : WordV u n k) : pΓ u :=
  f (w step).1.1 + (if ℓ then ((w step).2 : ℕ) • τ step.2 else 0)

def movesV {u : ParamV} {n k : ℕ} (l : LayoutV u (WordV u n k)) (τ : Fin k → pΓ u) :
    Terminal.Moves n k :=
  fun step ℓ => range fun f => l.shift (offsetV τ step ℓ f)

def testRV [FlagTheory.{1}] {u : ParamV} {n k : ℕ} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) (q : V → Fin u.d → pΓ u)
    (l : LayoutV u (WordV u n k)) (e : Fin u.d → ℤ) (v : V) : s.X :=
  dil (multiplierV u) (s.meter.read (tagsV (q v) e ∘ l.mark))

def signalV [FlagTheory.{1}] {u : ParamV} {M : Type} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) (l : LayoutV u M) : s.X :=
  dil (normerV u) (s.meter.read l.y)

def ReadyV [FlagTheory.{1}] {u : ParamV} {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) (q : V → Fin u.d → pΓ u) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ n k, DimensionsV u n k →
  ∀ (l : LayoutV u (WordV u n k)) (τ : Fin k → pΓ u) (e : Fin u.d → ℤ),
    IsEdgeV e → (∀ v, Balanced (tagsV (q v) e ∘ l.mark)) →
      Terminal.Winnable s.meter (movesV l τ) (signalV s l)
        (s.leaf (testRV s q l e)) (fun a => bill a s.budget ≤ 21) (targetV u)

class AccessV [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  activate {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a) :
    letI : NumberField a.K := a.nf
    letI : IsGalois ℚ a.K := a.gal
    ∃ ac : AccountV a, ∀ S : Model a.script, targetMenu ≤ S.menu →
      TensorModel (S.site a.arena.unram targetMenu) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ReadyV (S.site a.arena.unram targetMenu) q ac.bill

/-! ## InitialTheory & ShowTheory (Initial.{Theory, Show, ShowTheory}) -/

class InitialTheory [TapeTheory] [FlagTheory.{1}] : Prop where
  start : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Script), scriptInvites D → Room D.S D.n →
    ∃ S : Model D, S.menu = ⊤ ∧ Opening C D S.fee

namespace Square
variable {D : Script} (S : Square D)

def scene (X : S.Sections) (s : S.menu) : (S.slot s).obj.Cut :=
  ⨆ w, (S.ev s w).map (X w)

structure Show : Prop where
  all (s : Stamp) : s ∈ S.menu
  shell (T : Tape S) (hT : T.Valid) (u : FinPlace D.K)
      {l : List S.menu} {a t : ℝ} (ha : 0 < a)
      (ht : ∀ s ∈ l, s.val.t = t)
      {d : ℝ} (hd : 0 < d) (h : d < t * Real.log u.1.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℝ, d ≤ w → ∀ x ∈ (S.V w).base u,
      (∀ s ∈ l, (S.V w).hot ((S.slot s).can w) (S.ev s w) u x ∈ ((S.slot s).base u).down r) →
      (S.V w).hot (S.V d) (T.digit u.1 d w) u x ∈ ((S.V d).base u).down r
  radial (X : S.Sections) (br : D.Br) {r : ℝ}
      (hl : ∀ s, len ((S.slot s).branch br (S.scene X s)) = s.val.width * r)
      (hs : ∀ s, (S.slot s).Stable ((S.slot s).branch br (S.scene X s))) :
    ∀ s, (S.slot s).Cal ((S.slot s).branch br (S.scene X s))
  upper : ∃ C : ℝ, 0 < C ∧ ∀ (s : S.menu) (w : ℝ),
    ((S.slot s).can w).mass ≤ w * s.val.nu + C * s.val.t ^ 2 / s.val.a
  lens (u : FinPlace D.K) (s t : S.menu)
      (ha : s.val.a ≤ u.1.val * t.val.a)
      (hb : u.1.val * t.val.b ≤ s.val.b)
      (ht : t.val.t ≤ s.val.t) {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base u, (S.V w).hot ((S.slot s).can w) (S.ev s w) u x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) u x ∈ ((S.slot t).base u).down
        ((s.val.t - t.val.t) * Real.log u.1.val / (u.1.val * t.val.b))
  joint {n : ℕ} (s : Fin n → S.menu)
      (h : Pairwise (fun i j => (s i).val.Apart (s j).val))
      {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    ∀ x, (∀ i, S.ev (s i) w x = 0) → x = 0

def Frugal (T : Tape S) (X : T.Cut) : Prop :=
  T.Small X ∧ ∀ s : S.menu, len (S.scene (T.sat X) s) ≤ s.val.width * len X

end Square

class ShowTheory [TapeTheory] : Prop where
  dense {D : Script} {S : Square D} (h : Square.Show S) :
    S.Dense (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s)

/-! ## Exported Coarse Targets (p263) -/

def BlockTapeTheory : Prop := TapeTheory
def BlockFlagTheory : Prop := FlagTheory.{1}
def BlockInitialTheory : Prop := [TapeTheory] → [FlagTheory.{1}] → InitialTheory
def BlockOpsTheory : Prop := [TapeTheory] → [FlagTheory.{1}] → OpsTheory
def BlockTensorization : Prop := Tensorization.{3}
def BlockEdgeCollisionV : Prop := EdgeCollisionV
def BlockAccessV : Prop := [TapeTheory] → [FlagTheory.{1}] → [PriceTheory] → AccessV
def BlockShowTheory : Prop := [TapeTheory] → ShowTheory

def BlockGlueImpossibleToArenaTheory : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [InitialTheory] → [OpsTheory] →
  [Tensorization.{3}] → [EdgeCollisionV] → [AccessV] →
  Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory

end Conjectures.Bsd.ShaAvImpossibleV1
