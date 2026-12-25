import Conjectures.Bsd.ClosureShaFaithfulV3.M08ArchAndJets

/-!
Pure no-sugar, transparent Tensor (BlockSystem, Blend, TensorModel, Tensorization),
Edge (Packet, EdgeCollision), Terminal (Link, Schedule, Projection, Family, Winnable),
Activation (Account, Scene, Dose, Screen, Route, Offset, Pulse, Uncolored, Critical,
AtEnds, AtPaths, Primer, ActivationTheory [Pillar 7], PrimerTheory [Pillar 8]).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open Filter Topology MeasureTheory Classical
open scoped BigOperators
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaFaithfulV3.EC

/-! ## Tensor Fees, BlockSystem, Blend, TensorModel, Tensorization -/

structure IsFee {B : Type} (F : (B → ℝ) → ℝ) : Prop where
  nonneg {f} : (∀ b, 0 ≤ f b) → 0 ≤ F f
  mono {f g} : (∀ b, f b ≤ g b) → F f ≤ F g
  subadd (f g) : F (fun b => f b + g b) ≤ F f + F g
  smul {c : ℝ} : 0 ≤ c → ∀ f, F (fun b => c * f b) = c * F f

structure BlockSystem (L : Type 1) [RankLat L] where
  total_eq : total L = 1
  lattice : Set ℕ → CompleteSublattice L
  mono : Monotone lattice
  indep {A B : Set ℕ} : Disjoint A B → ∀ {x y : L},
    x ∈ lattice A → y ∈ lattice B → len (x ⊓ y) = len x * len y

abbrev BlockSystem.On [FlagTheory.{1}] {L : Type 1} [RankLat L]
    (S : BlockSystem L) (A : Set ℕ) (x : F L) : Prop :=
  Lives (S.lattice A) x

inductive Blend (α : Type*) where
  | leaf (a : α)
  | fork (l r : Blend α) (t : unitInterval)

namespace Blend

def eval {α X : Type*} [Cat X] (f : α → X) : Blend α → X
  | .leaf a => f a
  | .fork l r t => chord (eval f l) (eval f r) t

def avg {α : Type*} (f : α → ℝ) : Blend α → ℝ
  | .leaf a => f a
  | .fork l r t => (1 - (t : ℝ)) * avg f l + (t : ℝ) * avg f r

end Blend

structure TensorModel [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) where
  block : letI := s.rankLat; BlockSystem s.L
  phi : (V → s.X) → s.X
  law : letI := s.rankLat; Ops.PriceLaw w s.meter phi
  dilate (x : V → s.X) (r : ℝ) : letI := s.rankLat; phi (fun v => dil r (x v)) = dil r (phi x)
  ch_on {A x} : letI := s.rankLat; s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} :
    letI := s.rankLat; (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  phi_on {A} {x : V → s.X} :
    letI := s.rankLat; (∀ v, s.meter.Ch A (x v)) → block.On A (phi x)
  price_add {A D : Set ℕ} : Disjoint A D → ∀ {x y : V → s.X},
    letI := s.rankLat
    (∀ v, s.meter.Ch A (x v)) → (∀ v, s.meter.Ch D (y v)) →
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  phi_add {A D : Set ℕ} : Disjoint A D → ∀ {x y : V → s.X},
    letI := s.rankLat
    (∀ v, s.meter.Ch A (x v)) → (∀ v, s.meter.Ch D (y v)) →
    phi (fun v => cadd (x v) (y v)) = cadd (phi x) (phi y)
  tensor : letI := s.rankLat; s.meter.Tensor

def TensorModel.Approx [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} (T : TensorModel s) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ (x : V → s.X) (ε : ℝ), 0 < ε → ∃ t : Blend ℚ,
    letI := s.rankLat
    dist (t.eval (s.leaf x)) (T.phi x) ≤ ε ∧
    9 / 10 ≤ t.avg (fun q => if bill q s.budget ≤ 21 then 1 else 0)

class Tensorization.{uI} [FlagTheory.{1}] : Prop where
  tensorize {V B : Type} [Fintype V] {w : V → ℝ} {I : Type uI}
    {s : I → Ops.Site w B} (hs : Ops.Space s)
    (bill : ℚ → (B → ℝ) → ℝ) (hfee : ∀ q, IsFee (bill q))
    (hinit : ∃ i : I, ∀ q, bill q (s i).budget ≤ 1) :
    ∃ (i : I) (T : TensorModel (s i)), T.Approx bill

/-! ## Edge Packets and EdgeCollision (Edge.Packet, Edge.Interface) -/

structure Packet (u : Param) where
  m : Reg (u.Box × u.Γ)
  b : Reg (Fin u.r)
  disj : Disjoint m.bits b.bits

namespace Packet
variable {u : Param} (p : Packet u)

def tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : TapeBits) : u.Γ :=
  Conjectures.Bsd.ShaFaithfulV3.tag q e (p.m.toFun w).1 (p.m.toFun w).2 (p.b.toFun w)

def full : Reg ((u.Box × u.Γ) × Fin u.r) := p.m.prod p.b p.disj
abbrev bits : Finset ℕ := p.full.bits

end Packet

def TensorModel.digit [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ)
    (p : Packet u) (e : Fin u.d → ℤ) : ℝ :=
  letI := s.rankLat
  let Z := T.phi fun v => s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full.toFun) - pair Z (s.meter.read p.m.toFun)

class EdgeCollision [FlagTheory.{1}] : Prop where
  digit_eq {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ)
    (p p' : Packet u) (e : Fin u.d → ℤ) :
    T.digit q p e = T.digit q p' e
  collision {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ) (p : Packet u) :
    ∃ e : Fin u.d → ℤ, IsEdge e ∧ |T.digit q p e| ≤ 1 / u.P ^ 4

/-! ## Terminal Switching (Terminal.Link, Terminal.Stage, Terminal.Winnable) -/

namespace Terminal

abbrev Step (n k : ℕ) := Fin n × Fin k
abbrev Moves (n k : ℕ) := Step n k → Bool → Set Gate

def cutoff : ℝ := 1e90
def width : ℝ := cutoff + cutoff
def tail : ℝ := 1 / 1e80

def side {k : ℕ} (i : Fin k) (b : Bool) : Fin (k + 1) :=
  if b then i.succ else i.castSucc

structure Link {L : Type 1} [RankLat L] (dom : Set L) where
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  fee : L → L → ℝ
  bot : fee ⊥ ⊥ = 0
  top : fee ⊤ ⊤ = 0
  bound {a b} : a ∈ dom → b ∈ dom → |len a - len b| ≤ fee a b
  submod {a b c d} : a ∈ dom → b ∈ dom → c ∈ dom → d ∈ dom →
    fee (a ⊓ c) (b ⊓ d) + fee (a ⊔ c) (b ⊔ d) ≤ fee a b + fee c d

structure Link.Free {L : Type 1} [RankLat L] {dom : Set L} (p : Link dom) (a b : L) : Prop where
  left : a ∈ dom
  right : b ∈ dom
  zero : p.fee a b = 0

def Link.cost [FlagTheory.{1}] {L : Type 1} [RankLat L] {dom : Set L}
    (p : Link dom) (x y : F L) : ℝ :=
  ∫ t : ℝ, p.fee (cut x t) (cut y t)

structure Projection [FlagTheory.{1}] {n k : ℕ} {L : Type 1} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) (M : Type 1) [RankLat M] (d : ℝ) where
  read : L → M
  grade : Grade d read
  add {x y} : m.Ch Set.univ x → m.Ch Set.univ y →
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
  (n : ℝ) * pair x (p.showFlag S) -
    width * ∑ step : Step n k, ∑ b : Bool, (p.link step b).cost x (y step)

def Carries (S : F L) (H : F M) (r value : ℝ) : Prop :=
  ∃ x y, SimpleOn p.dom x ∧ (∀ step, SimpleOn p.dom (y step)) ∧
    dist x H ≤ r ∧ value ≤ p.merit S x y

def Won (S H : F L) (v : ℝ) : Prop :=
  p.Carries S (p.showFlag H) (Real.sqrt d) (v * d)

end Projection

structure Family [FlagTheory.{1}] {n k : ℕ} {L : Type 1} [RankLat L]
    (m : Meter (F L)) (moves : Moves n k) where
  d : ℝ
  pos : 0 < d
  M : Type 1
  rankLat : RankLat M
  proj : Nat.Primes → letI := rankLat; Projection m moves M d
  limit (x y) :
    letI := rankLat
    Tendsto (fun q => dist ((proj q).showFlag x) ((proj q).showFlag y) ^ 2)
      cofinite (𝓝 (d * dist x y ^ 2))

def Winnable [FlagTheory.{1}] {n k : ℕ} {L : Type 1} [RankLat L] {α : Type*}
    (m : Meter (F L)) (moves : Moves n k) (S : F L)
    (leaf : α → F L) (good : α → Prop) (v : ℝ) : Prop :=
  ∀ req : Finset α, ∃ f : Family m moves, ∀ a ∈ req, good a →
    ∀ᶠ q in cofinite, (letI := f.rankLat; (f.proj q).Won S (leaf a) v)

end Terminal

/-! ## Marker Charges (Chi.Score) and Account (Activation.Account) -/

namespace Chi

def mult (u : Param) (q : ℚ) : ℝ := scale q * u.P * u.L
def cash (u : Param) (q : ℚ) : ℝ := mult u q * u.P

lemma has_grid (u : Param) (q : ℚ) : ∃ g : Levels,
    g.lo = -(2 * cash u q) ∧ g.hi = 0 ∧ g.mesh ≤ scale q / u.P ^ 2 := by
  have h := fun (s P L : ℝ) (hs : 0 < s) (hP : 0 < P) (hL : 0 < L) =>
    Levels.exists_fine
      (neg_nonpos.mpr (mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg (mul_nonneg hs.le hP.le) hL.le) hP.le)))
      (div_pos hs (by rw [sq]; exact mul_pos hP hP : 0 < P ^ 2))
  exact h (scale q) u.P u.L (scale_pos q) (by
    rw [show u.P = ((u.r ^ 100 : ℕ) : ℝ) by unfold Param.P Param.X; exact (Nat.cast_pow u.r 100).symm]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (pow_ne_zero 100 (NeZero.ne u.r)))) u.L_pos

def grid (u : Param) (q : ℚ) : Levels := (has_grid u q).choose

def charge [FlagTheory.{1}] {X : Type*} [Flags X] (u : Param) (q : ℚ) (x : X) : X :=
  (grid u q).round (shift (dil (mult u q) x) (-cash u q))

end Chi

structure Opening (C : ℝ) (D : Script) (f : Fee D → ℝ) : Prop where
  bound : ∀ s : Stamp, f (Fee.ordinary s) ≤ C * (1 + s.width)

structure Account {E : Geo} {u : Param} (d : ActData E u) where
  bill : ℚ → (Fee d.script → ℝ) → ℝ
  isFee (q : ℚ) : IsFee (bill q)
  congr {q : ℚ} {f f' : Fee d.script → ℝ} :
    (∀ b : Fee d.script, b.Valid targetMenu → f b = f' b) → bill q f = bill q f'
  opening {C : ℝ} {f : Fee d.script → ℝ} :
    1e30 * C ≤ u.L → Opening C d.script f → ∀ q, bill q f ≤ 1

/-! ## Operations Site Marker (Activation.Replica) -/

def Ops.Site.Marker [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) (A : Finset ℕ) (x : s.X) : Prop :=
  letI := s.rankLat
  ∃ y : V → s.X, (∀ v, s.meter.Ch A (y v)) ∧ s.price y = x

/-! ## Activation Scene, ActivationTheory (Pillar 7), PrimerTheory (Pillar 8) -/

namespace Activation

abbrev window : Set ℝ := Set.Ioc (-(2 * Param.C0)) (2 * Param.C0)

structure Scene [TapeTheory] [FlagTheory.{1}] {E : Geo} {u : Param} (d : ActData E u) where
  S : Model d.script
  menu : targetMenu ≤ S.menu
  q : ℚ
  M : Type
  α : Type
  l : Layout u M
  tag :
    letI := d.nf; letI := d.gal
    VPlace d.K d.arena.p → M → α
  balanced :
    letI := d.nf; letI := d.gal
    ∀ v : VPlace d.K d.arena.p, Balanced (tag v ∘ l.mark.toFun)
  entropy_lo : u.h ≤ Real.log (Nat.card α)
  entropy_hi : Real.log (Nat.card α) ≤ u.L ^ (0.001 : ℝ) * u.h

namespace Scene

variable [TapeTheory] [FlagTheory.{1}] {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

lemma actSlot_mem (q : ℚ) : actSlot q ∈ targetMenu := by
  refine Or.inl ⟨(q, ⟨1, one_pos⟩), ?_⟩
  show thinSlot q 1 one_pos = actSlot q
  unfold thinSlot
  simp only [Rat.cast_one, mul_one]
  exact rfl

abbrev slot : c.S.menu.carrier := ⟨actSlot c.q, c.menu (actSlot_mem c.q)⟩
abbrev P := c.S.slot c.slot
abbrev Cut := c.P.obj.Cut
abbrev Flag :=
  letI := c.S.W.cFull
  F c.Cut

def showFlag (x : c.S.State) : c.Flag :=
  letI := c.S.tape.fullR; letI := c.S.W.cFull
  push (c.S.realize c.slot) x

def marker (v : letI := d.nf; letI := d.gal; VPlace d.K d.arena.p) : c.S.State :=
  letI := c.S.tape.fullR
  c.S.meter.f u (c.tag v ∘ c.l.mark.toFun)

def signal : c.S.State :=
  letI := c.S.tape.fullR
  dil (Real.sqrt u.g)⁻¹ (c.S.meter.read c.l.y.toFun)

def key (w : letI := d.nf; letI := d.gal; FinEmb d.K d.arena.p)
    (br : letI := d.nf; letI := d.gal; d.script.Br) : c.M → c.α :=
  letI := d.nf; letI := d.gal
  c.tag (VPlace.mk (w.comp br.toRingHom))

def dose : c.S.Dose (letI := d.nf; letI := d.gal; d.arena.p) :=
  letI := d.nf; letI := d.gal; letI := c.S.tape.fullR
  { active := d.arena.unram
    g := Chi.grid u c.q
    Q := fun v => Chi.charge u c.q (c.marker v)
    supports := fun v => (Chi.grid u c.q).supports_round _
    hi := (Chi.has_grid u c.q).choose_spec.2.1
    cheap := fun v => by
      have hdial : ∀ a, Lives c.S.cheapLattice (c.S.meter.dial a) := fun a t =>
        CompleteSublattice.Family.mem_sInf.mpr fun L hL => hL.1 (c.S.cheap_dial a t)
      have hstable : ∀ g (x : c.S.State), Lives c.S.cheapLattice x →
          Lives c.S.cheapLattice (c.S.meter.act g x) := fun g x hx t => by
        rw [show cut (c.S.meter.act g x) t = c.S.meter.action g (cut x t) from
          (c.S.meter.action g).toPush.cut_push x t, c.S.action]
        exact CompleteSublattice.Family.mem_sInf.mpr fun L hL =>
          hL.2 g (CompleteSublattice.Family.mem_sInf.mp (hx t) L hL)
      have hmark : Lives c.S.cheapLattice (c.marker v) :=
        Lives.dil (hstable _ _ (hdial _)) _
      exact Lives.round (Lives.shift (Lives.dil hmark _) _) _ }

def route (G : d.script.Br → Gate) (x : c.Flag) : c.Flag :=
  letI := c.S.W.cFull
  warp (c.P.act (d.script.gates G)) x

def screen (w : letI := d.nf; letI := d.gal; FinEmb d.K d.arena.p) (J : c.Flag) :=
  letI := d.nf; letI := d.gal
  letI := c.S.W.cFull; letI := c.S.W.hFull ⟨d.arena.p, w⟩
  pushF (c.dose.bar c.slot w u.P) ((c.P.can_obj c.slot.val.width).symm ▸ J)

def targetFlag (sh : c.M → u.Γ) (J₀ : c.Flag) : c.Flag :=
  c.route (fun _ => c.l.shift sh) J₀

def critical : WC.Bundle c.S.W := c.P.can (actSlot c.q).width

def criticalBalance (X : c.Cut) : ℝ :=
  c.critical.mass - c.critical.price (c.P.can_obj (actSlot c.q).width ▸ X)

def criticalTally (Z : c.Flag) (a b : ℝ) : ℝ :=
  letI := c.S.W.cFull
  ∫ t in Set.Ioc a b, c.criticalBalance (cut Z t)

def offset (w : Jets.Workshop d (scale c.q)) (N : ℕ) [NeZero N] : c.Flag :=
  letI := c.S.W.cFull; letI := d.script.field; letI := d.script.idx
  assemble c.Flag fun r => (c.P.vert (Op.blocksFixed (w.label N) {i | r ≤ tilt N i})).range

def Fresh {A : NSA.Obj.{0}} (p : Pas.HP d.S A) (X : c.Cut) : Prop :=
  letI := d.script.field; letI := d.script.idx
  ∀ ⦃f : d.script.R⦄, Op.Rat d.n f → Op.Pure f → Op.OnPort p f → (c.P.vert f).Stable X

def Still (I : Finset ℕ) (X : c.Cut) : Prop :=
  letI := d.script.field; letI := d.script.idx
  ∀ g : Gate, g.On (I : Set ℕ)ᶜ → (c.P.vert (Op.gate g)).Stable X

structure Uncolored [PriceTheory] (I : Finset ℕ) (X : c.Cut) : Prop where
  still : c.Still I X
  zero {x : c.S.State} :
    letI := d.nf; letI := d.gal; letI := c.S.W.cFull
    (c.S.site d.arena.unram targetMenu).Marker c.l.mark.bits x →
      pair (c.showFlag x) (indic X) = 0

structure Test (J : c.Flag) : Prop where
  simple : letI := c.S.W.cFull; Simple J
  cap : letI := c.S.W.cFull; InCap (-(2 * Param.C0)) (2 * Param.C0) J
  mask (t : ℝ) : letI := c.S.W.cFull; c.S.Mask c.slot (cut J t)
  cost : (∫ t in window, c.dose.cost c.slot (letI := c.S.W.cFull; cut J t)) ≤
    scale c.q * u.X ^ 51

def Tracks (J₀ : c.Flag) (s : letI := d.nf; letI := d.gal; Switch d.arena c.M) (J : c.Flag) : Prop :=
  letI := d.nf; letI := d.gal
  ∀ (ev : Finset (FinEmb d.K d.arena.p)) (sh : FinEmb d.K d.arena.p → c.M → u.Γ),
    s.Realizes ev sh c.tag →
    (𝔼 w ∈ ev, (letI := c.S.W.cFull; letI := c.S.W.hFull ⟨d.arena.p, w⟩;
      dist (c.screen w J) (c.screen w (c.targetFlag (sh w) J₀)) ^ 2)) ≤
      scale c.q * u.P / u.L ^ (0.01 : ℝ)

def Active : Prop :=
  ∃ J₀ : c.Flag, c.Test J₀ ∧
    scale c.q / 1e8 ≤ (letI := c.S.W.cFull; pair J₀ (c.showFlag c.signal)) ∧
    ∀ s : (letI := d.nf; letI := d.gal; Switch d.arena c.M),
      ∃ J : c.Flag, c.Test J ∧ c.Tracks J₀ s J

def Tensor [PriceTheory] : Prop :=
  letI := d.nf; letI := d.gal
  Nonempty (TensorModel (c.S.site d.arena.unram targetMenu))

structure Pulse (Y : c.Flag) : Prop where
  size_sq : letI := c.S.W.cFull; size Y ^ 2 ≤ scale c.q
  fixed (g : d.script.Br → Gate) : (∀ σ, (g σ).On c.l.mark.bits) → c.route g Y = Y
  ortho {x : c.S.State} :
    (letI := c.S.tape.fullR; c.S.meter.Ch c.l.mark.bits x) →
    (letI := c.S.W.cFull; pair Y (c.showFlag x) = 0)
  absorb (v : letI := d.nf; letI := d.gal; VPlace d.K d.arena.p) (a : d.script.Br → c.α → u.Γ) :
    letI := c.S.W.cFull
    let H := cadd Y (c.showFlag (c.marker v))
    dist (c.route (fun σ => c.l.shift (a σ ∘ c.tag v)) H) H ^ 2 ≤
      scale c.q / u.L ^ (0.2 : ℝ)

/-- Verbatim Jets.Eligible (OAI Jets/MatrixKit.lean:38-43 + Activation/Primer.lean:28). -/
def Eligible (T : d.script.R) : Prop :=
  letI := d.script.field; letI := d.script.idx
  Jets.Eligible d.n (Jets.Layout.safe c.l) T

def AtEnds (w : Jets.Workshop d (scale c.q))
    (J : letI := d.nf; letI := d.gal; Jets.ArchKit d.arena)
    (Y : c.Flag) : Prop :=
  letI := d.nf; letI := d.gal
  ∀ (s : Switch d.arena c.M) (X : d.script.Bop) (G : d.script.Br → Gate)
    (Fset : Finset d.script.Br),
    (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ Fset.card →
    (∀ σ, c.Eligible (X σ)) →
    (∀ σ ∈ Fset, ∃ t : u.Index → u.Γ,
      G σ = c.l.shift (fun m => -(∑ i : u.Index, s.β i m • t i))) →
    (letI := c.S.W.cFull;
     dist (unwarp (c.P.act X) Y) (c.route G Y) ^ 2 ≤ scale c.q / u.L ^ (0.1 : ℝ))

def AtPaths (w : Jets.Workshop d (scale c.q))
    (J : letI := d.nf; letI := d.gal; Jets.ArchKit d.arena)
    (x : c.Flag) : Prop :=
  letI := d.nf; letI := d.gal
  ∀ (s : Switch d.arena c.M) (X X' : d.script.Bop),
    (∀ σ, c.Eligible (X σ) ∧ c.Eligible (X' σ)) →
    (letI := c.S.W.cFull;
     gap (unwarp (c.P.act X) x) (unwarp (c.P.act X') x) ≤ scale c.q / u.P ^ (2 * Param.A))

structure Primer [PriceTheory]
    (w : Jets.Workshop d (scale c.q))
    (J : letI := d.nf; letI := d.gal; Jets.ArchKit d.arena)
    (N : ℕ) [NeZero N] (Y Z : c.Flag) : Prop where
  pulse : c.Pulse Y
  correlation :
    letI := c.S.W.cFull; letI := c.S.tape.fullR
    (actSlot c.q).width ≤ pair (clip Y (-Param.C0) Param.C0) (c.showFlag (c.S.meter.f u c.l.y.toFun))
  ends : c.AtEnds w J (letI := c.S.W.cFull; clip Y (-Param.C0) Param.C0)
  close : letI := c.S.W.cFull; dist Z (clip Y (-Param.C0) Param.C0) ^ 2 ≤ scale c.q / u.L ^ (0.1 : ℝ)
  simple : letI := c.S.W.cFull; Simple Z
  cap : letI := c.S.W.cFull; InCap (-Param.C0) Param.C0 Z
  mask (t : ℝ) : letI := c.S.W.cFull; c.S.Mask c.slot (cut Z t)
  fresh (t : ℝ) : letI := c.S.W.cFull; c.Fresh w.probePort (cut Z t)
  clean : ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧ ∀ t : ℝ, c.Uncolored I (letI := c.S.W.cFull; cut Z t)
  cost : c.criticalTally Z (-Param.C0) Param.C0 ≤ scale c.q * u.X
  paths : c.AtPaths w J (letI := c.S.W.cFull; cadd Z (c.offset w N))

end Scene
end Activation

/-- Pillar 7: ActivationTheory (activation of switch-tracking flags in a tensor model). -/
class ActivationTheory [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  activate (E : Geo) : ∀ᶠ u in large, ∀ d : ActData E u,
    ∃ ac : Account d, ∀ c : Activation.Scene d,
      c.Tensor → ac.bill c.q c.S.fee ≤ 21 → c.Active

/-- Pillar 8: PrimerTheory (construction of primed test flags for activation). -/
class PrimerTheory [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  primer {E : Geo} {u : Param} {d : ActData E u} (c : Activation.Scene d)
    (w : Jets.Workshop d (scale c.q))
    (J : letI := d.nf; letI := d.gal; Jets.ArchKit d.arena)
    (N : ℕ) [NeZero N] (fine : u.P ^ (100 * Param.A) ≤ N)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4) :
      ∃ Y Z, c.Primer w J N Y Z

end Conjectures.Bsd.ShaFaithfulV3
