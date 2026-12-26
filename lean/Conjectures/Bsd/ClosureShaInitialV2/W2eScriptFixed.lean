import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`p619`).

Fixes the two upstream bugs caught by `b526b672` in `ClosureShaAvImpossibleV1/I04OpFsAndFee.lean`:
- `I04OpFsAndFee.lean:133`: `scriptG D` erroneously added `Real.log (1 + Real.exp 1)`.
  Fixed verbatim to `OAI/NumberTheory/ShaFiniteness` (`Branch.lean:28`):
  `scriptGFixed D := (Module.finrank ℚ D.K : ℝ)`.
- `I04OpFsAndFee.lean:154`: `scriptRdLog K` erroneously used `Real.log (finrank ℚ K)`.
  Fixed verbatim to `OAI/NumberTheory/RankCircuits/Analytic/Hartley.lean:124`:
  `scriptRdLogFixed K := Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)`.

Rebuilds `Square.CoreFixed`, `DenseFixed`, `TieFixed`, `FoldedSqFixed`, `ModelFixed`,
`RequestedFixed`, `PricingFixed`, `PriceTheoryFixed`, `OpsTheoryFixed`, `AccessVFixed`,
and `InitialTheoryFixed` over `ClosureShaAvImpossibleV1.Square D`, eliminating the
`noFolded` vacuity loophole completely. Zero `p283` imports. Zero `noFolded`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.Fixed

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

/-! ## 1. Verbatim Fixed `scriptG` and `scriptRdLog` -/

/-- Verbatim `OAI/NumberTheory/ShaFiniteness` (`Branch.lean:28`). -/
def scriptGFixed (D : Script) : ℝ := (Module.finrank ℚ D.K : ℝ)

theorem scriptGFixed_pos (D : Script) : 0 < scriptGFixed D :=
  Nat.cast_pos.mpr Module.finrank_pos

/-- Verbatim `OAI/NumberTheory/RankCircuits/Analytic/Hartley.lean:124`. -/
def scriptRdLogFixed (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)

/-! ## 2. Fixed `Square.{Core, Dense, Tie}`, `FoldedSq`, and `Model` -/

namespace Square
variable {D : Script} [TapeTheory]

structure CoreFixed (S : Square D) (Good : S.tape.Cut → Prop)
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
    len ((S.slot s).branch br (view s X)) = s.val.width / scriptGFixed D * len X
  cal_branch (s br) {X} : Good X →
    (S.slot s).Cal ((S.slot s).branch br (view s X))

structure DenseFixed (S : Square D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends CoreFixed S Good view, S.Kernel Good where
  small {X} : Good X → S.tape.Small X
  hits {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ X, Good X ∧ S.tape.Opt B w X ∧ ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ view s X

structure TieFixed (S : Square D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends CoreFixed S Good view, S.Kernel Good where
  closed : IsClosed {X | Good X}
  dense {X} : Good X → X ∈ closure {Y | Good Y ∧ S.tape.Small Y}
  good_hn {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (w) :
    Good (S.tape.hn B w)
  ev_le {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (s w) :
    (S.ev s w).map (S.tape.sol B w) ≤ view s (S.tape.hn B w)

end Square

structure FoldedSqFixed (D : Script) [TapeTheory] extends Square D where
  Good : toSquare.tape.Cut → Prop
  view : ∀ s, toSquare.tape.Cut → (slot s).obj.Cut
  tie : Conjectures.Bsd.ShaInitialV2.Fixed.Square.TieFixed toSquare Good view

namespace FoldedSqFixed
variable {D : Script} [TapeTheory] (S : FoldedSqFixed D)

structure Fine (X : S.tape.Cut) : Prop where
  good : S.Good X
  small : S.tape.Small X

structure Nice (X : S.tape.Cut) : Prop extends S.Fine X where
  inv : S.tape.Sp X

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

end FoldedSqFixed

structure ModelFixed (D : Script) [TapeTheory] [FlagTheory.{1}] extends FoldedSqFixed D where
  meter : Meter (FoldedSqFixed.State toFoldedSqFixed)
  action : meter.action = FoldedSqFixed.motion toFoldedSqFixed
  cheap_dial (a t) : toFoldedSqFixed.tape.Cheap (cut (meter.dial a) t).val
  cheap_eval (z : Chamber) (t) : toFoldedSqFixed.tape.Cheap (cut (meter.eval z) t).val

abbrev RequestedFixed (D : Script) [TapeTheory] [FlagTheory.{1}] (M : Menu) :=
  {S : ModelFixed D // M ≤ S.menu}

abbrev OpeningFixed (C : ℝ) (D : Script) (fee : Fee D → ℝ) : Prop := Opening C D fee

/-! ## 3. Fixed `InitialTheory`, `PriceTheory`, `OpsTheory`, and `AccessV` -/

class InitialTheoryFixed [TapeTheory] [FlagTheory.{1}] : Prop where
  start : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Script), scriptInvites D → Room D.S D.n →
    ∃ S : ModelFixed D, S.menu = ⊤ ∧ OpeningFixed C D S.fee

structure PricingFixed [TapeTheory] [FlagTheory.{1}] {D : Script} (S : FoldedSqFixed D)
    (p : Nat.Primes)
    (price : (VPlace D.K p → FoldedSqFixed.State S) → FoldedSqFixed.State S) : Prop where
  law : Ops.CashLaw VPlaceWeight Set.univ price
  act (Q : VPlace D.K p → FoldedSqFixed.State S) (k : Gate) :
    price (fun v => gateAct (FoldedSqFixed.motion S) k (Q v)) =
      gateAct (FoldedSqFixed.motion S) k (price Q)
  zero : price 0 = 0

class PriceTheoryFixed [TapeTheory] [FlagTheory.{1}] : Prop where
  price {D : Script} (S : FoldedSqFixed D) {p : Nat.Primes} (hp : Unram D.K p) :
    ∃ f : (VPlace D.K p → FoldedSqFixed.State S) → FoldedSqFixed.State S,
      PricingFixed S p f ∧
      (∀ {x : FoldedSqFixed.State S}, (∀ t, cut x t ∈ FoldedSqFixed.cheapSet S) →
        f (fun _ => x) = x) ∧
      (∀ (x : FoldedSqFixed.State S),
        Tendsto (fun t : ℝ => dil t⁻¹ (f (fun _ => dil t x))) atTop (𝓝 x))
  inc {D : Script} (S : ModelFixed D) {p : Nat.Primes} (hp : Unram D.K p)
      {A J : Set ℕ} (h : Disjoint A J) (c d : VPlace D.K p → Chamber)
      (hc : ∀ v, (c v).On A) (hd : ∀ v, (d v).On J) :
    let f := (price S.toFoldedSqFixed hp).choose
    size (f (S.meter.eval ∘ c)) ^ 2 ≤
      pair (f (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (f (S.meter.eval ∘ c))
  fee_nonneg {D : Script} (S : Square D) (b : Fee D) : 0 ≤ S.fee b

namespace ModelFixed
variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : ModelFixed D)

open Classical in
def budget (M : Menu) (b : Fee D) : ℝ :=
  if b.Valid M then S.fee b else 0

theorem budget_nonneg (M : Menu) [PriceTheoryFixed] (b : Fee D) : 0 ≤ S.budget M b := by
  rw [budget]
  split
  · exact PriceTheoryFixed.fee_nonneg S.toSquare b
  · exact le_rfl

variable [PriceTheoryFixed] {p : Nat.Primes}

def price (hp : Unram D.K p) :
    (VPlace D.K p → FoldedSqFixed.State S.toFoldedSqFixed) →
      FoldedSqFixed.State S.toFoldedSqFixed :=
  (PriceTheoryFixed.price S.toFoldedSqFixed hp).choose

private theorem price_spec (hp : Unram D.K p) :
    PricingFixed S.toFoldedSqFixed p (S.price hp) ∧
      (∀ {x : FoldedSqFixed.State S.toFoldedSqFixed},
        (∀ t, cut x t ∈ FoldedSqFixed.cheapSet S.toFoldedSqFixed) →
        S.price hp (fun _ => x) = x) ∧
      (∀ (x : FoldedSqFixed.State S.toFoldedSqFixed),
        Tendsto (fun t : ℝ => dil t⁻¹ (S.price hp (fun _ => dil t x))) atTop (𝓝 x)) :=
  (PriceTheoryFixed.price S.toFoldedSqFixed hp).choose_spec

theorem price_law (hp : Unram D.K p) :
    Ops.PriceLaw VPlaceWeight S.meter (S.price hp) where
  zero := (S.price_spec hp).1.zero
  lip _ _ := (S.price_spec hp).1.law.dist_le (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  mono _ _ h := (S.price_spec hp).1.law.mono (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) h
  cash _ r := (S.price_spec hp).1.law.cash (fun _ => Set.mem_univ _) r
  trace _ := (S.price_spec hp).1.law.trace (fun _ => Set.mem_univ _)
  act x g := by
    change S.price hp (fun v => gateAct S.meter.action g (x v)) =
      gateAct S.meter.action g (S.price hp x)
    rw [S.action]
    exact (S.price_spec hp).1.act x g
  diag z := (S.price_spec hp).2.1 (fun t => S.cheap_eval z t)

def site (hp : Unram D.K p) (M : Menu) :
    Ops.Site (V := VPlace D.K p) VPlaceWeight (Fee D) where
  w_pos := VPlaceWeight_pos
  w_sum := sum_VPlaceWeight
  budget := S.budget M
  budget_nonneg := S.budget_nonneg M
  L := FoldedSqFixed.states S.toFoldedSqFixed
  total_one := FoldedSqFixed.total_cut S.toFoldedSqFixed
  meter := S.meter
  price := S.price hp
  aux x := S.price (Script.unram_otherPrime D p) (fun _ => x)
  law := S.price_law hp
  price_inc := PriceTheoryFixed.inc S hp
  aux_act x g := (S.price_law (Script.unram_otherPrime D p)).act (fun _ => x) g
  aux_size x := by
    have h0 : S.price (Script.unram_otherPrime D p) 0 = 0 :=
      (S.price_law (Script.unram_otherPrime D p)).zero
    have h := (S.price_law (Script.unram_otherPrime D p)).lip (fun _ => x) 0
    simpa [h0, dist_origin, ← Finset.sum_mul, sum_VPlaceWeight] using h
  aux_asymptote := (S.price_spec (Script.unram_otherPrime D p)).2.2

end ModelFixed

class OpsTheoryFixed [TapeTheory] [FlagTheory.{1}] : Prop extends PriceTheoryFixed where
  space {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    Ops.Space (fun w : RequestedFixed D M => w.val.site hp M)

class AccessVFixed [TapeTheory] [FlagTheory.{1}] [PriceTheoryFixed] : Prop where
  activate {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a) :
    letI : NumberField a.K := a.nf
    letI : IsGalois ℚ a.K := a.gal
    ∃ ac : AccountV a, ∀ S : ModelFixed a.script, targetMenu ≤ S.menu →
      TensorModel (S.site a.arena.unram targetMenu) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ReadyV (S.site a.arena.unram targetMenu) q ac.bill

/-! ## 4. Public Block Aliases (Zero `noFolded`, Zero Blacklisted Imports) -/

def BlockInitialTheoryFixed : Prop := [TapeTheory] → [FlagTheory.{1}] → InitialTheoryFixed
def BlockPriceTheoryFixed : Prop := [TapeTheory] → [FlagTheory.{1}] → PriceTheoryFixed
def BlockOpsTheoryFixed : Prop := [TapeTheory] → [FlagTheory.{1}] → OpsTheoryFixed
def BlockAccessVFixed : Prop := [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryFixed] → AccessVFixed

end Conjectures.Bsd.ShaInitialV2.Fixed
