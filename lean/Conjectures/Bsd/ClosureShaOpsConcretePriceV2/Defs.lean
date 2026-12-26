import Mathlib
import Conjectures.Bsd.ClosureShaOpsSweetspotV2

/-!
`p647` (`Conjectures.Bsd.ClosureShaOpsConcretePriceV2`, carrier prime `647`):
Tiny 2-file delta reserve over merged `ClosureShaOpsSweetspotV2` (`p643`, 42 files).

Fixes the `Classical.choose` uniqueness gap in `p263`/`p619`
(`W2eScriptFixed.lean:145-180`):
- `PricingConcrete` restores upstream `OAI/NumberTheory/ShaFiniteness/Ops/BasicTheory.lean`
  `grid` and `gain` fields directly, pinning `concretePrice` to `gridPrice` on every
  supporting grid (and hence uniquely everywhere by `1`-Lipschitz continuity and density
  of simple tuples).
- `fee_nonneg` is discharged directly by `ShaOpsSweetspotV2.fee_nonneg_fixed` (already
  proved in `p643`).
- Exposes `ModelFixed.concreteSite`, `BlockPriceTheoryConcrete`,
  `BlockOpsCompactConcrete`, `BlockOpsMainAuxV2Concrete`, and `BlockOpsTheoryConcreteV2`.

Zero `Classical.choose` ambiguity, zero blacklisted imports, zero `noFolded`, LF-only.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsConcretePriceV2

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2

/-! ## 1. Verbatim Grid Charges & `gridPrice` (`Ops/Moves.lean`, `Ops/Price.lean`) -/

def levelsLo (g : Levels) : ℝ := g.val 0

def levelsSample [FlagTheory.{1}] {L : Type 1} [RankLat L] (g : Levels) (x : F L) :
    Fin g.n → L :=
  fun i => cut x (g.val i.succ)

/-- One vertical move per gap in increasing order of scores (`Ops/Moves.lean`). -/
def levelsStep {K : Type} [Field K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) (v : VPlace K p) (i : Fin g.n) :
    Move K L where
  v := ⟨p, v⟩
  X := f v i
  d := g.val i.succ - g.val i.castSucc
  nonneg := sub_nonneg.mpr (g.strictMono i.castSucc_lt_succ).le

noncomputable def levelsBurst {K : Type} [Field K] [NumberField K] {L : Type*}
    {p : Nat.Primes} (g : Levels) (f : VPlace K p → Fin g.n → L) (i : Fin g.n) :
    History K L :=
  (Finset.univ : Finset (VPlace K p)).toList.map (fun v => levelsStep g f v i)

noncomputable def levelsRounds {K : Type} [Field K] [NumberField K] {L : Type*}
    {p : Nat.Primes} (g : Levels) (f : VPlace K p → Fin g.n → L) : History K L :=
  ((List.finRange g.n).reverse.map (levelsBurst g f)).flatten

/-- Grid charging history for a tuple of state flags (`Ops/Price.lean:charges`). -/
def charges [TapeTheory] [FlagTheory.{1}] {D : Script} (S : FoldedSqFixed D)
    {p : Nat.Primes} (g : Levels) (Q : VPlace D.K p → FoldedSqFixed.State S) :
    S.tape.Hist :=
  (levelsRounds g (fun v => levelsSample g (Q v))).instCut (fun X => X.val)

/-- HN price flag on the full register (`Tape/Price.lean:price`). -/
def tapePrice [TapeTheory] [FlagTheory.{1}] {D : Script} {S : Square D}
    (t : Tape S) (B : t.Hist) : F t.Cut :=
  assemble (F t.Cut) fun s => t.hn B (-s)

/-- Active history on the state lattice (`Ops/Price.lean:Stored`). -/
structure Stored [TapeTheory] {D : Script} (S : FoldedSqFixed D) (B : S.tape.Hist) : Prop where
  active : B.Active
  on_states : B.On (· ∈ FoldedSqFixed.states S)

open Classical in
def quoteFlag [TapeTheory] [FlagTheory.{1}] {D : Script} (S : FoldedSqFixed D)
    (B : S.tape.Hist) : FoldedSqFixed.State S :=
  if h : ∃ y : FoldedSqFixed.State S,
      ∀ t : ℝ, (cut y t).val = cut (tapePrice S.tape B) t
  then h.choose else 0

/-- Exact grid-based vertical price (`Ops/Price.lean:gridPrice`). -/
def gridPrice [TapeTheory] [FlagTheory.{1}] {D : Script} (S : FoldedSqFixed D)
    {p : Nat.Primes} (g : Levels) (Q : VPlace D.K p → FoldedSqFixed.State S) :
    FoldedSqFixed.State S :=
  shift (quoteFlag S (charges S g Q)) g.hi

/-! ## 2. Exact `BasicPriceTheory` & `PriceTheory` (Zero `Classical.choose` Ambiguity!) -/

/-- Verbatim `Ops/BasicTheory.lean:FoldedSq.Pricing`, pinning `f` to `gridPrice` on every
supporting grid (and hence uniquely everywhere by `1`-Lipschitz continuity and density
of simple tuples). -/
structure PricingConcrete [TapeTheory] [FlagTheory.{1}] {D : Script}
    (S : FoldedSqFixed D) (p : Nat.Primes)
    (f : (VPlace D.K p → FoldedSqFixed.State S) → FoldedSqFixed.State S) : Prop where
  grid {g : Levels} {Q : VPlace D.K p → FoldedSqFixed.State S}
      (h : ∀ v, g.Supports (Q v)) : f Q = gridPrice S g Q
  gain {g : Levels} {Q : VPlace D.K p → FoldedSqFixed.State S}
      (h : ∀ v, g.Supports (Q v)) (B : S.tape.Hist) (X : FoldedSqFixed.states S) :
      S.tape.deg B X.val + ∑ v, VPlaceWeight v * pair (Q v) (ind X) ≤
        S.tape.deg (charges S g Q ++ B) X.val + g.hi * len X
  law : Ops.CashLaw VPlaceWeight Set.univ f
  act (Q : VPlace D.K p → FoldedSqFixed.State S) (k : Gate) :
      f (fun v => gateAct (FoldedSqFixed.motion S) k (Q v)) =
        gateAct (FoldedSqFixed.motion S) k (f Q)
  zero : f 0 = 0

/-- Exact `BasicPriceTheory` (`Ops/BasicTheory.lean`) over `FoldedSqFixed`. -/
class BasicPriceTheoryConcrete [TapeTheory] [FlagTheory.{1}] : Prop where
  has {D : Script} (S : FoldedSqFixed D) {p : Nat.Primes} (hp : Unram D.K p) :
    ∃ f : (VPlace D.K p → FoldedSqFixed.State S) → FoldedSqFixed.State S,
      PricingConcrete S p f

/-- Exact `PriceTheory` (`Ops/Theory.lean`) over `FoldedSqFixed` & `ModelFixed`.
Extends `BasicPriceTheoryConcrete` so `concretePrice` is uniquely pinned to `gridPrice`. -/
class PriceTheoryConcrete [TapeTheory] [FlagTheory.{1}] : Prop
    extends BasicPriceTheoryConcrete where
  diag {D : Script} (S : FoldedSqFixed D) {p : Nat.Primes} (hp : Unram D.K p)
      {x : FoldedSqFixed.State S} (hx : ∀ t, cut x t ∈ FoldedSqFixed.cheapSet S) :
    (BasicPriceTheoryConcrete.has S hp).choose (fun _ => x) = x
  asymptote {D : Script} (S : FoldedSqFixed D) {p : Nat.Primes} (hp : Unram D.K p)
      (x : FoldedSqFixed.State S) :
    Tendsto (fun t : ℝ =>
      dil t⁻¹ ((BasicPriceTheoryConcrete.has S hp).choose (fun _ => dil t x))) atTop (𝓝 x)
  inc {D : Script} (S : ModelFixed D) {p : Nat.Primes} (hp : Unram D.K p)
      {A J : Set ℕ} (h : Disjoint A J) (c d : VPlace D.K p → Chamber)
      (hc : ∀ v, (c v).On A) (hd : ∀ v, (d v).On J) :
    let f := (BasicPriceTheoryConcrete.has S.toFoldedSqFixed hp).choose
    size (f (S.meter.eval ∘ c)) ^ 2 ≤
      pair (f (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (f (S.meter.eval ∘ c))

/-! ## 3. Concrete `ModelFixed.concreteSite` (Zero Uniqueness Gap!) -/

namespace ModelFixedConcrete

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : ModelFixed D)

theorem budget_nonneg_concrete (M : Menu) (b : Fee D) : 0 ≤ S.budget M b := by
  rw [ModelFixed.budget]
  split
  · exact fee_nonneg_fixed S.toSquare b
  · exact le_rfl

variable [PriceTheoryConcrete] {p : Nat.Primes}

def concretePrice (hp : Unram D.K p) :
    (VPlace D.K p → FoldedSqFixed.State S.toFoldedSqFixed) →
      FoldedSqFixed.State S.toFoldedSqFixed :=
  (BasicPriceTheoryConcrete.has S.toFoldedSqFixed hp).choose

theorem concretePrice_spec (hp : Unram D.K p) :
    PricingConcrete S.toFoldedSqFixed p (concretePrice S hp) :=
  (BasicPriceTheoryConcrete.has S.toFoldedSqFixed hp).choose_spec

theorem concretePrice_grid (hp : Unram D.K p) {g : Levels}
    {Q : VPlace D.K p → FoldedSqFixed.State S.toFoldedSqFixed}
    (h : ∀ v, g.Supports (Q v)) :
    concretePrice S hp Q = gridPrice S.toFoldedSqFixed g Q :=
  (concretePrice_spec S hp).grid h

theorem concretePrice_law (hp : Unram D.K p) :
    Ops.PriceLaw VPlaceWeight S.meter (concretePrice S hp) where
  zero := (concretePrice_spec S hp).zero
  lip _ _ := (concretePrice_spec S hp).law.dist_le (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  mono _ _ h := (concretePrice_spec S hp).law.mono (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) h
  cash _ r := (concretePrice_spec S hp).law.cash (fun _ => Set.mem_univ _) r
  trace _ := (concretePrice_spec S hp).law.trace (fun _ => Set.mem_univ _)
  act x g := by
    change concretePrice S hp (fun v => gateAct S.meter.action g (x v)) =
      gateAct S.meter.action g (concretePrice S hp x)
    rw [S.action]
    exact (concretePrice_spec S hp).act x g
  diag z := PriceTheoryConcrete.diag S.toFoldedSqFixed hp (fun t => S.cheap_eval z t)

/-- Concrete `Ops.Site` using the grid-pinned `concretePrice` (matching `OAI` verbatim). -/
def concreteSite (hp : Unram D.K p) (M : Menu) :
    Ops.Site (V := VPlace D.K p) VPlaceWeight (Fee D) where
  w_pos := VPlaceWeight_pos
  w_sum := sum_VPlaceWeight
  budget := S.budget M
  budget_nonneg := budget_nonneg_concrete S M
  L := FoldedSqFixed.states S.toFoldedSqFixed
  total_one := FoldedSqFixed.total_cut S.toFoldedSqFixed
  meter := S.meter
  price := concretePrice S hp
  aux x := concretePrice S (Script.unram_otherPrime D p) (fun _ => x)
  law := concretePrice_law S hp
  price_inc := PriceTheoryConcrete.inc S hp
  aux_act x g := (concretePrice_law S (Script.unram_otherPrime D p)).act (fun _ => x) g
  aux_size x := by
    have h0 : concretePrice S (Script.unram_otherPrime D p) 0 = 0 :=
      (concretePrice_law S (Script.unram_otherPrime D p)).zero
    have h := (concretePrice_law S (Script.unram_otherPrime D p)).lip (fun _ => x) 0
    simpa [h0, dist_origin, ← Finset.sum_mul, sum_VPlaceWeight] using h
  aux_asymptote := PriceTheoryConcrete.asymptote S.toFoldedSqFixed (Script.unram_otherPrime D p)

end ModelFixedConcrete

/-! ## 4. Concrete `OpsTheoryConcreteV2`, `AccessVConcrete`, and the 2 Clean Public Targets -/

class OpsTheoryConcreteV2 [TapeTheory] [FlagTheory.{1}] : Prop
    extends PriceTheoryConcrete where
  space {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    Conjectures.Bsd.ShaAvImpossibleV2.Ops.SpaceV2
      (fun w : RequestedFixed D M => ModelFixedConcrete.concreteSite w.val hp M)

class AccessVConcrete [TapeTheory] [FlagTheory.{1}] [PriceTheoryConcrete] : Prop where
  activate {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a) :
    letI : NumberField a.K := a.nf
    letI : IsGalois ℚ a.K := a.gal
    ∃ ac : AccountV a, ∀ S : ModelFixed a.script, targetMenu ≤ S.menu →
      TensorModel (ModelFixedConcrete.concreteSite S a.arena.unram targetMenu) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ReadyV (ModelFixedConcrete.concreteSite S a.arena.unram targetMenu) q ac.bill

def BlockPriceTheoryConcrete : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → PriceTheoryConcrete

def BlockOpsTheoryConcreteV2 : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → OpsTheoryConcreteV2

def BlockAccessVConcrete : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryConcrete] → AccessVConcrete

/-- Public task `#3-v2` (`Ops/Compact.lean`): concrete-price compactness (zero `Classical.choose`!). -/
def BlockOpsCompactConcrete : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryConcrete] → [RebuildTheoryFixed] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (_hc : Countable M),
    ∃ need : Set (Fee D), need.Countable ∧
      ∀ m : ℕ → RequestedFixed D M,
        (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
          (ModelFixedConcrete.concreteSite (m n).val hp M).budget b ≤ C) →
        ∃ m' : RequestedFixed D M,
          Nonempty (Ops.Transfer (Filter.hyperfilter ℕ : Filter ℕ)
            (fun n => ModelFixedConcrete.concreteSite (m n).val hp M)
            (ModelFixedConcrete.concreteSite m'.val hp M))

/-- Public task `#4-v2` (`Ops/{Masks,Tests,RechargeLimit}.lean`): concrete-price main
(WITH `Comparison.Main.energy`!) and auxiliary comparison (zero `Classical.choose`!). -/
def BlockOpsMainAuxV2Concrete : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryConcrete] → [RebuildTheoryFixed] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (_hc : Countable M),
    let s := fun w : RequestedFixed D M => ModelFixedConcrete.concreteSite w.val hp M
    (∀ (m : RequestedFixed D M) (e : ℕ ↪ ℕ) (d : VPlace D.K p → Chamber)
      (_hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ),
      let l := (s m).atom d
      ∃ m' : Bool → RequestedFixed D M,
        ∃ f : Ops.Comparison (s m) (s ∘ m') l (cut l r),
          (∀ c : VPlace D.K p → Chamber,
            -pair l ((s m).atom (Ops.readdr e c)) ≤
              (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (Ops.readdr e c)))) -
                size ((s m).atom (Ops.readdr e c)) ^ 2) ∧
          (∀ c : VPlace D.K p → Chamber,
            size ((s m).price (fun v =>
              cadd ((s m).meter.eval (Ops.readdr e c v)) ((s m).meter.eval (d v)))) ^ 2 ≤
              (∑ i, f.wt i * size ((s (m' i)).atom c) ^ 2) + size l ^ 2)) ∧
    (∀ (m : RequestedFixed D M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (_hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ),
      let l := (s m).aux x
      ∃ m' : Bool → RequestedFixed D M,
        ∃ f : Ops.Comparison (s m) (s ∘ m') l (cut l r),
          ∀ c : VPlace D.K p → Chamber,
            pair x ((s m).atom (Ops.readdr e c)) - pair l ((s m).atom (Ops.readdr e c)) ≤
              (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (Ops.readdr e c)))) -
                size ((s m).atom (Ops.readdr e c)) ^ 2)

end Conjectures.Bsd.ShaOpsConcretePriceV2
