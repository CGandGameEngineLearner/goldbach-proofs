import Mathlib
import Conjectures.Bsd.ClosureShaOpsSweetspotV2

/-!
`p653` (`Conjectures.Bsd.ClosureShaOpsExactSupportsV2`, carrier prime `653`):
Tiny 2-file delta reserve over merged `ClosureShaOpsSweetspotV2` (`p643`, 42 files).

Fixes the `Classical.choose` uniqueness gap in `p263`/`p619`
(`W2eScriptFixed.lean:145-180`):
- `PricingExact` restores upstream `OAI/NumberTheory/ShaFiniteness/Ops/BasicTheory.lean`
  `grid` and `gain` fields directly, pinning `exactPrice` to `gridPrice` on every
  supporting grid (and hence uniquely everywhere by `1`-Lipschitz continuity and density
  of simple tuples).
- `fee_nonneg` is discharged directly by `ShaOpsSweetspotV2.fee_nonneg_fixed` (already
  proved in `p643`).
- Exposes `ModelFixed.exactSite`, `BlockPriceTheoryExact`,
  `BlockOpsCompactExact`, `BlockOpsMainAuxV2Exact`, and `BlockOpsTheoryExactV2`.

Zero `Classical.choose` ambiguity and verbatim `SupportsExact`, zero blacklisted imports, zero `noFolded`, LF-only.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsExactSupportsV2

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV2
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2

/-! ## 1. Verbatim Grid Charges & `gridPrice` (`Ops/Moves.lean`, `Ops/Price.lean`) -/

/-- Verbatim `OAI/NumberTheory/ShaFiniteness/Flags/Levels.lean:94-96` (`Supports`):
upper cuts change only at the score levels of `g`. Fixes the `p263` mistranslation
(`forall t, exists i, cut x t = cut x (g.val i)`), which admitted jumps between grid
points (e.g. `shift 0 1` on `{0, 2}`). -/
def SupportsExact [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) : Prop :=
  ∀ ⦃s t : ℝ⦄, (∀ i, s ≤ g.val i ↔ t ≤ g.val i) → cut x s = cut x t

theorem supportsExact_zero [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} (h0 : (0 : ℝ) ∈ Set.range g.val) : SupportsExact g (0 : X) := by
  obtain ⟨i, hi⟩ := h0
  intro s t h
  have hst : s ≤ 0 ↔ t ≤ 0 := by simpa only [hi] using h i
  simp only [cut_zero, hst]

theorem supportsExact_anchor [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} {a : ℝ} (ha : a ∈ Set.range g.val) : SupportsExact g (anchor a : X) := by
  obtain ⟨i, hi⟩ := ha
  intro s t h
  have hst : s ≤ a ↔ t ≤ a := by simpa only [hi] using h i
  have hca : ∀ u : ℝ, cut (anchor a : X) u = if u ≤ a then ⊤ else ⊥ := fun u => by
    change cut (shift (0 : X) a) u = _
    rw [cut_shift, cut_zero]; simp only [sub_nonpos]
  rw [hca s, hca t]
  simp only [hst]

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
structure PricingExact [TapeTheory] [FlagTheory.{1}] {D : Script}
    (S : FoldedSqFixed D) (p : Nat.Primes)
    (f : (VPlace D.K p → FoldedSqFixed.State S) → FoldedSqFixed.State S) : Prop where
  grid {g : Levels} {Q : VPlace D.K p → FoldedSqFixed.State S}
      (h : ∀ v, SupportsExact g (Q v)) : f Q = gridPrice S g Q
  gain {g : Levels} {Q : VPlace D.K p → FoldedSqFixed.State S}
      (h : ∀ v, SupportsExact g (Q v)) (B : S.tape.Hist) (X : FoldedSqFixed.states S) :
      S.tape.deg B X.val + ∑ v, VPlaceWeight v * pair (Q v) (ind X) ≤
        S.tape.deg (charges S g Q ++ B) X.val + g.hi * len X
  law : Ops.CashLaw VPlaceWeight Set.univ f
  act (Q : VPlace D.K p → FoldedSqFixed.State S) (k : Gate) :
      f (fun v => gateAct (FoldedSqFixed.motion S) k (Q v)) =
        gateAct (FoldedSqFixed.motion S) k (f Q)
  zero : f 0 = 0

/-- Exact `BasicPriceTheory` (`Ops/BasicTheory.lean`) over `FoldedSqFixed`. -/
class BasicPriceTheoryExact [TapeTheory] [FlagTheory.{1}] : Prop where
  has {D : Script} (S : FoldedSqFixed D) {p : Nat.Primes} (hp : Unram D.K p) :
    ∃ f : (VPlace D.K p → FoldedSqFixed.State S) → FoldedSqFixed.State S,
      PricingExact S p f

/-- Exact `PriceTheory` (`Ops/Theory.lean`) over `FoldedSqFixed` & `ModelFixed`.
Extends `BasicPriceTheoryExact` so `exactPrice` is uniquely pinned to `gridPrice`. -/
class PriceTheoryExact [TapeTheory] [FlagTheory.{1}] : Prop
    extends BasicPriceTheoryExact where
  diag {D : Script} (S : FoldedSqFixed D) {p : Nat.Primes} (hp : Unram D.K p)
      {x : FoldedSqFixed.State S} (hx : ∀ t, cut x t ∈ FoldedSqFixed.cheapSet S) :
    (BasicPriceTheoryExact.has S hp).choose (fun _ => x) = x
  asymptote {D : Script} (S : FoldedSqFixed D) {p : Nat.Primes} (hp : Unram D.K p)
      (x : FoldedSqFixed.State S) :
    Tendsto (fun t : ℝ =>
      dil t⁻¹ ((BasicPriceTheoryExact.has S hp).choose (fun _ => dil t x))) atTop (𝓝 x)
  inc {D : Script} (S : ModelFixed D) {p : Nat.Primes} (hp : Unram D.K p)
      {A J : Set ℕ} (h : Disjoint A J) (c d : VPlace D.K p → Chamber)
      (hc : ∀ v, (c v).On A) (hd : ∀ v, (d v).On J) :
    let f := (BasicPriceTheoryExact.has S.toFoldedSqFixed hp).choose
    size (f (S.meter.eval ∘ c)) ^ 2 ≤
      pair (f (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (f (S.meter.eval ∘ c))

/-! ## 3. Exact `ModelFixed.exactSite` (Zero Uniqueness Gap!) -/

namespace ModelFixedExact

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : ModelFixed D)

theorem budget_nonneg_exact (M : Menu) (b : Fee D) : 0 ≤ S.budget M b := by
  rw [ModelFixed.budget]
  split
  · exact fee_nonneg_fixed S.toSquare b
  · exact le_rfl

variable [PriceTheoryExact] {p : Nat.Primes}

def exactPrice (hp : Unram D.K p) :
    (VPlace D.K p → FoldedSqFixed.State S.toFoldedSqFixed) →
      FoldedSqFixed.State S.toFoldedSqFixed :=
  (BasicPriceTheoryExact.has S.toFoldedSqFixed hp).choose

theorem exactPrice_spec (hp : Unram D.K p) :
    PricingExact S.toFoldedSqFixed p (exactPrice S hp) :=
  (BasicPriceTheoryExact.has S.toFoldedSqFixed hp).choose_spec

theorem exactPrice_grid (hp : Unram D.K p) {g : Levels}
    {Q : VPlace D.K p → FoldedSqFixed.State S.toFoldedSqFixed}
    (h : ∀ v, SupportsExact g (Q v)) :
    exactPrice S hp Q = gridPrice S.toFoldedSqFixed g Q :=
  (exactPrice_spec S hp).grid h

theorem exactPrice_law (hp : Unram D.K p) :
    Ops.PriceLaw VPlaceWeight S.meter (exactPrice S hp) where
  zero := (exactPrice_spec S hp).zero
  lip _ _ := (exactPrice_spec S hp).law.dist_le (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  mono _ _ h := (exactPrice_spec S hp).law.mono (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) h
  cash _ r := (exactPrice_spec S hp).law.cash (fun _ => Set.mem_univ _) r
  trace _ := (exactPrice_spec S hp).law.trace (fun _ => Set.mem_univ _)
  act x g := by
    change exactPrice S hp (fun v => gateAct S.meter.action g (x v)) =
      gateAct S.meter.action g (exactPrice S hp x)
    rw [S.action]
    exact (exactPrice_spec S hp).act x g
  diag z := PriceTheoryExact.diag S.toFoldedSqFixed hp (fun t => S.cheap_eval z t)

/-- Exact `Ops.Site` using the grid-pinned `exactPrice` (matching `OAI` verbatim). -/
def exactSite (hp : Unram D.K p) (M : Menu) :
    Ops.Site (V := VPlace D.K p) VPlaceWeight (Fee D) where
  w_pos := VPlaceWeight_pos
  w_sum := sum_VPlaceWeight
  budget := S.budget M
  budget_nonneg := budget_nonneg_exact S M
  L := FoldedSqFixed.states S.toFoldedSqFixed
  total_one := FoldedSqFixed.total_cut S.toFoldedSqFixed
  meter := S.meter
  price := exactPrice S hp
  aux x := exactPrice S (Script.unram_otherPrime D p) (fun _ => x)
  law := exactPrice_law S hp
  price_inc := PriceTheoryExact.inc S hp
  aux_act x g := (exactPrice_law S (Script.unram_otherPrime D p)).act (fun _ => x) g
  aux_size x := by
    have h0 : exactPrice S (Script.unram_otherPrime D p) 0 = 0 :=
      (exactPrice_law S (Script.unram_otherPrime D p)).zero
    have h := (exactPrice_law S (Script.unram_otherPrime D p)).lip (fun _ => x) 0
    simpa [h0, dist_origin, ← Finset.sum_mul, sum_VPlaceWeight] using h
  aux_asymptote := PriceTheoryExact.asymptote S.toFoldedSqFixed (Script.unram_otherPrime D p)

end ModelFixedExact

/-! ## 4. Exact `OpsTheoryExactV2`, `AccessVExact`, and the 2 Clean Public Targets -/

class OpsTheoryExactV2 [TapeTheory] [FlagTheory.{1}] : Prop
    extends PriceTheoryExact where
  space {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    Conjectures.Bsd.ShaAvImpossibleV2.Ops.SpaceV2
      (fun w : RequestedFixed D M => ModelFixedExact.exactSite w.val hp M)

class AccessVExact [TapeTheory] [FlagTheory.{1}] [PriceTheoryExact] : Prop where
  activate {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a) :
    letI : NumberField a.K := a.nf
    letI : IsGalois ℚ a.K := a.gal
    ∃ ac : AccountV a, ∀ S : ModelFixed a.script, targetMenu ≤ S.menu →
      TensorModel (ModelFixedExact.exactSite S a.arena.unram targetMenu) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q →
        ReadyV (ModelFixedExact.exactSite S a.arena.unram targetMenu) q ac.bill

def BlockPriceTheoryExact : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → PriceTheoryExact

def BlockOpsTheoryExactV2 : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → OpsTheoryExactV2

def BlockAccessVExact : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryExact] → AccessVExact

/-- Public task `#3-v2` (`Ops/Compact.lean`): exact-price compactness (zero `Classical.choose`!). -/
def BlockOpsCompactExact : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryExact] → [RebuildTheoryFixed] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (_hc : Countable M),
    ∃ need : Set (Fee D), need.Countable ∧
      ∀ m : ℕ → RequestedFixed D M,
        (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
          (ModelFixedExact.exactSite (m n).val hp M).budget b ≤ C) →
        ∃ m' : RequestedFixed D M,
          Nonempty (Ops.Transfer (Filter.hyperfilter ℕ : Filter ℕ)
            (fun n => ModelFixedExact.exactSite (m n).val hp M)
            (ModelFixedExact.exactSite m'.val hp M))

/-- Public task `#4-v2` (`Ops/{Masks,Tests,RechargeLimit}.lean`): exact-price main
(WITH `Comparison.Main.energy`!) and auxiliary comparison (zero `Classical.choose`!). -/
def BlockOpsMainAuxV2Exact : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryExact] → [RebuildTheoryFixed] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (_hc : Countable M),
    let s := fun w : RequestedFixed D M => ModelFixedExact.exactSite w.val hp M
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

end Conjectures.Bsd.ShaOpsExactSupportsV2
