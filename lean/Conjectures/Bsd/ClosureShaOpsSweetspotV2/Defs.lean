import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaAvImpossibleV2
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed

/-!
Pure signature-only sweet-spot vocabulary (`p643`, carrier prime `643`) carving the
`Fee / Rebuild / Price / Ops` critical path into 4 cohesive, independent M20-gated
public tasks (`points_base <= 70`, `depends_on: []`) targeting
`BlockOpsTheoryV2Fixed` (`Ops.SpaceV2` WITH `Comparison.Main.energy`).

Key Gate B fix vs draft `W7bRebuildTheoryFixed.lean`:
- `probeKeep` now matches upstream `OAI/NumberTheory/ShaFiniteness/Fee/Probe.lean:94-95`
  verbatim using `Op.rank (opBlockExact p.block i)` rather than a uniform `1 / p.N`
  average.

Reuses `ClosureShaAvCoarseV1`, `ClosureShaAvImpossibleV1`, `ClosureShaAvImpossibleV2`,
and `ClosureShaInitialV2.W2eScriptFixed` verbatim (zero shadow defs, zero blacklisted
imports, zero `ShaV2WearTheory` / `W5WearAndPlans`, zero unbound morphism parameters,
zero `noFolded`, zero banned tokens, LF-only).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsSweetspotV2

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV2
open Conjectures.Bsd.ShaInitialV2.Fixed

/-! ## 1. Tower Lattice Partition & Block Operator (`Bundle/Tower/Part.lean`, `Op/Block.lean`) -/

section SubPart
open Stage Stage.Obj

variable {H : Stage} {M : H.Motion} {T : Tower M}

private theorem adm_subPart (U : T.Sub) (L K : T.Lat) :
    T.Adm (· ∈ L.sg ⊓ U.sg ⊔ K.sg) := by
  have h : T.Adm (· ∈ L.sg ⊓ U.sg) := by
    rw [inf_comm]
    exact U.adm.inter L.adm L.lower.choose_spec
  obtain ⟨a, ha⟩ := (L.prod K).upper
  refine ((h.prod K.adm).image a (fun _ hp => ha ⟨hp.1.1, hp.2⟩)
    (T.fst T + T.snd T).safe).congr fun x => ?_
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨_, hp, e⟩ => ⟨_, hp.1, _, hp.2, e⟩,
    fun ⟨y, hy, z, hz, e⟩ => ⟨(y, z), ⟨hy, hz⟩, e⟩⟩

/-- Verbatim `Tower.Sub.part`: keep `K` and add the part of `L` lying over `U`. -/
def subPart (U : T.Sub) (L K : T.Lat) : T.Lat where
  sg := L.sg ⊓ U.sg ⊔ K.sg
  adm := adm_subPart U L K
  rolls := by
    intro s hs x hx
    obtain ⟨_, hy, _, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_, ⟨L.rolls hs hy.1, U.rolls s hy.2⟩, _, K.rolls hs hz, rfl⟩
  lower := let ⟨a, h⟩ := K.lower; ⟨a, h.trans le_sup_right⟩
  upper := let ⟨a, h, k⟩ := (L.upper_ev.and K.upper_ev).exists
           ⟨a, sup_le (le_trans inf_le_left h) k⟩

end SubPart

/-- Verbatim spectator block projection (`Op/Block.lean`, matching `I05TapeAndOps.lean:98`). -/
def opBlockExact {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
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
  have hM : (opObj S K G).token =
      NSA.GermKit.g st (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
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
    change NSA.GermKit.g rf.stage
      (fun k => Matrix (α (rd (rf k))) (α (rd (rf k))) (MonoidAlgebra K G)) = _
    rw [g_reidx rf (fun k => Matrix (α (rd k)) (α (rd k)) (MonoidAlgebra K G)),
      g_reidx rd (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)), hM])
  exact fromPayload _ d hd

/-! ## 2. Script Helpers & Board Shift (`BranchAPI.lean`, `Plate.lean`) -/

def scriptHere (D : Script) (u : FinPlace D.K) (σ : D.Br) : AllVPlace D.K :=
  ⟨u.1, Quot.lift
    (fun w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb D.K u.1 =>
      VPlace.mk (w.comp σ.toRingHom))
    (fun w₁ w₂ h => Quot.sound (by
      show (fun x : D.K => ‖w₁ (σ x)‖) = (fun x : D.K => ‖w₂ (σ x)‖)
      exact funext fun x => congrFun h (σ x))) u.2⟩

theorem scriptEventually_fst_ne (D : Script) (q : Nat.Primes) :
    ∀ᶠ u : FinPlace D.K in cofinite, u.1 ≠ q := by
  let F : Finset (FinPlace D.K) :=
    Finset.univ.map ⟨fun v : VPlace D.K q => ⟨q, v⟩,
      fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have h : ∀ᶠ u in cofinite, u ∉ F := by simp
  refine h.mono fun u hu he => hu ?_
  rcases u with ⟨r, v⟩
  change r = q at he
  subst he
  exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

open Classical in
def boardShift {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Board D W s) (u : FinPlace D.K) (d : ℝ) (L : (P.loc u).Lat) : (P.loc u).Lat :=
  if h : ∃ e : Tower.Iso (P.loc u) (P.loc u),
      e.hom = P.power u d ∧ e.inv = P.power u (-d)
  then h.choose.lat L
  else L

/-! ## 3. Charged & Clipped Slot Bundles (`Charge.lean`, `Fee/Probe.lean`, `Fee/Potential.lean`) -/

def guardFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D) (s : S.menu)
    (m : Move D.K S.tape.Cut) (u : FinPlace D.K) : (S.slot s).obj.Cut :=
  S.view s m.X ⊔ ((S.slot s).pr {σ | scriptHere D u σ ≠ m.v}).range

def adjustFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) (u : FinPlace D.K)
    (L : ((S.slot s).loc u).Lat) : ((S.slot s).loc u).Lat :=
  List.foldr (fun m M =>
    if u.1 = m.v.1
    then subPart ((S.slot s).red u (guardFixed S s m u)) M (boardShift (S.slot s).toBoard u m.d M)
    else M) L B

theorem adjustFixed_cons {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (m : Move D.K S.tape.Cut) (B : S.tape.Hist) (s : S.menu)
    (u : FinPlace D.K) (L : ((S.slot s).loc u).Lat) :
    adjustFixed S (m :: B) s u L =
      if u.1 = m.v.1
      then subPart ((S.slot s).red u (guardFixed S s m u))
             (adjustFixed S B s u L) (boardShift (S.slot s).toBoard u m.d (adjustFixed S B s u L))
      else adjustFixed S B s u L := rfl

theorem adjustFixed_fin {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) :
    ∀ᶠ u in cofinite, ∀ L, adjustFixed S B s u L = L := by
  induction B with
  | nil => simp [adjustFixed]
  | cons m B ih =>
    filter_upwards [scriptEventually_fst_ne D m.v.1, ih] with u hu he L
    rw [adjustFixed_cons, ite_eq_right hu, he]

def basesWithFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) : (S.slot s).Bases :=
  fun u => adjustFixed S B s u ((S.slot s).base u)

theorem basesWithFixed_fin {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) :
    ∀ᶠ u in cofinite, basesWithFixed S B s u = (S.slot s).base u :=
  (adjustFixed_fin S B s).mono fun _ h => h _

def chargedWithFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) (w : ℝ) : S.W.Bundle :=
  ((S.slot s).can w).modify (basesWithFixed S B s) (basesWithFixed_fin S B s)

open Classical in
def clipsFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) : (S.slot s).Bases :=
  fun u => if Conjectures.Bsd.ShaAvCoarseV1.Unram D.K u.1 then basesWithFixed S B s u else S.shrink s p u

theorem clipsFixed_fin {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) :
    ∀ᶠ u in cofinite, clipsFixed S B s p u = (S.slot s).base u := by
  filter_upwards [basesWithFixed_fin S B s, S.shrink_fin s p] with u hu hv
  simp only [clipsFixed, hu, hv, ite_self]

def clippedFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) (w : ℝ) : S.W.Bundle :=
  ((S.slot s).can w).modify (clipsFixed S B s p) (clipsFixed_fin S B s p)

def feeKeep (M : Menu) (s : Stamp) (t : Option Stamp) : ℝ :=
  (Fee.request M s t).elim 1 (fun v => 1 - v.val.width / s.width)

/-- Exact upstream `Fee.Probe.keep` (`Fee/Probe.lean:94-95`):
block-rank-weighted average of `feeKeep`. -/
def probeKeepExact {D : Script} (p : FeeProbe D) (M : Menu) (s : Stamp) : ℝ :=
  ∑ i : Fin p.N,
    Op.rank (K := D.K) (G := Gate) (opBlockExact p.block i) * feeKeep M s (p.thinner i)

def prongFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) (p : FeeProbe D) (X : S.tape.Cut) (w : ℝ) : ℝ :=
  (chargedWithFixed S B s w).price (S.view s X) -
    (clippedFixed S B s p w).price (S.probe s p ⊓ S.view s X)

def potFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) (s : S.menu) (p : Option (FeeProbe D)) (X : S.tape.Cut) : ℝ :=
  match p with
  | none => (chargedWithFixed S B s s.val.width).price (S.view s X) - s.val.nu * S.tape.deg B X
  | some pr =>
    prongFixed S B s pr X s.val.width -
      (1 - probeKeepExact pr S.menu s.val) * s.val.nu * S.tape.deg B X

open Classical in
def phiFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D) (B : S.tape.Hist)
    (f : Fee D) (X : S.tape.Cut) : ℝ :=
  if h : f.Valid S.menu then
    potFixed S B ⟨f.slot, h.mem⟩ f.probe X
  else 0

/-! ## 4. Bins, Pack, Lift, Transfer, and `RebuildTheoryFixed` -/

structure FoldedValidFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (B : S.tape.Hist) : Prop where
  active : B.Active
  fine : B.On S.Fine

structure BinFixed {D : Script} [TapeTheory] (S : FoldedSqFixed D) where
  H : S.tape.Hist
  lo : S.tape.Cut
  hi : S.tape.Cut
  a : ℝ
  δ : ℝ
  valid : FoldedValidFixed S H
  fine_lo : S.Fine lo
  fine_hi : S.Fine hi
  le : lo ≤ hi
  a_nonneg : 0 ≤ a
  δ_nonneg : 0 ≤ δ
  opt_lo : S.tape.Opt H a lo
  opt_hi : S.tape.Opt H (a + δ) hi
  sp : H.On S.tape.Sp
  sp_lo : S.tape.Sp lo
  sp_hi : S.tape.Sp hi

namespace BinFixed

variable {D : Script} [TapeTheory] {S : FoldedSqFixed D} (b : BinFixed S)

structure Respects (e : Gate →* Gate) : Prop where
  inj : Function.Injective e
  stable (g : Gate) : b.H.On (S.tape.Stable (Op.gate (e g)))
  stable_lo (g : Gate) : S.tape.Stable (Op.gate (e g)) b.lo
  stable_hi (g : Gate) : S.tape.Stable (Op.gate (e g)) b.hi

def wt (X : S.tape.Cut) : ℝ := len X - len b.lo
def mass : ℝ := b.wt b.hi

def score (B : S.tape.Hist) (X : S.tape.Cut) : ℝ :=
  S.tape.deg (B ++ b.H) X - S.tape.deg (B ++ b.H) b.lo + b.a * b.wt X

def count (B : S.tape.Hist) (X : S.tape.Cut) (w : ℝ) : ℝ :=
  len (S.tape.sec (B ++ b.H) X (b.a + w)) -
    len (S.tape.sec (B ++ b.H) b.lo (b.a + w))

def value (B : S.tape.Hist) (w : ℝ) : ℝ := b.count B b.hi w

def credit (f : Fee D) : ℝ := phiFixed S b.H f b.hi - phiFixed S b.H f b.lo

structure Good (X : S.tape.Cut) : Prop where
  lo : b.lo ≤ X
  hi : X ≤ b.hi
  cut : S.Good X

structure Fine (X : S.tape.Cut) : Prop where
  lo : b.lo ≤ X
  hi : X ≤ b.hi
  cut : S.Fine X

structure Valid (B : S.tape.Hist) : Prop where
  active : B.Active
  fine : B.On b.Fine

end BinFixed

namespace PackFixed

abbrev ultra : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

end PackFixed

structure PackFixed (D : Script) [TapeTheory] where
  S : ℕ → FoldedSqFixed D
  J : ℕ → Type
  finite (n : ℕ) : Fintype (J n)
  bin (n : ℕ) (j : J n) : BinFixed (S n)
  e : Gate →* Gate
  respects (n : ℕ) (j : J n) : (bin n j).Respects e
  m : ℝ
  pos : 0 < m
  mass : Tendsto (fun n => ∑ j : J n, letI := finite n; (bin n j).mass) PackFixed.ultra (𝓝 m)
  mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in PackFixed.ultra, ∀ j : J n, (bin n j).δ ≤ ε

namespace PackFixed

variable {D : Script} [TapeTheory] (P : PackFixed D)

abbrev I := Σ n : ℕ, P.J n
abbrev b (i : P.I) : BinFixed (P.S i.1) := P.bin i.1 i.2
def credits (f : Fee D) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j : P.J n, (P.bin n j).credit f

structure Fits (M : Menu) : Prop where
  sub (n : ℕ) : M ≤ (P.S n).menu
  bound (s : M) : ∃ C : ℝ, ∀ᶠ n in ultra, P.credits (.ordinary s.val) n ≤ C

abbrev Cuts := ∀ i : P.I, (P.S i.1).tape.Cut
def lo : P.Cuts := fun i => (P.b i).lo
def hi : P.Cuts := fun i => (P.b i).hi
abbrev Hist := History D.K P.Cuts
abbrev run (B : P.Hist) (i : P.I) := B.instCut (fun X => X i)

def wt (X : P.Cuts) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j : P.J n, (P.bin n j).wt (X ⟨n, j⟩)
def value (B : P.Hist) (w : ℝ) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j : P.J n, (P.bin n j).value (P.run B ⟨n, j⟩) w
def score (B : P.Hist) (X : P.Cuts) (n : ℕ) : ℝ :=
  letI := P.finite n
  ∑ j : P.J n, (P.bin n j).score (P.run B ⟨n, j⟩) (X ⟨n, j⟩)

def Good (X : P.Cuts) : Prop := ∀ i, (P.b i).Good (X i)

structure Bounded (X : P.Cuts) : Prop where
  fine (i : P.I) : (P.b i).Fine (X i)
  bound : ∃ C : ℝ, ∀ᶠ n in ultra, C ≤ P.score [] X n

structure Valid (B : P.Hist) : Prop where
  active : B.Active
  bounded : B.On P.Bounded

structure Lift (S : Conjectures.Bsd.ShaAvImpossibleV1.Square D) where
  lift : P.Cuts → S.tape.Cut
  len_lift {X : P.Cuts} (h : P.Good X) : Tendsto (P.wt X) ultra (𝓝 (P.m * len (lift X)))
  lift_lo : lift P.lo = ⊥
  lift_hi : lift P.hi = ⊤
  lift_inf {X Y : P.Cuts} (h : P.Good X) (k : P.Good Y) : lift (X ⊓ Y) = lift X ⊓ lift Y
  lift_sup {X Y : P.Cuts} (h : P.Good X) (k : P.Good Y) : lift (X ⊔ Y) = lift X ⊔ lift Y
  lift_gate {X : P.Cuts} (h : P.Good X) (g : Gate) :
    lift (fun i => ((P.S i.1).tape.act (Op.gate (P.e g))).map (X i)) =
      (S.tape.act (Op.gate g)).map (lift X)
  sp {X : P.Cuts} (h : P.Good X) (k : ∀ i, (P.S i.1).tape.Sp (X i)) : S.tape.Sp (lift X)
  deg {X : P.Cuts} (h : P.Bounded X) {B : P.Hist} (k : P.Valid B) :
    ∃ c : ℝ, Tendsto (P.score B X) ultra (𝓝 c) ∧
      c ≤ P.m * S.tape.deg (B.instCut lift) (lift X)
  value {B : P.Hist} (k : P.Valid B) (w : ℝ) :
    Tendsto (P.value B w) ultra (𝓝 (P.m * len (S.tape.sol (B.instCut lift) w)))

structure Transfer (S : FoldedSqFixed D) extends P.Lift S.toSquare where
  fine {X : P.Cuts} (h : P.Bounded X) : S.Fine (lift X)
  fee {f : Fee D} (h : f.Valid S.menu) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in ultra, P.m * S.fee f ≤ P.credits f n + ε

end PackFixed

class RebuildTheoryFixed [TapeTheory] : Prop where
  rebuild {D : Script} (P : PackFixed D) {M : Menu} (h : P.Fits M) :
    ∃ S : FoldedSqFixed D, S.menu = M ∧ Nonempty (P.Transfer S)

/-! ## 5. The 5 Cohesive Sweet-Spot Public Targets (Stitched Directly to `BlockOpsTheoryV2Fixed`) -/

/-- Task 1/4 (`Rebuild/Theory.lean`): bin reconstruction over `FoldedSqFixed`. -/
def BlockRebuildTheoryFixed : Prop :=
  [TapeTheory] → RebuildTheoryFixed

/-- Task 2/4 (`Ops/PriceProof.lean`): vertical price theorem (`PriceTheoryFixed`).
`fee_nonneg_fixed` is already proved inside `ClosureShaOpsSweetspotV2.FeeNonneg`. -/
def BlockPriceTheoryOnlyFixed : Prop :=
  [TapeTheory] → [FlagTheory.{1}] →
  PriceTheoryFixed

/-- Task 3/4 (`Ops/Compact.lean`): compactness of `RequestedFixed` sites. -/
def BlockOpsCompactFixed : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryFixed] → [RebuildTheoryFixed] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Conjectures.Bsd.ShaAvCoarseV1.Unram D.K p) {M : Menu} (_hc : Countable M),
    ∃ need : Set (Fee D), need.Countable ∧
      ∀ m : ℕ → RequestedFixed D M,
        (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
          ((m n).val.site hp M).budget b ≤ C) →
        ∃ m' : RequestedFixed D M,
          Nonempty (Ops.Transfer (Filter.hyperfilter ℕ : Filter ℕ)
            (fun n => (m n).val.site hp M) (m'.val.site hp M))

/-- Task 4/4 (`Ops/{Masks,Tests,RechargeLimit}.lean`): main comparison WITH
`Comparison.Main.energy` and auxiliary comparison for `Ops.SpaceV2`. -/
def BlockOpsMainAuxV2Fixed : Prop :=
  [TapeTheory] → [FlagTheory.{1}] → [PriceTheoryFixed] → [RebuildTheoryFixed] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Conjectures.Bsd.ShaAvCoarseV1.Unram D.K p) {M : Menu} (_hc : Countable M),
    let s := fun w : RequestedFixed D M => w.val.site hp M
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

end Conjectures.Bsd.ShaOpsSweetspotV2
