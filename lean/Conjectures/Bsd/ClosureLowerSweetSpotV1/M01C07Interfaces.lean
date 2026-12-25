import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

/-!
Signature-only interfaces for the C07 stage wave of WeakBSD Lower (`L-bsd-rank-lower-rational`).
Reuses `ClosureExportRadcomMegaC04C06` and `ClosureExportRadcomMegaC07C08` verbatim
(no duplicate `Coh`, `Tower`, `Curve`, `PacketRF`, `VMark`, `PhaseV`, or `Rotation` types).

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/ST/CosetGauge.lean`
- `OAI/NumberTheory/BSD/RADCOM/C07/D/{Turn,Prepared,Raw,StageProof}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C07/C/{Loop/Box,Loop/Defs,Tasks}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C07/B/VMark/{Defs,Valid,Ops,Operations}.lean`
-/

noncomputable section

namespace Conjectures.Bsd.LowerSweetSpotV1

open Filter Set MeasureTheory
open scoped Quaternion Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08

/-- Full unit quaternion phase group `S³` (`ST/QGroup.lean`). -/
def qTop : QGroup where
  carrier := {q : ℍ | ‖q‖ = 1}
  norm_eq_one' h := h
  isClosed' := isClosed_eq continuous_norm continuous_const
  one_mem' := by change ‖(1 : ℍ)‖ = 1; simp
  mul_mem' hp hq := by
    change ‖_ * _‖ = 1
    rw [norm_mul, hp, hq, one_mul]
  inv_mem' hq := by
    change ‖_⁻¹‖ = 1
    rw [norm_inv, hq, inv_one]

/-! ## 1. Coset gauge and phase turns (`ST/CosetGauge.lean`, `C07/D/Turn.lean`) -/

/-- Left multiplier constant on left cosets of `H ≤ G`, adjusting phases to `H`. -/
structure CosetGauge (G H : QGroup) where
  le : H ≤ G
  r : G → G
  measurable : Measurable r
  mem (g : G) : ((r g * g : G) : ℍ) ∈ H
  invariant (g y : G) (hy : (y : ℍ) ∈ H) : r (g * y) = r g

namespace CosetGauge

variable {G H : QGroup} (s : CosetGauge G H)

def adjust (g : G) : H := ⟨s.r g * g, s.mem g⟩

def map (z : Z G) : Z H := ⟨z.t, s.adjust z.g⟩

theorem measurable_adjust : Measurable s.adjust :=
  (measurable_subtype_coe.comp (s.measurable.mul measurable_id)).subtype_mk

theorem measurable_map : Measurable s.map := by
  have hpair : Measurable (fun z : Z G => (z.t, s.adjust z.g)) :=
    (Z.measurable_t).prodMk (s.measurable_adjust.comp Z.measurable_g)
  exact (Z.equivProd (G := H)).symm.continuous.measurable.comp hpair

def relabel : Relabel G H :=
  ⟨s.map, s.measurable_map, fun _ => rfl⟩

def event (m : Set G) : Set (Z G) :=
  Z.g ⁻¹' (s.r ⁻¹' m)

end CosetGauge

/-- Faithful mask-turn predicate over `PhaseRF` (`C07/D/Turn.lean`). -/
def HasTurns {W : Coh} [W.Here] {P : GoodSet} {G H : QGroup}
    (F : PhaseRF W P G) (s : CosetGauge G H) : Prop :=
  ∀ m : Set G, MeasurableSet m →
    ∃ f : SlotV → W.C.Arr,
      (∀ B w, W.η.arr (f (.slot B w)) = F.proj B w (s.event m)) ∧
      (∀ B w, Sheet.Arr.On (f (.slot B w)) (F.fam.S B w) (F.fam.S B w))

/-- Separation properties of raw masks (`C07/D/Raw.lean`). -/
structure PhaseRFRaw {W : Coh} [W.Here] {P : GoodSet} (F : PhaseRF W P qTop) : Prop where
  separates : F.Separates
  rebase {G : QGroup} (s : CosetGauge qTop G) :
    HasTurns F s → (F.relabel s.relabel).Separates

/-! ## 2. Two-crossing loop boxes and commutation (`C07/C/Loop/{Box,Defs}.lean`) -/

def loopGap (B : Box) (p : Nat.Primes) (d : ℝ) : ℝ :=
  max d 0 / (SeedC07.logPrime p * B.nuLo)

theorem loopGap_nonneg (B : Box) (p : Nat.Primes) (d : ℝ) : 0 ≤ loopGap B p d :=
  div_nonneg (le_max_right d 0) (mul_nonneg (SeedC07.logPrime_pos p).le B.nuLo_pos.le)

def boxMid (B : Box) (p : Nat.Primes) (d : ℝ) : Box :=
  ⟨B.band.translate (SeedC07.logPrime p), B.h + loopGap B p d,
    by exact add_nonneg B.h_nonneg (loopGap_nonneg B p d)⟩

def boxEarly (B : Box) (p : Nat.Primes) (d : ℝ) : Box :=
  ⟨B.band, B.h + loopGap B p d + loopGap B p d,
    by exact add_nonneg (add_nonneg B.h_nonneg (loopGap_nonneg B p d)) (loopGap_nonneg B p d)⟩

/-- High projector sandwiched by crossings; low to low (`C07/C/Loop/Defs.lean`). -/
def phaseBridge {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    (F : PhaseRF W P G) (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ)
    (n : Set (Z G)) : W.C.Arr :=
  Sheet.Arr.comp (F.fam.cross p d (boxMid B p d) B w)
    (Sheet.Arr.comp (F.loc p d (boxMid B p d) w n)
      (F.fam.cross p d (boxEarly B p d) (boxMid B p d) w))

/-- Local mask commutation on bridges (`C07/C/Loop/Defs.lean`). -/
structure PhaseRFCommutes {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    (F : PhaseRF W P G) : Prop where
  commute {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 < d) (B : Box) (w : ℝ)
      {m n : Set (Z G)} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    Sheet.Arr.comp (F.loc p d B w m) (phaseBridge F p d B w n) =
      Sheet.Arr.comp (phaseBridge F p d B w n) (F.loc p d (boxEarly B p d) w m)

/-! ## 3. Vertical marker `Spec`, `Wide`, `Strong`, `Prepared`, `Raw` (`C07/B/VMark`, `C07/D`) -/

section VMarkOps

variable {T : SeedEcTower.Tower} [T.CoreBridge] {h : SeedEcTower.Color}
  {W : Coh} [Coords W] {P : GoodSet} [RRegular W P] {G : QGroup}

/-- Pre-rotation packet detection after reduction (`C07/B/VMark/Defs.lean`). -/
structure VMarkSpec (v : VMark T h W P) (ys : Finset ℕ) : Prop where
  detect_spec_packet {p : Nat.Primes} {d : ℝ} {A : SeedEcTower.HMat ℕ} {i : ℕ} {r : ℚ}
      {s t : T.A} {b : ℝ} :
    p ∈ P → 0 ≤ d → hmatDP A ys → i ∈ ys → 0 < r →
    T.Pencil (r • SeedEcTower.HMat.diagId {i}) s t → b < A.diagonal i →
    ∀ (B : Box) (w : ℝ) (g : curveDyadic (h.curve T.E)),
    PenExt.Detect ((v.vertical B w).push W.η) (v.yKer B w i g b)
      A (A + r • SeedEcTower.HMat.diagId {i}) s t

/-- Lawful pre-rotation vertical marker (`C07/B/VMark/Valid.lean`). -/
structure VMarkStrong (v : VMark T h W P) (ys : Finset ℕ) (c K : ℝ) : Prop
    extends v.Valid ys c K, VMarkSpec v ys

/-- Conditions on raw masks sufficient for common transport and rotation adjustment
(`C07/D/Prepared.lean`). -/
structure PhaseVPrepared (v : PhaseV T W P qTop) (ys : Finset ℕ) (K : ℝ)
    (Y : TowerUnified.Tests T (cohN W)) : Prop
    extends VMarkStrong v.toVMark ys 1 K, v.Masks ys, v.Calibration Y ys 1 where
  commutes : ∀ ⦃A : SeedEcTower.HMat ℕ⦄, hmatDP A ys → PhaseRFCommutes (v.phase A)

/-- Prepared markers with separation and rebase compatibility (`C07/D/Raw.lean`). -/
structure PhaseVRaw (v : PhaseV T W P qTop) (ys : Finset ℕ) (K : ℝ)
    (Y : TowerUnified.Tests T (cohN W)) : Prop
    extends PhaseVPrepared v ys K Y where
  raw : ∀ ⦃A : SeedEcTower.HMat ℕ⦄, hmatDP A ys → PhaseRFRaw (v.phase A)

/-- Crossing and rebase input bundle (`C07/C/Tasks.lean`). -/
structure CalibrationInput (P : GoodSet) (Y : TowerUnified.Tests T (cohN W))
    (K : ℝ) : Prop where
  primes : ∀ c : SeedEcTower.Color, ∀ p ∈ P, CurveGood (c.curve T.E) p
  good : TestsExt.Good Y
  nonneg : 0 ≤ K

end VMarkOps

/-! ## 4. Sweet-spot public task interfaces for `C07Stage` (zero adapter gap) -/

/-- Task 1 (`C07/B/VMark/Operations.lean`):
Neutral right tensoring and strong pushforward preserve `VMark.Valid`, `PhaseV.Masks`,
and `PhaseV.Calibration`. -/
class C07OperationTheory : Prop where
  valid_right {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {v v' : VMark T h W P} {ys : Finset ℕ} {c K : ℝ}
    (hv : v.Valid ys c K) (N : W.C.Ob) (hN : W.Neutral N) :
    (∀ A : SeedEcTower.HMat ℕ, hmatDP A ys →
      PacketRFExt.rf v'.q ((TowerUnified.HMatEquiv ℕ).symm A) =
      PacketRFExt.rf v.q ((TowerUnified.HMatEquiv ℕ).symm A)) →
    v'.Valid ys (c * W.r N) K
  masks_right {T : SeedEcTower.Tower} [T.Laws] {W : Coh} [Coords W]
    {P : GoodSet} [RRegular W P] {G : QGroup} {v v' : PhaseV T W P G}
    {ys : Finset ℕ} {c K : ℝ}
    (hm : v.Masks ys) (hv : v.toVMark.Valid ys c K)
    {N : W.C.Ob} (hN : W.Neutral N) (hpos : 0 < W.r N) :
    (∀ A, v'.phase A = (v.phase A).right N) →
    v'.Masks ys
  valid_push [RFTransport] {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P] {v : VMark T h W P}
    {U : Coh} [Coords U] [RRegular U P] {v' : VMark T h U P}
    {ys : Finset ℕ} {c K : ℝ}
    (hv : v.Valid ys c K) (f : W.Strong U) [MapCoords f.toMap] :
    (∀ A : SeedC03.HMat ℕ, PacketRFExt.rf v'.q A = f.c.table (PacketRFExt.rf v.q A)) →
    v'.Valid ys c K
  masks_push [RFTransport] {T : SeedEcTower.Tower} [T.Laws] {W : Coh} [Coords W]
    {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
    {U : Coh} [Coords U] [RRegular U P] {v' : PhaseV T U P G}
    {ys : Finset ℕ} {c K : ℝ}
    (hm : v.Masks ys) (hv : v.toVMark.Valid ys c K)
    (f : W.Strong U) [MapCoords f.toMap] :
    (∀ A, v'.phase A = (v.phase A).push f) →
    v'.Masks ys
  calibration_right {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [RRegular W P] {G : QGroup} {v v' : PhaseV T W P G}
    {Y : TowerUnified.Tests T (cohN W)} {ys : Finset ℕ} {c K : ℝ}
    (hc : v.Calibration Y ys c) (hv : v.toVMark.Valid ys c K) (hm : v.Masks ys)
    (good : ∀ p ∈ P, CurveGood T.E p) (hy : TestsExt.Good Y)
    {N : W.C.Ob} (hN : W.Neutral N) (hpos : 0 < W.r N) :
    (∀ A, v'.phase A = (v.phase A).right N) →
    v'.Calibration Y ys (c * W.r N)
  calibration_push [RFTransport] {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
    {Y : TowerUnified.Tests T (cohN W)}
    {U : Coh} [Coords U] [RRegular U P] [U.Scaled] [U.TorComplete]
    {v' : PhaseV T U P G} {ys : Finset ℕ} {c K : ℝ}
    (hc : v.Calibration Y ys c) (hv : v.toVMark.Valid ys c K) (hm : v.Masks ys)
    (good : ∀ p ∈ P, CurveGood T.E p) (hy : TestsExt.Good Y)
    (f : W.Strong U) [MapCoords f.toMap] :
    (∀ A, v'.phase A = (v.phase A).push f) →
    v'.Calibration (Y.push (strongN f)) ys c

/-- Task 2 (`C07/D/Raw.lean`, `C07/D/RawProof.lean`):
Existence of raw phase markers with separation and rebase properties from `C07Input`. -/
class C07RawThm : Prop where
  raw {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] {Y : TowerUnified.Tests T (cohN W)} {K : ℝ}
    (h : C07Input P Y K) {ys : Finset ℕ} (hy : PhaseV.Axes ys) :
    ∃ v : PhaseV T W P qTop, PhaseVRaw v ys K Y

/-- Task 3 (`C07/C/Tasks.lean`):
Frobenius-trace rotation over the full compact phase group with common mask transport. -/
class C07CrossingTheory [EvalTheory] : Prop where
  rotation {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] {Y : TowerUnified.Tests T (cohN W)} {K : ℝ}
    (h : CalibrationInput P Y K)
    (hs : ∀ ⦃ys : Finset ℕ⦄, PhaseV.Axes ys →
      ∃ v : PhaseV T W P qTop, PhaseVPrepared v ys K Y) :
    ∃ R : Rotation (W.evalBase P) qTop, R.Trace (curveTr T.E) ∧
      ∀ ⦃ys : Finset ℕ⦄, PhaseV.Axes ys →
        ∀ ⦃v : PhaseV T W P qTop⦄, PhaseVPrepared v ys K Y →
        ∀ ⦃A : SeedEcTower.HMat ℕ⦄, hmatDP A ys → (v.phase A).Transport R

/-- Task 4 (`C07/C/Tasks.lean`):
Rebasing vertical markers and phase masks along a coset gauge into a subgroup `G ≤ qTop`. -/
class C07RebaseTheory : Prop where
  rebase {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] {Y : TowerUnified.Tests T (cohN W)} {K : ℝ}
    (h : CalibrationInput P Y K)
    ⦃ys : Finset ℕ⦄ (hy : PhaseV.Axes ys)
    ⦃v : PhaseV T W P qTop⦄ (hv : PhaseVPrepared v ys K Y)
    ⦃G : QGroup⦄ (s : CosetGauge qTop G)
    (ht : ∀ ⦃A : SeedEcTower.HMat ℕ⦄, hmatDP A ys → HasTurns (v.phase A) s) :
    ∃ v' : PhaseV T W P G,
      v'.toVMark.Valid ys 1 K ∧ v'.Masks ys ∧ v'.Calibration Y ys 1 ∧
      (∀ ⦃A : SeedEcTower.HMat ℕ⦄, hmatDP A ys →
        ∃ M : W.C.Ob, W.Neutral M ∧ 0 < W.r M ∧
          v'.phase A = ((v.phase A).relabel s.relabel).right M)

/-- Task 5 (`C07/D/StageProof.lean`):
Zero-gap assembly of `RadcomMegaC07C08.C07Stage` from Tasks 1-4 plus already-merged
`PhaseRF.PushThm` and `RFTransport`. -/
def GlueC07Stage : Prop :=
  ∀ [EvalTheory] [C07RawThm] [C07CrossingTheory] [C07RebaseTheory]
    [C07OperationTheory] [PhaseRF.PushThm] [RFTransport],
    C07Stage

end Conjectures.Bsd.LowerSweetSpotV1
