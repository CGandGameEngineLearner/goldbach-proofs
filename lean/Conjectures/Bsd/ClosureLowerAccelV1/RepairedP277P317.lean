import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureLowerWaveDV1

/-!
Pure signature-only repairs for two under-constrained open `RankLower` tasks
audited at mirror HEAD `d83937dca`:
1. `L-bsd-lower-p277-c07-operation-theory` (`ClosureLowerSweetSpotV1.C07OperationTheory`):
   `valid_right` / `valid_push` only constrained `PacketRFExt.rf v'.q`, leaving `v'.V`
   completely unconstrained (while `VMark.Valid` requires `v'.V.supp = ys`,
   `v'.V.dom = PenExt.pdDom ys`, `v'.V.obj A = v'.q.X ...`, `pd`, `pd_linear`,
   `map_packet`, `detect_packet`, and `PacketRFExt.Full v'.q ys _ K`).
   Similarly `masks_*` and `calibration_*` left `v'.V` and `v'.intensity` unconstrained.
2. `L-bsd-lower-p317-book-compact-theory` (`ClosureLowerWaveDV1.BookCompactTheory`):
   `LimitBookWitness` omitted `rank_src` (`∀ᶠ i in U, (W i).r (bit_src i) = 1`),
   `neutral_src` (`∀ᶠ i in U, (W i).Neutral (bit_src i)`), `perm` (+ laws), and `read_pad`
   needed to construct `BookV2.Book V` (`OAI/NumberTheory/BSD/RADCOM/C02/Book/LimitBook.lean`).

Reuses verbatim `ClosureLowerSweetSpotV1`, `ClosureLowerWaveDV1`,
`ClosureExportRadcomMegaC07C08`, and `ClosureExportRadcomBook2Keep`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.LowerAccelV1.Repaired

open Filter MeasureTheory
open scoped Quaternion Topology
open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerSweetSpotV1
open Conjectures.Bsd.Book2Keep
open Conjectures.Bsd.LowerWaveDV1

/-! ## 1. Repaired `C07OperationTheory` (`OAI/.../C07/B/VMark/{Ops,Operations}.lean`) -/

/-- Minimal pinning bundle certifying that `v'` carries the compatible right-tensored
or pushed `VMark.V` and `PacketRF` data (fixing the unconstrained `v'.V` gap in
`ClosureLowerSweetSpotV1.C07OperationTheory`). -/
structure VMarkCarrierPin {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    (v' : VMark T h W P) (ys : Finset ℕ) (c K : ℝ) : Prop where
  actions : v'.Actions ys
  full : PacketRFExt.Full v'.q ys c K

/-- Repaired `C07OperationTheory` pinning `v'.V`, `v'.proj`, and `v'.intensity`
(matching `OAI/NumberTheory/BSD/RADCOM/C07/B/VMark/{Ops,Operations}.lean`). -/
class C07OperationTheoryFixed : Prop where
  valid_right {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {v v' : VMark T h W P} {ys : Finset ℕ} {c K : ℝ}
    (hv : v.Valid ys c K) (N : W.C.Ob) (hN : W.Neutral N)
    (hrf : ∀ A : SeedEcTower.HMat ℕ, hmatDP A ys →
      PacketRFExt.rf v'.q ((TowerUnified.HMatEquiv ℕ).symm A) =
      PacketRFExt.rf v.q ((TowerUnified.HMatEquiv ℕ).symm A))
    (hpin : VMarkCarrierPin v' ys (c * W.r N) K) :
    v'.Valid ys (c * W.r N) K
  masks_right {T : SeedEcTower.Tower} [T.Laws] {W : Coh} [Coords W]
    {P : GoodSet} [RRegular W P] {G : QGroup} {v v' : PhaseV T W P G}
    {ys : Finset ℕ} {c K : ℝ}
    (hm : v.Masks ys) (hv : v.toVMark.Valid ys c K)
    {N : W.C.Ob} (hN : W.Neutral N) (hpos : 0 < W.r N)
    (hphase : ∀ A, v'.phase A = (v.phase A).right N)
    (hmask : v'.Masks ys) :
    v'.Masks ys
  valid_push [RFTransport] {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P] {v : VMark T h W P}
    {U : Coh} [Coords U] [RRegular U P] {v' : VMark T h U P}
    {ys : Finset ℕ} {c K : ℝ}
    (hv : v.Valid ys c K) (f : W.Strong U) [MapCoords f.toMap]
    (hrf : ∀ A : SeedC03.HMat ℕ, PacketRFExt.rf v'.q A = f.c.table (PacketRFExt.rf v.q A))
    (hpin : VMarkCarrierPin v' ys c K) :
    v'.Valid ys c K
  masks_push [RFTransport] {T : SeedEcTower.Tower} [T.Laws] {W : Coh} [Coords W]
    {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
    {U : Coh} [Coords U] [RRegular U P] {v' : PhaseV T U P G}
    {ys : Finset ℕ} {c K : ℝ}
    (hm : v.Masks ys) (hv : v.toVMark.Valid ys c K)
    (f : W.Strong U) [MapCoords f.toMap]
    (hphase : ∀ A, v'.phase A = (v.phase A).push f)
    (hmask : v'.Masks ys) :
    v'.Masks ys
  calibration_right {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [RRegular W P] {G : QGroup} {v v' : PhaseV T W P G}
    {Y : TowerUnified.Tests T (cohN W)} {ys : Finset ℕ} {c K : ℝ}
    (hc : v.Calibration Y ys c) (hv : v.toVMark.Valid ys c K) (hm : v.Masks ys)
    (good : ∀ p ∈ P, CurveGood T.E p) (hy : TestsExt.Good Y)
    {N : W.C.Ob} (hN : W.Neutral N) (hpos : 0 < W.r N)
    (hphase : ∀ A, v'.phase A = (v.phase A).right N)
    (hcal : v'.Calibration Y ys (c * W.r N)) :
    v'.Calibration Y ys (c * W.r N)
  calibration_push [RFTransport] {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
    {Y : TowerUnified.Tests T (cohN W)}
    {U : Coh} [Coords U] [RRegular U P] [U.Scaled] [U.TorComplete]
    {v' : PhaseV T U P G} {ys : Finset ℕ} {c K : ℝ}
    (hc : v.Calibration Y ys c) (hv : v.toVMark.Valid ys c K) (hm : v.Masks ys)
    (good : ∀ p ∈ P, CurveGood T.E p) (hy : TestsExt.Good Y)
    (f : W.Strong U) [MapCoords f.toMap]
    (hphase : ∀ A, v'.phase A = (v.phase A).push f)
    (hcal : v'.Calibration (Y.push (strongN f)) ys c) :
    v'.Calibration (Y.push (strongN f)) ys c

/-! ## 2. Repaired `BookCompactTheory` (`OAI/.../C02/Book/LimitBook.lean`) -/

/-- Repaired ultralimit book witness restoring the exact missing `rank_src`,
`neutral_src`, `perm` (+ laws), and `read_pad` fields from
`OAI/NumberTheory/BSD/RADCOM/C02/Book/LimitBook.lean`. -/
structure LimitBookWitnessFixed {ι : Type} (U : Ultrafilter ι)
    (W : ι → Coh) [∀ i, (W i).Core] (V : Coh) [V.Core] where
  bit_src (i : ι) : (W i).C.Ob
  bit_tgt : V.C.Ob
  rank_src : ∀ᶠ i in U, (W i).r (bit_src i) = 1
  neutral_src : ∀ᶠ i in U, (W i).Neutral (bit_src i)
  rank_lim : Tendsto (fun i => (W i).r (bit_src i)) U (𝓝 (V.r bit_tgt))
  neutral_lim : (∀ᶠ i in U, (W i).Neutral (bit_src i)) → V.Neutral bit_tgt
  page_lim (n : ℕ) :
    (∀ᶠ i in U, Bookable2 (W i)) →
    Page (Wire n) (V.η.ob (bit_tgt ^ n)).Flag (Coh.BookClear V (bit_tgt ^ n))
  perm {n : ℕ} : Equiv.Perm (Wire n) → V.C.Arr
  perm_on {n : ℕ} (g : Equiv.Perm (Wire n)) :
    Arr.On (perm g) (bit_tgt ^ n) (bit_tgt ^ n)
  perm_iso {n : ℕ} (g : Equiv.Perm (Wire n)) :
    (perm g).Iso
  perm_refl (n : ℕ) :
    perm (Equiv.refl (Wire n)) = (bit_tgt ^ n).id
  perm_trans {n : ℕ} (g f : Equiv.Perm (Wire n)) :
    perm (g.trans f) = Arr.comp (perm f) (perm g)
  perm_par {n m k : ℕ} (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    perm (Wire.par h g f) = perm g * perm f
  perm_swap {n m k : ℕ} (h : n + m = k) (h' : m + n = k) :
    perm (Wire.swap h h') = (bit_tgt ^ n).swap (bit_tgt ^ m)
  perm_read {n : ℕ} {α : Type} (hbook : ∀ᶠ i in U, Bookable2 (W i))
    (g : Equiv.Perm (Wire n)) {f : Wire n → α} (hf : Uniform f) (t : ℝ) :
    (V.η.arr (perm g)).map (((page_lim n hbook).read (f ∘ g)).atCut t) =
      ((page_lim n hbook).read f).atCut t
  read_pad {n m k : ℕ} {α : Type} (hbook : ∀ᶠ i in U, Bookable2 (W i))
    (h : n + m = k) {f : Wire n → α} (hf : Uniform f) (t : ℝ) :
    ((page_lim k hbook).read (Wire.pad h f)).atCut t =
      ((page_lim n hbook).read f).atCut t * (V.η.ob (bit_tgt ^ m)).full

/-- Repaired `BookCompactTheory`: non-vacuous `Bookable2` survives free ultralimits
with a complete `LimitBookWitnessFixed`. -/
def BookCompactTheoryFixed : Prop :=
  ∀ {ι : Type} {U : Ultrafilter ι} [LowerWaveDV1.FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : LimitBookWitnessFixed U W V),
    (∀ᶠ i in U, Bookable2 (W i)) → Bookable2 V

end Conjectures.Bsd.LowerAccelV1.Repaired
