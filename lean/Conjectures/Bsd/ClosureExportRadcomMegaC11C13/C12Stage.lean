import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.LimitDiag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.Coords
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C08Ext
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Diag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Core

/-!
Faithful pure-signature signatures for C12.Installer and C12.Stage.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C12/Stage.lean, C12/Install.lean, C12/StageProof.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC11C13.C12

open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13
open Conjectures.Bsd.RadcomMegaC11C13.Diag

/-- Faithful C12.Installer (`C12/Stage.lean:27`). -/
class Installer : Prop where
  install [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {V D0 : Coh} [CohCoords V] [D0.Here] [D0.Linear KB]
    (L : Joint U V D0) [Shifted L] [Joint.Linear L KB] :
    ∃ H : Ultrafilter GoodSize, ∃ _ : FreeUl H,
    ∃ D : Coh, ∃ _ : CohCoords D,
    ∃ M : Joint H D0 D,
    ∃ N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D,
    ∃ i : Const N,
      IsGoodUl (fubiniOn H (fun _ => U) Prod.mk) ∧
      Shifted M ∧ Joint.Linear M KB ∧
      Nonempty (Flatten Prod.mk (fun _ => V) (fun _ => L.lim) M.lim N.lim) ∧
      JointHere N ∧ Joint.Linear N KB ∧ MapCoords i.toMap

/-- Faithful C12.Stage (`C12/Stage.lean:45`). -/
class Stage : Prop where
  align
    [UPTheory] [EvalTheory]
    (T : Tower) [T.Laws] [TowerLevels T] [TowerBridge T]
    {a : ℕ} (ha : 0 < a)
    {G : QGroup} (hG : G.Full)
    {W V D0 D : Coh}
    [W.Here] [V.Here] [D0.Here] [D.Here]
    [W.Linear KB] [V.Linear KB] [D0.Linear KB] [D.Linear KB]
    [W.Scaled] [V.Scaled] [D.Scaled] [V.TorComplete] [D.TorComplete]
    {F : W.Strong V} [F.toMap.Here] [F.toMap.Linear KB]
    {Φ : CoreAction W G} [CoreActionOptimal Φ]
    {P : GoodSet} (R : Rotation (V.evalBase P) G)
    [CoreActionOptimal (mkRotor R).action]
    (pad : PadSupply (mkRotor R).action)
    (pres : PreserveCore F Φ (mkRotor R).action)
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U V D0} [Shifted L] [Joint.Linear L KB]
    [RepSplitting L.up.D]
    {r : Rig F L Φ}
    {I : Type} [Fintype I] {c : CalBase T D0 a I (ZSeq G ι)} (hc : c.Valid r)
    {H : Ultrafilter GoodSize} [FreeUl H]
    {M : Joint H D0 D} [Shifted M] [Joint.Linear M KB]
    {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D} [JointHere N] [Joint.Linear N KB]
    (nu : Flatten Prod.mk (fun _ => V) (fun _ => L.lim) M.lim N.lim)
    (i : Const N) [i.toMap.Here] [i.toMap.Linear KB]
    {Y : CohTests T V.C} (hY : Y.Good) :
    ∃ S : Spectrum T D a, SpectrumLaws S ∧
      SpectrumCalibrated S (Y.push i.c) ∧
      Aligned S i.toMap (fun F => F.Ready R) (fun F => F.Ready (R.push i.toStrong))

end Conjectures.Bsd.RadcomMegaC11C13.C12
