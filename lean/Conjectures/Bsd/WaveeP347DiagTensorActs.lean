import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC06
open Conjectures.Bsd.RadcomMegaC07C08
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347DiagTensorActs :
    (∀ {T : Conjectures.Bsd.SeedC06.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Length] (S S' : C.Ob) (W : Conjectures.Bsd.SeedC04.WallRep C ℤ) (A : Conjectures.Bsd.SeedC03.HMat ℕ) (p : Conjectures.Bsd.SeedC04.Wall ℤ), (Conjectures.Bsd.LowerWaveEV1.diagTensor S W).X A = S * W.X A ∧ (Conjectures.Bsd.LowerWaveEV1.diagTensor S W).d p A = S.id * W.d p A ∧ (Conjectures.Bsd.LowerWaveEV1.diagTensor S (Conjectures.Bsd.LowerWaveEV1.diagTensor S' W)).X A = (S * S') * W.X A ∧ (Conjectures.Bsd.LowerWaveEV1.diagTensor S (Conjectures.Bsd.LowerWaveEV1.diagTensor S' W)).d p A = S.id * (S'.id * W.d p A) ∧ (∀ {r t : Finset ℕ} (Y : Conjectures.Bsd.SeedC04.TensorWalls C) (m n : Conjectures.Bsd.SeedC06.MarkMap T C), Conjectures.Bsd.LowerWaveEV1.DiagSpectator r t Y S m n → S.rk = 1 ∧ Conjectures.Bsd.LowerWaveEV1.DiagActs r r (Conjectures.Bsd.LowerWaveEV1.diagTensor S (Y.wall r)) m ∧ Conjectures.Bsd.LowerWaveEV1.DiagActs (r ∪ t) r (Conjectures.Bsd.LowerWaveEV1.diagTensor S (Y.wall (r ∪ t))) n) ∧ ∀ {U : Ultrafilter ℕ} [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (l : Finset ℕ) (Wn : ℕ → Conjectures.Bsd.SeedC04.WallRep C ℤ), (Conjectures.Bsd.LowerWaveEV1.diagNarrow U l Wn).X A = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.ob (fun i => (Wn i).X (Conjectures.Bsd.SeedC06.Diagonal.thin l i + A)) ∧ (Conjectures.Bsd.LowerWaveEV1.diagNarrow U l Wn).d p A = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.arr (fun i => (Wn i).d p (Conjectures.Bsd.SeedC06.Diagonal.thin l i + A)) ∧ ∀ {ι : Type} [Small ι] [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (U : Ultrafilter ι) (X : C.Ob) (f : C.Arr), (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).Dom X ∧ (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).ob X = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.ob (fun _ => X) ∧ (Conjectures.Bsd.LowerWaveEV1.upConstMap U C).arr f = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.arr (fun _ => f)) := by
  intro T C _ _ _ S S' W A p
  refine ⟨rfl, rfl, ?_, rfl, ?_, ?_⟩
  · show S * (S' * W.X A) = (S * S') * W.X A
    exact (mul_assoc S S' (W.X A)).symm
  · intro r t Y m n h
    exact ⟨h.rk, h.short, h.long⟩
  · intro U _ l Wn
    refine ⟨rfl, rfl, ?_⟩
    intro ι _ _ U X f
    exact ⟨trivial, rfl, rfl⟩
