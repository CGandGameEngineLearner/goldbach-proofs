import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347DiagLiftTransfer :
    (∀ {C D : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [D.Length] [Conjectures.Bsd.SeedC03.Sheet.UPTheory] (U : Ultrafilter ℕ) (Fmap : C.Map D) (Gmap : (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Map (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => D))), (Conjectures.Bsd.LowerWaveEV1.DiagLift U Fmap Gmap → (∀ {X : ℕ → C.Ob}, Conjectures.Bsd.SeedC03.Sheet.UP.Fits U X → Conjectures.Bsd.SeedC03.Sheet.UP.Fits U (fun i => Fmap.ob (X i))) ∧ (∀ {X : ℕ → C.Ob}, Conjectures.Bsd.SeedC03.Sheet.UP.Fits U X → Gmap.ob ((Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.ob X) = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => D)).data.ob (fun i => Fmap.ob (X i))) ∧ ∀ {f : ℕ → C.Arr}, Conjectures.Bsd.SeedC03.Sheet.UP.FitsArr U f → Gmap.arr ((Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => C)).data.arr f) = (Conjectures.Bsd.RadcomMegaC07C08.UPP.model U (fun _ => D)).data.arr (fun i => Fmap.arr (f i))) ∧ ∀ {T : Conjectures.Bsd.SeedC06.Tower} [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Ab] [( Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C)).Linear Conjectures.Bsd.SeedC03.KB] (l r : Finset ℕ) (Wn : ℕ → Conjectures.Bsd.SeedC04.WallRep C ℤ) (mn : ℕ → Conjectures.Bsd.SeedC06.MarkMap T C) (nn : Conjectures.Bsd.SeedC06.MarkMap T (Conjectures.Bsd.RadcomMegaC07C08.UPP.upSheet U (fun _ => C))), Conjectures.Bsd.LowerWaveEV1.DiagTransfer U l r Wn mn nn → Conjectures.Bsd.LowerWaveEV1.DiagActs r r (Conjectures.Bsd.LowerWaveEV1.diagNarrow U l Wn) nn) := by
  intro C D _ _ _ U Fmap Gmap
  refine ⟨fun h => ⟨fun hX => h.fits hX, fun hX => h.ob hX,
    fun hf => h.arr hf⟩, ?_⟩
  intro T _ _ _ l r Wn mn nn h
  exact h.acts
