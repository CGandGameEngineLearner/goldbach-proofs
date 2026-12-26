import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347PaddedLimitShifted :
    (∀ {T : Conjectures.Bsd.SeedC06.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Length] (W : ℕ → Conjectures.Bsd.SeedC06.Padded T C) (k : Conjectures.Bsd.SeedC05.Kinds) (p : Conjectures.Bsd.SeedC05.Pairs) (b : ℕ) (Y : Conjectures.Bsd.SeedC04.TensorWalls C) (U : Ultrafilter ℕ) (r : ℕ → ℝ) (c : ℝ), Conjectures.Bsd.LowerWaveEV1.PaddedCoupledLimit W k p b Y U r c → (∀ n, Conjectures.Bsd.LowerWaveEV1.PaddedCoupledLaws (W n) k p b Y) ∧ 0 < c ∧ (∀ n, 0 < r n) ∧ (∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ p.pad → k.Valid (p.axes b ∪ s) false A → Filter.Tendsto (fun n => r n * ((W n).X s A).rk) U (nhds (((A + c • p.form b).restr (p.axes b ∪ s)).detP))) ∧ ∀ {D : Conjectures.Bsd.SeedC03.Sheet} [D.Length] (N : Conjectures.Bsd.SeedC04.WallRep D ℤ) (u : Finset ℕ) (c' : ℝ) (bb : Conjectures.Bsd.SeedC03.HMat ℕ), Conjectures.Bsd.LowerWaveEV1.DiagShifted N u c' bb → N.Laws (Conjectures.Bsd.SeedC04.WallDom.rat u) ∧ N.Cover (Conjectures.Bsd.SeedC04.WallDom.rat u) ∧ ∀ A : Conjectures.Bsd.SeedC03.HMat ℕ, (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid A → (N.X A).rk = c' * ((bb + A).restr u).detP) := by
  intro T C _ _ _ W k p b Y U r c h
  refine ⟨fun n => h.laws n, h.pos, fun n => h.scale n,
    fun hs hA => h.tendsto hs hA, ?_⟩
  intro D _ N u c' bb hN
  exact ⟨hN.laws, hN.cover, fun A hA => hN.rk hA⟩
