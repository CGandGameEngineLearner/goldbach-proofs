import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347OriGapRawSeed :
    (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Length] (e f : Conjectures.Bsd.C06StageSig.Face) (Fpen : Conjectures.Bsd.TowerUnified.Pen T C) (q : Quaternion ℝ), Conjectures.Bsd.LowerWaveEV1.oriGap e f Fpen q = Conjectures.Bsd.C06StageSig.sfGap (fun A => (Fpen.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (A + (1 / 2 : ℝ) • Conjectures.Bsd.SeedC03.HMat.diagId (e.supp ∪ f.supp)))).rk) e.b f.b e.a f.a q ∧ (Conjectures.Bsd.LowerWaveEV1.OriSingle e Fpen → Fpen.supp = e.supp ∧ (∀ A : Conjectures.Bsd.SeedC03.HMat ℕ, A.PosDefOn e.supp → Conjectures.Bsd.TowerUnified.HMatEquiv ℕ A ∈ Fpen.dom) ∧ ∀ x y : ℚ, 0 < x → 0 < y → (Fpen.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (e.diag (x : ℝ) (y : ℝ)))).rk = (x : ℝ) + (y : ℝ) ∧ (Fpen.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (e.diag (y : ℝ) (x : ℝ)))).rk = (x : ℝ) + (y : ℝ) ∧ 0 < (Fpen.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (e.diag (x : ℝ) (y : ℝ)))).rk) ∧ (Conjectures.Bsd.LowerWaveEV1.PairedRawSeed T C → (∃ delta : ℝ, 0 < delta) ∧ (∀ c : Conjectures.Bsd.SeedC03.Color, ∃ e f : Conjectures.Bsd.C06StageSig.Face, e.shape = ⟨Conjectures.Bsd.TowerUnified.ColorEquiv c, .M⟩ ∧ f.shape = ⟨Conjectures.Bsd.TowerUnified.ColorEquiv c, .M⟩ ∧ Disjoint e.supp f.supp) ∧ ∀ p : Finset Conjectures.Bsd.LowerWaveEV1.PairedPos, p.Nonempty → ∃ Gpen : Conjectures.Bsd.TowerUnified.Pen T C, Conjectures.Bsd.LowerWaveEV1.PairedHigh Gpen p) ∧ ∀ p : Finset Conjectures.Bsd.LowerWaveEV1.PairedPos, Conjectures.Bsd.LowerWaveEV1.PairedHigh Fpen p → Fpen.supp = Conjectures.Bsd.LowerWaveEV1.pairedMarks p ∧ Fpen.dom = Conjectures.Bsd.TowerUnified.HMatEquiv ℕ '' Conjectures.Bsd.LowerWaveEV1.pairedHigh p ∧ ∀ A : Conjectures.Bsd.SeedC03.HMat ℕ, A ∈ Conjectures.Bsd.LowerWaveEV1.pairedHigh p → Conjectures.Bsd.LowerWaveEV1.hmatDiag A → (Fpen.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ A)).rk = Conjectures.Bsd.LowerWaveEV1.pairedWeight p A) := by
  intro T C _ _ e f Fpen q
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h
    refine ⟨h.supp, fun A hA => h.pd_mem hA, ?_⟩
    intro x y hx hy
    have h1 := h.diag hx hy
    have h2 := h.diag hy hx
    refine ⟨h1, ?_, ?_⟩
    · rw [h2]
      ring
    · rw [h1]
      positivity
  · intro h
    exact h
  · intro p h
    exact ⟨h.supp, h.dom, fun A hA hd => h.diag hA hd⟩
