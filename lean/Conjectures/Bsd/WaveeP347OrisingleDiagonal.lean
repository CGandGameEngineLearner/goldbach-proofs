import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347OrisingleDiagonal :
    (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Length] {e} {F' : Conjectures.Bsd.TowerUnified.Pen T C}, Conjectures.Bsd.LowerWaveEV1.OriSingle e F' → F'.supp = e.supp ∧ (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, A.PosDefOn e.supp → Conjectures.Bsd.TowerUnified.HMatEquiv ℕ A ∈ F'.dom) ∧ (∀ x y : ℚ, 0 < x → 0 < y → (F'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (e.diag (x : ℝ) (y : ℝ)))).rk = (x : ℝ) + (y : ℝ) ∧ (F'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (e.diag (y : ℝ) (x : ℝ)))).rk = (x : ℝ) + (y : ℝ) ∧ (x : ℝ) < (F'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (e.diag (x : ℝ) (y : ℝ)))).rk ∧ (y : ℝ) < (F'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (e.diag (x : ℝ) (y : ℝ)))).rk ∧ 0 < (F'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ (e.diag (x : ℝ) (y : ℝ)))).rk)) := by
  intro T C _ _ e F' h
  refine ⟨h.supp, fun hA => h.pd_mem hA, ?_⟩
  intro x y hx hy
  have hxy := h.diag hx hy
  have hyx := h.diag hy hx
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hy' : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  refine ⟨hxy, by rw [hyx]; ring, ?_, ?_, ?_⟩ <;> rw [hxy] <;> linarith
