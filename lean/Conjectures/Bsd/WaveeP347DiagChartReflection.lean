import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1
open scoped Quaternion

theorem Conjectures.Bsd.WaveeP347DiagChartReflection :
    (∀ [Conjectures.Bsd.LowerWaveEV1.DiagonalChartReflectionTheory], (∀ {l r t : Finset ℕ}, Conjectures.Bsd.SeedC06.Diagonal.Pairable l r → r ⊆ t → Disjoint l t → ∃ g : Conjectures.Bsd.SeedC06.Diagonal.Chart, g.l = l ∧ g.r = r ∧ g.env = t) ∧ (∀ (g : Conjectures.Bsd.SeedC06.Diagonal.Chart) {κ : Type} {v : Conjectures.Bsd.SeedC03.QMat κ ℕ}, Conjectures.Bsd.SeedC03.QMat.Cols v g.env → v * Conjectures.Bsd.LowerWaveEV1.chartFold g = v) ∧ (∀ g : Conjectures.Bsd.SeedC06.Diagonal.Chart, g.P * Conjectures.Bsd.LowerWaveEV1.chartFold g = Conjectures.Bsd.SeedC03.QMat.diagId g.r) ∧ (∀ (g : Conjectures.Bsd.SeedC06.Diagonal.Chart) {i : ℕ}, i ∈ g.l → Conjectures.Bsd.LowerWaveEV1.chartDelta g i * Conjectures.Bsd.LowerWaveEV1.chartRefl g = Conjectures.Bsd.SeedC03.QMat.unitRow i) ∧ (∀ (g : Conjectures.Bsd.SeedC06.Diagonal.Chart) {i : ℕ}, i ∈ g.l → (Conjectures.Bsd.SeedC04.WallDom.rat (g.l ∪ g.r)).Ray (Conjectures.Bsd.LowerWaveEV1.chartDelta g i)) ∧ (∀ (g : Conjectures.Bsd.SeedC06.Diagonal.Chart) {p : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, g.Scope p → A.On (g.l ∪ p) → ((A.pull (Conjectures.Bsd.LowerWaveEV1.chartRefl g)).restr (g.l ∪ p)).detP = (A.restr (g.l ∪ p)).detP) ∧ (∀ (g : Conjectures.Bsd.SeedC06.Diagonal.Chart) {i : ℕ} {A b : Conjectures.Bsd.SeedC03.HMat ℕ} {s : Finset ℕ} (n : ℕ), i ∈ g.l → i ∈ s → A.On g.env → b.On g.env → ((b + (Conjectures.Bsd.SeedC06.Diagonal.thin g.l n + A - Conjectures.Bsd.SeedC06.Diagonal.eps n • (Conjectures.Bsd.LowerWaveEV1.chartDelta g i).sq).pull (Conjectures.Bsd.LowerWaveEV1.chartRefl g)).restr s).detP = 0) ∧ ∀ {s : Finset ℕ} {i : ℕ}, i ∈ s → ∀ A : Conjectures.Bsd.SeedC03.HMat ℕ, ∃ a : ℝ, ∀ t : ℝ, ((A + t • (Conjectures.Bsd.SeedC03.QMat.unitRow i).sq).restr s).detP = (A.restr (s.erase i)).detP * max (a + t) 0) := by
  intro _
  have h : DiagonalChartReflectionTheory := inferInstance
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l r t hp hr hd
    exact h.pairable_chart hp hr hd
  · intro g κ v hv
    exact h.mul_fold g hv
  · intro g
    exact h.p_mul_fold g
  · intro g i hi
    exact h.delta_invol g hi
  · intro g i hi
    exact h.delta_ray g hi
  · intro g p A hs hA
    exact h.det_pull_refl g hs hA
  · intro g i A b s n hi his hA hb
    exact h.thin_back_det_zero g n hi his hA hb
  · intro s i hi A
    exact h.coord_profile_det hi A
